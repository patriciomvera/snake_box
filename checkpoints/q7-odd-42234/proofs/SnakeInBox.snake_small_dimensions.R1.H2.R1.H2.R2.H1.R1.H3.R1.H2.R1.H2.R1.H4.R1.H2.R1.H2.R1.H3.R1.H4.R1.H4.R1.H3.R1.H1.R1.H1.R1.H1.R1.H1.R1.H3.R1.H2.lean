import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2466245 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68727060930667) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 3424565) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738222026781) (lf 105565599039546) (lf 35738222026781) (lf 35738222026781)) (lf 132506252353743)) (node (node (lf 270353) (lf 13577312605488510992432) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 3490135) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356162593) (lf 131956697071716) (lf 35738356162593) (lf 35738356162593)) (lf 123709622395033)) (node (node (lf 1253401) (lf 1711436586065690684) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 3441021) (lf 16040452267) (lf 16040452267)) (lf 125908377215173) (lf 140202699612319)) (node (node (lf 10537361557) (lf 3195149) (lf 10537361557) (lf 10537361557)) (node (lf 3422871575) (lf 2080903) (lf 3422871575) (lf 3422871575)) (lf 129207314784459) (lf 6644359207))) (node (node (node (lf 303109) (lf 132507057873125) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3178813) (lf 99517413499043) (lf 99517413499043)) (node (lf 95509714816837451367415836) (lf 123158187999296) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 6107586627)) (node (node (lf 82814444134824463330082835) (lf 141303419347153) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 3473761) (lf 129204361715875) (lf 129204361715875)) (lf 106115691323553) (lf 104576584816600607743361050)) (node (node (lf 88520954912905) (lf 17114718399) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 14362001413) (lf 132503030849709) (lf 132503030849709)) (lf 98530627489893313900199942) (lf 123710025179297)) (node (node (lf 6375858207) (lf 3195157) (lf 6375858207) (lf 6375858207)) (node (lf 8120639529) (lf 16107044881) (lf 8120639529) (lf 8120639529)) (lf 7315628109) (lf 8121032745))) (node (node (node (lf 40134926082057) (lf 9298240007368016167116) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 3227973) (lf 3154452519) (lf 3154452519)) (node (lf 139100905971869) (lf 17047289928) (lf 139100905971869) (lf 139100905971869)) (lf 14295793812)) (node (node (lf 83418980732527781374738436) (lf 811059) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 3211625) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 68725718605901)) (node (node (lf 50029725442067) (lf 141304224686273) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187603) (lf 1105937) (lf 3557187603) (lf 3557187603)) (lf 12101532530700077023240) (lf 876643)) (node (node (lf 53330676293663) (lf 3408159) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614280873) (lf 128653061865496) (lf 136901614280873) (lf 136901614280873)) (lf 7449731147) (lf 136904835899593))) (node (node (node (lf 918828892453732484) (lf 132507192090799) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 3457357) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691405487) (lf 138552827412566) (lf 106115691405487) (lf 106115691405487)) (lf 123709622509781)) (node (node (lf 1237015) (lf 16712016089) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 3539313) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 120409073901723) (lf 3260675) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 14362001415) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 123708011454617) (lf 3457321) (lf 123708011454617) (lf 123708011454617)) (node (lf 94905178124558541550665770) (lf 136350717116456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53331750412365) (lf 59930564976683)))) (node (node (node (node (lf 1204357) (lf 59930565189709) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3359031) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (lf 132506252353737)) (node (node (lf 1319057) (lf 13577312604388730732592) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 3440987) (lf 58827831877675) (lf 58827831877675)) (node (lf 11806208975238779568176) (lf 131957099724906) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8265118743802991411352)) (node (node (lf 18143619751945) (lf 141304224653501) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715651750) (lf 3383707) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670170696942895236) (lf 53332690051153)) (node (node (lf 12684861589) (lf 3326221) (lf 12684861589) (lf 12684861589)) (node (lf 1396146674166186006) (lf 11275477032) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 129207314768067) (lf 1612345847780524070))) (node (node (node (lf 1351813) (lf 139104127639781) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 3375425) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472891) (lf 136352327729216) (lf 139101174472891) (lf 139101174472891)) (lf 46734814781461)) (node (node (lf 84672462880915) (lf 132506789224625) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053937981860438178) (lf 3375461) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 122060489179290)) (node (node (lf 119309428007061) (lf 141304359002361) (lf 119309428007061) (lf 119309428007061)) (node (lf 106114751766697) (lf 15301640197) (lf 106114751766697) (lf 106114751766697)) (lf 963880284776317062) (lf 123709622460577)) (node (node (lf 12819112095) (lf 3227927) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023605) (lf 2080785) (lf 66524816023605) (lf 66524816023605)) (lf 15906480331) (lf 62129454227497))) (node (node (node (lf 110512261243017) (lf 9298226494919463764140) (lf 110512261243017) (lf 110512261243017)) (node (lf 385063) (lf 3375433) (lf 385063) (lf 385063)) (node (lf 9298023808194401632412) (lf 125358553464916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232641470487)) (node (node (lf 99516339626131) (lf 2040023) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 3457387) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 53332555767837)) (node (node (lf 50031738707987) (lf 141303956119745) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 11274616839) (lf 3959840803) (lf 3959840803)) (lf 128107132035271) (lf 7181459491)) (node (node (lf 53330676293657) (lf 3211553) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184537) (lf 17046896664) (lf 136902151184537) (lf 136902151184537)) (lf 14027448523) (lf 136905372803241))) (node (node (node (lf 9961593105864873607174) (lf 140203773485231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 3244369) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200686117023) (lf 128657491050586) (lf 140200686117023) (lf 140200686117023)) (lf 123709622509769)) (node (node (lf 5838675991) (lf 141303956185273) (lf 5838675991) (lf 5838675991)) (node (lf 4228243499) (lf 3473779) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 15033491552) (lf 103916265447573) (lf 103916265447573)) (lf 50032947060803) (lf 129757943210180)) (node (node (lf 8265006124671624741008) (lf 3195179) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105016045559963) (lf 105565196386356) (lf 105016045559963) (lf 105016045559963)) (lf 53331750395977) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1335431) (lf 68727060930661) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3506487) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977629) (lf 131953878499386) (lf 35738221977629) (lf 35738221977629)) (lf 8855446076609906933904)) (node (node (lf 1543675923) (lf 132507192107185) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3162463) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 11806208974138999439392) (lf 136355548954736) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1794139)) (node (node (lf 10330428896601853558792) (lf 16980476092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737416605737) (lf 10201636888) (lf 35737416605737) (lf 35737416605737)) (lf 47833655337027) (lf 1585320401457348688)) (node (node (lf 2214846487) (lf 3260687) (lf 2214846487) (lf 2214846487)) (node (lf 4362543157) (lf 13422362641) (lf 4362543157) (lf 4362543157)) (lf 5436448843) (lf 7584161893))) (node (node (node (lf 188423) (lf 139104127639725) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 3522881) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021037) (lf 117661166649416) (lf 139100906021037) (lf 139100906021037)) (lf 1531270608053633044)) (node (node (lf 29139004465171) (lf 8892402629997261095088) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417261) (lf 3506533) (lf 1417261) (lf 1417261)) (lf 106115288670369) (lf 122060489179290)) (node (node (lf 7969822190145161576596) (lf 141304358969569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 16107044869) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453701) (lf 1153045214564909216)) (node (node (lf 14966579355) (lf 3490073) (lf 14966579355) (lf 14966579355)) (node (lf 35737953443865) (lf 102264782405656) (lf 35737953443865) (lf 35737953443865)) (lf 1062963875027697860) (lf 66528037642313))) (node (node (node (lf 630801) (lf 62129856929871) (lf 630801) (lf 630801)) (node (lf 95668720124038) (lf 3490121) (lf 95668720124038) (lf 95668720124038)) (node (lf 4362592315) (lf 138552693194836) (lf 4362592315) (lf 4362592315)) (lf 1540282755446358038)) (node (node (lf 117108525703317) (lf 991336) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 3342701) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 87421711769747) (lf 9482770506746634698944) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834773) (lf 12482723847) (lf 33538661834773) (lf 33538661834773)) (lf 114912455598217) (lf 59930430971973)) (node (node (lf 106113677910173) (lf 3391779) (lf 106113677910173) (lf 106113677910173)) (node (lf 1116998273120764056) (lf 109962437656616) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 13893198023) (lf 1117024664621449384))) (node (node (node (lf 1302663) (lf 1144046262788145326) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 3424597) (lf 128104984289445) (lf 128104984289445)) (node (lf 1144019871287689390) (lf 17047437402) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 119311441666201)) (node (node (lf 5838725143) (lf 8389615707) (lf 5838725143) (lf 5838725143)) (node (lf 7449600047) (lf 3449251) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 140202833862871)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 101167217803412) (lf 15704580202) (lf 101167217803412) (lf 101167217803412)) (lf 58829979607107) (lf 129757741613220)) (node (node (lf 2885984291) (lf 3457325) (lf 2885984291) (lf 2885984291)) (node (lf 104466222637226) (lf 119858847760436) (lf 104466222637226) (lf 104466222637226)) (lf 101553310987325458780586000) (lf 131407411765419)))) (node (node (node (node (lf 1597603) (lf 68727060930605) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3440955) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 109964048269376) (lf 68723570810925) (lf 68723570810925)) (lf 5704933395)) (node (node (lf 1812127763) (lf 141303419363537) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 3342687) (lf 102815948431523) (lf 102815948431523)) (node (lf 141300197744829) (lf 17047683192) (lf 141300197744829) (lf 141300197744829)) (lf 104576584825608357357961290)) (node (node (lf 119307280507029) (lf 17249067199) (lf 119307280507029) (lf 119307280507029)) (node (lf 91880723694654925561987088) (lf 12885426181) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5839069255) (lf 1585320401457250336)) (node (node (lf 4228112411) (lf 3424531) (lf 4228112411) (lf 4228112411)) (node (lf 4362543145) (lf 15033573472) (lf 4362543145) (lf 4362543145)) (lf 6241787981) (lf 8121098345))) (node (node (node (lf 1237127) (lf 139104396091597) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3457347) (lf 1368103) (lf 1368103)) (node (lf 139101174472885) (lf 128656283091016) (lf 139101174472885) (lf 139101174472885)) (lf 14497259716)) (node (node (lf 46731190542357) (lf 1007715) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 3424615) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 53332555816989)) (node (node (lf 1269787) (lf 141304224751857) (lf 1269787) (lf 1269787)) (node (lf 8855301943827363070096) (lf 16912449541) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12101532530700077023300) (lf 827491)) (node (node (lf 8191210140627843104918) (lf 3244315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703145) (lf 117657945423896) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 108807751488355205353373736))) (node (node (node (lf 1417361) (lf 7449960527) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582308) (lf 3244363) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4362592287) (lf 125358687682646) (lf 4362592287) (lf 4362592287)) (lf 14967054551)) (node (node (lf 7822122132367603810436) (lf 8121024568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 3441009) (lf 15906349229) (lf 15906349229)) (lf 42336097181763) (lf 53332690034767)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638464533) (lf 13422362631) (lf 31339638464533) (lf 31339638464533)) (lf 128107668971721) (lf 13134568226422340206628)) (node (node (lf 123708011454623) (lf 3326245) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638710399003) (lf 123156577386536) (lf 34638710399003) (lf 34638710399003)) (lf 16040714439) (lf 1925227))) (node (node (node (lf 1695903) (lf 62129856946225) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 3359063) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (lf 136903762026697)) (node (node (lf 711652314142883974) (lf 8255135803) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819243183) (lf 3219847) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 6241361941) (lf 3227913) (lf 6241361941) (lf 6241361941)) (node (lf 4228325415) (lf 16644104312) (lf 4228325415) (lf 4228325415)) (lf 120410416455883) (lf 7449944135)) (node (node (lf 87650737709102135901454371) (lf 3244337) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104466155389082) (lf 131953475846196) (lf 104466155389082) (lf 104466155389082)) (lf 123709085573325) (lf 129758144315562))))) (node (node (node (node (node (lf 548883) (lf 62129722712141) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3473717) (lf 1351717) (lf 1351717)) (node (lf 68723839311931) (lf 109963645616186) (lf 68723839311931) (lf 68723839311931)) (lf 123709085556937)) (node (node (lf 401425) (lf 111225344864161882050265136) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 3539287) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738222010417) (lf 136354743648356) (lf 35738222010417) (lf 35738222010417)) (lf 136904298930329)) (node (node (lf 18143619768341) (lf 1711436586065559612) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 3473789) (lf 12819226791) (lf 12819226791)) (lf 125908377247941) (lf 8265145767599913156766)) (node (node (lf 12684861595) (lf 3244301) (lf 12684861595) (lf 12684861595)) (node (lf 4228177943) (lf 10200743953) (lf 4228177943) (lf 4228177943)) (lf 120410416439491) (lf 7449665575))) (node (node (node (lf 565253) (lf 139104396091627) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 3277117) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187765) (lf 125357211287616) (lf 106115557187765) (lf 106115557187765)) (lf 6107586579)) (node (node (lf 10134659219) (lf 132507057660081) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 3490145) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744817) (lf 104576584825607806998102042)) (node (node (lf 101715631349909) (lf 17114587327) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 14362386518) (lf 106114751783081) (lf 106114751783081)) (lf 113812943986883) (lf 141302345490641)) (node (node (lf 86441664369572614550798358) (lf 3227925) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639513) (lf 16643981329) (lf 8120639513) (lf 8120639513)) (lf 100344827939109294114947140) (lf 7047028777))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007368016167084) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 335911) (lf 3342661) (lf 335911) (lf 335911)) (node (lf 7084401006900703232156) (lf 117661971955796) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 118761551593620)) (node (node (lf 86321931657363) (lf 679987) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 3359083) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 68725718605853)) (node (node (lf 50031738724379) (lf 141304224555201) (lf 50031738724379) (lf 50031738724379)) (node (lf 483379) (lf 1187975) (lf 483379) (lf 483379)) (lf 12101532530700077006856) (lf 811075)) (node (node (lf 35736342732825) (lf 3490079) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614280857) (lf 131951596797976) (lf 136901614280857) (lf 136901614280857)) (lf 6375989319) (lf 136904835899561))) (node (node (node (lf 385055) (lf 140203907735759) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 3490125) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691405471) (lf 17047404630) (lf 106115691405471) (lf 106115691405471)) (lf 119311441764553)) (node (node (lf 1677910035) (lf 16712016057) (lf 1677910035) (lf 1677910035)) (node (lf 4228259887) (lf 3359091) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 52232909938719)) (node (node (lf 120409073868947) (lf 3293443) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 14362402902) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 7084274890716363292816) (lf 3506473) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 94905178124558541550665754) (lf 138549740404776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53331750412361) (lf 109412288176133265261609034)))) (node (node (node (node (lf 1335429) (lf 59930565189677) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 3408183) (lf 55528357404707) (lf 55528357404707)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (lf 8265082710607389065360)) (node (node (lf 1450129) (lf 132507192107241) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 3490139) (lf 58827831894059) (lf 58827831894059)) (node (lf 11806208975238779568160) (lf 136355146301546) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9150593986187843240088)) (node (node (lf 84626873552489231146975240) (lf 17181941996) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450033) (lf 1089543) (lf 1450033) (lf 1450033)) (lf 8412670172895966150788) (lf 53332690051105)) (node (node (lf 846764701413228692) (lf 3162383) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1396149973103722518) (lf 12080021521) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 981897982156300482) (lf 1612349146718060582))) (node (node (node (lf 1613957) (lf 130307900350669) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3408193) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399665325) (lf 138551351017536) (lf 103916399665325) (lf 103916399665325)) (lf 51132995510293)) (node (node (lf 1220629) (lf 141303419117745) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 3391845) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557105825) (lf 14899962010)) (node (node (lf 101715631349897) (lf 141304359002353) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833321) (lf 15301910628) (lf 132503030833321) (lf 132503030833321)) (lf 963883583378350214) (lf 141302345375905)) (node (node (lf 14966595743) (lf 3375385) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 2080913) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 66527500738633))) (node (node (node (lf 6198790635083801870468) (lf 9298240007367613317292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 3408201) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298010295745849426076) (lf 128657088397396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 47834326425623)) (node (node (lf 117108525670547) (lf 2089175) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992683) (lf 3506539) (lf 12684992683) (lf 12684992683)) (lf 6644359235) (lf 68725987057741)) (node (node (lf 10404224882845128286226) (lf 141303419248833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 11275395112) (lf 3959840787) (lf 3959840787)) (lf 128107668906183) (lf 1876069)) (node (node (lf 87045020344130017658339344) (lf 3244321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614182553) (lf 98967321215016) (lf 136901614182553) (lf 136901614182553)) (lf 14027448519) (lf 132506789159081))) (node (node (node (lf 1302673) (lf 1144046262788374734) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 3342673) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866543) (lf 131956025983066) (lf 140200551866543) (lf 140200551866543)) (lf 136904298930391)) (node (node (lf 2080563219) (lf 136904835801273) (lf 2080563219) (lf 2080563219)) (node (lf 7449468971) (lf 3506547) (lf 7449468971) (lf 7449468971)) (lf 97926090784102505085681668) (lf 140202833862875)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 15301640199) (lf 103915996881045) (lf 103915996881045)) (lf 58829040083011) (lf 129757943210148)) (node (node (lf 8265006124671490523280) (lf 3244331) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103916399583387) (lf 109963242962996) (lf 103916399583387) (lf 103916399583387)) (lf 62127843418185) (lf 109412288167125515646877738)))) (node (node (node (node (lf 1597575) (lf 62129722662989) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3522871) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 136351925076026) (lf 68723839311925) (lf 68723839311925)) (lf 5839167571)) (node (node (lf 1812111379) (lf 141303419363561) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 3211615) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 106115691421881) (lf 138554572243056) (lf 106115691421881) (lf 106115691421881)) (lf 52233044189259)) (node (node (lf 10330428900450345598984) (lf 140754468831420) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62125695672361) (lf 11275378728) (lf 62125695672361) (lf 62125695672361)) (lf 4899528771) (lf 12986944728738600452128)) (node (node (lf 4228128799) (lf 3293455) (lf 4228128799) (lf 4228128799)) (node (lf 3825639465) (lf 13422960712) (lf 3825639465) (lf 3825639465)) (lf 5167996997) (lf 8121032805))) (node (node (node (lf 319495) (lf 139104396091621) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 3547567) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021021) (lf 119860189937736) (lf 139100906021021) (lf 139100906021021)) (lf 12544200348022960848916)) (node (node (lf 46731190509587) (lf 9445818464107209818288) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 3539301) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 53332555817045)) (node (node (lf 7969822186296669536392) (lf 141304358904033) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 16107217008) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57729259987013) (lf 1153045214564843680)) (node (node (lf 12819095703) (lf 3522841) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023593) (lf 105563317338136) (lf 66524816023593) (lf 66524816023593)) (lf 1695823) (lf 66528037642281))) (node (node (node (lf 630813) (lf 62129856929839) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3539273) (lf 1384489) (lf 1384489)) (node (lf 35738356244527) (lf 17047388244) (lf 35738356244527) (lf 35738356244527)) (lf 1540278906820018198)) (node (node (lf 117110136316053) (lf 8121024568) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 3285391) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 102815008792731) (lf 9482770504547611443392) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 12483354682) (lf 29140480991253) (lf 29140480991253)) (lf 128107668906181) (lf 57731139018789)) (node (node (lf 123705863954589) (lf 3178789) (lf 123705863954589) (lf 123705863954589)) (node (lf 1116994424494424216) (lf 116559507521576) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14966972619) (lf 1080992018976014504))) (node (node (node (lf 1433735) (lf 1144045712696787118) (lf 1433735) (lf 1433735)) (node (lf 101716705222793) (lf 3473749) (lf 101716705222793) (lf 101716705222793)) (node (lf 1144019871287689374) (lf 125359358771296) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 123709622493385)) (node (node (lf 84023517438318590189256710) (lf 8389615675) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91277957943850287122169894) (lf 3162491) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111478853827) (lf 123710025162911)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (node (lf 103366241058964) (lf 16107044871) (lf 103366241058964) (lf 103366241058964)) (lf 12175256455500821782594) (lf 7449944163)) (node (node (lf 6644080675) (lf 3457327) (lf 6644080675) (lf 6644080675)) (node (lf 104466222637210) (lf 123157382692916) (lf 104466222637210) (lf 104466222637210)) (lf 101553901283135817486237712) (lf 130857723322570)))) (node (node (node (node (lf 873787397950718084) (lf 68726792429645) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3473723) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570810909) (lf 116561118134336) (lf 68723570810909) (lf 68723570810909)) (lf 6107619411)) (node (node (lf 3422740499) (lf 132507191877809) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 3375457) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115691389105) (lf 17047715964) (lf 106115691389105) (lf 106115691389105)) (lf 104575551798932480008470554)) (node (node (lf 119307817394327) (lf 141304358887647) (lf 119307817394327) (lf 119307817394327)) (node (lf 91882494582086001678942224) (lf 12885991488) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 47834057990211) (lf 1585320401323032608)) (node (node (lf 6375596059) (lf 3490067) (lf 6375596059) (lf 6375596059)) (node (lf 4362543129) (lf 15301640209) (lf 4362543129) (lf 4362543129)) (lf 7315529805) (lf 7584161865))) (node (node (node (lf 1368199) (lf 139104396091565) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 3490115) (lf 2751782947) (lf 2751782947)) (node (lf 139101174472877) (lf 131954818023496) (lf 139101174472877) (lf 139101174472877)) (lf 118761551593620)) (node (node (lf 46732801155093) (lf 1007699) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 3457383) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 51133398294605)) (node (node (lf 32437673631771) (lf 141304224751841) (lf 32437673631771) (lf 32437673631771)) (node (lf 434227) (lf 16912523388) (lf 434227) (lf 434227)) (lf 12101424440460528091144) (lf 7181475939)) (node (node (lf 1318945) (lf 3277083) (lf 1318945) (lf 1318945)) (node (lf 106115288703129) (lf 119856968712216) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 136905372803301))) (node (node (node (lf 1417373) (lf 7449960495) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3260747) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4228341807) (lf 128657222615126) (lf 4228341807) (lf 4228341807)) (lf 14564384919)) (node (node (lf 7822230218758660702340) (lf 17249018089) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8707709976289488486564) (lf 3457393) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734143692867) (lf 53332690034719)) (node (node (lf 120409073885339) (lf 3195139) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 13422878792) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769540) (lf 13134550210374361710628)) (node (node (lf 106113677893785) (lf 3375401) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064487963) (lf 125355600674856) (lf 33539064487963) (lf 33539064487963)) (lf 16040845519) (lf 61030211084363))) (node (node (node (lf 1695919) (lf 62129856716849) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 3408215) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738356260913) (lf 138553498501216) (lf 35738356260913) (lf 35738356260913)) (lf 119311307448473)) (node (node (lf 963853893275631750) (lf 13946297033705294348346) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16040468655) (lf 3375485) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 140202699612375)) (node (node (lf 6241624093) (lf 3293449) (lf 6241624093) (lf 6241624093)) (node (lf 4228325399) (lf 16912449543) (lf 4228325399) (lf 4228325399)) (lf 129206509478091) (lf 7047012391)) (node (node (lf 11208532131) (lf 3309873) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 136351522422836) (lf 1548349) (lf 1548349)) (lf 132505178595533) (lf 130857655943338))))) (node (node (node (node (node (lf 548899) (lf 62129722712109) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3506485) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064504365) (lf 116560715481146) (lf 33539064504365) (lf 33539064504365)) (lf 132505178579145)) (node (node (lf 663569) (lf 13577312605488510795824) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 3359067) (lf 1400875) (lf 1400875)) (node (lf 35738222010401) (lf 138553766936676) (lf 35738222010401) (lf 35738222010401)) (lf 136903761928345)) (node (node (lf 18143619768329) (lf 14020088513050138345532) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 3506557) (lf 16040452263) (lf 16040452263)) (lf 7822338331541218279556) (lf 9371954918370892693662)) (node (node (lf 10805813397) (lf 3260685) (lf 10805813397) (lf 10805813397)) (node (lf 1396149973103820838) (lf 10201735192) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 129206509461699) (lf 1612349146718289990))) (node (node (node (lf 1122437) (lf 132507057873101) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 3277119) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187757) (lf 128655746220096) (lf 106115557187757) (lf 106115557187757)) (lf 1744981)) (node (node (lf 10403094675) (lf 141303419314385) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 3514795) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 122610245001371)) (node (node (lf 119307817394325) (lf 140203773386943) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849705) (lf 15033171973) (lf 132503030849705) (lf 132503030849705)) (lf 118210990497987) (lf 123710025113761)) (node (node (lf 10805829787) (lf 3277077) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542185) (lf 16644186232) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139) (lf 66528037642341))) (node (node (node (lf 79791760533807327459983364) (lf 8855504637150434525356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 3211591) (lf 3154436131) (lf 3154436131)) (node (lf 9298023808194401697964) (lf 119860995244116) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1761367)) (node (node (lf 99516071190675) (lf 1666398938913718322) (lf 99516071190675) (lf 99516071190675)) (node (lf 90673421238059478307651620) (lf 3391851) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033730115) (lf 53332555767885)) (node (node (lf 32437673615379) (lf 141303956250849) (lf 32437673615379) (lf 32437673615379)) (node (lf 417827) (lf 10200743943) (lf 417827) (lf 417827)) (lf 128106595147973) (lf 811043)) (node (node (lf 53328528777241) (lf 3522847) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288604825) (lf 136349643374616) (lf 106115288604825) (lf 106115288604825)) (lf 7449731143) (lf 128108474212521))) (node (node (node (lf 647199) (lf 140203907735727) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 3178833) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117051) (lf 123159932829786) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043093)) (node (node (lf 47830433718291) (lf 16711884985) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 3391859) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 12913153249393756454942)) (node (node (lf 837756402579759250) (lf 3326211) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 14630469639) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 8264866511433774596240) (lf 3522857) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 94905178124558541550600218) (lf 17047027752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62127843434569) (lf 109412288176133265261609002)))) (node (node (node (node (lf 1597573) (lf 68726792478797) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3424567) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860061) (lf 125356808634426) (lf 68723570860061) (lf 68723570860061)) (lf 8855378520966094717072)) (node (node (lf 1712273) (lf 141303419363565) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 3539291) (lf 58827831861283) (lf 58827831861283)) (node (lf 11806208975238779502624) (lf 138554169589866) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 9150562459341049888920)) (node (node (lf 10330320810210796666888) (lf 140754468831420) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62125695688745) (lf 1089553) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172896167501956) (lf 53332689952801)) (node (node (lf 1302559) (lf 3211535) (lf 1302559) (lf 1302559)) (node (lf 1396149972701069334) (lf 12080783412) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1053955576194228418) (lf 1612349146315407398))) (node (node (node (lf 1105927) (lf 130307900350637) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 3440961) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665309) (lf 17047224384) (lf 103916399665309) (lf 103916399665309)) (lf 1531274456545771588)) (node (node (lf 29138736029715) (lf 9445818464107210014928) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 3424613) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728433) (lf 122060489179290)) (node (node (lf 6789122479188201341064) (lf 141304359002337) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 15704342533) (lf 132504104607917) (lf 132504104607917)) (lf 963883583311200390) (lf 1153045214564909264)) (node (node (lf 10671579287) (lf 3408153) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 92369177608216) (lf 66524279119913) (lf 66524279119913)) (lf 15906513101) (lf 66527500738601))) (node (node (node (lf 7379382255801213173892) (lf 1957999) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92370185240710) (lf 3424585) (lf 92370185240710) (lf 92370185240710)) (node (lf 9298023808193998979228) (lf 131955623329876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52232641372183)) (node (node (lf 117110136283283) (lf 17047683286) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 3539307) (lf 15906218155) (lf 15906218155)) (lf 97322144410151951708749891) (lf 68725987057693)) (node (node (lf 10404368998033204142098) (lf 9482770506747171700928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 12080021511) (lf 1482805) (lf 1482805)) (lf 119311039013061) (lf 59930162520133)) (node (node (lf 87046200935750735069642768) (lf 3277089) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864792845361676440) (lf 102265856147496) (lf 864792845361676440) (lf 864792845361676440)) (lf 14966989007) (lf 136904835670185))) (node (node (node (lf 1433745) (lf 1144046262788374702) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 3375445) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866527) (lf 136354072559706) (lf 140200551866527) (lf 140200551866527)) (lf 123709622509721)) (node (node (lf 47830836371475) (lf 1153058409375531192) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243495) (lf 3539315) (lf 4228243495) (lf 4228243495)) (lf 97926681079912863791333380) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524836) (lf 15301927012) (lf 103366442524836) (lf 103366442524836)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 1335331) (lf 3260715) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 116560312827956) (lf 105015911211163) (lf 105015911211163)) (lf 62128917192781) (lf 131407546245323)))) (node (node (node (node (lf 1335443) (lf 62129722662957) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3359035) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311917) (lf 138550948364346) (lf 68723839311917) (lf 68723839311917)) (lf 6107603027)) (node (node (lf 3422724115) (lf 132507192074449) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 3244383) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691421873) (lf 17047617648) (lf 106115691421873) (lf 106115691421873)) (lf 51133398278219)) (node (node (lf 10330428900450345582600) (lf 17249067247) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62126769446957) (lf 12080685108) (lf 62126769446957) (lf 62126769446957)) (lf 47834058006599) (lf 1585320401457348640)) (node (node (lf 6375612447) (lf 3326223) (lf 6375612447) (lf 6375612447)) (node (lf 3825639449) (lf 14362001425) (lf 3825639449) (lf 3825639449)) (lf 6241755211) (lf 7047258185))) (node (node (node (lf 581639) (lf 132507057823949) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3391811) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138605) (lf 123158724870216) (lf 106115557138605) (lf 106115557138605)) (lf 1531274456545656852)) (node (node (lf 46732801122323) (lf 9445818464106941382832) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 3359079) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 53332555817037)) (node (node (lf 7969822190145161576584) (lf 141304358904001) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497320592) (lf 16643981317) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 40136939708425) (lf 9445746397715736690848)) (node (node (lf 14966579351) (lf 3162395) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023577) (lf 109961363914776) (lf 66524816023577) (lf 66524816023577)) (lf 5436465227) (lf 62129453998121))) (node (node (node (lf 630829) (lf 7584211023) (lf 630829) (lf 630829)) (node (lf 57727112241189) (lf 3162443) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244511) (lf 119861129461846) (lf 35738356244511) (lf 35738356244511)) (lf 1540282755446259734)) (node (node (lf 117110136348821) (lf 991288) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 3375473) (lf 12684992677) (lf 12684992677)) (lf 111063963566275) (lf 1826911)) (node (node (lf 120407194837147) (lf 9482761497348356702400) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286629) (lf 12885426183) (lf 33538930286629) (lf 33538930286629)) (lf 119310502109321) (lf 59930162274341)) (node (node (lf 106113677910169) (lf 3227941) (lf 106113677910169) (lf 106113677910169)) (node (lf 1116998273120665752) (lf 117659019165736) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040714443) (lf 1117020815994978472))) (node (node (node (lf 1695879) (lf 1974385) (lf 1695879) (lf 1695879)) (node (lf 128105521225897) (lf 3490133) (lf 128105521225897) (lf 128105521225897)) (node (lf 1144019871287591070) (lf 128657893703776) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 136904298930389)) (node (node (lf 87421443301523) (lf 8255266907) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 3187075) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 140202833862863)) (node (node (lf 6241394717) (lf 3178761) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163456660) (lf 16107233392) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175328513094859710530) (lf 7047241799)) (node (node (lf 2886000675) (lf 3178801) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844155546) (lf 125356405981236) (lf 855787295844155546) (lf 855787295844155546)) (lf 101553901350691461298487312) (lf 130857723322538)))) (node (node (node (node (lf 73733) (lf 68726792429613) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 3506491) (lf 99517145063587) (lf 99517145063587)) (node (lf 95507501207548606221221916) (lf 117660629778496) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5839151171)) (node (node (lf 3422773267) (lf 141303419347177) (lf 3422773267) (lf 3422773267)) (node (lf 129205167038635) (lf 3408225) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389089) (lf 104576584825608357357961242)) (node (node (lf 119307280507017) (lf 141304358756543) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526761) (lf 13422862408) (lf 97318524526761) (lf 97318524526761)) (lf 5839052867) (lf 123710025179345)) (node (node (lf 4228112407) (lf 3522835) (lf 4228112407) (lf 4228112407)) (node (lf 8120705081) (lf 15302008932) (lf 8120705081) (lf 8120705081)) (lf 6241755205) (lf 7584161833))) (node (node (node (lf 1630343) (lf 139104127590605) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 3178821) (lf 2751782947) (lf 2751782947)) (node (lf 139101174472861) (lf 136352864600136) (lf 139101174472861) (lf 139101174472861)) (lf 14497259668)) (node (node (lf 46732801187861) (lf 1007667) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 3506535) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 68725718605909)) (node (node (lf 50029859676187) (lf 141304224751809) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959857203) (lf 2080773) (lf 3959857203) (lf 3959857203)) (lf 99135754491495030974873608) (lf 6778806339)) (node (node (lf 35736342749213) (lf 3391773) (lf 35736342749213) (lf 35736342749213)) (node (lf 136902151184565) (lf 123155503644696) (lf 136902151184565) (lf 136902151184565)) (lf 5302214727) (lf 132506789388489))) (node (node (node (lf 1679517) (lf 140203907735787) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3293515) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4228341791) (lf 131955757547606) (lf 4228341791) (lf 4228341791)) (lf 14430036119)) (node (node (lf 7822230220957683957892) (lf 17249018073) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 3482023) (lf 1433647) (lf 1433647)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 14227767303) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7969930299079227113608) (lf 13134568224772871192612)) (node (node (lf 123705863938201) (lf 3408169) (lf 123705863938201) (lf 123705863938201)) (node (lf 67624059232299) (lf 128654135607336) (lf 67624059232299) (lf 67624059232299)) (lf 8781650092566125297862) (lf 59930565173323))) (node (node (node (lf 927837191354318982) (lf 62129722499121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 3424599) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356260897) (lf 17047486560) (lf 35738356260897) (lf 35738356260897)) (lf 136903762026649)) (node (node (lf 963857191877664902) (lf 2072701) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11745452199) (lf 3391869) (lf 11745452199) (lf 11745452199)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 85837127663781805736280084) (lf 3326217) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825524759) (lf 16912539772) (lf 3825524759) (lf 3825524759)) (lf 120410282221763) (lf 7449894983)) (node (node (lf 11476967587) (lf 3375413) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026805) (lf 138550545711156) (lf 35738222026805) (lf 35738222026805)) (lf 123709085573321) (lf 1941613))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 68726792478821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3522869) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504349) (lf 117660227125306) (lf 33539064504349) (lf 33539064504349)) (lf 132506252353741)) (node (node (lf 1187977) (lf 13577312605488242360368) (lf 1187977) (lf 1187977)) (node (lf 32438747504683) (lf 3391835) (lf 32438747504683) (lf 32438747504683)) (node (lf 96716463925156082222497824) (lf 17047519332) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 9150593986187843240136)) (node (node (lf 31338296188951) (lf 1711436585126035516) (lf 31338296188951) (lf 31338296188951)) (node (lf 16040583343) (lf 3539325) (lf 16040583343) (lf 16040583343)) (lf 8412634141899923931268) (lf 1843297)) (node (node (lf 12684894365) (lf 3293453) (lf 12684894365) (lf 12684894365)) (node (lf 1396149973103820822) (lf 11274616849) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 129207314800843) (lf 1612349146718289958))) (node (node (node (lf 1220741) (lf 132507057873069) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3350935) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187741) (lf 131954281152576) (lf 106115557187741) (lf 106115557187741)) (lf 51132995624981)) (node (node (lf 10403111059) (lf 141303419314353) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 3539297) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 14899962058)) (node (node (lf 119307280490633) (lf 1153061708313116862) (lf 119307280490633) (lf 119307280490633)) (node (lf 132504104607919) (lf 15033475168) (lf 132504104607919) (lf 132504104607919)) (lf 118211393167559) (lf 141302345490593)) (node (node (lf 10805829783) (lf 3211543) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542169) (lf 16912449553) (lf 35737953542169) (lf 35737953542169)) (lf 13758980293) (lf 62129454227529))) (node (node (node (lf 79791760605864921497911300) (lf 9298240007368015970476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 319523) (lf 3342663) (lf 319523) (lf 319523)) (node (lf 9298023808194401697948) (lf 123159530176596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 52232641470535)) (node (node (lf 117108257235091) (lf 2089209) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 3441003) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 68725987057749)) (node (node (lf 50031738740763) (lf 141303956250817) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 10201653272) (lf 417811) (lf 417811)) (lf 119311039013063) (lf 7181459523)) (node (node (lf 53330676293661) (lf 3178785) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184553) (lf 138548666662936) (lf 136902151184553) (lf 136902151184553)) (lf 7449862223) (lf 136905372803273))) (node (node (node (lf 647215) (lf 140203773485263) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 3211601) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200686117039) (lf 125358956118106) (lf 140200686117039) (lf 140200686117039)) (lf 119311441764505)) (node (node (lf 47830836387863) (lf 141303956185305) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 3424627) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 123710025195735)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 15033171975) (lf 103916265447589) (lf 103916265447589)) (lf 1663051) (lf 130307497435301)) (node (node (lf 8265006124671624773776) (lf 3162411) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 94905178115550791936065562) (lf 102266661453876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 62128917192783) (lf 109411845445267746617638954)))) (node (node (node (node (lf 1204359) (lf 68726792478765) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3473719) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 128655343566906) (lf 35738221977645) (lf 35738221977645)) (lf 8855446076609906966672)) (node (node (lf 1204243) (lf 132507192107217) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 3277149) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 11806208975238511067168) (lf 17047568490) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9150593986187843141784)) (node (node (lf 10330428900450345598996) (lf 17181941948) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446959) (lf 1187973) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 53332555735073)) (node (node (lf 2214846491) (lf 3244303) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 12885426193) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 1908841))) (node (node (node (lf 73735) (lf 139104127639757) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 3473729) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021045) (lf 116561655005256) (lf 139100906021045) (lf 139100906021045)) (lf 1531274456545771540)) (node (node (lf 46730922074131) (lf 9445818464107210014896) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 3457381) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728417) (lf 14698496154)) (node (node (lf 7969714099905612644488) (lf 141304359002305) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 15704563818) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 1013431976446263456)) (node (node (lf 12819095707) (lf 3424537) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 98966247473176) (lf 66524279119897) (lf 66524279119897)) (lf 15906480325) (lf 57731139051561))) (node (node (node (lf 7379454313395251101828) (lf 7584211051) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95668787273862) (lf 3457353) (lf 95668787273862) (lf 95668787273862)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 1540282755446358086)) (node (node (lf 99516339658901) (lf 2039929) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 3309933) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 10404369013426501156891) (lf 9482770506747171569856) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661834789) (lf 12080701492) (lf 33538661834789) (lf 33538661834789)) (lf 128107132035269) (lf 59930162520101)) (node (node (lf 87046201075363972919820304) (lf 3326241) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1116998273120764072) (lf 105564391079976) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 16040730831) (lf 1117024664621449416))) (node (node (node (lf 1695889) (lf 1080995317913600174) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 3391829) (lf 101716705222821) (lf 101716705222821)) (node (lf 864796144299262110) (lf 138553095848026) (lf 864796144299262110) (lf 864796144299262110)) (lf 136903762043081)) (node (node (lf 5838659603) (lf 8389615723) (lf 5838659603) (lf 5838659603)) (node (lf 7449468967) (lf 3252619) (lf 7449468967) (lf 7449468967)) (lf 97926681115943859833552900) (lf 123710025162959)) (node (node (lf 6241361947) (lf 3514795) (lf 6241361947) (lf 6241361947)) (node (lf 103366442524820) (lf 15704342535) (lf 103366442524820) (lf 103366442524820)) (lf 58829979639883) (lf 127558718357668)) (node (node (lf 2617548835) (lf 3309867) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844155546) (lf 117659824472116) (lf 855787295844155546) (lf 855787295844155546)) (lf 62128917192777) (lf 130307900137643)))) (node (node (node (node (lf 1597587) (lf 68727060930637) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3391803) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311901) (lf 17047175226) (lf 68723839311901) (lf 68723839311901)) (lf 5704933443)) (node (node (lf 5570207763) (lf 132507192074417) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 3318163) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691421857) (lf 138555109113976) (lf 106115691421857) (lf 106115691421857)) (lf 51133398278171)) (node (node (lf 88520954929301) (lf 17249067231) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 12483338298) (lf 62126769446953) (lf 62126769446953)) (lf 5302198343) (lf 12986944728738600452128)) (node (node (lf 2080595991) (lf 3391763) (lf 2080595991) (lf 2080595991)) (node (lf 8120639541) (lf 14630469649) (lf 8120639541) (lf 8120639541)) (lf 5436448837) (lf 7047258153))) (node (node (node (lf 1122439) (lf 132507057823917) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3424579) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138589) (lf 125357748158536) (lf 106115557138589) (lf 106115557138589)) (lf 119311307415701)) (node (node (lf 29139004497941) (lf 9445818463007429755056) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 3408231) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 68725987057755)) (node (node (lf 7969822190145161560200) (lf 141304358772929) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827497287824) (lf 16644087928) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 44535120437257) (lf 1153045214162190496)) (node (node (lf 14966841503) (lf 3195163) (lf 14966841503) (lf 14966841503)) (node (lf 66524279021593) (lf 116558433779736) (lf 66524279021593) (lf 66524279021593)) (lf 5436465223) (lf 66527500509225))) (node (node (node (lf 9887797121271134814212) (lf 7584210991) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 3195211) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4362592303) (lf 123159664394326) (lf 4362592303) (lf 4362592303)) (lf 12617996332616565440534)) (node (node (lf 6641530511650192507012) (lf 8121024568) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 3408241) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 53332690034775)) (node (node (lf 102814874558611) (lf 3162371) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286613) (lf 12886007872) (lf 33538930286613) (lf 33538930286613)) (lf 128106595131529) (lf 13134568226422340206660)) (node (node (lf 123705863954585) (lf 3309861) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 119858042454056) (lf 1531963) (lf 1531963)) (lf 14966972615) (lf 1117024664621220008))) (node (node (node (lf 1433759) (lf 62129856946257) (lf 1433759) (lf 1433759)) (node (lf 128104984289417) (lf 3539285) (lf 128104984289417) (lf 128104984289417)) (node (lf 1144019321196232862) (lf 131956428636256) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 123709622493337)) (node (node (lf 118208171548823) (lf 8255266875) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 3195259) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 140202833862815)) (node (node (lf 4093878293) (lf 3211529) (lf 4093878293) (lf 4093878293)) (node (lf 3825623063) (lf 16643981319) (lf 3825623063) (lf 3825623063)) (lf 12175328519692063703115) (lf 7047241767)) (node (node (lf 6644129827) (lf 3211569) (lf 6644129827) (lf 6644129827)) (node (lf 103366643761306) (lf 128654940913716) (lf 103366643761306) (lf 103366643761306)) (lf 114912858317001) (lf 1071986469458493610)))) (node (node (node (node (lf 172037) (lf 110016382146554406048989228) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 3522875) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714830349899919622172) (lf 119859653066816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 5839151123)) (node (node (lf 5570256915) (lf 132507057856721) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 3440993) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744825) (lf 104576584825608357357895706)) (node (node (lf 119309428007063) (lf 17114718431) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783085) (lf 14228168788) (lf 106114751783085) (lf 106114751783085)) (lf 5839118407) (lf 141302345490649)) (node (node (lf 6375596055) (lf 3178773) (lf 6375596055) (lf 6375596055)) (node (lf 3825541145) (lf 15704342545) (lf 3825541145) (lf 3825541145)) (lf 7315497029) (lf 8121032777))) (node (node (node (lf 1122313) (lf 139104127590573) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 3195205) (lf 3154452519) (lf 3154452519)) (node (lf 139100905971885) (lf 138551887888456) (lf 139100905971885) (lf 139100905971885)) (lf 118761551593620)) (node (node (lf 83417800140907063963435012) (lf 811091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 3539303) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 51133398294557)) (node (node (lf 32437539397651) (lf 141304224686305) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187619) (lf 2080901) (lf 3557187619) (lf 3557187619)) (lf 12101532526851584983048) (lf 6778806307)) (node (node (lf 35736342749209) (lf 3490077) (lf 35736342749209) (lf 35736342749209)) (node (lf 101716973658265) (lf 125354526933016) (lf 101716973658265) (lf 101716973658265)) (lf 6375989323) (lf 132506789388457))) (node (node (node (lf 1679533) (lf 132507192090831) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3342667) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11732417495893935505438) (lf 136353804124246) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 999917878962077846)) (node (node (lf 7822230220957885309060) (lf 17249018041) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719403) (lf 3506545) (lf 3288719403) (lf 3288719403)) (lf 46734412128323) (lf 53332690001951)) (node (node (lf 120407194820755) (lf 3227907) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 14228185172) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560226109437932765320) (lf 13134568226422339960868)) (node (node (lf 123708011454621) (lf 3424553) (lf 123708011454621) (lf 123708011454621)) (node (lf 94902964506261946789871642) (lf 131952670539816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1712209) (lf 59930565173291))) (node (node (node (lf 139273) (lf 13577312605488510992464) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 3473751) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356228129) (lf 128658162139236) (lf 35738356228129) (lf 35738356228129)) (lf 136904298930377)) (node (node (lf 963857191810515078) (lf 1711436586065690716) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226795) (lf 3416479) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 10805813403) (lf 3178765) (lf 10805813403) (lf 10805813403)) (node (lf 4228276263) (lf 2080775) (lf 4228276263) (lf 4228276263)) (lf 129206375243971) (lf 7449894951)) (node (node (lf 11476983971) (lf 3391797) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026797) (lf 17047126068) (lf 35738222026797) (lf 35738222026797)) (lf 132505178595529) (lf 62129722712165))))))
set_option maxRecDepth 524288 in
private def p2466245 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x357e01180211abd371628087689b8720e445b4dc1906a22da6d7c8391b5d36fe4b58a009b7b25ac5384dbb8e721e126dcc7390f1136de55589dc9b6b0c0c03e4a219b6628aa20fca21083d36ce57f89fe9b631e7c46b4aab95fe2aaa6d7c83b00c136b666d89da93632a944d84dab89fa18e26d4ca09161228a24dacaf51369369e0db8474936f2be44db4da58872243a6d1c32f0979368621783f29b3f140c3208d9d86d61dc26cdc023003e365a6ccc22b0f8a1daa6cbc6130c612786201890292db25b44f04d95918a27f45848ae29b2713dc31c4d91907e0182590c8c91641363e19784ba9b1b2bfc57e4d8b99b627f26c4c465199125a64b48ab69b0f1e8446b4d858f26235a6c1c32f097d36061dc836c940f25c45034d7f878e35f61978280887710ec030496f92de29d26bdc631155f2abc56e8a729af30d846bbca751aeb2a945024d73949635c657f8a6e9adf343c5014d6d8a0218e26b5c3b91ad308ac13d4d6784560db26b2c5010edd358e35b89029ac3145c3c24d5f8e721d6a50ac97314293576497890a9ab725bc5284d59905224326abc8331215355628f864f0b8e1e126a9c93f1215354630d86e11a9f147c3274d4d925e10e44864d4b8a3e1d0442c878493db26ec56989ec9a930cf4204835c9a8f0cec1c9824306c21e244fe8d4596122ad26a1c4e70eb5350639c87589a7f0b7c1474d3d898a164c2b984ed1a77295457a8a3c9a731dbc3b585af106e018269bc76f0ed616bc2824d35854a1fea694c73b0ffe1f92692c73b100e1f8a680cafb15872c245614cd78b520b340304cd199ae31d447a88ef18ca31ec6928cd119ae31d468088f50d563192692cd0119ae31d447a8c650d56335c63a88ef18f610a46108d011a4a31f41f48927118e24ac6944d0199ae31d447a8c651a02056c63e8b9911de31ec5938d350862018469b84291216308446388391a5331e46948c769a6f245c63e4d3599ae31d447a8c651a0223bc63d8cd199a22442680ccd718ea23bc63d8c7d164e2e6447a8c6516d23404235891707e6242c219843100c234ce2d486ae9a4b31f448f8d249a630e443c888b9062e090c1098d278f0e096455a8b0913b5349666b8c7518fa23d46328b9916d2349c6978d249a4f335c63a88f518ca349c697c5d50d4d34a666b8c7511de31ec2178cef99de2fca693ccd718ea31f44778c7b11ea31945cc8b271a52349c2198061122a34b63538d2b8b52242a693ccd718ea23d46328b9916d20fc41f983011a4d34a666b8c7511de31ec47a8c6517322da421883f107e60a54693c16100f93496236846b00f9348e64f88d69a4303c40778d1a9a3f283c68ecadd1575346e1238249198333040034d1987da1ac2689c0ab0c5d335e66b8c7c99d3080c3b84cd79a2631ec6748cd70fde346421488c7121631e44958cb29a33344c63d8ce919ae1fbc4884d1787e634560db86aa9a27335c67482a3054a2e645b48b2711e231f463285891a02006c688c1630d55343e4b68aae9a1b03a41c34d0b84860e1267bccf714f1335e63e8ce905462e645b48cd718f623c46328d010d4d335e66b8911121e208c497892918ee308463c8d09873a32e2683c9151219341628c8c349a070e744694cd799d20a8c5cc8b6907d631f466b8c7b11e231943588d018e021bfc03e4cd798fa2e645938429085e33d46108cd717e533fe4b489ff06bd335e66b885d0fe533de4b98a6c99d71dc43b487c3045d3376003821519b933a667483f716d22e6463e8cf719d61fec3fa8ce9164e33d463d88f118ca161c03e8cfb88d60fe267bcc7d19d211b41fc4cf58866333a679c43308620182674cb9916d22c9c679818319d205846788ceb18f933c63fa87fb05b216a40304ce999e6060c5cc8b2718ca33c44788ce899e72e645938cf502c6055c63283f111e233cc63d8ccf0fe933d65cc8b6919ee05841f88cf30ff6161c67a4cf799ee31e463288f118fa31ec1f88cf308ca1fd4610882310520e7463b8cb718e533de5938b6917320fc40d78cf30fea1fec2d48cf7003633ec0ad858700c201f416b8cfd8606080267dcc6511e231f463d8cf99252243a67bcb9916d2161467ac07d08d631f2679c1af17322da4183807d10ce31f2678cc6511e231ec63e8429085e30845f987f510ba335e63b8cd719df0ea465c4ced90d21fd2675c86910ce01f24c6c98d1303015c4aec95d130133a66678c7a99cf213c3c34ce592ae001a671c5890ff1338605a80bd19bf001c66ec05712ae2bd44bf4cdb9612282266cccd91315335e4638c7899a331f4668890f19ae245c3534cd995ea299266bcb9916d2058403e846b02b62c9c2d4806119ab0b341f84cd3956a1e12668cb9916d22c9c66885870ba6160c2bc8c750d5623bc47b8c7b18fa302c0b1815b0036018414c843107e224644874cd18d4e1bfc63e4ccf906220bc0304ccd8b0e332e37f86a69993108c1f94cc79022331620989009987148c2c184d4998301a44ad8af9131932fe4c6806892d725ac5804cbd89a21fca65dc39d184d32e63cc88d2996f1e944694cb581a618fa659ccaf196332b46134caf873a2352656c79911a132ae2808ca984561dba653c79917f1328e6518ca0994b1e646264ca399460e841ce822b179d328e1c7836d19430e5c1ce8be8993f32746418791192132763c987991901) (ReplayFast.packedGroup 6 0x3e161cb88d29f07108c25c4f81872e32da7bfc1a502fe07927bec1d902c206e27bdceeb185d3de60bf83f29ee33dc43c24f7791a2313a7bac3fb12013b1643f8ab59d8a2ad255dcadd109a2aec3c54f738c3631127b8c8bf0ca53dbe4a58f6d8c1222d27b5c22b1bbd3da644089011ecf363456b4f6589fe1da27b1c3f907e2060c6784dcb80d2262c4ba4843906e372a420c84100be210a7b0c8ef1a513d7e034898b13e93d763d48e849eb7017402d88449eb3243c77ac6ab0d4e0b640c18d2b00c111ce0748ef51c8111c6239807708e13d5e5808a9f0d9a240c0b987149eab0c041544f538dba1c642db864e9ea3017402f84429e9f17bc427879b100221fa7a6c37106da062406c4f4b981e100c6124d379a6e00ac3b74f498b5a182a70fc7391c3d3d1e1cc834308a20e12572cae511893d1610f876a9b6b00ec6da4f43864a219445a4f418cca18f279dc2131e763aa279fcb7900f93cf646388cb18bd3a3e0c186ae9c9339247478e7693172bd44c54f3b9ade0d7279cc4d10b193cde3c28deb0ead3cd601381891b5d3cce4628e8f0c9d3cc6013802b0c813cbe19e835c9e5b18b4557875a9e573c2c3274d738f22139c29c8d730c593ca60818e7c9e4f23bc40388fe9e4b0c5c4444f238f221d5a790c2430f153c7e40884e71e3b23fc78dcdbd0c5929c65788a709d232abc3ab4aad95e22ab24d7caf1135d29467488a509e330cec71183911e293a9e39c87971d4d3c5e5808a4d95e2293278acb01141a0e1a509ca3314253c4e39c88111c592bf655b881115fe2bf2788c1c90e353c3e28c8f0d8c9e1e14785cd1d14fd3c263d288d09e0f2bfc3fe8afd95fa23fa56dcadd15b53c163cd8f038a323c062f785389dff186c36b8efd8a323a64767864e9aeb1ef46e24a7594ea35d41af4efb8746235a77cc7ab11ad3bde3ff8ef09deb3a4c1c34ef399b629b2778c73b0eb13bbe1c38d210709263e4c780689ddb03a428c86529dd71e7c4684ee99cea2e9253eca9f15e229f473b4a79906629e2773cca111ad3b9638d8aa3954a2a8a771c8ef100223fa770c01702c639e276fcd010fc93b7640887569db7186c73b4ed9839239dc76bcecf0e293b563fe876a9da723cc20489029da3247c3f949e191e62782767cdf115353b3612183889d971e3c4694e538e72394a764c90304263b1e5838a0706b93b165848ad49d8721c43f94ec181a604da75fc9e504bd3af638a89031d77363454e4eb9909e3ade3a087849d6b0cec1ae4eb381563aaa758c9df153d3abe06683729d5b0f3c06983d49d57135c31f4ea984263502753c2130eb53a963fe87569d4718b46a28a6c9d431ec44684e9f83921c5274ec0bb06c13a6e12187869d3317bc3884969848623143c3896915c928365788a0c95732bc455c4e9784260d746b78d429d2b0e5c46a4e9395023a465528a10823f04a408f80a89d1f29ec57f8ae49d1b184c28c84e70c9e33dc3164e8b87f6240a6f9cdf31cf925ce30980bb12e639f2744c2431d0f0c5c12e497392e629b2740ce8106bd3a1618b88809d07184c3164e819be227f273fc7ab11a139f6309862e9cf70ed446a4e798b1a1ac253cc92b121928c6495890a92e325c4518497392e629e473bc0e90ca139d64638baa9ce736f44824e7186860e1a4b5c96b155939be2f7887e9cdb17bc4444e6b8f262342734c5190f11399e3c788d09ccb1eb44684e6381a60dca730c4e50ead397e30e89589cbb03a472dc451070d39661d988d69caf24fc4894e5589ae1902729c2430f11394630b861919bd202639d880909d21d5a727c1131413282458489aa9c9b23bc40389009c9724e44854e4991ee0d0c4624e47871e2352722c6530a6a0442721c1c3016e043a4adcaf912b526364c680689c8303a43294e3f857e0ae42484e3d81d20e2271dcdd70a71334e28c85ef10fe2b545848cd29c73070422c848e9c6f02dc1af4d978176365a71ac3fd091538ce1d4833d07fa0d724bfc97f00ad38c63098e2f817618ba716c4e70ead38ae1a089589c53113c1f84ce59af61d5a4acc95919c9389e28c864e9c4b2c144b7862e9c47104c4814e2181760d7a70fc4e70eae2abc3164e1d85120a3434e8699028605242b8856d19bd295657a8a54888f13442d3850a888b111c02d84449c2b250470a4dc18c0e370221dc43d0875386e2d685ab0ed1385e70b8e19907a242a70bcd911215384e485883d107e384a70ac90b107620e4709c0611c2310f44874e0f8756010408a4e0d98c619946294e0b8f2a1e5c5e84e098baa172445a4e0790c617fc45a4e05878a078409a4e038d021cd26fbc43906dd27fe6fb89fe9c030ea446a4dff916e37f617d88ac9bf7092c13f4a4f95ba293a6fcc7fd0ed137be6f78b349bef2bfc4ee4df595e229f26f9ccf70c9d37c65848a789bdf231c59e4ded862e097a6f5cd45155137a64c88ad31449379e11587bf0ed5379628c87849bc70ebc46a4de18772368a6c1c3b91b052a4657a8a909ba7008c00f8dd29bbf108c1b64ddd87720cbc25a4b2196422cd44cac3a311a9259e034896713292c860748b209bb710241f14dd98bde1c626ebcab5161229226eac61b0dae1a72537ca6f15fe2a726e9c6c70c69374621789109b9f058c1fc4dcd8852243a6e5c83500c127964b889e493bf2bc44ef4dc99b7e240a6e3cd7b1a85)) (q (ReplayFast.packedGroup 6 0x2c22593c7b311a52c8e1098d48963f033458ec37106de0b541184b1b8322262a58bc33d074a084c1ae4b1388a20e642444b1189f62c3e2c484d4961b1fcc16687fa961707241d8849096130b241174aff868611441cc8243070a2be66d4848895ef32f4281858b0fe52bd61cc824304ba39dc0224af384223502578c33b20052bbe3cb8f3a95d7250c70b401b9666006a574cb2315d52b9e58f8ae895cb2c6c5734ae396762b9256ecb2715c52b4e59b8adc954b2cfc5694a97965e2a92545cb1d152d2a1e58a8a8a950b2c445434a8196562a12531cb131501298658b8a62944f2c3c5304037961a289a012c025006d00b6585802c95db00a47ce407d85ea3d22027c025009d012e012804a809b0094026404580fe0112021c07f0085011e03f8046808b00bc0224043805e010a023c02f008d004e009807c8023004403e400f801e01f200dcb7500352bae5b1801a95d32d7c00d4ae796ae006a572cb7d00352b8e5b4801a95bb2de400d4ad39702006a552cb7100352a5e5ad801a95172d3c00d4a87968e006a542cb6d00352a065a5801a94c72d4c00d4a619686006a513cb41003501ce039801a80e301c400d403d807a006a01dc03b003500de01b801a805b00b400d407580ea006a01cc0390035015e5138056800f289c00349cf944e273a4ecca2713b125f6513897c80d32a5c0344963952e258a52eca9714b925ee54b897a930b2b4c4c2496595a625924b0cad312c1296e5698a5a92bf2bbc4af49d595de27524d4caef1351268e57789a292f32bbc4bc48fb95f223ea52bcaf914ad27a657c89e893432be44d049f395ea27ca4f3caf513cd274657889d0937b2bc44de499395e2264a51dcaff15c926fe57f89be83f32bfc0fc417d95fe05f2050caff014128e657f8a86942f2bfc50b49c596122712519cb091509068e51981a2932328cc4c84a1f9466287a4d9ca331365270655289c0933b2a944ce499b954a266a4cbcaa5132d26265528988946f2a945454a35954a2a022d1cadd0b45133656e84cc85e72b7417942c595ba0b1247dcaf711f527ce57988fa918b2bb446249f195d623124e8cae71189271657188c493872ba446245a394c2168a4e0ca630b45133651c84cc937f28d426649bd946e13324ceca3b09990bce4f982f2858b27c416241f993a207e20d1c9c50345266e4e181a2933327040d1417d937a05f24cbc9bf02f902864cb80a0932726640504991933a02824c4c99b014101a64c98068930b264403440579312015a4c1c98300ad25964c28056800f2594003496392c6001a4b0c961000d257e4af8006a003184c73b4e1d91ee387274bc7af1d2d3cde39c8f369c3f1e5470f4d218062348268dc0331a353c4e3cd8f1292af00844ab4e43874e390a7d1c3cb1f453e4e1e58f929d531e5c75440f3806203ca18dc0830635072e04081ca839f02040e741cd81020732060c01f01810c660418318842f008410b421980420862290c0350a4113b601184ec9a7b008c69e44eb804613aa277c02309dd17c604285f0808b00740224043803a010a2fac0850be917ce04285f2808f007402340bf803e02fa692c8ef1a493e761648f9c9ed70ef46ef4f4981164002308c3b91ed502360468f488c1f0234308452d807a14b2294c03d0a5114ae01e852a8a1300ac284404f806e013a305c08d0c151836046860e8673023430640d7804e035a06dc02701b5036601380d881bb009c06e433381160cca198c08b06610cde045833683c7022c19c40898112078a0f4c08903d1012e01b804a83d702240f5404d806e013269fc2b31a7d079604481e481f300e407c40fd807203f207dc03901f5093e01d824e81ff00e407f45058056141206fc02701bd0cd60458334846f00a411b41e78112079a126c03b0499094601d82508a1700ac28545078056141a286c02b0a1908d60148234846300a41184233805208ca117c029045d3dfe0448f7e9f3f009c7cf4f398b4e3ce2223c02b088d401610e82270551255e39c87430e8a001c10c895715ea274a801c8c1068a085c3ac5001858e0cd27ffc82b0ed53ff60e483a709153fee02f844c9ff3012409a4ff78b0e1a9a7fac7330e5a07843464ff38b0e1fca7f8c1db097d3fbe2ed85cd11693fb645785cf116d3fae2c385dc9fd30e546864ac995ba2b227f3c15b0d553f9602481369fc73e646274fe18fde1aba500caf114012b1657f8ac49fbf05fc25c4fdd9d2a2fb27edc82b0fe6169c3b44fd983620fca7ebc6070e653f56412882700c13f4e14e83f09317262c0344fd1859a0aa27e7c5191ee13ade28c8eb69f9b21744128fcb8b021fca7e4c6cd1f8f106c48142f185e20bbc1c24fc5816e106c1af4fc382f20d7a4c3c057152e261a7e0c8bf0ead3efe4778fbd900224027ddc6b718893ee635385a9116d3ede39488b69f6b22bc2d688b49f670c2c1414fb1835612f27d7c9031f5b363453d495b92b6001a4aec31900ae25744fb4a4195de29027d5c3fb07e13ea61fd8fa781560d7a7d2ca67147f2be451f4fa38f9a3e8634288ec9f3f02940c080dc9f3b07f411a4f9b809204b27ccc8c718a53e5e28785629f2b07fc1f84f9380921a1409a4f9191e21adc47f4f8f85920fc27c6c2470e8a1e1a7c5c4ff0ed937a642a885700d237a422f4f898b021a9a66cc5f319b201a27c3c2a507e1) (ReplayFast.packedGroup 6 0x242c4878f591de9137e4bf84df12b5441639f873d12b538467088c7ca2071ef44574e119c22326a87fd0c71c5e185e30b861912b543c64c58cbf131e257c4bf90c709bd41260ff82a69e63277412c4e119e62412470888f7191e2f945d58b3f20b230b41d28b3f1756416461683fd067a420c6438aef0ffa242a708c33d17ca410c64c90f1074a384461650f987fa4392878d0f917ca410c64c8ba916fe2cf419e86911c2230b41fe88c918c6184c87f9073080a3cbc1af8203040a02d48789103162e321a881d1010ed620a43a08c8ea2031eec82e8c94a1e30ff419e89d1138a28645168a6d07c6437487850ff87fa0cf44fe8a051b66336c50a896f14560e1c1c283e321ba122c24480ef047605ac18890f1a1e20532708c8c91c2243f63098c62a1f7232463150f997ca410c64c88c918c6184c19e8e1120c543de53a8e7c9c232f945d58b3f1c2638444858c870ffa333c1098797191e1cec87ac9c515521d62879cd0f0eb143c64dc89bb12be259436284dea1df0b941778258a1db262c65f897f218e13a431a44df8c2e137c31650eb82721aaa874c4e70ebd27b60a689ed0521439e0cb8386a1cb02ec7fe90e394420d7a870c29b0fe9437e3098650a1bb0ff486dc1c10915436630989d0a0e70cf42039019817a0d7a798d0491e62406483950d78026003c01d50d586be05b41f150d393d232fa868c82d0ee143360208542a0330f5c59f8bab17ca314c64c83ad121e242c77a82d92032321c7098829219a110a867c8130bda21fa84bc2130ebd3d6621e843b1a5616bc35790970c813cc68248c9b07ae2eac7478c529deb243c77a890a9d1f243c48582d91e623d647478829107a0184866c18303121abc32090c98ba63ce2747c90f12160b647988f591d1e06240308d2b0d5e425e05290069d1f0b64798863d0c8219e42d7850700c213447475049a09243244649096a1971d0c3a28cc0a19341245f288c920863262863c6c90d8a2602862c3ad080b0cf4202462986c222fc314875aa18735bc1b050c1875635e605d8d791c5d42fe2da8574a17b185c30c8958a1771eb472c50b98c46257a85bc3ad203142d61098eb2a16714c43884eb3955636cc3ad8eb306c142c63a390af8c4228ea856c241047a3302855c6670c7142a682288d2a14f17a438850a584061daa851c76f0ed20b5c11750a19c36182a84fc31709111016202909d841e0d7284dc6230c42051c6605085991217bc61c506b803e00841b05049a0d6412464d9085213332645f2904317fd425e5e58bfb212b0e8446a509391a231b2848c8d11915423e4688c90a10b410482d8c7d18c6314c6388bff0d66184c19e90852106323c3a08f3314762714287851914f62a745368c410ca21c4438a862f0c5a177c08184d70ab61a145e4508d94322a2470e83e0a117135c101876ea11302ec832c6b30c5d412683590491936410482d8be518c631c45ff833d0c3642148328c2d07fa0e948418c8f0e823ccc4e2851913fa31041af86790a02421e055863ea0cb186c23c90650e8239245e4867d20f942163e08c410a323ccc3a08c8f210720a448550818e823c3a83ec3c911d941d63dd876aa09341d48388bcb17f6412483e8bf920ff1ecc468507d962a2e3470a507b862e39b283cc0d10c8541de4028980a0d741ac643507597fa41ce64b904317c541c664c904317c92cde59b8ba520b2322a835d06b18c541be0818714a0d741ac638506d818225844d2506ba0b6326c8358bfe858b08441ff831105120b12835c61b067a1ce44e28aa917ca242c3fe8ea8a0d30d0c4e850678292337a832cb3f1756323c82c8c2ca0c711446165061810a020438c505f98e6316436b8c66a0bb0c5c57f505789da001c52144cb899618bc31680b50a62165c82b42c590160b1282dc8f918e14166485890f087a333a82bc4ed147a1d144ac50558396414e4b289cca0a31b14274862ca09f257c52c504d936e32fa825c61b0ca1412646a9047a08e0ecc1d48bcaa08f2f3c1d68be8a08b0e841cb8bcaa0870eb446a4b1787fa2c5a820cc7d18c61b5c638503f86860e1281ec2970fed40ee63c86b718d940e62e685d70ac540de2288403091140d61528f62a06717b42f3898ca06315342a988b0a05f2b4c6578ae4a05b035421b836ea05703a432a4bad87460e845d6502998fa1adc638502783560792812c84300c2140c3b8502386020c141005021854a3f543fa501f9faa1fca80ec07b0ba61fec58682a6a03723cc4778c0ea0331eb446c50178bae174c26a5015836a03f2809c5cd0c1d40462eb852ca01f23c44778c68a007400c806cc8f100e321a805cc8f192a402642787e2a00f06c40b25003991e3cec6434f9d8e72201c3ab4f49952e2a0479dc73b0ead2d7e5af8c89100e3202729cbc918fa2f9462085ef0082150270bcc871ca62f925c0c5db10e22df603b8704804f00a4013837096f301d4038870496eb23cc60b4b71917622f43288e9307112db627e855c96d31ea43d98c82809f021c0274b6387320e6c5d64b5f9002204463f4b5b81a218f25abcc730d6e319a02cc01505fa0a9c02c800e96a703a45dd4b4f91e223cc6044b4b86660b4c5a3c2c70fe92d0e26884f716652c7e00a8b1e968310244798811164636fc4804b3b80ba0592325c64b07112cce3f98b0d10952cae3b88b0983fa))) (q (q (ReplayFast.packedGroup 6 0x3ccc53d87471b1a207c4805101a25a3b4a838d0431932251c64a9043193235241018409067a0d7c0558d6518821ed463e85ef0c4a2ea45bf8b3d22f61b2c366863d0cfa38343208bc922de02b4524911f1be2465a6b2c7c11ac92c4e5f28103193641c449e8939185a32541fe831723522f9449e8c2d1272325418b83fd23462f9449e8c2d074a0ff47978203067a0d7c0558939192a46846298b13145246ac8d68c8f105244043b551ad867a23dc3a089c4a357184c87d4b1397ca0c5c58951a197ca468463e51a9990e468c58b51a792f2260a589cb1317c946960e480c0a34736cc5158b12a2ef45dc29c51a1862e190431e85010cfa31045e48b0b0f6a28b4526916ea33f1c440ca871aa33b17b42cf887ea337185431651998e8e257a8cbc51122f946560e381790e29464e0558640a323198c31c518f812203ca8b7c4d70a0245bc620518d8cce18f2894c1f72251462e40b887ea313169c35751879b1a282a8c2c76b0ee21f042824dbf9b7e3b4a8c1c3ab1c4146066df835ea2ff145c3c5517d8c3a193a189c313103222028bdced31d761c428bcc0ab0c7940ce0429032a2ef37c452450f9874e43e28bac6130c9d45ce5198a9aa2e30eac71b8405130145be2f790cca2db19e46b6516ba2921aaa8a8d1510d4d45a628087bd22cf20843b4516585961fd28b1cb090ff14586584876aa2bf17b4388515d83220e1a8a9c6b922a5456e645873b1905456638a87110322072c2f69052a2af0ff47fe51558bd6200c43f515382861a728a8c1b10d5d453e0e589851399453638c85990e29452e2b387f2a293060405280d6a28f0cf41fe8ffd07c6451650b8a2a880f0cf42034fc390522442203c4071f8544f68638cbea27320a43b84e37867a101c71b50f9867a43e289bc0430a8144be14287f48207040c5ff51158816240415b83e0a227207457943b7876e2352873c7bd0ed53b6e065818a9d9b19ec6b64e118b4a182a5c6c4030392122a2b4cb8d001e004c0088a86820738440818be507262f9420490291da62bec50a83d716ea0cf47668c7107c6050c0a49113160a2a8c5198b01141a280463e8f2f080a0d7c10288d51932439c2b4906f070d15a65d48b7f167a0304464899f134a318c4ac89650c3615a434c4ecd97ca0e4c5f2911318a640a47698b011bea28345008c71067a10241af8b230156321c46a8c9921ce3b345e488c91db6318a889d11318f93eee3638fbaa1cf232482042558ffa0954469453b9302260c520853aa1ab235463642558f1e1daa081cbe5072644545f28ba9167a31f4348833d1c2210241eb8b7504aa435408189fd140e336c50a8b0707c60f847698901056e1b2c4b289bb070e3d060cb80990299040e62988d519320f5c5ba90d517522cf419e84091e5e0d7c5918c870ea22c0457d8b05141a293450a8aa307c63d0408190e7222d3d0604980c1133e26d41c3819702991d46204833d06be02ac1eb8b7521aa2ea45bf8b3d1da624043658f410c7a1904631867d0cf2135c5e48c41015a010488f861d0a2244e4202898713de3cbc102833d07c60f8488b8063033644a47994255a22a314c5f28c7d0d220cf4708840907ae2dd446a8c990ea22c0457d8b05140228345268a1515463cbc1af8b230156321c7668bc9020644bc12a41038d96040a12ac33d14020d7c5e480ad17ca3cbc102840517522dfc59e9137130e447c1f389ef05d20a443a389d10c3a43ea081c0ab0406314c89e8e0d0cf2310402085e90e36040c89f84d70a8609541c4513fa27e450628c8540a27f1e3c3b7513d8c7e135c2808c41008217a48a04ecd97ca19f431f8501009e114461683c902660384766475198a62f9446a8c990d2210241eb8b751da63f2448086cb0ffa1f8450189fd140a343c5278d1d1be226c43a8880f103220746478c95190e1eec3b588c90ed22c2463185010fea310442687a30a323c823a8cc5317522dfc59e89811306290489f8bc9227a383433c8c410082451422d853ba28632fc2f185150a76193c2a08751098e13ba8a2c19d0326044a29dc5e30a2a14ea8a1c1a10dba32fa89ec63d0c7244f405584d718820104707870f22831e8c2a1513f97522dfc33e863909ae44f4620845108ba30b41e488c911da318c22d8cbf0f1e14542f18538a27b18e426b8d6d1d4e321a89dc7390f2e1d6a3f0cba916fe2cf419e8f2f080a0d7c1028987015627bc7a0863d0c82318c33e867909ae2f2462080ad0082447c30e85110fc244dc1f39139943229346fa853b0e12193a89bc199222d1f86174829122521f844ce89f0a26b1b4c4b28a8ea2670044531513180222b4a86ac33d08123f245808afb1402285486a512f9f9236fc7e2512d960a2a8c38a50a78d96429a895c5e30e3144a63ef82909643007c00e8b210221449e2c0860aa24b18f46275123940a26c4088512191aa2dda88fcf2f080a44761028cdea237187c04c8650a23313ec31c5117867a10141af8965012626ec0a64fa79f4e18f288ace1118fa2f94889c3930d8e3b4c5808a0114e22ea45bf8b3d067a10241eb8b7511aa3cbc839840506be2c8c64c8203040a02d464388c918c6184c74189d109ae13243b789590f8225fc888c4e31881443e4da897ea21b23245b0510b8c3202d431751099a3a270a883c7391d2d137e4c584df197d38467088bfe9eb3) (ReplayFast.packedGroup 6 0x3a45e452478ffa090c19d8bab167e0fec1ae8aef13fa321c66d8b2f070a10f4831523797ca48e4121833b121a1da41fd8c8706ba1e5c501896d1a3a096c91b8e16a467143c28c9232a483237c485923517ca0cec1c78bab167e1ff492083fb08662bbc5978c86a483237c48752359192318c47188df11ca0e3c1e383cb246a30b291cc2030426490291ac33b179203a491a9247135a282c1c3863918a648e4087847d06bd491e5e492351b660d7c922c3fb121d490e1c38cff99fe282a920c76f190d48ee4728bc9246a232463180e911c60e3c64d923b247218e4629523f985a114460b523d87e60fe4165844ca4770cec471838f06c20d7c10184130ede30b464383c704262f9291cc61313fa28146f889b10ca6044491bc50f0a3200fc919c561188148c61f982cb07f13c5619d87910e72232463188e5071e2ea45bf8f15245a2f941e383cb185a2f2420992310eae135c91a835f13fa280466d8b01246548d605580bb0c7e314a919c7910e720cec20992310eae135c6a0821501d22ea45bf8b3d198e241c45d859d0c72314c05d86d106be25fc50189fd243634746f88d54a4632acc503835f245f02ac05d863d18a548b619d87910e723aa457782431552104c6a28cdb0f0e0e246f4c385033a37a278acf1517fe0ef41e0922b985a2f94914c40320b93c561a188f31192318c1c7840915de2f941e383cb185a2f242288cc701d23c52913c1a50e5d0b9e17381f5051d48961f983f705fe3f42911c22b0ed5488620983a50426486290fcf5d23732aac56b4ef78e7646e477b521d882e070c248521b870e47e422c898aa353240447f8417082a16648d45219955a28043ac921791820d7290ac1ab0111484e2c984eaa423139c30a920fa3721d5a906c22b105a20ac1b6837103120182905c8f319a2302a5cccb990022003c56e4cdd841a3372904c419103a2402903c73f067e28ea8fdc035130247ea902c6610c71480e55a8880a403102435e91ff86be35dc31751fd8776377a8fdc5c30343068465f51f9870e0bb41c451f78c3a144432951f5815a0d041af51f38f8a01242b051f1991e339e3a08ce6a3df1d8c3b285b0a3db13f48c851eb8022004c01c51e983c204da8f3c6070e6d479619684baa3c7185434e51e1865a22ca8efc1e1097147760f882b50521476e3d28bdaa3b307cc10c4ed584063b528ebc9b3150547563a189d0a3a7204443f51d1936a3d028e7cafb14661a628e6ca1f160d472e0a48143018147264b789f0a38f0c3c24451c583c21cc2710c3a71c41470e2e48338a3830b6422151bf8f523bda8dec7310e6e173419c4ef784263bda8ddcd770c6146e668789c2a36f084c12d51b5810a020c4434d918cee18f2597c83d1b2100a60148b2f1c252bae0c287368057138c29c402995d620a4014802b0ee146ce01a80310ca546c64c58975008946be3a08a3aa35717f439a51a98be2468e02b8a6a9ab313a4409909695d7356421e8aeaa3431cec8b7c7ff0ead458635d862ca28f0eb41d28c28a27f2c5c633511f817618c288bc6731ad9040e0818bfea2231e1445f864ea203410c838897f0d96205c47f50718d9a1034481506f953e3d5c853897ea087102c7e4c81912013ca66fa8a711e52437a729ca711bea2a8c73e906f21bd3596160890096830ec40e4848e9627090c81f4acf8e8a08f43c349cda2c21fd229dc4d10b4e141a202c6ab22921902081c10317ca2c4c1c98be52086326463e8405190e2d041098b23192a280c5038db3128e343c5838a2b185a3b4c29d8bc90fc311445c6453b98fa1b1c629867d0c72135c89d440597ca410c64c840907ae2dd463e8405140627f45028a071b66293c50a8df113622a8c5838a2b1da63f244808c7d0d8e314c3fe8bab167e14ec5e4867d0c7a18e406380d109f6140c552806104461d4646d876a8a7731f43638c5322da3104365840917ca2ea45bf8b3d067a01043a88e0d0fc22e34585845308aa0c4429d47e198fa1b1c629916d18822f940208101185a1f844a3870b192a044c3da864d1ca51d4663e86c718a645b4620863d0ea202ac64a8e0f128e072461647e198fa1b1c62987fd0d960f5c5ba8ba9167a30b44a38c95103220044b28987139a27bc3f08bc90cfa18f431c8d6d018e13ec6208aa50bde07b438c81cb00c6064c14883e08fc31d4433c88e718821da43da916e8ea318e46b6916f0f6a3102202cbe52086326463e840518a61b1c7698b0108122f946a4820307ae2dd48d58a71067a0d7c05a907317522dfc59e862d13a2135c264876f223e1f048884405880a2f948218c991a92080c204833d1aca310431283d716ea2ea45bf8b3d18fa1d4461687e10cfa38345e486d70dbe1b747e281c9159e1b2c2f48ed31d761c6a567d171222e32fc22991468fc3102419e8fa68ea3410c64c8d490406102419e835f01563594620862518fa251c64a85ef0f6a18f433e8e0d17921b5c36f86dd00821d447698b01149a45bc89f4751867a3f146a4820308120d7c0558d6518821ed41eb8b7517522dfc59e86cb0c8245c48b78cbf1496356c1868d8d15be39b43f08750880b2f9447e9071185a254443a8be5208632646a4820308120cf41af8d6518821894202874b07ae2dd45d48b7f167a31f48bc867d1c1a2f247e280ad039244043658987223e2b3c30e85110c9e)) (q (ReplayFast.packedGroup 6 0x496627484e119bd495e4e28afaa4ab06ec38a52538ba61aba928c12d249f06ac0f3524d903a105448352458cc218f2778c2151de148de416882b00c148d61218743071203bc4af522f878647c6069836e9f53017402d88489baf194c260cf0b0f1112066eb854084bb090c07485190f4601047208a7f150625b44d98a1304ba044c240838a887f147428f8cc085e310fc22080608187232463188df071e2eac59f833b246a135c06184c117920f2c5f282431f52314c30982f1190e420c647874112162cbc4198c950f3a47c455b8a3b121e23dc2198c169f532f9412184d706762eac59f908918e2186c1788c87210614046478c410e8223d428c87a31476294655b87888983030c91a88c918c6237c472838f098230b407484d7067629447d48c530c2602ec891863114da29dc66d89b3070e11f40874fa9990e1ce45d58b3f211231c430d922f1f52305a917c45120b60e1c8b5ca13118942267478fa9921e33ce4858431086616bc0304a5181d2135c19d8bab167e294462985010a06310428c8fa90c3631c47478cf3121d3ea63298a7b1b66243c7d4863c94a30cec92291228983232463180c3246a135c46f838f17562cfc1e382f11c26321a085c6152111030e91a84d70676232463188e311ca0e3c64d810b190e030c3fe876b09822f24074916b078e29445f28c41048614041c48c531416184c05d8d710c6145ae5e484d706760d341c78bab167e30b41e68413043e08a48918c530a0613ec0308aa51de7032c31e44c18216321c47180c30ffa1dac1018c9b06760d341c783cb07922f945848c2d0486104c1ae89fd19b60e142278451182e0fe41f8825785aa48da061c10b190e326c19d88c918c6238c472838f17562ea45bf8b3f167a095c64a8ef313ba282c5158ab715ae45ac1e583c917ca30b4121879d08260c5c1c4838523e22bfc12c888104ba124407080ef01e2113c22b8c17040608144268855007e06ec7b1876b1ffe40d465f812f059a256c03084c101862a928b5cef31416042c6438c9b246a135c19d88c918c623941c78bc901d20e241218be5078e30b4209916b224631042808c529de7042c6438c9b246a135c19d88c918c623941c78d71245e2f247798c2d14a231042808d9718a53bce2098ef32246314a917cdb31b1a095c64a810b190e326c91a84d70676232463188e311ca0e3c5d58ba916fe2cfc59e83cb07922f946168413062e3bcc1ae835f15fe241c4808c530406083c10280b5017a305c35e86cf117222ec477876b18e2260c64785af12be20b428e89bf00c2159c4e6c15b0d5d095e0858c87193648d426b833b069a232463188e311be23941c78257188214645288c2d22d60f2c5f282430f46273455b8abd1ae23bcc6ad8a3518a6184c74185390c9e1b1c2ef86d50e5a31f24e6c78b0f1221343a08c8f104227328b5c4130a320cec1a68bc901d2448c6298ef314f6194c815861b0daa31c478ad16b0c793bce2098db31f4d29464648c630a3248d426b833b071e0f241e38bc917ca03a412187a300820e24528853e84af042c643923509ae0cec4648c63071e1404629861304ae30b41e483c717922f9407480bb04860e24779863084af232463192350216321c2808c530c2613fc64d84d706760d3447188df11ca0e3c5d58b3f0826448c5e483cb17ca090c78a80ab017a49341018b0906ba280c4fe922f12da336c158831107120e14030825701c2113c228803f182e04bc0bf83f8a49b1dac4108c8f11de1d04925c9d116022402917c61317522dfc59e89fd140a336c6f8896f07120e1407884570c5a1b3c363898118fa32fc304851f0e5a1b5432751b1904222b278ac38f18c6184c78a51238c2602ec78aca750c61042e64d923509ae0cec4648c6311c623941c78ba916fe1ce417883c7079630b45e4841301d248bc1af8a0313fa343c66d8df107123c5464a810b0eae1e543bd8c412246492c01f8975243616cc91c924718fa1d7630485628217326c78a838f1192318c91a84d705e20f1c61683cb179203a419d841311ca042c917835f13fa336c8fc8db3145628144d88df1042a08341298ba916fe2cf440d91b12496310428c8e411c86187c3ae524b871e2324631923509ae0bc4129852f008e448a78ac8111e29491e267852ca2470e3c4648c63246a135c17883c7185a0f2c5e480e90676104c891835ea483182439b523b8c36274291cc6dd20551d7651a8739100e206c02b898312fe297c4af861d0a3a195c4ce85bf243615dc50588f11475042e63180e9193630b420982530e72135c19d838f17522dfc59e835d140627f45028db31a1e336c6f889b114561d743ad838923f20e1c408881d10361e543bd824708b246c4023810b130225fc65f9239015a256430e84cd0b7e195a91cc38f0221042e05b81c3021546c6209897712f226044fc81c306361242178c7390e960cec5d48b7f17ca090c109879722762aa45598d4519b6279470b87870712096c28c851f05e203c407491b0a46b0cec1a688e311be0e3c91a8c9b24760f2c1e48be5185a090c91c841306ba280c4fe896d1a3a336c1c2844f08a2305c9208c870e722bbc3cb87fd102209643c38c950616213445752418ede428c1118b0907e20fe491bc183089948d64648c6311c6237c472838f246a2f9491c9241182e48dc923890ea493) (ReplayFast.packedGroup 6 0x4a406f5371818e1a3a8d1d1a30be54dbe53385f2a6b720449ad87569e3b200478e536d95721e129b5c6131e1d4da6961848aa6cf1b1c7714e2d8f4e38b29b2c1630d5d4d8e128827ca6c33d3c3638ad71b1a3b8a9afcdf11c4d4d7636384e71c3e1d5c45d935b9a1e2c0c47f5359955629ea9abca3b141634329aac4d70ed14d4e26b8df911fd4d4609a8137014603fa9a7c5f30e314d36069863ca697158c9238564a69314b426987f2a68f0cbc4575345885e0fc29a1c7ff0fc5192e461864aa63723bc6c68d7111761b1c316910b017a4c6c4835341854a1fe299cc37106da062499c533f86da4cf6215842d00c14cee1b8836d0ed61dbc0c485af26730b640304cfd8fda0b5c67e8f6299db0a8c676533785460fc418387f4a66b23fc4818817081a25fa888cd451be24442999c3c10786012a998c6890096157a716c7ff1c5942e631090b8a65f05fc0b3532d921e242c2198daea657333c220890ea65319043b38372a64f2ab450092170eb54c9630486730e594c8e40d8e6083a3251c99184b903a20182991c947065a12da853d0a70e221c542f1817313194c864a0832f116d4c7e304894b0e6d4c7601180210ebd4c6e1608cdd0b3e4c6602b8ad1103d4c5e3a79216a62b033406a8166a4a7494c3555313817a4bb45378e7c94b715d452d89ba970b2e140088013001e2a12943c33b250d4c4619d839107094bb60e386c90e294b960c480d6a2fb2f2c5fc8be920ba2f9a844c3151319130e261917c801300248444cf3801233ca178c00905e147ae00491ea965f00245975237801248da906c00924193bd60048ef4a1af002486b4f5980123d62812c009204941660049058a04300248105035801240d2039c00900e52de60048b78a03f002480f4071801201c201cc009007101d600480748077002401d403d801200f2421c00910853d8e0048f629fab00247ea4f4d80123d326d7c0091b5d384e0048e128877002421d4e158012385266bc00919ad34e60048d3899d70024675406180120182678c00919e1333e0048cce99eb002467a50ff8176072497692e5022a43fc4bb8046a45b0e4c916530f8b5e141a986c67b01ad4c2e33d812ea613169c2c5530785a20cd2982c18302c94c0e4088d40a60336944978aa4a5ff0e8446c52fd85920a9a513ca2715014bee4a08da499f3061425d41a18b720682513cf0900350ed60048a27199e110467c8ad31052208c00d92fb15ca0ed465b8a80876b0e3c1da836f019e2a1267cc009144e333c2208cf915494bee22092fb15a624f448752fb9e122a0297ac00925e94be6496890aa5e3104c4834cdd89d2138466e50ad8e724bcc5798241215943be32985c30ca12bce6a08af325e142b68568cbf04b20af44c04241848243bc3c352f781ce19440ca810ea5eb250c82c52f384224bc61038cdea5df184c318821325da13841b0836511820d0493a875912be0b0c4c152ed841a0cfc1b052eb81d2043a6bdc0bb1af54ba63e488ec9b7f36fc6a452e7920222e43ac51bb911e1cca6bdc7af09ce35ec8dd52e5881e08541b252e38a324b8630d86d70c9d4b7e084848ea5bb039c96e41a3828e11540d152dd8dc6437a188c3110422096296dc3fd067a2bba96cc1d9097946ee10991bb1182350a96bc4dd0e7a1d6a96ac1c9021d4b4e363912b118638ba968c61b0dae1942967c5d9124d4b363638e82a597184c32952c98d4e4b1e2ed87f2a58b0c5c2098f68a587363451552c191e6240295fc8ef12054af6427888085db0bb41708488a5771c6c43e8490a57323941b852b7885e0dca7d5c2a91f554ad647791aea5671af44788902a563185435e862ea55f0c5c956c5ef110d4276207909ca55711ac1f852a9881e0d7415c8488a54f02d44c852a58d8e3b4a951c6670c7d4a868d38042a53f275410c529d94563634711529b860e11d267dc2a319f54a6619d839108b203c41c3511d841e447280cc411203138d61c884511c694a5e0d380fea52b13844af52938dae39da895c41301761b1c1af8a05140225bc580862f1176388a722c6dd22552cfe05d861322460d7c4fe8a051be226c47224a75817629d4718400980122cfa948c111251f28241c4528d928e1f1c47651bb84261ebc8dd528ba3022402944c09302953f2620c8fc89447259451152878e723cca942c6cf11fd47a634191e889270dc424983728b831704941c4c50ae54a0674583f2a4ff284c1c4400b8c2a002a900c0f10ca110764b28a230839440638086a69def0584355402791e64402006c7a91ded002e05d9200801300340058009118e2b4c01388d4a4fb119421483f0804f0e3c1cb8026962b235c5694027804e2c5293dc42307e149e6427874112d149de17d8332a1bb115486e45998b2e16647414171a4ea122c0ba81711cf949d60bd81771cf947ee8fd8652a387078439887330d02470a939c6d71d3149c617782c1131949be15187f48e9b363447f8d7114761d34316526d8e7a1cfc4ac51bb89ce350c1b088bf237549ae39e873f19bd383e28c80410f1e02ec3098a0313fa28145278df1136215047138e0f0bbe1b540dd92698e66239c397526793e228d472052658a323ae2740c61301763a0473b5263826e04cc0d381e69dfb184c77e526194de1c5292fc4e704263cb292ece99153e2a746fa8d8d0c9e22ec47f525b817a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac6d74e1380d6384a21dc06b087538560358e1499af01ac66b4d3980d634e2025c06b00950136035804c80c301ac0304cf180d633c2667c06b199d33d60358cf4a8fb1ce43c98756a8f7061c8f853758e764dd2a3cc2d5046951de1d391f4a8eb0b5c1b9513180d6004c8984f3f80d61bfc3808f3ea8e7256c4c0833f213951c6035822b24461dbc2d79338a8df351466d945311820e2299ec06b267951b616c82d706e951ae961938aa347033c1dd836ea32b1c448ca91a2a8d31b1c793546780d6333c3fa51bb80d601842be86a6911b22348dd513380d6004c8994fd99ece21fa07cc0a301f117160db8fd8883f145c2f18540833b0e4c12187970e72084c3ad8aa91566351466d89e5140e4eb43c483850712090412c835d06c217140ce82bb08f605dc4c5841ea2ef45dc32954658c7a19043398506a8c71bfc64d5461993623c4638545f993e2342a2ec7f90fe60c04153545b918e304a530c06b0022003c0098a60a8b324843f9545785fe0a9a995c06b2656242aa2ac06b127a4162a29c2430f461e22974c3c7128e4ba2785c5191c5a3c2c32a54518ba2134c2c5499180321614154413f80d6160403081550d5502ce4c0895b016604fc4c8544f843e408a334c7310e6619a419c5411835a5042a26c73111421cbaa25c185011151260db9447835e1aaaa22c17f0e65510e0ad83f6a8831f2c98d543f9aaa3bbaa1ec28d209d50ee20a8315091150e64b189d6a86f078439a468b80921a2a944c6a10d32066c94454358f9622daa19c46908ce15a2a18c7fd0bbe22b2a17c3cb1fc938462e48e109e3f184c78f542d858e0cc27b0c06b0e4a077c7ea88b2932f1b1c7938b0315923d846928afb14662b6c5808aad160a201c39d88ef26b620243ac887f110213840f882b50bce0b7c8198cbf13d2295c30b895b1a7e15cc0a480b3216210343868996a8570b541f8542992fe279c147542780d616242c0815b02c6018467e8072a84b182433f872ca847139ca10c5190f2a3cdaa0fc6131c3d50761a18be6a8371b5c3884e5b8722396aa0cc613282f495c47f5415981a084c5e65413982220446065411814e05923f0c39b0fc1503e3d38f0189ce3c02a06c7950f2230ea8f5c06b001e47aaa05c7391e4531967dd8c470d7a3192a04c5c90b4a1832a03c4470d4d501647a9403a2123ae296ac0bb074e4b52a00c1e703d206140248132a7c7184c79988c50a3e14745098eeea7bf184c3c8851909ce17bc8bb8e2699ff33fc68653c380d60044009800f15c54ef629693818ac2158c2d5850aa6bb135c2b0534380920a0a98dc04905014c0e182806f80d601ba97ecfbb11fd49961ad9264899722fc265522d902248b293cc79d24f14bce3ca935c9d030cec74052db8f224c0a778c80b1de121b6035818100c121ae435807b10d9499600f931aa2b341848ac521390223da278ec8ef1e39454e3d393bca29f00849794cdd8042337212ec39904b910fe01a843ea22b23cc88a5081909e4202005c33d00153a061ca8e80a25702048a751298e764d0a889c3a525b5435e1d3912aa13b0e9484e507191e641c26acc7a91ab1410e4799042a16323e48a9504991ea42c280ec5db20393ba647993e29ceb1e5c8894e2d8f3649926dac73b1c59068604281a09757131490940c3918e030a15bc2b722512e9617e9048973b07f497e4b9380d60044007801315c9021e0358db480df004486b406b80d63ba2036c20309ae1db2035c06f00da01ac04393de97131b74327408b8a021902043ce75174a4e045c49381071e2eac5c993c3173a022c043822b0f8a0a0a9ffc34307114ff69aa8e82a7f700541128f4ca73b104c75ac3911d692eae5d588c727394fe66b88e82a73b4e745d253f79e721a9a9fac80d13194fce58483f09d8b17bc3cd884f1d8a49929f8c8572279394e5808e5316092e261d08b88a7df23cc204928aa7db02ec1ca835ea7d7034c9f4c3bf06e14f9e1fd8906a7cb104c76353e3881224029f0c22b1b014f7e74a8568a7bb378c2b453db857e0aec12c53d98c9639da9ebd27f157d4f564a3907ca6bb1ce49ae53d38726084c84b93d19ade3cba511c1fd046110865118420a79f372c02153cd854a1fd29e5c67b0c793f066b88aab1f8139c62288e70a7930efc33d80d31fc94f1e28f923885c7122c24882e306354f163e68564a78739ac77453c1925e36927e0cfc10c594efe19d8388a77b139c9ddc6c726b54ee639f81ef0eb14ede26b8756a76b059435553b3877647c29d8caab0ead36b61c48dad04b53fa619d8fe8a75f25dc02253ad8e721e1a9d5c23704014b4e1d392d2a753201c39d8e4d0eb20fec9d3c20306d94e9640a897ea7470a0c14081fb04694e86411890a99d31ff4674539f88260cec1af42ef85de32fa5a1c4fb16854e76045808700da01ac03788d111aa1e3c3d587b7071e2e745c4828304560e5c2b4539b882e4e663688902a72f1b3c271862ca72b135c3195089861e42229c9c819062a22029c8c69911fe4e3e2b387fd0fe51d363a684eca71b08941b94ded8f6a01041d88dec9bf3135c6fc538b91e6100c480538981b20dca9c3c5b90b8e21fa9c2c2031a814e0e2c486a6a70339d446a8ba4a1031e6c840537f8ace1a9a9bece010ad14dee496890ea6f31ff443c891107f612229bbc16307ed4dd64038758a6e7) (ReplayFast.packedGroup 6 0x301c3098c04aaab5554624558da8c601e422380150032142c02e956f82ca1abaaa5c6ff0d59518e03d946324a60fb4aa587652ac71efcab5554baa96494c1f4891128c6006426b878f2ac61f1c3e4850700be169c9a08ccb0d4e1be4ab78237245f48bca37cc4117ca323c64d8c8718c62f2428c8f9d048603a41cf946f155155be3e4807b2add562e3ad8f9d17ee084c5ee55899882326c631851920064d6432a5563aa96518c3c795632ab1561e24f849b1165558e929815b00f2006437f8ccb0af2172428385530aae1f2c46595632aff24cc396556380c211940f3863d1d5a4d448a48221267d552ea3180192a961f1c3dd8508aa9755fcaa595630df22332ac2d04711b1558ea31957f00321ef428285a70f7e1d9403d95630d5955fe22386a70df21bfc46655758662253c459555f80f601e41b980d923fa11d2a31c07b2abe494c1f694630eca55263e1956aa8c7557ca31925307d224440ad83ed2a920f5c00a84d72afe1be42e986e92682560c2a985570f9a13f431e957500c1560e3c791b9a372326aa56c3c1295946e68dc8c94ab030f041b651b998fa3104647900323723d3aabfd55f28c6494c1f4891102b60fb4aa483d70032005426b86a70af2141c03088c90aa6155c3e6863d2aeb55d4110957b2afb55dc64a557b990a2dec5d38be317fa067619d819caaf3325464d957797522dfc5f28c87245a2ffaabac07b00f20b6c19b849b09423dac9a880d6a8c7557c03d801928c61f043b287c30a0a169cab75081a102318aab9cc7d1882314c3638efcaae3146461d5081988232548408c8eaadf1abcab1c3ed2ad5518eaaf95490032135c3c7850b088e142402f85ab0a8a1f34a319562aaa31ce43a08c7ea8c71ba437c93410d5e0fb4ab682371ba2518caa89564aadb01ecab5c24f04015596ab28c62aad323bc647554faa9e3242ab3c8d1192d559663e92cd18a5553e6458c4f2a9e31e2ab1d34110d61772ab0c2010f8a093aaafd5492ab555764688c82aab71e3caacc8d11931555e488890b0852254aaaac6c718e5554e1b68373077e0362aa8ca731a1e400aaa4c8c72a91553e3638f1caa9b52644885549aa921d94aa692530a02140c1f683e902b61f5c100806104ce0b6aaa6d5492a971d9437f807b2a961f14127820107da1aaaaa5c0190a0a169c3535549aa920fa492955498dfe1f443e7940724a613f41f6815b00c2086c16d82670401551e50588d1178a3fa462f55458d8e3082aa1cbfb17f22fd46508cb6aa8315342d58504aa7f056c0c483f6aa7b090c71e553b9a360e12a9cc15b0d561bf4a7755379bc62e129eed3dd170954d60308581203d54ce3fa88251faa54c699e9442aa5f0c0c23a40a7835a029c07f552d8ffe1cec907552b8a32184c29c8d5b13e154a602e805f0895549e4ad952484b7084c1d2825aaa4b116c22e8cbeaa4708ac1dc8374aa432b1455b4db19286243a379c3af1b611bbe37986ef29df0044a7751e79296479aa01c74128054f6653d8a0b27b1547e9298f390d5d5476487890b10522cbc0c181892a37494c3578f390c81546645988ad05ea0b1c3df8330aa2f3a0c316861518a95456278855f0b4a1352a89c061297e5312a88c40d1209380e3048e02aa1f1efca38550d86962712a85cadb149e21fc6fc8538aa13199c9a65507844e0dd2950c1c703924a82a82c9770085419e0a19066a547034c9515503888e157aa80c92b295553fe8df87ff243d53f62048ee929f747341f154f9864609e2a7bc5890fe553c6209848aa9db53b4a7854f5a04e12eaa79c2f9116553c60db85db060e53be0078013154953b62ed81b7060e0042a75c8b5115a0b4c19854e98bbe22d2a73c9d51305539618b8f68a9c7061c04454e187f60dbaa6fc013001e004457454dd931625d402350eba1d60f8aa6dc04b0ac55366140827f059e0cd2a6bc06129ab140c31c54d39b1a3e42a68d30f0c81533e1678332963b0dc41b78b1d23de52faa66c22d26721dc2a65c5270cbd04fe376813ea993218419288b0a98f0bdc199402b8b3200aaa62c0cf06dd530e35e86a0a983229c44e82daa97f10dc21a8060a97b1aac353815b0b020182a5dc413145a122c0dd8730a97328344e887431ddd28862448a2106b952de2188fd2a96b0e8c1ce8bb2a42b1cdc90a872ca96723dc47a8c08a96338e481954af843e1dba5a0c317168152b610e836ca957243c48594a990720bc2a53cb170e723652a52c04b0ab9528e1508010a9432294398549f87ee06bc0b3549d884e1094030549b86764ad2a4cc433292f10c40305495921e242c2198b2ea92715b44c6549192564cb2a47c36d1d5a0dcaa46c93f2659522e39d8e4d100e3b7aa44c5191e65521e14c83f0a90b0e3c1b89044a907217c430800e9ac71a445a78d62a903031c9e5547f8f261e845ed4cfd98f21acc636406b80d633f20e8c06b03a14cce0359332a67301ac99c533f80d64cfa998c06b26614cb6035932ca67701ac99d52f580d64bd2004c06b001133ce0358cf285e301ac1784b2f80d62cba014c06b005148de0359236a41b01ac9064ef580d63bd2747c06b1d1d3d660358f58a04b01ac812505980d64162810c06b204140d60359034a03f01ac80f401180d60042007c06b001d004e0358012908701ac4214f6380d63d8a7eac06b1fa93cd60358f349b5f)) (q (ReplayFast.packedGroup 6 0x588e1d78cb8a11f11c4119876527561e3c23382af2c461404281951f1242232c463892312321a9c79c85c92c02056403091e10fae0ca416d84970e66423ab11c4d70f1e232c463892312321a9c79c85a709a2172428285530f7a1cb4b10c8d12a9d587ea5f83729e93472474144719e9211c2b0ecc1317f60cf41f1561b85b60182b0ccc8f1882325463185190c261d044278f0cac2f30f463c93611921585606480a8ac27323c4008c949e93248c7a44f0b9896310c6178bb71e163132b08cc1d183238b4613560d80f23ce4ad5556f867a0ff41f1522f97fe2f246f18c989e931aac35381af1e722cee03d846e84674eac3c78b3b28923d24a8f816307d2056c48896010d4e08cc2308465245e5564ab795df8dd253baab7c4d70f1e1c145bc85db0b9a13cc27b806111b647848dc522f8df253ba119cb3b1e924eaca8f81632c021a9c1f4891102b60fb41eb944909ae55bc23a929b00f60be403984f309ee018416d960d2ab608cc3e982272bbd08ce3c787c9245e08cab06c6e72b0e23244a788b30f9d580679c84d100e93d2659d94491e9211dcb00960d2ab6583e33a9606ac1b512423b807b0e0a2324aad55ad871e56b2a0ad41517cd582e1cb8bfeac13321c64d8c631882403428c8f36ac0f18f4a31951eac0b1c7438f88b2ac0301ec9fb55f3960623449c58c289e93248c7a44cb7996e3042af5c3bf06dd561e2a785ab0c153d2659d951f035e518c35385a709a256342834b3b9676111c7a486af07d224427a4d5eb088e56ac9d584d70f1e3d24b009587280e581400986e92be65792b02c4d70f1e57cc2845603801e006aac3d3ab167657acb008f49088e56acaed84d70f1e1f1c3e485090a1a013c009805f0d5e1a9c37c85db0462236c459833109423dacac380a71f3e04b4a375601aab63d2622395ab09ae1e3c6658013001e4f0c2848a971502201c7a48aa91a8a234489887c70f9a006c89995fd8486339aaf5cb3b088e0c1c230846b05f21abc35383e9122257aaafacca1072230a2af5d5db09ae1e3caf595f50f8e1f2c85d55ebabd657f43c795ff991e3254af18c6318822aa46a28e2cabfb1b9caf255eb8f1e22cc46d9558967757ac22395ab08ee111c66586af0026003c59d850aabef321c6298c8f1882326c64a8c7d0e76454aaf5d5eb2bee126624c890aabf7125c39b449989322442afbc4470d4e57acafb8470abf3305c47b8c8eabef247448555eb80ee111c35795e10d4e135c3c795eb124657d6aad95f38f9a57027c0cc991f022ffaaf4c49f2bd1518e0529462abe3406c60a88f7191957be1a195ed8c2649e2aa7cc4f192e317c309954eabd701dcaf082f9060e576c459891d0f8e556aaf4c49d0e6d45be6428c8d22de324a5afcb5f1201579e4b5938aabcb321c6298c41193640349798c7cabc7400c64d55e18a12143400b8b3aabb7153c2d5850cab8b16ac45955b580ba017c22453b58a8a133c28453aba76a512400895b52b8a56e49d555c58eca57329d5d5b5276a4eaca24801108d6547c1f4891102b60f5c23082f905fe0c1c26b95c52bb6577eadb878f2bbe1f2464d8c8717fe3254616900312d6331aaefd57b2bbb321c5ff8be5185a403419d839308262bbaaedc01911b6575ca5687d309fa0184aecc22105b5575e3e388b30b56141aaeacd031855574e65088d4ab8b56d49da94492b8956d69da944900220bfc04395b50eca0802ae8cc91187a322c62f8bc51e1703a4785508fa11e569e64b8eeb187d423ead3908eab6b56e4ada4f81990e3e0464a55cf90023ba2adac07727560054ada85530c7a518ca8f55b5a76a3ce400c95b50a0d57265af95c9190955be49186a6a7574ed400c956f27561d94ae395cd002205840db86a91e72160415285050fea1ef443855cd8606572e14f8200ab8f11ac2368010a75755bc9da801909ae1e3c28584470a12017c9a086a7036e0044043829f08d6571c3e687c72b8237449d555c9991a1ffc64955c7836e5716008846b2ab5570ea5a88d2ab832f9464d8c8f192a400c1218aa91a8a339aadbd569193555be9da95b70eca55bc79c95b9002206dcadc9447002156fe08190a9182556f6aa38d712b0a313c88f8bc4ab77304c6f18bb0ab730c1c17f87f4aadf55bcadd81b72b7156ee35481552b73004404382ff040156de00c850b088e56d602e956eab6756c45f28c9b190e305c6478c2d192a0c5c4278403242556c65ba8c9aab5f252c45950bb990e2f9461690bb193156b64698c98aadf55bcad5c1b7035e1aa2ab7c0152add518e0c08164a76b01e4a31807b276a11daad4c7c32ac7040c60b4e6998c639a462053b5a76a518c03d8079002a1bfc66686a724a615e40b2805b0302060c0bf82ab2ac656362a9863c9bb70cf46ed53d388124f4aab1c0190a0e1d94ab188c72b1a1f5aad3c8d1187a322c62f8c792b4b38b4ad1cab51e9d564e5f78bf71c5a2faaac6c201123209ac13384bf08dd4ed6a31807b00f20064ac687652b2615e42c385d30a0a1f149da55a1ab4223445f08c131852322c64b88f7062e213c4008f68ab4332445ef8c272b3f0ecc46a559d826604d40c280dcab371d043c353b5849e4ed2acccc4d0c263172acbc74118954ed600a82010556016c9da5595992e324c83f8be2ab27518c03d8079199611daab9d57318c5564621d8910ab1f) (ReplayFast.packedGroup 6 0x17c2d396852ce559a60aa815f2ca759f403046fda85a1f542a285532cd24544223863d2ca61bf446656538d560604a089652ad13111c3f95669ac0e1f542a996870c7a06c42c384fd0f1e59a44309483226644c472c8b92acd31fd4b4494a32d160a5cb34568b80c20a9c0658072ad130354066806121c22b945318e5915a506c635381b10d5d5a1e285844700ba017c35396858d5e401cb41c01528b95a062288c28acd3003c89991310ad242dc540542dac0e21740168ccd2cd2153ca168935124e47844598701064e1fd400882a6a85b59a43e5854f0aa6581c42e87f30fea1604223863d2cfe245c45982f5285959fe35595fb10da0294b3ed0e100e159eea318372a83b0ceca0e5679aa3e18f40d8c1b128c559de28e864ea52f04dc58f92970265578e6438c8f1936578c4b58f26aceb154c2a7872cac0f581caad56738a761a9ab03ca312cd2154c2a7957f0f96155c3c79607126a59c484788652cdb0c9c4595639801e0592abfc6eb2afd581e3c796710e021bfc79c96072c6e135c285966d0d5e0174ada838f28c6493c1b781372c7159c6b379406ac6f325c5f183a12c6d59be35395fb00f23ce2848caad1f3a4242b36d66b2abe5572b35c8d91915557e4038f9d1a1e57ccaaf56698a76141c3ea805d0b561abc66591010d4e05940078865064a599e48b88b2accb52d46c2512591a24492b31c451184559861de836eacbf1ba42ee565d8f761f1c283563f89a21fe4adc8cbd07da1ac40db963ea34348b4aae88d119164684648565b872e2fd276ecc87192a3b7464d56598f7e1f2c2834feb8dfe219c7f5565790ba1fd2b2ad5b9053a1fd43fc858710e15656aca90a919162f846488c2917f623bc400884f2589594e32f88ccaca3304c7698bfa9c2724f4709564f97ca2ffc8c18bc8ac9b30c462b8c5b26c23172b25c0732c5559266278c131916317c5fd86131d061d0419e91c8a88f01e4a234f6791a2322c64b8c79187a3244ae78f671e9d564eac98bf896272c4cb1b5647a97e0db224fc49d093e1cd2b22c20100e5590e4978e12ab7b56f445d83e3142e551aa1bc937286d5216a4288d2ac830d0c93c4b1392062c4c580563f8bb6004a513ca2715a558f6204840317d158ee39c935aac73411c5b18c28ac6f325c6c38be2962728344698c1316262f82a79c30729e5567ea5f836eaabf23446095539928e4782119d5c90465511e03d8476a757184c796522d956225bc4688c4f1d06317a8b7c343241d08ce5558d8d11fe45ba016c78f275608ccb1d802d0eca56e491684fb2892140428194472abe589c03a96370f760ce443887f5053a018446d953911c21c14575caeb0c79557ea2395b91a2252f43558075053a0fa43fa82db112e21c2a23c9232c8548b6119802d2b7258ec9d5878f288e06dcb13922d0f8213d4b1a522da88e06dc119802d2b7248b49d5878f2c4a1fcc2ed80132c7258daa23c233005a56e43b2963b27561e3c9c18d110d4e511c03a8581230a5832916c9232c7611b42328233005a56e43b293ab27063444353807515ca1604b1291850f8a44c4acf8a62806f4cf41b9402d805a5904a24963b2c7a557cb138233275600dc2798aa4806f14ecb1f402dac825124b1d963d2abe589c1eb82332756135c232891d124a1bfc3758b93197a1fcc29d855312162a0439c802d006e2e64227878f2786399c56987c70f9a006c5318811245a1d5c2b48ab3269a25c4b22563da89258ec11993ab27063444a5e86a7053a14ecb2387f500e601d43c7963d2c19591e119963b2c8752f414e9642ac8b2d04542564392421fd2b20d63b0466111cb1fc7f907da1abab1ec7c710e158eea2482332b7211dca2482332756248cadc86ab2c36059402d94570fea248423b56398f7621c2b15c00f2c19586e7fb800e88e358942388504ac1f4e0c3b2878f0d4e16048c29634ac1b234489855fb8d4e1aac29d94632b19557eadc8232a4072524afd518987462efa238c05f28b908ce238823312220fa4218843323120182119d3ab046611c490184fb2a3e12640b189231549480e9d582330eca11c4b0d960d0f1e557c3dd87c30f8258949b29203154a004c24c86e92c59480e9b2846519962e4c00993c322662a5c00d95fd062e213c4009202aabf4eac119876508e2586cb0684d70f1e583cb1596390932589cb009635002613e435786e907da0fa40ad955f00c20b6c19683292152553ab1cc4990df2004cb1bc00f2c6b2344569562b8f1e583cb068474ac3701ec17f82f91e724d94357807307d2056c27c961aac4f003c2e99364ac1f11ac24c908f91a23cfa24ccd112c021a9a238c4710932583484796272c5611dc03d8f390d4e2324b078704ab5319d4ad4562b8466589c28184fb211e11c4b06876527561e3c23b80732c5658d2ae7cc131916325c64895cf17f558d664c9633ac16234ab18ceeb188158aea5f8eaeac4f423c238960d04661d94227847700f63ce4b1387bb0d5e04e4a3184932c5558be48186c718963ef4626562d991e326c6298c41192a4d8463e55ed982e323c6298c9517ca2ffc631833d2bd958aeaf88c1719362ffcb099629867a53f2b13d08f2c1a11dc03d8f3908e208cc3b286a70d5e518c2499627119a1b9c3c795bf0f8a585e4688c4f1916585c64b56278f7e426208ec11d04f158962d384d10a09))) (q (q (ReplayFast.packedGroup 6 0x440297fc3e1244f06640a6510180b2244448586ab0d4e060c2d3806105962454a334e3b982630f463c8c5f192230a42f7851908a214e45258a49142e351471d961c9ecf04bcadd95bd112e56145f0905d185133be63b8cef18410af644382bd10fd3b461f383e305d20a4271dc8b91bc91fc60aa806084cf23cc97f4059805a016438086fd023e0aac03b80790eca135c3c791010d56169c0d2815f2cd201c442687f111962454100956b047209ac13387c5097a0ce43998cb3187a31e462f8c910bde146471d878a85571c0403c93f6823f1c0403c91010d56169c79c885d2cd1016637e802d0f1e489c281850100b21bac35586a728c6491408e811f199a0ce413b96a502ca24dca224277801e0564b4c8060823f1bac353811d2b5a24dcad388d11826322c61e8c5f192238b44009694823b1bac49995ad00fb217449340598dfa489c28085030eca00b43c782ab199a3d9c4658ed10fae01f408f800f10d25a64b4583230fea018431e805902b2047208fc78f005a1bf43b292270a020aac7b388cb1da21f5c03e8ccd01fe047c355891f2d1e58d208fd46302ca18f40c1817f04ee1a3a03ecccd12aa5a9400788692d325a2c3fa8927174a18f403e86a5023b1a3c08f811d01515a96b5296b7a262583e6818b929ecf489c1558ccd2b0e1bf43b2885d2d1e1fd47b386ab122e22cca8c832d064e0a9a7b3c85d0fea5a3cb5c96bb20490aae37e92270a021d943c7951f28c618f415588cb0fae1a3c9f48f669fbf060c7ef4277878a04b413b84b485571bf491385010f7e013ca8f94630c7a1d94016878f05561bec37f868f2b0e245c48f80a711665adcb078327211d5ade81283212c71583e0c1817f06e60abe1e7812c855714043df804f2a3e518c31e81392be21d943c786a71e7256b4465807b126a029c127868f055640940b281e7002a04b4157838f29820fec46c95a19826322c61e8be118be30a41a187410a321144a2983e3143e2afaa08c51928a5489e91386eb0dfa1d943c786a70d565894a3185530aae153c3e287bd2cea1cbc49b817f01125044099960f079e0dcc1fd95a0ad0b0d0c799567f9886389c61752278dfa00b426b878f1196489c666967f2d0a1f1427f8ed12c1e245c48f86a52d1e1fd4b25800f2d320bd403096b719f202a4ab380e10daa234463c8c5f189e4b3467b90de99f3062467c56bd8192587ab07cccd2d0a13fc355960f122a5a3c3fa96b900c25aeeb4c9638ad73016c0ac8073054d5adeb1b8cb32d6b304c5f08c91245230a2b59ccaf18355a1e62b86c71885583e666802d124e21a400780112c1d3b4676886a6ad0b58942389693002159fe3de885d2d1e11c2b25c6ff2c95489e913967e85573ce403d805b02b20aac1009600ad0712dc25d83c51efd59fe26b88cb2ce3399caa755ad9e7250b437f8926a44f1bf43b2878f0f7a1efcb1285050d4e1abc0d8805d0b561bfcb1c8865122e22cc18583272b6a0dccb1b88d118262f84614963d15fd3e06a738216912f114461346fd912e1bf47c0807922a23ce42c0853b122210ec2a9854f121656b44a986ed244e1aaaad6c8971f024544223853b0aa618f448580791e72160438089152cfd3e0644b86fd0f1e3e04b3896852d06244448595fb0e3e1ba431e81b10312160429d80610aae0b4416a82cb0fa2519c98195ad04f15a0e7c0850b088e017402f86af2d060592b38cf81112e1bf43e7968709fa242cafd9591122e254a051c0a300713e06b388f810dd657627c0c8972ce21bf4b578f80ad633a045e256af922e242a7c0c9111216254c21c8f80ad5b1bb4b4456ab87720dc2b54c1652946176c356568bad261604b4787f5052e5a2ab49c7f306021fe2b42c6eb2ce61a9c35585530a9e111c39781a52bf5225e3c788972ab13b7664387391db9225e44b86fd0f9e154c2a296930a9e3fac26b878f2d0a399c3808c1319063cfc64b8c9110d21ce4408968f0eae18f45698d0f019a2c0c7748bfaad4f092c10056a590d25a8eb478072ad0b142c223805d00be5a12b49d6932ab55a8610d8200ad3f4c2c09983c503cd5a7603b88712cd15a6e35385870c7a57ecb3f807710e1504e483890311e6504ab4cc869052e1fd2b4bc15f00e15a4e44b86ab0d4e5a4c37e87cf0aa6501c27e802d0f1e18f4afd967f10da02940d2884d0fe201c410d8915040208e41358267097a32cc6098c83192e32449d688112d2b3474af956938dfa1f42b48d0e100c15a26356872f034a0592b3ec96b1dd156fe26b84472b7e1a9a44bc6fd112d59be113836caca7253439981a50111581eafa9542912f225caad55d98dce233244bd5d9112e154c3e755d989ae1e3c22386a7119656fe3759620a90759e4b37542d8baa3ce26c3c6ed0dd2004244bd66f2a3e18f438094628dfb1bf4a1696070f1e361c8a88581088e14ecb2c85532906225c3f896532b7e576431e565383b24c7aaecc0d5019a52fc03095d900e1520eb038d8722a214ec2a985812cb2111ca16878f2cd21aac31e86ed2b7e035406696529b0f581cb3e8d86a5ff10241f34d87ac0e1e3c6c388612906217c0088a6325fe2b4a6c3d6070faa153c2a986fd285a5a2427e87f50c7a06c42c3968f2d160a5c163800f14c256bc5318ad302064d345d68d86ad1f528c3fa568d836a02a237ed6070dfa59f6b2c87cb00ba) (ReplayFast.packedGroup 6 0x39344838cd118971b1c6254233aaa257246428c8117b6308c63f955511de213c18b82332db53a465738a8100362b8c56e8ae90e72204474892ccaaeb4d946e888c72c962a949a0886b2cbe53bc14f83f107f6108cae550bb9fd60164aed8509005a0b2c3c795af2c2e1f2cb3a90baa80f3e744b58e4c9cb3322c6128e5917b942ee9b2850b2c6a017c02e90bb271237449a096e3129e5bac03d95750bb6501ab75c01126be408c17b88b2adc701e403b88732ae959d67f5802d00b20b2c3c784d71ba24d94ad796172c6a4d04aa895db1996047c46586a72dc6080cb3a56e3aaba1d6c468922d189e325c3638c78aceb0044432935f05ee599ab0bd5af1fd601646e8802d05964d9426b878f0fa258d49a0821d2cea588435391510df2585ab3ac8cb2b7d56be7f5850b00be0164aed8509005a5b8c3e5957f2b5e42ee11881fd07e2108c85d55af8f1e016401682cb26ca3fac28596e30a121f2caed957f2dd60174b76931f1296108c0f0967507e203643748375096256bc1808872addb55fc85d56eba68258d2b71c059005a0b2cb258feb276a576c9b287d12dba2a949a0821d2dc321acb2f9616ac97058437686a8ac2f4d7c12594ee9fd7016401682cb26ca1d947f587bb0f86461402e96d707f63dac9b28dd1118e594c3c795cbab6e326c64a8be5185a323cb09884f29c94d7eae580109fd71d9402c802d05964d943c78feb0f7a141402e938926be55629c4c42323fa4e229afc11f0f7a14142d5876500b24d943c786a7123e1bfc48b964b1166546400882f70401438642e95349fd701646e88765005a0b2c9b284d70f1e43843eb85050c2201742d58feb26be585cb29d34100ea58329afc94d2ca61cb490a86d527d202ac9af560d8fe65a4c4384feb80b200b416593651ba2438428285ab0f1e232c29496e12c2e3facb49934100e25832b70c02d05965b7637586a6ad3723bc7de8b011572339a870c7650f8a13fc99e803707e20fcc436829915a6298c58ed07f00350b2e2d38447267a1d941f883f3006e058c436829d0532580202cc0592c32016458e82cb2d3643825bec07b16f95a6e3e3969aa1c3016458e82cb21c25a6e29d88e127a706c431e50e180b21f34b7093d321c2558ab44c8e308e20b541b750e18aa62c7431e96e7163a13f402c85530c7a035403080cd27a60b2cb70969b11922de45c090e0a7a7016458e86750c7a0b2c9e987c72d114f4e02c8b1d0cea18f416593d32d1314ec0d853d380b20b2cb7084d70f1e1f34b448c87182e326c64a8be527a62ffab56cbe517fe5b746165689963a13f402c86750c7a00b406a80612d120ef4a5f8949096e0b3c1b6568980b22c7433a863d01aa4d342a793bb91b6485258ec2cb2dc2016428487cd163a558c02c82cb0a121f1c22396e109ae1e3cb754b1d80b20b2c28487c72dc21e3c58e84d7190e326c64a8c5318fa1ce45ba93ba963b016416585090f9a1f1c2a9850b00ba111caed96e1005a5a243e683bd129259d40d886af163a00548035689888e142c02f805d2b6a078cb71823103fa07ec00a87f92d5a5a2443586e9061253bab75cc87182e326c64a873910222dd41a196c121fa483a165c2cb00b2586646d890aab53305c64a8be520ba30b2880d61918a511c64718370859711c428180590f821f0c3dd96e105965bac88095a92dce18f2880d1010c7a2324ab192c901560ce44a4873703c250746318be518822ffc5e4824300820e4c0749290add701643e187bb2dc25ba69158c9aadcf06c4a8f8f392c8f01e4a3151018cea558a165c4710a0601643b282cb077a591a165c47100b21eecb7082cb2dca454488056e5ad264b2476142cb80b25b843b287bb0f8211c428182cb1e7201e4880522b982e48ac64a5101aa3e518c224c8e10c790b2e2c3833911c2232446d88e30c7a4d341b680d52202112490a86ab05962e043fa447180b21f043dd96e108e257c43e087c30f1e2324b5d56e383620dcab70c8c700b14f4e40893d2adbf2f6c9148c22adbb204488956db95ae2202b43d68718c15b6664986c718ed5b5e1b9836d07860362b6acb7512055b4e5ba89032c7a305a7a3c2431e8d5b46481963d17ce388c60056cf98c2324c63d8f03187d5b36b5a8c969e97240c47f8f4b100230444f08c26ad9724543fa56c9a88a234ab5dcc17191e2f9487e834304861d04b5d89c2ad8f22a425e56c58cee4d329afcc531882318c87e863126be29b2b61d60b11a95b0637386a6ad7f200444044a586e212941b95653929a1b9c354872d0cda594a6c0d4bf1b015aee68e8e68ad73305460586c718095a760da969cad53305c64d8c2d2c264e2ab52cc2910024e2ab18d63119315a760d686a8a1fb43f462956958e4a12eab45d5190fe959160688d90a593161c96455bd863e0b6aaddcad3212a298aad3d4a305554b1e2c392c6a88b2ffc1d48c2ca2035a74a314f6785a2112a238d6250a0a11c43f987f92d26017400a96a900f221c271dcd9107a9016602c955a8dfb161c37486a685571fd4981964510e1016637e80592c86242c4888a3125f24404155917d1196245c35385a705e204e41fd84d70f1e3d9c71d8cb3192138ee6598c8b109e38ea7b3c4d70f1e154c2ab85010f8a3d9a8bec6ab0d5e1bfc79c4f6787f645f4a0e81390306518c05381e71ecd440602c890b122e)) (q (ReplayFast.packedGroup 6 0xfec3c787650f861f0446d82012ad62324471807b05ee1c1464a8bff1936572ca4e84bd0a06078478586f91f7a0cec5808a012c9d1be662d8e81178108de4a78059024e037408f858f21921abc1f5815b22a21eec3e4965d00be16ac22682372ada251cb75458f918e4eea08fc94f01ba0164093802d1222047c24c94872b5d047e46390c90d5e056c8a884d70f1e56dc2c793bb07e20a6414f806100221be4374942b2b9246e4aa887cd09fa326c08f88ff2aaa562c558896f2ac950ae03087c10a0658b29ddd0c90555163e86491510daa0f5c26b878f0f761f1c3e4965d0b1e0aac1f8829f002216cc37c86e92af62ffc63e8ba9167a2dfc64795e3066a562463196090d9a1064078885b1319253e06e8059129e4eec68886a70d5652f40b083eb05aa231c2d3965d0b0e569c2d3965d0b0e01cc43887f4a7770374b0c894f00b249f4a15802d00b2049c2d386a5088e14eca4e8553277550ae016805901ba049c3e0927d2c4a169c352949d11c24eee91e81890c79253e02c802d129e3f4ca5e494f81ba231c01680591f0e4eec155d3651549037606e8059024e00b43c782ab129e00b402c80dd055650ac3c7948526ca58d2a42c02d00b24eec155542ba6821a9413c494fa4fa169c93e86a504f20fe414e82a300c206244a7968d2c4d4eee35283f2a4fb1abc1f587f8a0471c040b18cfb2c4d0aae06e8059024e00b435386ab297a169c2c3829d204659641f8829d02c2344421282d50556058467680112262006c6508cb8a047049c06e8059297a0a7435581610d4e161c016878f07e2344421282d524fa40d48118010a4fb5614569522fad923262801c24b0611037606e955a866b321c64794071935047e5808aad200503769dd833500b200b48be816101ba047c3e5853b19960044432829f04960c94184411f81ba01649dd8335024e00b43c787d50a9e047c518917d02b6423c432829f07e2155c2268a878642599a2abc865126a59b208fc059005a56bc14c942b023d037602c917d02b605849dd8015066a049c016878f0fa21f3c2a9855711962a1c36a86ff0dd6004414f83f107f648bc218927d00c2079c27e80dd014e550cb03812f11a6313cb588c5ea45f45f40b08a870dfe0044125815b2b7e13f4030821b1fd53e166458c97280e320a543d5af0532086c7f583f104720fec21884252c0e234caa0494f95a63e14543433580b2049c3b293bb002a555c3df87bd009e047c4a78e15291a24442188433204a56bc927962501ba1abc8a883eb0402560c38283cf066a04dc917494f8eca4eecaab87bf023e0164093802d0f1e55d486486af22a2521414c83f1084a2334b6086f92b0e253cb75548582b6409464c8f9f2909560e03d824e823f016408f95750dfe1bac48b95872dd555d635395af1e720a64ab6555780b24eec093802d2aea560caab891108625764ad75583ab061f14b1855af8d4e1aac2d3959582b60182ac1c7650f1e1f5c27f958321921abc0ad806105320fc42129594ab071a9c3558f3902b601ec030824f1fd555d602c93bb0eca049c01684d70f1e45f446581612aea1a9c37f86eb122e4d7c008890b04961f5c2809620aaeb45f40ad87650f1e169c03082991fd60fc411c83fb08621094773954199163244b4d8c96a777016424c90c926ca2b4c0938a871d970e5c76553b5a17601826d6c393008203a46d650bb886224427f5c299040106765d48b7f190e2f940ce8bfe9f1f2f946208c63185a09745e44f83992a2f9419d92789dbf23bc4008edf1f793d3619d940284c7098c1844e91a332263a38fd6d918990b2e2098fbc84f30a941fc4233a67a3e3c01b412784662384093863d019a1c7c02c823304f200b41659673118e23245bc823309ae01640938dd104f21c7c9a6802d0c7a0b2cb39853b118e4d04ac180d5204e141c02f91510e0a01ec2ed87c911b6238caeb8f8306610b2e06680d5118e0b2a38fc127046619d431e80cd01aa00b446396c500b209e4165853b0a0e59cc8a885ab0dd22a94008829f07e2108c9dd42cb89fa4cf40309487154909e63b2850311c64cfa119c059024e08cc2a9863704f214ecb39936505961c7a58ac42327651c7e3c787d50e3e0874b1a471f8faa1e3c9f4868f0df65562284cc23100e3092165c12700b208cc2a9863704f2198429d96dd119909e63b28503006d08ce093863d019a035402c802d046609e45698e6b150109e602c81270f1e00b49a6863d01aa033411982cb0b4e13f402687d522a2142413c8ccb2ab114263c782330f9e13f4165d635267a521c0304279843a004414f824b064a0fc41b4827884671e3c3b28503267e4cf4030838f07e20a6458a412780b200b416582330aa60cd409388e10d0d0cd632c86a6824f08cc2a985090eca016401682cb26ca049c47586831e99049e016805905964d9411985530a12141402e876500be55043c781272c6a592c19a86a68a170dcc094836c866b1ba438f96ea824f5b04346852926ca4e243eb83bf27d2049c19a850b15a63bac545450bac965b74b704335a6825a4c01d833504f108ce02c802d05964d946e884d70f1e3fac28585092bb64ed402e90bb0f8e1f34aba8233154a232c7484233a682585c1fd84232aa2572411987571a1e2aac5818ad72b5e2f8c6498c8d1856213c7ae561787e207f4b6b55af96be) (ReplayFast.packedGroup 6 0x47be2c196b6915300b43b885fb044a08b43de955b2a964cf421191ef114a16c445489170d5522a699e8579084608940b1816107d622a28f7d55b23de0fe4b0385a50d5d47be0b1816107d6160c454c7bf0f1e0934b5b886500e60c242be88a923dd552eafb83f102c6056c154858300c201cc2be84d5119614aa2fdc02d0ee21efcaad8b092dc208bc2fd954b126a57840ad891907f1552e117801516125a34235846507d25b74198954b10c61724459568d83f60fe40ad81612bc25ac400886ff2d195ac64328327061117eeb5885faadc31efc584955b05aa088c9bb858307e25b76235846d2261160e2c18ccaa26344c484a9132adb7004415456c98c260972b58c91907e15a6e43188b2ad1b218c49345fb87ee0fc40ad846b08ca571c030833110c617ec459567b8f7e224c58487f4aceb0fe41848161002159c699e83f2acdb4d0415282010b0e1fd41828870accf4dfc3f156638d561a9c0ad857d00c14c36320930d0c71330e6618074acbb00b43b85659884a3e547f556378e5a12bc39756358e66156439855dd9612577411756318776544ab17c00f226149be430926eac33161c42f87f2aa871184aa156178c721904069868eac2308b43b845838b0601d2b04c5830025581e7aa9518abef0fcc1fb82ff0551578e4af89eaabc30b5422655dd85aa0fd2aedc01302c21ac2aeccc4118fa4ab464a4ea797c2320c7538bfaabaf089caa955cb90ca249aae2cc2908262feaae0c3fb2b5156fe36e8d20855f013c15751e5a3ca0182aded0fd1f1d569e6478bff21fa3e0aad0d33d2dad562e1218bd2ab13566c3c585191871561e300965eab070b4418455758e723792ab6c85d1979557e12596a0aa9300f401c865ea9072f946478c2d182e4eeeafe8d1f1e8d46e6a4e83f49e9712ec47484b4950f300c5e88f47183123ae0e08cbe84db232caad4059a4422c02016c05909a209b4b0c802d0d4d0c7633e934c855b19d4543402d84da231c0164127abe258bc63a95f11e963ef438f402d863a049c02c84d1023e09b4016948300f601dcaaf91b92906134426b82ad11d61f343c795c091d701dcaa442ada906134400c801709ea13e403d83390f8623ac43586af200e016c15681e3277523ae47586aeaabb0ef41b648eb9292401ca37817f11d61cdaa41d5f11f5646e4aba955d0f9a57da8dcc4fb11c2520a7d5c6e90dda004a18ec26d118e0c7219ad61118490c7618e805909a24544093811f04da00b4ab6801909ae1e3c8dc95752b061f34286833500be3eaaac1d1b92ab955d63e1955ca373135c3c784fb09e646e2ab6c07b2abf23243824c4b989631d2aaec4d70f1e58b43e095c09783108c1de9556863b016426891510dd2004c08f802d04da231c37386af02b6049c36a878f063a2f043e69100978313448a886e90026231c357815b09ae1e3c5e095c0a90f557479d8bf69783006427c886b049a018414a830905a20fc218ec4d70f1e13ec27984f700c21f4c18e886b290e2f02aaecf3b212e2f72aabc3f105ea12daaa1c3270975049e02c84d1024e09b43e387bb002e550c13688e104da0164268811f024e1eeca4155438a1a017480386aea8df3f7c803412784da392c093826d0f8e1eec02c84d1023e51bc46395e4a8df016413684d1118e047c3e487c70f76135c3c795430cfa1994a37554380b21344357815b09ee09b4463811f0f921f1c3dd802d09ae1e3c4649543193651bc9a695dcaa8701844a3949d065a238c25b412784da2514485805904da049c26886ed0f8e1eecaa19549abc21abaaa1c67527a5528619d8aee824f016437686e9002609b44a284d10d5e056c093802d118e5a4c3dd84d70f1e0fc4a43c3fb066909b602c84d104da1a9a917d3052cf52a1ea50872e84db01642688017150e09b43579151260a2442892cc4f0c26317a72ccdf11882318c87e8e2684db0164268878f023e556c37d86eb04da521c26b84fb2c4109b6aad86eb0dfe561c02c84d122a2004c37d8019023e2a1c00b86af200e016c156817f00ba4c140d8802d09ae1e3c2ab922f04da1f2caae95672abe3962136c8650f1e143431287d5064a0c24135826d014e04b43479124a76b598c606522f8f1e1d9427a87bf2be204e41b9963711a2304cad0840917f52a1e02c84d10d5e056c54393b522a200b491786ff002652443e787d109e20184218831d1226246c5e0554197da084c5e95497922213dca4b522f950e37443c79541085248baaa0c911150d4ed627c93b4a90b52741f84a8780b2134408f86af02b645443c7955b0dfe1bec37580132b0e52145439487ab7e13cc3e74a8780b21344357815b023e556c37d86eb22a21bfc0099587150d316e2098e96950f52143c79487150e13c4ab3955d11a2322c61e8c4f18b631e2543c865150e0182a43d48510ca13cc27b87d500c20c74b33548589ae13ec27c80612ce22194543542b884a0a54ade53bb849a0c22785c6131c4d316e40392f297830a5413182da929f234c37cc39d07422f3a093c2f5024d163e17a83f0846f0a541f84127852a0c04ae28060823f4544964969300250376191900280b3037402c894f023e049c35386ab093256bc79c83eb05aa01ecaa496730f9a55aa093c0dd2c320374463805901ba047c4a790c90d5e00b409383fb0b1e0fac8a884d70f1e08dc19a95b70daa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x320c5d18b77166a556c3c78c8b10ba098c4658c5f114a1b542288343123a282c5258a7b156e3d1c5f087cb187a146471391971b721954815861f048e34844ad9505083d247620188f31b1a285c9c583e10ffa44ba452c85d124e57ec7ea87f50fe656e47e685892f7d098eaad8e671906322c1318ab71416227463c8c13192e30a420188f30e722e8c5bb8b350f1e09b462f9657050a3d1c228834317c20f843e58a19143e30f455689d1160e1464991861d0c3e4e2c8388db9103a25fc123895884c7227401688a510ba304c6148db3023e5c5c46597cb0e02247479f974f15a6098c5f08b172e022fea131c8a5113a00b4b8b87cb2c2e111413157cb823e00b442e97caaedb23dcbb657eb868628eabf4d709109a249abf3d55b126a119c19397d1096e12ec81381230c815f961d68b22a2632e545c84a818022004c54045c1801e44c215fc8ef1e4e3e74726880726ea008c2ce83fb02f60afc1f8897f050a29543f285c10fd55dfebbf8c36afc71e241c089c49897312c64657e18c3e346abefc6eb1de95dfe6248f0b18b152a651894a92efd5f7642688650022003c00994df151655d454057db80f201ec431846f124d5f66b04858caecb1bacb1a86ab02fe5d92bebc1c925d55f5637597d383be1ccabe8d55b119633e4320863d0aa61a3c3ea81db2f9f0f1425e57cd88d640d403952c1ac7a4b02afdc6ab02aa5306afd88a6a8b3155c2ac8638914f5164355426380e6098c03080cb0c81098e45394c1052e098aa60c29729815f2e355966928b3518c3205127a24e1bfc305512790ba249ca2c9619224d047e2c4811eaf932464aad558dab1a0182be3ccdb07155ac623396b0af8b060c1b957c388d21c0449357bf92465efc35557c19a06306abdfd66907da11babdec0d127955eee68e8adb10ae4eb41708880af73456486f519f90ae21dc8cf8cbeaf6f0a74bd18ce315495ed605a8cdcaf6706440e657b1921e242c21782f10b5e16a4bd7c1b10c8129769418a5d13f53f061d38aab1ae236cc7e08d411c5e442c66e88c320315eae39c97aaaf5b33d448757ab9a8233743ab57a98c7a5e9c31c497d92fa290abd3d1492a3d5e96a04860d0b9e1fcabd1c29d26ed378e5fc8de3178507fe17e81ff04a15e8633d8638af3f333c4884fe182b63f84a98579d8af215f4296579b922257ac0678cceaf33113c9a25797844e0182bcacb0d29792a464bf8981152225dc372804703295e4eb378060a9f3092ca7c5791830a061c1b7578faaa654fc1b9578d8c061cb2bc5d68307e55e2673f8c98af0f39ac6435785990e39ac64c550d8cf64d3285ed0bd12fd3d266298c6321fa3d2285ed0bd2a1a2562a14c85b28515e0e4129746af0308c40fe9740aeff243c44e8910aefb24fc487577b9faa5d3abbcd74f29de2a941519376aeef242cba4c89f2e9236babbac75b1ade3ad2bb9c15b0d5e174cb97d72f07e55dc63148ab6aedf0bfc1f9576d867a2712bb5c5792ed616c27b0c32710c23d82902cc3d19061ce435392050ace317c3f195211d6d5dae44585dcaed302ac73e576794160e12a8dc90f2742242c6d78f350306546aa52c72103c25292bb2c6092c6a1cb40d2868101115d8e0c186aaadf72b0cb7d4b9980262e62bb0cfd510c240f2bafd49d08c212ea314caab1b6618a451d49cda06a53dc5698fd50b122732baeceeb186d4816b60853b24092e56042807f22822e52badc3bf17895d6699188bf272d5d5e1959756ae33181cb8c5757877210d44a584b6aeab3bc44b592089ca309249d646358c6a18b405e8e50ae7f209cb9f5753885659baba7d6192e9e0042ba8c21d2aa55d3e430968eae9b086c14d82daae970f140f084beae93061c39957478b024d02ba2c5892c3249bcaed574382b61ac2ba0d5310b021fe2a98d53100c15cfe215832b053a089c16d573d85e2243ab9dd67d1d515ce695a8ab6ae6f0cec4e857359dee58baa7bd03529ee2b4ab99d3411f0e1604a4e57318be61c42b97c46108c658baac6d6eb01aa5632b96d19306c95caea4e971aae5320942c0860509fa16c2041c0810106123a899c00f22655c9e2db8784ae4b0bc4488572390c20c9c2308f6109755c8699e971b87e60fc40ad971aae3320940169718ae3f16843ab571d80c2077cb1a571b853a0182b8cc8252e2f16042d8539988364e62b8ac6730c713a963c784d71d4a00b286dc9810842436c65f4a238592288a93ac6d124ea240ab89c4e910361d5ab88c1c70e355c3e2df9282a7532aac6c693a89c070784701570d834a05fc044570b8c72190433d9148ae132b149bf8d24ae0f149401e54cd80be5332b82c57d00e55c0e2c09590ae03033432056ff9f860b54414822505e21604a2e56fd8dda1aaab7dc5670fc55be636886cf12fd539620194e4adef0ee49064cb58cf632d2906c22b241a1dc2b7ac76310564ce2b79c0cf06e95bc63a18784addf0e845ef880117b933a66d98d8d19d144de4bc913699d33ba46748d48addb0e5c5f54ae5872e2fb2542cae52a262a12b75c0d50c8106560cf8194adc7102419e83e0a46b1d1491a4195832a044ab70c3a117995ade3b0802cad1b109466a56278b521a9aa22d44511a922a64548c3eac0f056c22651ef9f5a388a454cc2f0d8e30d22fdd55b005a1e3c3b885fb044a22a4235846508da47bcaa5d6271a21) (ReplayFast.packedGroup 6 0x5a2e44e85faa24f34440384fe79fce210a7e6c85d10423f3489387f52d1e5a2c8f08557054d17062e086410c721a3c094812501a212f425c832d0895170623385c0af7f1bac37d885d10421fd4b0b8b2aaecb1aac3999639834a05fcb1c56e38d56190439995fb834a518aa7bcff50d4e181c30097d8a9eb15e4030545990ba2084848528f91e65b8a910c6ab0c8206bca315091ab7209ae3fa8b9d0ee1098eaad82632922098c7338c830e722e8caad878f0d22325c13586d50df61bac79f82dd08d6408c6459091126a0c9c15f92212fa251645fd833b251d51662118b1529e94a3e733955b04d63cfc8488327126a320c64b86d50df61bac16e82632046322c348878f17461ce423582bf24425f445fd928f2d1a21242d785a90c8218e49b280d7024a04a425e528faab6098c1358e671e7e11ac8488c83192e1b5437d86eb05ba408c64586910f1e2e8c39c82bf24422adc53d880711de317c01694590c825f9c61e80ab07f61464945865506fa1e22848ce672ab6098c1358f3f2046322c23582dd0df6317c37586d5192e320c39c8ba30f1e1a4484882bf135a4884947802d0b5e212499e8236a4432a7453d880711de31e462f873917462cd43c78c4f0c261b1ca348e8d21be193c38a9417160230f404d8191155a1f2c21f9375040e2f82848cc29192e320c645880711de1e3c5fd95c5198a3e145808df515724884afd8be0a04749bc7ea815b19f5273679f886508d6408c4e6426b9cce325c1318c832ab609ac49a846511965efc62f426b9cce556c1318c9719061ce45d18b77166a1e3c3488c2904d6232c79e8d112f7e22744998893005a31e4a7b8c8b11de201c15f89ad14f62adc9478c4f0c261b1ca348d55282e2c041a2834721225fb4270845708b23302947ce6718f230a4947833b17f6585c65a86410f962f145b180ab2fad0afe5558d8d158a0afa947ce6718f230a43c797cb0c82585c65a80ab0f962f145b18be1039203a4121928f25d54db69b68b0084d7399c614955b04c6325c6418739089e11ac236962f10c65f244658c5f04d6313c3098ccd19165fa419d834717f65fb43638d110d561a9c2c18c7902b60fa42bc976500c21f541109552afdb201c39c8ba316ee1e3c793941f16022c1c61e8aad14e225c43e5971326ea3e745f084e1073205c48a757e99916201c477878f241e505c27386c7187a5d9463c426baab611ac236962f2f2a5fa419d8bfb1a221aac353858302b60fa42bc806104420db4a47826b1fd55fa6aad846b08da58bc3c78d110d561a9c2c1815b07d20fb42bc80612f960884ab58feb04d60db2be5cc971906322c40388ef17f65714afa8f852516464e26b9192af2b161cbca54a98af21a9a131c2631c2a399caad82631256232c62f951b189e304c641873917462ddc59a8c292fd25f2c36a84510686124ca5457cb9256546c62786132f96124c55b8c8b11ee5faabf4ce671852556c131892b1196317ca8d8c4f1826320c39c8ba316ee2cd422783432fd21b5479f97ed2953322c47b93e3072252a45fd57ed904656e2bf4d55b20df24ac77a4493904628c2131ce671826320c39c955b0f1e325c479826308f224d44658c5f20de313c30984932f7e1b5479f82dd06861bac870cc4f0c2628ec53d89d1153e2ddc63c86c71e663d5c28f871521be39dc0c8912a892724d46098c9711e611a4233962f1e7e0d0c43189d1138a2c0455490e10c025f544528c8b100e4dd4774820317f61aaca318492a1c3304c64b88f313a22c046278c790d8e51a4a0b8c8b0ffa3fca837ce672ab6098c49a88cb18be325c64197ed2f7e1bac7338c132ab6098c6418c97126a232c62f97ed2f7e3cfc1a183270daa23cc39c878f21c2322c40397e914162adc83787cb17c2090cb9d878917f65fbc1fd84b727660e3c9ec8bc4afdf090c6458c9719061ce47c28e4d09ae2c0465a89d1178a0e7c325506f98f2317c8378c3cafd3399c641955b1e7e1ce45558d8d1d4a39341fd97e6a0df0d0c6418739192e23cc28c8f330c3e18746458ba316ee2cd475b8db910b2091cbf48d2112b2102c32a8df520dd4386aad8935064e5f447ea969921c15efe39c97beafdb399c131955b08d2119c79f94c0afd314646458c9719061ce45d18b351f0a393426e8b011a4237d44e886552fc3187c902c6df1a3522967ea961884c7399c64b8c1319061ce4aad8c2904c61bac49988cb18be22946278613240a5efe49397cb10ba2adcbf48c8aa40b100c479844f0686274450c90ea914b556c13189330dd6399c6098c9711e6320c3c786ab264a22943538c8b0a76201c902884d124e107e0d788a684c7399c63c8c13192e30a420188f319061ce4aad8263189e1b1c4818afb1196317c30983431389098e7338c13192e30a42018c830e72556c3c78263280e39345808afb141a37d455c8a15083e232c62f97bf2f961b54afd8f4717c15f2e3c78927109a37943c38c3d04861f2c5f057bf941a304c7a38be1089e317c55c8df5192e304c20188f30e722e8c59a878f0f9630f428c8eb709ba36e442c83432bf627441f1819b2fc1107e1318e67192e320c6098c290806393457d8a152ab6245c20f55fb98be2e8c59a878f0f9630f428c8eb709ba36e432a950590b2348220fcc13192e30a420188f308a20d0c87542639cce31e46148c971826)) (q (ReplayFast.packedGroup 6 0x2cd43c786ab0d4e490c0aa85810fda07b4030802d2bea0ac4b8584512426313c916843f1e6e1e1427084e9156e257c6d99073130526fe24e84832ab65b8c4df5243a7065a5c35549bf8ffa00b473384832ab630a4641873904c61f3c6098c9117f60cf413689bf0d5604e4b858c4f21b2114450c956e937f317c6098c2917f60ff419e8c830ffa00b4409881510d2219cb17818d109a1ce45d18b77166a1e3c45d93830d561a9c0af856715a607b4afa84512e16313c9169213087e1e1455b8db31d6a41cc3aa8983137e257a909c30f049212249d68d451451131e6b88e30893b399c3ec8c2919061ce41318c1319221e3c64b88f310224e2c2018b0115f65f9c5568a1525b6131c3ab44839cce098c3e8955b0f1e12742418eef1f7b24bc77a4eef992e320c6488c8b0ffe213c60988f72e122b5c440830b0d561a9c2b38d25158e2b245568b0325b6573c7de820307720fec1ba946308d2069425a4acd8c5e286e05e97b48907556c1318e6718261a443c78c910fa2094c24e8c2914365c7cb408c791906322c3ff884f11ee2e8c5bb8b350d561a9c09c85671e0e2b1c5668ac5141a2ae450f8ad710fe22042f388cb18be3ae41a1851d07c6120c7774a1b9906322c3ff884f11ee1ce45d18b77166a325c9c5840324262c045818f851dbe5f9c18a8aad15b62b2414692db10fe3c1c2cb84c50b6a4a0c52f89d900ae259c003821708aa04ec1a094fc893b556c24e968b143548b607780b52485286eaad86a70b0212743558ccd2706098c3e88e671dea578c667890902b22b4c50d8181043a0dca50dce672ab6333424e86ab199e0554b1782dd0ffa30a460982632e3e11441a186a70ace04e4b148c4f18f21f64641873919222e8c5bb8b350f1e1a445fd95f507fa232c62f958d0c260ff422883430e7248b4a1f8ce52eea02d410a8a1aa87f184c39c84e10c560d7c501943f13f948b687b80b52459578eb3490092c5d563686c93ab94320f8a50dc61308a20d0c39c8a1b245a1b24362897f2f562aa46a28cdb1be2355494c898aa45b43dc9d580bd19ba474691697aa9437184c22883430e72204c8e886c9130625fc4f3958d2eea08348ee895f07be14742668a1aab1b18ac2708cdd06be257c5108a03048e21e468e93aca3a311441a1873921ee4eac05e8cdd12fe47444f391dca3a30ff42288343245a3a0c3ab8a6d1026336c50a897f1cb647441ef53ab917a22ec39c8eb52756280c4fe84e1287f347466d8df1287d222e23384692c5d12767338c8304c6324464b8811182623cc39c87cf0fa2556c35586a7027216041a194fb1852232c62f888b17f65634627941918f224dc49397c309395636a5f83b92982563423481a50bf5506636394189117399c64182631922325c4088c1311e61ce43e787d11dd22c0455690d91d4a222c62754fb868623cc201938b08a253ea263cb77166a0d0c22883e307c227440f891dd098e027caf150d9a1b2317abf3c30f10ae484abe8c6412dd62cbc6cecd9d12215f2e6138f4717bd5efe59789110ee20b542214a5d94ba0c6259dc07916755d167e186ab2e730b540c18060ae3f24b477a56e3922a4caa4f6c48909160b7c0c789ecad1724bc82c4fcb9f965c92b43c59d2e3d58a635594c127061a9c0aa8581199e59a224ec6ab2c6a518c24b849d06dd21be03c807710dd567e40b8cde9fe7219c7f95589827e1a9a870c22921a1408e3a1874512b610fc8a1864e8ab315644534c4b8e3e22a4b438e2d18954026b47827700e53c1e3a090088ab335b435585590a96055491b8b112e2e59a2770cd03184529460d481b3026922761dc959e91275664bf5488b8d4e160435593832982190431c966910da19ec16b8d81229117ee19484b48b8323ccb144263aab6098c3de8e67187a1704b6e8c9711161b5437d86eb1e7e5efc62f8c792046313c78586c7191617ec53d88ef1e0d222eaad82630b825b7473387bf1116224c770885d10422942449c2632ab61704b6e8ccd1fce17ea445d55b2dba2274449888b2d16294667697450fea58bc152912691172274aad96dd2c325a2a2e0c2632ab65b7413187bd1cce30f4aad888b0df6317c28c8f3f05ba1bac38086ff0daa304c3df8be12d6e325c47989171f9a322c3a083432f9230a487096170b81222e7338c1304c61ef461e87bf17c2556c44584932c86232c6458c2918be1d04be5488b9cce222c6278c1304c61ef461e87bf17c25adcaad878f192e5b8c4658c5f0a32184c528834304865f4461497e92c5e5f0c426885d2b125ce464557d186865f247a384510e82282c645885d123929466098863124e5164645834304861d0495a8a50adc7222c7338c97189e304c13187bf17c2556c499893518f230a436389e1160228347a3488baab6222cb3dc92b2a35222e733955b04c65adcb3d8c8b0e82304c3de8c3d0f7e2f8464b97e72fa2232c62f85192f92514c6148ab71b665fa4b1797c311162254b7187710406585c5fd83931a915fa64328467124d5f9e13196b700f2229abe8d55b1cce098cb5b967b19161d0460987bd187a1efc5f089351852232c62f97cb8a325f267a38d1f28a559ee3de885d104251643b88927119659ec4999616af7f556c37586fb2dba1ef43df96b72f7e17ec42186390c82034434756dd906628c2770c5fb106a222c77096dd124d) (ReplayFast.packedGroup 6 0x12043c2426b84d603745d387c1055a58b49f8c7c111b62384353916f8e5a17242d2833884d703745d382ad119203743e187c1009e5adc47188e127065334b7a8771044a51742c3858104d6018403b80732f2203240ac935101fa02a2135c87104d52e9e06e88c9174d36b62738c40974f0374bf6958d190e2e9c15680dd0f1e36b43e68e7998a6310427395fe9b5b0ab45d3962901ba1e3c3e995b30cfe25241de978d2e3a52fc02d968906da0b3c25b84bf288e07840ec80d928c6005c73c4ba781ba5aec06e88c7174d224e6088c5d2b3255c45e188f31c82224c53d4ba781ba2e9c3e682ad182e36b47eccc951022314c62095e7185936b61568c1701ba2e9c3e6878f16ea1ce46d6881118a643f462084e722dd36b639c8c4d2b3230ec7c48dac974f03744638ba698c33f6447f4ba781ba58a415687d32dd219fc4a483bd2f1a5c74a5f836d04420b2416b82cf19c61fd43fc84b7097e2a94183858703b2003a59ccc7b18c2184c39c8c93174e2dec59c8c3f09ce14642f793df2d9e35cc36e86df149629245558d451a861d5caba82c127e158a6b1480dd2fdb231c64d4a81801e2a02af3d5e71e2513962728c86ac530374b1497eb918e305ab14c0dd2c525aee4638c86ac53037415688c709cb1ce44798c9518a6318c63e881106865062156c0dd118e1f1c3e4804f0f761e3c6208c1709ca0ab44648c630a32558c6318be5252e385c1a1824317922afc1cf80e924fd139606e87bb09ca231c643873919362dd460b87c718821f245f2878f18a65facb8c88c921fa58a4b5d8bfeac53318c28c90fd18a6321c39c8be51b5a58a2bf5c0dd118e314c64d8c7d0d8e1f1c62087bb190e139c39c8b75182e23241a18f48a52f034c1e1867d252d3ace7598ab6a4cf0d0c933558b946a27c2aa0cab728a536b61de94bf1b8d2ede5e9958b17da55046d68bb6ad8f25143e387c9009e0f240f08683026a1cd49a881b32d8d5b8e1d58e96ad770cf410989c51552350aafdc1e10d0604d49a881b30971371e273836f06da02ac1018dc6abc707ec01d455997b2315c62385190c261562a88c8c901b91396ac68c9b2bc6563406e87bb2aa257c43e487c70f1e321c6208c17191e403463e88c918c614645d48b7f167a2f9470b95fb06862adc68e84e509ba270c5558d8d0c3e2bcc3669510ad2f4ea455b5629af9230b2afdcf9d1552351470b55e3ab1a03743e487c70f1e2324af182ad8d5619d415695fb0c7957be32295e3abe25aeaac6c8c701b953f616782d5097553de1a187390c26270c462920f1a3a13a427087850f0e3e3428f82491a4202cc65f543fafd25f0ca7b4eefa442249a437c86f2f853ade1c98bfa8ab30d0c241d10928a50376aad878f04c6399c24180dd1922304c64585591dde1f1461e88cb192e200442788f70e82317c75b8ab7158a599a777ce6717c2098c3eb80dd0ab2120cb5b955b0f1e232c6458c131922317c77782432bfa0d0c55b8abf1b1a284cae78cb522ab2f1489ec0e921c30e7c1c44eef992223dcaf78c4e962708a416d4a5d8bde213c3a08ba316ee2cd462f8eb70a32184c55e8ab91e1a356c5518ad90dbe1b742a0888722aa0af4950830f227a1c6a2acce672ab6098c06e971f18f2324424185590f8a30f42f782532c8630a4645884f182623dcb5b8ba316ee2cd43c7968104da317c75b8519156e2af455c8a171ab62a8c56c854110fe221c8aa82bd25421ff41878e450e361c6436f86ab122232fc09c83fb218e5874b0b8c4e8ab3399c5f082630906556cb218c2901ba304c6458c910f1e4eea06ec4832d6e399c60982631922556c06e88292c861dc461496ff17f60ff42ac905d17c11566414877121c2087ca2e85812e89037673384832d6e556c9c18ccd0d561a9c2c080dd10d258bc0af81551ddd037613180dd0fae556c35385810d5633349c18a5d1cce325c24196b70f1e232caf18c5f0ec648dc2ac815502b2313cb1782dd08ce249c49b8c79245e1b1c58940ddaab61a9c2c086ab199a4e0c52e8e6709065adc06e88692c5e0554870806081bb1604af192370fde05540ac962f15a6119c06e4b1398260d0c3098be1192e23cc5d18b77166a2fecb28840907262c0487b8b131bea274405a845d2045297624196b71cce556c52e886710d258bc9c186ab0d4e057c0aa85811ddf2b4c030822321a129767338c29192e304caad9383199a1aac35381390b0253ec3fe95e2893b0244309840311e6240c57d833d017a27143a2895f1372260c0a6881929f5120e73382632ab61e3c3e8849d287e3bbc7338c8304c63244a1f8c8b0ffe304c47b849d08f2120c42687390fa2094caad878f0d2224bc7ac88cb189e317c1a18613138a2744a0189c3241e2aa456a8ac70a3e5eec2748d4111023c1c15c8a5ca87f1274aad968b093a556c733848310ce21a4b17818d109a320c39c82630fa2304c6488ba3166a1e3c64b88f310224e0c35586a702be05542c087ed15a6232c03081ed18be0ca41a1974d07f624045808b0315722744bdd87850c3e10fa909d0c722151276733955b04c612746488c131906322c3ff88f7090621bc39c86a72982159c6278f07158e232c4dfc34321b1127624e84832ab65b8c4df8e670906556c64182630f9e304c648826d18be30a45fd83fd067a21a4433962f031a213439c8ba316ee))) (q (q (ReplayFast.packedGroup 6 0x300439c98110d060f0c1e5980f17ce50745e68c5b180560466008c071762604460198158cfe603ac08c4e70a3209747208bcd14f60f046b88d9717cd6036c0696ba88e719fc3418c37177e1464239580da82a5ffcc0698113027231c63158118e7223cc7cc894501ba184cc0883c30796507451d8a0b156e603ca188a86b0231ce447988c724ce603e4a286090e59603639c88f3282a19fc341980aaffb23cc34197fcb017231c93358098c261ce49ab57ffa82a251406e88ed0cfe19ac341804d2ffe30146068bb1180e563c60187390a321e54c048c012ff62f3407482431bad60264a288ed0cfe300c3358c070d062ec402687950a321ce40748e4104ba375c53d8bcd2fe308e455597f104fd601e3098d7b875635eabffc8f32ffd6016b718bd4b00702ec204833d11e6184c4e28a6d15f627f46cb8ee930031d541b14fb7865e0a0414181fb28f208d425f82d71f6d5ffe4638c8701ba50544a288ed0d0619fc33597fd918e1ce493357fb865e0a0414181fb04a20c1418188b50e5212f2933d0fd1882318c5e4851924cd5fe639c8bb51772184c884d10928615fde1c88395176550564639414afe3080c6a151a7808e0ffc8d35739960e25c43f05229a45231dab44c34322d63d1aa0ac8c9193650542728c16ab6b1e54a03541598fa2324a0a55a381b20dbc1b895b52e71544616a8060a82b326cbf894152d1129a653485f2a82b5fbcad1838f078e0f2463e88c92a22326c3639414ab47568c63e54318c261ce44e18d0f09ce1e54aba952b0eae2134a1857f58ffa22b2ad1c8c901ba5fbc35586a72b465fcebf88c9aab47251c47697f32b461a141978f7f1c1212fc25e8183035e112c04382d504f55fce64d941d16ea314c64390fd2deb5bd462057f18d8e314abf7c94701ba0ef446488ed0d561a9cbf8977d297e16042d485a52fdd5fc634480d906de52fc2c085a90c0a5fbe2bc88ad116e0bec43940d9814a060406c577d86de0494a3181af09715dde3cb93749a27230c689836eaec710fc3275749993630b45e48bff067a435ab8ec61324ad58b639c87972c595c5e1d58bc8adeb1ce427396dead13305cb1acc9b16ea30b464390fd13c21ce41a192569d2f102474b5415a83a5444081958f17ce50546bc8bb0ab4723b4342941d2a22040cac78bcd17ce50548608bb0aa23040c6024c0b8a5a157a2acc7a317b509ae63d8c731816482c61a87390ab1037606e826b0d5a3a3c473863d0d5618e40c0802d199e5b9a6b9c5190bde35caa60cbdf182232045fc8c272d125f2a356c0dd118e037413586ad298224ec487890b2ec62cbaa60c26b01ba1ab482cc7c32ac6236c3e9c90f1c320bc2356c0dd04d654443e9893b121e242cba482d91a5a3d4422188450306061c35687330b0e58d419c4d2d921e34b421d47d381ba2324a88826b01ba1e3c3e987cd0f92294e64a8c8720b2294a3e9d51104d603743e987c72b46321cb7a94552981416639c893d20b257e45ff95ff182e318c62090fd067a22a2b7ad5f9182e2ffc5f290fd191e0cf400656dfa39218b2ad1c0dd0fa61f1c64a47d384d603743e989392b465ddcbbe55a3aa22558a92fcbff18822f9487e925eaa2309ac06e878f2dea5b7cad187cd2a224de6ac99378adbf0374b6f826aadeb24ec487890b2c4e0bc29bccc8714a71ce46318c4121fa314c6168c7d247e139c28c85ef1e0245dc5258a4914a62aac6a289710eae39a43c2837d26f15b7e7078c94ad9f24ec77a55a9ae2e5c92ad1c0dd04d6383c3e98c952b26530449d867f121e5e341785593927a3692a60cc1718fa1e3c6168be5190e5304ac6c317167a2dfcad48f4707320ffc2008a0f141a2b6cbdd8a2d29623c92a60c7fd20ba49ae1fd89109c1f24e4a554af9816a49aa2a7cbf917e62facac995a317ed09ae06e88c704d50ab657c931084d7544406e854f0f865adc13582ad2b66558a156cc9b04d603742a787c30f820ab4ab18e0f24d25ba2707d41d17fe305c6298e0f18c549a64a486832389383e204964f18822f947078bc8915344246f2454f81ba232413580dd2b1a1f34454854f118e558a2a7d7150a9e49a435581a52981192632494b8ab1b563464d826b055a305c45480dd0f1e5b3c643941d16ea1ce464a8811167a2ea45ff8c63188231f47748519160237d455c89d11bca39a430e861f10aa348468d86df0ca95b3ead994c10a764542454c0dd118e22a2b44cd8b162d408e229902291530374b7a87cd11512ce6b6f8c16915309ac15680dd0f1e23244548c9b283a1e3c5ba915316725b3a8a9cb75190e1ce44088c53188243f4273920e96731e3c62e8c4d190230ec39c84e7112654ac0f085df24d122a6b448b3911521c7c5ba955518a631f439c9152adeb09ac1568c9b182e3254b6fcc8717ca58a45ff56ad992a326c60b96ad190d39e673c8c86ad9f305c7ec8c86ad135a2459ccc8516723142b44cb75192a314c6438c411e3e318ab16c2130176351ab14c8112e75579e1de96e884d7579cb5b962904d551b6116946d0ee1579eaf3826b01ba1f34b39962981ba238431c5603adbe3032af3d5e704d557fe4278c8eabcf0ab43e980dd2bce00b427e884b05ae238c99c55e7855a03743e986790c7156ce33a863884d70374463826aa4532f649148c20ab330044b015571a97e2e9ebc884b88903) (ReplayFast.packedGroup 6 0x24c441091092c321da433f8609248e580ca6d564d81ba231c49889492c9933fe05d839519fd59365ba8c17284a46b2a0ad7ed118e305c4638c6308e65054463964d16ea507419a80dd2283040c1298c7d21fa2cf45bf8c5317fe32543638ed3160229c452689d12aca38c473e910b0e861d1426b8bc9015625643b48975246e010c0ed942f188217bc3cd9140a85f1a14a17564d96ea50746318c532b1f31f4b098c8f0e825062a0ac33508e603744639415283a20843b4876b04064424ad1960302062ec460296b92b1e2f9c1ca8d78ac07251c974832f0a9a22da449cc5317fe224c5e455a38d0a4f52a0ac8c7182e03742398335118e251ca0a83c927aa1a14a5d832f020552ee35386ab2c4a38243b490a1108622d47ef830710e550560819267928e0cbc1e386a70d5638247bf8f39097e1da40c18842a2630f0ca384335866a5fb2884d13122c527b63419108866b0374239833513da231c9338b192dd1499e46380dd128a60548428b192b7946b6647874124cd421634183c311d9413619e8c53210a2f224f6d04d118e0cd423991ad182e30b44f68c62a45b1dac1018eb493db2ffc06e941d0d22314c309963d210a3e243ec8b7501863254915923f17920e4491689ed0ffa1da43b5821f04520184a2e86ab03ba58947cf80a71f3527b61c8963d25824fbca7d8b0115f62c1c05e89d1142a25c43a289ed07c146b64638c17209a231c6318bff18a6184cb548c8f235a2bea826c335209a11ca8b1c8210ed21dacb129162a09b03744639815209a318a884c3cb11d94136a0e91090d563e7c0539415209a300460d8bb318322fa4b1e80e9072a2cfaa0ac9450d0623b41e5804f025e0774914c8430ed258943535109904244c47c487690ed614145848ce2a1f35fdc1cd8baea09b507460b963d18a6184c5e48e5d141636cc95a8e2117ed0cd619a97ec913343dc24480b511313d4e1fe833d0c26072405d83a721f2388487b845508a627f45028db31be22a8c5158f53092232fc18a90c691330534187904c866b231c60b80dd066a4424239889924522c661e09470913311cc44c88c7066a4424629941517920f0c58c5109918e305c06e8473066a231c629910918f9454e41087690ed65894116822528b944265ba86c7185a44244f08b0122a628344108f4724462f52884c6c716ea30b44f08b0122a629c4410935525990cd646391091132305c23980dd18a60cd49c18d37040631f4b1e86c7185a5b4c5808a011d6a2ffa884c899118e11cc06e8c170206314c88491319042138e3b4876b2c4a08a410f945c893b146430988f32da23c6c58084e309b629c46fa8e7d1e16194c0cf849ca10b02ec1d391231bf24fba570c9e515c12e7e11593e89633037458c8c5d183a100c82e947117a92c6636388f3173e309c58c8b8f16aa306428c8efd0bde1e6c1a186dd0dbe414e6e98a9f16021c6c47f90712086072c40b90529ba7184c5388df51572274473e86530e861d140488d2112b61e2c625c857197d2e7e30986c713c22c045818b0514e228345268adb1546374c96684d70ede1da411587fd150e5f2c28c85ef0f364e5c2a08f2511121c6c8988315254119263a092568a9f215c8954335ac7a23cca0e964d0a9e049c3098b0114e237d455c89d11b3646cc19a8c4b0e8231d45cf908508a21922a18d6251e335a4c5ce87f88c930e4419e88f32da245ec78c8b010dba192244cc8c7182e037423988c71132314ca188685078623b44a88c7d185a1b1c5ba89e11602454c53888210ed2135cab25431918e314c5e48c7d282b1b1c616973913c1454e1a1907c9133231c60b8103113225447d18fd89133231c23980dd02063f6434283cb00923e8c629910910424e0cb0c876b0a5a08a42b1889911561fd45d29440a21350745ba907d2da21b1c63e507d960243f4647874113a13f66629974918f93c6e78d96d093db50ec4f64e979b523972239c4732fd9316e3098739221111ce46484729673139ca034473ad7611ccbf5493192921a0c83e4893868610241ca912288e71ce4a0a84731292316c06e8931281a5ff447683bd0792507444988c722a524c639c88f3282a11cc4a48c5b01ba19fc476838f077a0f1ca0e88c721fa2ffc4628b39140e2c8c5ef4473a82a3e6474b8c590c2624c43418bbf184630341a193b5073611ca498d4151fb224c46434fd998b63204a0a80dd11da0e3c6118c0d2c060d0c9da83cb07822efc5fa8d0d141a52ea74bd7eb1d2e316ca0a943112623f62a18ce9718b6505406e95a30d0650c2ad1c73911e6602a74bce97282a316c06e95a312625ba4b56c6a70d56111c053867f00923e4c3958564ab473a5ca0a867f18b60374a18c8ed07960f0c46396ac9cbb0d0c1cd8e5c9d2f604c39c94310e723e6462d8e970782231cb744e97918e3a5aa18d4150cfe3e6462d80dd11da24c474b95a30d5545c6223855b09a617442964e978c2623cca0e89d116024b046bdc8111929316ea0a80dd128a5ffc1c78f9918b650941de83c707922324a0e8d7b181a31645fa8bbf186e03a42048b3e9af7507474b958f17ce2f345d88d7b18053a5e39c917118622fbc74b8bd4a2e31ce44798e0b0c26271451d97f9155227f45248a7b156e6024b898d5f226246cc6aa94312a4a2f448b88bea98b72324a0a97ff1f320e3cc068c0d2b1e)) (q (ReplayFast.packedGroup 6 0x5934b8e89bd11721ce43a18745190620a43b587690406135c1ae89fd140a36cc50a8df112de28ac31890dd016a25844dd814d20465872b8ec0bd0d9243dab26d5f517f558f60e0870d2ec5474636f90ed83821c52122c857048a1e1a4dec7d90d225f2c176cc9107fa0cf46278c5f0c262e8c5bb8b35193e320c2bb80b506be280c4fe8a051b66343c68e8df112de28ac6aa863121ba26f46a0881505da43b24dec2150eaa5eec876457787fa184c2bb8a0313fa28146d98d0f1a3a37c44b78a2b2f56355482890dd102a25fc4c582ed90ae0bb43c3457787fa0cf4309835f1e5e085410697b50aee204c36291d08aef0ff44bf898114aa256428e89bd145a43742bb8abd0f121e14176943190aa32fa2bbca35133a193c36e8576937b14746fa8ab9137a35542bb5271866a2fecafa8335189e317c3098bfb067a322c47b87412eda27f455490d9158e324461483fd06be41cc79780b50406063c93887fd26ff4dfc783527181ba1daa0c7cc9117462ddc64f8c830ffe5eaa093c3352ffe0cd434881270fb2063c677ccb11c0257b20c7cb3516ee313c63c8c5f17f6325cae28613067a4a9436388f316022bec5828f1b14e2436450a8aa30992442c31787390e8a258c4b08007017a27bc4dd8a4309da01542cb8ed10e36063c0a64127abe249c47808127286233ba093d5f118562fa46128c1d2c7a049c19e87412e3950c6a1895ed994e2342938cc4f18f249c45fd44e3866a593427184931046037464c980d2bda60467358c22b01b380473595ed17e9138e19a84e32ffd2fce42d82492b35138eb26833530222fcc19a980d066a138c70083351932592619a8bfb01ba24acafa8c8b0e822fec19e88f718be184c51d8a7b2eda27f451483fd17462ddc59a887506be3cbc80c80b530265924c0b8d571905605e362833d07fa0d7c05a90191e5e184c58b8215041a431c4bf89f712b20b8c28e870b0c9d604e1018ba316ee135c66e8c8310661db2c08c33522ad593619a97ff2c9a602e19a915717e6602cc06d5d3185158664109618b017138c700833d01ba317c64b86130d8e4a944798f1b1602135c86c873922ce320ac04c0931da1593619a964d2fff304c6008e0117cd593619a91572c9a2fce63c8c211c022fcab26d5f12c9a30ac5f48c25183a1b1c19e87410c265b3e92b96d0ac9b57c4a188bfd17ee2fbc36387410c265b44580941d13a150c67009271867a317c64b8c8b0c2619249525157989e3c0660d8e0117d9138eae98bfa866b0cd4b6788c909c5294e7c482f0913320a43b494310ed5138e463889922ae0cd406e8c6318a62cf45bf8ba918fa325427191a7190e1ce43c88a532a26310436486c50a324f7c2738f010dba1b7c5258a49155635146a187571cd249c4aba4a5381ba0cd444c84e3234e455c297917114a5469e41496ff0ed5294e4638bc9066a22648ab8c9521fa31f46298c6328aa05c66438c2d03922ea459e8c17247e39741cd80e9141628445068d71136228b4828811302e2122c5a091a689c7231c19a889928aa455c06e95632c9a5fe4529882909c5294e4639157192a037419a889928aa5934bfc8c410f36294abfcd1712f9720a4af6c7690ed613fcba2489991922262898cc6316fe2ea46478c2d18fa3254620884f0e821e6c28c8e2d0bde44042408ab90dba1b7c56c95d9062e0c3c9e74899918e5f2c19a95ed127624f48ab80dd226222628b8c6850d4e50248b85131992a5fe48989483a9061e745f257fda8e22f92bfccc170686323c3a090fd18c657e464394db0f221ffc90793792806135c34280492465226619a95ed127624f48ab88c70d225074afc8c6318a6305c59e8b7f1752323c6168c7d21fa325491f8bff0e820e441fe93e32eda231436e86df14da28a450f81711c6a0f8c3858898af9723244638c17118e0cd4af6893d2bf2318c5e48c8f185a43f43a097caafdf57e4bf6cc63182e2f2461690fd2f970d0cba4d16b1cb95ce62d48844ada708b43b556bb8ba2158ab26cc53182e3d4e6318b3d16fe2ea45e48bff185a31f47a98c94abdb3bd419a5513992a314c6438c6318fa43f46b98c40a9b7321c3c89482a99b24e49d051ad916e3fb43055157866a24e477a50e1a2ae36a47f44fb386be5db44fe4a85984630746128c1911ee316a19ac8c90669224e44987a30f362f7a449cc3b0f3a2f42246d05304560a0c13f832304a111ce7d9848c866b11cc06e833511260ef45428949126223b433f90e1297e1a9cb1285a90ed143861b780d90d552a164638c9b118e2a146314e5f8c3e397a829c22526752a1606e8473066a224c1de88c716ea46b423c8c1718fa43f46298c950d8e0d0cac790e11792414c9c18a85160229c496684d7299a1da44159512950b2dd4b6a88ff07f61ff41b7836d0ed20314116822509fe2a12829c34318a631f43638ba916fe2cf4ab98c410dba1b7c2f7879b0a32414a870c34317522dfc59e80e9282a282ca388be504864382a0ac6c71ae2363451d8e7d004e1d0c3a280af12b146b619a8893118e5fba251c4a3050145067698dbd1c612cfe8a0958e91270cd423994152fda604c46391ad182e2ffc06e8c53283a1024498894911262f2426b839501d21da459f92371882077c33f8730a35b231c60b88c716ea536c06e8931129257b48d683c70cfe23b2a6dc0dd2c9a) (ReplayFast.packedGroup 6 0x36c419a81f5024e304c19e8c5f189e184c64b88f3138a2bec03681791932304c19e861311e627144fe8afb08124fb45e2875383c224dc60988f312021ff47f987310e661a047c4833882f30d34ae7406d866a313c609833d18be184c47989c513fa29b4204810d190607d409386ad069a252c0bc88210ea602ec6cb806d06c51d4e5e285b99c0644220bcc3351932049c0fa8335189e304c19e8c5f0c2623cc4e18d1d138a27f420493ed178a07844a58c5f02f21ccc61e943f0b9e226c28c888b097a514c1e28be0821b07d4093833518261ab408689431a59051656489c2821b1d2c19e8c5f189e184c5bb8ba3166a325c4798409138a23144e18a3b15522bec5098a1f1a3a29ec0868c91193e2044b898d73120a1b444c097ab1aaa5494077838d0492376c0a28cbe821b313c62f8613147629ec4e18d1d138a26ac4fe8a6d1296316c61e8e030c122f1405d91831b2e38c41af836317c213a4368838f04061d4cb26832f0e66039414181bb007e04320fac12703ea0cd4b878c9883af1a040eb873083eb0cd40fa8c970b7230a23b9c8890ee622122dcc3350e82322c39c8c1311e6049c3838c5f189e184c5bb8ba3166a1a4488a8c91093a02f43688e25273512763a287430e821ce44798613093a206418a904316022c0c57d8df515b628543ba86530c9e2a4c2e385b911092a4e0cf86e515262a644db89671e82114cab747758eea1df49c9449da1221b3c24e509191e60ff419e86131c462c0457d8a711bea2854885895f137227ac7688f41029a066c328449d91e60ff419e8613212225944bf89fd140226ec4f38959142a37c45808ed11e82446c877849ca22b0cd464181270d5a408c64c509192fe260c4ac89d5016a0d7c1b183a50431408e410893310ba249c45687f321221824b1241f5866a30a419a8c4f1826325c479833d18be184c51d8a7b138634744628a1f138a2bec1fe81270e0e2ddc5d18b350d2224044f0939b0b42408c1658fc912ca25fc4dd89e7222a127428f85c721de1e347a0826703ea3b4224ec3fd11e624044f085a1067a12740cd957588aa55ba88ac33d0c2628ec53d88c5143e437c7a084512add408e19a8c13189e317c0938c9919220ff44798613067a271457d890113c216849cd89fd1c422f1451d8a7b14521c1c5d18b3502f230f428c8f0b0ca6067c81182c11d69408e4c089c9039a38d224ec6e515262a644c0896708a644520bcc6090d0255fa093c335189e304c62f86ad0d2205e439c87411906322c093847906b223f441495750ed213fcac8435998f22ddc5d18b35192e1b1c20487450e861ce445c861312062c0457d8b0514e237d450a8aa3259a49c4885895912be256c4e38a3d1372408c2cb84cb09da194c2f18f412a4a376a093c33502f21d04645873918f2304c5bb8ba3166a317c62786ad069a1a440938c29187a55d447e86c7301612746484179866a313c609835902f1370e3028dc2a4e302f4364862e8aef075425e435998f2317c3098ba3166a5d8c64b97ff155229b41ac887524e22adc64c9643193e320c2bb95fda0a235cc4c090c72a7702f43175271867a28ec47b97ca8aef184c5bb8ba314f65ed46aa8577197d35ce40a82151a8115de42b82490f0d0d6663c8c5f0c265d8c64b8e15192105e619a8c7918be313c3098c132ec60cd462f8c13069a049c61e85190d2230a463c8c4f0c262ddc5d18b350d5a325ca9d8c9124e21e6c3ec957509ce503c6b98a4b155635c46a18631016a05e41ac8576aaeb325c44c8c82aa770cd46098c99185231e462784932c91418600f906095e71e5c5795335a0864cd2950c0492d3d35ce3098d7284ef057c13b4cff867633fa040c0812541468e21b91a2a8371e54aba531d8f3a57f2977c615283518661a086189c3324fca554db1928636c470c843aa1ff0e1c07880ef2a7542b63cb90aca1b70e9c87f40838106436a8cacd9b25dd429e040963ca0c341848ca4617a0c2429a059c61701652bce98e8af2a11b23d48464af59c4e2bd25dbc795176d46a604291a8aee7109cbb9533591e64cd27dbc94b1f6d3f36b0c8fcc9fc33f84030569f8cf65a7aa02c741280943961d390e4899700d4265577d87765df2156c3910559539647994e4afcf016ca5e42779fe609da578d31d15e1529639294a4af771e44bf357558f225eeab63d6c712610b2e47782caaaaf1184aab5679acf218e2950c01d2541509e3f79426a84b251ca12406b854a01aa989c6c926253d863938f60ad7b23bcbaa4bc188c22f02119c05f0465530e02e96bca91723bca45541b91e2530a9f7c6b328354a9e19e93ee9cb70cec72d46198c324a9abeac9372fa95d8602d9760af9b21a4be64267867a099a6edc8f31bb500a64a18028a1f311e487c57e9926a5fa2b87c6eb2e3d57d62c9970ea9db0d34afa46ef8de21bba4c8c07b13214a0e2c99282924b2494a76532f834a4cba984c4d126115ffebb697cb99165a2c64c4245930225fc65f824512b15ed653d86df01e2437abb1c33d0d8e23cc92b8ed2ac9b35545d18b77166a080c1068213042a2f844c0897f065e25649a1851d178a1e243c2865301ce0bba9a1c3c52685408e3098e2f0e221c6c36f81ca937b467427644e390521daa093c52f09c6049c19a80dd0d222cd45bb8ba3189e31e462f8bfb1852184c19e83fd24e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4464c86132ec6325c0bc8c910daa4c4c79f82dd1906327c24e88f729da0bb224ecc1307fa0cf462f861316ee2e8c59a834d21b227c44e28f33143225bc51a8aa90a3e437cafe8cbf08aa065cb0e417998520cf45bb8ba3166a1b54a76845127c623dc2498c8a824f00a409386eb02f2127460b4b3f9276420a24ec6eb0dd21bb436a8b3f09393f661e387cd11d92cfe1a68f1b18a61d0439c894918c6326ca778c87191e102459f8c7518823c2c53d8db31fb220ac91b833903be1cdc341904d9d022f227ecc94918ea23041a69693023e1604b1291850ed2080c3e19217009e593c1c78fb783c21a0c9a84c758cfe1f047904b3f967e31d224ec6eb093a24ec48587390e821dd66438829191d127634886d50e0e1bac1a687390e821dd463a8c531172318c5bf8c95167a2ea46168c9b18823c2c24e8a7b1b1a4e6a63acc87191e1eec88447758e721bac37486ed0eea31d27d8c159031531d633f8c63185a326c64383fd0f82413491580c31f46012439393508eeb1d0439c84a684df19fc4a287c711da182444c88b70ed60044167826f045d129ea778c87191e208444c41798052049c3758c170052049c37586e90daa0cf40bc893b1216243c16c87751c26515470a843b2bf25ce42d785ad18a63ec4374867f0e6e480c25388ed0f9a5294357852d002e51ba3bac93b1216243c16c83fb067a0d347a88443030e06247db8c531fb20ce439b868318c631043ba8c749fb324ec33f906321fa3f62831c7fd2bf230b44148c8722262f943e68f209fb3314c19e89c5118a27f45098fd920c50f361e688eca0c730b47f9cf4717c93f6619e942f18e93ede49d890f069a242c16c8443030e0cf441195f918a636547d8cf5318c5365633f924082f300a409386eb02f2326a59fcbb50f8e316a0bcc8f30dda1ba437586d5167e314c0bc8fb11b2a3f647db8c629fb31f046434d9591e6252436a89311b2a0f1c47687210cfe01347db94df064612f404382809f6f0cf47a94d9591e6102419e834d21fa3654b274fb191e60cf487e89c515f635ee6bd8ee882f323cc59f8c53067a2ed40bc8c630c2627c451a8f0b1f621eec3e38c369f63316c7a9c6131bff3ccc28c8c4098b719fc30492e91773012c9a54bb5926207841e486831cb23d4a0bcc409067a05e43e487c7176a2ee45ea96e318612ed6479833d0c263cccc018519176905e63a58409067a0d340bc94df1772316c618804d1e82601262dc67f11324ba494687fd1bfe2f520bcc8f312920cf43098c5b138a2bec77487fd1882252433f8609263e05e49464f538f92013c9a84f41878e3edc9744b3f98a62cfc6314f21818623b26ffc38f15dd31d66168e2117912cfe309833d069a326c20488f313e2271451a8afb13fa3c2c96094ef0ffa310444c8c95185a204464387c1245922664a287c70c1237fa086c3250219049e0148127118e226478d8c17118e318c45c88c711321ce47a0834d0206314c46086d518ea34b479087c3167e326a63ac34d020631d43e18c9b069a2cfa7a0c34d1ea61f1c7a04f539c2a1b541a68f210f763d0668281029e433214aaa977f08123eb4b6a4d05928e0f1c1978fef0e0a06dc7d84c75990a55548a08bbe9133231c60b88c718c6231c1a68c750206314c3a087391e4234146968c870f8622646474f2198a61b5463e87390962326a63ac8c70e821ce446088b918ea1d4ca66955098eb0d3462981030f923c846968c87221241f464692a518e93c861a68fd89e37384ca2a9550896322fc45c834d0d8e5b4478d917b1602008c0faca711bea132c327408d916a02344574127805212c44638c63118e305c7cc8613118e1b541a6833d03ea049ca2a95f9147629ec78581031a5a3102093c6d5069a040c696812683eb0cf430981f528aa57e451d8a7b1b1507d60fa8c9a824f049c64d4e5987921a149464e039c622f226c5ce7717912a560078013152912c625897ea910b2c5c6c58f46896300a44428f9909621b541a688c71936040c6828d2d18c634140808c7d192a310489893df190e416444c4d2d8d0a01243e690390e0a06d40d58f929a0b0d347a94a99801e004c0088a8a952b00445734a9387223ad41af820d20d9221644297ea950b2084adc488580523e6419e84b10daa0d344638b7d02061f244428c9b12721d4c7d19063299a39645428a291216243c1fe8daf03061abc2e98873011a22d418583910911221664d94cd2fdd1dd64fe8df11e151d4e49c8d568dcb442cbd545c78b5a18322dcd0330e3112c6bf588c718a6318c0fac6132ec631f2093c8f3067a184cbb18d051e6504363e488ae80db187428e8f3280530cd4356812703ea01b4086873919061d040148c9719161d143a188b91932324460984090e0e317c627861316ee2cd43488937096204040f08753160229346fa8ab90e621ccc34085df187a14643cd8f0b0ca615040cf80ef12be256454a89750dca010c2e38f208963102419e8c5f189e184c5d18b35178a02ec9f6914101d20e547408cff13fa1b3c368928b08b637c440c91fa821b1ce464187411916313c1a6894b10420434502896f0b72317c5e293551b2d05e625888b6821b322c64188211296304c0148c9708120cf4627834d0b722f1405d918306be0d8c5f0838f04060cbc3b68283116e1544026406d83ea049c19a810d1906) (ReplayFast.packedGroup 6 0x30a40148bfb189e06ac64b950103a231e46488c5f0c26304c5bb8ba3048a1e3c06e96b70daa3cfc16e8dcb17c21f1461e901314ba322c41495a8848b304c1a18c5f0c26469c64588f704d62f841229749178909ae3ce93ba848b094c11583bf20a6082c0248c3d0f362972105c28304fe0bdc12841d182e200a45fd8c4f182606ac64b950118f2317c6418c9f03a223dc64582f30daa1b7436f8c291922184c6098b7717462cd41058be11e8e41745058a0f08020ffc6b88d1d20a23a6c4c08c4a841730a460984511922184c5bb8ba3166a082c1c783bf178a072472e80e907ba282c5078a11141a02bc05c8d711a3a28d451690510ca6123c28e83150489082e6148c13041602ac1ee826b17890f760e4839b1cba282497542f382e2313c6418c5f00522fec60981ab192e54046488c7927be30f40e888f719164cac614861320da2f141798be107ba1bfc380891b08e603140678ccf2d1e047c5694473877e5e6c22082f1249e16047cd80a70d5d0f766098c4f0c2630a48368bc5077e11ca179c45116ee2e8c18b8f4720ba372c1218a0f07ba215c17944739826184c614906d178a082c135c0cf199e294c48841d182e200a45fd8c4f0356325ca808c9f190632446148c7918be074436a86ad0dbe1b543098c1316ee2e8c59a834308a227c446289c312de284c4b88ac91e8e39745f08bc5077e09ac645820b0156033c3178631199e1c2c2738911187a0fec1b5804908e509ae42787ff1a520a24a7b41d182e200a45fd8c4f182606ac64b9501193e320c6488c2918f22ddc5d18b3503a2317a105ca5306dd0746309834313e2270c0368f3312de28d45518d0f1a3a147c82890df25da03c40778d21048a4eb440a88571a82082c21f41ab82e2313c6098c2918f223cc36389e1137e2c020b8c171005209ac78d88c7193600a40b8826b06b2074446387410e7213940d58c0c89cb231c3a084e503570cd436a8df917022df41de87c120a6323ca388b4b203a3f6c38294bf036e06ac25a41d1805205c4135835903a2231c3a08739117e321c63183350daa0ef43dd8dff1cb2454c6474dff98fa1b1c83e83fb06de02ac3178bbd94da37c46c541d1918e1ce41de83352b2e312441096190f761da4382915309fe06dca5f81d084d70d644638c172b26231c64d88c718c6231c19a826b0daa13946298bbd0f8237e6ab98c94977b184c4798c7d0d8e0d0ca0b8ba79bf25b7a135c8c7182e231c6319593118e09ac64d45db8f76251c1de88ad106a55c4421426b84d60cd44638b7d08ee1c142ed85cd0bae3e644a383bd0daa2ef43dd8d0511da3fbc456832d106a58c45d34bbd9f3223cc30988c7066a1b545de87c7068637fa5decf9904d60cd44638b7d08ee1c142ed85cd0bae251cac983bd0daa34144768fef115a0cb45d38e5923462294af78e0b190d2e9e9988bbd0b5e0fec5d3806084d73e644a388c72b260ef419a81b7036a06ac25c84bd07f610dca5f909118c609ac64d50918f76210c3b484ff2c4a4542135c32f066a1b541354e2585da2f22135c613177a3964135804f0d8e04b4b6a80ab1c492ef6479861320fa0bb45de507d8c261b1cb6a8b0120b337d46c54f53868652221acc8c717fd05c6bf581710e821ce401488c717fe0d646439059234e323a1acc3350daa314c6318c2d18fa024464d41f59cee505453d40918e8a1d0c39c88bf1172100c363890316022c145388df515464b346cd8e7d1e1646cc86f87110122166482b4171afd6231c63188c718fa05c40148f9903ea231c5ff83591ea641648d38fcba90632527a9c17100520cd47cc81f5118e2ffc1ac8b81190e32546168be529b63d4c3fe8fca9ea71e44ac6417180523e640fa88c717fe0d647a9817118f93d4e1e0833516fa4164115905304a209ec983836c82e300a419a8f9903ea231c5ff8359192a05c49bc879b188105c6309852f1a5a05c45e4435983ea231c19a86d506b23d4c69696e8a0db39dc7498e5c9d1735c46c68a3b1d16344a1a5c6c70c2623cc4f08b01160a29c46fa89d11546366c9668e7d2366130c1a5834925da1c544ac81c9133e02fa6e5c79d062e3d1c1cc8a0f142228344b68d1d146a28b46aa8af51c72372a0fac335118e07d47078bfe83eb1b547a987c7193641b41a18c630c2623cc4e889c5160229b40fa95650ffa4d54643506d8e9631f436396349ea7326c4798c6306863d4a1accc9b11e62f24631861305db0d0cac58e7683eb23cc9c5954511fd05e63c88f5d156a3a6a014c029024e05e43758c9882f3049c6098c5f189e00a434881790e721d046418c8b05da11e40fa83591052385496397032c1907d66418c790c26304c59a86d5069a590c64b86c72ca245ec0fa8b00896321a449a83271042440c7e642ed824e05e43a08c8b0e72320c6278c5f00521b5464c906318f2304c2588c9682f3049c63c8c13189e00a40bc8c99067a317c36a8f3f05da590c4978e1520da23dc59b506d993e324464182dd0c262ddc5d18b3513e22714799896f146a2aa428f90df2bfa03c465f42ed98be184cbb18c9682f3049c63c8c4f18be184c609802919325d8c64b817905da23dc645906390525aba24eccdb1be24a64988864f048e10fa176c127189e317c60980290daa30a419e8b7717462cd4a76845127c505e60938c4f18f2317c6098c290052)) (q (ReplayFast.packedGroup 6 0x29c44ef8a011ab24654afe825f01764eba263cf991dba231c26382ef8e72184c3c88033167a2ea462093df0e161b7436f8a4b14922aac6b88d452bfa39a4177941a8e171464a0744c79f323b7438588c706b2233c05983d70d2214bc6af8a2d153e2b641738e2504a61ce4309879100662cf45d48bc901760e9c0e48f1b0dba1b7c2638857197e262c4ba8047022a26b46e9caab1ae257f2263c6dd03920e9c39c86130f2200cc8678dd3102a131c36484112575131e36f86dd03920e9c05d897f1302262c4bb830f008e221c08a8709098e26b26e9c3a70f2221fc4408709061e374a78dcbc901d2372e96a91d721bd0b9e3c88ad92bfe46d48678ac70e72184c0198b3d191e1ffc1734d5f8a5e094c39c86130f2200cc5568d5f1e3638945d48dcb17913c6e55c87390c261e4401995ff0f0a143c3c88aad1abe1f3429782530e722ea46478dcb0ffe2f2479180490d0a4d7276ec70b1c7b231c64a4e258f9a34b4bfc4dffa43e3aa26f5c0e90c262ab44d78df515721d5c9758e7721de4eb427080af2409374e0e480bb1f821c544d692d5022a067ca6e4dcb94e226bc50090da937f0c3c4404033806a00c40198dd686b30d6438588c7137e326a173c88110fe0c5418785e719f61b7c9898f0d130e015c28e89ef14be15cc3f3828f05ce00043c38deb2f5533ee2f3884f0f221ce43098cbf206627a452b80bd262649c467295f514da1f9c6a282e719cd312e2368acc941328240b18cfa959b058413c80770e02449c529c5892bb5282643482a32f9a16243fd49bf98fa314c5bf8ba921fa30b46438c950d8e104c4088791120e2c045568a711dba2b3496d47d39a7a3c1a385c8cf01661c2c3bec93926591c2e4638bff118e326c4638875185a321c39c870b18a631f445e90d71792104c36390fd17522dfc59e8c63072243dcb8e877d153e2c048e88907249a1f4c40d897f0dba262c12484572622282c6d9926506b91f4e05587391d1a310438887150b3606ec830942f0b7616dc5f287971e191df66298c7d0d8e318c87b8ba916fe29c450095650e43286c1ae470b98a631f436390fd1c465cdc58046ad8b0e5d0c45245db8b120a9403844a78cfe1f04476426b866a1bb437483bd12921bac3dd826b11da454c390871d094e0c9c25e83071169129e43984770bb5091619a86ed0dd21bac36a86ad29de564c12283bd1292318c87e8c9b190e32542538739068620443c8867f1fb228ec4e2920f11da2f9453d8ab71552135c93c8e771c2e3a6c96d8c8f1792143c4268203161e468c238836d19e203141508aa48d5b0cd43758c53066a1bac63183350dd209acac986eb048a1b5430984a7990e310439c8f5283570cd437581ab182d09ae3e3838c835705c40d5826b08e724ec3e944018f86488a1c6c9450cfe18244769333269509ae19a86eb0dd21bb41358741071a323c3a587bb094e454a135c3350dd643f463182450daa09ac1c6d6e905e70f043e1947084d725143dd90851c4906ae0b883350dd61b540d58e0f12764cacafc95511276321c64a87912202536c7d197ec83570cd43758c63066a1bac12281ab0e72321a122c8f3193506ae0d58613066a1bac1228c95185a326c643840310220d0c925424583560cd43758613128a30b4bf68343210a28ec3e48a0b1fe506ae19a86eb18a505c619a86eb17fd02ce0b88c99035605c40148bfb18be304c122964304d61d0464582f319221d143a188c1192e23cc627861318f22ddc5d18b3501661b5436f86ad03ea2f843ce824308022f1423984e5141629ec1c686530e160eec829470b966a2e8c609845b087e023c9c18ad289cb1b1c6b88d8d26a64b32239c6df0dba1b1c479864d01de374c4ac8b01004d100612188f30c260e7c074941514160e220fac3b928e102ce46086c70e9611e45bb8ba3166a3bf461e81f5178a02cc1dd82f717c102ce46081f50e8a1d0c36388f30f3a090c2008a7b150637d46c68a13153e3d5c82188ff0e22456440b85e7071a02cca9244018d8e3bf43a287430c26194432780ef0efa256451e802716022c0c5388adb137a4b320fac8f30c2607d217bc7c528e10bce49a885d2c325f0c258962e84d7313c63c8c13048a590c64b86c711e6184c5bb8ba3166a0d0c51d89c52dbe29ec54e8ab714da2bec26b862f015609ac64894191206410c83887fd102e0fec3b489812a461e3c5f08d55233e3a6a135cc132c86325c4798c4f0c260d0c51d8a0b04d61b54356876f0ed208ac116883517c252fcb18824306de2f141c78e3c84d7184c1a18a3b14f60bb47858bc5187a0eec3de946d0ed220d4b184245a7820d0c6418739189e184c63c8c9711e61b1c51d89c52dbe282c55b8aa914da139c3178c3d015609ac49a824517c21e5c1218787109a45545f08c830776468c1b8836f0406288cbbb8cf1191509166278c79192e1b1c309834311e62714536862f01560ee43e5832f113a091430286d51f7109ae64b8c7919222044a0c42458c260d0c4e28a6d0c5e02acb6f84d714762a7453d8f3305da437c2878bc501c201247cd855f0376177c38941ab82e206ac64c41d18456414c10541ab82e200a45fd8c5f03561ce43a08c831916074441496ff2cba469a0e8c739190630a463c8c13189e325c363809113c21b5458086ad14e228349668f4709ae32a45f041ab82e2) (ReplayFast.packedGroup 6 0x28045069271259a442c26b8eb52532080c65f876f0f821f0c6208be5272e136ca3942ef8d8e104c5d48b7f167a2a7c58091d125e232fc19d83911032205cb8e8980857b1d4c12f8c9504be21343a5884f2bfe1dd415e87f30fea589414e82a519d500ae0158112857b20a415e402b805601464638c7c8057231c5ff803300563e640288b0115b22a7c30983590a5e14642638c9b17ca104c36392f1074a1e8c121833b120647443fe878b2e3a22e455b936b1ae207bc36e93970f760bba263c52f0ea61c2c44985ef110e0c5c5f243599f320144580803306b2326c36392f118821ff43e081ee8707326c5e484130d8e435c45e890286b300ac0288033119e02cc3858be50f3a2f946208ad91d0a1ff415ec7c10ed213fcaa6402b918e00aa023c457061e123a015cbff006601445808f990056011c46382bc83df104c3b581ef0ed10af63cd87c30e16326c20986c725e2388c64a87fd2ad223ec3b581ef89ae080c9668d771d69011e463802b1f32011c5e481c9074e02ec30980e925d6372c4d58cdb1be20af432940479f3200cc3e1805116020cec1c881ef14ee281c0238c9b08261b1c9788ed506b9011e019805107223e6419d81ef14ee281c80c906b0c2629b46f891b319b64a646a28a7300561f0c5168753008e1b746208ba90d0a389464785cb0e82135c15e878d0ca609241c18d21197e4aa4266856b13010af63bd864d277d011e3e1864f0ca2143c0708993188100ae0198f9900a22c0456c8047118e1f0c0158a6d1a8a0af2015c61324e22ea45bf85190a5e1f0c19d8391057a2adc55e8abf1b66356c51a8a1300563c2c94c86dd05de21d43a98c9b08261b1c87b8eb524ca388a177cba916fe2cf464a90892bb10af65d48b3d0a3218ac6f2878b057a3c2cadf8f70857b22e453d8a7f09ca326c3a98c950bde542a023cf9900661f0c0288b0115b2011c46382bd14da29dc6a28cdb1be2281c3158c4106760e4494c901906b2326c20986c705de4bc21accba9167a184c8d988cf01660f5c34887531c4a3254647874119ce355469082491a36261430c814f9376053a15ec0331f32014456c8047118e07be3e1861318821a140f78c9b0ea622820f7c8fd259a135c263407f9f463102023c2530c26231c5e480bb074e072403f8a6d14ee35146f889b3140e18ac8d98b2125aa0454072804712ea25643a2833f0f0e07bc74e407f979207241d380bb04a61d2c03f8a7f150634744d9862b11d501fe1ac8d9b04a61d2c5e480bb074e07247188d970d8a27cc4d78abd1362045403f804712fa25dc26190c70e120af464a49af83920e9c05d82530e9618ac4be84ed022a290c4d689d91b6626ba4f9c753193526be1d3833b1f1a388474e840f043101460288113918e30b2028c8c717fe231c63e89f300a21e74463811317c923ae7188d97022a1b144be41139f3227cc028879b10ea231c01988eb0225264e1e580490d0a3e4c8f98563280213fc03c860c91d71e3c538861318821a14450c5cb09ae18c405589928b9701248f985650b96386c30641139f3227cc028879b0f3a231c3098df523662ea40898bc880a3231c63e8ab90c563e644638df5149a29c401988cf01660f5c3488d9b135e014428c8f0b1f9e2e54adf878a8c571474b7840518c2637d48d98a711b3649c4506874b06764a6402886c50c5618c405a8be517522282028c6131bea46cc5388d9b157218b488584c9159e014447549af9f3229c46cd8ab91bea29344d785191e1637947e78b950f161b743a18d20935f00cc7cc89f3118e233c05989af07ae184c6fa91b314e2366c9388a0d0e961a4419d92991abe1b143158631015631044c9c3cb009234b434286ab014e04ca315cab91f1a184c264862b09da415c51e80ef132626d40a74d5f95723e343098df5236629c46cd874b0c5a442c73e84c91abe02ac0dd942f188126be4d78bc901760e9cbeb497d808e25f42764113839237d450689af0c2643e40748e770ca643bc08986df0ef6011c1c5897508ae262a6afc959147a415c4de85ed1dca2b7a567c74b1f1a415a264c51d09921e124f9c8c717fe231c7cc803313e62b3c01949f398fa29c430992cd09ae27cc47e95b7191e35663a09736959f1c2c64d49f3992a23ee3dd916691d72f94450cab9159e283412192990f164c4422b843e8e1b056c1fc470b8ea63252263c7c30d0a3e8c02489510aca22843b44359a5a62f22177c7fd24590b9e2f686cb0e223aec978425f92525252019c8c717fe231c64388c7006630b20e2c1c50e2900ce463803318c509063e691708067231c63e8edd1f32231c1ac88cf0166131c177852f0e72184c3c8803311fa0f5c3488b3d17522f941d283170e1628b454f8ad905ce1f6412086dd0dbe097c42b8cbf11f61c34409881510ee431c3c1d71113011c3618b83a50f221ce43098ea91e4a2aa455887090e1a27144b7849106a239f212fc317074a1e446ff88870ffa1c34935849084830e9418b870b153e084c39c86130f2200cc989824110ae215412f8ea91ab235cc43b898111d61c6212fcaa9156637c44f2864f0f060962120d313074a0c5c3858ad904261ce43098791006637fc86788871e1a20542f3851d130225fc4bb89f31abe277453d8ab70482097c86f8cbf01ce01126afca3b240e38aa385c2130e72184c3c88033155a))) (q (q (ReplayFast.packedGroup 6 0x2f040f795f70f0e058c41a8e1b0ed222b427c807510e507be11682252c3223ec41081ef154a3454bbc4993918e314c0158e13119e02cc1778f6b045a0ef4211836f1326326cadb80ab18fa2b9e3638e7d14e22c04b0988fe9327108c263971b10da118c23094ef0947161c35742ef918e00ac1778e13119e02cc251899318a631f464d95b70f762b9c72c8bff067613945058be517920e4ca9e4ae789ca2adc6478be518821d04a0849938056251c3dd832f078e341493395a32975128e3dd8e132c3223ec410926f0ed6128c8b18b091cb225f427a949d26ee353c5cc8d5f152a264c5734b999732264c56e4d5f8c2620843b582030d8e2ffc5f28bc9067643026a7d3c315c6264e23197328947251c3dd832f2c06428445b42ef918e314c0158e1305de56dc5ff8c9b0676563a177c8c718a600ac46780b3098e5274b8d82ef0946264c309802b119e02cc227846308c22ffc63e8b3d16fe2ea464a8be529de1b1c19d8393048616cc1c294b914162c046b88a3b11fe4e647e4910b0e861d14acf4b95898e5caa5bcc15b246d0bbe4c988cf016600ac5bc84c7293a5c6c231846104a22ffc63e82ef29de1b547fb4b79854a087c6a78b792cd9128e4c988cf016600ac9058c9517fe128c5f282430f3a2e541528d4f293a5c6c1fb815b246e59540304d4f90565d1a5cacbff17ca0e4c45e88b9098e5274b8d844f070a282c5078d711a3a4b3473484d70f82428a251c7c30056233c05984a3054a087cb368fff16f348dca4e94428947233c059802b2416131ca4e971b08c61184a7782510b0e0bbc36a86a685df0f1c3e186c71bf225cc5e482ef0092128a4c9c02b1c26326a015c8c70056318a452ca7113a218b41a38345252907be27c963f2e4100ae7cc88c7172a07bc01589931c1e22943488c9b2b6e184caa88c7d16f20f0c64386c7201a506447f8b01155a29c46fa92cd20a239f48d984e1012a2ea45f28bc901722bca5cac8c718a600ac4c98e0f114a0f040f7869118fa2de6adb86132aa2321c4f98c9b0d8e506474588ff14f62a745808b03236629c45648d9b20a24b3473e84e1012a30b45d48c8f23a20d144af8a5916f2349442c885b131d2de62b995f51a9d27ce8068c9a9327231c4c94997868e257a4c9c8a503de265c4c981ef114a554446780b3005610bca568c871ba21ff46168c9517ca57fc0bc4993914a07bc4c989978e16314c3098c7d12a20af46168c872bca2cf45bf8ba9192a326c6478fa30f2257fc5e489970dbe3b6215ecc53057a31f24c9c8cf016600ac21788a51326058c9bb95f7244a0b244d7890c9327233c059802b085e22940f7899313e6056cb6b823105ae37424f9d5f707ee017c02d8a232b41264e46780b3085e560411387872bee37442d785a902c21a9c4f98b78914b233c059802b13262b3c46388a4959f0a94590953310be00440b083f72f064cf2452c02b132607bc46780b31642357c45281632a9627645ca8dcb159e345a6e5d33f0b024d926cbc0ab18a635de3098df29abf233c059802b13262c841e0973f114a552c68a9581267e20942c0927c9a2b058c5ca8d1506d61714a5e4d1582c602a480a8d10972b031407a80a8914b233c059802b13262c844528aa4964321841519532914b16240158993119e02cc8a8801308ea229402e97209327231c4c94acd94120044ae38acc959f058c99e83690b0202a480a86b093b3288c11882d526ed264e0f788cf016600ac4c982a5159e08044ec824f06060c147b149d9919e02ccac0842b085a27646784acf919e02cc01581ef13260a9410e82212f0254c42d48d3513b32e04a5e4993919e02cc0158993159e27641b68373078603641fb83f30546512423a49d9a67a10ac2c089d9154a058c55a86b1258e5832567c8cf01662b3c1188a2305ae0b54b2a83f0959f233c059822713b22a940b18ab5297a4b1c382960d0b8a160499e4ab59a66212a4ecc58913b2212c2d7938322a227ce80b870493b31624b724993885e4cac4c989af91be0db24c9c99304620b5cb2a94b69327089c6e8882f1fc107be46381ee92fb20d47b248eb909e176a2e5c05d00b6211a2b5cec5183107be46780b3005615ac0f787bb1142172c00c82251a720174216815b2a620fcc14f847500f21634ad545cb9142172c3c348a180b608b469c4787a67a01840ad95f68b9720d43b485a70b9507be2b588cf016600ac0f782f30e1730b464d8c95191e2f94b0995ff0bb71e7498e8ab51d0915ae46780b3005615ac3dd88fb104249bc3b582250bb65c8499e963f08ea171489345db8b02172e27c82aa8ad700ac46780b305e6131cb90844f099a15ac1c78c7d185a32545e48be501d2090c5a08da9071515ae99e9721267e0dbc11680d92a62018415180c908ea176c35744cd87860d62263c82b0b025b921acd33d267e0dbc11680cf00c10bbe3e08fa0857b1b1c64d425f905654c20f7c25f03de10bc6e88b2f107a20fc0ad95311b42489414f8d1508e907be4148dd082271dc4016876a8057231c0158c6280a31e6c956402b80a2044c463802a8067293c89b898e80573e6446780b3006600ac15e82ef06b22ffc64a84130f7607bc5808a7114024b348458eb483df1b1c97887fd03dd0d6646780b3006600ac15e8c9a85df184c42b885519362ffc59e8b7f1752104c36382ef14e2) (ReplayFast.packedGroup 6 0x2a04a6f8a99152a601c2b44b4b80f2294c439410d80d60d4c4a287c913da01345a586e90dda53bc192810d078223b4140871d060a22d2086c06b06a625143e489ed16961b5437486ed29de0c9402683351a6e4a6ca9782ff021a3ed413e82d700c2056c1fb83fb209934dea468945064a1f247e0810d1f6a424491e83f905463ea25a5c35300d625143e489ed009a2d2c192900d07820a04141824b044e344469b500d80d62d2c192807706a625143e489ed009a0cd4a46900d253654bc0868fb504fa0b5ca5e8848a01b01ac5a58353128a1f244f6804d291a435a7f0d00d1fc1435e19287c91f8204347da86ab2123056c0308d05046d3f0603b807b06024c0c1fc83f104fa056caf04b4b86a601ac4a287c913da2d2ca778601211537f668283f096973c8c1a9447791da030e0618bfe83a7344407d81b903a648f219ac35300d625143dd84770dd21bb419a909116963f046fe929b05f20bfc6e088af106e54c26fed0d702b60364421823300c2181c6fe8dc0a1af0fcc1fc933d05ea37027e0c6ed0f7625141e6871d1f824a6c860c2f91169424619a835308ee1bb4374806b0f762514842916329de3f0494d82f91b8222bc421815b0d5e58942c6801921453f06a468fc102b634e4af093f29f830fe414f86af2c4a428a19ac35308ee1bb4374806b0f7625144f6804d29de0c946e0833502b63f04035835308ee25143dd89ed009a357c36a904d98a6318c8268bfea1171cccb8686aa88ef11dc0354f139a220a7c14a8d37acc601ca5a5cb9329be2a6454a8b852d9244ca23bc7bb0d56056c9144335864a1eec4218061021a08a4981827c80d70d4c467806b024e06ac0b88335048b091460b433586a6233c09381ab02e20ef44a483350dda1ba436a8fb9009a4fec6af8d370d5a11dc5a582f92b7212fc0ef9236969712e425b81df05f60bd491b87f488ef11dc4388b4b096d1ab6a5f84350b0220aca2e449d863e5d7a035c35300d612744a486d51b9a3c4c03586d50d5a34da7dcc9310792078434193510f86013a7dbc3c91f6d1ab61a9849d1292131ca4e86ad1ed60ef43088bc1045a533c1b78061030a12fa356c49d00d6131ca4e83530dda1ba4356972b2c4a1a9423083f700220a747dc507d92920f24afd4fc187f6383a24ec06b0daa34dc24e835300d61b5473c8f1398a6326c63190fd188232546438e2726b23c4a73cc93b19c9127603586d5093a34de6208c950f36440224ec35300d61bb437486d5098e1ab419c96250d4a3f04227847505fe0b74adc8e0f246e0fec99e953f030e314c63190fd167a2ea46168bff093a33fc5e4449d8d061cdc46f88db02621dbc07f8203011e12744fe8eb491c324eca4a406b86a63b940358e7906a634dc4a488e0a0c3013414148e18d561a9c0ad9625203a23848b7501d9f421da42d480609fff0f240f0868302613fcea9087e29f07323c7c18bfe80d70d4c355816100d53d3619d93ec96f34e0c688965316f21aa269bc3531dca3bdc69b8e7900d7344435386fd297a3fcc008806b266e0b54b364d379a220d4c7728ef71ffe56dc80e8d3718c643f46208c95191e3d345ff4d37803208949f88d36a03b0d4c7728ef71ffe40745524f4d8f3614647a6501d8932598c9f88fa09fff3ffc23a95b9202f20b4a5e4fff898e3444b8d972127062a9413c815b246e57848c24ff3a7062a927f0cc631882508c6434fc184f25c8491883f91f731fbc6754fa18ede0b5c3b44e799cf23e66a068c869e470584b7e4f1b86760e441204a5394a60584688827900e1294e03b807914a53b9649d890f1216373421994990b5a34ac399872d2c961a0c0444afd992a321c57e8e169dbb017402d884a9d3b0c143fd4e6982c6003c0548e0f03124dca715cbe5190e385c1c9821306765dc2712c25105010d4e46483529c43056c707d76f07ed37fe45b88ad05f60cc26fccc51190a30fc273957a9be70fecbba4dcb846a082a6e3c8430ed118362b185610b5618326afc7c3078207426a7c06f29b134b61c883991795037e0c480de9a2b0bec1404d0585b21132286c5af0a193396bd6890a8d5b5b945bc86ae86a7231c0158c628483460448141efa39238ba015c8c718a6184c356802b077a233c059842306de09044a38bc11ed607bc1a98b9907ee036472c8c8715ce31025ccd00514450d4e2118f6b159e0d4c11888272f6d2b9e39c87951b8d1ab646386ac93270ceca0c46ad8d5a00ac1208e1503de314c63e86132b6e554464d86c7190e2ffc806833b1c3e27146208a6d1cb2380a356cc5318fa184c12081ef0056385446780b319361b1c1a98c870e722ffc5f282130f2e0e4c19d925f1af239645e443538f9234149c186ad297a1aac413842502c25de2120c8c703de00ac1208c5318fa0ef446780b308460dbc0558f6b04060d4c3638e7d14e6343c64392db19290d4e01582412b26326a120c8c703de0904aa889932b9231f46298c9b2b6e506457386c711fe2c045568bff190e32541a987910eb1264e01588cf01660bbe49e8dcc8483231c0f7802b28aa31f46298c9b0d8e184c46780b307ae2ffc643957d167a2dfc5d48c952a260cec39c8791102209045e480bb072a25cc7188ce521ee1b7436f8a7309d2106c20c975513190906696824083df00ac46780b305de3dac2118225045a264c3dd8947118e)) (q (ReplayFast.packedGroup 6 0x323c5e487912bfe0e6c9d480e9135a282c53d8ab715ae362c686838b21de18acb5f834704720c2c68d8281007e06521f4c1d307d20c1c17c830305fe09ec3fd82270b02212a1f4cf2308e9074eadc965508ea1bb4a5e40f981be0d4c035867f05e61f341e088ed127614bc38380f903a65724adb8c63167a32546168c87191e1e44aff93a9156e2b5c75c887f0a1e147c2ef91a90ab62c0426b8aad1e750cd62be85b083a70d4c33f82f30f9a5c84294805f0c061604a5e86fd2c1a1b54a7785af2206156c426850f18c643f464a8c870e721e4478640f98cfe1f341e088ed1276326a06fc3d700d60d4c06f833501f20434abc893b121e242ca4c83e91a6503e606f844f00d60d4c07c81d2866b037c227835311c20cd4391cc9b055b32546168bff17ca104c18b824305590cd61a988e100d6037c227810d03a7326c6298c63185a2ffc5e4841319fd043633f80490796294423a807b0669037e1eb806b06a6037c08680f92af2037c1a9806b021a03e4629852f0e0e1a441298c63167a2ea464a8c2d190e326c5ff8bc90f2243e440884130676448c53a8f4d1d0213a43688a03140a343c56d89b11ae64e1c548410d821a01dc03d80df07ae01ac1a981d32af20cd633f87cd009227b41e5934b0e564d420e9c0df06a601ac49d890f12163e8c1fd87fd185a321c5ff8be51a5a5282086c35300d6043433f81d329de1ba42fe833507e65c343974335a9c61cba135c5fd0a465824b2f41d381f2074a086c0df07ae01ac1a9810d2af20d4c3e6804913da0f2ca6c96ad1b0e0942086cfc11dc903e633f893b121e10cca4c86032429037e1a9806b0cfe1f0447080f901be012c1e6826b00f64d2c3918d11021909ae06f80f906a6238403587c1066a093c45194ef0dd234441354335866a0d4a06fc0f906a6238403587c115ce01dc07e8b2102c602a406f8e0e964301dc03d8b2100e6092c10f935e964313d47d096630daa30b464d8bff08264132573c06b06a603e447087c1066a228ca7786e91a222b9c5bc821f0b962c843b78f9509fe3fac0304b799e8a2b9a590c5cb1a092b9e66184f500e9228e47081d38dda05840e943358a5253bc37483348a531bb452940f986a6238403587c101f23c8c294807b1146043400b81631c1e48c41fc844d00ba16345f6410d95ce0a7c1f883f9021a056c682876a914701ec1519103060a228c6e78ae69147228c7c34ae7a14613d403948a3821a4d7a294c7c111c23c8c12794ef0dd2344413586fd29dd0cd62c38b7884d70cd4294870d09ea13fc3b3826b00e91c369f9876e8a534fcc3b54335866a1dbc3b485cb2bc10cd627a84ff00ea04343b5826b9fd6211a086cb090e1a578207cc7c106a619fc02489ed079603e403b93510e4e344407f959c81f35364128821f1f2a4c1c141406b86a6233c03580f9024e06ac0b8826b048903e61a9806b021a03e47b58423077a0dbc29488a3009a03641fb8a230f920cd2451c93120fa1f240274529928a0ef4294846308463dac7dc8225045a0364afb86af2c4a23ea294c423199212e40f080d881f304340358353291a251407c846308c22c84451804f1e8234dc5738bb7185e217c806852917692c861a989450f763ee4026833516421ba46978bb496432c8454a4bb58c021ba445a8b3989421cca590cb8529be2a642b4913301d202ec1ca80410676090c94840f980d60d4ca46810d164201dc5da80f911462edc59c8861185f5544adb8c2f0ab3382c2ac8c36967301ac0868b2101f20d4c4518077176a52345db8b390f1e43dcaa895b7185d0c261428308985f318c6208bff0a3238aa5f6c3eb0d5d2ce619389451f6a22d4a4e975f0e4a3c4c1f840f9864e0d4c4a287bb01f237041809484964301ac1a9948d021a0f5c590884d1672228c0278df91e822b9c5a58d3710be3f845dbcbed06762eda59cc3530f7624c4026833522c621cc3748d2e964301ac1a9948d021a03e4451804f164239a47a08ae71a2203ec7be8d370a523ea47e88b3929092ede6218c2f176e312259cc05f167114a630089452a7200b4b3187330a52077cbb580609e835b1c3768fb69cd35c64b954b2186a603e4451948d128a24c45738d11164203ec7be8d370c0222d4456832d10922ce6b31857921212c865738a531a6e180480688ac95cf1ba43768d36914725143e48f4113da013207cc353128a1eec498804d066a03e4303949d11464fcc83a48a38c0e527442188a303be056c67c818a81f322b441a8843293a077c0ad818b0e661cdc25c96fd01b603e43748e68866b25141e397fb25d104360358353291a0cd4086908b21ae2b9c4308301060e0fc41fd91090f1e449a573c06b06a6523484590d7066a04344a2911505fe0be48988b210f1e326c59c83fb18a643f46208c872b7a0f0c57351319f6a22bc99e953126ee016c86d5115a20e0fec88a878f21ee449e64d8b3998a631046438b39191d44561a99109928a4214ade510787e60fc40ad816314465b5a881c2a31ec543de15190f70fe937f67d48dfca1ef1c347ea508b86a601ac7e0908b0c023c8ca77508b928a422a86dc2d72b41435e1a9806b291a0cd408683d71bf2314c6208c2d190e2ffc5f284131a5a0cec883508ba1161a0c3964fd19fa2335c00c8011212314a4ac3500dafce3f527e0c6e90dda53ba69bcb852266) (ReplayFast.packedGroup 6 0x513c801507d8c16247cbf48f85918e517a78dc86500f611ac0ad8f1307e23414226826f06423c6a48fc8cb118e182c353807b1e724422305c91f20fa59ec37587010dfe1bec36a88c704c6441cb178c971826448c61484031f0a371ca8f85030272182c89387fd29f53e1662f8c3d190644543ca961709ae3e12883d07d118e098c37587010dfe441c7ffd1231ffd441e83e88c704c6247c37d86eb1532441cb73951f09f6140c38086ff1ffe1bac37f860b224e210c3b3815900e65f1446a838f208e092c192827aa24f219448b88aca20f190431c81b10d1e034480e4a999cd65d7248fd07d2cf61bac38086ff0df61b54463869104c62a64b17846b2246441c463907d04c6247a6e3c6410c721a3c0688dc6a20f325c6458c5f187a320c77291072229448e4328935064e0232883cc3d0f2a317c28c874117462cd4b0b82bf09ae29ec55b9421232e441a88acc2919061e54772851919161d0464b88ef17462cd45fd95c5198a3e145808afb09ba37d455c9111220f1954a828788953341f44638263123e2a62548ce6b1501247e48f891720fa1bac37f90a1115a20d4421815b21b62a4254cd07d0dfe1bac4638263122e247c0468701220e0c9454c879f211d4426b0b95d2a20f156446850f790ca5f743c98a80a1b71bfc0ad81890d5e383c72f858ca1af004414f95c707e143067358c848ad732bc2b58c2aa0fb231c37d86eb20fa2b8c84f4f67a97e5df2571ccad15c52ba61df947095c73bac61d4add89723d9c25e4a8b952e006c56e8ae915165694571509f9916324464b88011ff541f683e9091922e5472845cf5b23813d664978f58a0fb231c37d86eb209b327c4688c8b1922320c3ff8ffaa01b33cc4874fff9dd62a627fdcc3d18be322c63c8ec519213fa6a4e83f28fcf22e43f34fe1992e304c7e0d4fb18513ee6a5a88d49f571ec461b4f958f4e320a7bec6a700f601dc79c88a69ebb320c64b8be1182658a45fd4f41884a0c7c25a4f23a6e218e278dc60b11613b966458c83100e325a759cc8b192e2fec4778d2d2b8a4a2a74bc1c70915316e6498c5b184d3a066d493509cd3491c3064e5f8dfe1c040094e2b88263c6a710c0e923ee03a491c8d1b277d380e55692da9bfb1bfc43397949bf3003c00980249b53079c0c2863c9b2b1ce419d945304263aca6c3c97f1a9f083472f4d37a26641745304d159a9e4c0c68a4d33818e18fa67fcb011b1a37d49ec902a8ad7309c61288010ad533560748b9498b72f0c63b8c5d182230be74b87e097db3b3c38c4bb98a761fea5dbc3c12ea515ae613856b18492e561c38da929e12e3643588c304b92c866868da917192bb66398bbf181a0f7462c4009801218e21fad2e507e92b9ebd8890f00124b943204a91a2fa19022b5cc210ad6307206bccf901ad29464358519117e3902435c51904860e7c07493d728a51c3669593648ddb31647f48bbe8a53318c5ff8fe9179104ae095804a893f32545f28f5d190d12766298e0318c509ce14e88270fe909be02e8ffa83d730b484f8be481f703ec0f581b8848b38bc5f741d380f601e4b0486a6835734443538499007a0094a04855e81f3231c07c41718f9a0f2c98d41278a324a1a086c9450f9227b207cc8c900d5037eb3a83f107f20b44b03406b86a6233c03580df024e06ac0b88949077a129c12240df86a601ac06f80f91cb21f1c62d86e9284903e61a980df129201ac33f8fd901f23dac21183bd1782533c25384bf06de288c0f080d907ed03e61a980df12923734035867f1fb20f5c07c957908c2118c4a4867f094e577c2308463093e17f4a7740f986a6037c4a4806b0cfe3f6417780f9021a21040e986e90dda53bc1378273005a238caab949d0b621cdcbce94a484e7252433f8fd912622ee2137c6030e4a527424e8e2100c1074e06f8353129201ac33f82ef01f20434420886b1a225e34a4e86ab07e205840ad8aed00c25964a158aa504d653ba086c0df06a614a408686d50dd253bc1518dcf01fe0fc41fc83fb1f3e3ffc826410d86a601ac06f867f12925e34b9540f986a6037c4a4806b0cfe3f643e0893100962e5407c86e90dda4d2c3018725293a12ec1f882f5058e5b6a07cc67f12921f047ec978d293a1aac38683f102b613d458480612d1a461206fc35300d619fc06f89450f8e182408680f9071a1ba4c07410d83a61bb40d4873481f303e41a9806b0cfe037c3e3894511da5234304826f302a1ba4376934b021a1f1c13994ef116a22dc1808dfc84df2514c0a86e90dda09bc421815b1b2a228e0c383f281f30d4c03580df0f8e251430480f9302a1bb40e9d29b218211d207cc35300d619fc06f87c7128a23b43048529302a1ba49a580f9021b0f340958d9481f31f1c13994ef10c222d206fc35301be03e408681d30e1624ec263c42f121d074e1a98e79098e074c451933d1096016cbd190da91471604b25929b08ea0bfc3fd44c7898e074c416953105461fbcb258474821b03e406f8353021a441c217933d0e1616049b288a30ffa32546168c8717ca1ce40bc884d206a2a949c191031f55228e2c093652e8e047c552410d81f2037c1a988e1021a1c2a395d33d19aa211a1f4c7410fc906563ce8e84821b131cb9040f981be0d4c035867f0f9a0f0447682f3127603e4227810d07d2326c63190fd167a2ea464a8c2d190e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x17bc3cd80511e7e282460986fb18be146416e80812d16325c5d18b77166a11e436a8625004e14e408284d72c2e2fea013ca4b1492293c6c68df122222a84013865510aa2c6c38c410591e60cf403685ef22f61b34365879b0a3214e42a084ef16022bec5828df522222a8c32a8855020913be8218ee91306204452084ee80db1d0c036460b8102231c37587010dfe2b8c1318ffe88ff489c1f341058e320644082912a8103231c02886ff0dd6020442e82631f9e3cfc48e89cd182659ec64b86fb0e021b5423f961709ae2c3c08f860b122e3f32305c53b0a0e1fdc2d58f2288ff098c48e8c3d18be14646098c790a562fec23f860a923b30f43d1879517c2320c1928821214222c223fc4d718262fec19e8c29080630f41318b0f023e361c5018a2f15422c0cb288ff30a721c645258aab1b8e3b5423f891c9b8f135c2838ea70b5653226c3ca4f0a72177c45882f50fe92c3e3fe88212be6320c68787390ead182e19e88f3187a317c28c8ba316ee2cd45878dc719061ce43ca8f330c161ff46c395f31a1e4c8a6c3c7fd1faa57cc0b48d0f0eb208546c34ff39852177c38788b129920c2c5f0914709213f3e02888c70102098c48f88d11efb44243cf87a11042488c5e84f67922e22d2305d74f0c1601ca791c2f51161182e791864089032824094d37d1725020646386fb0dd61bfc29586d500a204a459a8ba3187a3cfc63c8c5f1922282443485190f3617bc609849b0a8214e426b8481192e5ad41299617068630a42288c9717462cd45fd917b29da1b2c366860b130202044bb8b9501d2010a305d043258650ea24dc79b0a3229246a28df12222389c8cb865510aa22fc69087888903190431c8b0f03621a3c2c080c701a201cc667969082533bac6578c18823b062454540519196182c02886a70ace5c7c35588c7093624dc704811d178a30f46458c9718be1d047b38c9104c65fa42408c131efa0d0c431942d124221acbb2864102522f84303975710d90476028849b126e182c353971f0d56231c57182632fd204747be8863285a58e4bb288a70c0e226c0aa846900c212ec21a81289efb24dc3538eef124e2ed479c4e098cee471208ed7e9126e11940b1816102b60474493960920f9335e3cc879f1875126e30580510d4e159c35581392e3e231c7048c3d1916325c62f8c2911de3d9c64889330936335c3008c131e72100c1a184511dde0f8c4328a192c7228343988e5d0cee2f127b3c74111de213c4008ff31c593d1628c80e91c8247dc7e788bf1186187c42a87891a1a3c6e22c8d1a9c130144ae996c51f71335e35581610d4e24cc24d86070c021634b04846b2b95126e49986ab2afe1ccc33b970c80a3232c028441f845a20dc3b642af97f658748a28ffc80a30144463849b0c16427c15789350902107c35386ab2c2e5b9c2d3863d1ece1a3a20fc49b118e2fec463849b0c16014484f82af0902304c49a97e904c6325c35386ab083e04e4ad6942d1e72113c2e497f50b81120646389352fd21194198c92710c65cd2157c8c70936014484f826309020cc415745e39e8e3974bad8be08663182c46386a70d56585c7be96e70b4e14ec79c942d0c7a01e42e483310d1d0abe463849b0902304c0288c97213e098c62f8c8b0e8231e461e860b0d4e1aac09c85e30d961b3466b8dc70b4e3ce4a1685c9055e018442188b1059e34e2157c8c7093630f463c805118be1204609860b0d5604e464b8c8b0e82178c36586cd19ae427c1318dc72dce18f434786a7185205640bf9601014e53ec15787fd1e89335e5fd8c29192e322c5d18b77166a320c77287950b825af42298981228644522f1cc1317f60cf4614840311de31e45d18b77166a5944b678afb160a187430f8a151546099cb0e91d105160a344ad9143197e178c388448187ae126c4638c2900a2427c1318c5f1916325c4778741187a2e8c5bb860b0d4e1aac688856702b605848988dc72c2e320c7728bfb1e361e54662962f2d7a2c0458185b30b06283455c8ac903da37943f5885b051e4a6486940518936182c4638ef512561aac7de8c29119630f4648879b1916213c63c85ef0e822e8c5bb8c5f1ff6146471688051006120455e8ab91ab62a8c56c853900a24abc26b830f0102585c32087191c8a452436f8101279d2b7619582270505247e46888d50f3e30641d48bea89430e3c8f8449b9196231c5718263123e182c35586a7226e335c49a80a7083e5b9c79c95ad1c1218f424d832f09421a3c027812c883f182c35588c72c2e107c094c9352cf61aac49388632c72229c320863902aa45240948adc99af44dc4638ae304c6247c30586ab0d4e335cb73853b285a3ce42d380790b9218f434795d3066322845748061066205644588767245d3b569608ed51a9144de4638ae304c659ec48f860b0d561a9c688815b02c258248988cd7126a1194493907da03a41f2898c53b093256bc421912784461daa884c793220f1e7c61b50f791de39344038d250fd605eca14502f802240ba83ec84d10c643dc0088a8127862adcb848a969e8352fc9d94cd7918e4422651cca311a92a2e597806112220b543b543eb87d6335c488491f9196182c353807b1e7201dc453860b0d4e01ec79c88c72c2e247c7de84672fd21aac688815b1e2641f43208639203a45243eb8129024a0c8c7a096631516) (ReplayFast.packedGroup 6 0xfae0288027118e3e146458c9119061cec3ff83eb192e327c42786a70d5634442b3815b1a4a2b1c55693b726192a86477873b1dc64d6c5818ac91f9e3492264c6ab1a22056c98643eb918e320c5fd8c8b19221ffc39d8ba3166a009c3558fbd2e161a9c6888aa102b6135c79c83eb293216cc46583f118be53b42278c9f06761d5c4278aa91e6e336c28e90fe810323bc3f18d0116bd01460288b1d0102132401385012dd6231c6458c1311ee32443208d4f0362325c2b3901d100221ee3e28f0717c22b1c55c931c89932c740408051118e322c60988f71922009c28086ff0c8206c42b3887b002e16342648c972b9e20045818ac91e0d21ee01386ff212221ea040c8c70df62c7462f8c7919223cfc645802700a21404380846b010232d4b758bc503ca19046a780ab192e20043a0884f1d4e3b7c61484231eb20fc276fc1c907364baa753c8ef135a363456287e5050a3dd41f84081918e2c7479f846b1922322c01380510a0235b432080810cf645241428e0f07f61d0442790911dbe325a58ec02700a2140432087e72dd62c740d88e6720392c7602887e70e02009c6b6867b0a025bac0f297010dfe3a9c23284230c22435c1f88f591cbe2c748994f5985ea245c25d4ea780a2009c6b6867b1f71353e01385012fa121ee28086411ada19ec8a486af261a2a8402d85cb0b1a37143b880190f8a08ba3f4ce9517f11f9e46888d5072e329a264c83d1d4d0fd63f387e88103373c1fa40518102432401384fd09e6135c02888c71f0a322c6418c910ffe5434a8f8f7f0992304cb738845192e327c7ce9407109e343c555891712460fecaf98ad709760c2cb5f4845ae4a3c8c422408180a2009c65a8f85118e1bec6458c8319221ffc79f82dd18f22e8c59a8641193e213c43d8c13036223dc2b394091e2e3c1c3e88ac9158a094c5818ad7219e22040408c97271641c4821895c90f7231c6458c91109e327cb8096eb19061ffc39d8f3f17461a442358081192e210415f8ad710fe177c43d83f907e21a942d8933c90f70a5414f8061066a2b4a028c0512192009c27e84f309ae231c7c28c8317f6322c64887ff0e761bec62f8c7916ee2cd434884c918260cf447b8c9f0eae483c4278f3715522aac30f861d0a3e2b0c56b8f0707d2433ca1e85728993320c38086ff26ca2b4c86b83fb2932325c64f940680a3231c7c28c8317f6322c64887ff0e7631e437d80270a5e18940288c1310f6325cae78b0116062bec5568ab915b610246418c910ffe1cec62f8b77166a327ca038759109e467426484eb1a9e28f243dc8c71916304c47b833d0daa009cb3c86411eb219ec05581b118522f142b383fd074e07241af8a03140a36cc5648aa314561f8c38c887b092101464638f85191601444638c8319223cfc2358c97109e3ffc4638c830ffe3cfc2358ff31ff6009a7ffc8c719221ffc64b8ff3004e5714a45828507e93feebb9930c9fe723bc39d8dcf26ca058c142856707e61fac1fd8ac916063932028c027122e01427e7cbab1a764a0a7e6d33d21ad3d462de928287eb18e4320867b22920fd2028d7b11216243c02882d91089353e39d8d4f2ed93c8eb9282f128e93c5e26990109ddf16742cb87108ddb4ed43764ed597f21e945fa4ea79eb23d4448847d18fa22c46025855e9543017427e930c945f031c254c67b0c75057e25484af26a1020648b97b080a313f42d4970b0d5d009e0af8051010221747538a2f004e231c3558f89126633349c18b0f1dde58bcb3988212011057e028808110ba009c75380dd02be2084b0c90a10fea1fb63b588b105ea2e720afc051004e020442e8b0f154105562338869124d02060138ea701ba28bc02888c70fda0554013808100a23a9c7c48ccd06721fb403b9765126e231c51788cb18be5c7c64b8c3d19221e6c6098c8302be204442695f31a3a506a3f6c08100a2009c7538f89199a0ce44638a2f2e3e325c35581392706304cb17886902be40243fe923729f65f54614415f918e28bc04080272e3e325c355813919223a9c6098c832ce6204477794fb126e30a2040c8c7145e3a9c01380dd00a202043f68155a7061a9c355858102aa057c0309237224e2b4a3f6c8c7145e320c39c8081187a324463c85ef0f363a9c609802700a21a9c465967318be585c28c8bfb067a2c4442687ed19a6506c4088ab7157a325c6d98d5b0c82244429c80ab07f66002588c051145e009c9c188c70d56057c56986a70b020554030829b00f2232cb0b80771d4e58e40d79669124e33c4a3382d305ae255425a8405078a55aa040c051199a014455088c7145e30f46488c790bde1e6c4658c5f0a5614645888080963748dcb4c4081804e3a9c06e8051118e28bcb1788691fb6020464b8c13187a1aac453900909ae2c6c3fe853917f63c5c7744aa195423a9e5178051118e28246e3cdfd1b0f312cb174b1ba01248dc3b38159245d28be0138051118e2b8c42e8263145e2c3c58d88212c32459c7ed876b0fea55b4355900917392c6e5718a2f1543009c5504b0fa7061a9c355858102aa3f54b344aa1ace6229a517c051004e247642e82732979195611690d08c1732b4649454182aa333c48a966889df20c485d41058b3a14e2040c8a72ce6140cba284e2804f020437586ff118e182c79f80271922098c8914027918e182c61e86eb18f2)) (q (ReplayFast.packedGroup 6 0x18481e854185b20b5c757447b819a009cb45972505e252040f48fb1199d0a5e01381b10a02231c64f908f00a2009c0d884f309fa048423d87010dfe1404463886900e65a3c42582d305b20b5c550891712464ce4a86829706e6079425d8eac88f7245c9954121918e06c426b80270a0211ec028812110f6150213bc2770d5521ee5048ab488f711ec0908027036213f402886ab02b2333c13b47ad80924d2a387c7ad17bd11ee0d884d7004e140402886ff02421c040078a0908f6231c2a0cc9f11a2246a23dc0510dfe0484380800f14121bec0d88027118e5a2ca4085410a0211ea2a0cc7917f6304c62f8bc518521144870412180a204847fb88c7004e06c428084d700a215043878c4b10f6246e6488c83192e204459947f18fe21aaa387c541118e009c0d88501193e13cc26b80510e1e289c00894a310d2330c3fa484587a612d2387cc9f141258aa2a0c0270362048427e84f300a23bd4355854102423ef435581b1004e13f428084d700a2231c387815b2f7a060c78a89110ffa198c64f88d119222fec6098c832d023402387c06109de0592090c845118e01440d884d7004e140427981211236327c38086ff0e1e21a4039968f19871ff44688b32908b231c02881b1004e1404090891b193e1bfc37d867b198621147344cc3804e06c4463805109ae1404090891b005a1ff4a2f8b3399222fec6098c83192e59f4a05491b993e28248474121918e1bec01380510362140464f87010dfe5a2c0908b3319860f446a7863d0aaa348c48d88691a2a243c5c994c107f634da6a7c0ab0e11348e279850109ae327c4688c9117f6304c6418ad318525a3c22887fd1a03551c555940a998706c459980270aa618f49728b5f922e243a599c02700a213cc38086ff0df619ecbde8ccf121600b448d8e692d1e009258ec8110e724db447f4b1b9b76321255acdfd1896003a422c04911a23d7464841b18362014401388c7199a4e0c35386ab0b022114a8696eb2e0246443208061015623dc55a88a700e2088414d90d12ad63604576c3eb2cca0f7255ac051118e0584b90962f08ca32ca47bc07714120592422c1b103551f46a768ca117f51c3e38086ff11ed06c642286fb00a2009c387950d2dd65c0432081b10b121604a048f1700c219540288027118e327c3e8908f052f01cc14b955e9543017402d8b3310961624b51470f8e021bfc01388c70c7219ec38788f7a7ba3cfa387c6fb108a19040d88f17281201442c085890e1e009c4638917124623dc55080cb16360182550c6410c7219ec98692e500e60614550804b07a6157c25c878f21525b32550c7c5295d23de491891700a221a437d88450c8206c478b94090b02162405580270c7219ec38787010dfe231c64f87d111ee1c240658323204e018425d82d92d31266e1cb83a3175d23de31c867b0c824524986807300b62ad4b4748458e021bfc02888c714122b3479f8e5f001e32b400d470f8df6014401388c70c72190433d81210362160438796eb199e5c92387d68b0e1e5efc0c48fc28e1f02acb458c9f0e1323441eecc79182630a462f83dd1789048648b8ce480a3009c02886eb0ce61aac88b971f0d4e21043848f39005a01e42fe85d10e5a1cbc2b1893702fe0224090863c8e13014419bd715004d02065fd8c972b8a53b49454051804e231c0288081066e1c3c6458c91182623dc38484d70a0213f46419551193e21143ff8c97109e3e7455496fb0d4d1c26463870f1922322c427808100a203740138337196a2f146098c791336325c38495c91906327cb848a2b156e2b5c3f08ce7263a2204614823917c20c2c1dc827b0d564884320836b1efe12d24cdc8c7004e32d45e28c791f7a46443208c2918be02ac1ee470f918e009c387887b8a02517a422d6e710891c3e19b808100a23e14384d6eb01ba4074353447ba96a348a1f5caed18450cde0408027118e0cdc26b850107d6322c6488c830e761ffc23d95cf16022ab464f875688f7231c04083eb1826322c47b8bfb18f20cdcb738051004e1aac7de93cb027230a45e283fd2d020aba1f5c027066e14047c2433780a206ae0d5802685c30f147fc42bb80ba15f4038816483575e84202408180a2009c46383eb01021404b7582650d4e06ac2b38c8b1922325c400901d11de21ea0d5c05101020fac01385011a221a9c355864102c206ac02f842b046e2c74bec41ab82c221b42bc85a9035608943b841abacc601cc00d81ab0f8a41fc8994265965e3742040c3eb00a23e1404082bb1082099215dc02709fa135c4638c8b190632443ff8c792aa23ef4a8695af18522f1479188cb0156317c76f8c9f276226b2040c8c71f0a322c6418c910ffe31e45d18b77166a0facaa8834d07ae0144013852f0c4a1a4419b8c9711de327c4279709156e2b5c440887f219e179c55086cd0e121c3c35386ab2322159c09c8c5f1e0e02043158ce7158e2b2c15d82e1155a260c819841d2772257c076847b13350cde4638027196a2f146458c8319221ffc63c8fbd085e37448c886410d4e30a4b9c82cd18be02ac2b3839b1dbe0fc44d689ab089e2b1466d8d0d117a3c1a132c02709fa4cf424c95af09920a6411083f105b64cfc2328265066d08de235823684cb0994b5044c99e264aaa1f5c051004e0fac28084c8963b01ec013850119863e8411182992ac1) (ReplayFast.packedGroup 6 0x48840e994bf23c9074e30285a92f3a22dc2af832f009506c60138cb500a224d4bf48465084605846ee89270976582402588631136302a0b2cc130bc630a207dc0d70102231c013805104c61a9c355950d01f606c4b73863d0aaa5b9c79c8079004e13f42808051118e05941ea836f163e4c120b2cf3900f601e40b281592c020874917416580c20594113832b002a4d8a0d8c8c701ae009c04086a701f63ce42e880510bfe13f413184992b5e4cf4110837306da523c31b856304d23faa07dc0d7004e543404086ab118e01443209191015603ec4328863052e231c0b08b93195e58ba07dc0d70c8202ac01391912a1a231c14b80d72dd6020435388c700a2098c80e808101ae0f5c32080ab004e4644b7597012a1a1a9c2b388c700a2098cb3d955101f617fc0e985790ba201d42af8061267a07b402582b12cde0e3c46a8b351746322c63c8c83192e317c6148bc51dbe26b46c68ac51e4e1b2c87b40fb8d56058446380fb08d606c207dc6ab02c2009c8c897012a1a1a9c02888c70362132407d933d00961814bce855e83632a04735962e81f73c4c264832520065c1499e40d78102231c013805104c659ec06b850109fa03ec0d5c6a7126a50b479c85ff1c0e22b419688488243012498540fb824203ea0d2c1e518f103ee46380270102035c355813901f61404028967b04ed048601380d701f65b9c9e540fb804e035c279808100a2231c07d942d10ca218c3588d1102c240ba07dc081004e035c28088c700a259ec13186a70d563ce42e8816102b617fc46580a701f64524090844f1f7231e45fd8c9718be30a45e294ed03610486ad784990532014401383f105b20b4409040fb8cf606ac2b180ab009206945fd8ee5067603ea14dc8d511a21e4cb2d41e5985257141578bc48363072419d8cd48357079c33d81b081af06ac040c02700a21bfc3808081001e21940f290c901ae13f4a8f936527a6056403083210a8240c2137d47f11a508be5fd8c13190630a48898be081af014437f87010102003c01381e509fa547c0ac80610642035c864886527a615342a98f6683cb0204b8080510dfe1c04040800f10ca005c46380d703ca24d419382631f6a1634bd741e58dfe0204380800f01ae231c37d8027010228bc32080ab052d035e00b80512cf6009c0b1936508d60fcc2c686050b52155c13740818e021bfc01388c701ae140411780d701021bfc380802709fa13cc0398fcd2dce432428080512cf6231ca8f950d200e4c149e9922f1f520dbc2a6821d0aae0f5206bc0810e021bfc0288027118e5bac06b8e5f002200f46fc82630abe1814030841f0dfe1c04463822e81af0204b758051004e035c4218d7481af0204b758701004e32d40f280510c82035c49a832708ce12f41b484ba81af020432080ab004e32d437d88c70daa0144b3d869101ae0a5e7dc83dc81af02ac23595511f722e8c6458c791906325c62f8ee518522f1476f89ad13563a9c15f8df10ef240aa040c7010dfe009c46380810a02035c117ca911e7d035e02888650102432401384fd0a0259ec46380d7126a0c9c2338263116a22bc2a688492d1a4f4a06bc0812a3e04e401384f300e6014428088c72cf6035c11782779f72304c64b8ee51f8108bea8f914900a2219401387010dfe59ec86b815b1a0a11341908121a06218f206bc0812a3e009c2798073219219ec9e980270cf6014443287010dfe1becb3d88c708d6435c0ad829f1a0a113492780df005a0c8412588b1079e15449a840818e021bfc0288027118e020479f8e5f002215a401e8df902422a043de80d6824300446fc803d0ad242dc53187cb01af158433d953681031bfc028802702421ef46b68dc50ede25f47d0867b0ffa210c32091490d5e163400c822f064a020449a846701ad020632080ab118e0144b3d90db2be250747dc808083634a841e78130834b51fcac2412180a21becb3d8027118e18e498686410cf602ac97281811c1e048449a832708ce33e2090c12117f6304c64b8ee518522f141d392a682431c243c983ea81f73acc614405181f61bac01386ab0ce60144052863c80a3014407d86eb0d4e16044638027222e5c7c35581392706333433981b12d8a51940908c4b034a1cc448a8c9f126e59a43fe95c31fc104860908a812c5e0044a31801b2e421e94232960e8363014407d86eb0d56009c88b971f199a4e0c09088c70362135c13b80fb0dd65c7c0288ccd1896009c33986ab034a1cc449b88c7222e246c64f8ee684ef004451341b1866e03ea090c07710d22a8447b40fb804e06c428084fd024203ec0288297053609dc2a0884a85370054921847a81f7231c01381b10a020a5c64f812109fa13cc0288ff7076a21ec5998ab5189601c43f8805b0536088446589212ad636049f580fb18b604e46618c131906325c614881129f5330eb328ee0956b06c4090829710f6231c013850100a23fdc55a4b338362048414b887b00a2009c27984fd1fee14044638ab5189601c43f888cb01ba016c14d822119e20db41b982012ad618dc1348e68956b327cb15487b80a2009c27984fd076a3fdc2808077141221a4039968f10960b5c91786aa876b009c4638fbd2e4a0bc4a868ccf076a0354352c37306de08741ea42978242009c0d884fd00a21bec37f8701052e033400788692902405405486a502b2))) (q (q (ReplayFast.packedGroup 6 0xa6437d80b30e0212c41174299804e1bec14c86d500a62824059829f04c6009c37d8053141202cc6578e9517d2234473588d50f423df41c781ec853f0204468879917422dcc5988c7718ba309c6088897192602441ce834311e64f8a14cc0530926014c14c9063193d0a66013805314121bec46880b281033294be04053804e03e404084670dfe1bec36a80270d22014c0598269052e219449a832704c63ed4457949d2d1a5654b9742979916325c4778c4f18be31e4648954f10024d9c9b08b01160636346fa8ac9035645d478387910a3e34f2029c08108ce0a5c37d81b10102119c02982979c2a219413bc935064e098c7da88af1c8e041e25b84bd293a52fc16c81870895014e013808108f20b7436a8ae30a5e079c13b8cad17422dcc63b8c890e3e324c4688c9f0f422f7c14b8a7b153a437c8ba87150e22235428f8191020e259c8958a6b00a617ca14bc6131ae2363495a8e7d257e02ac1fd83512a46329a13bc0812c86517a134c92f1b99079e01381e5995a3132040c8c7010106966578c1c81031bec01381e501660694040826303ce2354468838f1cd61e841ce81ed98462f3c192822b050601247dc41e7804e1bec0f295d3016507960d2852f0df60204131802710ea0b7436a949103ca2ddc5d18c8b18f2317c6148c4f192e1d04363861311de079c5fd81ed190651a45808b0514e237d4551905122ea1c448e8851f19b1079e3638c5f17462ddc59a8e2316022c146fa90d91546079c8ba424b9cd631620f2c08108d6069437d82630e02574c0f281ed11aa23441c7947f064a3ee407f804928822b7414182fd04961e1c1f8805d06d64942117ce6b189107b638086ff12fa22847e6878683cf147428f8341067e10fc4ac91d103822994362934e834b009c37d81a5016608bc01386d50df602040f39501034a02cc7bd834d11a207b43cf8c391832300c61f8741069507b63cf8c34834b02040f395010df60b7436a81ed034a2cd45bb8c8b18f2317c6148c3d192e1b1c78588ef14f637d46c68a9f1206474420a8616845f3bac61841a583ce11ac01380810df6098c38086ff153223541c79053034a373c1f88073267a428441a84f90669069623582fd05ea3ee46b481a483db009c7bd8c4e83cf1bec01381e7123e02ca0f3c0810df61b5401391572922574c6458c7918be30f464b95c51e161b1c7d692be83cb219423581631b9e0fcc17a933d0c0a22c42d4936483a70bb45e241a5809e1a1c9a881e702fe228a040c8c70df6009c0408cb3192202cc23581a50f1e327c3cd879d187a2f8448b822b0ed61dbca4a84ff0e55069637d8027196602cc6278c5f18f2324464580810daa06ac6c681a5122e52549b38c96834b1b5401386fb18be313c6488c8b016606ac6c68c79190651a40d28c96836332b462e41a5885e2d7a040c0270df61b54040852f19de2cd45bb8c8b192231e45fd8c5f185202cc62786130e8206c43c881a510021b1c16588ef28320b9c78e8b0106820cfc6fa84c320ad069664f86fb004e069405941b187ae32444278741004e313c36a86fb18be4c4c30982dd0d223c340d58d8d01f60b2c0d2c1a5192d06ae42786130e823c3428e851f17462cd453d8ab721be348467340fb9922320c3ff884f17462cd45558ac5031e3bc4404800100ae261c52f89ef051e03ea0d2c917292904a644087e506160c22040c0270df6020457180b28247243c845890a81f70fd47a88f3a81031bec48b80810ad6427a040c90f121610cc597904c80a3311c61a8f0b18ad009e013805101021bac4999324810304a407d88c7004e0144040972910ba33343558b0f2c5e048ca868f7f034a24d4a5f8d83212a44ca0d2c08101f6014442e8b0f0252333401381232a1a2e14463962f1cf62e4a091c081199a231c09480fb00a22174587967b27860044355813904c6586c9c18569024624d4493844f08ca56ec53093470ffa1702091c081199a04a407d805110ba2c3c2b488c7024658ba094c0fb00a2020442e97e9141201dc0139729118e4e0c3559463034a5434453863d025205640c186a500e506960d580fb0d5604e4040938300a25fa45048077004e59ec4638c13192e30a44798451036206920d5c02700a203ec04093832fd201dc0d88fb881f7231c028826301021bfc38080fb03563cfc02888c7004e098c0d58e950ad254344ca8b848357014449a80272e522174193846703a622d467c86410a9a18f207dc7010dfe231c01380fb03563cfc8f58011172637e473d8b8501a619ec6d4812e8357020450480fb118e009c02882632e522174a86891703a60354b75863d0a9a22d47a1830b07aa0dbc1fd8fb9182630a457f8be082533f540308321206103ee07d88c70e021bfc0948f3e824738045c940fb80a2009c463826301025ca442e891703a65ef4028808110ba009cb9488c704c6245c0e9967b01f6111409184f30a021c040f483d1035601ccba787fd03ca3d0c192824b0aa20a020f2cfb9045d074e7ea8061064222ba0d8d4812f7a5dec039412380a203ec37d88c704c6020409191670c8202ac57641ab82b23b6a091d7a1004d03ee38086ff118e014404084811399035e25d8123096d0206028967b004e231c131808101f6035c28084fd0355035e040805101f624d401380d7196a232cb7588c704c61a9c3558f7f0362) (ReplayFast.packedGroup 6 0x1ee438883990c9a0e2a27ccc8b0e82325c47786130d8e2ddc59a8c83052e51a442d8b01160629c44528ac91d0629649418d248933388c19d90d91601120664b8c8b11de009c62786c71ae2363474188ff26ce135c3fe8ee51922098c3b4447b9cd631ca226c4d704561db2219ccb304c6078c210c8d5194252d457486f884cb056ca7a418f91de4afc47f91d1082a4fd2041c0270106590c13480b31c2a517a0a7c2c90551020e01384f90166020ca488c908107009c27c80b318520204029973501060e3ca76839b07322fec5e28be1085e57ac062836d043a160a041c053010213e401380b310ea5cd42d98c5f189e184c6148c8b18f22e8c5bb8b35010626b45058a7b156e2b5c07d931d17c2053c5fd842f031e10bc4278eb917e63e343158421087e05a404783472aa643fc8029798829f322c7168c3d263a2f8463c8027189e184c07d8053010221d4b9a85b318522e8c5bb8b350676053c53b8a0720320994210c84f09622fcc8198cbf10fe200c4c0414f8b6621d4029814f04cb10cc64f414f8c2649c419d80fb109e11ec2a040838b6621d401380b31852317c63c8aab1ae2053c5fd842f04ca29fc5418df51a3a26cc4b88a9f263a2f84041818f993e08ac95b836d01560efc76f8bc481070f5c6148027189e31e45bb8b3511fa063c5f986df03821164976808284cb2fec2178875004e313c3098c2918f203ec0c7879d193e2f8411592b706da02ac1df8bc501b203a476f8da10ca626ac227877b2f8d063e5fd884f1852009c6278c7917462ddc59a8265141e2b6c68e84b11c5a2fcc315898f197e2904863818f137a3a0a187c22b077e0db2132cbfb07ae30a40138c4f18f22e8c5bb8b3511fa063c6418499089e0c3c0b48264861f213c2a08347068a120455f8ab912e22b64258844d21e2200c18784210911150642790ff070a000c002862b049243c455c8ad90961063e217884f0e822e8c5bb8b350ffe05e43ac8be104064adc1b680ab077e39f45e286c9039237ac56c844c829f21d401380b300a6053c3ce879b193e15045f0414f9ae216cc4278c2918be009c6278c7917462ddc59a814f14fe2a0c56d8d1d142612c475c8bf31f1a4a6421f9213197d053e62f8027189e184c6b88c7924e216cc05983d718522ddc029869101f6053c0c78be114ba15062198c3c831f090c98e8d1f0c2649c44278ce726222ae456c847a829f0cec55588750c262e8c59a8c83031e35cc40480ef016a25940a780a089f332b446a8ca1073a5404613441f8a3e107a258c315100a2202041d14d091e0c5404144999b42056c13244818c56346c673447ba36a366c30980fb08ae32fc226880320ed11368da8d9b110221fc2cc908888671f1468886ab16f2056c5974031806a00c49658b608863262c4ac80ef21dd107e36e917487d71ec43d98bd087bb03141ea43d187a232443878c8087a32da48ed8be0879f06ac64883b599021eac61d41ab83563e5461e41a5987a139c6414081918e02040d28f3c86d3285c19bc40321d50c262239409055e1a2c2ad41ab8f4a3eaa0d2c08100a606acbf488cb034906ae04088cb0361020616e8053004e1a443228081035631e40598c4f1412079c1318309052d0c7e1128786852f325c64588ef0e82184c3638ba316ee2cd46418ee528d250645808347068a37d445280fb131e10fc5c441e7992e322c4778c4f18f22e8c5bb864519220a5caa7936710021b7436f8b0312ce2b2452f92831e0d06ae02981ab01ba079c18f97e903db1d2c46888d50f3e1e846508caf11aa0e3c0f68c18864332bc615431f80a606ac06e81e7195a234446a87a1071e0e5c5ef947117f1079e02981e728bd0b9ea3186aa8357014c50481ab04c60b9c184c07b0d561a9c0ad8f3920390b9e02981e7afd2078e4688793195e308a0d5d45f11a21e643d08bdf0356309c30887e88357014c0408a0908d6517c46887990f422f7c3c784791c0225545fc89270456513c24c876e81f71b7c9004081804e1914029906f010203ec05981ab2c8632c20d5c645004e03ec059805320de517a07dc05320de020407d8cb1185103ee21484c88103009c3228081195e02ca040c47901020b74029869114120b9c63c8c8b03ce2fec0f18c91109e2e8c5bb8b3507ae184c64f8c830ffe03ec36f86dd197e374c56b90cf10fe220418a908919f649c44b78aca81f7327c3a08c91109e0f5c3098f0d035635c464f927101f50b9ea2f805308f2078e0f189152929078ea4a846b00f634442648433121210c478995af23761dc403981fb2cea087c0f142afa812540a0f3c42f099102060138c4f0102306c70a81e68103009c62784790102009ca808f0080a7231c38086ff00a6397c79f829f8022003c0378caf172632b400d82631cd62a0446888d50f420e5c8998569065e35aa14cc85d236109de46888d50f420e5c89986110ad1014e463805314121bec01380b305321c0413b8cad18ba12c41254277853e014c50486fb004e02cc14c968b08ce21a436a82af04ee184c23c82dd0c161b1c16888f311a223543c78c9f071e0e5c1d18ca720a613947ed86ad14f62a748ba90df23661c4438a80f10b6e06ec89584b502d20c7c03042d1995a3042157c05314121bec01380b305321c046568e6b18ee12c4639429f80a6282437d80270166079401380531412)) (q (ReplayFast.packedGroup 6 0x13263c8940b0c56413c941444d83a22cd45d18027189e322c0f680531266324449b8c29125a325c62f82e706762fec1a18c13068a0d1c477807916ee0f7e06f8fbf08424e6c1fd84152a9625fc2c189e712b2087428e844d0f1e0f7c64f444d909e23bc4008eb9156e2ae45628ad907d234fcb5f42e7909e1d0430988ef100209de4e88ac7089907b646581d101be58bc13b81ed18260d0c0948c97004e322c62780530dd6317c30980dd00521d0495a8bfb156e0b9c2648c2911160764be18de1109a2f8474d87a30f2e30f4641860912fa2284bea80608993074406f962f04ee07b46098343025257c40138c4f18be184c645874113a2286464b80530dd6114419b42e783a2037cb17827703da304c1a181292be2009c6278c5f0c26322c3a089d11602325c648886f2d4909de46581d11916014c4968c9711de24cc6488801004e24dc6148c4f18be184c13b8c1327162c043a0906884ef037c0e881ed2c5d074613b80530dd60cc40e880dd09920b9c4318bb5124d0b9e13b81d10992014c37594a911aa0e3c1cb95ed297e01e402986eb05ce0dba264c27700a61bac19881d12fb632ca0e8c27701be0cc465780530dd603740e884c908d221bc0ec97c311aa0e3c25e889b2ec9132646a95d3071e1be4a38981086d3014c375836883a3014c375801300220742132c0530dd6099213bccaf066232b402986eb04ee13242198c2684ef32bc06f8cad03da004c00780111726006c13182770931132602986eb04c6180443188ad116a0b4c39986a70d5605fca7a4481901a203c4c1444d91de014c37596668867119469789268863004c0078011152d108640b928487bf554c2e59222860303c41c542fba3523c92168c83702260b3c45942658d4e099435541ed80a61bac77b40df80a61bac06f88cb004e0b44180901b03da313c6458c5f0052304c309874117f60d0c4e289d115f6286417d8c9110ca5fa44938c29089e0cda17dc343100249e47df938b17c20fec61483230772119c25b41ed80a61bac06f830101ba32b40f684672fd2249c17d830528be234446a87a1072e2f7c6b58bf883db32cc432892705f222d430481ed15310c0616880530dd6037c235892710ca0c041f883fb07be322c64888ef10023efc5818ac926fd0f7e06f80530dd611ac493830107e221944658d11004e0f7ca4e8423084a598c35380730b4a58dc7fa86811bc63c2446a965b289e41121efc0df00a61bac235892710ca32ca168c0530dd60afc64b860b2fd20c8215fd70f00a504a6bef805281bf232c0138053125a24dc4998331189e322c62f8c97192230a430988ef0e82200406f8c130686495c9c540df866224542358c8b00a624cc648884f125a325c400874111de2e8c34880df193e320c15f82d1156e2b5c581959b159208e4094433180a624dc4998cb28577340c60e40df88d6014c375892d1a2224cc06f82fd07e20aec08982d92c4e211a15dc0530dd6578c198966281bf11ac02986eb125a344449b807b05760cc4b3180731e26089406f433185aa08da168c0530dd63efc1fd84c8857711ac02986eb00ee01ec9af80732cc608dc14a958283cf0754be74053918e014a0e8c6ab0d4e003c15d858c816728d432940539196014a041cc911906327c58e4081867a0ff41ef4053804e020c02980b280cf35c46d987210c59014e03380531fee02020d8c0ab1f35020602980810106079c0d880dd05a211a40088df91d2a4254a19913307720742168c067010606c40f3805301ba01f474a88d10f321e846538cd717be488c11583b9246e1dbc82994c309ea006a14fd0432df24cd20f2ca9508d201f40f241e78362020c02980dd084106c604081e3036211a454841b180ce078c029807d28bd063e42b8e5080fb24d403e408380ce02046e3806700a6063c49080830b0e34643fd4083831e11b4041418f80ce3334029806714a6020e0408013053d019e01381b1016606c40c780830102014c013869108ca019c49a833080cf325c6458c5f189e31e4648954f03ce20049b3806716062b24baa85408363063c04080530866037416881b11d2a2fbc24c8481212a2f52168c0530866037404195f1031e009c04082d10862113424c85511d2a2fdc240909517b9154646a88d10f421e7c3a086130aa21204b708bd906861b1c5d394188aa30e8c1cb838f208a5bb45d7832f288215369a184f983f6094224cc93511aa23441c7947f065e1e4c8848e0707462a045df84690aed113646a83a1072e39ac5f18bfd09023212218c05301ba02040138e6b189211342188481865e0ee46b5905304a111360138fdc85a357c40f282d10c26182c656945f2db232243a083430fd22354a0b96df0ffa1134b77443380a6063c2328d11010232b42198263126a249c43193f709023f9c3b4448188ca009c14d842319920fc40ad8b99271110ce23280270fd2108c66483f102b6517c9c48225045a0aa2218d09517a50c7e4c1897f12be10c407791f8831f009c2198c4f010631e462f8c29090229ec20f8c8b0e8202cc55b8a9d1416325c47786c717462ddc59a869109322fec27c874b031e2c045818a7115923a0c26b85411922098c45087690ede20d418f454191de4d8440087d2831f1d0447786c7120623fc9cd9367031e1054406845717e6092442d89810f1a299c56085190be6) (ReplayFast.packedGroup 6 0x4f240d68019277906b608c83c5022e07547f280cf01564f2407b8049091a01e49a581ad03660384051829704161584101822706d6143c26980611bba180c2d6969d07e63c6448895512be215dc463904118a6318c3098d772d0a5ae22bbc56b28be15da08bc03902320f1402480d3018a033c08b858d01460a5c2b0852501fd163600c821d20a637ec00880ff0a4e4e0214bc0a309e252fc0308329052d161ea5f85fb00c1160e2fb855e8aab15542bccc8519263c2464b45558aaa2c046fa85790b063c246368c5f25a231e22c1cc6b18ee4b4462e457998ce31cc9688c58892b2c045389516823304641e2849506dd15de6488c6d1906317c63c92db26b24b422b5cc85095f39ac64b4495892a006c02483c50956046c338867b0d021a141fd8439084615ac10184af0aee0cbc49a8e072882378423480868aef327c4688c91189e31b464b8c8325b625ac95944af80361e3c3e588d11922313c6368c971826320c62f8c79102212ba2b5c3c502320dc22aacc65282512be47883430e725062256c57f09a9125602483c5092a12ae3e2848c892f0f146fb449582321a142b487cb00710c2663286b318dd0a5e712826180f601dc1918281010e12d2041d4bf2a0e018201cc3c500920dbc1308281095a12ac7d18fe50ce2233402483c506de098414084ab025a0c8ca388df7113a108c1b8821d065e12542568fa327923f9401c91eb0ce203fc00b830920224b3a01ccc9f0d0219c407a81b5119a00e400d89272a2a21342879567193e2d3c63288d1010509861e2947104c20f141b8821d052e01dc1284261878a0dc4130821d06de227402481e103aa125c2578fa30aaa04cc338825100f60c14466801b0e06249a2b4d45f19311556024811b04a201ec1828fb50c1a197429682dd802e03fa14bc3c506de10d42118ba5086e37dc024942f279204b47f2865b0d022334128801b00f60b74182870319e25fa4a2f8c4f18be0a5c63c4309878a15541b78435084637dca388049065e0c8c25684ab001e3e8c9e4812d1fca17dc64f865b0d02157c18484d70b5e5174b10455581ea07547cd434f95564dd41068ef11b1a1cec7938e4d2d0e0d3c20d8a3b130642e489a4553812a05dc66f454185e645b42a08551877a40b22a0c4a5009e132606a83c30cfa51ec09b44a5988230b45e48be511923e3c63188bf171912661cc82431a4d11363838c6320823bf2219c61518e10f7e49d890a87bb0f0406143698f9a2c6219bc8c3068e0d1432980fb087d00ae64a8c2d073600ac65c8c98805730b40e4870701d219141cd802b0cf245b431c863d190e135c27e80ab0f221ce4a4c810f122226b43fe93b086631e6c7a24321982e2ffc32283fd08a20b42173c36f267e035416b806085a71c1c3228c7120821adc76c42d197fe14a45e48a0d145a3ff2167c413062e4a7424442bf874e104c35e8a7484ef186c949426ba1fa03ec6314265832645720f6c01b192906e63af8889212e0ae44ae41a5851e1faa0b2c321192d05561df82f6825300fc2a140dfa8722bc206ec01b2ab1014e6298dad190d00a60d28c4e804f3c2464c401b918e014c37580df1fee037400d80530dd6037c13288cb004e07b40148bfb1f12222c0aa81b92c5d037600d80530dd609944658027025207b40148bfb18260d0c64b88f301ba313c62f8613185211441b48a0b1e8e05945f0947119061ce44628a1f066d0996013801b189e014c3758933126e24b46488c29192e07b460988f30806232c79e80dd2d6a00a43098bfb08a20d0c1b48a0b02ca51c464187391022492a131c39b178907b600d80df1412361a00dc0df00a61bac7fb80df066232b402986eb004e006c0aa81ed04c601f42329023093107b602986eb02aa07442348f8903721fa200dc0df0662014c375801b01ba009c659885d124e408c0f6958908de0be445a8609153107b64138b47115d006e02986eb123a006a0dcc0530dd656240ec8155004e52fc25d84b906520b3c16382d3094a0eecab58ce3014603640dc41d18026566200dca09159a312c009800f00361e64b0740df80a61bac0e881ed089a09dc6488863124e037c06e8bb51675037e22680530dd607b40e882771922218c493844f004e313c79e86130252325c30080791916037c232826518520b4415f824f17c253ac3ea8243073209ac173833b17f60f7411089d915a50f7602f8feb006e4cfc1ee8ad285cf4ad4bb342bf83a2113413b8c9103da218c029860104ca0b4464181291dca016c6458c9711de009c6278f3d0c26232c3a0807901be0cac45a88b30f1e1f2c7e882d705b206942a0920f06762fea13bc8cb004e07446278c5f0c26322c15f8c97100223bc427874105ce304c1a1827685cf07440f6844d00a61bac173843318510b9e0e88c8b057e325c400884f099207440138c4f191607b415f8c9718be0b9c19d8bfb068a0d1c40088ef07be2c0c5648f070ace332a1efc02703da21d415f81d11916313c64b83d718be23bc03c8ba316ee2cd41ef444d9196074402989331922322c427892d192e200449b8c29089a13262ed8be0889b074459a8027189e322c0f68053126632444968c9718be0b9c19d8bfb0686304c1a28347109e23bc40085b316ee1a442268b0116062ab455c8ac91e0e0fa414284c9190608ac2a0842b04c9150601393772f1d)))) (q (q (q (ReplayFast.packedGroup 6 0x2be21f7ca0114e22ea45bf8b3d0ffa20444098c9b0c6a431c488897707f63d340214331955a321c29780531276242c3fe940a85fb314c5388aad0e721e5407c8d4318e2084c30a8be5021a447c5e442f7957237d45068330855f1fcc3fa82a5053a2c24675876b2c4a140c27d8061154a032c22442978f3a090c1c9833b17522dfc47f8c61160228346f48296854f449c030429784864efa136ca491be24b8a130c2130f52204490c42518f82321c10992da83f728047a68c5283cb103c1d38e3f1d690716312867d249238320d6c6b90389057e67e8c4e823331946378c7b0d66314208bd26d0e8e207a07ad207067e207c3a48a3a81bb2e9474e40a3ad863262041c061165e3d9201ecc4f19fa15dc317403b807a1a1401c803b078a37dc09284390a161e3c21c83c504e2079425f403b807210e40fd803d0ce219ec34283c5009200ec194832300c2125c0628125022e4c0404188cd125e11a425c403b80720f146fb9343043a0f140248281007210e401e812504c2094201cc03d0d0a19c433d868101460f14024803b015612ac7cd81bb00721e3c3e580f511a20a5c6488c4f18da325c6418c5f102233f436b912d1f21020e27880130a46160a01dc3c505ee028c02483c5010606ec09680c5007a1a1406e850f023215a40fd83c5065e1f2ca20803b26860064af14119810606ec01e86710cf61a04342801b02be0cbc3e5811882bf327cab38c9f11a20a5c6488c4f18da320c40883091b7a3e4206ec083037600f433d86850ce21a0406e801b035a04641978c9f052e15ac4688fbb189e31b40af8c5e835b1e3c3e5829711a2313c6368c5f19fa057e36b8d76823306b406b40dd8d0a5e12041c03d0ce219ec3408685078a0124041854b0a8e12ac06e832f2f0a24d47a180d68107055401e81fb02be020c03d811883f7028c1e280cf03b63e6a0afc3c505ee01dc01e81198ce219ec340868502be035c19780dd84da327c06e40d7878a01242a68280810700f4338867b0d021a141e280490232031400784ab01060c8c06b815f8f9603d413640d782e20a0498180d70c0a22c42d7855e81af035c1364119807a1a1408c815f003603d4a7781ad814601241e2812d064609841b5934282bf00f4338867b0d021a142238049078a0a9c01e86710cf61a04342803b091a09b201dc3c500922b7401d8060823301241e282a7007a19c433d86810d0a04942558083023209b43e5803a82331a0433881710cf61a1402480f50076035e15786a680770f14024832f0c0a51042af84f1007500f605183c5009204cc702811905c202ac06980c50376075406b81ad02be0a9c0fd803d07de0d4c07a82fc87df0fbc17ed34b0ac218342d58add00c100f60518049078a04cc06281ad05c207540af82a703f6035c0dd80d30156381401e84d30d4e0bf41f7c7cd088d0bf605182e100920f1409980c51c0a046406980d7035a057c0ea82a703f600f426986a7265e004c191850f037602ac9a5820b05021234113836b010e4c0c17e806107de16b430287f704da5544af888c72082318c62986132d0a305a0fdc65f0a4a55220afc1ad0146532c0d6811902be07ec19494a900c107ee05180491c0a0f1409980d306a603d4062811905024d0c0fd803b044e148ca8a806082bf01ec05182e103aa0f1402485450f9a3e8c0af84b3295a38922a2c0d701460b840dd8049078a04cc06280d301563814223854515d209b22a2c3c500920cbc2ff82812686158c0fd8523007509b614b8c9f04d9111e3c787c50f960a5c136c8d1189e31b462f8cfd06121b5c93041ad81ae028c02483c50266034c70281ad2072175c2e6878f0f8a1f2c3e680f50aba135c4688c91189e31b464b8c8319fa23c4b1d41ad81460b840ea8049078a04cc0628e0502e20a9cb838049078a028c17081d5054e381408c81ad04d90a9e10e94f9002109b602483c5014604cc06280d304da1f143e587cd144d09b62469380835b05c400c88cb1192556c10595152f2d05c6381801b0e09035e0d680a300920f1409980c501a6046408b930105c2075429180130646149406b8467010e05c446640d781460b8402483c5026603140698119022e4c040ea852300260c8c292843901ae24bc49e88cc835b01241e280a3026603140698119022e4c0421c8e05035a575c03041ad89e215842ae87cb0bee171c4884119878a033c0ed8fe481ef32446738c8a8147028c07b87cd04d9028ea8680f70f9a03d43e587c50f1e046407083c50092028c9a881bb03c23ddc14b88d118da317c67e86d71dae4b4207ac01b2ab5028e07b87cd0f8a1f2c08c83c5009201e407a81d51fca02ac06780a30a1e15142a4852d09a600640d641e5925e55620d6c1b30b0e017c0da807700f2029c3c7872f2d3a16c43fe81ad2ab20a5c4208cc9054e1fec426844706120792223ca6d14e235145808b1b169e4bf20d6c439096a09c4aa940a38366161c3e687cb0f8a1e3c07081ad014613c42ae85df0c0615520d6c1b30b0e06d43e687c50f961e3c07081ad088e15742ef8555a8125a7414b88d10aa90c262bb83090c5d15566278c6d18be4b4476793ee888f045c07084472d3a5d441fd84230aa907960f28c4e8aef18543098c54852f31e463b8f0918e506b6301872e822f087421c955281ef04641e28049022e01e407b81d5091a) (ReplayFast.packedGroup 6 0x24e449e85b90056012474080791cd218e2015c52d18a619e43e685b117fe3c8449e8c2d127232544648c63125231f45e481e500560c822dcc5b10185079663e81c918c603a41c8833b16fe2cf463890410c3609dc76c8a7b150637d435c8db3142625c454f91f9253207942dc452d87ba189407c8625119215243e685b117fe24a463e8c7120821acc2968c2d127a3e8c3fb45b18f9a0f0416488c9182e318c2d88fa311da2f2433c867f0a9203e41b4904120b6321c39c82ec8b6324e42d88c530cf21bec6d582f08b6324ec46486250b62184e1a990408b632324631893b18fa184c312893d0592305c07c8c710d6616c431280f920b6232463186130f9a01243428d5f190e0d0c39c8f491e66135c919452d8c4a11e407c8c711192318c3e68bff125231f435989551f4624e419d83910a5a03843288a7b150637d432f8a13153e323c1c3871508fa2482296c68500921f34ace8f93002e500403c852d0c1925566388c7d0d662ffc31287f6925324ec33f8f20835f0fdc1f881af08e924865d48b7f072235c43178db30676019c75a8c8704061f0c271491fa3a21c440a585b514b524765058a7b2cee43fa372caab1ae21b92235c46d08d6003a48dc5ef1e21245e33a94d70c7a44640658070922b18e431e84fd22923fa2484cc2d17ca3d1c60b48f79bea29c42928051061259fa46fcdbd256122ce15283f691631adc8e78f909157252cbe948a78e8642ba451c46908ce003a44ec76b0ed208b42818060913723fc64d4897a5621af4739487b836a4d42437c46307e10bfea2b82ff1093118c007483780e62354784882787462f0a039d18911a901c60388072876b23440d583b480eb0ee481694bf2f2501ce03a8073001d207e026827e90134fac5e444f983c21a0417042818f9219f402684f905011fde2a48c63177a12723f8cc4f0d7a31b23f4c7330e62182434642c7858e0cca3eec6390c7a13f406a80608fa71b84a9247b98c2a505a3d8cc2d0036307a3d2ca3315f51dee1dd843909711de61e28da28ebf27a44ad81491da11d763e28dc48e9b17bc35b8c608e7f186c454473d877a2524476472b90f21242390cd6f28151c1660f913f17ad1c0646485248df7231c31e80d50e0a033416486fb0e0252b4110836d077a1c8446f890c8e4320c47e5470580c21c2448846fb89e618e22a6c07b08e9131e537862e8593131c494893b05921c142a686fa8e3f29c473e454d81f2232463190410a4a31f46298c710a9a2f22387c7670c851c262d786388e0b131c6e8842f11be0b9c2d7870391ba18e2364c6390c7a16bc43642c9885e243c21783c306de033c8f880f9018a1b241b681fd059224f4494870300ee0aa4667870100c201e449c857f1d851c0e0b38e0f08ea0fca380c07500e601c403746c9885e1b2237fc04927891bee494893d18591bae06a863c8d93527c9a246ad90223e42352c42113011a2e777862c8cbf23d48d7465d841a42e451d465b8d6618546bc464d84565aaa31ac32f0f963dba007c06f001e58ba072c33d0c36052407280ad23ea26245024631867a529a30bcf2b0f1513be27794bc8bef1f1c2e6425d971a22fc12e45e38f9235fa0e8c24307260cec0748a511d264efa012c67f004901be46394ee804b1f1c3ae4013a6f60b6497c400f91aa003c6578b92801f23443c7838f00260044007802500de32b43d081d11afa298a2edd38f0d31173633e80491f460f2c740807900ee4d2c455944109f313e414145cb8b561cca2dfd46b206d16de06a93288b63318c2d4cbc9185a41b460b4599a69640e4396438d919219fc3e08609128a0e34253807b077a4ccca7585d90ac50d4605580d30c5e314a155c56f10b21f8a0bbc9490cfe3f6208bc9470cfa0f244648e5911da4ba46318c410f1e1eec5f285191b2a321a07ac11f055502565cb801b1751000e6c68d7111e2185495988ff0c5a0b0c0bb859f12fe259402b89a514862b442cc8003017e0d4407a81171475000e00180950e9916666b886150c5a167c4788a3909ce136c40f80f5017e02540498a3b0fba4bba07acd710c5a167c88580f512b11636478800301264bbc8f185bf0ae9161e2d7843a8b075adcad94577836a04d22b5c6750c79157660b83430ab915a614583e085a7186c169455da47e31f46168c9b18c62f2460b8b63164115568148c9a8a9b1acc76c4549a1fa006c292454787ee0fc40d7929a8a8b113c1f8923e8a4b14942bb8c428a4b15dc7b9451798561af460d415182a25852259c33b07fa12ca285c2430a2e21543c544f18dd217f439644d3985a2ffc9cf8c9a8967438c71a44ab869a321c2558c990f5658ca255c33b19362804255839108263e9a255c2fd0cfa321c2978ab9185a12ac64a92e91c16385c464851918c512ae64d82fd0cfa321c5568811092f18e426b940a891b19f4699444998e2518491d42fd990e0bf4bc4444790264e9217ec52f00a6314c53882fd18fa0fbc31686b306610fbe6298615066303e463842fd866214bc02982fd190d0cc6297805318a6321c5388aad17522dfc59e8c951f320fbc63e833119365d6440887570ebe22fc39f873d042a338431843ef955a314c5268a7117522dfc59e85ef0a860fbc8748d431026205445f927115f218c21f7ca71155a2ea45bf8b3d0426083410a83ef0eae22fc938863120a2)) (q (ReplayFast.packedGroup 6 0x1ff4b00853b224e56ba3adc303003656dcafc82ef185a0b24386893b01f2014431c863d09ae547c055815b22921df43ad81e5919207923adcbff117a22e441d8c8918fe2f7410987a90eb60e94861483b97fe22f45f28c95190e0e943ff82130f52430ca43477d8a062cbcaa6470d81f20024487867d29321c34573475394fa1c623a6d00f0e9a3232181c8c7191e23d4638424f8606093a130c3a5198e104c1308b0087072f2461683831b7a38ba32dcc7d18a631c432d8bc88e9b23d4637470591e21d32380c86710d2003a32dc33b0cb514b62968c528c8f43e4bfb8be88adf15bca4944c18a321304713405180a224e448588390876243a028c8c700a1096e22885fa80a301443e38c410c8e1c04164825b107624e44648e192082318c60b834314a51c063a98c868c8f096c41d80510f921d4c38288c920825234484425b90761c043be883b00a21f1c3e4804f0f1e1d4c49c8e15150e19f4464825b252e186c3828c6718662f5c5f8864707263652543ce150efa20ec02887c70f921e3c3a98939150e232412dcc1d18b230c45ea8c071e8e096ca558bee950f230c45f861b18662f5c4358bba9503318c30d8c7094df554452e8a3a8e0b2324382425b941e34744b68a0b15561ce412194530426096c29a913a8e0b20ec02887c70f921d4c3be941d0e0a30dc6188c0318662a1c30d88f90e7245aa382c77d00a21f243a989390e0a2f6c6068c591846146453797c88e0b1df402887c90e0a301c5f78c1d110a2f52537d3a12aa11c163a980510f9220ec3be87050a321ce4a298bd7179a2f2c30d88f9024d1c1655b8db314de186c5f88705181129be55e8a351c4d294e39c85191e664e8452e490997fe321c60b8c2d17ca416c318483b9272546c07c406b94f609da028c0511c9636bc49c890f1e6a10f4a55932d10461d4c463806b0c7a19e433e84a480d75074aa888c72bf223240358525118a284c4844051918e00ac725882312724cb446395f9295650743a9883b121e3cd45379551119201ac29289f1146a2a044c490412cfe01442968a529503392c4118939265a231cafc94ab283a1d4c41d890f1e6a29bcaa888c900d614944628a131b5e10f491f852894df18f433c864111ca19f4026930f0032372a054c0a900e1298e23484ba94c3305c19e8bfe94bb52cc60788f918d110ce2198c5294b7231c0614a53982e00ac6438c5320b60d0cb7a4a5183c2252c25f497d8f7a25f2525c32708ce12f22c7c58f066528be0f086810e6d289e36b8ed894130efcb7949439286244a4c4c93b13d920fe36b8efc81071f0441f8083088226224ecd041220127369bd8441165e4be224cc317093126f60648070907f20fcb6945438dea150a4cac91b03921a4c38c4989878653124b3c82120e9218625c84bf05f20cca3bad4991f85150e37b800e816702cc4f845158cea25147904109960a2a8c5e48c41192a17bc1ca8bc9149a28345008c1708120cf45ba834d17522dfc59e8d4906be47d4055864109ae150c29c81090a22145438c864713a214a40f99526854f326c63e8c710aaa3e4475d9272823b305c19e874b0fb221845f2811d0ffa1dd491b8c9b08123ba45808a010c7a02ac068971706bd04763b48503054e326c31e811d1f850a9e4b38bc90c7a034406382a692cf305c204876b040621845f28f2122da310419e834d07560d74501896d020625144a48c951bda30b2430c86112ab1da43b5850309f608a410f80611de601c2430cc17067a1d2c3ec87fd0eea48dc64d84091dd22c04500863d015603441af839517911f863b4876b1e322c2498485d50fe90a5e2f7829683d730b420987fd104248dc64a8cc5160e25c40f5844f1f0e060c13c42d385a631c23eec6790fc2305c5db87dc90bf217c430800e81071f0404147f78fee2ffa490d1cf11fd241e3c888552e4e21fa36ec74b10ea127c5f285bb0f523c92352ca2d160250ec9cd86a48a9b01e42a644ab96020bf625582fc8bf70d0c8b5903e8b7306dc007454fa5b636dc0dc44638c9e194c36b8b52855f45241f941b9862e1ea412c41338cfa0f0c069813282e7314c33e893127aa31f464a88c922da318c629867d188214643cd84790bde2ea459e846315b205cc7a786cd0d960abc6478639269a18f426b8bff018e034429c8a4b14922aac6a282a7190e20440c781b8854f18e488c8503246e0a9c55244638cfa14643cd85ef149a14e4190c4d70c710abe38390290c725adc1908c8682e70f240808c4116022b6454f84790bde21d45bf8f4f191e0abc4648c6324e63a6438d8c710daa1b7c36e81bb02e6321c3e181f517fe3b4c60b94bd084a17ec416965482e71e6c39c8811120e334c0b9854e855f314c464804f18822b647a78c8f0cfa0f245808a9f0bde21d43838c6324e63a6438d8c710daa06ec09b8ec101a22ffcab18ed32afa4d4491b82af00ee118c5a545b1a55e30b21eccc2d062e07243838c712082416c38a8a9d154e28e44b891e316160f645a041e5992a31f40158c4103ca113662980f9089a14b63598c7083cb00ac0f243218e72146426b8539149629245558df11d4a4b8463841e58cfa318c6208519192a1e6c63e85ef0c72135c29c8a491a8a37c471692e1191e31c4004863d11b6034466796e50b4e2a2c29d402b8f9a16c45ff89290a5a314c46486791e42) (ReplayFast.packedGroup 6 0x226a065c011105a48dc415882910421ff406593390ece5bacbc882f31192518429296e9297e58c40ac89492082046464d88ff160241646314159897e0be425c40cb85e620a441095e6802348dc00880cb02b20d4cb7580d50ece4ae431e415980363264065801b1042325446888d50f1e1ecc1c797fc827f1b1c7174109982e314c5e48be517fe0eac05d92a6819720843f3801b1042325400d92370196042400d8b5b0cfa3262065c0cb0036042607c8c988197006c41488210022032c3fe8c99119245b400d8c17193631f46318c4117fe1e6c77481091601004609f92372d821b9c00886ab0b12056403845c5a0a626f41b7413f81b6006c466401181b620b400d9237105620a441096c10dce1bf409f87ef0d560044436818302fe19a44a685c50d621cbc11290988e5f0804b0f824f298e2112358c21f2d4d1716334894d2c6219b4397833921320f147f2425f8df2235206dc82d01b6005448b80f881b748dc06d80f901aa15aa06dd23701f259142b580cb0036036c33a8583023b04745ff40cb905a48dc0ad825f0d6203e42e296450ad6245c06592e511651ac612f801b01451966a7688d48b8b405c91b815b0d5e494c3f783f92a7e06dc31e865902e1128e74a8bfc84bf48dc0ad882d04be1fbc358923702b620ac99e8e0f0b8a128c007425f84be5d024ccc4f500e10be617c94ce91cf230428c861514f62adc32983810f1115de28c861b0e82197caa044c98e621cdc37a8338891b2134a1041ed91920f240f08fb70aee49a20d3cc9311e207b2099c0d30786013c264813311924a5c28191f12a220dc2099c133078619f476081a7091a4a8c07f48bb8a7622ea093c61b024d22ee5a1930f0fe507b60f68c6a90770cec39c83930f2e42d2403c24307261e5c8db47dd8846377c5e094cf097d0b8e4fc82e28e070e643814365a4b60d92188c3a5213a27fc18847878676084c87a472788ca12e2381c41306763b2236fc8f114da29c45198b010d321a7495985910296105488746479b920d72307d3e51c4517de51e8a4313ce262c4ac80571a7e1b6c31190b0895718e431e951f09fa21b204ac01b01f231044648c63012a013c25284c90cfa5b140699262812b079400d8c9b191e0bcc2be8c8718fa02543ca96972835025600d8c8701f2213410587c9011a12ac332867d0cf2318c620804d0f2a2f24616860f07822b741e081c90036323c42c885b03ca27cc64d8b7f167a1a4404a8c872aa203e407485f71e4e39349c586cb0d9a0fec20a8c17130252b4afb8cbf02724ea436f84591331183e07c884d0416023400d81e5095619e43328c63188230b433e8bc919362cf434880950a320c0c5ff88bb072a104c58088e7140228346fa845923ea3882255c1e5003603e4426820b011a094c64395ff0d220c0c255838f07960f0464d8bff012a323c5bf89f311762f24616885b10b22c1c0e4833b082625c441d8ffd0922085422c8f5f063512ae0f2801b01f22134105808d193612ac07c831d0036321c4648c632aa21a4404a8c8f179230b42fb8e4d07f618e431e951f295a59bc0668a7d10d917de1cd80e9191e216442d8b3d06062c045838a0d1bea25c43ee833718822744686838923ee187c78d44ab803623240f280f9109a082c0468c9b06062ffc30785f7188212ac45d460f8036323c07c884d04160234323801b17fe321c0f28c9b1192094caff86910606216c42c8807012a2dfc47388bb179230b422c8b0703920cec209806912e220ec4fd8491042a0c6a2bec20b0f9203e433a894511da03e41e583c10e0502363e483c725d2251c1978679050201ec046420b81f20794420820b0f9a00b400d81e52b6631f42be90fa841703e410583cb0782183c381c56b2f4e56ca307c1e50036082c1e08bff078e03e446489510c1e19e4790420b81f21c9c0f2820b00362324307867911da254431c863d09fa547c279886d014a4524038832900921aa610d82828c1f006c0f28c6318fa15f6ae48335991e1c0c64a420b83ca03e43938a53295a0cd4476867d0cf2082a19aca530036079407c87270f0e2542105c04d1082082c1138a872e021904b75807100c215f419a90130c1e598cb2386a8950f18dc1b74787a95a23741b78075019a364c038472794a603e433a856b2b6623b4b73951f014a1c9cb3794ad0f0e29f627b80708e4f03e446495b32a3e029c0f2801b18c6135c2b586752b92452453e86a70e4e3e4c6478c95190e3104427942094fb14ec79c85c900925aea529c3fb0036079407c86250d220c0c49c88c92b9255446318c8712022c045818aad15722b6c5648c8f192a402c716940b120e3f3a49cc1e50036326a473cc2d17fe326c63e841305a122ee6168bff13e6331241dccc5082643e476341e583ca03e23becc2d18fa2f9483d8c408eb732547cc8c8700a654b2006cc8f17fe3254643800d17c91c3602e8f5b2e491c0e7628c40880b062416a836b088507960f28e8f080a5b9c46e863c880b07943818e8e83cb0bbc0f2801b185907960f2801b191d07960f2805103d9079638682c900362ffc20286390c7a547c0ad91490efa321c0f28be52bfe53fa0f2c93b00a20792202c8dd0e190c0e45d8303003656dcafc8051059203e4312870d127633443ad86650cfa239c33c8c8f192a38348408c410daa3b143538d11080a))) (q (q (ReplayFast.packedGroup 6 0x242a306c93b1b49182e36b86bd1ca61ab22f9c8c10f020e2202cc0591989171e30485cc8b1b516c2e3858d125a232c603801b1812186c70a8c111b6230343c88467181e1ffc39d85650be62ec40f0877b0c1a2f9c191860a8c1b15940f0877b097a2f9c1e2860b8f0e2f322c6c5c70a86231c609858d181e3854608884f1b6230343ff85f31762182c34086771806508c602460b83c224b439845f3981a1e4477d45c7918e304c60085c71a1230422e3cc131c322f9ca7685c68b9b1f2c7a145c7925a36146ab8c0c8acb163c2b285318a6229722c7cc152b62006c5a74565982e159497c458d9196301a2b2c829181a5fac6098565104632da2b4d245121e242c0c48cce8acb0e7497a8c008aa73c9490e94b08aa313b47d285f280cb1854478869d0d3216340a580650ae9153621d89128a8b34e421b8a08800735c400192b08a63006cafc4517868202d41b044c1a46e2272259cee9239a4a3a24ac6631ad90fd61fa87eb10a6214474844758686257c4ad898f2a4a15a2231c5310c590fb639c84c0810b021436f43c99cb21732184c62506110bde1cd82f6876b0cec5ca42f9918248d2167c739120d0afe00f855281eb006c07a41798e7205e2155c8cf07690a5e1d282ce848b0e44259418f8e820aaa0b3c7911ae503363c8818e80e30334038415782ae01c20aec15d00e1031e0638070818b0314038416382c601c2052c0a500e1023e0478070802f005c0b34015802a059a07fc01501fd076e28b8c1e82ff1acc87640c9905201fc64b88210c1501fe008923702d220a441087fd0192042408e88c900fe231c64d94610f8605fc4988bff0396080c3b784d718e2314c61686bd092a33120e5d461032331c46298c2d0d7a0cec1c8860e82ff05fc0bb8bff18a631c46318bc9185a0cec15f417f98a614946388c630d7a2ffc6208bc9093a14645368df11c8101fe0bf88c7023251848208951192a326c47f8b01160a37d455182f918fa3a6403f417f82321d2c23c88c728c2326c47f8c6318a6410463e8b0515462c046fa8a7102321494741864f0ca205fc0ed84c31dde42cc0c884ed0396273c521417fa8c204642928c9b11fe314c8208b0103b629c47948244823b232408486250f8648dc4148821023a19f406883cb118e3644476895102e6326a08ec1090f860324416923702fe19d448b863d0d92231c0c488b3023905fe4638c7d105200444638c9b20821ff46388f91160237d46318a811b1505460c3817f116504264148011118e518406487fd0212054464d916d052d054608481eb118e20a400880c9246e20ac41087fd02a2118ca308c9b052f2ffc6388be518a61af419d839311fe461c6854151918e20a441081eb08f2004406487fd02a104260f58479118e20a400880c910421ff423a810902a3040c0a841db960a2a8c38a8c7c82a30a5c64d410983b6054423a83ed089e07ac46380c9246e20a43fe894903be0424416882b104252747c384bb21460ccc93b82f52c4a1fea0edc15107da113c0f588c7019220b491b882b105220843fe8109293a163c7bc8f4a8213042464d4151904211d4027844f03d6231c064882d246e20ac0ed83c902a215142a684b9031247a4ab1454d9292558a2a2c3c9293a236c430415183d60f2491b81db08ea013c1f6844f118e0324416882b104224c44649563293a054425a8f9f06660bd48dc4475819207ac22787c108ea231c2a2867f2ac515163e0844f03d6231c06484752ac6252423b4475a46e20aca4e8f8707e6428c0ab899887db45b40f588c7019248dc415882108c6558c410882b246e07ac2318479118e032400888290ffa0fb2231c9490cea077c8de43ed99360f5c14bd461192a2ffc5f28c410aaa0a5c63e41eb905200444639461019220b441087fd07da224c0d48723192a48fc5ff8c9b17ca30b41d28cc503d62c0c56d89170ef906a6a308c9508c606a21f6c821118e20a406480110ffa45b464a83ed08c7326ca308b7f167a2ea45ff8c7117ca30b42198c530d7a1e7419d8e2b08b24b1422b9417016a215486543ed904220a406488c722da325400894610353326c5ff8c7117ca30b462986bd1a5a0b3a0a8c18b014e04b2064c8c70191032e5a788fe8193032406582f310561334025933d002220b491b88290ffa23240a881a90a4a0d4c227854507e60a8c4368153001e00dc3b387631f1e19fc2fe856486a7518464d8c53185a31c45f28bc918c603a41218b630d7a0e2c8c388fe85ff1e7479241a981aa19d4387803682a3032441580cb099a20a499e82ff1192326c0089461105a48dc3fe815107e60fc443681570fde16dc01b8071023214943b388ff18c613545808c7d0a1e37d423141518196032441584cd267a0bfc464882105e6012c00892370a9a171c1a982a30fde0fb423a81b3035205440388551006e4cfc06a88e511c614949a58f8e8aa320a40089041246e1d9c26a850f0a5645b408c818b1b2e318a1a9c0c90a9a20ac06584cd267a232441082f300960044416923707ee151c43687fb0b6e00dc1b794510a4a1d8c472860d1f1d0bfe15282251f0e57340d742f98a4a41046c58c628193032c179882b099a4cf4414801128c220b491b88210ffa15441de8f6b2f224fec1b7876702b202ac064886d129201c41fb83f302321fbc17f88c909aa410429188f71602) (ReplayFast.packedGroup 6 0x1441818c8f22da5fcc32492be805b0cec4e2400d992a323c0068b01155a00b45ff817b024631040158be5237e321c3e0892903c905ee464817b0a9200b45ff8c8f001a2c041818d5882f704540168bff1936323c64a8801001a2c0455683030cea048c620817b185a104c19d8391251602ac2b5417b82ee25245f282511e41048e4648c63001a2c0455c8c8f1c5a325208ac313005a2ffc0068afb191e0c0c08a8be5024623248b68c8704160cec39d8a811389048e6298c7d191e325464d8801005a2ffc18188c918c61d044c94115805a2ffc6478c95001a2c04556830304a646fc643916d1192569a06fcc951d0a30b2016c00d16062b245808ab9155a2cf45bf8c8f192a29f418188c918c61d04716931d18822f94015836919365724643820b1a4a0fa496d879118e211242b882b503e20d1c06f400d991e325453e830309ce314c08a8675066a321c39d81231936210400688c90f220b2c5f2817b1d361cf455b802d15562a049ba964104063dacbf542cb89ce314c08a8675001a1bac46483350afa2a04165894902ee01d4840805f0daa16aa165c4e718a6045433a800d0dd6048c64d8c8f192a5aa47df8bb707f60184ad9863d295a13dc038417b8246326c6168c95066a323c7df84150606321c3ff88ff02f61cec08a870709ce2ea459e8b7f14fa2f9424f87a915b22b5c5568ac526ea5a1c692820712fe44d42b8869512b20d1c4e8400d866a048c42084e718a6045433a8bff1936325464782cb185a2524790802d0f1e0cec643873b14fa0c0c4648c631502003445487cd1881048e19a84e718a6045421a893b0b0e56cc8068122886b04542738c53127656cc48783df0b5e0bc219ac115066a11cc2738c53022a19d419a893b17fe3c843e188e10b0e3f2a19ac4e718a6045433a8c8f192a0c0c64d833517fe0b2c61689491e42160c3e18f8311922a0219ac4e718a6150408a867505e6535c3858435045a557208ac4e718a6079408a916d0627323c64a8c9b10020cd208ac5951792323c64a84e703ca326c4008c7d18a62ea459e8a7d0606321c3568f2718e21b34365820b17ca1ea408a8c410cf218e426b8f3b15522aac5618ad71a4a34a418996bf10fe159c4c380570bce27bc52f8573000a34fc1eb93d2822b1ea440081151cde2b6456b8aad237e2ffc1de93a88b2b32540f28c9b191e20042ca8335866a31f22cac4e718a645b42ca84e718a6323c64a81e51936200418e8bff1dd255f22cac4e703ca326c63e8c53192a16548b68c8704161ab46384595991e32544008335866a43ea0f2cc8f192a29f40f287410b2a2f9401588c91882318c54090410f363c3a2cac1e511922a04129860c822b30b43da85b1022a2b7a273cc8f0c4a139c3ad893908663254306802b18821e6c2ca460d991e3254181860d17c924e663e8c9526ce326a3adc4e718fa323c64a9367127118367c1964105925faa2cac8c913b1139e3128a871272326c63884330c1a2a4427388e10f863f2a273c60d0c4a323c64a8a7d0606321c2738bff0b2a0cec3ad459594fa325430684e706061f347c144e7991e0c0c16484e718821f34a4144e785925fac39d8ba9167a2dfc6da84e715522ac4561896f1a5244a43168289051a16542b886bf21792a4631284330c1a31c46478c9514fa0c0c54b8c411192318c54888e108e629843a0879b0e7d2a5e494802b17fe0b247e54a9198c6323c6438c950ffe29f454b460d991e325453e83030c1a23246318e13190e1ffc5488a968c1b323c64a8a7d0f1e384c64387ff1192318c30687cd152f508c620460d991e321c39d8c950ffe0c0c5f287870c1a2ffa54ac73d17fd2a4639d81770cfe2f9439e87a90f0e2ffa543cc8f192a20043128303066223fa2d1c50f0cad0ec68ba93f914f504561d880410f6a07242f789b11ab604548c990cc89b344f463141a389b2168a073c0e7034529f671e88c72bfd0cc635e833091a732744694a6388123d3252ecd3b0ae91aae5298e0f0d561abc2e9800e94a7058468b495d8832359490b42e590fe222415c82e512b91ec636b87b0944f0304000980893ff1b84371898e93f31b1c6bc49f38a3240aa4e7d721159e160441280f48883273c59780d508824ca24e7c9f3139e36724f9c641139f140cb9245b79ba216dc5974261993630b46438c9504c22f924ccd4611936321c0298c710e721af49ad494d90ae50c22d5c0610e5a16ac31c493f8c364d5a489c8112715241e5dd80bb188923de121825a80e7251433a88ec807323f44f988fd007201ca284c61b0dc6039c32840038d7a000a01cc0390a1123969b48902805b00b4ad9403991fa27cc47e803900e7231c7724039953223443c9947f11fa235403980392cb5233e4a5832f0c1250d2459c6c31f8d21ce2ab88650c121f5445745d78c0221ca284ccaf0a1117462eb85d10d4d224e30d86b723de193a439c9352d3521864578fed10e5214677288c713e52116a3f88d0907f1a0498f43099ae20c223f3c543124d1e0e0ec8a628f03215443b8783233d025e04b91a48efb24fc9d0477b8cee18ea3bcc1e112961de23b1c4132565123e22c81bf091d1cbe30d8a268e471d64022870f9d7e2aca36fcd0b11823a6a358c6b3107d19a63e08dc48cc719f49ea460f8d6e1b5c76b92e287130cdc1c44587927619d431c890f0b0e)) (q (ReplayFast.packedGroup 6 0x6ec09b812f11d2029caee876a837b326c4a48c2d17fe104c53081bd0ea1072e35e8c5309f6031c31e41bd840648fc51041a9804a321c09d88db214505ae09d89490012129209dc0091882009464380810cea2324631851910ea00340848b3f19362f943da804f0e0e2ea459e8b7f0486048c5e4813317fe3c8419d858328c231c454084830e861d140958c2d2dd20c5c156844f08b2115c09d850b0f1632fc426895b0fe61fd481a808f053a1344675413b88260e4c55b8abf1b1a284c4b88e2305f2124436189cb039904ae33a81ec8247318c09188bf118621aa040c8c90a920024620808117922f943da812398c603a428c82431c82375c54188c114261362040c875001a00946438b3f0012013c34188c903da314c64d80f918e21af4a308c4118c614642a48be50f6a2ea459e8b7f185a02041e181230256282c6b88d8d06a25384481412b91820e6412182f91a16116422b898f13fe215430b4123a8a63a2c55b408197ca30b41cc887518a6326c07c8c710d7a51842a48c6317522cf45bf8bff035238ac7118817103202f45808983141a0be4b9b402590ea00343ec800918822f943da804f0e0e2cf45bf8025193624ec73c92f5121e4cacbf58c2d07f62ffc18b8213074a2c5c50189fd1b66343c4b68cdb142a28ac96b8ded04b22f2434188c9247e318c72d823b047e121c07080ef037604bc4ac89630312271c4f784432f660ac40b582910101009643a800918822f943da8811004a048c4648c5318c60cc478f4123801221d440888fd1192318cad980df89ae1d2c0068c41091a22ea061c4d70e963104151848d1771009647e874b001a310445c8b7528c203e437e95b31192135c29d8c630eae592c554800f1a8a0a8c5dc884d283500263838be517522cf45bf852f0cfe04ac6438009127625244a28c9b185a072c64a800d17fe1f6401280c328c203e42b586eb2b6613f427980612e4201c414e824f04420802061c009128a32540958c871276326c4088949185a2f943cb852f0e0e2cf40618d0f15562c0c56b86dd05f5030e0958009128a24ec4a481cb17fe2f94383852f190e326c64a88110f2e1ce496d8e750eae080c061890107f626ba061cbe5192a30b418b8c9b10221e5c5d48b3d16fe2c0c5838adb12e2037c44486dd10ae165c2f88a6514ce262c4c081bd082e0e642484025862e20443cb87392fd656c4201938b29ca5eec5808b0315f621545568adb142a4b6c73a87571112081c2cb85f114ca299c4f3898b13020a4422a813b07c900265f2812b190e1e5c39c80250f8e3254006800917fe090c9958c9b1022030c1de88c918c6048cbf595b10686098407c8c53086631c422486bd138a2c044828aa907f64e9c96d4261ad8a2f2426c8a0b15561d5c105c4d72b65048e33f83bd1ed62f0421187dd144659841fb886f03c2036498a84f1001d030e01287c7192a04ac643800917fe00349958c9b10222f9433f8243185a5ba41cc81790a9e213410188e308e24cfc1b681890c0633c415280c32d8a4852061cc9b001a32545f28c870f2e1ce407c8c5328c231c406186bd17924d6c57e80c509ae143c25640c398a60e6418b8c9b10221e5c39c8ba916fe518463884330d7a226c9ad941716022c1c27484e1068e2ab44b8921d15e5002601287c7001a04ac33f834d0186072c0048e790416048a0e5cbe5185a0e9464a8c87193609844088413117a2bba061c0250f8e003497a8c950256321c5f28c9b2c52072a012c67f01861cf4498802517fd04ae33f87c1025631d454a80c282571f045f2893b1292251464d8c2d192a003418b879d02121da4334876b09ae03e4629820318e210cc35e8399048609644ee8d710c5900965e4804b17ca04ac1eb81e503961f1c4a28515004a31d4629850f2c5a321a0e5cc9b069a0034abe81090f8231d46e2876b129203e410181ca83cb014473c800c825719fc1a697eb03ca326c028893b0012003463a905b25ea04ac09141e591fa0b2c0f296e885975fac5f2834d05960c4c63a8c872e7658a43fe8c9511321bbca12431398c60e4c121834d14c25fac26c81d1141631046d98c751646321a165c949020509463fa87f90baa162a105c1e5118e00345ff81af02561f0428081090ed106be463905b28c239e42b2412b918e321c5f28c2d001a098449d8ce50ad25fac5408630824710cc48440c382560f7c33f812b024617f430188ed03ca231c0d7800d2dd2030c99e8a53266e003a0d7c67f119204ac09185fd0c0623b40f288c7001a5ba4061933d26664cdc43893490fe64c242b0412b825606ba004c00901f106be3fe81230c0619fc47681e5118e0f34464973d035e45b408480f9108e579c1a982cd05b238a20d7c8411096016c16b82cd05b20dccb7483f10a8e06bc1fb95cd161a01dc0529427002d04ae463867f04a223b2091c67f11da082c39a812b0245094684280c2841719fc476820b2666231c33f8476841719fc81c867f11924d2a0f2c9450cfe1f1c47681e5210a296a0f2c609128a1f1c33f804b024723242cc4091918e02440868945071a030c25340919cb2231c6168ba9167a2dfc0288c7d02462ffc46482f322da318c5f2897d18a603e41cc84cd28c24104bf5923f01224f8a091c8c718fa01441c88413024623ec4b3850104065fcc323817b81f25182091c41318fa) (ReplayFast.packedGroup 6 0x29c61681331cb2232433c810b9792318c62982bd0c2625ca053c0511936012c0408009082645b415e817b1c462c040fd8bc906760fbc048404b8102012c5ff810b0cf205cc61680a700a21f1c64d8413190e1ce45f2879704264e74bba8a0309ae25b468e88071c2e00fc2878560814f05cc6168081021619e46438be50f2e012c5ff8c95062e029a0b9c081021619e40258bff026600340b99455193505ce040804b17fe042c33c8133192a2f94643821310224b6c6878b031dd255da099c7c7128e3c82085c0f9001231f42968c53190e2f940258bff0102042c64d8051192a0e4c099905b2ac60bbc6168be5062e22f4643879717fe084c5d48b3d16fe06741218d3109d2096418889dd13c62aac55187811d5104ce5f28c8700962ffc62980f908660024040810b1936014464a87390f2e084c016833b048618a43c389db04b22adc43c8e9a821731f407c852d18e2314c3cb821317522cf45bf88fd02f60164616812b192a042c72c838f0cb504ae09986ac82172dfc59e8ba90f2e314c63e80f90a5a23f40bd8059185a10cc6388739042639649468bc90cde0eac4fc80bb02163cb46319041068235dc5368a7314ee29c427484e11eae147c6a28df11a1e25b44d992f72159016610983a50826388c02c8647160220741a0833f14020d9499341178c1631c2025c8c9022e30b45f283990486321c39c80810012012c0958a8102e60b24bf5905b04b505ce540904118e20f0c3428c2d0732321c39c8c7d193640a4a3088f72fd605cc6298e8b010b314c6318b3d14f62a7413590df27de4bb438a80e101de02140dd8351026105ce06991f10c7e13f499e412baa1a03e2025cc63022e30b45f283990486321c040800918fa2ea459e8b7f00962f24074813b01f219e40b98c9b0aba04ac64a81cb0c0a17fc99e81eb089e0e2c50889b122f23b7a0f5d71b07e20fcc255829502c2003a0e5c7c701f219e49a585d10ac504ae074839904861e5c18b88110256153c0bc8ad51452084442b855282e7020433c811700a20b24ae086fa82772f246318c2d18fa410454082d30b520b2464d41179192045a099ce031601045e5f28243001231f40408c870e72045c72c800d28aa326c64a81331a8a2f943cb8789275a215c63e87391936396464a8811039605cc6f88c6317522cf409d8377066d072e5ba8b1502f505ce63194192a1a314a09dcc6308f231f45d48b3d16fe336c325851f1be21ce409580fb01de261421f8a25068a27141c288f308bd04ce4088aa915f6502c7c884d718e232d407c411798c60ef4643873917ca1e5c040800918fa2ea459e8bc9073e03a412181170cf24a3464a800d28aa326c408812b1552125a095cd4519b637c40668388822f318c0748c7d077a314c2a480f90a5a375c82093d916e235c451d82ed1a26108cbf5408197ca310408b8bc91192020208bcc4100122f94095867d02662ffc1c9817300a2326cab1813b0e961ebc10982fd1602045c6168413273a39345018c8f1a1e4b9c3fe81cb0e0622e419097748397155408f863d0c72031cba3850682770024095813317fe2f941c9817300a2558c64d833b0cfa321c3dd8663185a104c09d8303037a2d6c42141bd99361dac3b4820309f6140c32385552a3e2d6c0b1822300c104ee0958173190e1eec3318c2d02662ffc5f288c900a2326c6318c411042259c1018b090f46090c28c813b273905ce004812b02662ffc5f283930cfa232463e8c4118c62ea459e8c95001a1ed42f78173185a0c5c1218519014e321c0f581bd0ee2044c26b9041093614e20decbe5185a0c5c3da8203161209643fa89df109a2b642d841a9999e525a0b9c12b0c4a04cc64a800d28aa326c004956307ae06a446d81732aed06a60068009025604cc5ff8be507262324a2a956307ae326c63e8c41192a17bc3da833b0cfa318c79095770212090c28c81a909ae5adc29c826d18e106a631f87710156080c584836102771fd455d8a02825723240808009025623246208009024631f209bcc7d024604ae6208c7d089a3252091c051193621d46298c6317522cf45bf80f918e24b8c0018a7a814f090c1c9821310763cc2012cc7d1bb23252004cbe50012310405387a3004a04cc5e488c9024500960048c4117ca009464a80a70f46014464d804f17fe14543dd8c8704262324631851901022f240958e17185a2adc6d9939c814f029c6298025192a014464d8945001203e463886bd026e2ffc464813b190e1eec790413b98822f943d18c530e72497a09bc8c9004a32544a28c5300a2326c07c8c710d7a10cc0048c4117ca1e8c63181230a322f2484287bb00a63a8c70b40a7801231045f2866b0d062f24040c7a30245009609d88dd10ea00340128c87167e04ec4a480a70102042409b8b092dd24d043fa85d510e20c1c99b825704f104de0128c870ea204ea053c081027600946438137044a1d42040c025190e029c09b80810a82535c116863d02d71dc427d8070826f21d400680250212321a053c875001a0094643810910ea00340128c87167e326c0b581a9014e072c63880f9026e15aa053c875001a00946438b3f02762f944a48c2d062e2ffc1d2816b037a00244648c9b009e029c055813728c238aa09bc0f9023e031a053c0a728c218f407c40a788260e9418b82971c46113c58389710922))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ce74a8115003631b462f861b11e60cf451d8739190636cc204835f01563524101825507ae1fc41108c3d02e601ec43486411b224c2457b8bc5009a2c343fd80dd0ec2074417a827d17c105ce08a8e9518be1024479801b18da186c19e8a3b0e72320c6d98d4904aa0d7c05587f1044230f428c829519221e6c45381f3166a2ddc49b8261142e150c7048bc50c8247d407481d109ae256c8bb89570bca0ad40b9429184c2363447984091dd2240c361829109010a5e8cc8a3a852b09546c68ee90ffa0a5c17787d900720c4446a8933069a0e3c822832f0f7e175c4578865001e11a496c42918b42098450b88f308120cf414a829114750c466c68ee90ffa0a5c17788f30812240c12a801b022a36cc19e87f1066a24cc1c78395178a07847048a4b0a850a5e6c68ee9003604541988321052e322c4078310866b0d7c055924505950c4608a8261142e102419e8451251e376c1468310852f0cc46c68ee90ffa217414b432186620c846c688f30812240c77485a110ea09846d9833d075228ec835840712ba4c5c95a93188663045432c8c28852b23cc3a4880f05290c8600d8321183e186c4658c1c86433634479840912063ba42d082550e0e006c08a8261142e36cc19e83210fe20ea4719906b06be101c1608627226a260c5ae82908643189446582550e0e006c08a83211b1a23cc20489031dd216841308a171b660cf41d48e3320d6101c16091351306186c5b08290864331b430d8c5e85fb21942a1886305fa003a189cb77166a3302188cac5142e23cc5bb8b3518da41240a3814920ce11d4406818e861324cc493830911450bee00d82cb859631b214bca1708a20a5a177c01b022a098450b8db31b1a23cc204833d07ae0bbc17d803918d22dbc5968c7f062224146a486c10d8608544c1829114dd0bee12a89330036045451c8a171b6623cc204833d10ba1fcc2b382ad119601f43f382fb0daa1bd42ab8327071e4c2438e887306be18e41e28549120e28ec34c87390d7a312217dc85d126601f43f38f6114950bbe12a8933022a36cc204834d05f6080c79782ef06230e5c64542fb84aa24cc17d846908ce003c2a183098bae180459c4303899e177217dc25512660becbf4807d124e218c21882fd8ed624cc0ec88950e650bee12a89330dea150c4328557064e1c9425e88af071e1e3c3b8801b022a4c243f9966a85df21743fa8b0905a71efc9a342cb98be186c95a42c98ba64c243b84295942e41243ef829485231a5c85c81f104cd09562048d8d11e6240c7748db305923524101801b05222d5c08a825520750b262048d8d11e6240c00d8115072e40ea148c01b022a0a4474a8c6c855b113c14bd12f251d0a5683383e68523006c148874b022a09846d98d8d11e610241eb8ee9120648246b180390b4240ec3618b67164a2174bf2898317b20a546108935052d0a566d988f308120cf41d482951c650a5e3fe8ecb268d0a5698b865c8523363420483d71dd2204463b8d6318d50456463811482670b04a738222822b0a4409981151b1a102447e8c8700123ba40418811192a1f2428a42918266363420488c718e209e69598c5284db1f241ee88ec8267045400d8c871b663634204833d07ae03e4136863d0c7202ac1af8ee927a6204429d8391192a04cc616426d822a321c6d98d8d1af619f45e4867518fa18947068295001104566d988fd04da09e400d80091192318c07c86750cfa31f45e48291022a0a561ca8d49185e080c1288c2c8523006c07c867d1792102403f811304060e54797427984da10244638d8d1ae223f463880830cea19ac3418c530d7a1272136cdb31b1a23cc20488fd067a231c00487c31e423ba448187fd0ed6080c1b1939d015630b431e8949057909ae031814c84c33a5412bc24f1745094697487c9078e0cbc33e867920c1093e4638ba884471d3c8ec42218a0219cc31f421b8b3e1674482403f80360144004867925d230b463e832b19361f244648c6307922f24074839b185e072460b8bb717fe0ed4227923d229218fc279816304363fac1418239007e393c9df42018f920c740268adc83f70f7400441eda6aa18b20f5c4d50151072e0048be5075a32620bfc5e70db21c420b9d52507c1009e64a8027190e325464c88d111aa1e3c3d9838f17ca51c4b0541098db605fa053c5210b7a170c34c409192ca260c4dd895f098a4a22041d4610aaa240c64d408185aa0624030404b973a01ec984400997ca002463e808100961f040488c95001a45b462980a70ed60424841893d02e6020c16496ff17925fac29688c907b105ce048808100961f040068109014e1da427f916d0eea03e43f04109809602043e08091001a029c3b5876909ea13fc8b68109161203e412841098102012c04887c1014e1da427f876b22da08b407c8109099a58c4b74410980120204025916d18a61f04053876909ea13fc3b5822d00c208944de8c9b02f60af426b84330c5a29c4580890307f659840ce40a780960244084800c81230204025916d0096029c5ff80f9086631c40288c9b02f6002415e8c53010205cc61687c118fa072c34283c31192024463190410686139404241cb8012020402580a717fe05cc07c819d919204ea0b9c05118fa3964464916d1792318c62980f912fa03a463894bf25a2598453d80ab0611029e02880810012) (ReplayFast.packedGroup 6 0x18c31e80ab00124ba46168051193631f41cd88c918c63b7c4d68db3273e2ffc06a8bb7139e52f4492953480c7040c33c867d009a002408583c700c60cbc2f1808d060a0a02031c10b08f2040c3128e0d0cf2310428c867d009a2f2463e800904a62cf45d48c95001a17bc3cd94551936018c5ff8d5f190e204415381150daa27cc92e8a7b14fe1b2c3668aab15b60b9496d41158d4e160403a410b820619f4085806317fd009663e8c7120824b8c76780248217042c028800d11ba4caa085cc7d020619f45e48c2d039219e462086251c1a002459e8ba91936183c638810b192a003461782f7182e2a7c5db94bd0daa0092085cc9b00121f2408186790cfa01341e08add18fa18947068c41179230b40e4860f18e2199404a8c2f182e52f44e78b7d1b4d040e63e800918a6042c33786850056152415e810307062ffc07c813a82070024085802b02f6326c3428bc90cde15246298c7d0206321c08a8bff027e29b42a487390059045600483c700560af40bd8bc90a92318c6298c7d01f21ce4638904104ee0bb453d8c171ae228ec2118d12820b318c62980f9022d040e004810b0056326c081836917fd01a61798bfe80c72f2463e8b3d175218943328679038a38346208115153628a44fe89ab149201a40318c2d03924e7471a8c9b182e014400680250daa13bc82040698a322f241ca8c7d069a00241298b3d16fe2ea41018137185a072476f8e431c7e39141ad82d10922115c22c8069197e27ec4c0831b0bd21e6c082891a826f14645e48395067631f41a6800904a2325400681370bde1e6ca2a85391936135c1af83fb0812305c0a6864122921aaa0a6cc7d18e215549394063829a189433c8e0d00c631020a6cbc9072a03e432d40638c8a2f241ca8009078e0cec63e8b3d175214bc28c8689022a27f4524836106ba0fec09b8947065e023403184b6826f02ac63e8c950bde1e6c72a8538822b1464074839519b637c49df8e4123ee27cc9e397e08207040c085c8c90d12040409b8c40820723f433c866f0d0a042a031c30705010006204833d069a36cc0b980010396040c1af80ab00c638dc8398bc91b22314a031c115069a05cc64c800102061c1c6d98409067a072c1af81db17ca081486297e516fe00840b782611b1a23cc77489030b42259498c8a8f05221b4c05a826a800305cc08a8c99069a00040d9944480030664129817303b600841308a171b1a23cc204833d07ae31f46b18ee912060b042d08965026626ec51d814d00c600040f8847e836705cc08a8c99069a582c0b98db308120cf41af81b3179205bc64a81db04062aac08a8c9903e61bcc62041b382e605bc64a8221190e1efc2048aab03b6080c08a8c991b660cf41af81f3188202ac4a5832f0332094c0108261142e35c40f083c50ef2095413d844f010e4a3c0d981f1056a04c410c86770cda275c6298549272e261a110c33d022a05cc0ed816f192a36cc204835f1556080c64c81f31df231020f9c0ab065e233c3e587fd26862f2405d8c53044219cc6438eab28f906660b98115193236cc6c688f308120d34481960b080d05366c688f30812240c0ed8a17251e376c0f8869700c5027e33b866d2249018e0ed8d8d1dd20b044798409120616841308021130e27bc4c189d512ca26ec50b833d04323934768809f029a018c0cc81f284d7007c3678627052e260a12ac1e10c023fb445a8fef1119076e6d984091e5e0e5c135416f82e604541308a171b6636344798409067a3ba44818fbf1f92168412a862502de1b0c0ed8f2f06c6007c4b28987134a27bc51383af1931076e0b78a171b1a102408a81731f7e23cc7e489031dd2168413086c30042261c4f781db0d2e275c19e8a3b0446094c64c81cb164d05be12a86251b1a23cc204817312063ba42d08fc904c236cc1a6826b04f200840b78253075a040c2038707226905be13582791b1a3ba440888f30812240c7e48fbf142e05ba135c11504d5095608a825504d705cc64c425584aa05cc1358c5282df0a540b7826703b607c494f89ea852b00846c68ee9102223cc20489030b423f247df8261142e0cf44b28987026626ec4eb89ef147608640ed809f052909ae13c80211b1a3ba440888f30812240c2d08fc91f7e098450b8db3067a4e6414f8987136a279c4eb81db04d60d7c1d6821900020a560f892fe84d7363447993990812240c7748a17067a189c05a8a3b029a06641354279881205cc6d9834d2c163cba135d28f1bb609ac15b42559b1a10240b9827883e7477494741db91e6102419e83e304ce0ba48ee41739b1a006c14a817303e62354479840912063ba43fe88fd069a0ea48238c2703b62044611875d1d4230620f9c11502e630a42288d8d052a23f408a817300363ba4648881119060d341eb95cf0ffa285c94782850fea1fe4433930929da33a20b9c115052a3a5400d8c6d04aa24dc50b88f311fa0cf41eb81731196317c30d82fb191628ec39c8c83072a2f140f9844f08ce222c947854310ce0a1415687fb1056470a0f9c38f126e0d340f084bd097254a40f985430fce1ccc39888670d020ce20f9c32307262f820b9c8cb067a045474a801b059636cc6a4801b022a3a546368c5f0c3623cc19e8a3b03e6322c14a8c91166a2ddc1308a39142e363420488a702e6241416088170ebe419c1f187d30d39)) (q (ReplayFast.packedGroup 6 0x25633b8d9101a2535a039c3c523bd018e46a8063073a2e3a031c09500c62e1c0398ba11e122e6c115838f11a21e3c99d407380e602561cb8b8a8107386c8d6407380c62e1c1d18073170501fe1fd8d6680e700ec5c8807f297e23443d58073173608ac504407f80c62e1c01d8b9100ba2344039c063170e1e3c3d58b9b1086488a037c6071296292c2a1873280d31efc6e04063849e42545d1405389c620a43b48f190b4e5c92008c011007f00240514011807e00440048c99004e379cbc3403f80123264019d09517c9009e00480268023002464c80112f0d00ae01586c30d82261a015c90311fe105c40d8986804b19cc6d5400d9b560182004c009004a00cc33f81770f9a00ac6168c9b007e104c0318c5301f2014c1f7817b18e200349598afb032200b41018739190e01fc3b54063801200cc0158c9b00e632548b68c87102200940bb8c2d007e0e441a6867f0c7a56cc05584d70e42134a01fc009006600ac64d802502ee30b43e6867f17fe0f0446488ed05e6318c4a28c870e7232544088791007e1bac0319753044e305cad893eb01062f2466d8e5c80c7018427e95b2807f009400480330f9a19fc5ff83c111da251400687d905e6321c64a87910056326c40887391192318c59e8b7f1752314c07c83ef02f631c404186bd1a8a27149ad88ff019a0d1c1a284e909c22c0c4af8adb14b227fc1678575124100ce004803f00d200fc0128063128a00344a4803300121f0c037817b193603e40c8807f2149018e01f806f193600cc00487c307de314c620802500c627b43358bc918c60bcc07c8bff0a3231c405d8e4119ee4ac2037c02512760144841800c80a701bc012403f8066014c6438c531882009400488c918c6152407c87950e7231c401f87c911b63254006808d193639e49958c1714c2416ca9588a910ee4842046c6bd1022507a01fcc8718821e5401980f91192152463181fb18a60094004803f021a26244cc8c94807f1ce462087950a322f2402680e91c82375cbf88a7a806700940048073001a00cc04a88db011a00fc3b54095804a19d400481fb11da1f0c046cc8700e632544648c63004a0034019867507be326c40880df0c7101ce012867500df00244a2826c80c707ec4764033806600940d78c410066018c3a58f991192318c540806f00e62ffa041caa915f61d64480820307f65602039c0630e7214643a587fd004a19d400480730686305c0f28bb70e12212a039c9c513e22aa451a87591c82080c404406f80c61ce43fe80250676082c9074063990e018c03f800c80c700243e1806f004900ce01280090066321c3e1806301b60034037c1fb00e5018e0048025022600fe10f8229122d00ce01295b30cea00243a5857d0a761bf49e991512d8201bc63180c30ffa4d0407a4025810600fc00680630012009464387c3023a2552012c8c9010600fc0068c9500c60024129874b0e721e44046802b28aa310401286390a761a9c35793d31702056c69a81a902c500966318519192a31f42f78c2d16fe2ea46388a81208200949718f0d0382072453f885710aa00ca046c03f192a326c40887910e722324631808300c631f400486390c7a135c3ab8aa91562343c66d89b11ab62c0c7818c4109e613f404a8b5b1f460234030832912a10256004808300c618e427e863d0156318c63e8bc91dbe30b403a8bff0a523ba42278915182d02363e683cb16b6012406386a900c1021615c82e5063227d452a898b0aea04f436d869e810723240048085079631f403180f90a5a31c4629803f001a32545bf8ba918c6410404188ed089a3104024802b193625440bd803b17fe023464387390f221ab4095935b1602286c38f408d80fe13943b48a7b09fe4b84bd28f96810b2f24464800901f2410463e852d007e003464a844d188200ac64d8105190e01fc20087f6810700fc64a8c7d00121f0c3e68c8727be310201fc06318fa002402892e9007e314c07c82bd0866020c1c1819d17fd020e01f8063001203e42198c7100a20af41ee8c5325d230b464d887518fa2cf45bf8ba9020202345ff88c92082020c00189e10109023601f80630012014415e817b25d230b464d8e231192020e5828aa3160229c40808063001200fc07c8c7118a6014464d8c7d18c655949f784d70bbe1bfc0918c40807f002403192e9185a014464d87c9007e56dc64780831192318c1e48c410a324d345ff841307220cec04686390c7a135cb7380ab2b6a4a2c64387fd037902366318c7d18e241044494083807e002403192e9185a014464d8c7d1792020c1e088c9011a318c04a8c2f09565d4c60b408380c600fc5ff97a900122f2419d80511936018c9748c2d08260e9c63e81c9007e323cadb887504a62cf45bf8ba918e21554081810b0106239432380b7160a2c1c22b845912e2124471f863f063615bc26b89f513ee262c4c085e1101a270201fc03f0206018c31e410380a21554a30800900c64ba46168c9b0156042c0698102821701442aa94610012018c9748c2d19360234081ce2b17fd0236004806325d2067201fc00900c64ba46168c7d0c7a02ac0468c1727a616042c48103179207241228bff01aa01841e0803f0401040e9748051063a2d6c06384451faa0184195974c811b018c31e808d17922d6c7ea811f259249bc063806f054a0584a2483f8811b) (ReplayFast.packedGroup 6 0x23443c787b30f6e31ac0918c32899f22846ff44cd81de0912265c45903c912b608f90d489572eb446a4229840a08a426e875681a318f431c80d10a062a2a253cf07031e15c420240cb917e363451c85db0195080647a89d10401129639f8f3c893f186c79e449d877e3f947cd867101c24b4462f4337989e185432f42c391fe240c9cd82c30b3e0cda24dc24908ae0e120c9c879065612240c98490892f4a7c0de448d9faa217c45691e10a9601842bd85dc80172f146098c4f18da2fec1ca800a89070cec8fc44818c12155c2a1932488ff15b435d869888ef0f147f84475865e5d2a239c0ab272911c639c845488bf2c047ab8fc92f7111568ba8d9b09964fba226c8010e09024e30a8b0115f62c145388a33154618bc34e8e9f25da024c05f4449812605b40a54447958627143f187e5069215c42b68289069d111627486bb1d05110e2f8805714d50fd61cc8abd157e28d44f2897115ea38e41fa443f89a21da221ac80111e22b1c5808f070d2623fa219c0b5017a0d3a1c1c1d9070510c60598ab706fa36e20f3c46903cd10760c482d900c5102e0038a42880b23d44278f0707d2433c44083211755100608f909287f3440c3f343f592f2076a0b8cbed1c4d01de03d807702e10fbe497890e87cf2f845e28f3d023a30f21aec8c3117a35146f8835c87cb5bdc281807487bf1a741eeca3914f50f6621d8942879b0a2c144831c8797015c52143c1878215d21e4c5ef132901c6038863c878f2d6c667433588160cd21e1c0d32bd50f0652b81e4877b034c5cf43a18a060e821dac6b70e5d0eae08f8c96874f0354b088060874b10143b840ed81da07ca1d0c8350ed90e4e645839717ed0e3642b89be8283291c5228167041a015c0a08204871305844e24383901e20340d9436998f2317c64c86d7003631b21b2d0451d6e2f82112c22523f90d76bf18652805f015c017420b841626ea1adcd0b035d0d4e2088e9686a3351466d86de869f07cc0d9411d8f4604721a0c1d90365047628c824301d20e7c7208dd71506230493f40638e120182018c031023900ae031802a810b00c403180848627018c189413380c604ca19bc06326310cd60319054812300c40318090866300c403189fe800700c4031800280b3018c0188058865700c4031894c864300c403185f6863f018c01883f4863b018c018856e8637018c22343118062018c372430780c61a9217dc06312390be6031803122390afe0188063057d0bde018806324b10bd60318031069d0bce03182f685df018c7c042e58062018c18f42d18062018c878406780c600c403342cb80c61202163c06321fd0af60188a92856f00c482b42ad80622292153c03100c64222152c0630062286a14fc06300625eaa14bc06308390a5603180312a490a46018806320cd0a060188063297109e6031803127c509b601890b884d700c4031914e84c300c40318cdc84af018c01890ac834300c40d0425180620be2127c0630062486a122c063087d08a60189104844300c403184de843f00c44b140078062001a105c03112c10816018895a8403018c018908c83f700c4031909a83eb00c44af41f3806225620f2c03100c632fa0edc03100c6263a0ecc0630062262a0e5c06312c90716031898680af018c02b41bd80c6260a0dac063130106ce031897e835f00c44ab41a98062018c70e419d80c634820ccc0631a35064661087b1183905ee28c8d7682ef1e8c6f24173955a44ea0b7c6811621058e6098c292d122f820b0c3431825045608a858e82bb24d4525415b926a006c1dd84231b1211940a68fdf03aa005c00a80c506dd054e17a82c6829b108c393413f8032517209ec8d5074200ec09e8e6b17b504f601d813d07760db4116963112fa32b45ef413d827a52fc01d843711a204fc421879917bd04fe468878f1ec904f601d88448277078441f4137885e4dea009c677125a004c9bd96c50c722d6c6798442824725f4450963080ff2a74388403180622ddc468807f02462d340188b770f1e1e643cf87a10f262dcc5ac8b4916d608ac1dc8d67297e20d47c5407f806201fc5aa839d16ed048e0188b77072e01fe0189120806b080c9ce4031a21a2dfc463813b16ca186c8d9812316ee1e4c5b5879916e604ec5b28b7f0f422d2409e8b7b006a00c44108b6f106a186c53d865f00fe0cec5a6407f96ee08ac7239338806b23c401a8933126a2d9c5aa92e10dae1adc4498a7b11aa2d346c6838f00fe240a018c13d16f6048c3c98b6b0f422d243cf8b590f322dcc5bf813b16ca04dc0188dc516b900c6478864500621af453d8d711b1a3a0c26b876d04562d347118e3100022d545a28b51268e0cbc23280b710c6079c981413d82461e4c5b5879916e65b745bf412391a2048a09dc01b16fd04de733812396ee047e4638008823b0d144cb41178cda50da08acb4f11f231ba089c46d07e20fcc0a9810b199e341c3f9410d8f1e1da464f410b854a0a740ae81530afe0182028c823128224340288c9908762504411885d1a561fca082c7cb268d00be52f8574803b018c00e802f1319040e359872e80c7018c12b40f9906610ec72b40f58c82140c178837281bf1f2c3048f430a8618d4431800f03b21cca05bc32f016d036e3e28caa818f1efc0fa40c380920f140f084f926a206d470440b7878a5102051c15700c1))) (q (q (ReplayFast.packedGroup 6 0x28e46587d90145042e6818c0081bb1ce430d88d70a32042a051c11f0036048c06e810100221c1c08d80a3166a058462f8c3d1852304c64b8c830c361e5420187390bf6151c51d89c513a2092412380f101de28ac5548a1926460f841f18143024a271c0d981cd0566121a092c9e703e6477496b411b8022006c091811b22120e746008c23183230741a187390a32186c085411b823e006c091801102c2317c61e8c830c3614643ca8739021728ec21840dd81ba03f608f94b504c630a206ec0fd0022022608f808901ba441c64140fd823e186c62f91092b85037608f808911ae320a044c11f0e7259940b08c5f26ae2f1203ec11f18be074c609404f823e002c42e89331196012c03c86f50c025f6c3968733009e01f4044868d2896017432094650a760c0a03ec85d12661bd400597db03ba046c09290211faa407c08a85850151013e03c868101fa0224b86944b02a202a42c285230bb9002e499800b08d2248c451804f0c021cb4455848c809f047c03e800b1146180442e89331246012c3ea804f1159032608f8c5f187a0324627407d8016228c3008923065e175c027c8ab1fa9002e08f804b12664bd4008885d1196006c091807d07f21f9c36a8f610dea1bdc193815d09760e3c00597610ff61fcc80f80dd05421ff421b8cf9030608d4027810b07a6037c026827d0f1e235c08f8c5f187a2fec0938c82821704ec6c8850c809f047c1c7801b0c82013c1e9813b0ab2235c62f8c3d192e313c3f880c9a83e320a027c933078a037c07e852b03d5002e499885d0fce01f47b0815d071e0c9c25d86f507f2012c97a801b2612013c7ea88250fde10dc67c858b2d62190400c824d078a037c00580a3a212235a027c11f071e0c9c37b89330036155c45796050c120edc3c787d50c720f1446b800b823e002c64b404b90ba006c41080c90fe6028c499804b05a6013c03e87e70ba61bdc2ab9309076e2caa027c85d0146012c41089230611012e051893310ba20843f980c900365464300930900962a14007846d28b1012e08f80a31266217441080c92a3218043f9801b0c0e162c46584d107f2249c9d086d50e4a1c7437b804b0a5a0b743c787bf0a92013c4a78c5f187a325c62787f102f60f9c055812e8147069c16180c90546217441087f3014611b400785c912325462051c11f034e0b0c14c80c910ba20849e687f30146232c0af91670ee21ef43df804f2bba0fcc1b3842d06d6498c085868682bf069c16180c910ba20849e687f30146057c2d396712ba50b0e064885d10424f343f980a30036119449a82d31b1201f4aee82c885333ee40af404b9042012a0d3c85d10421fcc064801b034e1ef4025c76b0096459a0d3c85d10421fcc0648e110fda1e3c468815f823e2cd442e88210fe6159c3a5801b0fb221d425187bd22d2057c62788cb087e069c14c8011192e059449a8a89146e30a45388b050586545a21fc85d10421fcc25187bd003616942e4843f0b15128e42e88210fe638440d388cb023e30f42b3801b0246317c1b4861b1c4e0f740b241a78192208442e892b00a254620b2c11f0036048c62f861b06d2004464b903b0d3103264109656802300443a6801b2b6d004608f801128c2032409188f1192e21740d38799023e559a08ac4ad0fe9032608f8011024623c40b2811f0022048c4788c97022a518406487f5095e1fcc0518d8909450326008812311e203242b4856a8adf24dc3f3456b823e004409188f10af115a6008812311e2321408f8011024623c464b87931faa0454a30909517c6119caea43f992660fe2233c93508ca109c19784672f1512be008812311e204549e680c90022048c4788c85023e004409188f1095d004600d80108ac32194007455d823e2cd46098c8b0292050c1a74555823e59946144553985a00241ce854f91aa00222a5c42f0b6d151e1a1916b1ce10f0603686b30e7214a451d89f104f25b7c078837d156e28dc27480cd19ce0f0434c45458a32186c79943cd8036048a0fec7e5079a1f8a0a7c1fd029d15062628593123d14b665e86388a53186cac5865085cf4cf41734525867a051c4e893aa89230a9c1c88491008e103c1a04521afd6304a004c00919310d3e2b8856d069d145610191388a0f214c4df40f58c8203d428187672e49042e81a8f631042138c08544ff836a4dba27cceef09d513d62f98652806b00d43b544f191961492277c5ed2315139e211837306de0ee411844e58bca215443f44e39b3e4cf226fc37306de08ac71d441da6f64be4339841d0c79136630487bd11690abe157864089ab223c448894b107236bc21d81df0976249439944d392963f5c1ec4069865e01a2268c6090f7a22b2085c10b0fe512b605187f288cf252c49397230fcd042e1f980a385460a74085800f0af62644051440188c221221dbc94b0c02181c00794bf2fd2119c193969484cb0cbc1dc84b68247048c25641cf84ca073a1d9c603145d01c66c980708747078433b91e71e81048e08f8c6d07462f5c0918e6518cd048e09183a3823e0ecc636840118ce0e741d183b7183e2eec619822b023e31b44688ea10f1e151463544018766047c63684010f5630cc1dbc11f18da0e741d18c1f00762eea1d9c11f18da0e5c5f843558eb20d5448043ad865e2942091c11f18da2f5c1db8bbb095a0ecc1d68c1f17e2) (ReplayFast.packedGroup 6 0x23d40c742c199760452111c2c104450c9641696d286273b540514309adda042a181d65b009d0b8e5728fe285bb582c00442c9994e028a08fc11f09bd0b0e08f8336857b047c1c942bb823e1f42150c11f06c90a6e08f83d08533047c1b44273823e0e22135c11f07cd058608f816084c7047c189409f823e027a086c11f0219093608f915a8497047c3f4423d823e0f3a07bc11f01ed00a608f80288357047c0d54235823e4362117c11f111507ae08f95c483a7047c8d041cd823e57420d3c11f2ca1060e08f96b482f7047ca474163823e2cda0afc11f07a9057608f8be082a3047c63c4127823e30a208dc11f12a5046608f8c8a822b047c648410b823e30f206ec11f0d1d032e08f8c5e8147047c5fd4093823e2f12047c11f1199019608f87d680b3047c3e7404f823e320a025c11f193d00f6004802f823e1f6443a801b02462174025804f0926004405180dd1196032c08c8549007a019459a8c79192e320c62f8369189e00bc746817302c6135c02c8e8280cb152400d81190022048c43a808f00ca4302047ce6b16510196117847b0216380473d8003153a1c5438888d5090a240c5808afb012629c4519899f2a2e1a6452a8eef098a42fa017c11f0a92006c08c8011024621d459a8c79192e320c62f8369189e058c0b98e8d187a1f2c02c951709c2019454f8a9d1bea363451c8d51249a00bc0b24065823e2cd43888e9f0bbe2f14001804914f6157c28792e080b329b46b88a711be22a745808d510e22493427f403d823e152400d81190022048c3ec8845166a31e464b8c8318be0da408a8c4f17c2058c39c81731d1a1e5c02c815d036606f41a589b514aa268c29093cd011e00f45368d711a8a37c454e8d55024d00f608f8c4f06d231e401e9517017e138474f917300c9032e46580dd0926013c051885d019632bc08ac11f0fe616142b380190022006c64b816502a240ec51b811508d62c1494040cb823e124c02780a30022012c00d80cb0236057c64b8c8317c22fec81d87028237047c12980cb0036048c025804f0926028c23c801110ea05ec63c8c971906571481d8903160e25c408d417b8196012c051815f91aa39ac1d48bf48197006c091804b009e124c05188cb01ba217443a80cb02be05eca868a9882f7006c091885d009e124c02580a301ba232c43a80cb02f6057a0c0c19908ae0e2a0bdce7b1cd62efa0afc11f002231e464b8c5f2076057c3978bc482bf047c63c950d078630f41fd8faf25c5032e08f801b02461894008884518f2325c6418c5f06d22f8481d811f0c361ce459a815f011e026c9e68a7b0196304a0afc61b02c605740b981b3136a057c28e92e114f637d46c68a39153e278434e91d10295057e0de8a410f2e186c13581f5047a0fb4275815f22764d646a84173882e071c75e41639036534c4588a9d0b221c420afc26b037a13fc520871109d605cc54f415da49a25ac73a409ba096186c04d911b13e228dc34e411b823e11e4ae28903160228045fd8739166a1f4419d8eb513a2083410a811b04da071c1714151823e006c64b8c13207605943d289e081bb006c091804b009e124c05187fd01ba232c657811f0022325c641903b18be058439c812f8c36505a06ec0dd195e028a06ec11f0096320c097873901b904be00d849f0245046e08f86210c4618544618b3508f257145fd87d10e064e7415e820d042a072413682e281bb232c08f8493192e012c3fe804f0146004400d903b282e048c63c8f9115f628cc1b4869d013a059462f8b0515462c046fa8aad19060f5c7ea81690fb209dc19d8bc517f6033c08f8c5f18f209dc5e283691c4e30f406e879717c2495424e40dd8a821d5a051c11f0096124c008804f10ba006c09180a31852325c64188cb18be186c39c80dd0ffa3f54097811b08ce2fec5f087970f0d04be08f903b02c2505a06ec0dd023e012c24980a3190630a439c801b0246232c62f861b009e0da442e8c972076004408d8bfb0fe60cec2b389f1146e1a6206ec11f0096124c0518c830e72006c09188cb18be186c42e8011009e05844f88a3722960592051c0a301ba012c08d829a824f13fc388411b90ba09cc232903500963624273811503023f5206ec04b009e11ec051804b01ba39ac60640dd9196012c00d812301ba186c12540dd809e232c025801b21820374085ce6b20bd037642e89350096004400d81230d6e032c4688a9d0f1e51fc388832f29d1032e51c869d1b1a032c6b183db1475028e0259810809f047c025885d0036048c49988cb0016042c008804f07f21f9c0518c291802308c60e83430f26037460c86090b9a1be46c240a38236047c42e804b1266232c005810b009e0fe43f380110036048c62f8c131906186c22887390146171c0b1411b90ba012c02789330fce0e741378d03064a1e3c7b69108821724cc9d0404f823e113c00589331196012c00d8123009e11ac9d0801101461824085816118be30a46098c830c361ce451d81631416397408d8bc48217217402589330016113c027846b2742028c304810b0f1e1e4c45688b5190a303461187fd06160e742df410b8016013c235810b0016232c15d804b1266002c227804f08d64e8405188cb0036048c30d860900220d0c6818c230e7228ec50585550d02049437c8d0b179d04963e587ac82371f2c02486812695)) (q (ReplayFast.packedGroup 6 0x434085809b0232198433b80cb0126066472b83ab101a0744034804083a314641d5811d1c82057453d80c72936028a088c7410a3202ca020ce570756230c30d861d0c3e0f3432080ab00820e9c051404181d2252c085839503a227f45028cdb1362343408892eb089e01040dd8d8f02b907467e2836104060be413e815c8333198406581990c360312034c8c3117e19dc04986610196252c4358068833319dc04986610196252c0cc811d00d301a40ae41998cee024c33080cb01f25274a5f83ab0a42028c0008a7b1dd90396209810d0216026c6f787fd0a0603e41d581df0cc219dc065809301d207441fd949d297e14840b080a300020e545058a7b1a1a4ffc8fb800908ba0f3430d80e521de06620e8c6770126198406580e90c6e140c07c80110216046417e961f01461d0428c833b03a202cc0ae861b079a09f217ec67701261984065876505fa0cbc0ae8009079a186c08e42fd92963fb445b8729097608bc00441df8826140c04d894b0ffa119c00481df0bae0cdc17e800f0eca219445741df92960cb419380610a86077c39842fd9296175c19b822f001e0bf425d89270e4a155a13ec94b08ea1efc19782d3009a2184182827c88cf046404d8413021a0314281949d02c2252c08587fd001212643788543019621942bb84668933140c07c83ab297e028ca4e8521000229ec08584990126232c065861b1dd912664a58e0888cf0b4c0ae441381361ff4209410d81361ff4086841390a2354c21f410da22e026e08c87fd08ce013c0048741082610cc08a83ab109e12b4b2181270136042c28081150eba1dc4086815d04061262257ca3313f9026e004809b02321d041e688f5119614bc24e44ad8232104c08a8803100a119c3a08009079a23d404d88cb09190f2e30a88f50d32478c2b883ca891b05447f186b30c2a37bc0658299046a5b7c0368a89138a12748f18a6d0a5e18bc1e5c4ed02da0f2a209c00908260464233809b079a21d43a088f50919128e1e68151019605941ee92e2893b0a6408585450195104e00483cd093e104a1c1c143028e0e0a209c00908ce013c08c809b0ffa232c1e681510e8223d406589f1146a4b8c209449386de0dcc115815e891f21d408c874100120f3447a809b08ce123646581511fc61acc30a80cb053208d4b6f806d153e3ccc9f785190a3e0e2223fc4d72dbd11ee121913c88d313ec3b444139aea042a04dc09b00110f7e1fd841312220eaa081c36f06da0364234409b91960f3404d809307be049c233804f02a2032c23d81031fc511ee0a881270126032c23d81610a9611fa23dc3cd076a0eaa04dc09b1fc60f7c09388bd08ce013c08c87fd02c20cec1a283470146152c1d58433101e20346ba800902160eac0a88def079a232c065829902e606f41a781f508f605921c0c15502b90dde19d82430146072e6f3815c817f0aec0aa81888137002446583df024e230c46088bd08ce013c0a880cb053202fc1d5833b014600241e686b3039629c44ef8df50c5a193c328809b0b3e130c0b0834506ee0e0421782b7061e29e4299853502ba3a1c08a41cb879a1acc46188bd02322a2454f869d0d324bb4084857102c202746f783d7029600c44dc40bf8532032c1ef8127117a054408c8def1002203c406817300ae072c0de8a6b134a0cec36388bd02e604046f78347006202fc73e8d771ae2144428d8a9d2e610f7e0b087fd0676028c21189110676028c1ef83ab0866056c004447f8676028a23dc3dd232d0f7e062833b014605843fe8dd10756024c46188bd02a21adc00488cb1b12032c14c813907be09da236c8cb001103161e68008802b005c00a80c488d30fdc707814e88cf119c00443418cf636aa0e0c1c703820d02233c74b10a210fc3fe8a3088ab147427083b0889b24cc3f343eb87d62f7c3db8c3a887f046408a87ff009d10de7588e8688670464400811481db186c4e989d503b20cc432884c301d910c63a088591ac10b5616a95d301450fe635e86151b1a28e49c843f38ed21dc43e28b08864323d475c8f37156e2ae45558a39158a2b643ac87e31a52063c86788810ae22eac0f8832085ab0b54af680a287db1d047a942d5814623541f983ed126a028c1c7899b05420cbc02487cb1c0e4d0c9d1943305aa12da1f9c3ed0f7a028c46a899b05420fcc197886501ad0fce3de8935071e0a8419782d31c0e3ed44199433020d0fb60518eeb17d50f9e2fe8681286d0e6630a9257256506261ce839902b904c61e284bf031204c21edc33d1f650f56440859b110d0086010888881231b5c048432185be0c82015c8f1005505ce366817286bb23041ae40e7837e039a1e9c05f1e450dae47a836a802b1a4400a40178d22005a091c6e902450f463738122879f1e6c43a884f089a0f3401343b791fa004466343a991fa0044481408591fa0044711402180420212048c6b308a9007e00f809086430acc19042f591de0bd20fec8f503f9019e03391fe86b723041ad40c38cf6030a1cdc8f112410e4e47888b0872303c426640e78dc6039a12ac94b04a90036339800c8037006c27843898b2e15421b5c61508fd0da63cd84e486cf007c219416f82de156a1b2c39b091d0be601082f885ef1e74285402380460bda177c02105dd0ade01182b686970e449cf4133804204ca06fc93501bd0cde49b8782831f) (ReplayFast.packedGroup 6 0x23417140638cee018a03fc3ab021604540a882990bde1adca69807e826b0f3404888cb0196186c00780a70216028c19d8115057624bcb458163049a23d44e18d1d1c59029e04880a3001e0c0c3fe82a105760e3c29782dd079a026c0a88135057a2104126816d0c8a012c0538fe323da10ec1f740a7822a213c47a833b1bde189430a86b3058627144f888c5241e501455b8aa9146e13a427080a701ee3e343ac8a4506fa050430c820482db0b741e68135057a23d4048800f049a21041c782bb0542026c0a880a30676032c14c861b13a2271451d8a9f14da29ec0b681bb02de0b8c359871482df0fbc1a0843a82db0f3430d804902d23f8c33d83ef05c210ec07085ad0b462db20b4c61b0d66437c31780e1036104d615d82dd2d1602441c782bb0542003c16e809b022f05441e680a306760454181801107561ab457d83cd1196032c30d87391389043624f9416813701240f089370d02232c04d4107955636341aa4091872e003c18988d0801f003c03dc39705aa2ffa007c2dd057604d415d807b045e0a841c7800f065e20d449a8106801f0aec03d822f01460e5404987fd05420e3c08a800f02a2232c1d583cd1f222c145518b011bea29c435b801101460e54049833b0e96032c939861b0216505c766809105c5003e0f08937097a0c8c007854303ae1ccc2d6833880f71ff415082bb0b66043416e83cd05aa0e5c19d8395012604d400883ab00f61bd40f0893707ce042c06b8e0905c6185435e8169124e113c2328521081224145808afb14e228541f183e10292051c142816d022e032c73e862d272e274426d81f706ce0a1c131416d8bf217243fd884682d31bd42e7873281af0ca416c974a80f70b541cb83ab002204541e681511f222c14551807b0d6e042c9398f3c80f70b541cb839501260cec15d83cd0e960a843e28ecd05c61acc30a80491f222c145518b0315b62c046fa8a7100f6035ca0b830b01221dcc06585df0a4e19c42b14135965e10f41f74123887a11da086c2a105760cbc3df8833108620d44108169057a0b742d987fd071e0f3416a893510c60e5c0838e07116a37bc1d5844f08ca042c2ef86010a42054435b8f9109661704581828d05120a2c2ae8149028e079413181a3036903e649a832f268e3fb42b040e5a3960d8a062c94b087610f42148daf0c0e511ca7985b909a502de73f8308813704d443d8730811702dc3e5832f060a035a040c79d0f320572013c5010f8a12547668027222e022c055875d0ede20f4040809b0126032c14c80c501b7590c00440c582a2049c06283cd0c3639dc8eb8ede818b046c487409b91aa3b343e285011952026c76687c50a0232a4034c1cb0145009e06d8069004d026e468809b059101a603480c511a901a624a82d51d9a01a41e680110232045404980cb0e82186c19d80e90cbe274453d84352095031616a8ecd03960e5c16a409b875e32b45e1406987562f1cb118c928083379c30487bd099d00e62b185d9269500d630081230e65000e062809b0ffa03e40048119101e10cc01c88f500823f8c04d8def0ffa24cc46580cb0006213442c885b0fb61344085806902ba379c16980a3006a049a034c5190e821af430a82430aee1e8c1a283471bae0d7447380f114da28e411092b102da4bba001c0690866026c49988cb019601047f180390c2a04643fe80e50676028c6f380031bce24cc2328cc90846056c93d80d904d64e341198f5509a1000e0ae833b01461ff41bb87411002000c6a2959b02ee1e3c08588a10c1237fa001c12702ba3f8c35e86151bde1ff4536810d0f1e1ef474d810b156e0974001410d83da3f8a072c7411196032c7f186bd0c2a23d416189c5156e29b44fe80e5024e04340518de702ba25a43c793fc821b4e7401a820321ce042a072c8cb01963f8c232816f0ef2031c0498e31014501a60208fe3013604646f787fd0a6214840b0810d00d2039442883ab00120f3435e86150e820b0c4e289f1156e27f451b81df02de0cbc06385d7014608bc5318779012505be7f183cd0c2a057412189690f1a1e3c3d1850f0216182423f816e83bf216442d87db07064bba0e5c3950125039604d87fd01c901a6086809b00d210fa086c53100820464093810d0576072c21f8115100a200c004874b0a42028c1fe84511fc637bc1e686150e825a24bb683db0bf627f405e8247092e3ad20e5c10d0576028c290812700823f8c08c81cb10a20eac00483cd0c2a0004505880f0e960ff42288def26223d1c3a082472eda0f6c4fe80bd03be4e720e5c09b0ffa354a0ccc7412d11043604d810d10a2386421f410d8a4214c40208fe302321ff40cc810d0395066604d843307562734004410d824e1d04b4486150189010602087fd0136104c0cc810d1bce00241e688cb0196186cb62826a808304643fe809b082601040cc8d5307560044093810d0216028c0048035879a0cec46580cb0c3615dc3a089c502ba27f43df803483bf08644ea82ca8333026c3fe843301f30eac072d2f900110106209809b008201a62198db107550106209806929aa01a408c87fd08260394086809b01f20eac40680410ee20204321404182321d044a5810b0082024c1d184750ee21da4051815d04061e3c85580cb0a32421c6a34041808211b4065404181f2042c08c804103a101a63fe841301ca)))) (q (q (q (ReplayFast.packedGroup 6 0x6607f932b003224b40044019820a03fc99580f5023603740698151022a4634065801905e2031408583cd0c82135c07c92e280335434488979f00b6034c1e18e6304620064a6840dd820a03fc995811b079a049c06e85211196041e04980cb0c360a6483640dd885e3744089979f106220bc17381e901aa057c0c58037043a055c3648641119613cc06e4105aa02002207fc0f5015204641268009079a540407f92f926f604dc496858d0e1a0bc40b085af0b5a0414069877a820b049c22888f501264854330893f019503fe004950101ea000c08c870d01fe034c08280c507a60182082d50901960544a8081151d8a042a07fc0f5001254043868151022a0f340938093039211b4065829904ee186c3a98a830bde26cc0858edf01560f4c03084fd0c8103d607a854b01aa2cbcb9289110a060e92062c4fd095102a60628009018a02a407e95092a1a042c06596c502a2034c32084d701fe0f34a80904b058203e653f8a4f1e0902a607e80c301a6190408382f109ee03841c78371043a02a409c83fb2a125b1407f80f92a1a11040a8810b02c214841bd8009079a540447c82c1047a0f8c0828a1c820f128407e41058bde356c55187190376190409684d70251031607e950d08820e7406240ff85320e740c840f9885e47c2062cc231cfe3062061c1890df2049a04fc1c3054d01ee36d81e480df115c265406982a2049c08a81190006024c085884f1cde2b5c56f8ac515460f247834051aaa237bc0a8804f0232000c4278320806b1af43dc400f80160f3416e400b85420aec01a807b001601a41c780c307562504007805103c20eb43bc843b00de0312028c07b013e0aec01a80c30756014415e874111ea028c19d849c8187027c15082bb006a01ec051833b001601a447882dd065e00bc49a81e701f21efc3e5824d093a175c1178778813f232c16e403580f60024465809f071e0aec1508069006a01ec00480c3013605441e683ab05c61af40088115014637bc080847901960a6407292b106ae240c75e8d8d037629ec0b440e594da35c45388df1153a117a061c07b001200d403482a1057619ec6b680e5126e232c06140e580f6002408b809f8576027c49782dc816f147c1e0409f8016242a01ac2dd006a002c6ae82ba80c73cf446583cd002211946768063097212f42a1884d293a1cfc2e58739009e027c1388770806b0b7403d83ab0022042c08a800b00d20aec1c7803508ca02dc18181ab102203fc07281e1126e232c25e84b906160fec031884d1ed1039607283cc81ff01ec1d58115016e0c0c40881ab05ba004408580a3057a09340838ab701ad0396465807e81af232c71680ca816f0b7401a82bb079a01ec008810b022a028c19d800b00d20a841c7879b016e0af43a0884f094902de2328ced016e035c0f089370a8612f425c8271293a172c3b840d7879a0eac085811502a21adc77f8f3c816f0f341d5810b022a232c06580630e02075404f80b182a21adc77f409f99da119449b854309725274045c5cb0ed1018e67684650fe6159c2b784a2806b01ec01a83ab014614840008ab705ba0f34008810b022a0cec6f7800b00d20a84129879b00c6000c40b88191002022c04f884d0fea0a141338a19143e02c458388b30266127c4e8409f8a42000455b8409079a0cec6f78f8d013e275410c80b104ce376c76882e906f211744f4917f03c902c62908409079a286450f8a01160e0d8c6b192b3015605446c88fe2813f10244f581bd1da24734459408b8f36051c0a18149036a06f41958f8d03ea1d0c289878480c701ec08a810b0f360eac051852100022b5c20482dd079a004419d8def00d2040477483691602018c25985c101160bac16f8f68811705240a38a01081207940ed89a1010e1d140f8839901c9018e03d80a30a420eac7748afb142a2c0408a800115ae042c1b4879b156e102416e83cd00220cec6f7800b0542094c15d847906f2116c22e80f703b2076c4fa806304ce05240438745093e09ca043c26d23aa07d2031c2850fea21347b482b3063100d603d83ab014614840008ad7156e0b741e68011021604546f788110f4e3ba45808afb155a033416787391a82502c139820d09ba188c0fd826308ba1702014c329084a0a74589400f81160412005c00b05420aec0348063001e0c0c1c7832f016202da005c2bb054201a40318123071e003c19780b106061ff408583ab0052002c0a882dd079a00bc15e8f9116022ab43ca8f3a801700a415d82a100d2018c09183ab01460cec008838f001e0cbc181894b03c21de452880d7021a0b8c043809f00163f54225824d08025b7c35e8034801701a415d82a1001e018c0918fa900160b72043c32f14a2252c06b877903c202c4085812300221ff48f3944d0e6e01840db8601113e04c4043827b28f203fc1e886150e721e54907410d83c219dc8f3964500c100a61c782a100d2003c03182bb065e02c426b8029021a252c0f0867701ae479c83c8060821b003c150806900c60aec09183ab01460cec00887fd02a20b741e6802f0d6e0934086412f825e032a091c32f1b5e250409140b180921f2c9d182d7050501a64cd8068814f03c4077826280c7018c16e40919bde076413180b10365018e04880a70216045400783030ffa0a8415d83cd1196032c09a83ab1dba01fc49b80d700c6) (ReplayFast.packedGroup 6 0xf340058fe30d66185409382991db237bc0278131016e030c0ae8117005e045414d87390486115409a812102c104d612186b30c2a37bc0388135102a041454f8a7113be18b43aa81b8826b01c406586b308aa090c39c83170c2a3b640bc885507ea04d45b880f1014e076410389750e4504d606586b308aa1ce430a8def046a09e451d89c50a525b7c54f845913ba2aa407784e925da095a090c347068a04d40f9881512ea046c0228436822f014c05b815d0186013c2a983cd00163f8c06580ed02a21acc30a81271bde046412688f5024214840b0825b0a8e27c44e196df047608fc0778a37058a13a408b41218aa60f34029811911ea093400180b702ba030c06580ed009e04c40a8800b1fc61acc30a812705323b646f7812d022a0a6c0e984e1026a28ec4e289f10a522a7456b8aa9146e03c4976850702420c7434c4135862e0d1c1a2820503e625dc02281350406084495b811b0156131a09ac70f0eb102de029804f019603b40a88553079a002c7f186b30c2a049c14c8ed9012637bc39c8135005e045402581370a42058447c8451016e5a1209bc42f2f3504d6029804f0e7203b40a88553079a002c7f186b30c2a049c76c80931bde000c08c88f5026a14840b0827308a2080454d8279090a1c5209ac053077e013c2a983cd00163f8c0a886b30c2a10bc09695eb06da012c05582030c5e2abc6a0413180a605442a983cd00163f8c35980cb05323a32076c0530aa60f340058fe30c2a049c6f78e1925f2273409887fd009e0464126813711ea14840b08451147627144f889c3141629b451b844501da030c0ae829b207e151c11d823f058a483c077811681db014c0058fe30aa604c408c8e19022a2734027824d079a23d430a813702c227145548521147627445638ab714f64be43fe8def069a094c0258d5117e6213c7c6940b07d21d640768289042d04c6496932a825b54042a9405383c604b40988e6700a504b609a8553079a04b430a81e3139a04c42988caf184a30040c88c1d0e820bb41f688d5176630640aa80c2826304c40f141359196154a099c6c50d1504a630a8d71025104c62178ca2825b002cb5941218e76202c0904129947218bc22491e2824308443ac411ba5da06cc362915e822f138401181f505221afc19891e28227185435f953a821f15c4131410d8a4205547a3815c818b0f54062410783ca07640da831b09d2502a07cc59f0b423a0a06ec19d0f1503461298064818b110c44340698c2a13a48b0401989b615c4288899c8027282c6c286ec8017006400580c5024e0374b6e80130a0203e408a80030232009c475815c8027031400c80130016049c06e96dd00d220a4465810b022a0f340a880a301960a6430d8e2714f629fc6d98a4f07be3c1426b87710406003cb964069818a042c009800b01ba5b7408a83cd02a2006405181270006046447a80690a420ff43cd8741109e39bc56b8a17158a03040c78f0707d203842b8856d05160a2414681c70d72050c048817c80d303741e680c5023223d4001810b0026002cb6e811502a21e6c76280690196199c06840f99052420c1f996ca815b02b4071810e81c337bc0018119109e07f2060c8f9028e55d2005c0c50032037416a8127001614840098151009e0f34312800f110a0574070804b022a3cf4290833d00e2114439c83fd11f237bc30d935704e617ec51d85470a4a28a44fe8247156e0e44077835306be36ec06089a10655038600c800f009e1ce416a8521067a049c1e6892b121e28c46d78f35030e232c47c80cb020e127430d812101c2151a07bc453238d033601788d2812f071c04b400b81ba232c005405183821c6c38c86b900a101c60668d1f093501460da807a8017037400c800b0026031414c80dd2922032c0a8804f024e01c4297801905aa0f34312804b00a20cec07b861b14f6193c28e8d5120962a7450587391bde14bc31282fb093609dc1c8806f0126083451f867b078e13e46f9891081ef1894009801901ba0b54a4880710a5e031409380cb00a2013c025829900320b54a4881151556059c093801302a20cec39c83cd0c3637bc07b92e11e1a2a0c6fa885710aa284c54f9299020a079435a86b9036903de00c82d529220454555816702a2049c6f783cd0a3e03dc049867b01f103de30d8ed91cee03a435a86b9150606cc509824e80a3013c39c804b079a186c08a81511bde000c08c805111ea213c28f851d0676197c4e189d1241e2adc56b8d0f15925d5454480f709624ee420241058e2a1c440bf85ed038101c606e949100320b541e68013047a01c46f781270216013c0a880cb022a0a64082400b80160f32082c61b0bde4b8c28c87391dfe05c453d8f0d0d6a2aac42b885502ce0702038c0dd292201c207ac8131cc1022633980f4802703749bd92f9125a232c0448daf030e004c33992408027037446580890efa006400980c50209022606e841d01ba24b497c937b079a006400780c5024e032c30d810d199e20a467a882f030e148426488f908a219dc044410d8032004c082c0cb0216024c07483cd023223d430d82d50676044207fc8f90ac903e61a083c72a99034631c80d10a061d84aa640718032003c03840f58c122bac90a40dd8012031600c80a9801e235204fc489091606fc04f4071847a236200cc0190152235202dc07100c1)) (q (ReplayFast.packedGroup 6 0x7cc2fa84dd0a2614e2008c0110017015402980090092015401c800b006610e453c8d4d1b5e468c5d6826e8067012401940558092002c00780a902ba028c01f892f2c86385402a8163009e04541f78521042646fc1fd93d080ab09a400540518196186c0a890651fc501260248e1500150126005803901b600e40278739009601240658def022a002c02880030232213c00483cd0c3623d402980a3001e0cec02a9403115228ec4e1920f0c4a09a428f851d14162b2429082c722520a5451f8baa80ab00e402980a30676003c1e688f50c360454427873900163f8c0349403138623149078ab70a3a343c50384e91f1a3bc41b3835f07f60fba029d3c10015014601c800b2d160022024c00b00920cbc038805310661efc990805100aa002c4a088330105014600589410f7e20cc02882d280e34bec005405380a6002c02481231282242a029c8cb00122ffc643805317910156005832f0f9625046e1854c80a70ebc6c2405180161354990860707b1012646580390011011e2f784ea8073012400580a9027a011c01c83eb11a101262558047007202a2023c0a9106e002c09e82aa8073002c21c93e080270d0c30a814901c602bc050400b8aa6002cb6e8012804705143f2400b809204542a983cd00163f8c30a81271bde014c16a800f067601c43598023007214841fe845123fe01e48728a0b14562a7473890dd01ee12240bf81db03b20c544d4811b0dae463a01cc0230aa6014c16a83cd001601247f186150676049c00780710d6600e408a8def07ae011c8ff80b500f2282c5158a7b153a04240bf805100aa0c54248848908ae01bc4db8a570296232c02a83cd0d6605fc3ec87070c2a37bc065829927de45d4853851d041215d475a84af0d3501e62a983cd001601247f18615024e004c02982d51ae236cc31680bf1d69014602481270aa60f340058fe300a60b5419d88cb0d661c1c6f7829909360412023c0130aa6014c16a8049024e008c41483de8047154c02982d5079a002c0248fe30c2a0cec093800f00e21acc01c81151bde0464011852107fa11448ff90e5016a011c5058a2b153a437407b848902fe076c0ec83151352046c36b80f31cb5011e1fe88f50d6618546b88a17147203041f08289051a0a2c0d486d905a1008e024855300a60b541e6800b1fc6049c0078071022a004c1eb81190e961d0419d86150d66046401191ff016a23d40018def138627444628047159228b454f8a07021205fc75a92a9056a082422b810f063d008e47a861506761acc01c8def081e011c3a3874900f2191406689ad141628ac54e810902fe008c028910b14da29dc5198a070a2e03842f6856d0e361a8423e8099070d03860da81c500de07944eb8385047e0862066c8f50c2a35c451c910b0c5e07d41a789b9251101e630a833b0d6600e43838def01960a6403c81091d9e03ea03cc6b30676185403c8a0b14f62a7417285ed27dd01e66b881292216082a023c8f50c2a0cec35980391bde27444f888c52dbe07bc5448a9f12de284c084817f221618bc03c8645008e26dc0da856d251101e635986150c5e1c1c6f780cb053249cc09983ca80e30124009855302a224b48418049024e154c0a8892d002652542908451121e0fec1e680ff00a60b5419d800f022a002c7f1861502321d044e183db0a4a2b2405e80e080a30814023404980a6574a023c9a703ca03cc2414023839202b402381f5040a076c03d85e70e31004e00981e302a2013c0058fe3024e154c02982d5079a008c43a802f091e04640388a0b153a003c47a86b30c2a387c39c8def0676126c4e188c500725b7c5648a0709d2063c02484ff00a101c60f18553004600bc08c805305aa0f34005806986760b0a033c003257a0462011c55300160f3402982d503c6049c027801302a204540258fe30d6618546f7800f067601c401c8023153a04240bf81d900ce06cc0838aaf00d1019e0b38d6f0091008e7f18615067600e403887391bde2aac6b882c300ce0c440b3910b0c5a0ff418d802304c2279c123829303f100e605e841123fd004e2a983cd0016004c7f18615009e049c6f7805305aa003c19d80790fb200bc01c81150096148407f80710e7227144e8845107fa2aa44fe8a1906be3cbc1f09019016a477414f89e7063501e62a983cd0026046447a824d0006014c16a833b001e002c7f18615009e049c6f782c3138a27c44e18a0b14da27f451b8ac90936044c034818f009206cc0da824f03b201bc0cb80eb033e0e143518247069d012610a840f1d69004e0298553057603340094039925a3392009c55311965544029855305aa0aec496800b0a9203b4a46941d0a6228ec00988d70f1e51fc88480490d0218247a18039024a113403c846e81db0aec46940bf89ae145203dc6d900f502de0af810280a7154c46580530196154c1e6800b1fc618540938def01da054414c86b31db2024c05b81170a42058447c8451024200bc08a86b100da042c0aa80bf021a057413c8a0b142241743a28d7114722a8c1ff81330522478a090c553079a014c06580ed016e045c29088f902c205440058fe30d66185409382991db2024c08c874103320e0424e4117885e3f0c02981510aa60f340058fe30d661854065812705323b64049842f061e05740968115000623ac08c40b780a6032c07681510aa6) (ReplayFast.packedGroup 6 0x2a401f8005017e028c0008a7b0042232c065800b003d0146416893703c201440ae8d0b089e53f43b587710a020192028c9370652079cba5870122c9007e1e6861b126e445c08585191c82024c0f08677012a017c264400580421d2c054803f079a002c08a80a31bde02fc23c81510d6e02747f1812307ae05c406582991dfe00144b980e4800b0a640658fe30c2a02fc0a886b71bde4b34028927122160014a69839b14f62a742c98471098a04b419f82b6800b205c40c8057148613b400284c307ba007a091c03f079a02a404e8fe30c2a02fc0a886b7001604540518def0a42069c19e8001081236fc07a976316022bec01c8ad7016a1d0c3a08745142a021c10289eb03460574040820f05f2048c27781470655068e0548def0e8a1d0c10f89d7040a02fc051800115ae0544005811504a6088c0d782b9056a1dcc94785e70529027601080a90016045401f83cd017e054435b817101963bfc08580a300d605740d1809304ee3a4c04e41a3815200fc005815102e204541e680bf0d6e032c77f819b9d9a042a035c0cb079a02fc766875d01261ff4a69806a82e3232c01f40218152002c01e8021009e012c00580a9022a00fc05181710a421ce41e688cb0196186c19d80bf102203fc26b8465033603dc580807907f60aba0cdc6770c7105c605f88110e720f346f7833d0002102453d8ab71196032c30d804701ee03fc07682151602135c0b88a0700e20d7c20380ab036a18ec33986770216066c195941a8337032c2848092830f205c2f581348297283455c93bf02370e443c5410d884a3f4a014c82d005103d619e84090295036e7c880990d7a311a04dc3c5013500b635e809915f628cc06d400b801e235405f800b03d6153c017800302320b5419d83cd0e8203d4065861b01d62bec03c400b8a9e0b5401680f511aa032c08683cd0c3600bc08c833b0cbe282c07d80930016027408580df02b903ee0178119079a04ec085857702ba1efc07d410d879a02fc0a886b70196186c017800302320cec3a587410cbe069407b8a7b15122c0413b816500e2024c2b684191d9a068a07dc32f0ef2095445140f59196153a04ec33b08f5025e3d0879f17a100b646a854f005e000c12680a3004224cc027803d013a057401687950216182433980538b9a150c396402d91aa02fc04b81eb024e153c0178003049a0464051833b00420f34027803d1196032c30d802d01fe4ad407b8047155227f426b8a0b158e083431c849b2532063c02981e4812f23542a7802f00060934051804f013a025c0ae409d86760f341098797093e011a04bc8d50a9e00bc0018119004224cc1e6804f014637bc05f8707007a189406f832f02161e54b5e82f514f62adc2188bf3012e2c040ce807901320fec360974b0366232c04981d90a12032a04bc8d50a9e00bc051824d06760f3424f80f680a737bc33b86730126042ca3b8228808f43cc07d402383360302010c023009623540a8804f0a9e0f3405f8023022a1ab45828aa316062b6c5808aad15f6204435b80a31bde00f43128021024e07ac90c820d00a6046419d802d1e76141c08686230c4207cc102899f147a01ec04b87170bda011a029c1150fb205441e680bf0d5a2c145518afb14662c0c56d8b0115722ab440886b728160b3c465829902ca3a642c984c514ba2eaa010c8d5007a013c051854f0046045405f881102a20f343568b0100a62bec5198b0315922b6c5568def0c4a5d5496d940b041a008408c83cf030d008605f8151079a1ab45808aad25b6083455c8b0315b620441678ea928165d5439c847915f628cc35b8def0c4a1f6401088cb0196059430d819f1756131407b809d081500862f780f509ba0082011c8d50a9e00bc1268151005e000c05f80a3079a1adc19d849f0235004600880228253004409440e58022039201ac011006904460088110834b004424e400b801607420d1c0110919021e0088086833f00446ea412f802204ba03fc00b00fd018e0058062833b0044459419980220e620cbc01107f1064600883ec82e700440b9407d802201f20b2c00b02c9062e00885468313004429441878022129a0bfc01112d105f6008844682ef004413941718022086a00fc011003d0086008802082df004493a416d8022191a0b4c011114d059e008830681670044059416380225a120abc0110841052e008824080db0044036414980220fa20a2c0111c55050e00896de828300441564137802222a209ac01118c104c600897ba825b0044a0c412580223c1a091c0111da10486008828082370044a0b411780224e6a089c01126b5043e00892c4821b0044945410980223f22083c01124f1041600891a88207004466240ff8022483a07dc011138503de00889d081db004446240eb80222712071c011147503860088f5681b7004434e40cd80221faa060c0110d3102fe00583aa817b00441f040a18016210204cc01111fd020e00887e480f30044480407180222412034c7e706660cdc3804055802206cc1a789e7034900f601e80a9009e0024025801100160eac7f183cd0c2a1ce408a881101460cec4f889c3241e25bc68792db054a4ac2016c011049a00b2029c419042a486201ec00b002202a41d58fe3014600f4001824d007e0f3419d80348093004444b40398022106c36880bd048100ce02b81b314d6))) (q (q (ReplayFast.packedGroup 6 0x5840778465038101f605f803d03a20f340a886b703a60a64065861b009e00bc08c874100fa05743cb80a902b605d404981391cee0f740cf40a9817e00f41e681510d6e032c30d800302c203dc0238a890422081c0cf855d02c901f601e81d3053207441e680cb0c3600bc08c87410152058403e803b0349074e46581d1807a00220e7cac9050a020a0a4c285029103ae01e8dee817f00f405f405b9efe03aa01ec03d00b63ee2096c13d01e600fa075c0ef0976550c196814f02120354812405f80be03ac09641cb81ca1efc02183a11086035401b41c981de05d423280d9034e288c08441bb81de05d423280d9021a3e1c0dd41c3abd2069a069c17501b2040a05bc4610546069a05ac3fb0051025606981c3023d00f64688095007a012a042c117010900f666b81550f3200f2042c0851d1100c628e803080831a0430480411086077439b4095812a02d4031825e800302dc0004041808200020e3c64d0001071624980008387138c00041c184ca00020aac155000106ee2738000823f047c00041b9995200020dbc3a3000106c69a68000835f0ef400041ab844a00020d4c6550001069e93d800083474e34000419daa1a00020a6c14d0001064e1ac8000830f171400040c7818e00020adc15b000105ee192800082eb36240004171898200020b6c6eb000100ee01d8000800b0014177416b9a2600020b4c005052d054e9068000829708cc0004147a7d2000201bc037000105160bd8000827f52fc000413da67a0002096d33f0001048e82980008237488c000410f8c22000206ac0d50001034e069800082130dcc000410386de000207ac42b000103ce216800081df108c00040eb845a0002072c22b000103461dc8000819f0efc00040bb8776000205ac09503c502b6b388000802b00041dd8423079a3624232927b1446054c1ba84b5019e075400a40a980020cbc2118d8908ca24d4b4140a382d6000204bc001008e03ac1018a6d2ed20dd202dc8d500b62eb404ac001012e016e00088d500b602540638cad104d025646a80a30151016e000805b00762b8a02dc8d5071e025437c805b03c5026e5368d7111ce03aa04ac001012a026c46a40958002235406380a90002031c04a40a99cd64622051c00100762a6204dcbad012f04f404b88d0812b04f454c4091ac620002028c6c300a101d6000802500e9022e4508000810f0c9c26c4085836a4eba035cd99000100e6a2e87690b4e00e2029c9330c121a04029406380021efc574405baa1e000202bd6c50001014620680708087379c000403f8a06017c415800d000222743b8822b00c900f63d08bde8073589409f850480530db4000400f87ca0002005c001044e087402d4005869a00060058001007e0f3416a82bb015202fc6f7812703d6045419d8005007a3f8c3a587630d7a066401c8b0116062c1c0a2816d0e861d145068df515b625c405a80bb010e07cc10289cb13a6269c00780290f3a1ddc0d78385277e38fc22c806f01e6107cbd940298e8a010c10c835b0052043a021d43b272600a642a806e801f205c40c8366800b02a40058115007e0014025879b0102042c88b849500d60542002c03f05aa02a419d800b022a00040938def017e0aec1e681710196186c007804f000a2c045818a01141a293455c80f715b64e741a5849b25321d0c3a282030052042c28c82f300860da40ed80a713aa09449df82190efe4e4a021c10b0406013c08a80bf0ffa205c40c877100a2024426b89d705ee17944bd80430a7900a694c833b093637bc05f85010ede1dc43e287fd02ba043c128885503b50016054803f05aa02fc00081270016045419d83cd02e2032c30d800f009e07ac6f782bb0212040c042819d0ffa205c0de81b313aa00a40858519000a1d0c3a281f501de014475a89fd19b637c412786e10cad0146101821901a21daa002c0f7026e28b40024029815200fc1e680bf0002049c16a800b010a1adc0a881150676032c30d800f222e013a007c739001e0eda010c84f100205245f98f8d051d007e39c8913001f03ac57d40058e56064c0ba81b48003003c054803f079a002c08a80a3017e008400288cb0196186c19d800102324ad40838ab702ba035c085809b222e014435e8fe2800302a4002803f000211941e680211196032c30d8937014602fc005810d003e3f8c35e805103c200a403185430666015c25d8065084e527491b808a80c721a488140578d02078449b85430e6101467f1833b0196024c71880e914da336c6f884f501d500a605480a30676119449b800b022a07841e280730136109c08592370f36018a00fc001007e02a400280a30676008446580cb001600a41e6861b003e445c541826b1426014404a4029807e02a405f80a306760f3446580cb0c361c1c00581151bde11e488b8029021602543cd801f012629ec54180e91b1a05a407189b314264efc084819d0e8a1dfc02b86c1030d015e19d81b5037a27240fa81cf015900060548521000a015c0008fe2813b3e3408d40018152028c19e80bf081200fc46580cb079a1af453a80930002282c00581151bde06649598dbf01ea1d0c3a28b0115f602d41028a15013a057404082431a16116c22e832b029502763a280a91bde1d0c0f989d3040a02fc051800115ae002c08a8253013606bc111810b056a0da414a928e80af) (ReplayFast.packedGroup 6 0x9600081590051005e01e8003017e03ac1e6815d0486010c7f1852f0196020423c81510532005c049839f01d209dc67f8a7f150637d4959815712da284c07093db27fe05a200bc03d000600043a5808102ba0f3423c810101760094077817508ca02dc0d5819300be040c052833300ba12d40ea8016804b00f405f81511fc61af430d852102c201b401280db006a534c0168b010e8a29ec54e911b14e204cc15b8e82804b00f40758003017e01b47f186bd1032205c01287450522067c5448a39146e29c46fa8a9d160a05bcbdc4043807a000c05f80eb0196186c23c91171d9a054414c80930d6e39dc1cf80e914f62a0c6fa8cff29a6284c54f8819102e4ffc0d681690751009600180bf01d6205c40c87fd0c2a1adc0bf819901ee213442b840d15121fcc0da856700f6030200ac03d001e057412181d1079a013c39c88cb0196186c0198025002a024c1cf80e9037603b200ac003000200f405f81d1079a003c02787391196032c01980251fc61af430d88110102005405d816102ee011c57d8203016a01c2012c03d079a186c0ae8243004a015c1354025807a0f3430d8673004a05b40d8806101260e7c07480ed08ca0432019c003017e00f400080cb009e20441e681510d6e00bc0978093002a0582007c1d1006600f405f800f1fc60f3435e80e501a200a40e383fb0156237c1d44041807a02fc0e883cd0196186c068803b00ea3f8c35e804101de034a020c003007a02fc39c881102c205dc04b8afb27cd00ce0008003017e00f402787391022012c06881d1079a232c065861b0066042c02c807f011a14647f18057012601340748e411bae29ec11c8aab270a09fa019c003017e00f4065881101a20f3401d8093005e054403a8fe30d7a00d404c8161160203bc538816a805f000c05f86ad1f5a09da00cc001007a02fc219810f004e05840434003800200f408a4001807a07441e6802f0232000c02d81d30196186c01980530032024c02080430a420004135897d0279010e05f80eb007a3f8c35e861b024e1d04201807900922c045818afb160e02e40578a711bea03dc564817d01ce35441a4885b0442098c14485710199010601e801900a600cc0e981d100ee24cc01781190e82000c1e687bf01ca02240b08043011634e441a803710da061405689230495006601e80bf00a63f8c01981d1079a074c065861b00ee24cc02d8127005e04643a0800300aa0574020810b0a321e8ca29857706ba026c55e834515f64ac49cb801900f2105415f405580c600ca029c03d00ee00cc88b810b03a20f340e980cb0c36016c093802f02321d0403e809301fa03a408e818b02ba072c2904033817e00f407581d1079a074c065861b00ee016c093802f02321d04001804f00663f8c35e80c900aa014c04980fd01d202241a380a7160229c45068df5028218b480092dd1aa20cc42708180814f00f405f8fe30d7a0262044c03d017e021e01a8fe280ab02fc01e80eb079a3f8c35e861b024e04643a0800302ba1e5c061824300aa2c045568a0d157203dc79d8bf31a961e241a3834509c2029c12284590715015604c80be806700f405f80eb009e07441e681d30196186c03b870700b6049c01781190e82000c43a807d012603a402a808702161e5428c81111c820d1c1ae834514f62aa457d8a49158a4c8c038818f082a105c019405581d602fc01e81d1005e04643a083cd03a6032c30d805b024e01f407e809301d2062c02780030d861b04043810b0f2a14640888e411bae0d1c1ae834514f60dfc1248aa914522b1402a93751e76063c20a82b909ba121c0df8262810f074403b893300b6022203ec05700ef00f405f805b024e0744017800302320f3443a81510d6e01dc3a581d301960a6430d94d314f62a74971810b00fa3b347f180db07264fbc20f8b010ae229c41c48e8280fb00f414c81511d3e024a03bc0bf007a03ac0e883cd02a21adc01781190e82000c43a804f01322c045818b0514e22b24551818f00ee3f8c30a92f303a6032c22293ef028229a203bc0bf007a07440178003079a054435b805b01322c046fa812703a6032c39792e301260674085405b807a074401783cd126a01f4063815d00b6074c065861b00ee02a40b0815b01de05d423281a704d603640d1814b1eaa021c15440a9807a01f4063815d00b607440e980cb079a186c03b802f02320b0c07d8a0b015101de01e8057222e024c08e810a80b700f403e874b08f20744017800302320f3443a81d300ee016c06f815b01de05d423281a701b2053c08440df807a02fc0758fe30196186c14c81510d6e1d04290816102ee06447248163028603dc0c4806d15f62a6c28f8389151203c402880710e260dac19a405b807a07440e9807d018e057449a802f0232037c0b0815b02ea119402d81a681bf0f3405f803d0196186c3a092b5034a282c76680a988f6024a03bc0772fd101f605f803d03a200bc08c874100060f340e980cb0c3601f40548fe30d7a032409d80df012605740748243073e0724076c03d0a4205849ff8a1301d902a601e81d100fa0f340e980cb0c36013c49a802f02321d0400181b7012602a40ae8797023a042c3398609090205b431c8709001a135c09f82cd05ae03fc01481c302c102a601e81d30196074403e809301d20f3430d8935005e046406f810b0222)) (q (ReplayFast.packedGroup 6 0x2400d83cd07ae049c0ae8317018602047f187fd1032205c0078707002200540d9801700260d4453689db14524ac496f8e88802f00f400180091fc60014093884d10aa215c3f9856703b200641b2897115190056001803d017e0014093815d062e030c0048fe3022e4b0c90e4011800200f405f800301d6057404080050186060c1eb81d11196003c38388171032032c004801b079a3f8c093801100260d4457d89db0109004e001803d01d6090c0028127062e115c0098a0d15723a6c3c5809d0be5004e01e80bf01d6000c002812708ae00247f186bd15122b645808887022e004a008c03d000603ac3fe800503a2232c06580090036057412180c30102213442a88570fe6159c0088015141a2ae4090838b11820d141c88788802b00f405f80eb000607441e68005018600247f181271512059c00c832a802300f407580bf0006215c42a881710320014061808102ba00247f1812708b201bc0ec81b512ea045c0228b0113be3a22007c03d01d6000c05f88171032032c0048fe3079a1af4002812702a20a640078173037a06cc4bc89b5008a3a244ee819702520634380400d817e00f400380091fc61f1403581b90ffa135c0e883cd0d7a02645808a7123350026000803d01d6000c05f8007000a049c00481190016057401381af0216024c0e883cd03a60034065400b817e000401e8003023210cc00288eb024d002605f8001007a000c0038005024e0024005815d03060204061831704860044085806502e2017406a80f3006e047c101815104b22b847364011807a001400381271d9a140404991910196023c1e6800f222e0542007c3b5017d002e01e80010012001c00280e5035e024c005810b001e074446580cb0022148409681c5005203540b8803f246e018413a974d014500460758003007a02fc002812705e62c049c5400f800200f40e8800f0799002e3e285010371002601e80bf0002001c00287fd0012060c0058011012a04b4032815f02e211a40c3400b817e00f40038005024e05440e883cd1e7a1adc39780170336024a004c03d01d6000c05f881710321ff40038005024e03940d7806b02361dc404980fd02161e3c26b81d1079a232c065861b01d214641798e4122ee28b453f887d10ee17945278d1d06ca487429f878b04920072003c00101d600f405f8003000a049c02780090096204439c83cd002a0f5c0058fe30d7a00d40898099068e0d1427084e916022c0c57d821f000e2ae456d8ac92eaa28cc4f78a5f059e098c00c8575109e12c40104019817e1af430a802325dd002e000803d01d6000c05f8009079a0014093801f0232074c065801900ae024c005810b001b0734179843480170004001803d017e03ac0278811000a049c00f8119109e05e40ae81d3003219cc2978009079a032c30d8739009605b4005800d056200945558d8d01c62bc401589d6804b000401e8003017e03ac00a80f5009e20440028127003e046442781d300321c1c050873900962adc56b82cf00ce474c185810505b6073c581401f8002000c01e8625002a013c39c804b000a049c0e980cb003e05740618317048600940168203028a03d4079800d00ae042c12e8092805b02fc00188110eb236dc12c4025800200f405f800301d600241e680cb0c36013c39c88110096054400b829902561adc1cd8207025e044c5d584c5068e102a00fc001007a000c05f80eb00120f340e980cb0c36013c39c88110096001409382530032015c04980fd01d2007c085851905e602cc6eb8a2d16020d741bf943b00562aa44eb8af0803f00f40e98019002a0024002867300ae05b4006829d01ea08dc1fb83f10a865c342358919235500660018001017e00f400483cd0196186c0278811000a049c0a8807f0532067435b8ed901250056000803d017e000c0758009079a013c408804b000a049c29081611226100c22894fb003e2c045818afb02622ab455c8adb142a350416780bd03e207ea009c1b5018a06842da80c0802300f400080bf0a0219cc21981a902da0032007c8cb00fd001600080bf000600f40e8800f086604643a0884f000a0044085801308ca035c0d38ab7050a2b140414013807a000c085879b109e1d041e681611196032c30d8136802302fc0008003007a04643a08433079a00640ae8081093e0052002c0bf007a000400781190e8210cc0e883cd0096074c065861b002624dc00a815d000a034400880ef08ca069caab805900e607fc0a7881e802b000c01e884f0e82041c74d8161156e11940d38ac50291004605f8001007a0744007843302321d040e98013009601040274005800200f405f800303a20f340e980cb0c36012c027800f0232213c3a084330a4205840bb80f70022011c57d8ac7051a0a2402881250ada0012009c001007a032c02783cd02a201fc019802f0076024a007c001007a07441e6800f02ba00540e980cb0c36004c0858065023a05ec04980bb0246005c49b805703c20534048882b0071005e01e80bf0162000a009c003007a0004065874b02ba090c04083cd0a5e010c7f18017126e0094049801301de119405b810d00d1004e05f80eb007a000c074839f0d7a186c121852101da4ffc3a287431416283c5088d7100262b6c51a8e83040a4b746a882b70656098c07c8597061a220a012c9370176078401283b3027d) (q (ReplayFast.packedGroup 4 0xc002812700123f8c005810b0f36000400681d1000e0f340ae80c30d7a02645808b0314e2277c56d8e8905fe14dc8cd400d807a02fc00180010016042c3cd80091fc604640e8884f079a185435e8099026a2c045388ab908c63ae2003c03d017e001c072800100123f8c0e883cd0c2a1af404c8b0114e20034067814708e6054a006c0bf000603ac01e81d1079a000400280091fc61af404c8b010016042c093809305e63cf2000c001000602fc01e800b02161e6c0048fe3000e001409387fd001a057406181d100ca0c5c12183cd0ed61da435e820309ae09644ee8d71233500360018001017e00f4075800708661ff4005810b0f3600247f180e50ee2135cb1281d1079a1af43f9884d1196032c28c919b076229b43708d451be23dc431580dc8017000401e80bf000603ac0048fe3000e1d2c00281270a5e0034219811900161d040ae8155012603f40e883cd0c2a1af401a8099068e0d145808b03160e29c45648971031e04942b8856d040a0adc037863328760afc04f400d807a000c05f80eb0a5e00247f18005024e00340ae80810186090c0e883cd11961af4065800f01322c045818a0d15722b6c17f8195071a16ec00881db04a200d40188788802300f4002812708b20c02007c001007a03ac05f8003000a060c0e888cb0196) (ReplayFast.packedGroup 0 0xbf007a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466245 : (runProg 6 (evenMask 217) (s2466245,get4 s2466245 0) p2466245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  intro h27 h44 h51 h58 h63 h64 h110 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466245 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2755,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3566,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1484,Z4077,Z1484,Z1484⟩,Z2045⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2881 u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z3722,Z1002,Z1002⟩,⟨Z1595,Z4149,Z1595,Z1595⟩,Z2267⟩,⟨⟨Z527,(R (R Z3180 u58 58) u64 64),Z527,Z527⟩,⟨(R u71 Z1152 71),Z3876,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1733,Z2424⟩,⟨⟨(R u70 Z664 70),Z3373,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1336 27),(R Z3978 u63 63),(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z1886,(R u51 Z2610 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2780,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3598,Z876,Z876⟩,⟨Z1506,Z4094,Z1506,Z1506⟩,(R u57 Z2081 57)⟩,⟨⟨Z391,Z2899,Z391,Z391⟩,⟨Z1043,Z3761,Z1043,Z1043⟩,Z1621,Z2301⟩,⟨⟨Z564,(R u123 Z3255 123),Z564,Z564⟩,⟨Z1193,Z3919,Z1193,Z1193⟩,Z1768,Z2468⟩,⟨⟨(R u7 Z706 7),Z3413,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1384 27),Z4007,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u6 Z1925 6),(R u51 Z2656 51)⟩⟩,⟨⟨⟨Z161,Z2800,Z161,Z161⟩,⟨(R u51 Z905 51),Z3635,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨Z1526,(R Z4112 u63 63),Z1526,Z1526⟩,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨Z443,(R u57 Z2927 57),Z443,Z443⟩,⟨(R u6 Z1076 6),Z3794,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2337⟩,⟨⟨Z587,Z3305,Z587,Z587⟩,⟨(R u57 Z1226 57),Z3941,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1824 u44 44),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z749,Z3462,Z749,Z749⟩,⟨Z1416,Z4027,Z1416,Z1416⟩,(R u7 Z1974 7),Z2687⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2836,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3675,Z978,Z978⟩,⟨Z1562,Z4130,Z1562,Z1562⟩,Z2250⟩,⟨⟨Z474,(R u123 Z3086 123),Z474,Z474⟩,⟨(R u7 Z1116 7),Z3832,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2393⟩,⟨⟨Z622,Z3323,Z622,Z622⟩,⟨(R Z1293 u58 58),Z3959,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1849,Z2579⟩,⟨⟨Z784,Z3512,Z784,Z784⟩,⟨Z1450,Z4045,Z1450,Z1450⟩,Z2013,Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3572,Z850,Z850⟩,⟨Z1488,Z4081,Z1488,Z1488⟩,Z2054⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2885 u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3737,Z1013,Z1013⟩,⟨(R Z1609 u64 64),Z4158,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2271⟩,⟨⟨Z538,Z3199,Z538,Z538⟩,⟨Z1158,Z3881,Z1158,Z1158⟩,Z1743,Z2437⟩,⟨⟨(R u70 Z676 70),Z3380,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z3982,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z1895,(R (R u51 Z2618 51) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3614,Z884,Z884⟩,⟨Z1511,Z4099,Z1511,Z1511⟩,Z2126⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2904,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1053 u69 69),Z3775,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z569,Z3291,Z569,Z569⟩,⟨Z1200,Z3925,Z1200,Z1200⟩,(R Z1796 u115 115),Z2479⟩,⟨⟨(R u71 Z720 71),Z3425,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1388,(R Z4013 u63 63),Z1388,Z1388⟩,(R u70 Z1941 70),Z2660⟩⟩,⟨⟨⟨Z187,Z2804,Z187,Z187⟩,⟨(R u51 (R u27 Z916 27) 51),Z3652,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,⟨Z1531,Z4116,Z1531,Z1531⟩,Z2183⟩,⟨⟨Z453,(R u123 (R u121 Z3028 121) 123),Z453,Z453⟩,⟨(R u70 Z1089 70),Z3806,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),Z2342⟩,⟨⟨Z599,Z3309,Z599,Z599⟩,⟨(R u57 Z1234 57),Z3945,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1831,(R u57 Z2506 57)⟩,⟨⟨Z758,Z3470,Z758,Z758⟩,⟨Z1420,(R Z4031 u63 63),Z1420,Z1420⟩,(R u71 Z1988 71),Z2691⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2847,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z3691,Z985,Z985⟩,⟨Z1570,Z4135,Z1570,Z1570⟩,Z2254⟩,⟨⟨(R u27 Z484 27),Z3096,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1124 7),Z3839,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,Z2410⟩,⟨⟨Z633,Z3331,Z633,Z633⟩,⟨Z1307,Z3964,Z1307,Z1307⟩,Z1857,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z790,Z3519,Z790,Z790⟩,⟨Z1457,Z4050,Z1457,Z1457⟩,Z2022,Z2724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3578,Z858,Z858⟩,⟨Z1493,Z4086,Z1493,Z1493⟩,Z2062⟩,⟨⟨(R u1 Z370 1),Z2889,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3750,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1613 u64 64),Z4162,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2276⟩,⟨⟨(R Z551 u44 44),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1174,Z3904,Z1174,Z1174⟩,Z1748,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3386,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1376 27),Z3991,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u6 Z1909 6),(R u51 Z2648 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2788,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3619,Z894,Z894⟩,⟨Z1516,Z4103,Z1516,Z1516⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z427,Z2908,Z427,Z427⟩,⟨Z1057,Z3782,Z1057,Z1057⟩,Z1630,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z576,Z3296,Z576,Z576⟩,⟨Z1210,Z3931,Z1210,Z1210⟩,Z1800,(R Z2484 u110 110)⟩,⟨⟨(R u71 Z727 71),Z3437,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1392,Z4018,Z1392,Z1392⟩,(R Z1952 u110 110),Z2664⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2809,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3658,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,⟨(R u27 Z1535 27),Z4121,(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z460,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z460,Z460⟩,⟨(R u70 Z1097 70),Z3817,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨Z607,Z3314,Z607,Z607⟩,⟨Z1275,Z3951,Z1275,Z1275⟩,Z1838,Z2553⟩,⟨⟨Z768,Z3479,Z768,Z768⟩,⟨(R Z1424 u91 91),Z4036,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z1997 71),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z2857 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3710,Z990,Z990⟩,⟨(R Z1582 u91 91),(R Z4139 u63 63),(R Z1582 u91 91),(R Z1582 u91 91)⟩,Z2258⟩,⟨⟨(R u27 Z493 27),(R u57 Z3111 57),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1130 7),Z3861,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2414⟩,⟨⟨(R u6 Z644 6),Z3339,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3970,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1869,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3531,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4054,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2033,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2768,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3593,Z868,Z868⟩,⟨Z1499,Z4090,Z1499,Z1499⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z379 1),Z2893,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3757,Z1035,Z1035⟩,⟨Z1617,(R Z4166 u63 63),Z1617,Z1617⟩,Z2297⟩,⟨⟨Z557,(R u123 Z3244 123),Z557,Z557⟩,⟨Z1184,Z3913,Z1184,Z1184⟩,(R u51 Z1754 51),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3405,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1380 27),Z4000,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u6 Z1920 6),(R u51 Z2652 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3627,Z898,Z898⟩,⟨Z1520,Z4108,Z1520,Z1520⟩,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨Z434,(R u57 Z2923 57),Z434,Z434⟩,⟨(R u6 Z1069 6),Z3787,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,Z2333⟩,⟨⟨Z580,Z3301,Z580,Z580⟩,⟨Z1215,Z3935,Z1215,Z1215⟩,(R Z1820 u44 44),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z735,Z3445,Z735,Z735⟩,⟨Z1412,Z4022,Z1412,Z1412⟩,(R u7 Z1967 7),Z2673⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u51 Z2818 51),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z973,Z3665,Z973,Z973⟩,⟨(R u27 Z1540 27),Z4125,(R u27 Z1540 27),(R u27 Z1540 27)⟩,(R u123 Z2202 123)⟩,⟨⟨Z469,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),Z469,Z469⟩,⟨(R u70 Z1103 70),Z3828,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1694,Z2384⟩,⟨⟨Z613,Z3318,Z613,Z613⟩,⟨Z1283,Z3955,Z1283,Z1283⟩,Z1842,(R Z2563 u58 58)⟩,⟨⟨Z775,Z3496,Z775,Z775⟩,⟨Z1431,Z4040,Z1431,Z1431⟩,(R u71 Z2003 71),Z2700⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2863,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3716,Z998,Z998⟩,⟨Z1587,Z4144,Z1587,Z1587⟩,Z2263⟩,⟨⟨(R Z521 u91 91),(R u57 Z3124 57),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1144 71),Z3868,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2419⟩,⟨⟨(R u6 Z651 6),Z3353,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1327 27),Z3974,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z1880,(R u51 Z2600 51)⟩,⟨⟨Z814,Z3547,Z814,Z814⟩,⟨(R (R Z1480 u89 89) u125 125),Z4059,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2039,(R (R Z2751 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3568,Z845,Z845⟩,⟨Z1485,Z4078,Z1485,Z1485⟩,Z2048⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2882,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z3724,Z1003,Z1003⟩,⟨Z1598,Z4150,Z1598,Z1598⟩,Z2268⟩,⟨⟨Z528,(R (R Z3181 u58 58) u64 64),Z528,Z528⟩,⟨(R u71 Z1153 71),Z3877,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1736,Z2430⟩,⟨⟨(R u70 Z667 70),Z3375,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1339 27),Z3979,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z1889,(R u51 Z2613 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2781,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3602,Z878,Z878⟩,⟨Z1508,Z4095,Z1508,Z1508⟩,(R u57 Z2083 57)⟩,⟨⟨(R u65 Z396 65),Z2901,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3762,Z1045,Z1045⟩,Z1622,Z2302⟩,⟨⟨Z565,(R u123 Z3256 123),Z565,Z565⟩,⟨Z1194,Z3920,Z1194,Z1194⟩,Z1773,Z2469⟩,⟨⟨Z709,Z3415,Z709,Z709⟩,⟨(R u27 Z1385 27),Z4009,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z1926,(R u51 Z2657 51)⟩⟩,⟨⟨⟨Z162,Z2801,Z162,Z162⟩,⟨(R u51 (R u27 Z907 27) 51),Z3641,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,⟨Z1528,Z4113,Z1528,Z1528⟩,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨Z448,(R u57 Z2928 57),Z448,Z448⟩,⟨(R u6 Z1077 6),Z3801,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2339⟩,⟨⟨Z590,Z3306,Z590,Z590⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3942,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1825 u44 44),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z751,Z3465,Z751,Z751⟩,⟨Z1417,Z4028,Z1417,Z1417⟩,(R u7 Z1976 7),Z2688⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2840,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3677,Z981,Z981⟩,⟨Z1563,(R Z4131 u63 63),Z1563,Z1563⟩,Z2251⟩,⟨⟨(R u27 Z477 27),(R u123 Z3087 123),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1118 7),Z3833,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2395⟩,⟨⟨Z625,Z3325,Z625,Z625⟩,⟨(R Z1294 u58 58),Z3960,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1850,Z2580⟩,⟨⟨Z786,Z3514,Z786,Z786⟩,⟨Z1451,Z4046,Z1451,Z1451⟩,Z2016,Z2721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z852,Z3574,Z852,Z852⟩,⟨Z1490,Z4082,Z1490,Z1490⟩,Z2059⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z3739,Z1019,Z1019⟩,⟨(R Z1610 u64 64),Z4159,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2272⟩,⟨⟨Z548,(R (R (R Z3205 u110 110) u122 122) u125 125),Z548,Z548⟩,⟨Z1163,Z3897,Z1163,Z1163⟩,Z1744,Z2439⟩,⟨⟨(R Z682 u110 110),Z3382,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R (R u27 Z1347 27) u59 59),Z3983,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R Z1900 u69 69),(R (R u51 Z2619 51) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2785,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3615,Z886,Z886⟩,⟨Z1512,Z4100,Z1512,Z1512⟩,Z2135⟩,⟨⟨Z421,Z2905,Z421,Z421⟩,⟨(R Z1054 u69 69),Z3776,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1627,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z570,Z3292,Z570,Z570⟩,⟨Z1202,Z3926,Z1202,Z1202⟩,(R Z1797 u115 115),Z2481⟩,⟨⟨(R u71 Z721 71),Z3432,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,(R Z4014 u63 63),Z1389,Z1389⟩,(R u70 Z1944 70),Z2661⟩⟩,⟨⟨⟨Z188,Z2805,Z188,Z188⟩,⟨Z925,Z3653,Z925,Z925⟩,⟨Z1532,Z4118,Z1532,Z1532⟩,Z2185⟩,⟨⟨Z454,(R u123 (R u121 Z3037 121) 123),Z454,Z454⟩,⟨(R u70 Z1091 70),Z3808,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1656 1),Z2343⟩,⟨⟨(R Z601 u5 5),Z3310,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),Z3946,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1833,Z2541⟩,⟨⟨Z760,Z3471,Z760,Z760⟩,⟨Z1421,Z4032,Z1421,Z1421⟩,(R u71 Z1991 71),Z2692⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z2853 u115 115),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z3696,Z986,Z986⟩,⟨Z1575,Z4136,Z1575,Z1575⟩,Z2255⟩,⟨⟨(R u27 Z486 27),Z3098,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1126 7),Z3840,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1715,Z2411⟩,⟨⟨(R u6 Z635 6),Z3333,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z3965,Z1312,Z1312⟩,Z1858,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z791,Z3521,Z791,Z791⟩,⟨Z1462,Z4051,Z1462,Z1462⟩,Z2023,Z2725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3579,Z860,Z860⟩,⟨Z1494,Z4087,Z1494,Z1494⟩,(R u57 Z2067 57)⟩,⟨⟨(R u1 Z373 1),Z2890,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3752,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1614,Z4163,Z1614,Z1614⟩,Z2278⟩,⟨⟨(R Z552 u44 44),(R (R Z3210 u110 110) u122 122),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1176,Z3906,Z1176,Z1176⟩,(R u51 Z1749 51),(R Z2457 u44 44)⟩,⟨⟨(R u7 Z694 7),Z3388,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1377 27),Z3992,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u6 Z1912 6),(R u51 Z2649 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3620,Z895,Z895⟩,⟨Z1517,Z4104,Z1517,Z1517⟩,(R Z2142 u58 58)⟩,⟨⟨Z428,Z2909,Z428,Z428⟩,⟨(R u6 Z1060 6),Z3783,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,Z2330⟩,⟨⟨Z577,Z3298,Z577,Z577⟩,⟨Z1212,Z3932,Z1212,Z1212⟩,Z1802,(R Z2485 u110 110)⟩,⟨⟨(R u71 Z729 71),Z3439,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1393,Z4019,Z1393,Z1393⟩,Z1958,Z2665⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2810,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3660,Z951,Z951⟩,⟨Z1536,(R Z4122 u63 63),Z1536,Z1536⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z463,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z463,Z463⟩,⟨(R u70 Z1099 70),Z3823,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨Z609,Z3315,Z609,Z609⟩,⟨Z1277,Z3952,Z1277,Z1277⟩,Z1839,Z2557⟩,⟨⟨Z769,Z3488,Z769,Z769⟩,⟨(R Z1425 u91 91),Z4037,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z1999 71),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z2858 u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z994,Z3712,Z994,Z994⟩,⟨(R Z1583 u91 91),Z4140,(R Z1583 u91 91),(R Z1583 u91 91)⟩,Z2260⟩,⟨⟨Z496,(R u57 Z3112 57),Z496,Z496⟩,⟨Z1132,Z3865,Z1132,Z1132⟩,Z1721,Z2415⟩,⟨⟨(R u6 Z647 6),Z3341,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3971,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1874 u5 5),(R u51 Z2595 51)⟩,⟨⟨(R u1 Z802 1),Z3540,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4055,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2034,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2770,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3594,Z872,Z872⟩,⟨Z1500,Z4091,Z1500,Z1500⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z382 1),Z2895,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z3758,Z1037,Z1037⟩,⟨Z1618,(R Z4167 u63 63),Z1618,Z1618⟩,Z2298⟩,⟨⟨Z560,Z3245,Z560,Z560⟩,⟨Z1186,Z3914,Z1186,Z1186⟩,Z1757,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3408,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1381 27),Z4001,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u6 Z1921 6),(R u51 Z2653 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2794,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3629,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨Z1522,Z4109,Z1522,Z1522⟩,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨Z437,(R u57 Z2924 57),Z437,Z437⟩,⟨(R u6 Z1071 6),Z3789,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,Z2334⟩,⟨⟨Z583,Z3302,Z583,Z583⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3936,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1821 u44 44),(R u57 Z2493 57)⟩,⟨⟨Z739,Z3446,Z739,Z739⟩,⟨Z1413,Z4023,Z1413,Z1413⟩,(R u7 Z1968 7),Z2684⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u51 Z2819 51),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3666,Z975,Z975⟩,⟨(R u27 Z1545 27),Z4127,(R u27 Z1545 27),(R u27 Z1545 27)⟩,(R u123 Z2206 123)⟩,⟨⟨Z471,(R u123 Z3083 123),Z471,Z471⟩,⟨Z1105,Z3829,Z1105,Z1105⟩,Z1695,Z2386⟩,⟨⟨Z616,Z3319,Z616,Z616⟩,⟨Z1286,Z3956,Z1286,Z1286⟩,Z1846,(R Z2565 u58 58)⟩,⟨⟨Z777,Z3508,Z777,Z777⟩,⟨Z1434,Z4041,Z1434,Z1434⟩,(R u71 Z2004 71),Z2703⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2869,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3718,Z999,Z999⟩,⟨Z1589,Z4145,Z1589,Z1589⟩,Z2264⟩,⟨⟨(R Z524 u91 91),(R Z3129 u63 63),(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1146 71),Z3873,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,Z2420⟩,⟨⟨(R u6 Z653 6),Z3357,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1328 27),Z3975,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z1881,(R u51 Z2604 51)⟩,⟨⟨(R u65 Z821 65),Z3550,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1481,Z4060,Z1481,Z1481⟩,Z2040,(R (R Z2752 u113 113) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3569,Z847,Z847⟩,⟨Z1486,Z4079,Z1486,Z1486⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z2883 u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z3733,Z1004,Z1004⟩,⟨Z1599,Z4151,Z1599,Z1599⟩,Z2269⟩,⟨⟨Z532,(R Z3183 u58 58),Z532,Z532⟩,⟨(R u71 Z1155 71),Z3878,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1741,Z2433⟩,⟨⟨(R u70 Z670 70),Z3376,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z3980,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z1890,(R (R u51 Z2615 51) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2782,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3610,Z880,Z880⟩,⟨Z1509,Z4097,Z1509,Z1509⟩,Z2117⟩,⟨⟨(R u65 Z399 65),Z2902,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3763,Z1048,Z1048⟩,Z1624,Z2317⟩,⟨⟨Z566,Z3257,Z566,Z566⟩,⟨Z1196,Z3923,Z1196,Z1196⟩,Z1774,Z2470⟩,⟨⟨(R u71 Z714 71),Z3417,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1386,Z4010,Z1386,Z1386⟩,(R u70 Z1935 70),Z2658⟩⟩,⟨⟨⟨Z163,Z2802,Z163,Z163⟩,⟨(R u51 Z911 51),Z3644,(R u51 Z911 51),(R u51 Z911 51)⟩,⟨Z1529,Z4114,Z1529,Z1529⟩,Z2170⟩,⟨⟨Z450,(R (R (R u57 Z2929 57) u58 58) u59 59),Z450,Z450⟩,⟨Z1079,Z3803,Z1079,Z1079⟩,(R u1 Z1647 1),Z2340⟩,⟨⟨Z592,Z3307,Z592,Z592⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3943,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1828,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z752,Z3467,Z752,Z752⟩,⟨Z1418,Z4029,Z1418,Z1418⟩,(R u7 Z1977 7),Z2689⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2841,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3689,Z982,Z982⟩,⟨Z1564,Z4132,Z1564,Z1564⟩,Z2252⟩,⟨⟨Z478,(R u123 Z3088 123),Z478,Z478⟩,⟨(R u7 Z1120 7),Z3835,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,(R Z2406 u63 63)⟩,⟨⟨(R Z627 u69 69),Z3327,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z3961,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1851,Z2583⟩,⟨⟨Z787,Z3515,Z787,Z787⟩,⟨Z1452,(R Z4047 u63 63),Z1452,Z1452⟩,Z2017,Z2722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3575,Z854,Z854⟩,⟨Z1491,Z4083,Z1491,Z1491⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2887,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z3741,Z1022,Z1022⟩,⟨(R Z1611 u64 64),Z4160,(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2273⟩,⟨⟨(R Z549 u44 44),(R (R Z3206 u122 122) u125 125),(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1170,Z3901,Z1170,Z1170⟩,Z1745,Z2444⟩,⟨⟨Z686,Z3384,Z686,Z686⟩,⟨(R (R u27 Z1348 27) u59 59),Z3984,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R Z1901 u69 69),(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨Z88,Z2786,Z88,Z88⟩,⟨Z889,Z3616,Z889,Z889⟩,⟨Z1513,(R Z4101 u63 63),Z1513,Z1513⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z424,Z2906,Z424,Z424⟩,⟨(R Z1055 u69 69),Z3778,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1628,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z574,Z3293,Z574,Z574⟩,⟨Z1204,Z3929,Z1204,Z1204⟩,(R Z1798 u115 115),(R Z2482 u110 110)⟩,⟨⟨(R u71 Z723 71),Z3433,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4015,Z1390,Z1390⟩,(R u70 Z1947 70),Z2662⟩⟩,⟨⟨⟨Z189,Z2806,Z189,Z189⟩,⟨(R (R Z948 u91 91) u115 115),Z3654,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,⟨Z1533,Z4119,Z1533,Z1533⟩,Z2188⟩,⟨⟨Z457,(R u123 (R (R Z3050 u91 91) u115 115) 123),Z457,Z457⟩,⟨(R u70 Z1093 70),Z3809,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1661,Z2345⟩,⟨⟨(R Z602 u5 5),Z3312,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z3947,Z1269,Z1269⟩,Z1836,Z2547⟩,⟨⟨Z761,Z3472,Z761,Z761⟩,⟨(R Z1422 u91 91),Z4034,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z1993 71),Z2693⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2854 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z987,Z3707,Z987,Z987⟩,⟨Z1576,Z4137,Z1576,Z1576⟩,Z2256⟩,⟨⟨Z487,(R Z3104 u122 122),Z487,Z487⟩,⟨(R u7 Z1127 7),Z3841,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1716,Z2412⟩,⟨⟨(R u6 Z638 6),Z3335,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3966,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1860,(R Z2590 u113 113)⟩,⟨⟨Z792,Z3522,Z792,Z792⟩,⟨Z1468,Z4052,Z1468,Z1468⟩,Z2025,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2766,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3589,Z863,Z863⟩,⟨Z1496,Z4088,Z1496,Z1496⟩,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z376 1),Z2891,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z3753,Z1032,Z1032⟩,⟨Z1615,(R Z4164 u63 63),Z1615,Z1615⟩,Z2281⟩,⟨⟨(R Z553 u44 44),(R u123 Z3242 123),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1178,Z3908,Z1178,Z1178⟩,Z1751,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3390,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1378 27),Z3995,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u6 Z1914 6),(R u51 Z2650 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3623,Z896,Z896⟩,⟨Z1518,Z4105,Z1518,Z1518⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z431,Z2910,Z431,Z431⟩,⟨(R u6 Z1063 6),Z3784,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2331⟩,⟨⟨Z578,Z3299,Z578,Z578⟩,⟨Z1213,Z3933,Z1213,Z1213⟩,Z1803,Z2486⟩,⟨⟨(R u71 Z730 71),Z3441,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1394,Z4020,Z1394,Z1394⟩,(R u7 Z1962 7),Z2666⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u51 Z2812 51),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z955,Z3661,Z955,Z955⟩,⟨Z1537,Z4123,Z1537,Z1537⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z466,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z466,Z466⟩,⟨(R u70 Z1100 70),Z3826,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1687 u105 105) u113 113),Z2382⟩,⟨⟨Z610,Z3316,Z610,Z610⟩,⟨Z1280,Z3953,Z1280,Z1280⟩,Z1840,Z2560⟩,⟨⟨Z771,Z3491,Z771,Z771⟩,⟨(R Z1426 u91 91),Z4038,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z2000 71),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2859,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z995,Z3713,Z995,Z995⟩,⟨(R Z1585 u91 91),Z4142,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2261⟩,⟨⟨Z501,(R u57 Z3122 57),Z501,Z501⟩,⟨(R u71 Z1139 71),Z3866,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2416⟩,⟨⟨(R u6 Z648 6),Z3351,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1321 u122 122),Z3972,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1875 u5 5),(R u51 Z2597 51)⟩,⟨⟨(R u1 Z804 1),Z3545,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1478 u125 125),Z4056,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2035,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2771,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3595,Z873,Z873⟩,⟨Z1502,Z4092,Z1502,Z1502⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z385 1),Z2896,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1039,Z3759,Z1039,Z1039⟩,Z1619,Z2299⟩,⟨⟨Z562,Z3247,Z562,Z562⟩,⟨Z1190,Z3916,Z1190,Z1190⟩,(R u51 Z1760 51),Z2466⟩,⟨⟨(R u7 Z703 7),Z3410,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1382 27),Z4002,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u6 Z1923 6),(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2796,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z902 51),Z3632,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1523,Z4110,Z1523,Z1523⟩,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨Z440,(R u57 Z2925 57),Z440,Z440⟩,⟨(R u6 Z1073 6),Z3791,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2335⟩,⟨⟨Z584,Z3303,Z584,Z584⟩,⟨(R u57 Z1223 57),(R Z3937 u63 63),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1822,(R u57 Z2496 57)⟩,⟨⟨Z742,Z3452,Z742,Z742⟩,⟨Z1414,Z4024,Z1414,Z1414⟩,(R u7 Z1971 7),Z2685⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2834,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3668,Z976,Z976⟩,⟨(R u27 Z1546 27),Z4128,(R u27 Z1546 27),(R u27 Z1546 27)⟩,(R u123 Z2216 123)⟩,⟨⟨Z472,(R u123 Z3084 123),Z472,Z472⟩,⟨Z1110,Z3830,Z1110,Z1110⟩,Z1696,Z2387⟩,⟨⟨Z618,Z3320,Z618,Z618⟩,⟨(R Z1291 u58 58),Z3957,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1847,(R Z2566 u58 58)⟩,⟨⟨Z778,Z3509,Z778,Z778⟩,⟨Z1437,Z4043,Z1437,Z1437⟩,Z2005,Z2706⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2875,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3719,Z1000,Z1000⟩,⟨Z1590,(R Z4146 u63 63),Z1590,Z1590⟩,Z2265⟩,⟨⟨(R Z525 u91 91),Z3158,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u71 Z1148 71),Z3874,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1730,Z2421⟩,⟨⟨Z656,Z3359,Z656,Z656⟩,⟨(R u27 Z1330 27),Z3976,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z1883,(R u51 Z2606 51)⟩,⟨⟨(R u65 Z824 65),Z3563,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1482,Z4061,Z1482,Z1482⟩,Z2042,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3570,Z849,Z849⟩,⟨Z1487,Z4080,Z1487,Z1487⟩,Z2051⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z2884 u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1006,Z3735,Z1006,Z1006⟩,⟨Z1608,(R Z4152 u63 63),Z1608,Z1608⟩,Z2270⟩,⟨⟨Z533,(R (R Z3184 u58 58) u64 64),Z533,Z533⟩,⟨(R u71 Z1156 71),Z3879,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1742,Z2435⟩,⟨⟨(R u70 Z673 70),Z3378,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z3981,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z1892,(R (R u51 Z2616 51) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2783,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3613,Z882,Z882⟩,⟨Z1510,Z4098,Z1510,Z1510⟩,Z2124⟩,⟨⟨(R u65 Z405 65),Z2903,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3764,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z568,(R Z3261 u125 125),Z568,Z568⟩,⟨Z1198,Z3924,Z1198,Z1198⟩,Z1777,Z2471⟩,⟨⟨(R u71 Z717 71),Z3424,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1387,Z4011,Z1387,Z1387⟩,(R u70 Z1938 70),Z2659⟩⟩,⟨⟨⟨Z164,Z2803,Z164,Z164⟩,⟨(R u51 (R u27 Z913 27) 51),Z3651,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,⟨Z1530,Z4115,Z1530,Z1530⟩,Z2181⟩,⟨⟨Z451,(R u123 (R u121 Z3026 121) 123),Z451,Z451⟩,⟨(R u70 Z1086 70),Z3805,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),Z2341⟩,⟨⟨Z596,Z3308,Z596,Z596⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3944,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1830,(R u57 Z2505 57)⟩,⟨⟨Z755,Z3469,Z755,Z755⟩,⟨Z1419,Z4030,Z1419,Z1419⟩,(R u7 Z1978 7),Z2690⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2846,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z3690,Z984,Z984⟩,⟨Z1569,Z4133,Z1569,Z1569⟩,Z2253⟩,⟨⟨Z481,Z3095,Z481,Z481⟩,⟨(R u7 Z1122 7),Z3837,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,Z2409⟩,⟨⟨(R Z628 u69 69),Z3328,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,Z3963,Z1306,Z1306⟩,Z1852,Z2586⟩,⟨⟨Z789,Z3517,Z789,Z789⟩,⟨Z1453,Z4049,Z1453,Z1453⟩,Z2019,Z2723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3577,Z856,Z856⟩,⟨Z1492,Z4085,Z1492,Z1492⟩,Z2061⟩,⟨⟨Z368,Z2888,Z368,Z368⟩,⟨(R Z1025 u5 5),Z3746,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R Z1612 u64 64),(R Z4161 u63 63),(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2274⟩,⟨⟨(R Z550 u44 44),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1172,Z3902,Z1172,Z1172⟩,Z1746,Z2450⟩,⟨⟨(R u7 Z688 7),Z3385,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z3989,Z1375,Z1375⟩,Z1905,Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3617,Z892,Z892⟩,⟨Z1514,Z4102,Z1514,Z1514⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z425,Z2907,Z425,Z425⟩,⟨(R Z1056 u69 69),Z3780,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1629,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z575,Z3294,Z575,Z575⟩,⟨Z1207,Z3930,Z1207,Z1207⟩,Z1799,(R Z2483 u110 110)⟩,⟨⟨(R u71 Z726 71),Z3434,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,Z4016,Z1391,Z1391⟩,(R u70 Z1950 70),Z2663⟩⟩,⟨⟨⟨Z190,(R u51 Z2807 51),Z190,Z190⟩,⟨(R (R Z949 u91 91) u115 115),Z3656,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z459,Z3052,Z459,Z459⟩,⟨(R u70 Z1095 70),Z3816,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨(R Z604 u5 5),Z3313,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1274,Z3948,Z1274,Z1274⟩,Z1837,Z2548⟩,⟨⟨Z763,Z3475,Z763,Z763⟩,⟨(R Z1423 u91 91),Z4035,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z1994 71),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z2855 u115 115),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z3708,Z988,Z988⟩,⟨(R Z1581 u91 91),Z4138,(R Z1581 u91 91),(R Z1581 u91 91)⟩,Z2257⟩,⟨⟨(R u27 Z490 27),(R u57 Z3110 57),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1129 7),Z3854,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1718,Z2413⟩,⟨⟨(R u6 Z642 6),Z3337,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3969,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1866,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3524,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1475 u89 89),Z4053,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2028,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3591,Z866,Z866⟩,⟨Z1497,(R Z4089 u63 63),Z1497,Z1497⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z377 1),Z2892,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z3756,Z1034,Z1034⟩,⟨Z1616,Z4165,Z1616,Z1616⟩,Z2283⟩,⟨⟨Z554,(R u123 Z3243 123),Z554,Z554⟩,⟨Z1181,Z3912,Z1181,Z1181⟩,(R u51 Z1752 51),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3403,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1379 27),Z3997,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u6 Z1918 6),(R u51 Z2651 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3625,Z897,Z897⟩,⟨Z1519,Z4106,Z1519,Z1519⟩,Z2158⟩,⟨⟨Z433,Z2911,Z433,Z433⟩,⟨(R u6 Z1067 6),Z3786,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,Z2332⟩,⟨⟨Z579,Z3300,Z579,Z579⟩,⟨Z1214,Z3934,Z1214,Z1214⟩,Z1812,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z732 71),Z3443,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1395,Z4021,Z1395,Z1395⟩,(R u7 Z1965 7),Z2667⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u51 Z2813 51),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3663,Z972,Z972⟩,⟨(R u27 Z1539 27),Z4124,(R u27 Z1539 27),(R u27 Z1539 27)⟩,(R Z2196 u59 59)⟩,⟨⟨Z468,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z468,Z468⟩,⟨(R u70 Z1102 70),Z3827,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2383⟩,⟨⟨Z612,Z3317,Z612,Z612⟩,⟨Z1281,Z3954,Z1281,Z1281⟩,Z1841,(R Z2562 u58 58)⟩,⟨⟨Z772,Z3495,Z772,Z772⟩,⟨Z1428,Z4039,Z1428,Z1428⟩,(R u71 Z2002 71),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2862,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z996,Z3715,Z996,Z996⟩,⟨(R Z1586 u91 91),Z4143,(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2262⟩,⟨⟨Z507,(R u57 Z3123 57),Z507,Z507⟩,⟨(R u71 Z1142 71),Z3867,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2418⟩,⟨⟨(R u6 Z650 6),Z3352,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1325 27),Z3973,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R Z1876 u5 5),(R u51 Z2598 51)⟩,⟨⟨(R u1 Z811 1),Z3546,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4058,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2038,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2776,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3596,Z875,Z875⟩,⟨Z1505,Z4093,Z1505,Z1505⟩,(R u57 Z2080 57)⟩,⟨⟨(R u1 Z386 1),Z2897,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3760,Z1041,Z1041⟩,Z1620,Z2300⟩,⟨⟨Z563,(R u123 Z3254 123),Z563,Z563⟩,⟨Z1191,Z3918,Z1191,Z1191⟩,(R u51 Z1763 51),Z2467⟩,⟨⟨(R u7 Z704 7),Z3412,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1383 27),Z4005,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u6 Z1924 6),(R u51 Z2655 51)⟩⟩,⟨⟨⟨Z141,Z2797,Z141,Z141⟩,⟨(R u27 Z903 27),Z3633,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1525,Z4111,Z1525,Z1525⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z442,(R u57 Z2926 57),Z442,Z442⟩,⟨(R u6 Z1074 6),Z3792,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,Z2336⟩,⟨⟨Z586,Z3304,Z586,Z586⟩,⟨(R u57 Z1225 57),(R Z3938 u63 63),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1823 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z745,Z3456,Z745,Z745⟩,⟨Z1415,Z4025,Z1415,Z1415⟩,(R u7 Z1973 7),Z2686⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2835,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3670,Z977,Z977⟩,⟨(R Z1558 u63 63),Z4129,(R Z1558 u63 63),(R Z1558 u63 63)⟩,(R Z2218 u105 105)⟩,⟨⟨Z473,(R u123 Z3085 123),Z473,Z473⟩,⟨(R u7 Z1113 7),Z3831,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1698,Z2389⟩,⟨⟨Z619,Z3321,Z619,Z619⟩,⟨(R Z1292 u58 58),Z3958,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1848,(R Z2567 u58 58)⟩,⟨⟨Z781,Z3510,Z781,Z781⟩,⟨Z1449,Z4044,Z1449,Z1449⟩,Z2011,Z2707⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2880 u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z3721,Z1001,Z1001⟩,⟨Z1593,Z4148,Z1593,Z1593⟩,Z2266⟩,⟨⟨(R Z526 u91 91),(R (R Z3179 u58 58) u64 64),(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u71 Z1150 71),Z3875,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,Z2422⟩,⟨⟨(R u70 Z661 70),Z3372,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1333 27),(R Z3977 u63 63),(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z1884,(R u51 Z2607 51)⟩,⟨⟨(R u65 Z830 65),Z3564,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1483,(R Z4062 u63 63),Z1483,Z1483⟩,Z2043,Z2754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466245 ok2466245)
