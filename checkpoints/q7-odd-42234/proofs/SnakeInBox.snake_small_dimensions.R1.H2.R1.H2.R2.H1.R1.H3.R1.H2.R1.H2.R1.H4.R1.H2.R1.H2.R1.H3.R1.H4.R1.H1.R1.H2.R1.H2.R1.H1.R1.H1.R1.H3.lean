import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 548883) (lf 96718788228421268288241696) (lf 62129454243913) (lf 1753174)) (node (lf 4228128799) (lf 110514274869385) (lf 111225898279995991999184976) (lf 4228128799)) (node (lf 128105521160359) (lf 680003) (lf 17248821441) (lf 128105521160359)) (node (lf 1499191) (lf 6376054815) (lf 3342673) (lf 1499191))) (node (node (lf 1695903) (lf 6644359235) (lf 128108608430249) (lf 105565196386356)) (node (lf 2617548835) (lf 5436448837) (lf 974947) (lf 2617548835)) (node (lf 7315365933) (lf 122610110881991) (lf 3195149) (lf 7315365933)) (node (lf 35737953542185) (lf 123710025179345) (lf 3440993) (lf 35737953542185))) (node (node (lf 117110136283283) (lf 11953940561512800755778) (lf 7584194605) (lf 109964048269376)) (node (lf 10773348923201055662114) (lf 5302214727) (lf 15638143161) (lf 10773348923201055662114)) (node (lf 12819226791) (lf 14564384969) (lf 3162407) (lf 12819226791)) (node (lf 4362575925) (lf 59930162520133) (lf 3441003) (lf 4362575925))) (node (node (lf 253979) (lf 118211393167559) (lf 62129856897103) (lf 126458065109076)) (node (lf 100617059377319) (lf 62128917192777) (lf 17248805055) (lf 100617059377319)) (node (lf 3557187603) (lf 6510321749) (lf 3440955) (lf 3557187603)) (node (lf 1564735) (lf 108203214755541699262988326) (lf 3187075) (lf 1564735)))) (node (node (node (lf 1597603) (lf 141300197744825) (lf 62129454227497) (lf 1966192)) (node (lf 12819112095) (lf 128107668906181) (lf 132507192107241) (lf 12819112095)) (node (lf 8560118009301034107016) (lf 102762974726248130400632852) (lf 3219847) (lf 8560118009301034107016)) (node (lf 93696104703966975552176150) (lf 15101321423) (lf 3473749) (lf 93696104703966975552176150))) (node (node (lf 1812111379) (lf 13624729795) (lf 16175145161) (lf 123157382692916)) (node (lf 6644129827) (lf 14027432139) (lf 958565) (lf 6644129827)) (node (lf 12684992677) (lf 122060287959190) (lf 3211535) (lf 12684992677)) (node (lf 106115288719529) (lf 9445746397716005191840) (lf 3375461) (lf 106115288719529))) (node (node (lf 1237015) (lf 125908377247941) (lf 7584194637) (lf 125357211287616)) (node (lf 125906229469349) (lf 14966989007) (lf 15571026104) (lf 125906229469349)) (node (lf 62126769446959) (lf 1008925627905638600) (lf 3391797) (lf 62126769446959)) (node (lf 4094074909) (lf 107598678058756990325784612) (lf 3408241) (lf 4094074909))) (node (node (lf 1946378261) (lf 127007486173379) (lf 16175194343) (lf 126458199326806)) (node (lf 127005338427555) (lf 132506252353743) (lf 2105473) (lf 127005338427555)) (node (lf 417827) (lf 123709890928845) (lf 3408193) (lf 417827)) (node (lf 4228309039) (lf 131407277777063) (lf 3416479) (lf 4228309039)))) (node (node (node (lf 1638537) (lf 9445602264933595545776) (lf 15638257893) (lf 109962437656616)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 9445818464107210014896) (lf 14966841503)) (node (lf 368683) (lf 120960776315028) (lf 3416479) (lf 368683)) (node (lf 104465954168998) (lf 1008928926440472734) (lf 3424599) (lf 104465954168998))) (node (node (lf 10134659219) (lf 55530236715075) (lf 7315677259) (lf 105565330604086)) (node (lf 1351717) (lf 15906513101) (lf 7852564533) (lf 1351717)) (node (lf 3288719399) (lf 53332287348821) (lf 3178773) (lf 3288719399)) (node (lf 12416622761) (lf 827491) (lf 3539301) (lf 12416622761))) (node (node (lf 1252047977422446610) (lf 1630279) (lf 132507057823917) (lf 117661166649416)) (node (lf 1368103) (lf 14966972615) (lf 1711438234930348092) (lf 1368103)) (node (lf 132504104607913) (lf 1558297154291384394) (lf 3522869) (lf 132504104607913)) (node (lf 35738221977629) (lf 128108474179749) (lf 3359091) (lf 35738221977629))) (node (node (lf 12684894365) (lf 1035941177416278210) (lf 16175194287) (lf 131956428636256)) (node (lf 1035923583082487970) (lf 1080987069898670280) (lf 70926084087873) (lf 1035923583082487970)) (node (lf 93091568025198314593337380) (lf 123160135041180) (lf 3178821) (lf 93091568025198314593337380)) (node (lf 12953575607) (lf 130857454854310) (lf 3539325) (lf 12953575607)))) (node (node (node (lf 1679533) (lf 9445602263833815416992) (lf 132506789404873) (lf 125355600674856)) (node (lf 123708011454621) (lf 630859) (lf 974965) (lf 123708011454621)) (node (lf 352291) (lf 103367511432038939215151174) (lf 3547567) (lf 352291)) (node (lf 1515577) (lf 53332689952801) (lf 3391835) (lf 1515577))) (node (node (lf 46732801187861) (lf 55530505183301) (lf 1941613) (lf 123157516910646)) (node (lf 29140078370853) (lf 8707854109071898132676) (lf 7986667575) (lf 29140078370853)) (node (lf 91277957943850287122169894) (lf 119311441764553) (lf 3211543) (lf 91277957943850287122169894)) (node (lf 1414164371881738282) (lf 6913024035) (lf 3457383) (lf 1414164371881738282))) (node (node (lf 118209782210711) (lf 56630687948871) (lf 1957999) (lf 131954818023496)) (node (lf 56628540137507) (lf 1712209) (lf 2105583) (lf 56628540137507)) (node (lf 1080969475564880040) (lf 6510321749) (lf 3473719) (lf 1080969475564880040)) (node (lf 106115557138589) (lf 129757741613220) (lf 3506547) (lf 106115557138589))) (node (node (lf 14832607389) (lf 99135754527523827993837576) (lf 1974385) (lf 14832607389)) (node (lf 101716168335525) (lf 5704933395) (lf 17248952545) (lf 101716168335525)) (node (lf 103915996881045) (lf 6510338079) (lf 3342663) (lf 103915996881045)) (node (lf 12819292319) (lf 1908841) (lf 1490998) (lf 12819292319))))) (node (node (node (node (lf 141841429446674) (lf 96718788228421268019740704) (lf 62129454243881) (lf 1835104)) (node (lf 6375612447) (lf 119311039013063) (lf 111225898279995991999184944) (lf 6375612447)) (node (lf 8560081976655523119240) (lf 679955) (lf 3162371) (lf 8560081976655523119240)) (node (lf 93694038668630720082395158) (lf 123710025162959) (lf 3375445) (lf 93694038668630720082395158))) (node (node (lf 1695919) (lf 6644392003) (lf 16175145189) (lf 109963242962996)) (node (lf 2885984291) (lf 6241787981) (lf 811091) (lf 2885984291)) (node (lf 11879686309) (lf 122610110881943) (lf 3260685) (lf 11879686309)) (node (lf 106115288719541) (lf 141302345490641) (lf 3473761) (lf 106115288719541))) (node (node (lf 117110136348821) (lf 125907571876035) (lf 893029) (lf 116561118134336)) (node (lf 99517145063587) (lf 7449862223) (lf 17181769944) (lf 99517145063587)) (node (lf 16040452263) (lf 15101272277) (lf 3408169) (lf 16040452263)) (node (lf 4362575917) (lf 107598678076773038304280644) (lf 3457387) (lf 4362575917))) (node (node (lf 221203) (lf 127007486189767) (lf 62129856897071) (lf 131955623329876)) (node (lf 127005338443943) (lf 12396716465226540220488) (lf 1958111) (lf 127005338443943)) (node (lf 450611) (lf 53332555767837) (lf 3522875) (lf 450611)) (node (lf 4362592311) (lf 108203214782563847118569510) (lf 3219847) (lf 4362592311)))) (node (node (node (lf 13020446866) (lf 106115557171361) (lf 57731139051561) (lf 98967321215016)) (node (lf 14966595743) (lf 119310502109321) (lf 132507192074449) (lf 14966595743)) (node (lf 1400875) (lf 102762974708232082422267924) (lf 3227907) (lf 1400875)) (node (lf 105015777091751) (lf 15101321375) (lf 3490133) (lf 105015777091751))) (node (node (lf 3422724115) (lf 111063963566275) (lf 16175145129) (lf 125356405981236)) (node (lf 87650737709102135901454371) (lf 13758980293) (lf 958549) (lf 87650737709102135901454371)) (node (lf 15906218149) (lf 118761685827734) (lf 3244303) (lf 15906218149)) (node (lf 12953526455) (lf 9445746397716005126304) (lf 3391845) (lf 12953526455))) (node (node (lf 47832446984211) (lf 954875284611965122) (lf 7584194605) (lf 126456722931776)) (node (lf 125906229502117) (lf 16040730831) (lf 140753059381432) (lf 125906229502117)) (node (lf 62126769446957) (lf 6376104011) (lf 3424565) (lf 62126769446957)) (node (lf 499765) (lf 107598678076773038304034852) (lf 3441009) (lf 499765))) (node (node (lf 4093911069) (lf 127008023044291) (lf 132507192058063) (lf 131955757547606)) (node (lf 127005875298467) (lf 1008921229322191048) (lf 8657969249) (lf 127005875298467)) (node (lf 417811) (lf 123709890928797) (lf 3440961) (lf 417811)) (node (lf 4228309023) (lf 128108608413863) (lf 3441021) (lf 4228309023)))) (node (node (node (lf 147339658756124) (lf 9445602264933595545760) (lf 128108608659657) (lf 116559507521576)) (node (lf 53330676293663) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 53330676293663)) (node (lf 3154468899) (lf 118761551593620) (lf 3449251) (lf 3154468899)) (node (lf 104465954168982) (lf 1843297) (lf 3473751) (lf 104465954168982))) (node (node (lf 84672462880915) (lf 46734412128323) (lf 7449894987) (lf 109963377180726)) (node (lf 29139809902627) (lf 14832738501) (lf 7852433461) (lf 29139809902627)) (node (lf 7449485359) (lf 48934106603593) (lf 3195157) (lf 7449485359)) (node (lf 12953526441) (lf 6778806307) (lf 3359079) (lf 12953526441))) (node (node (lf 100615985488019) (lf 56629748359235) (lf 131957302001868) (lf 123158724870216)) (node (lf 56627600613411) (lf 16040714439) (lf 1711438234393477180) (lf 56627600613411)) (node (lf 864788446912544936) (lf 1558297154291384346) (lf 3359031) (lf 864788446912544936)) (node (lf 4362575925) (lf 129757943210180) (lf 3391859) (lf 4362575925))) (node (node (lf 14832378013) (lf 1646665) (lf 16040911055) (lf 126459138850916)) (node (lf 1035927981531652258) (lf 5839167571) (lf 2105585) (lf 1035927981531652258)) (node (lf 93091568025198314593337364) (lf 1826911) (lf 3195205) (lf 93091568025198314593337364)) (node (lf 12953575599) (lf 127558852591782) (lf 3383707) (lf 12953575599)))) (node (node (node (lf 13691617436) (lf 4765294659) (lf 132506789404841) (lf 126455112319016)) (node (lf 105563922088092) (lf 647243) (lf 958563) (lf 105563922088092)) (node (lf 1417261) (lf 103366625961301253300994070) (lf 3383707) (lf 1417261)) (node (lf 35737953558581) (lf 106390194929471084095537232) (lf 3440987) (lf 35737953558581))) (node (node (lf 1243022086335799314) (lf 55531042054213) (lf 7584194661) (lf 125356540198966)) (node (lf 55528357437477) (lf 1695823) (lf 17248887001) (lf 55528357437477)) (node (lf 11879702695) (lf 14564384981) (lf 3277079) (lf 11879702695)) (node (lf 1414164371881738266) (lf 811075) (lf 3539303) (lf 1414164371881738266))) (node (node (lf 100066162565266) (lf 12027664488512367419458) (lf 7584211047) (lf 117661971955796)) (node (lf 56628540203047) (lf 62128917192783) (lf 2105567) (lf 56628540203047)) (node (lf 3691421747) (lf 794717) (lf 3522871) (lf 3691421747)) (node (lf 105565801316524) (lf 1892455) (lf 3539315) (lf 105565801316524))) (node (node (lf 1302559) (lf 99135754527527676485877768) (lf 62129856946257) (lf 1302559)) (node (lf 128104447402149) (lf 712787) (lf 17248952513) (lf 128104447402149)) (node (lf 103366442524836) (lf 53332690001999) (lf 3408201) (lf 103366442524836)) (node (lf 864796144030826654) (lf 62129454243941) (lf 1572928) (lf 864796144030826654))))) (node (node (node (node (lf 1335443) (lf 96718788228420168508112928) (lf 57731273269289) (lf 1867876)) (node (lf 6375596055) (lf 128107132035271) (lf 111225898279995991730552880) (lf 6375596055)) (node (lf 8560118005452542083208) (lf 1744981) (lf 3187075) (lf 8560118005452542083208)) (node (lf 93696104730989123407855654) (lf 15101321431) (lf 3391829) (lf 93696104730989123407855654))) (node (node (lf 13825851550) (lf 13356277955) (lf 15638241481) (lf 116560312827956)) (node (lf 3422871587) (lf 6241755205) (lf 811059) (lf 3422871587)) (node (lf 12685025453) (lf 122609976533143) (lf 3326221) (lf 12685025453)) (node (lf 101717107974313) (lf 9445746397716005191888) (lf 3490145) (lf 101717107974313))) (node (node (lf 98966516703378) (lf 125908377182403) (lf 7584194661) (lf 117660629778496)) (node (lf 125905424130211) (lf 14027448523) (lf 17181769912) (lf 125905424130211)) (node (lf 16040583343) (lf 14564368585) (lf 3457327) (lf 16040583343)) (node (lf 532541) (lf 107598678076773038304280612) (lf 3285391) (lf 532541))) (node (node (lf 87421711769747) (lf 127008023060679) (lf 7449927759) (lf 123159664394326)) (node (lf 127005875314855) (lf 12396716473473078771788) (lf 1827007) (lf 127005875314855)) (node (lf 3691405347) (lf 6510321693) (lf 3350935) (lf 3691405347)) (node (lf 4362592303) (lf 108203214782563297027211302) (lf 3375485) (lf 4362592303)))) (node (node (node (lf 17717067785) (lf 106115288670369) (lf 62129453998121) (lf 100066832859176)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 132507192074417) (lf 12819095703)) (node (lf 3154485291) (lf 119311307415701) (lf 3326211) (lf 3154485291)) (node (lf 101717107859607) (lf 14967038159) (lf 3359063) (lf 101717107859607))) (node (node (lf 1812127763) (lf 1613893) (lf 15638012073) (lf 126455917625396)) (node (lf 11208532131) (lf 14027432133) (lf 958517) (lf 11208532131)) (node (lf 15906349229) (lf 122060220711062) (lf 3260687) (lf 15906349229)) (node (lf 12416639145) (lf 9445746397715736690848) (lf 3424613) (lf 12416639145))) (node (node (lf 47832447049751) (lf 1026932878649893058) (lf 7315693645) (lf 131954281152576)) (node (lf 810742502202319010) (lf 13893198023) (lf 1711438234930479196) (lf 810742502202319010)) (node (lf 62126769446953) (lf 6241804363) (lf 3473717) (lf 62126769446953)) (node (lf 499757) (lf 130307766132933) (lf 3457393) (lf 499757))) (node (node (lf 4093878293) (lf 127008023109831) (lf 132507192058031) (lf 125359358771296)) (node (lf 127005875364007) (lf 1080978823360118984) (lf 8657969217) (lf 127005875364007)) (node (lf 1482805) (lf 123160135106764) (lf 3522881) (lf 1482805)) (node (lf 106115691372719) (lf 131407143297191) (lf 3473789) (lf 106115691372719)))) (node (node (node (lf 1417373) (lf 9445602264933595480224) (lf 128108608659625) (lf 117659019165736)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 53330676293661)) (node (lf 3154468899) (lf 1761367) (lf 3482023) (lf 3154468899)) (node (lf 101167352037526) (lf 53332690018385) (lf 3490135) (lf 101167352037526))) (node (node (lf 1220629) (lf 55531042021443) (lf 1630363545496207434) (lf 116560447045686)) (node (lf 55528088969251) (lf 15906480325) (lf 7986798679) (lf 55528088969251)) (node (lf 3154468903) (lf 53332287348809) (lf 3277077) (lf 3154468903)) (node (lf 864792845495992488) (lf 843875) (lf 3408231) (lf 864792845495992488))) (node (node (lf 118208171532435) (lf 56630687899719) (lf 131957302001836) (lf 125357748158536)) (node (lf 56628003282983) (lf 16040845519) (lf 1711431637323710524) (lf 56628003282983)) (node (lf 1080961229026328744) (lf 1558296054108602394) (lf 3408183) (lf 1080961229026328744)) (node (lf 4362575917) (lf 129757943210148) (lf 3424627) (lf 4362575917))) (node (node (lf 12684861589) (lf 44535120453701) (lf 16040911023) (lf 131956697071716)) (node (lf 1384489) (lf 696403) (lf 2105569) (lf 1384489)) (node (lf 93091568007182266614972436) (lf 6510338135) (lf 3342661) (lf 93091568007182266614972436)) (node (lf 12953575583) (lf 1071984270166769830) (lf 1376296) (lf 12953575583)))) (node (node (node (lf 148439304618014) (lf 5033730115) (lf 15638257865) (lf 131952670539816)) (node (lf 123156108132508) (lf 614467) (lf 958547) (lf 123156108132508)) (node (lf 3020251173) (lf 103367511432038939215151126) (lf 3227913) (lf 3020251173)) (node (lf 31339772813353) (lf 106390194929471084095537184) (lf 3375457) (lf 31339772813353))) (node (node (lf 1243039678521843730) (lf 55531042086981) (lf 925805) (lf 126456051843126)) (node (lf 55528894308389) (lf 5436465227) (lf 17248886969) (lf 55528894308389)) (node (lf 12819243183) (lf 123709622509769) (lf 3522851) (lf 12819243183)) (node (lf 1414163271698956314) (lf 811043) (lf 3359083) (lf 1414163271698956314))) (node (node (lf 117658348609682) (lf 12027736546106405347394) (lf 7584211023) (lf 123159530176596)) (node (lf 10847144907794660253730) (lf 62127843418185) (lf 2105535) (lf 10847144907794660253730)) (node (lf 434227) (lf 6510321693) (lf 3359035) (lf 434227)) (node (lf 105565801316508) (lf 108203214782563847118798918) (lf 3252619) (lf 105565801316508))) (node (node (lf 2214846491) (lf 119310502125765) (lf 62129856716849) (lf 2214846491)) (node (lf 101716705222823) (lf 5839151171) (lf 17248952545) (lf 101716705222823)) (node (lf 103366442524820) (lf 53332690001951) (lf 3457353) (lf 103366442524820)) (node (lf 1581121) (lf 57731273498697) (lf 1638472) (lf 1581121))))) (node (node (node (node (lf 1597587) (lf 106115691389089) (lf 62129454227529) (lf 1884262)) (node (lf 10805829783) (lf 119311039013061) (lf 111225898279994892218925104) (lf 10805829783)) (node (lf 8560118009301034123400) (lf 102762974726248130400632900) (lf 3195139) (lf 8560118009301034123400)) (node (lf 93696104730989123407855638) (lf 123710025162911) (lf 3424597) (lf 93696104730989123407855638))) (node (node (lf 1543675923) (lf 13624713411) (lf 15638241449) (lf 117659824472116)) (node (lf 3422904355) (lf 7315497029) (lf 13651122103079349665842) (lf 3422904355)) (node (lf 15906250925) (lf 122060287959238) (lf 3162383) (lf 15906250925)) (node (lf 12416639157) (lf 8302034753247350751392) (lf 3514795) (lf 12416639157))) (node (node (lf 116558702747794) (lf 125908377215173) (lf 62129722662989) (lf 123158187999296)) (node (lf 125906229436579) (lf 14027448519) (lf 17181638840) (lf 125906229436579)) (node (lf 1450033) (lf 15101272265) (lf 3375413) (lf 1450033)) (node (lf 4094074925) (lf 107598382910851810972958756) (lf 3375473) (lf 4094074925))) (node (node (lf 2214830107) (lf 118211393151171) (lf 7449927727) (lf 125358687682646)) (node (lf 100617059360931) (lf 123709085573321) (lf 140753462083774) (lf 100617059360931)) (node (lf 3691405331) (lf 6241820749) (lf 3375425) (lf 3691405331)) (node (lf 35738356211743) (lf 131407277777095) (lf 3391869) (lf 35738356211743)))) (node (node (node (lf 1376393) (lf 7121298999747529801888) (lf 132506789404901) (lf 105564391079976)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 9445818464107210014928) (lf 14966579351)) (node (lf 3020251171) (lf 120960776315076) (lf 3350935) (lf 3020251171)) (node (lf 105015642742935) (lf 14967038111) (lf 3408215) (lf 105015642742935))) (node (node (lf 3422773267) (lf 46734143692867) (lf 8855486620552901755048) (lf 131953475846196)) (node (lf 11476983971) (lf 14832771277) (lf 7852564565) (lf 11476983971)) (node (lf 8707709976289488486564) (lf 1777753) (lf 3326223) (lf 8707709976289488486564)) (node (lf 12953526453) (lf 6913040483) (lf 3457381) (lf 12953526453))) (node (node (lf 1252030385236402194) (lf 1026937276964839618) (lf 132507057823949) (lf 116561655005256)) (node (lf 1026915284316102818) (lf 16040714443) (lf 1711438234930479164) (lf 1026915284316102818)) (node (lf 132504104607919) (lf 5570650139) (lf 3506485) (lf 132504104607919)) (node (lf 499741) (lf 130307766132901) (lf 3482023) (lf 499741))) (node (node (lf 10805813397) (lf 963883583378350274) (lf 16175194319) (lf 126458870415456)) (node (lf 819750800968704162) (lf 1080987069898670284) (lf 8657838145) (lf 819750800968704162)) (node (lf 33538661834773) (lf 123160135106716) (lf 3547567) (lf 33538661834773)) (node (lf 106115691372703) (lf 130857454854342) (lf 3506557) (lf 106115691372703)))) (node (node (node (lf 1679517) (lf 9445602264933327044768) (lf 16175145191) (lf 123156577386536)) (node (lf 123708011454623) (lf 1663051) (lf 9445818463007429755056) (lf 123708011454623)) (node (lf 385067) (lf 52232641372183) (lf 3514795) (lf 385067)) (node (lf 104465886920854) (lf 53332690018337) (lf 3359067) (lf 104465886920854))) (node (node (lf 46732801122323) (lf 46734412161093) (lf 1630363545496207402) (lf 117659958689846)) (node (lf 55528894275619) (lf 15906611405) (lf 7986798647) (lf 55528894275619)) (node (lf 7449468967) (lf 53332287332425) (lf 3162391) (lf 7449468967)) (node (lf 4228358187) (lf 6913024067) (lf 3424615) (lf 4228358187))) (node (node (lf 118209782145171) (lf 56630687883331) (lf 131957301805228) (lf 126457259802696)) (node (lf 56628540153895) (lf 8781650092566125297862) (lf 14020102020550485573692) (lf 56628540153895)) (node (lf 1080969475564880044) (lf 1810525) (lf 3424567) (lf 1080969475564880044)) (node (lf 106115557138605) (lf 127558718357668) (lf 3473779) (lf 106115557138605))) (node (node (lf 14832345237) (lf 99135754527527676485877828) (lf 1080995317645164718) (lf 131956831289446)) (node (lf 89464347826477860678582308) (lf 5704933443) (lf 2105537) (lf 89464347826477860678582308)) (node (lf 103916265447573) (lf 6510338127) (lf 3162439) (lf 103916265447573)) (node (lf 12819292335) (lf 130857387475110) (lf 1474612) (lf 12819292335)))) (node (node (node (lf 1433759) (lf 5033746499) (lf 15638257833) (lf 100067638165556)) (node (lf 1335331) (lf 5167996997) (lf 958515) (lf 1335331)) (node (lf 7315267629) (lf 103367511405016791359471638) (lf 3178765) (lf 7315267629)) (node (lf 35737953558569) (lf 123710025212065) (lf 3408225) (lf 35737953558569))) (node (node (lf 99516339626131) (lf 11953868503918762827842) (lf 7584194637) (lf 131953610063926)) (node (lf 55528894341157) (lf 5436465223) (lf 17248755897) (lf 55528894341157)) (node (lf 16040468655) (lf 15101272279) (lf 3178789) (lf 16040468655)) (node (lf 1548349) (lf 1876069) (lf 3391851) (lf 1548349))) (node (node (lf 237595) (lf 127007083520195) (lf 7584210991) (lf 125358553464916)) (node (lf 127004935774371) (lf 62128917192781) (lf 17248936159) (lf 127004935774371)) (node (lf 3557187619) (lf 761941) (lf 3391803) (lf 3557187619)) (node (lf 105565801250972) (lf 108203214782563847118798886) (lf 3449251) (lf 105565801250972))) (node (node (lf 2214846487) (lf 128106595147973) (lf 62129722695761) (lf 2214846487)) (node (lf 128104984289447) (lf 5839151123) (lf 17248952513) (lf 128104984289447)) (node (lf 101167217803412) (lf 6376054863) (lf 3211601) (lf 101167217803412)) (node (lf 96718788228421268288241712) (lf 57731273498665) (lf 1736788) (lf 96718788228421268288241712))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13222a9c4b702c6078c0cf80d7030a154c0ff45d181761a922e7c4af0f6117161ff87368b4f12bc38b456589da1a0a009c5650025000e2b280028a1b1714286450b8bba142a28ec5dd0a3914ce2f185328a8317842a045378bc214da29ec5df0a7916662f485d28b2f17a42cc455f8bd2157a292c5f30a4915be2f98596815715bc05545638ade158a2cac5a70b2904e62e78138894f176c25345458bb2129a29ec5d5094d14962e884a68a47175c25341398a8a04e2055c53d0155004e29280128a1b148c00940038a1a000a285c50b00051a4e25b86928f630ec435146a788161a9a3b6c4450ed91cde25887368def0ebc37b471787fa1c5a161c4b505851a0e25486828f2713ac3c9471f89521c7a3d7c4270d991676256859c8e830ffc3a046ad895a1ab239fc4250e7d1eb621384c88f5709b41fb47a989220b2c24b45c38b9e170a2dfc0d104a20fca2a5c5df0a95149e2f485be803b149c00e45cd887a133a2d1c5cd0b9e168a3d3c5e70b1d141e28380028aff00d40b945738afe178c2b947a586b613323d1c4b701b20ee41ef47a1802204223a6c427098916ce3a685b28f3f085c108879d80e2027222ac483099e11462f385c8862f0c5c0c4444f88a2113a229c453003211522bbc5e10aed1e6e0bf80310f1d1e6607281908f2f102439a479589e6130a3c9c2e108b6100421e84808f230cc4397478f82fe05ec03a80468f1b0ac4175478b89de1d7238bc3af0e2d1e260cf816303c606123c3c42b0e590aae17a83370555174e2e984a68f0b08ec2fe4783871e0e340124781866e1cce17a87328eff0d042b3477d83ee0092351c23b0d460f0c28a85d68ef70cec3004737817a1cdc3a045278bc2149a39bc54d02e11bde1ee86f7078514ee2538737063114b619d8310809f0074027852d0b8a14ea3bcc15d02e11dde2f584d48eeb110c2664487829a121a3b9c3fb07851dc6255844504761dbe26686e9060d161e2ef85868edb12a42758407099a1dae28983c48b5b177c2d6476989ee131a3b3c4ff0dbd1d9627f86da8ec7056c3ae819b0bd6155c0c3455b8ade156a3b0c5b90b251ce619a87388ebf10441f8475d83a612b4268475b8b9e17323acc0c9082a0f5a3abc43b07620f12349c1870d260612295c52b003916962d385a48eab10f426646998d3210da3a9c43907a91d460d582168b3b072c268458d8b1a16723a7c4d1017a17c42a881708e9b17cc2e3474b873a13443a4c5e70b3d1d1e22d83b507b91d160ad81708e8700d411683128e8312c405e86a48e7f0d04264473d81ae0f7a39dc3370e730b841cd451181ae129c1ef85110ba5155e2ef85568b6f177c2db46a7895e02f40b8854d0d4d1cde2c785e90ba51cd60a684828e6708ec183473189d61332397c2f3060d1cb60d884c48adb0bcc18445198a3215b2395c2e109d6121a394c163030d144e28985ac8e4f069c0bd472585c21202391c4f105c2121a390c1e3030d1c7e22184ce8a0f178c28345218a420072342c25505c212042e385f3096a1a1238ec15b030d1c6e04981e70405147e28f80128a0b08ec1e145038a0a140a38cc25506311c5e11d82ab87861624183424f822204641a9835100be018c14e82990d15089e2a683c483bb089c155824e83b7077400a81da8e2b0ac415683d28e2711b407483f08e2306a40c846fd84da1bf2387c00904d60fbc386c3f308da03ba384c7090e1a184420486548e1b103420386188e1711b424a47098cea1964205861c8e0f1c1c32b840b0c351c1e1fe83ff0c211c1613183ee8e0711a41f7470188320fc237fc12b003515f62e7857c8dfb11ac1f746fb88720f4a37cc46907e116462ef85908b1b17cc2c646f78d5216a2297c25507b9143e00e850f0a5d1bd611282708de7069c264444f889e006a378c6eb09a11bbe12383d28ddb07c42d746eb8a26152a374c5130b0d1b9e1d783dc87970ebc1f043c7878e126c1e546e581ca0fc2371c26507dd1b860a080248dbf105c26146dd834e131a36dc1af098d15262f485488b5717a42d545678852130a2a9c5530be6159a36cc42d0d811b5e124801a8dab069c0c946d3838a1342368c4a70a8e17cc2e846cf883e1b360d984c48bcf17a42f346cb867e1b2628084c28d8f0cec26446c58676131a361c3410985144628885b48b5f068c0c9458b870a0ca22a8c5190aa1145e28b858a8b1316bc2e785888a9f162c2d3854e8b0b17a42c246c1836213222a6c5150a991afe1ad84d08abb06ac262451b8a36157235ec1ab098d1aee20884c28d730d1426142c384b20c6416183dc8d6f06bc27f84c48d6b12d417d837f04b20c62359c33906551ac60d381948d5f13f426146ad82ba072c0b846ab8a8e1aa62f985b28d4f12bc11d83c88d4b0ebc1e241d783ae006a351c2f5094d1a8619d83288d3f0f5c1ea82b508a2006a34ec3d707aa0ad4125469785a61a5a34dc3b1087610da34cc5e50b7b17cc2de4697828a009234ac45b0cdd1a4e026804b0d1d1a462ac85b98b9e16e2347c0d901b619ee33d80028a2b14542d7468981ae0612294c003017e1a22290c5290a13004c28485208d1b116c1ef45038a06000a345c0030d13004c28185e10a3d1a1e2f985528d0b16cc1ee4683888a1a060e984ce8cff0994193467d896a0f7233dc01d0a0e178c29446798a520072289c5130bd5) (q (ReplayFast.packedGroup 6 0xf0625783c08e7312dc39c488f888a223a450c4a91141226620388b690e313b4438480982ba2022252c4b10949200640688008f6712a43d945df8962177a43ec4ed117515de1d888988583068443e4133895204ca10fc21f0581088e11185768eeb12a43ba48698802213a282c3b10a09175e255886885f312cc17c41c989660722166c4b10bad08fe10e823e84530b3411447058e0a0092464c16306c9231e0df803502f9231600280c70f1d230e256874583a6066c3a248c1800a011245fc78f0f36001443a48bd88461ada42dc1cb10b522ee0e285d4899f12b40e584ce90af215c2dd48b989ee130a394c1e30e5122de254823b06c22282380c4690e0122d6003804491670ebc1ef4229845209c21b3c4ab06ce08dc1834529829214a2458c411098922be26686fb845a1bea456c1c5099d22ae0a682048203065c08081929153110c1e248a1888a22823b7c43d09561dba453c86f040122961b087548a0b12bc2038504914712ac3c983610b92179c3aa48a18786227e28a85ed099917160ce85c4844f102c05e82270bad2276215889b835a131244cc43b0869225e28c81fe90eb065443a8192825b001c023407582fe05ec03a812c912b05fc0bd83d507ae01d415a812d825a006a449c41f0d812246007828e911f12a4446c4ed08a9141621d850491170cec1874889895213ac2ef488589ee1b3a42cc15b097212c442c482782b6066c0c2481f812a0d8c1ce47f18ba212e40c280d70c0d174633484b7104d14a60a585208437086c40f4125824a055a099c4450d49047e11e82350a5103de1d78887023e04cc07b411f8d4a174444240f78fe219e407b811f0a1104ce06a813307bd221e05d8885816a1a2a43fc42910fd220e1a387ce910310ac26548378a0220da375c6eb0d5921fe1a384c290fb07040ae85c490f701640cb4217810e085a43cc2fb06ea0c723b0c2550ec121de1b0872e90eb05040784873828603c2438c4ad029a074c22a486f8bce15a2436c357074921ae255835f09a121a617a835f0611219e27e86de90cb0534242c2e10909218e08e868a8837106c1f842ff81720bfa430c42b0369217e26384c3084e06d242ec0bd0ed9216e2568821099d21661d7853a90af156c0c4404d809a0c7239cc45b076a1442101c3750e7101ae101806b03fd0a8e15082a30e5d211e1ba88468783179c26685850b320f041834855867e214e28086da90a30414084813b02ad17560a685d4909f095433ec3b50cf9213621684c8909708f411a868a909314942f2484789e21ce238cc4b50e3119f622d867c8d0312b43404761896a0c7c3b083e0908b156c2534843838a0972420c0c907a920fe25481d3034202f4252c5ad0a960f142528170847f0a7c11f46a3895e1a8a415c82b078514a605b8528907b069c0c845b38b66120a404c4b303960d7c2a7c1730a9e0c2236bc4ff101101e6188831300f21b5a346c3b50d1920ee05886ac90730cac16886f4906f0d0c35e475381621d4a41ac031008920ce2f2856f06a120c62b185f08a2f145c2a2482f84fe0894126475788121d5a416c199098d1d5e05e875687070e1c1c1802490571454291467f8eb612021b2c3b50b310cf619e867e839f0d940e784d09053073422584ce904f035c3e240d38772034c1ef482586720c3a411c02700a11bae375859c90431bac0b9481f85fa0c6240ec59d10371d241cd481986b6167240bc411099120561798318902710743714811868219fa1aec35d00be0d4a407c0ed07ed039e0738190901b104c371480b8b720f8a404c4230ab9201e123830e838f1de40e382ff81661a2a016c2ff005a0c72402c6d10bb90be617c80370611200e2dc85228467007433c851f0466141a400c7db04d61a723ffc5250b520f1217bc26d004904ce099813701ed08ce17b8233060d0f1e11d83c68ffb0d043e747fb835617e20e3c1c701721de23fcc2f7077614f23fbc2f3063907260ae81c9007205ca223c44705be12023fac2f50bfd1fce1b980490d411d0e19d84c2879316ac2a483c90e8605d23f8c0d501a619ea3f7c3d707a604ac06647ed8e2a0baa3f5c14d03fd1fa632081ab0c651f9e20884230fbe0b8433b45618ac2166c12781b88fcb0d2426147e381de0024056869c8b1b163439c47e18fc2197419986528fc30cc419a864e8fbf104421286568fbb0b4c13747db88220fba3ecc24504551f5e20b84c48fab131c0d585fa8fa7018c34547d1868a1f3e20e84c28f9307e401245538cda0dd433342758f9217fa12ec14d0aa5000e12080030ae9088611082bf06120c1c01b8275054209723e6c5030a6200ea3e5c56f0b7a093c21b4577875e0ecc160425d848215c42bb8503077209723e4c6010662180a3e3c1ab03250b06160825d0af3000c2bc45d78382175a3e2c16303091f0e189822506550b2616482d105251f060f181c503fd1efe221863a8117022c04e47bd81d20fda3ddc41907dd1ee630486070f6f1e4c2fe47b588b610d23d9c3b108860f0a3d8c3b107851cde21e84430ce91c5e047805c8d0717d40cf85f88be70d6c33645e980ee0dc41874077862601dc18745e38b3a13342f0c4450c55177e0e584450bba1bac26745dd817a1ab22edc3fb0c3504a60bf817d0252033a2ecc345083a13222ebc15d034202f40b845d583c6067c0ff45d3884a) (ReplayFast.packedGroup 6 0x146c0e281e308c606e40148862936b069c26249b3888a1822146c25105b20a324d5c33f098520260cd85fa8d5719dc317863f0c3a0ebc25b85dd07fe1aac39e47719356181a251c80909461dc23b1c0490ec526c61d7823b0a2d26be20286188a2f145c18349ad833a17e24cfc43d133d26ae25a86009007200c29746f7896a1bda4d4c1af0ed1269e078883c934b251409449a389da22b24d0c8f30999267e30982e50c85267632e84eb0cc5266e058803502fd1a9e0ae81c10d4d266619f8600932f09c40468995800e016a4c9c255119924460e2873508a2134a46ac15d0966233208fc039023d171e2de85c6911f0d8446a446382c6071445681e3122105260a48463111d264633b898f8c9a18fc3c4861c931b19a422d866a928f00844a3498b88b615da167c62b075e18b2115c2d3059e08aa23bc021003e11da3dac3b50f69253e4a784cd09a211140e2864c931311c40f984e692bb1e2434888ee8b8b058c0e585c49247058c2cc48cb8caa19cc32f871f0ccd07ee010802308de07ec273457992ba248c22188ad0c86232c32341318b721d6c23188b30262120a08fc037023d096e2bc825a930f149c2bb407180de01c40be49858da617ea46dc15d0a491606369864a857f0afc1ee444d847a11341e1450f817a0ad2172c1c511b509e6287858104f109ee0e5815d037109e613c827b05420b9233fc2e10cfd1e9e3d3878a845708ac0054983810e0aba4c0c6150cd218dc06b892a92ff0ebc2974215895219d2107c215097a083a4bec6110cae18cc3c48640907f20fc2f5497b8cda13ac33a47b38c720d8431a471f85e61c6234cc43d0d321732289c7b30a261c7a4bcc4ad0bed25de304897589d6180a4b9c64b03c618f249cc14d111d1f863f086511272196a3c4c0d70f1125c64a884d092df133421e86d30c9925b61688270915710f431741e98c9622ac30d41bd837606f40f481eb023219ea2e8c6370c8a078c2e8496b8c9a078c31f496992d218d2497c92f0c3125a60f1864292cf16743174965899e18a24b1c945065523660ae88d892c302f4306495f83c619224aec775129d256e0d7817c92b310f431f495788b621c24aac59d0eaa18ba0d2c1a502fd082610382090759254e0b1873892a3072c0e28620929f1b4c324494d895218122d9c14d09da116c21e85b28ba318dc2e88614929719c43378639126e185a019c03f0065252632286410c9621a43264947804607ea4a2c0310015250e27f86bc80830104005494180ae002a49fc85b0c5d24f6112826e927718bc276862092730cdc332493781ae1a3249ac0170032077a499c64903a618aa490c9210c111156318860d038a053422d843d08a924c6190826e925f053432442b589520ad2496c1630bf124ae1da83de83af0ed433041a383ae068c0bd4289851209fc19349239246197a494c1b102f5249e3dc8602924b0ec41da867292470d84336492189da13ac323491f923e12e425b8668923f18dc25a863c923b18cc31f863d0f2618e2381c4170e05246e0f481eb0cf1119e21b85270b69035606a846707bd23361da88cc92330bd418346fb82d6142a13bc2770bd915f602a832c818b031434e42778eb615f424086fb04ed1f4e20a83f0851f017c3e941dd83ba0a3a48bc4a1093202f41e248ed88261bfa3dec0ed032e23b419287bc922320c40dd433986722392022c31300ee0112454c4731151106e234841a91db245447680dd1222002a48ac1f910f5244e0e98200922309ac1fb490f80ae0cb20f7c1ef03da0092486c495091e049c0a94493871e01641f6832c889f113c249490b88d213ec2734909838a10f446dc14d11191eae075802508e61eaa0abc0ed05ee0cb2083c107020a048c0ab40cf8036092418740478f1e011c00a80ce8a83048c0aa4135858e09ba06ec47311b502860508135023a03720ecc35f06a9075e0ec81d681bb03742a080c0920f0cec1934905885a0d140d684c892070d142148794903313bc40c490186de15342ee48ff83ee03b40c846d1859a12c41d786d08fbb0fc43ee83f291fb0d0c28084c68a43104c38242998532148247dc3b10e3e110c34c48f9895212b431548a984c60fd21d4c2fb06ea1c6215ac3b1115101d6064884107ae0ad403a42af87520eb415782ec91ef12dc3a38691030d23d643788ac91970d843ba4891883a22420cac19507e6232c1f848f388a21202478c03100b5162e0a180ee86d70cfc2c5436986d20dac00d45338a6614e2403c1a702f91bfe123880707a60f5c03b82b70dfd23be06b840507c122060d984ff110123b602b819691d7007c011826f11d3001c02e48e7881e0fc2472c261064d15062a0853e83ab07540a581fe8e5f17ac2c3872e91c70bb41d24229868208a2470c33f064d237e07683f091bb0b4437048db88ea009237bc23b04aa0ff437b45a785e60ccc2d348d982c6187a46bc33106ea0e6a390c19b0e41235617988d390921332467c3af119d1dce1d7877291a318bc22d862c919f0f741ff83fb0c390b161ad835f0cb90aa616282a905dd233640187469197023434b477d83f21df245dc4b70bf122de0a1802491330164194473186b61cc2110c4a304411ce62018738901313ac44c480185ea20223abc411100104ce1fd813286df12c43ab436d86da005c1b74221893608821e4c4b10791))) (q (q (ReplayFast.packedGroup 6 0x1541d1c35b0c05015620b84fd136a1cb402a800909fa105c23483f1074603ba137c3b10c0904d60e285fa80ab105c27e84c3068e1cb402a86b70e060196137813500460192019c03308d2103a019c4f3082e00cc06383d713721c4c00486b7098609f434e8743026a09bc032c46b121900ce2798033082e1adc4da872d0986019412f826907da0d0c3f6857d08d224321f6c4170df200cc20b872d136a019412f84c30e1e0d2407783ed074705042be83a309cd1a7e1af86428067105c4dc803309e626d426180650e020d141a3869e8e0304d4137857d01de1daa34fc417137213cc4da8065098600cc1a482830afa03bc380457d93ee1c2a032c70d081d00ce20b800b0dfa019401989ef004a22dc13289f700aa13cc3c6444f838a134a02ac4fd135500ce20b86fd13721a7c35b801f00aa054c2be87c3006620343f6844e80cb105c37c403380ca00ca3e1c387067e0ca22bec05507da03bc2be80910da91bd621586c080b720e437a802111e1001e18883130566093400382250f86016c047832692db25b44784839867620e4350496d8042023c37a8906808b0c4c0228031000e1a844b6832a933f032c00d499b815a1f72252c0bd0812111425247a984a21f6a2b3c4ff0acd125e4f28602891f057c1de8598878f107c2624195883e0652185c23b095e16ac2c283c713360c2a1c8c08f0721104e20983d2827f0b2c16a83ac81030a1c1e98023027e0204247428787a61ea424b8081850e1fb203fc08100fe061a420c99f0cc5105620a8840941f1d6c16c848693cf107c39647d3829a17d238ec1e30336060a33cc595063d120e50788a4881f103c1f744578c96195c432861a88831c7431a406b80d619e21bdc9e70cdd04ae1e9812b08ad070e12c837a8297052c220848280d701ac0e140e581ca1f4a1bdc37b1029257e4af863a919312e4447437d8c82141432442a98bce1b4c4648630809b0df402641dd855207720e1c5290a12070c0ff4a19882227ba50bc2350812221c15a4a158bea1024302484f82c6213a4efc163097220aa427c4b90a7510860d388fe81c71084071436f8cda18a41b786168cb7196c331864f109e198232ec9df0cb9284e07288a8942311143174a0f887a17b42e187b48503072c31741038502040a506c2a505420e6a17ec3b705f90f2e0cb80d10795171e17084350b8e1202505c6410c6617543084201859a15341b740e381c60fd204ac0950401282627987d6820f03940834a07834217d2467c4b7119d20860e98820826716b40994a058952199a501c3450db127ee46c85eb0a9627ec2fb4a0189de19b430b82270c5127fe33784ef0c9527f622d860693f7074c0b846b9884a1ae23e3c1f10f8d092e13789ee819b1a743f780cd0032092a0cac0e5035a06543cc49f9895617fa023c047025127de09f813b07e10e8e1d083a3098527d613688e093e7074c2fd48eb91d6065a34bc9ef0dc21a5c1f849f18c56056c31d49ef87e622dc1f7488d86921aea3b5c3f105a60fca26bc737124a135c3b5888c93db0b1c1d649eb876a10da4e6c4030e6926be09281088e0f1c1c32a89af0ce5259e00487ee82570f5c09583d29043056c0cd88208f6718c431f860d0f66273426b488d8e6e223433a479f8bc6259a0f6c4ff035600940a7c14f03da1e7a22bc2b708ad27a61a0884c93cf191c31c87890c2d27962fe83370bfd0bbe1498291055a0bba4f1c6490c761e2430c49e1884e06c438b49df8cda19c428286528e3b190c38e862493bb06b442649bf937e19dc30d840d0cad276e0d6874c8bc31784317471d83361c724e3c341138d27663c585fa9043208426849d789fe15724eac15b0bf1274e27f842b0d9927463fd84c49253032449449cf89e61e1a446c6730c921864201814d08b622324e6c4510f2d272e1fd84070cad272600b801508ad1a7e00a80cb0d3d26e621389b8890b100424248af884e21023e6c3610b0a179c45788768e2f032444a80f38212041409d80f2866716d446b42a386620ee41db83af0942126c0e2836109a217ac2f785870b22169443b856d06661fdc1cd80270546000a179c0f1000a1c5a0b5c60f11de18c20b4c33106c20bcc25586d30bd617bc2c385910a7a169443b856d043605ac0b4881f0f99132e0d9842d0995271e21684c28f1b1254248c78d0921226e216889a85630ac417749c58c0612ce27785fa85fb0bf412b853a86c712cc01c836306111ef60fb87bc926f0ff449b48ef880623ba43bc33110ed260623a88de83b30bd40ec40f787fe03da231c16308c506f60b181bc900712d4401491189da2442447c4ab111d25fe48f898082930fec0a4495d896e2572098c3fb02611ef623a87bc844f12c411345e391f2178a37bc4af0ded24de25a897e8e7b12dc39e444d89521132477c4b7126d21de255887681ab0ed406a452f896a14ba0eac4ed03a9235e25b88ee91470d6446b485b82ba216a390c15b0e411c7e27588a286670ccc38f4789896e1e221d4c3350751262607682f6926313ec4c442d185a224c2424c15d09660d84424859c93870df4049839c84530ca4114832c93831a441f149bf937e1014200861c937f19642018610937b17b43ad87b8912b031c44a49bb89ee13124dcc0c9036222524dbc5f9101320242fb48ad818e1a72431c5fb03c617e2231c8ad0bca) (ReplayFast.packedGroup 6 0x14ac48d81b88f0310443f3866e8e9f24843d9474d936e27ea398c4ab0f991c760fe8a2e8de312c43a746e193f221020b4c4ef02d11a1625886f082e312b40b842bf875e0afa20ac4f10829120e2558482895f100434242a389de0a8a155c4af05551a561828a1285fb12d417e4689895a208222bc40312ad09864fc8730818b0024062406d876a01b2115c4b70d11070e257878082af0cc40e140e182ba1c72026c4b90099037625588a480bb13c43d64005800a017202bc9f90cc20bbc420400b80160e3c1c686e103260c8c26d86dc8017002c02b80dd0326016401288b711fe139c39f84f30c0e26fc4fc85ff0bea17f4304871f08ae13dc34a89090c8d03760fc86e080af0324070879b0f92064a005c8c50042008c0058261121e08ac3c780c901e1002e0118021118a055c02b879b0016032413380f101ba1f6a376c86b0bfd12ee1af861282af00440118021118a1bb4194815710ea03240bd874d139e12ec4d74a2d945a17ea51cc35b040528de3c183268e5711443954a3589ee1af239ac7250e6a1902438c61710e2191a3b5c4250ed528ce1ba86029463181c38c85fc945f19ac2768842945b13b43044a2b8d06155c2c885d10e32181a341c6830bf5210e4218636945305341fa48438cd2185442186448a83182417285f4879318241d5c87d0be90e9e1d384bf075508662c889f684270d7c330413d8432084c09e8540866712dc1da8365066506760ad83af033a0ffc1e447ff89ea0d6c33846f1833e1bc2345c35306a201a410e868a8e9f056c05e87fe8de3074c0ad874e82e31bc40b843c1801209ac1e043eb87d620f2513c0910d2d0aae1ac823b08160aaa22bc4f508ad26ae4d583c4934315c42ba801d0a06004c1bc830306b91b8e21e84ad1341090e12186e2892b0fc407e8494944b09ac1f74a238e72182a510c4230f29031621380c4935702f42fa475d858a26ac3ae42cb93ca27e4183843f0c0905be4f7813f827e0b2c0b74a1f93de022415749398c5e254430589390c55281e2fd8a070bed28762fb835f0dd527be157801701351a8e2fe86a30c09068633081a10cad21862618861098d278649085eb12e11d263a4886a91c7180c2fe871f0c1101ce31780730c5521464f081b113dd1d162fc87450bed0a6614d8298859b18142fa85fb059a17da3eac6050bea1f5424885f685e7064c17981908d4f01740a1800501e1068631686730c96186c0d086a6908f078c422478585f618023bcc9250b311c8e33386270c8a185424886688b470bd431243258a9612c405e877885ab0ec431542c18c4e18541608644850f05742fb405380a6002a040c28701020f52121c341083a099440882d5064901ce31185050c49005e157801700e6238a115c00b004a1484121822a829f007c0a7443f8f0a17fa1ddc3bb07dd105642385a30f5901ae0f185590aae1d6c2b587230e3610fc03541278362032420a8109024e21424b3c33f0df12146064885092970b2419348ad801222b2432c37b0d22252a22bc33f098d05561ef845682a703240aa4123884e1cb2040c0810246054a1c5c35706a500fe01f800a87130e241c547ad881a219238bc4231369055621387170f5a0f5c145801080df01bc1098219027a05521c5c38b004919e633c85448ed70d1437f44818ed60fcc3ee893d12cd11860ae88cc832f02240438196857f0fec23082bf0901286e348873c908b058c42287c49427125c3bf827493ef0dd418c458d8b1a0ea24f7c9e90021277e32c87810ce9273632c84f10c8126c62d1839a93571ba42eb49a7834e21d400f808d134d01c6038809c90670d6c41987a4864b0cac1928326819f0da4067496586be246247ac4af13611fb639b895506b625923e1c4f70ab91dd61fc86e5142a1822083c011020d0c6e2f585910635038e1c6838f04ca038c012473382c618da27cc4f9070a139a0b7c16f07491c4e05680ee8e1f07dc0fc8a1300491c3621389ba8e170b84275835b13410f9e1c2816d09ea0cfc4fa88e10986131c15783e7083e06d410384e68e030bec40146f989ea130a177c45b0cc50b2616482ee8da306bc2fd45af8c0a18042ff85f9047612bc4ef458b89d612a422287a48acf10ec32a451f88b62732248c15d0da10f2605e83c8891f0d142b3446d836228221c1c313056614b219ec26507de0fcc19e814307050bae3c682eb121911962be89f708da1242192c325011e27ba21ac1af107a16bc218c0eb00610fd647a87c087831f6c1ddc58b07e507661d283ad02df01cc04d4121835a1eb2036c29b08ca10d2000c5e70b0a0bd443584cd060e048403682a70a3e143400985350aea0764000803b02de0fd41dd85988003000401583c1048107662c282f5060e165c11783f5007600ac0148599086207621fac58505f2123c28143ed8fb609ac40684110eae02b407c80cc8507015430183ed06e628240d881a700aa105c35b84f30f2a11a42738703128e1a5c00f890d05061e34175c2eb0032054a1f6c3f507da00cc20b86050c021be427987950bd61dfc3a1832f0b0e17f439985fe87eb28240d881a707da105c35b85f909e61e5423484b9065e0bec37c85eb0bde16442d283190736094416c83f5121a04ec24a46f9806618141f687748373045c0dc44fd815a00c2235c1a71411011e1ad8664806304a4018804687db)) (q (ReplayFast.packedGroup 6 0xd7c03d40858c0e0cfc1a187f513f2058c48f8364801b181419f891f06861fd44fc8347065e0e4c16a8607075e00342c28085026e18d411d8964826f0e4c197833f06860d1c16a8607001a247c3fa89f902c61de2042c9230c65003623c87f50af6163c2da85fd123e28c41d789f904aa0ff418f81370586021429582790a3a00341c58634801b09540b1833300190b56303833f068627e43fa891f075e17e40b18599068e0b54304443593f2084c03d864a8287198432784010cb501ee27687548097266419f83430fea0d1c27a804b028601ec230843488c717dc0ae85fd13f212d4231899288c317f42318607096a095425d89f908c2189225dc8d50bed118e23c89bf080e10044ed8672886b1fd448f88d90bfa0e842008606874317f4303823793f2264a03dc143009626641a189f9068e0cfc19784f500f602a426288b1078e0fe411b831d0c22186425d80d50c250c764d685f6846f0c742fa40a991b21fd41978199098217f41d085f90bea1b3c4a885fb0bfe17dc0f184ed097227e43768a1d087a0d7c40085eb0f5a234c3b780390ff202a411b8462874303d418e80e989020ad4011801f01d2092c50c82250fdd0c762fe840d13f20c5c32f89010c490c5e1af80d50c090ad63f1848080f7012c1a189f9068e13d415a84c1035617ec03d831708b217f42068908862f237c3f342b589ea13140c888ff0569050e4cc831709720d0c19f84f50286279c2fc89b5034e1b5435784110061050e0a18606862f050c303834313f2012c18b858f0bce13d41978347087a268c2c287f5063a193c27e8640863b279c4fc85e7087a268c2c285ab063a0efc1d885050b32190c0b184350c690c764fc843d13460c7432f83a10c850c764fc843d13460c741be84fd86be175c0d788c709a90c7636888b0862f0c5c2f385ab09ea0cbc1a187f513320c740a1804b13f20d1c21e89a30a8a18f431986350c62141427e45458286181c1a187f500960c5c4fc85e7087a268c0b18599076217ec27ec4f509f90c5e27a832f06861fd44cc831d0286012c4fc8569062e17e430385ff13ce0d7c2fa840d10fa03542fd84fd8c0a0e860d788b087170d7c06a431d907a26d40d386d500921e6c18e80fb015a0dcc01884e7116221ca18bc3470bf90ad61f487e68287012c4cc83430fea0d1c25a8143056a0b562da88690bf90ad64fc892d06c9050e4cc84b507b6012c1a187f5065e13d441e89b5034e1b5406883f900921e6c07d80ad01e2050c2738373063a164c2dc868c84f71bdc2fe423393ce22b41dd404b8096182206dc35f0cb2208433a823b01aa2464384858713ce17ac14084d481ab08ec22189190b121ec2025c04b01aa181a06cc673104208ec39784d481ab13d423487e709ce105c1d0857c809726641a187f513f20d1c19784f5096a0ed4025818101b2036c0cc81a7035617ec2fb815d11b607042a3817301aa047620285fc81ab27e42fe83b5096a148c2dc80d50a8a165416182550e3219e41c08027009d036e1ed899909ea0d0c1a3804b01b203d43fa80db07f2108c08e8233107a1b5427e88be84671894311862b039320841af85a6823b0ed425a89f911b616a4287860481b713d426240d9867a17d203dc1ad0be9012e1da84b507b61fd44fc832f056a0c5c2928545094e0b542c185470b2a156c2b18199098228c41b984e708e211bc012807b0bf217d425a89f913a61cb42ff85fb108e078c39480db01b217dc3a2804b04f607241af86b5023a08ca18bc8d902c6273c30642d5896a0f6c2a2859514620dcc2738459098a0fe421588030c210ad61da84b507b61fd44fc82b50bf2035c0b185450a4616542dc8a3106e6139c22c84c507f224aa15ac3b5096a0f6c3fa89f903320ad40d788d90a8a148c25385950b72156c518837309ce11643fd84b501ae0c5c1f242b58bf60ed425a89f90bf208e606b884684631ccc39c863681db13d42738471115611d431684590c5603b419f8343068e189c31286f70c4503b627a84e708ea18b4238862f0c3e236400f80230df2026c2168a230b460bec1448626813713d426386f9085e005c15781b3013501ce27a86bb11f21be420f860b05aa178431584c703320fe4441862306e60e141c4862708ea0bec41b80ed11b2187c25c853d0a4a20ac2cd85a9045a08e411882b500e602ec05a830f051e0e2a076c0ed11d6203a41bc62f03e607dc310893b1452187a3e3c347085a1be2372c41f0dc91e3e3c7859c88670d6c17d88330866234a10bc5f9106e275c4a189d30676053e20b84ff0356053c0f887c703220bcc07884e7000a123410b42e38caa184432082e30c4500061af8000870f0e1c44c413787c204dc1ee4841914e134241fc33b034e0112418c33b0ec91ef60da87d687ef1ef43c1418f831e0fda3d3c2fb06b61e9c18c4821888618123f3c38909cd1f360e9886a89470cdc25147c987da1d7a3d9c34310cd1b261a186c88ddf069c0c886b1011a23a2357c1a701d60644358808d00091a0620684868ae7108c35742b185621bba19ec4f311390b8e41f868085130d044b3836b070a13d44708289050a0c4c1d6808711e108461a086d9001e1074132833d129506a6120857305c505d60f881a9042100062c280010bad05860b0803702e91eb6267878f906209ea285c3bd086d06e60b1850b0a0e) (ReplayFast.packedGroup 6 0x12c2718073085e11dc0d9813f0135022627a800d098e1be402584e300e611a423a847307d2107c1578025032e025c0da4073810e181400684f500e6214c26584c710fe1f3c51a819911b2048c31380d50c2901ce0438605001a13d437c84c710fe1f3c3e383f90332022436e80728113046406d815d0111021e0068385011a239404687c712ce107427a800d0096021c2638199070a11643028477004a051439b88e104a20a141d2835703b2215451a88f901da04ac0e586ab09aa17ac2db84a5119e186a095c60d120218fa046c4f5001a012c4b38087070a023423a847306d6260c012408d89ea00340258967010e0e1447082d308ee026a043c38508e211bc2458025075a021c194404b801a13d402588530dba0234095838509ce23840e481fb065201544cb4143932a09c2095c04b09ea003436e85f90096003442985fb09ea003402588530c0a131c0d8819901b2181c02a84a91042050c17d812a82871854335814d09da0fd2095c4a902c612e41d885f50c1216642b4887c81b317ec2fa84a9096e0ebc3c28238811b012c30284f5001a214c36e86f907f2131c0d8887f083a02340cc8072811b13d4006838509ce23841948285011a0762039c4a900e625cc4b580d903c613b422a40d98c1e18c432282fb12a501ce48f84a900e6183c32586310c8a035c17d83af108901ce48f84a90e3a01cc06c863f0c3a19dc17d83af047103662548445134501ce0e285eb0be2155c28c899109da1f4c0ff404b80e6181c09584f5001a131c0cc86f907f2036414380730c0a050c0d9842f009623e427c891f0bee075c31987bf042e173c2ff41d7923e075c30a88210b89075e1d782fb0a4614942dc854703ae177430841d784aa235c2fa41438bee181409584f5001a1be406c828700e6050c21581c9070a1e1448f86090bf60ebc258853d0bd615920e4c4e7128e287a0a1c4f5001a131c06c81b4825723e43e3800d0df210a427a84c703320fe406c828700e6181449287370246050c095862d0c3e18bc3138a230512168a0a1c61b0c1a187430a83850652139c02481e1064e094447b412b817a0f142d885510d59048e47c87c7001a1be421483f90c0a048c18a891f0e6e249447c82fb0a4a16a44d541238c5a187c31782fb1445036e39b892511f2048a06cc07309ea181400686f9098e1af40d680d903ee139c1c280da8247022417d86090246240430d4123896a14942d485e50e82159430740db8d7a06b406d81198cd2110c16040db85f6181c25a87d481b30e243f381f9004a076417482e7085d022631088d1127101ce27a800d01121af426381991106219c30280d911f21cdc039862112021932039c3b100e60804113865880e713d43178073029a24ec4a889a309ce17c40f08896811317e404480d9801a1be420f85f4815312e42e740898302181400684f50152022441680d9001a219c06a84f51106003443383e681b30034313886706d60e142f0808d13ea23e441b8024811317dc25c8605001a1be443383f9011102a6302800d09ea139c1c286f9098e219c1fc819900e6035425c80a881ab240433540a98c0a022639b82fb07621bc2039c00d00e5012e0f981f5004a0e2400682e904121da2006c3430bfe13d4006804b01aa02a40f8808900aa0d1c1a189f9065e046406d40d5801a02a402a834709ea279c0448709067e0d0c4fc832f01b2069c3578129006a048c32086430c921a7c06a412393f217fc2eb85870bd601ec06d40d989ea0cbc1a183470096078400680a900aa279c044868313f217ec39b85ff038a036c27681230bea15a43f54089801a02a402a804b068e0d0c19f84f5116210440d381af0466251c34b8a2701b224f4044812b074d02a6006804b068e0d0c19784f5015207dc0fc802508e61b940a188b103161d7a0a1c5f50bfa27e42ff860508160c5a054c8d9015218141d8833f06861fd44fc8347065e17e430085ff0c0a10fc25c835f0a2d046619f83430fea0d1c2fe86050762101c21d85ae81530034025833f06860d1c27a88b10232251c0da8137133202a43044137882211a420d87db01f224f41eb4119882207cc36782b481b31c54176400d867e0034300408593f2198432781d70c4a0574380400d809600340fb81f9004a13d40f8833f06860d1c19780d902320ba4237890d0846021430341198fea26fc02b89f90232179c2fd807b0c1104662c785b50b922524304860709da12d423189b5034e10bc462887500920c7c12a8611087a147a06cc2bb0fea276c0d68925067a1cdc08c858f0b6a03644a488cb026e19dc38c8658826f27e40a189a30bd617942d689cb078608ec32b835f08b61f2a08cc73713f2179c08c84b50ef2057426283f90246198c32c8675061618ba091c5e70b5627e44d1837d0c85046621a867681b31cdc4fc85b51292071408c86570cc2084c06c4119838a24943fa89f9096a048c32c864f0caa0fec276814907020d7c33e845b11f6234c295825702321bea091c123126e0724177412390d219d2042c9f90bfa17fc302835f07fa0352006c04b03c20cfc1a187f513f20d1c19784f5123e003404285550b1e28c42fc8163026e048c3d788090c0e17fc2fe837f06be1a4c1db822f0a2d04de2fa8163123e1fd43f881990d060c7426288bd0c0e18242fe83f9046d021604285f880f7)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc321405380a617d2072c15b086502be19880ae80a7014c0fe807501361a0c07280d90c060d6c4a68609029a180c2fc84ed0972117c22e843d0eaa0bec1ba88330be210cc14e851902ce059438d867a81cb014c304807504e601ac04d860304ea1fd44fc83db01bf17e4276843d015d014e30484ed03fa01d404d809708b2003c02981f703f20094290826311521dd439b818b0bb213144fc857903ba13842f68a0f05ad014e04d807508b2025c30484ed03fa0fbc1f888df0e0a097c07580530daa037c06c88f90fda17ac2a582cc81bf025c04d845907e2182427681fd00d627e43fa82c504ea25542ff85eb0ede152c11680cf059903661a288ec80eb01ac03a8600815f0dd425c87a5086620cc2f5816702ca164410f831880eb1164304809b00ea248405785fd01b2180c19a835b14721d542d084990b2227dc3d4894c81b317bc2d28a390c0502be035878480eb026c4428097013601ac3048075015e180c0d5845907e21f6c0d780cf127a008c38983d50872236430087fb0bee12e41ba84eb095a10ca067c3d7015a1fba057c097137501d603a86090c0618142fa83b10876036203ac70900d6025c07687c3015d01ae006806b019e01d40d981af033218242fa86030c0a22242fb40cf812e26ec0354075812e01ac03a84f70e8501d622c8097013601ac1f889bb035e0fb2035c09b012e1164512806b019e22c440b833f0d8e0b141f88757015a02c4274880d002227e4304896f0bf610f406f80cd001601d206fc0e5024e1d3203ac5f10a3217b43ad84e90e9a071403a8a0b0c0617d41708680819f025c03586c713f2131426484e9067e0b1439b889f012e01ac36384c509d2132419f83410c12197416285ff015317f4251860480d7037c04d809708b201ac05483ed07e102a600680df058a27e4490809b08b21cdc05480cf01f2046432e85ff05ea0b2a08cc9210b0e17ac26640f981c62042067c00d1242037c03587370152026c304809708b2003c0da877506de033c132834105922042054c2c513f2227a035c00d01be0b144fc89210c12117422f809b012e11640358737113e02a2035c1b1034e1f6c3ab83f10e26050403584db0642130a035c3f101a220340d881a7001a066427384bf0652012403540a98362037c006860901360844054865c81bf025c3a180df09b61a8206fc09b012e116451283f101a2204c00689210c12117422f81990092063407c894501be01ae30185fb0bfa17e42fa886302c60534206806b030503e619d809b012e1164512881307e2003449086090a5a0c4c1ab82b306e209344e483d501f217ec2fc85f5021710f443e886f089d03b60d789ba81b70d644ef40af8cb2184432a86510ace18cc31182fb076212e437840978136107c2fa809b082209bc04b85fd015e003404d84110e6e182430180d98c0a0d6c275858b05561db42f780bd0b4a080c2ff877b135217da06ac34310a502be00680af0c11033e2fa835b019e1924320862107622172067c8f9029a0b8c3958754815f026c2088097083e180c054c5f512421cdc2fd86050bfa162c17084510d01026e4fe8608812f025c3044099801a28d40d581f109ee0d0427382f30326008c1c84097883a27f2046c411078101e60bf80cb00f205f2044c247084a0d1414a8291058e0ac202ec60d0c66017431840878d2208aa042c8b51182258a039c3250eed012e42d85f6803323c44ca824d0625005e437887c801b13d400680170ae61be42128085010e006451a885303fa131c21383f90d76012c039898c810f0e1419389ed055d021600c800d002e28d442981fd0df2109c21283f909ea131c35d8573040e025c04284e708b2012c193832905a6050a025c8d900e619ac33486150c4e25fc21e81cb095a16d402582310a4e0d343da40738c122364039408589ea003400b84c70032082c1068099146a214c46c81fd0df2109c21283f90d7615cc1c2839f0c120214067830f079a0f44097810b010e01ce303845b0bee12b403940878cd2185431b83b5131a10f423388ee810b247c30488d913f21fd41d0866904621852039c3b505f6200c30887390fd1012e48f83b5087a17dc25684d50bd616dc29e82fb12fd006600b800d0df2109427a86bb0ae600641c2804b039211dc0b7404b870a005c00686f9084a13d42b9838711c227bc16381d8803313d400680170d76181c2fd8017001a1be421385f50c02005c00686f9084a17f412a801912ba13d400680170ae61be41fc8255009601cc31786dd0c7d01ce2d9886880970574256804a80ab10f422b404b896a0bec4668608803313d400680170d760ed43034017801a13d4302804b08b2021c039808510a61b7437c84c707f206c4044805508ea11cc0ac83890e6e114c00c83b1002d006639b86e10032026c25481630a821904054864480330d7c3704017802e02bc00c808d05da21b2057c01b06d20e94156830e813718c431f89110c190236254808d026a1352046c5eb0bda16b42e183c5078602c4116831302ee04bc08584368113021427a800d098e06c40cc86dd10a6021c30285f901b2181a042c073010e012c22c8605001a13d427186f907f20224492808d08e211bc21584890916123401283a5075a025c43081db0232065c07880af015a04bc1b481a1010a208413d408d811213d400684c70df2) (ReplayFast.packedGroup 6 0x6400685fd129a180c0f181c50d060cbc24f849d09320d6c1ba85610aae16445158185063210442df4047801a00644d481ef041e25345108a2d0c12011c03a85fc808f18dc3228615008e042a03ac00d0c0626a400681ef0032083c4a68a21145a182403a860702d61e4a03ac335003200340f789a9041e25345108609145a014c08e849d0932104435d807509b210e41f7872504a208642e5420f89361bd44dc889300a628b4304823300b6281404e8737095d07be0d386dd09ba064c024883d01a21bcc0068019129a10442fe8601023a127424d8603066a1d84303415580321802047ca3100f30cd42fe401992f2023c4fc833b003213a436d8a2c80330064047807913f20cec08e8499001a26a402981ef10ca089c0aa860702d6017406b87930c2105ae2e585c90b6e179c21e816b06b6113a0aac11d093612640aa855912fa10f439285cb0b6e0f7c3034155893612643ad85b902a907be03c801913f20cec4d48683011e014c006894d023a127c24c86bb09b2136c3af86a101a2012430185f9031215642ab875b0ad618240d1c5f90756183c21e873482f325b441c409d8952195202dc4a90cd90066047807913f20cec08e849b093225e44dc889303621b0400c82330d8a0944274809d00b60c3c1ab89a90e6e014c1ee85b50bce12a42278648813b27e419d852d046e0c4a047c09d129900664fc833b065600640478326813b27e4048c33b144101e64fc833b129a01e421186f312f101e6006894d047225e44fc81ab0d8e0cec14b809100f2010c02c809d0346092418782b707b2031c0bc89410fb2099c0f78025107a04ec1074239801a180c3048053129a08e44fc833b024217d211cc11d0bf610f41ad891081230ca435886d50656024446e40418082269c4744237856620bc00c4233895219ca118c4ad06b622ac4888620810f021c47742278936126433b863f0c3a286c4c7421f801a180a02ec05d0c7d085e1c683388187030c0d2402385c217f200fc023003e092a109c4ad0c15083630c84b10c15082e17089b10e49081e3ad87250c110806105860e83f307e420485da83f318741ff8676823b253408e89b912f1047625683f913f207e41a2811d040e03b410042078d6e17da08ec9f903f20d1408e82070c22082430e411d93f20cec1a284ad07f213cc08e860b0c461014316848108d2033c207824500c904761a280330bea0474303420b8c821034326407593f20f4c1ea8245018e1f741dd80750e25081e4fc83450bfa103430441f983f2081c30485fd041310342fa420787f21e52100c60b0c46103431741f987f207e209bca0909e611a409b840f058e12520fdc0c9112606c43ac830d02fd068e4cf81a283f31bfc4fc41dd904213320edc15b12c1074627d81f109cd02560e88094827f04fc33441d9939a194a002c6b1107a07e400241d78c7618e430682ab0c6507263be8190834313142638341085d06760d386c5117d065e42b83e0831b10642be418393f2084c2c04177858a0bd4165860282b313fc3eb4141875e1114464413f875e199a040c0810bce072c2568151030613a40068177010215242d581cb095a05740b683570282011c2f983b1027e28b41ad82fb0ce216641b784b5110a19ba09fc081001a17cc0bb854902b2085c4e98181028a1ab41ad813e831700344e24141867614b40a084c6830702042f38821099d05de04085e7039612b400682c502a3208426a4081801a0e8c2a485e7039612b426a859d087213a404088b108220632040c54902a2072c2f384ad09aa10e42ce84e9030602040c58176810300342118081137606361ea81991075062e2f3859d001a0ed40b741778306179c0e584ad09aa10e42ce8151001a05dc2a4815d028a1ab405883d5084625640b784b70b320bd417d899d067610f433541838bce1674274800d0f5e27120bbc1cb02ee00342f384ad12ea17320bbc1590dae18220acc00d0c0617ec2f3881882a3179c0a8800d146a056421181770c9a2064338417782a2179c25681cb146a05642118a2d0b9905662a485e702b105462a485e702a2056626184c909d2066426787530d5905460a885e7039612b42118a2d09a205642e687fe82b305440b6885e82a313dc261842302b205420b7c66f09d619da0b2c4b70456035c4e04159801a25da0a8c549039612b40ae8769033205cc01a800d0bce13441ab8311058905160b6831d0be904fe05880bd027e185a0a1c5dd0be905060cc857e827f220421581b302a20d143d04135854e0a9426a413385b60ddc1cd412f843a0a3a095c791066208b41cd828d102903ae21286c281cb162c09985ea811f023c478838281bf0cec3b388310089006619d89070656023c00c40af833a16d204dc5010f5d025e4d0823e80eb008c49e4053801a01ac300805300ea026c04b81230bf2026c03a8053015e06c4072860901be180a072c9f901b223e206fc4b909d617dc21e837501c902be04b809b00ea014c301806b0c12176406f8097013601d40298123110a182430184eb04e60f6c07580af0c61037e2ec87f513f2048c13983db04ea037a091c70f035a1e62029c0eb00a6180a075c43d0c11014e04b805301d603e63e185fa81d7182402980750136025c075863109ee2742075c0eb0fa213dc2fd40eb86ea12e427589f902c610ca057c9f905f6)) (q (ReplayFast.packedGroup 6 0x7140d385d30c8101be51680678bce25ba017c1bf0c060d8425589f30c020cc42b68035100e17da016c031001228d4516811d05ea180c1b084ab10d617ac2f285ef0b0e16442b785a506a6182439d802d00ce149401780b500de069c2e985fc816b0efc08e860302be18041988877043628340014067805a0efc0188009146a28b443585ef0b4a180c08e83610c121cec2f585910b0e12ac033806f0c0201d619888150442228a037c6270c46109409540678c060d84004811d006228d4516886b0bde1694304873b0de60ed43ef402d806218244928009023a0bd43018361006228d4516886b0bca15bc1a984ab0a4a00bc01683510bd616b40c0830500de069c37983f900ce0cc43f086690cce277406484450ee6113430a80bb016a04ba033c2f506c228b443585e50ade0d4c01783510bde16942f585870bda12ac3a58309060e04cc506806700fa00d410e817f016203a401d85290a620074281845f03ca01d2037c86b0bde16942f5859106c2189c310862b0c5a0cc43fb89c30292055c027402d8012047417a860306c200c451a8a2d10d617942b7835306a217bc2d285eb0b22161c304873b109204fc1988815114600b411182208063250c004803080ab1244302403189e61b7408e8603060a0cf43ca8a07085209d42fd84ef00dd00263018009146a00c419e84f30f2a10a434a86dd00e100c60048a3500aa180c1b084ab060a28b401889dd0196069c37988bf07f202c406280e98c9a1924072864a8197180c065864d0c92192c310860f017a0392065ca070c060d8425580b90bd618242fb81d30187181425285f4817328b43d284d10f1628444994031801228d4516805505ea180c1b0830513ca02e401880c30bee0b2c37487cc818706b426482f50c060d8425581c510d617ac2c38309006a069406180fb0d6220f44a0877d03ee099c51b40318012015421786f3006103160e284d681730d84326864909461902018c5f70e6e02e2004c00909e613a41a080550c060d8425589bd03b900261a08055001200c43e181f1085e0404388805901fe05d43ce8750806301541a08821001202e40298925065e0bd430183610956046451685f701b60c240ee81a7136a00d42f581a107f206942d6870b01620312004c341065e180c19e8009071a0e3c19184e503da1b540384009867a0d0419780550c06002449881f7006201c2004c05506820cf43838821124a0cbc30183610956002423781d100e20674058818b03ba17ac2d683c50c0901c6503807080131df4012887b00b203c4196800904e103161e2865481730bd4301836109560c140b682cb0b0e17ac26a82610501022e08c817680ab0154045842501f102ce21e870a8117022c059405580aa022c0d3873f0167238c30340558c0613bc0fe808b06c212ac4b886070bda1d6c3048055035a27a43db40558c0e17d402a85f68117180c19e84f31442042c21186d70efe1314197819900e317ec27785f50bfa0bd41b084ab12e217ac2c3830706ce08bc2fb86eb05f20d8c17f406f8bee057417a836109560c143e681d30eba17ac2f281710bea17f401b85870ade02e405983670d160c1a01dc2f50bd617942f785870ade16941848353103e00a401d403f8c66070c31d40218c3e1e2c318401b84fa033a00ac1af11621314462895b02f600541e8813d019600fc4a280710116006c010822905e20f3c15c4015825a0054037408386b2020c27881fd060a27e42fa80171309020e27881e303fa11e40b1835903020c1424b89f905ea004406285fd014a0b844db85f70382153c01c89e1103a0204420858701060ddc2b4836701d107be24b85fd0bfe18143fa860306b223d20c9c5ff0c0a0ebc35140e98a5207fa04dc09b08221b2407440878c9a18c4325860f02c6021a0c8c3af0a21037e19d84ff01be08dc261418d8dde269208bc345109902be1d780af0e79039e25b83fb0b6a172437387a3057e096a04cc09903e213dc006811680cb1f0c279800d08d21c0c46f82eb04d20192018c1a70daa1b14073803081fb13cc006841708d2282437e83f108ca1e3407e82ea830b13cc23486df09ce0c84381417982f2182c310862904620b920bcc0810b9204444384127887a17042f587b506961332064c66501ca19aa053c0c9083e1b0409383d703f60a2c053416b89721802083c41f09e606b44c08123020d04ee4748944827300cc4a68282824b23cc227411d9466180208bc1ab0f86226c0a78191032611dc35341118e6a1c94308409788b61ed4223809682131064234818d121904162ee854d0a1d03ce44581790a59029e0628011014b032421381b1020a042409d8127024a1c9c079409d882203b435d87af09c61f6c3af82d1044a033a03ac0a5014e04e202fc99b07a9016e02f8061022e044414c401993f200643b5894c803300644bc404783661c3200cc00d00320474023832f00ea26e44e7805b013a085439b8053030901d602389f900ea1dea085c4f30e2d01d603a810b09e626d4211894c82170034519800d008e014c2fe832f023a180c085860882ab13ac105410b89d60d6c08540758bfa055403a816b1299061625484eb0aa617cc105416b81da011c197800d023a126c45e841100a605ac29785b70b96249a0b5c6770cde05bc1ad8375021710f41054075803218042fd80470bf2) (ReplayFast.packedGroup 6 0x9d448f811d0c060d841df80470bf61e9c3c5825501e100a6300801b0c0e00241828275123e0474301836109560ed417a85f90c0e17dc2fa81450052035c0ad82fd0b32129c29e85250a76145c2c7859b0b060954026835105f20d8c14f800305fe02ac08a810f053100a60ad82fd075e216405e85990a46129c292851704b2150c2c785b50a2a15442c1823d009a05841b180f68037002430183610076006c014802d0bee17ec27786050bf21a142fa402d8052006c01d804f00120bd425584f7005a00c43048a09033223642fa85f90c0218142fb84b907622012018c01b0012208401d8305009e09d408e82f50c060d8425584eb04c217ac2f785870b22169418385f9073608b416c889104a2180425c89f6805b00b402783050fc900b600d8603082e107430484eb06c202a2014c04f060a00a407689a9083a0d22014c4ab005227141414029803600ec182804f04ea047417a860306c212ac51681dd0bd617942f785ad0b0e15bc2d28309060e17ec1a9881f0c1200a45068605142e17d200dc411003603b40198a2d00760c140278275023a002417a860306c212ac0388a2d060a09d41eb80c707760944300802d0bf1006e208803b009e180c182803109ee1aec446805d09d6182423487bb0036239a02ec04f00620c1427b888d08220474004860306c217dc02e85870bd6167202ec5f7077e0c1413a82f506c212ac18385f9045a056c30084130e6212e421c858f0b3e01d44474031877e00ec182804f04ea0474004860306c217dc0da85fb0f16074c50484ef0bd617bc30486010b0e16442d28031094201d201dc04f023a002417a860306c212ac01d83bf008e01742fd84ef0bee1e2c2fc86010bd617bc25c815b0b0e16442d280750a79017601980a68077107c182804f04ea047417a860306c212ac410805d02da11b40768053145a077441985eb0bda17942f785870b8615bc2d28309060e17ec1a9881f0c12283410e803b0052181429885350d36140c087850c80bb0c14027827500120bd43018361095622142fd84ef0c0a07742f585870a960c2418385f90bee047c461404f809e180c182807d00ba20841b084ab110a03f4045407d8ffa0d04132832709be038a02ec04f083e090c027804701fa0172038c22d060e161c2f580dd0c11017600486030bf6182404185f8809f013c2088070809f0174046800f009e01f2046c18503ea07cc17b870280fb208430184ab00a61824384870b0bf901c602e84f7060a180c004800f009e2794076808d0d3a22c406687c9015a17f42fa845908d20fcc304825109d60374170840d04ed01be104870a80d3190410080b280bb0024007804f01fa28b430183610956014c034896f0c1217b42f8875b0a3201740418201034501a651683610956208438481dd023217b406d875b0221013e20e87fd06820994279894a805b12e4398858f10290026004802d07ee0094027802f09ee139a027c305001200b400581950c06009440989e500e100962398475004a124c48a400b88421e0c005877d08e600ba005c1a7032a1b5441e800b086100be3be826d031e0cb2016c0090c060d84255830500d200b4017896f050625c2017c069096500b6182800900d2180c25985ef0b4a0c1400480690c0618040278411005a09cc51c83490f2a1822016c305001201a402783bf0c060d842f785a504ea047430082f50bca15bc1a8839b057a0b6425585eb0b0e0c1c10e829f035200b4250802f006101a60d58a35069210744dd404f8c060d841828275023a17bc2d2839b05b20024027860909e6105c3ca833d02120d22027c60306c217bc2d2830504ea0474300839b05b20bd425585eb0b0e0c242f2856f06a601a41a88307043a0a7c01485ad00120b8401684a10c0a17f4222841d024628542fa8887078900b617a8587060e08b42c888150bfa094420e8123112100260c082f50c060d842558009023a00b4197806f019213a427980e9013217ac2f685e50bde161c2c8856f0b4a0c241a9839d0c021824099802900fa1fdc02786070c0a1114098409981d200b406484f309d2002418283490132180c1b084ab129d03a601680c9097e13a4004830501d2231407c886b037e05f44948875134e04ea07cc3bf005a03242798009060a0d2404c8273065e047417a860306c212ac2f585e50b0e15bc184830706a20d4c304802f00520a7c10e803100060ee430340e9877e00b406484e900120c141a4809904e601bc197811d0c060d8407884ab12e103260048305005a0d2404c827300de0cbc08e860306c212ac06481a701d20efc07889d90c4213bc4b840f185ea0d8425585eb0bca161c2b78309060e181c1a8835300520a7c10e83b5000614f40af85f681d306b40d3802d00120c141a4809900de047417a86030bf61c8c30384ef054621242fb40cb924a14f2064c009060a00b41a480990c060d84255889b098a0fe42128429019628b445f80b50162135a062c5e702a102ee1b084eb0e921cea04cc4f711360262037c0090ee100c617a8361095613ac435874b0bd617942f785870ade1694184830706a20d4c0998a0d0e7600a410e807d0482000c2b8801d08be044c34c402d801200c43b8802c8063002451a80310c0601bc4a880b5837e071439380b101d101be51a8a2d023a180c1b084ab00de167c304873b12a2))) (q (q (ReplayFast.packedGroup 6 0x492013c02706e6013427b860101ae12dc0b1833b0d42241c3a1882d009209441fc8189008e1564029880a809b009c1b980d701ea003425b8181023a0cec3508907009209440238053137e0f8c2dd85b70ab6172c4c7837b0f2625f2023c0d701ea12dc0b184f3144220b44928707032d009e00686030c020cec07a8181008e013402780270bf5013e410800d00a610bc45c803a809b288401485c90f7100a630484eb087a00a2023c789038a13bc2aa825d005218245108820807f163c1d4401f80be120400f80ee807b167c011403b8c921904323864d0952101c38540078676001a011c023073500e6300803785f60ec429e402d80a6248430286090bfa0ec421d84070cfe148a00ac6430c4a066c2208095002a00f42998050805701fc0f388408053179c2cb835b0f4a127400c8350802b00ac00a402781be03ca010c7b500da0a7404b401d8bd6179428d856f06a60d44030806300320a7414d853d077a06e200dc5ff000300340004015804e061a009c1430c09002620886cb013614042ae400381861822000c0010c12000402980030c0613ac0148021003600241b084ab087a03742f6875b123a004c32b84a30e1619cc42889be8027180c27580dd0bd616dc0018029062a008400d80090e3e23bc009865510a21842001c0030c0613ac01483150002008400d800909560d0436c89a9002a192c318860f002612dc20180d70c921094007894b04a2014c1f185b7024d005601080290682000c36c860306f20ddc2758001003600241b084ab038a13442f585ed0b6e1d6c00a8425001e252c12880530c0e10f427582f506c212ac241829d076a147c30684b711a60f940b3868e802b12ac301836105ea13ac0e284d10bd6161c0108029068226a400186d9062a000400d8009003a0c2401a860509560d8427584d10bd617b43ad85ad088a07e400a8399005a06640bf80b10d4a18f40cf861a805b13ac1b084ab09a217b43ad8015088a17c428c8305040a07a423e80130e9d00762758361095613442f885190bda1d6c1cb8395002a18ec4978619033e081200ac4eb088a07e4243860d0c36004e1d7802c8007180c010801b00120c14001832f13520cbc27589e50bf2181c2fd86d9038a09742fa40038c0613ac01480010042006c00482f5060a0db41b084ab000613dc07689a900a60fe41a080130176082c0df8439104222bc00a40138c66195c0b184b7087a0ed446940038c0613ac014800105ea0d8425580370e760e6c09982df007217ac2f685e50b0e170c2b7830706a20d4c1ae806300c2000c222806b05ea0d842f2856f06a6018c25585eb0b0e0c1c1ae801310960ecc3e5401385ea0d842f2856f039a093c47d4003843a090400185710aea0074009845f021a112c28540398c060b7c16c84eb00520004010801b00120d84255830500f6060c26681cf129e20a4318864108fe11ec284885102c60d04212891b001e1a0c307829304a2059201bc4ab00ce167a014c0010c06182427586010c06002400d80010c1200a401c80210362002400d8152805300dc30180090036008408e816d005100de01089a901da180c004801b000218241828349084a00dc01cc5f90c0e058c0a08604806f18dc3348667027e00b2000c02109e600043bf811d085203b44e7816d00360024301802986c212ac01485eb0bf600c627786d280531a0c48f85570c0e17442fd83b502d1000601089cf00360024301830500021c1c492882103ae058c01484b7032500a6339861b0556195a000c01b0c0e008445e84f30d2a273c01885f5096e12ac2fd89c5000215543c440218bee008401f8047001200a40a284f701d6180c18289e5009e00ec17a8361095605740e588010bea17f42fc8039006e0ed446d83330a2e17942a38253026a071a01fc04f0076002430183610bf200fc2f589d8807f056c17a84ab076a14f201dc01b0c0e12dc018c0090bf1008600480211176013a010c01b0c0e180c004801b00520c5401d8021006213a427b803f075e275417a860306c212ac4d988d2807f0bd41b084ab0ce618ec4f88649096e02e40cd86890bd617c401b85570a7a14641db83b90a0e14e401f807f03ce244a01fc0510e4100c6010803b00520024301804d009e017430282f506c212ac1d7803f0bd6162c31f865902b600c201fc2f50b0e14f40ad803e80bb01744e3802880bb013c014803b0042013400482f50956017431d89f10c321ce433a405d80120bd43018361095618241d784eb088a03940ed88d2809f006c303404d8036180c1b0804d0ce619dc0b7858b094611142f586570b5a271c0fc89170c350136004860306c212dc31d863f09d6128c0728633017a271c3064021807600a400d800909e624940ae804d0efe00844e988210c0e12dc0eb4021805213cc00d803b0c060d84492800902ba01343bf804f0b0e17ac3c58021096e192a027c2f5060a0b2a026c2f50c060d84255853d0bd6072c0a8403b80520c5400d800905ea180c1b0861f0c5a0b3c31584b7005a18bc279877f11b2188c018c33711e900b625b82f506c212ac275858b094611141fd85e711a622840b3823508b6039a014c0090036247c17a860306c212ac18285f90c0e17dc0ad8029005a18140f783af085a14f42f5858b0f1618242fd84f30d9900b601485f70012180400d8607060a) (ReplayFast.packedGroup 6 0xc1a0800b001a003c0448005043e0d6c30283fb088a22841168313006a012a016c0030016001400681d9005900a601084a107b6000c0058005043e00340d689e90c9e076432c833b0d8e04841fc865506b62284116804480430f6c001800b000a087c00c8a2d12a200a401881ad120a1b1c31186410cb219541fc80810aca0ebc0a480e5088a0d6c2e485ed0bca228405b80bf0b8615bc0104031800a0f6c01488f912a2002c51680030676087c1ad86bf0bd616dc01882170efa181430483af07f6228411680770626021441a8251079500c6001800b000a00b602786588053002c001833b000a0034090800f0112014200cc3db0006002c331864f0682277430984030016015a001c01b0022002c516800b0c12000c482821f0046003408e835b010200f2001c5fb000a17dc2fa8601000a000c02e82fb0ed6181c3b880548007087c00c87d101b213a41ad80050bee00144a8800b0f3e17ac50380028033087c00c802380f2180200cc00b043e00343048a2d023a0d6c01180290b3d002e005841709e6006c4818743005a002c20b84f300361d0c00c816b0bf1006600d800b09e6105c4818743003200b619e80628033002c20b84f30e86240c10f835b000a25443de88d912f204dc302882109aa00e42f54011800a17da005c01b1206004419d800a8023006c48187950856011c005c005043e016c2fd40058016087c0188005002228b439b85fb06b626f42274005939e0012008c005036200c40088427112a0292002c00b0c0e003410f800b006200b402380050bf212cc48f835b0036047401382fb0066023c2cd858f06a200641544005801600c40168047043e0d6c00d800d034e042c0208005015a253439381bf018a163c01b84ef13fe19041d48644806f00b40858821001600c4383821f06b6003402384f30dba0cbc4a6801b034e010400280ad0e4e06fc26a85e50ade03142cf817f0086077c08d809f023a1804302839b05f6144c1508351025e0d4a016c00b0c0e087c018800b005a0134300402d945a00c418a802c806300c43b5801a8063002c30380010016249410f800d006217fc1a286dd0de613a41fc84290e6e0d6c05a84d30bd616b430284a9078a0f0c058822d0e4e24d42f440318062280c2ff40318bea00c44fc8903003217e4005892500a600dc39e8403042900de2fc84b7001616d42dd85270ab626444c589e2806317e406b84b702c6002c01881e312be25a448181f900a625ac459803b087616d418083030abe149c2bb869b00da0d3c0db81bc80631a0c2fc81630016087c11585550bce006c01b835b00ca00c4043403b896e19240c8860e806f087c006811d12060d6c516860910860bec019859b0bd60d4400c894e806717e42ab86070bea1e242fd402d801a04742fe821f06b61634304400b805a180401d8033034e002c1fb833b0d8a0c9c26e83ea806700ec20f8411006e00cc4a6801700c100ee000805f007606c436385fe80bf069c363800a807700dc019803b00be0186326821f00a601a202fc0330c8200dc100864d145a087c24d801900a610f42e3403b8d06006c10f835b0bf2005c24c849d00320f242b585690aae165c39487f306a1005e10f835b0bf228b430485f5002e1b4a01bc0fd006700cc3fe821109d204e2019c601005b006c17d821f06ea00b424c84b90bf2069c2358033102e22c419784e909b213743ed86d506b625bc1288049063500ce2358053034e176402f800d0e121cdc2a0803a805b087c016832f066a224c2fd85f50bfa01842ec80d90c12069c30280370bf100b610f802d032a069c23585d900a617ec30485f50bfa0d6c20a402d80660bec0168033043e181403380610bf5019e2fc821f0bea17ec01b860880670bec10f8375001a00cc03385f90bf6248400e860880cf00cc208821f06ea26d426e86d5009221e4014858e803b058c0e2843d06b60074269406189de04e201bc16308f213c421d80530f2e172c2e48061006d00b62fc8163043e00342368a03129a00b2032c90301fa011a031c41700c90106094804110e9001635880050319018600c898680bf06b408383c680bb0034301805b8c0e18041ba84b50bfa0cd412a87a70bed01460288047009e1822028c0471459013e0068047137e014c21e8178809b011c0068921008e18242fd85f50c0e011c4df85fd038a014c0a684850b9617242db85e70b2e1afc24c80d305c20d6c35f81250936127400c844908960f740278354808f006c04880010bfe181c0268047062a069c01385f8808f011c026c4f30d89011e0da80470e0e20fc116860512a2144a023c315001a13a44ff86c5004e17e40d38821124a17ec2778a010ca5009e013800d02c60604300804d00a6011c30886530cb213ac1ad843d00a213dc32081e3038a113c2f685e50b86146c3da89eb00b606ea028c33b0d8a1d0c0d880f3084e08dc0224047809a014c19d800d008e13dc4d487690e8606cc1fc86170c3a084c0594047809a014c0068181145a17ec023867100a20d5c0794051887a10040e281e3096e058c092844f05ba17ac2f685e50b6e1d6c28d87a30e8e052c0dd804f84a60a3a023c35b00a612dc0238051009e1004304405183c60cec0c0873710a2011445587631071013e22782070bd9011e4df861d05c2011a026c33b0f2a10ac2fa4047887a)) (q (ReplayFast.packedGroup 5 0x1d0c45881990aba17e43d7848101a217dc0678245003e10e43e281e1013a242c02984ad0c0601bc304401181021552000c0010bfe181c008821f0726005400b80250bf2002c1398027003a0ea200bc21f09d60e4c00b816e802b087c1ad8011072604740058273004600840128015002e0b842c68018804b000c3e1833d029d0086008800b04e617e40028011043e0e4c08e800b04e60bec047801d8b1e02042fb4019903a189a00bc00b0c5e19ac040803e802b087c1ad800b0c5a19a433b80810b3e080a008c21f07260cec18a800b04e6000c27b8a350e8601142fc80f307f208dc01383570f022884316867702de014c371400b8036002c2fe8601068a000c27b84c307f21f4435c84cb135228d42fc848f00a6181c008861d0cea02bc3174011868a000c51a85f9091e26a446c84f709961ae43e887690332181c25b892500a6130c1fc8011041a186421d8015045a09fc3b9882b065616a4181830100921aa42de8687030e24ac03681eb0d1d00561a2800309ee132c4d4860b0d72186451a85f9091e1f4430384b700a6130c1fc80770626021412886e7010216d2008c345000628d42fc848f1352236427b84cb0d721f443b481990c0e12dc492805309860fe4006873d01ae16d42dd85ab0bce156c1b7818900921acc13f882506ae13ac2f1400b8016087a007c4f70005002e00585fd00060d1451a400b8bfa0d14001848f0bf212e40b1800b0ed626a417d835b0c1223e4275879f019617aa005c00309ee1f42001c0030bf5001601386688007001400185f909720bec10f837500161824278801c800b180400d85fb001e0c5400185f9000a0f6c01340058c0e004400a83bf06760c5435d84e9000617e40cd81c103c6001446c800b043e12b4040835b108215542b4868902e21e3c30480930baa075405180a10182038429f853710450056008821f004213c400185f9001e0d6c3448035000d003e00a80030bf6003c0058016802b003c18a8005000623642fc800b043e01f4516800112a20d6c35f85eb0be2152c2ab8519003225a433086250c8612dc0cd81730056005200cc21f001e002c516800512a21afc2f885190bd6155c2a5842d00fa0d0400188d90bf2045c0cc86070bee1ab425b85fb02e602c40f188270e421f0401a80d10092051c18981030d65003e0028978800700042ff8003001e0fdc01289070d4200bc273826d04d601644a087ab1312072425e8980801f181c00586090032003c20085ff00060014005821f0676048439b805311f21c2a010c00b0c110066007827307b6000c0028050801f002c516802100160f6c014802d0c1212840028019140e) (ReplayFast.packedGroup 4 0xe000400789e7000600340058273043e008c002805300121c2439b835b02aa1822001c001000e000c20880ec800f001c303400d80060004006801a8013006c00180010012003619d89a88013000c000801b01aa0472003c00b000a18240018001003603540d784f713521b14301877b023a13ac1ad858c800b000c00088bd000a0bec0038604800b000c00d800b04e6000441880d50d6e13fc3c3814f0bf206bc5048004800f000c00081af1412181c25480030036002c13980011062035435b84ff0f0e053c2fc8765065e04740d78a09004e0ebc12a884e8003006c00488f90002000c00384e90d9e002400687b302b2066441085f70c06072c1ad85f500e61812006c00d0c1225d4003c001000622142fb800700120004001882102b2066426785eb0a96004a003c609000600440cc88fd0c06002c17080070012002c139811d06b6008c40d879e802317d400885df0bed00460048604800f002400582730006000419d8767001a23e44428a350ed2001c41080530e1223640cc8035002217d44bd801509d624043144015820a18ba008c00b10b624fc38586288013000c27b80030002104435d855d0bf2002425c877a801317dc008800b04e6000400180090822)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 6 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h12 h60 h63 h76 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have u127 := (R (R (R Z4031 u12 12) u63 63) u76 76)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u29 := (R (R (R Z4018 u12 12) u76 76) u93 93)
  have u45 := (R (R (R Z4023 u12 12) u76 76) u109 109)
  have u53 := (R (R (R Z4027 u12 12) u76 76) u117 117)
  have u62 := (R (R (R Z4030 u12 12) u76 76) u126 126)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1610,Z2653,(R (R Z4022 u12 12) u76 76)⟩,⟨(R u7 Z694 7),Z1829,Z2880,(R u7 Z694 7)⟩,⟨Z986,(R u57 (R u45 Z2081 45) 57),(R u124 Z3309 124),Z986⟩,⟨Z1322,(R u45 Z2395 45),Z3696,Z1322⟩⟩,⟨⟨(R u71 Z312 71),(R u1 Z1656 1),Z2683,Z4050⟩,⟨(R u1 Z795 1),(R u6 Z1918 6),(R u57 Z2920 57),(R u1 Z795 1)⟩,⟨(R u6 Z1077 6),Z2201,Z3373,(R u6 Z1077 6)⟩,⟨Z1386,Z2466,Z3760,Z1386⟩⟩,⟨⟨Z457,(R Z1716 u2 2),(R u53 Z2757 53),Z4090⟩,⟨(R Z868 u2 2),(R u7 Z1971 7),(R u124 Z3098 124),(R Z868 u2 2)⟩,⟨(R u71 Z1153 71),(R u124 Z2257 124),Z3498,(R u71 Z1153 71)⟩,⟨(R u29 Z1482 29),Z2547,Z3805,(R u29 Z1482 29)⟩⟩,⟨⟨(R u45 (R u29 Z596 29) 45),Z1777,Z2812,Z4117⟩,⟨Z929,Z2028,(R u127 Z3247 127),Z929⟩,⟨(R u57 Z1226 57),(R u62 Z2341 62),Z3593,(R u57 Z1226 57)⟩,⟨Z1534,Z2618,Z3866,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1620,Z2660,(R (R Z4028 u12 12) u76 76)⟩,⟨(R u71 Z720 71),Z1839,Z2886,(R u71 Z720 71)⟩,⟨Z1003,Z2140,Z3320,Z1003⟩,⟨Z1346,(R u127 Z2416 127),Z3712,Z1346⟩⟩,⟨⟨(R u1 Z373 1),(R u65 Z1679 65),(R u124 Z2690 124),Z4055⟩,⟨(R u1 Z811 1),(R u70 Z1935 70),(R u62 (R u57 Z2951 57) 62),(R u1 Z811 1)⟩,⟨(R u70 Z1100 70),(R (R Z2219 u105 105) u123 123),Z3384,(R u70 Z1100 70)⟩,⟨Z1406,Z2484,Z3775,Z1406⟩⟩,⟨⟨Z474,Z1736,(R u62 Z2767 62),Z4095⟩,⟨Z886,(R u71 Z1993 71),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z886⟩,⟨Z1172,(R Z2271 u76 76),Z3564,Z1172⟩,⟨(R u29 Z1487 29),Z2565,Z3827,(R u29 Z1487 29)⟩⟩,⟨⟨(R u6 Z638 6),Z1784,(R u127 Z2837 127),Z4126⟩,⟨Z937,Z2045,Z3264,Z937⟩,⟨(R u57 (R u29 Z1234 29) 57),Z2366,Z3615,(R u57 (R u29 Z1234 29) 57)⟩,⟨(R u29 Z1545 29),Z2627,Z3875,(R u29 Z1545 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1635,(R u124 Z2675 124),Z4036⟩,⟨(R u71 Z732 71),Z1849,Z2907,(R u71 Z732 71)⟩,⟨(R u53 (R u29 Z1013 29) 53),(R (R Z2166 u105 105) u122 122),Z3331,(R u53 (R u29 Z1013 29) 53)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2430 u109 109),Z3719,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1696,(R u53 Z2706 53),Z4064⟩,⟨Z845,(R u70 Z1947 70),(R u57 Z2955 57),Z845⟩,⟨(R u7 Z1116 7),Z2224,Z3412,(R u7 Z1116 7)⟩,⟨(R u124 Z1416 124),(R u57 (R u53 Z2493 53) 57),Z3783,(R u124 Z1416 124)⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),Z1746,Z2792,Z4103⟩,⟨Z898,(R u71 Z2002 71),(R u62 (R Z3181 u61 61) 62),Z898⟩,⟨Z1207,(R (R u45 Z2297 45) u61 61),Z3570,Z1207⟩,⟨Z1493,Z2583,Z3833,Z1493⟩⟩,⟨⟨(R u70 Z673 70),(R Z1795 u67 67),(R u127 Z2841 127),Z4143⟩,⟨(R Z947 u67 67),(R Z2062 u72 72),Z3284,(R Z947 u67 67)⟩,⟨Z1291,(R (R Z2379 u109 109) u126 126),Z3632,Z1291⟩,⟨(R u127 Z1567 127),(R (R Z2642 u113 113) u123 123),Z3879,(R u127 Z1567 127)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1639,Z2679,Z4041⟩,⟨Z781,(R u53 (R u45 Z1860 45) 53),(R u57 Z2914 57),Z781⟩,⟨(R u53 (R u29 Z1022 29) 53),Z2191,Z3339,(R u53 (R u29 Z1022 29) 53)⟩,⟨Z1375,Z2444,Z3735,Z1375⟩⟩,⟨⟨Z440,Z1705,Z2753,Z4069⟩,⟨Z856,Z1952,(R u57 Z3015 57),Z856⟩,⟨Z1132,Z2251,Z3424,Z1132⟩,⟨(R (R u29 Z1450 29) u61 61),(R u57 Z2503 57),Z3789,(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨Z519,Z1763,Z2806,Z4109⟩,⟨Z913,Z2011,(R u127 (R u125 Z3239 125) 127),Z913⟩,⟨(R Z1214 u72 72),(R u45 Z2330 45),Z3577,(R Z1214 u72 72)⟩,⟨Z1519,(R (R Z2592 u113 113) u122 122),Z3840,Z1519⟩⟩,⟨⟨(R u70 Z679 70),Z1823,Z2859,(R u70 Z679 70)⟩,⟨Z979,(R u57 Z2074 57),(R u127 Z3298 127),Z979⟩,⟨Z1312,(R u45 Z2386 45),Z3651,Z1312⟩,⟨(R u127 Z1579 127),Z2647,(R (R Z4017 u12 12) u76 76),(R u127 Z1579 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1612,Z2654,(R (R Z4024 u12 12) u76 76)⟩,⟨(R u7 Z695 7),Z1830,Z2881,(R u7 Z695 7)⟩,⟨Z1000,(R u57 (R u45 Z2083 45) 57),Z3317,Z1000⟩,⟨Z1343,Z2413,Z3707,Z1343⟩⟩,⟨⟨(R u71 Z313 71),(R u1 Z1659 1),(R u124 Z2684 124),Z4051⟩,⟨(R u1 Z798 1),(R u6 Z1920 6),(R u57 Z2926 57),(R u1 Z798 1)⟩,⟨(R u70 Z1095 70),Z2203,Z3376,(R u70 Z1095 70)⟩,⟨Z1402,Z2469,Z3761,Z1402⟩⟩,⟨⟨Z466,Z1722,(R u62 (R u53 Z2758 53) 62),Z4091⟩,⟨Z873,(R u7 Z1978 7),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z873⟩,⟨(R u71 Z1155 71),(R u124 Z2261 124),Z3509,(R u71 Z1155 71)⟩,⟨(R u29 Z1483 29),Z2562,Z3806,(R u29 Z1483 29)⟩⟩,⟨⟨(R u45 (R u29 Z599 29) 45),Z1778,Z2813,Z4119⟩,⟨Z931,(R Z2034 u8 8),(R u127 (R u125 Z3251 125) 127),Z931⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2342,Z3596,(R u57 (R u29 Z1229 29) 57)⟩,⟨(R u29 Z1535 29),Z2619,Z3868,(R u29 Z1535 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1625,Z2663,Z4032⟩,⟨(R u71 Z721 71),Z1840,Z2891,(R u71 Z721 71)⟩,⟨Z1004,Z2141,Z3321,Z1004⟩,⟨Z1353,(R u127 Z2418 127),Z3713,Z1353⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1687 u105 105) u113 113),(R u124 Z2691 124),Z4056⟩,⟨Z814,(R u70 Z1938 70),(R u62 (R u57 Z2952 57) 62),Z814⟩,⟨(R u70 Z1102 70),(R (R Z2220 u105 105) u123 123),Z3385,(R u70 Z1102 70)⟩,⟨(R u124 Z1408 124),Z2485,Z3776,(R u124 Z1408 124)⟩⟩,⟨⟨Z490,(R Z1741 u66 66),(R u62 Z2768 62),Z4096⟩,⟨Z889,(R u71 Z1994 71),(R u124 (R Z3103 u123 123) 124),Z889⟩,⟨Z1178,(R u45 Z2278 45),Z3566,Z1178⟩,⟨(R u62 (R u29 Z1488 29) 62),Z2567,Z3828,(R u62 (R u29 Z1488 29) 62)⟩⟩,⟨⟨(R u6 Z647 6),Z1786,Z2838,Z4128⟩,⟨Z939,(R Z2059 u72 72),(R u62 Z3278 62),Z939⟩,⟨(R u57 (R u29 Z1235 29) 57),Z2368,Z3616,(R u57 (R u29 Z1235 29) 57)⟩,⟨(R u29 Z1546 29),Z2630,Z3876,(R u29 Z1546 29)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1636,Z2676,Z4037⟩,⟨Z749,Z1850,Z2908,Z749⟩,⟨(R u29 Z1015 29),(R (R Z2167 u105 105) u122 122),Z3333,(R u29 Z1015 29)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2435,Z3721,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1698,(R u53 Z2712 53),Z4065⟩,⟨Z847,(R u70 Z1949 70),(R u57 Z2956 57),Z847⟩,⟨(R u7 Z1120 7),Z2225,Z3413,(R u7 Z1120 7)⟩,⟨(R u124 Z1419 124),(R u57 Z2497 57),Z3784,(R u124 Z1419 124)⟩⟩,⟨⟨Z512,Z1749,(R (R Z2800 u117 117) u126 126),Z4105⟩,⟨Z902,(R u71 Z2003 71),(R u62 (R Z3182 u61 61) 62),Z902⟩,⟨(R Z1210 u72 72),(R (R u45 Z2299 45) u61 61),Z3572,(R Z1210 u72 72)⟩,⟨(R u62 Z1494 62),(R (R Z2588 u113 113) u122 122),Z3835,(R u62 Z1494 62)⟩⟩,⟨⟨(R u70 Z674 70),Z1799,(R u127 Z2849 127),Z4147⟩,⟨(R Z950 u67 67),(R u57 Z2067 57),(R u127 (R u124 Z3295 124) 127),(R Z950 u67 67)⟩,⟨Z1292,Z2382,Z3633,Z1292⟩,⟨(R u127 Z1569 127),(R (R Z2644 u113 113) u123 123),Z3881,(R u127 Z1569 127)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u1 Z1644 1),Z2680,Z4042⟩,⟨(R (R Z786 u72 72) u76 76),(R u53 (R u45 Z1866 45) 53),(R u57 Z2916 57),(R (R Z786 u72 72) u76 76)⟩,⟨Z1057,Z2192,Z3341,Z1057⟩,⟨Z1376,Z2456,Z3737,Z1376⟩⟩,⟨⟨(R (R Z442 u2 2) u12 12),Z1707,(R u53 Z2754 53),Z4070⟩,⟨Z858,Z1958,(R u124 Z3095 124),Z858⟩,⟨(R u71 Z1142 71),(R u124 Z2252 124),Z3427,(R u71 Z1142 71)⟩,⟨(R (R u29 Z1451 29) u61 61),(R u57 (R u53 Z2505 53) 57),Z3792,(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R Z1768 u3 3),(R u53 Z2807 53),Z4113⟩,⟨Z916,Z2019,(R u127 (R u125 Z3240 125) 127),Z916⟩,⟨(R u57 Z1220 57),(R u62 (R u45 Z2332 45) 62),Z3579,(R u57 Z1220 57)⟩,⟨(R (R Z1529 u93 93) u126 126),Z2594,Z3841,(R (R Z1529 u93 93) u126 126)⟩⟩,⟨⟨Z686,Z1824,Z2862,Z686⟩,⟨Z981,(R u57 (R u45 Z2076 45) 57),(R u127 Z3299 127),Z981⟩,⟨(R (R Z1317 u89 89) u122 122),Z2387,Z3653,(R (R Z1317 u89 89) u122 122)⟩,⟨(R Z1581 u93 93),Z2648,(R (R Z4019 u12 12) u76 76),(R Z1581 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1613,Z2657,(R (R Z4025 u12 12) u76 76)⟩,⟨(R u7 Z704 7),Z1831,Z2884,(R u7 Z704 7)⟩,⟨Z1001,Z2117,Z3318,Z1001⟩,⟨Z1344,(R u127 Z2414 127),Z3708,Z1344⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u65 Z1670 65),(R u124 Z2687 124),Z4052⟩,⟨(R u1 Z806 1),(R u6 Z1923 6),(R u57 Z2927 57),(R u1 Z806 1)⟩,⟨(R u70 Z1097 70),Z2214,Z3380,(R u70 Z1097 70)⟩,⟨Z1403,Z2482,Z3762,Z1403⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1727,(R u62 Z2764 62),Z4092⟩,⟨Z875,(R u71 Z1988 71),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z875⟩,⟨(R u71 Z1156 71),(R u124 Z2263 124),Z3540,(R u71 Z1156 71)⟩,⟨(R u62 (R u29 Z1485 29) 62),Z2563,Z3823,(R u62 (R u29 Z1485 29) 62)⟩⟩,⟨⟨Z607,Z1780,(R u53 Z2818 53),Z4124⟩,⟨Z933,(R Z2035 u8 8),(R u127 (R u125 Z3253 125) 127),Z933⟩,⟨(R u57 Z1231 57),(R u62 Z2345 62),Z3613,(R u57 Z1231 57)⟩,⟨(R u29 Z1536 29),Z2620,Z3873,(R u29 Z1536 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z1630,Z2666,Z4033⟩,⟨(R u71 Z729 71),Z1846,Z2892,(R u71 Z729 71)⟩,⟨(R u53 Z1008 53),Z2158,Z3327,(R u53 Z1008 53)⟩,⟨Z1356,(R u127 Z2425 127),Z3716,Z1356⟩⟩,⟨⟨(R u1 Z379 1),Z1693,(R u124 Z2693 124),Z4057⟩,⟨(R u65 Z821 65),(R u70 Z1944 70),(R u62 (R u57 Z2953 57) 62),(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),(R (R Z2222 u105 105) u123 123),Z3386,(R u70 Z1103 70)⟩,⟨(R u124 Z1410 124),Z2486,Z3778,(R u124 Z1410 124)⟩⟩,⟨⟨Z493,(R Z1742 u66 66),(R u62 Z2770 62),Z4098⟩,⟨(R Z892 u66 66),(R u71 Z1997 71),(R u62 (R Z3179 u61 61) 62),(R Z892 u66 66)⟩,⟨Z1181,(R u45 Z2281 45),Z3568,Z1181⟩,⟨(R u62 (R u29 Z1490 29) 62),Z2579,Z3829,(R u62 (R u29 Z1490 29) 62)⟩⟩,⟨⟨(R u6 Z650 6),Z1789,Z2839,Z4140⟩,⟨Z942,(R Z2060 u72 72),(R u62 Z3279 62),Z942⟩,⟨Z1269,(R (R Z2376 u109 109) u126 126),Z3619,Z1269⟩,⟨Z1565,Z2639,Z3877,Z1565⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1637,Z2677,Z4038⟩,⟨Z755,Z1851,Z2910,Z755⟩,⟨(R u53 Z1017 53),Z2170,Z3335,(R u53 Z1017 53)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2440,Z3722,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z421,Z1701,(R (R u53 Z2721 53) u61 61),Z4066⟩,⟨Z849,(R u70 Z1950 70),(R u57 Z3013 57),Z849⟩,⟨(R u7 Z1122 7),Z2228,Z3417,(R u7 Z1122 7)⟩,⟨(R Z1422 u76 76),(R u57 (R u53 Z2499 53) 57),Z3786,(R Z1422 u76 76)⟩⟩,⟨⟨Z513,Z1754,(R (R Z2801 u117 117) u126 126),Z4106⟩,⟨Z905,(R u71 Z2004 71),(R u62 (R Z3183 u61 61) 62),Z905⟩,⟨(R Z1212 u72 72),(R (R u45 Z2301 45) u61 61),Z3574,(R Z1212 u72 72)⟩,⟨(R u62 Z1496 62),(R (R Z2589 u113 113) u122 122),Z3837,(R u62 Z1496 62)⟩⟩,⟨⟨(R u70 Z676 70),Z1800,(R u127 Z2850 127),Z4149⟩,⟨Z951,(R u57 (R u45 Z2070 45) 57),(R u127 (R u124 Z3296 124) 127),Z951⟩,⟨Z1293,(R u45 Z2383 45),Z3641,Z1293⟩,⟨(R u127 Z1570 127),(R Z2645 u123 123),(R (R Z4015 u12 12) u76 76),(R u127 Z1570 127)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u1 Z1647 1),(R u124 Z2681 124),Z4044⟩,⟨(R (R Z787 u72 72) u76 76),(R u53 (R u45 Z1869 45) 53),(R u57 Z2917 57),(R (R Z787 u72 72) u76 76)⟩,⟨(R u6 Z1063 6),Z2193,Z3353,(R u6 Z1063 6)⟩,⟨Z1377,Z2458,Z3758,Z1377⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),Z1710,(R u62 (R u53 Z2755 53) 62),Z4071⟩,⟨Z860,(R u7 Z1962 7),(R u124 Z3096 124),Z860⟩,⟨(R u71 Z1144 71),Z2254,Z3486,(R u71 Z1144 71)⟩,⟨(R (R u29 Z1453 29) u61 61),(R u57 (R u53 Z2506 53) 57),Z3801,(R (R u29 Z1453 29) u61 61)⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R Z1769 u3 3),(R u53 Z2809 53),Z4115⟩,⟨(R Z921 u3 3),Z2023,(R u127 (R u125 Z3241 125) 127),(R Z921 u3 3)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u45 Z2333 45),Z3589,(R u57 (R u29 Z1223 29) 57)⟩,⟨(R (R Z1530 u93 93) u126 126),Z2615,Z3854,(R (R Z1530 u93 93) u126 126)⟩⟩,⟨⟨(R u7 Z688 7),Z1827,Z2869,(R u7 Z688 7)⟩,⟨Z982,(R u57 Z2078 57),(R u124 Z3307 124),Z982⟩,⟨(R (R Z1318 u89 89) u122 122),Z2389,Z3656,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1587,Z2650,(R (R Z4020 u12 12) u76 76),Z1587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1619,Z2659,(R (R Z4026 u12 12) u76 76)⟩,⟨(R u71 Z717 71),Z1836,Z2885,(R u71 Z717 71)⟩,⟨Z1002,Z2138,Z3319,Z1002⟩,⟨Z1345,Z2415,Z3710,Z1345⟩⟩,⟨⟨(R u1 Z370 1),(R u65 Z1673 65),(R u124 Z2688 124),Z4053⟩,⟨(R u1 Z809 1),(R u6 Z1924 6),(R (R u57 Z2929 57) u61 61),(R u1 Z809 1)⟩,⟨(R u70 Z1099 70),(R (R Z2217 u105 105) u123 123),Z3382,(R u70 Z1099 70)⟩,⟨(R u124 Z1405 124),Z2483,Z3763,(R u124 Z1405 124)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1733,Z2765,Z4094⟩,⟨Z880,(R u71 Z1991 71),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z880⟩,⟨Z1163,(R u124 Z2266 124),Z3563,Z1163⟩,⟨(R u29 Z1486 29),Z2564,Z3826,(R u29 Z1486 29)⟩⟩,⟨⟨(R u6 Z635 6),Z1783,(R u53 Z2819 53),Z4125⟩,⟨Z935,Z2042,(R u127 (R Z3262 u123 123) 127),Z935⟩,⟨(R u57 Z1232 57),(R u62 Z2346 62),Z3614,(R u57 Z1232 57)⟩,⟨Z1540,Z2626,Z3874,Z1540⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1634,Z2674,Z4035⟩,⟨(R u71 Z730 71),Z1848,Z2906,(R u71 Z730 71)⟩,⟨(R u53 Z1011 53),(R (R Z2164 u105 105) u122 122),Z3328,(R u53 Z1011 53)⟩,⟨Z1365,(R u127 Z2427 127),Z3718,Z1365⟩⟩,⟨⟨(R u1 Z385 1),Z1695,Z2696,Z4059⟩,⟨(R u65 Z830 65),(R u70 Z1946 70),(R u57 Z2954 57),(R u65 Z830 65)⟩,⟨Z1105,Z2223,Z3390,Z1105⟩,⟨(R u124 Z1414 124),(R u57 Z2490 57),Z3780,(R u124 Z1414 124)⟩⟩,⟨⟨(R (R Z495 u3 3) u12 12),(R Z1744 u66 66),Z2791,Z4102⟩,⟨(R Z894 u66 66),(R u71 Z2000 71),(R u62 (R Z3180 u61 61) 62),(R Z894 u66 66)⟩,⟨Z1198,(R u45 Z2294 45),Z3569,Z1198⟩,⟨(R u62 (R u29 Z1491 29) 62),Z2580,Z3830,(R u62 (R u29 Z1491 29) 62)⟩⟩,⟨⟨(R u70 Z670 70),(R Z1794 u67 67),(R u127 Z2840 127),Z4141⟩,⟨(R Z945 u67 67),(R Z2061 u72 72),(R u62 Z3280 62),(R Z945 u67 67)⟩,⟨Z1275,(R (R Z2378 u109 109) u126 126),Z3620,Z1275⟩,⟨Z1566,(R (R Z2641 u113 113) u123 123),Z3878,Z1566⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1638,(R u124 Z2678 124),Z4040⟩,⟨Z775,Z1852,Z2911,Z775⟩,⟨(R u53 (R u29 Z1019 29) 53),Z2188,Z3337,(R u53 (R u29 Z1019 29) 53)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2442,Z3733,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z431,Z1704,(R (R u53 Z2722 53) u61 61),Z4067⟩,⟨Z854,(R u70 Z1951 70),(R u57 Z3014 57),Z854⟩,⟨(R u7 Z1129 7),Z2234,Z3422,(R u7 Z1129 7)⟩,⟨(R u29 Z1430 29),(R u57 Z2502 57),Z3787,(R u29 Z1430 29)⟩⟩,⟨⟨Z516,Z1760,(R (R Z2803 u117 117) u126 126),Z4107⟩,⟨Z907,Z2005,(R u62 Z3184 62),Z907⟩,⟨(R Z1213 u72 72),Z2329,Z3575,(R Z1213 u72 72)⟩,⟨Z1518,(R (R Z2591 u113 113) u122 122),Z3839,Z1518⟩⟩,⟨⟨(R u70 Z677 70),Z1820,(R Z2855 u117 117),Z4154⟩,⟨Z973,(R u57 Z2072 57),(R u127 (R u124 Z3297 124) 127),Z973⟩,⟨Z1307,(R u45 Z2384 45),Z3642,Z1307⟩,⟨(R u127 Z1578 127),(R (R Z2646 u113 113) u123 123),(R (R Z4016 u12 12) u76 76),(R u127 Z1578 127)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u1 Z1653 1),(R u124 Z2682 124),Z4048⟩,⟨Z792,(R u6 Z1912 6),(R u57 Z2918 57),Z792⟩,⟨(R u6 Z1073 6),Z2194,Z3372,(R u6 Z1073 6)⟩,⟨Z1380,Z2465,Z3759,Z1380⟩⟩,⟨⟨Z453,(R Z1715 u2 2),(R u53 Z2756 53),Z4073⟩,⟨Z863,(R u7 Z1965 7),(R u124 Z3097 124),Z863⟩,⟨(R u71 Z1146 71),(R u124 Z2255 124),Z3488,(R u71 Z1146 71)⟩,⟨Z1481,Z2541,Z3803,Z1481⟩⟩,⟨⟨(R u45 (R u29 Z590 29) 45),Z1775,(R u53 Z2810 53),Z4116⟩,⟨Z928,Z2025,(R u127 Z3245 127),Z928⟩,⟨(R u57 Z1225 57),(R u62 (R u45 Z2335 45) 62),Z3591,(R u57 Z1225 57)⟩,⟨(R (R Z1531 u93 93) u126 126),Z2616,Z3861,(R (R Z1531 u93 93) u126 126)⟩⟩,⟨⟨(R u7 Z691 7),Z1828,Z2871,(R u7 Z691 7)⟩,⟨Z984,(R u57 Z2080 57),(R u124 Z3308 124),Z984⟩,⟨(R (R Z1319 u89 89) u122 122),(R u45 Z2393 45),Z3690,(R (R Z1319 u89 89) u122 122)⟩,⟨Z1609,Z2651,(R (R Z4021 u12 12) u76 76),Z1609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835083 ok1835083)
