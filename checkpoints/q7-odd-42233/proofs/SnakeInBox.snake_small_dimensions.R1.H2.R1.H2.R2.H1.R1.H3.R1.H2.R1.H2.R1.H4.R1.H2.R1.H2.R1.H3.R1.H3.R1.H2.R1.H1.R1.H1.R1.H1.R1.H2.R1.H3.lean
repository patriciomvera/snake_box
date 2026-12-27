import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2156351 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (lf 3288719399) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 117110136348821) (lf 16644186232) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 121510330785941) (lf 1693423836756508760)) (node (node (lf 14832345243) (lf 15436562534) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 8265118743802991411352) (lf 3547567)) (node (lf 99517413531813) (lf 9445602264933595545760) (lf 106390194929471084095537232) (lf 3244351))) (node (node (node (lf 92369178460297) (lf 12214255621) (lf 92369178460297) (lf 92369178460297)) (lf 35737416605737) (lf 15906513101) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 136349643374616) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 122609976533143) (lf 17248788669)) (node (node (lf 12819112095) (lf 14631370824) (lf 12819112095) (lf 12819112095)) (lf 12953559221) (lf 1810525) (lf 3293455)) (node (lf 127005338443943) (lf 97926090784102505085681668) (lf 9445746396616225063072) (lf 3408201))) (node (node (node (lf 9961593105864873607174) (lf 14227767303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 14966972615) (lf 9150666052578913616040)) (node (node (lf 119307280507029) (lf 100067638165556) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719513) (lf 66526426882073) (lf 70926621089857)) (node (node (lf 53330676293657) (lf 123159664394326) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372703) (lf 15101304989) (lf 3359007)) (node (lf 128104447402149) (lf 47834057990211) (lf 128108474179749) (lf 3490135))) (node (node (node (lf 1712273) (lf 13422960712) (lf 1712273) (lf 1712273)) (lf 103915996881045) (lf 8265082710607389065360) (lf 7583965233)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433594024) (lf 136904298930391) (lf 17248952513)) (node (node (lf 1466535) (lf 17047486560) (lf 1466535) (lf 1466535)) (lf 9371806279240076607646) (lf 140202833862863) (lf 3178801)) (node (lf 1417261) (lf 40136939708425) (lf 127558852591782) (lf 3391845)))) (node (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (lf 385063) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 990910679573217476) (lf 13872528070709319761976)) (node (node (lf 14832345237) (lf 109964048269376) (lf 14832345237) (lf 14832345237)) (lf 1423171020843745308) (lf 122610379350227) (lf 3227913)) (node (lf 1026919682631073957) (lf 4765294659) (lf 106390194929471083827036192) (lf 3408193))) (node (node (node (lf 368645) (lf 14227767301) (lf 368645) (lf 368645)) (lf 91880723694654925561987088) (lf 8707854109071898132676) (lf 136904835899593)) (node (node (lf 117659959279767) (lf 12483625000) (lf 117659959279767) (lf 117659959279767)) (lf 31339638497305) (lf 999917878962077846) (lf 17181671612)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (lf 12685058205) (lf 1567303803253391388) (lf 3227925)) (node (lf 15503646887) (lf 125908377215173) (lf 1876069) (lf 3211601))) (node (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 1499315) (lf 62128917192783) (lf 16175177933)) (node (node (lf 101715094446217) (lf 116560312827956) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 66526426865737) (lf 17249067249)) (node (node (lf 106113677910169) (lf 136353804124246) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309487) (lf 1826911) (lf 3195173)) (node (lf 128104447385737) (lf 98531217785703672605851654) (lf 1044961022799544484) (lf 3277149))) (node (node (node (lf 46730922074131) (lf 14362484822) (lf 46730922074131) (lf 46730922074131)) (lf 846776247694688404) (lf 14698586323) (lf 141303419314353)) (node (node (lf 119859250954395) (lf 125356540198966) (lf 119859250954395) (lf 119859250954395)) (lf 9150449853405299277976) (lf 136903762043033) (lf 3162371)) (node (node (lf 1351717) (lf 17047519332) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 122610245099679) (lf 3391797)) (node (lf 11879686315) (lf 99135754527527676485877768) (lf 66527500755045) (lf 3539301)))) (node (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 11745452199) (lf 5436448837) (lf 136904835916005)) (node (node (lf 47830836387863) (lf 109961363914776) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (lf 12953559227) (lf 122610245066907) (lf 3244301)) (node (lf 56628540203047) (lf 55530236715075) (lf 141302345490649) (lf 3547567))) (node (node (node (lf 1286289) (lf 15301640197) (lf 1286289) (lf 1286289)) (lf 106114751783081) (lf 6375989319) (lf 136905372803241)) (node (node (lf 18143619768329) (lf 117659019165736) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023593) (lf 48934106603593) (lf 17181958366)) (node (node (lf 1318945) (lf 14631469140) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 14832853205) (lf 3227927)) (node (lf 26940786663461) (lf 125358554284229) (lf 1603338648727093284) (lf 3424597))) (node (node (node (lf 1187857) (lf 11275477032) (lf 1187857) (lf 1187857)) (lf 11363464596172608667668) (lf 62128917192777) (lf 1080994217999302828)) (node (node (lf 7969714099905612644488) (lf 125356405981236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 53332287234073) (lf 141304358969569)) (node (node (lf 7084274890716363292816) (lf 15436824678) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866527) (lf 1576312102153994270) (lf 3211559)) (node (lf 8560081976655523119240) (lf 127008023060679) (lf 7047274567) (lf 3342687))) (node (node (node (lf 46732801155093) (lf 15033573472) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973103861798) (lf 51133264076821) (lf 1153054011597390000)) (node (node (lf 6241394717) (lf 17047142454) (lf 6241394717) (lf 6241394717)) (lf 103916399583387) (lf 136903762026697) (lf 3227907)) (node (node (lf 55528894341157) (lf 136355548954736) (lf 55528894341157) (lf 55528894341157)) (lf 96718788228421268288241696) (lf 140202699579551) (lf 3522869)) (node (lf 11879686309) (lf 119311039013063) (lf 62129454243913) (lf 3506535)))) (node (node (node (node (lf 79790579942186610048679940) (lf 139269) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 14832738507) (lf 132506789404873)) (node (node (lf 47832447049751) (lf 123155503644696) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 1540279456911376406) (lf 136904768684216)) (node (node (lf 6375596055) (lf 136352327729216) (lf 6375596055) (lf 6375596055)) (lf 12685107373) (lf 999920078253867162) (lf 3162383)) (node (lf 11745435815) (lf 46734412161093) (lf 9445746397716005191888) (lf 3162439))) (node (node (node (lf 1679517) (lf 2080773) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 14027448519) (lf 9150666052579048063144)) (node (node (lf 84628054252200188107210760) (lf 126455112319016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974313) (lf 66526963769431) (lf 140754602934462)) (node (node (lf 53330676293663) (lf 131955623329876) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 123709890928845) (lf 3473689)) (node (lf 89464347826477860678582308) (lf 47833655337027) (lf 130307497681093) (lf 3359063))) (node (node (node (lf 663569) (lf 1523857) (lf 663569) (lf 663569)) (lf 1387141674136010772) (lf 123709085573321) (lf 7584145455)) (node (node (lf 7969822190145161560200) (lf 17047126068) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184553) (lf 119311441764553) (lf 17249018097)) (node (node (lf 1400997) (lf 125359358771296) (lf 1400997) (lf 1400997)) (lf 9371810785588751548590) (lf 123710025195679) (lf 3408169)) (node (lf 102816082665643) (lf 126458200129735) (lf 128108608413863) (lf 3473761))) (node (node (node (lf 83418980840616371454885892) (lf 15436226662) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396149973036613654) (lf 1531274456747122708) (lf 1859763)) (node (node (lf 85837127663781805736280084) (lf 14362820694) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844221082) (lf 123709622395033) (lf 3416479)) (node (lf 15369314469) (lf 106115691389105) (lf 53332690051153) (lf 3522871)) (node (lf 15906218149) (lf 128106595131529) (lf 57731273269289) (lf 3457393))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3408249) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 4228259887) (lf 8560262138234951729288) (lf 66527500738601)) (node (node (lf 98966516727957) (lf 2080785) (lf 98966516727957) (lf 98966516727957)) (lf 855785096552530086) (lf 121510599237781) (lf 1693423836756508728)) (node (node (lf 10805813397) (lf 16107651184) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 9150593986187843240088) (lf 3383707)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 106389051217826615441096736) (lf 3277119))) (node (node (node (lf 109961364504713) (lf 1523717) (lf 109961364504713) (lf 109961364504713)) (lf 62125695672361) (lf 14832738501) (lf 136905372803301)) (node (node (lf 100066162573463) (lf 17046896664) (lf 100066162573463) (lf 100066162573463)) (lf 35737953542185) (lf 999917878962176198) (lf 15906611389)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (lf 12953559213) (lf 53332555767885) (lf 3326223)) (node (lf 127005875314855) (lf 97926681079912863791333380) (lf 15504023779) (lf 3424585))) (node (node (node (lf 1302673) (lf 14362001415) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 999913480378728646) (lf 16175177957)) (node (node (lf 119309428007063) (lf 12483723316) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184567) (lf 53332287332425) (lf 70926620958785)) (node (node (lf 87045020344130017658339344) (lf 125358687682646) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117047) (lf 14832804045) (lf 3178785)) (node (lf 128105521160359) (lf 56630687883331) (lf 130307497435301) (lf 3539287))) (node (node (node (lf 1543675923) (lf 14227767313) (lf 1543675923) (lf 1543675923)) (lf 846777897163571364) (lf 8855378520966094717072) (lf 13577380161131920359472)) (node (node (lf 120409073901723) (lf 117659958689846) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594008) (lf 123709622509721) (lf 17248821441)) (node (node (lf 1859751) (lf 126459138850916) (lf 1859751) (lf 1859751)) (lf 1581121) (lf 140202833862815) (lf 3211569)) (node (lf 3288703013) (lf 44535120437257) (lf 127008761233574) (lf 3424613)))) (node (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (lf 516143) (lf 13826097355) (lf 62129453998121)) (node (node (lf 30238247673875) (lf 100065759117336) (lf 30238247673875) (lf 30238247673875)) (lf 855784546461073558) (lf 990910679573217428) (lf 141303956185305)) (node (node (lf 14832607389) (lf 116561118134336) (lf 14832607389) (lf 14832607389)) (lf 106115557187765) (lf 122610379350171) (lf 3293449)) (node (lf 1368103) (lf 177026070249539) (lf 106390194929469984315408416) (lf 3440961))) (node (node (node (lf 368669) (lf 14362001413) (lf 368669) (lf 368669)) (lf 91882494582086001678942224) (lf 1695823) (lf 136904835899561)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 66524279119913) (lf 999917328870719638) (lf 140753327849660)) (node (node (lf 12819095703) (lf 136352864600136) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 123709890978005) (lf 3277077)) (node (lf 127005875364007) (lf 125908377247941) (lf 57731139018789) (lf 3342673))) (node (node (node (lf 1695903) (lf 16643981319) (lf 1695903) (lf 1695903)) (lf 1532083) (lf 53331750395977) (lf 16175177901)) (node (node (lf 119307280490633) (lf 117659824472116) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703145) (lf 48933972287513) (lf 17249067233)) (node (node (lf 106113677893785) (lf 17047404630) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309471) (lf 53332690001999) (lf 3227941)) (node (lf 128105521225897) (lf 98531217821735768159698950) (lf 1062975421309026468) (lf 3342685))) (node (node (node (lf 46732801122323) (lf 1785873) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 14698602707) (lf 1153054011597586640)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 123709622493385) (lf 3187075)) (node (node (lf 29140078370853) (lf 131956831289446) (lf 29140078370853) (lf 29140078370853)) (lf 35738221944865) (lf 140202699612367) (lf 3424565)) (node (lf 11611234469) (lf 99135754527527676485861384) (lf 57731273498697) (lf 3359079)))) (node (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 12819226795) (lf 6241787981) (lf 128108608659657)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 1761367) (lf 140754200363224)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 122610245001371) (lf 3260685)) (node (lf 10847144907794660253702) (lf 46734412128323) (lf 141302345490641) (lf 3391811))) (node (node (node (lf 1417361) (lf 15435874309) (lf 1417361) (lf 1417361)) (lf 106114751766697) (lf 647239) (lf 132506789159081)) (node (node (lf 48932092846103) (lf 14631108648) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 66526426882133) (lf 17181958334)) (node (node (lf 53328528793629) (lf 123159530176596) (lf 53328528793629) (lf 53328528793629)) (lf 1432179870104141854) (lf 121510733455517) (lf 3375385)) (node (lf 22542605918217) (lf 125358554316997) (lf 195719848296484) (lf 3473749))) (node (node (node (lf 139273) (lf 12080783412) (lf 139273) (lf 139273)) (lf 1387141674337476644) (lf 101553901283135817486237712) (lf 925799)) (node (node (lf 7969822190145161576596) (lf 126455917625396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 66526963769369) (lf 141304358969537)) (node (node (lf 8264866511433774596240) (lf 16107913328) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833775) (lf 123710025195735) (lf 3227943)) (node (lf 8560118005452542083208) (lf 127008023109831) (lf 7047274535) (lf 3375457))) (node (node (node (lf 46732801187861) (lf 15301640209) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973103861782) (lf 51132995510293) (lf 1153054011328954544)) (node (node (lf 4093878293) (lf 12886425664) (lf 4093878293) (lf 4093878293)) (lf 105015911276699) (lf 119311307448473) (lf 3252619)) (node (node (lf 10773132750418941878276) (lf 17047617648) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 96718788228421268019740704) (lf 8265145767599913156766) (lf 3359031)) (node (lf 12685025453) (lf 119311039013061) (lf 62129454243881) (lf 3285391)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1187845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416622121) (lf 15906480331) (lf 132506789404841)) (node (node (lf 84022336846697872777953286) (lf 125354526933016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023607) (lf 12617996333166656798742) (lf 1153058409375531192)) (node (node (lf 6375858207) (lf 17047224384) (lf 6375858207) (lf 6375858207)) (lf 12685107357) (lf 999920078253801626) (lf 3211535)) (node (lf 12282306727) (lf 55530505183301) (lf 8302034753247350751392) (lf 3227975))) (node (node (node (lf 1679533) (lf 1187847) (lf 1679533) (lf 1679533)) (lf 8855301943827497320592) (lf 14966989007) (lf 8855486620552901755048)) (node (node (lf 84628054252200188107194376) (lf 131952670539816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107974297) (lf 53332287348761) (lf 17114579134)) (node (node (lf 35736342732825) (lf 136353669906516) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 15101305045) (lf 3490073)) (node (lf 89464347826474012186542088) (lf 56629748359235) (lf 125909316706469) (lf 3408215))) (node (node (node (lf 1187977) (lf 12885426193) (lf 1187977) (lf 1187977)) (lf 103915996995749) (lf 123709085556937) (lf 843855)) (node (node (lf 1269787) (lf 12483739702) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 136903762043093) (lf 17249018081)) (node (node (lf 1466533) (lf 126458870415456) (lf 1466533) (lf 1466533)) (lf 9371810785588751548574) (lf 123710025162959) (lf 3457321)) (node (lf 12550774955) (lf 126458200178887) (lf 127558852821190) (lf 3490145))) (node (node (node (lf 99516339658901) (lf 16107044881) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 1531272257522401300) (lf 1728691)) (node (node (lf 10805813403) (lf 1786042) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 136904298930329) (lf 3449251)) (node (lf 12148121765) (lf 141300197744825) (lf 53332690051105) (lf 3178813)) (node (lf 15906349229) (lf 128107668971721) (lf 66528037642341) (lf 3482023))))) (node (node (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (lf 401455) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 116558702772373) (lf 2080913) (lf 116558702772373) (lf 116558702772373)) (lf 855785096552530070) (lf 119311307415701) (lf 1693423836756377656)) (node (node (lf 14832378013) (lf 16644522104) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 9150593986187843141784) (lf 3178761)) (node (lf 125906229469349) (lf 9445602264933327044768) (lf 106390194929471084095537184) (lf 3350935))) (node (node (node (lf 109962438246537) (lf 12885426181) (lf 109962438246537) (lf 109962438246537)) (lf 62126769446957) (lf 15906480325) (lf 132506789388489)) (node (node (lf 117658348617879) (lf 98967321215016) (lf 117658348617879) (lf 117658348617879)) (lf 35737953542169) (lf 999917878962176150) (lf 17181802716)) (node (node (lf 10671579287) (lf 125357748158536) (lf 10671579287) (lf 10671579287)) (lf 12953559197) (lf 53332555767837) (lf 3178773)) (node (lf 12282355879) (lf 117111747322053) (lf 1876195) (lf 3457353))) (node (node (node (lf 1433745) (lf 1785863) (lf 1433745) (lf 1433745)) (lf 1482931) (lf 1712209) (lf 132507057823949)) (node (node (lf 88520954912905) (lf 105565196386356) (lf 88520954912905) (lf 88520954912905)) (lf 101717107875993) (lf 66526963769429) (lf 70926084087873)) (node (node (lf 87046200935750735069642768) (lf 126458199326806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117039) (lf 14832803997) (lf 3277089)) (node (lf 128104984289445) (lf 56630687948871) (lf 1062977070778040516) (lf 3195229))) (node (node (node (lf 1220629) (lf 14228267092) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 141303419347177)) (node (node (lf 102265185861787) (lf 14631223350) (lf 102265185861787) (lf 102265185861787)) (lf 9150418326558640242840) (lf 136903762043081) (lf 141303956119745)) (node (node (lf 1859755) (lf 131956697071716) (lf 1859755) (lf 1859755)) (lf 35738356260913) (lf 122610245099727) (lf 3309873)) (node (lf 4094042157) (lf 99135754527527676485877828) (lf 1908841) (lf 3457381)))) (node (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (lf 11879702699) (lf 14631420107) (lf 66527500509225)) (node (node (lf 47830433718291) (lf 12483493912) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 972894631594852500) (lf 141303956185273)) (node (node (lf 8117414157133615939732) (lf 117660629778496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187757) (lf 121510733439131) (lf 3178765)) (node (lf 30239724216359) (lf 1613893) (lf 123710025212121) (lf 3506497))) (node (node (node (lf 630829) (lf 1785861) (lf 630829) (lf 630829)) (lf 91882494649641645491191824) (lf 5436465223) (lf 128108474212521)) (node (node (lf 18143619768341) (lf 109962437656616) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119897) (lf 1777753) (lf 15839494332)) (node (node (lf 14966579351) (lf 17047289928) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 15101305051) (lf 3162391)) (node (lf 1035927981531660455) (lf 116561924391109) (lf 195720049893444) (lf 3375445))) (node (node (node (lf 1695919) (lf 2080775) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 62127843418185) (lf 15906676941)) (node (node (lf 119309428007061) (lf 14631206964) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 66526426865689) (lf 17249067201)) (node (node (lf 123705863938201) (lf 15034171488) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866551) (lf 53332690001951) (lf 3309861)) (node (lf 6789194545579406164104) (lf 118211393167559) (lf 1062977070777794724) (lf 3277151))) (node (node (node (lf 29139004497941) (lf 1786001) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 119861130461395) (lf 1153054011597586608)) (node (node (lf 2214830101) (lf 131953610063926) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 136904298930389) (lf 3195139)) (node (node (lf 55528357437477) (lf 136354877866086) (lf 55528357437477) (lf 55528357437477)) (lf 70922862469153) (lf 140202699612319) (lf 3473717)) (node (lf 12684992683) (lf 119310502125765) (lf 57731273498665) (lf 3408231)))) (node (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 6241755205) (lf 128108608659625)) (node (node (lf 47830836371475) (lf 117657945423896) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136309) (lf 1540282755513507910) (lf 140754200363192)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 120410684874907) (lf 3293453)) (node (lf 88859811120685952419553286) (lf 55530505150531) (lf 141302345490593) (lf 3195205))) (node (node (node (lf 1679505) (lf 16107044869) (lf 1679505) (lf 1679505)) (lf 132504104607913) (lf 778319) (lf 136904835670185)) (node (node (lf 84628054252200188107210772) (lf 123156577386536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 48934106603545) (lf 140754602934462)) (node (node (lf 35736342749209) (lf 125358553464916) (lf 35736342749209) (lf 35736342749209)) (lf 1432179319744348190) (lf 14832853197) (lf 3408153)) (node (lf 26940786647049) (lf 1026937276964864197) (lf 130307766132963) (lf 3490133))) (node (node (node (lf 270353) (lf 12215001142) (lf 270353) (lf 270353)) (lf 1387141674337476628) (lf 114912858317001) (lf 925775)) (node (node (lf 7969822186296669536392) (lf 131953475846196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 66526426767385) (lf 141304358904033)) (node (node (lf 8265006124671624773776) (lf 16644784248) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833759) (lf 123710025195727) (lf 3309863)) (node (lf 8560118009301034123400) (lf 117661570236615) (lf 6912794663) (lf 3408225))) (node (node (node (lf 83417800140907063963435012) (lf 15302008932) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396146674501730326) (lf 1531274456747122756) (lf 9445818463007429755056)) (node (node (lf 6241361941) (lf 13423296584) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 136903762026649) (lf 3285391)) (node (node (lf 10773348923201055662084) (lf 17047683192) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 96718788228420168508112928) (lf 9371954918370892693662) (lf 3408183)) (node (lf 15906250925) (lf 128107132035269) (lf 66527500755017) (lf 3408241)))) (node (node (node (node (lf 79791760605864921497911300) (lf 11274616837) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695688745) (lf 14027432133) (lf 136904835915977)) (node (node (lf 84023517546408279781031942) (lf 126454038577176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772715033) (lf 122610110881991) (lf 17248919773)) (node (node (lf 86441664369572614550798358) (lf 116561655005256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 990912328639266970) (lf 3244303)) (node (lf 15503532199) (lf 55531042054213) (lf 9445746397716005126304) (lf 3342663))) (node (node (node (lf 112161730035856) (lf 1523719) (lf 112161730035856) (lf 112161730035856)) (lf 8855301943827497287824) (lf 13893198023) (lf 9150634525732254580904)) (node (node (lf 84122774184073) (lf 136350717116456) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297269) (lf 66526426882121) (lf 2105473)) (node (node (lf 53328528777241) (lf 17047388244) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 123709890928797) (lf 3522841)) (node (lf 89464347826477860678582280) (lf 47834058006599) (lf 130307766132933) (lf 3424599))) (node (node (node (lf 1319057) (lf 12886089792) (lf 1319057) (lf 1319057)) (lf 103916265447573) (lf 132505178579145) (lf 843823)) (node (node (lf 17044376608787) (lf 105565330604086) (lf 17044376608787) (lf 17044376608787)) (lf 136901614182553) (lf 119311441764505) (lf 17249018049)) (node (node (lf 1859749) (lf 131956428636256) (lf 1859749) (lf 1859749)) (lf 9371810785588751483038) (lf 140202833862871) (lf 3506473)) (node (lf 12550791339) (lf 1646665) (lf 127558852821158) (lf 3514795))) (node (node (node (lf 117108525703317) (lf 16107315312) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091735) (lf 119311307530437) (lf 15168323762)) (node (node (lf 10537361557) (lf 15033909344) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 136903761928345) (lf 3482023)) (node (lf 15369347237) (lf 7121298999747529801888) (lf 53332689952801) (lf 3195197)) (node (lf 8707709976289488486564) (lf 128107132035209) (lf 62129454227529) (lf 3539313))))) (node (node (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (lf 4228243495) (lf 8560262142083443753096) (lf 66528037642313)) (node (node (lf 116560313417877) (lf 92369177608216) (lf 116560313417877) (lf 116560313417877)) (lf 828762948696850582) (lf 121510330671253) (lf 1693419987324829752)) (node (node (lf 12684861589) (lf 2080954) (lf 12684861589) (lf 12684861589)) (lf 1423172670715166748) (lf 9150593986187708924056) (lf 3211529)) (node (lf 125906229502117) (lf 9445602263833815416992) (lf 106390194929471084095471648) (lf 3375425))) (node (node (node (lf 237573) (lf 13422362629) (lf 237573) (lf 237573)) (lf 62126769446953) (lf 15906611405) (lf 132506789388457)) (node (node (lf 963870386419859607) (lf 100066832859176) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524816023605) (lf 972895731106496662) (lf 17181802684)) (node (node (lf 12819095707) (lf 126457259802696) (lf 12819095707) (lf 12819095707)) (lf 12685058221) (lf 1567305453124812828) (lf 3195157)) (node (lf 15503581351) (lf 125907840344261) (lf 1892579) (lf 3490121))) (node (node (node (lf 1695889) (lf 15435874311) (lf 1695889) (lf 1695889)) (lf 12550856883) (lf 53331750412361) (lf 132507057823917)) (node (node (lf 101715631349909) (lf 109963242962996) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297257) (lf 53332287332377) (lf 17249067257)) (node (node (lf 87046201075363972919820304) (lf 131955757547606) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117023) (lf 8265136760400524181660) (lf 3178789)) (node (lf 128105521160357) (lf 98530627489893313900199942) (lf 1062977070778040484) (lf 3244381))) (node (node (node (lf 29138736029715) (lf 14362001425) (lf 29138736029715) (lf 29138736029715)) (lf 828761849185206420) (lf 14430150867) (lf 141303419314385)) (node (node (lf 119857371906203) (lf 123157516910646) (lf 119857371906203) (lf 119857371906203)) (lf 9150449853405433495704) (lf 119311441666201) (lf 9482770504547611443392)) (node (node (lf 1017911383730471076) (lf 136354743648356) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 35738356260897) (lf 140202699612375) (lf 3375413)) (node (lf 4094009381) (lf 99135754527523827993837576) (lf 62129454243941) (lf 3506533)))) (node (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 12819243183) (lf 1679437) (lf 132506789404901)) (node (node (lf 30238650343447) (lf 105563317338136) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 990909030104334484) (lf 141303956054201)) (node (node (lf 1302559) (lf 14631305280) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 121510733373595) (lf 3195149)) (node (lf 56628540153895) (lf 46734143692867) (lf 141302345490653) (lf 3522881))) (node (node (node (lf 9887797121271134814212) (lf 15033171973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783085) (lf 6376005711) (lf 136905372803273)) (node (node (lf 31337759301653) (lf 116559507521576) (lf 31337759301653) (lf 31337759301653)) (lf 35737953443865) (lf 53332287348821) (lf 141304358756543)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (lf 35738356211759) (lf 121510733455565) (lf 3211543)) (node (lf 1384489) (lf 125358017413317) (lf 195720049893412) (lf 3391829))) (node (node (node (lf 113261375897744) (lf 10201735192) (lf 113261375897744) (lf 113261375897744)) (lf 33538661720085) (lf 62128917192781) (lf 15906676909)) (node (node (lf 6789122479188201341064) (lf 123157382692916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184565) (lf 66526963769417) (lf 141304358969585)) (node (node (lf 123708011454617) (lf 15302606948) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866543) (lf 1576312652513787934) (lf 3162407)) (node (lf 8560118009301034123428) (lf 127007486189767) (lf 1892455) (lf 3318163))) (node (node (node (lf 46731190542357) (lf 15033171985) (lf 46731190542357) (lf 46731190542357)) (lf 34638307581975) (lf 1744981) (lf 1085497268139327664)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 103916399648923) (lf 123709622493337) (lf 3219847)) (node (node (lf 55528894308389) (lf 17047535718) (lf 55528894308389) (lf 55528894308389)) (lf 96718788228421268288241712) (lf 140202699579599) (lf 3506485)) (node (lf 15906218155) (lf 128106595147973) (lf 66528037642343) (lf 3457383)))) (node (node (node (node (lf 40134926082057) (lf 57349) (lf 40134926082057) (lf 40134926082057)) (lf 855780697969082534) (lf 13758980293) (lf 136905372803303)) (node (node (lf 47832446984211) (lf 14630977560) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558569) (lf 1540282755513507862) (lf 140754200232120)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (lf 12685107381) (lf 999920078253867210) (lf 3326221)) (node (lf 10847144912193109417990) (lf 55531042021443) (lf 141302345441441) (lf 3227973))) (node (node (node (lf 1417373) (lf 16643981317) (lf 1417373) (lf 1417373)) (lf 7084346957107568115856) (lf 14027448523) (lf 9150666052579048063176)) (node (node (lf 84628054252196339615170568) (lf 125355600674856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719541) (lf 53332287348809) (lf 140754602934462)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 14832853149) (lf 3424537)) (node (lf 57727112224777) (lf 1630279) (lf 128108474425541) (lf 3539285))) (node (node (node (lf 401425) (lf 1523729) (lf 401425) (lf 401425)) (lf 1387139475112755220) (lf 123709085573325) (lf 925743)) (node (node (lf 7969822190145161576584) (lf 136351522422836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288604825) (lf 123709622509781) (lf 141304358904001)) (node (node (lf 1368229) (lf 2080986) (lf 1368229) (lf 1368229)) (lf 7084410014100092207262) (lf 140202833862875) (lf 3375401)) (node (lf 8560118009301034107016) (lf 126457663258823) (lf 1612345848116068390) (lf 3440993))) (node (node (node (lf 83418980732527781374738436) (lf 15435874321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437260579666835849238) (lf 12544200349672429617172) (lf 1859795)) (node (node (lf 6241624093) (lf 14228602964) (lf 6241624093) (lf 6241624093)) (lf 855787295844221098) (lf 136904298930377) (lf 3350935)) (node (lf 12148088997) (lf 141300197744829) (lf 1843297) (lf 3506487)) (node (lf 12684992677) (lf 128107668906181) (lf 66527500754985) (lf 3441009)))) (node (node (node (node (lf 110512261243017) (lf 12080021509) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 14832771277) (lf 136904835915945)) (node (node (lf 118208171548823) (lf 131951596797976) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 118211661586583) (lf 17248919741)) (node (node (lf 10805829787) (lf 117661166649416) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 999919527894007962) (lf 3260687)) (node (lf 100617059377319) (lf 55531042086981) (lf 9445746397715736690848) (lf 3375433))) (node (node (node (lf 385055) (lf 13422362631) (lf 385055) (lf 385055)) (lf 8855301943827363070096) (lf 14966972619) (lf 9150666052579047833768)) (node (node (lf 101715094462613) (lf 17047027752) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 48934106505241) (lf 70926621089889)) (node (node (lf 53330676293661) (lf 14631485526) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372719) (lf 15101305037) (lf 3490077)) (node (lf 89464347826477860678565896) (lf 56630687899719) (lf 130307766132901) (lf 3473751))) (node (node (node (lf 1450129) (lf 13422362641) (lf 1450129) (lf 1450129)) (lf 101716973625493) (lf 132506252353737) (lf 1974385)) (node (node (lf 120407194837147) (lf 109963377180726) (lf 120407194837147) (lf 120407194837147)) (lf 7084382990303170461848) (lf 123709622509769) (lf 17248952545)) (node (node (lf 1400999) (lf 136354475212896) (lf 1400999) (lf 1400999)) (lf 9371810785588483047582) (lf 123710025162911) (lf 3522857)) (node (lf 102266259734699) (lf 44535120453701) (lf 1044962122311188646) (lf 3375461))) (node (node (node (lf 117110136316053) (lf 16643981329) (lf 117110136316053) (lf 117110136316053)) (lf 105015642841255) (lf 121510330785989) (lf 2039929)) (node (node (lf 12684861595) (lf 15302344804) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 9150593986187843240136) (lf 3514795)) (node (lf 15369412773) (lf 9445602264933595545776) (lf 53332555735073) (lf 3277117)) (node (lf 1433647) (lf 7969930299079227113608) (lf 62129454227497) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p2156351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c4178a03150713444134a038316280c5414a878df62012542c805100e1e2a540c6170c622a044194a83906618d4540c18f103928ae31a8a2a94ff13342698829148e20ba53ec6cb0d8e20bc269883694f704bc1af4a79848e0c4417c4a778c6220d253ac2c306420904014815704c529ce18b82f894e3091c1424a6f84c2172a536c1bb103929a60058009000e001401482bd14d129ae005800708f529a634b869509da13dc2f28829104e11ec3d786f90eb21e840dd8a6787ce20741df81a31065299623d882894c7090415e828494c31bf43ad4a5f867a208a52ec64f0079296e30f8a5985b21a5252bc5f7103129562a186a494a71384372869294a3119c2534a4f8bca17cc2fc8835104e1b3c526c4e50d25292e4dc87669493090415b8284948f119c26b855d09492066004800503761a1c40c875a948b1d0c4134a258bd2289235cc81b0d7215bc2b8804e8d73206c25583d3009e0d1c35c4a438aba1a14520c6bd0d611dc63808770947f0c8c01e4a3d9006204c3b4825694771bfc3da4a3988f628de3f287fb0f6528d636988389467095c518c7b50fba1dba517c7a1145b204c3d74a2b85a61a62514c9d10ed9289e23384d7094a157441c4a25801600242d88a2393c61a1a510c805143f201c3fb4a1d8ace12aa50dc7a510331fec40448178da220e20cbc819102e01040cb871d14331ffc3a94a178d2a0b3c12b881e942b1b343524a1387a21d0a3cdc3a9080d0f2e35e8386804f184434940019032002c0028001102e010438c871d0dd61bcc013879b0d120f2c508c80b141f0f9c506c6ff0f4d282e1a1883894130f1421a8494940f1c74502c7ff0f35278615b81468e87119c26c84a686db27843b4422d80160014502414786420e1a014c241057a0a1a013c7610e8600a4013881906da051c35f822c940b0f9c21683ea94070f4430e84e50bbe19dc2534a018522063c12b85d70ece27fe40a87ea93f3108c01e49f7873a16c24fac41913ed27ce23384db094927962e485c7084a0eb24dbc19d0c3e177a4d7c6cf0d6126b620d81ef0079260e4a689e513ea27e44d7894d13f203844b089ad13ca27d435486c912ba1b1c4af86cd122227cc33b846b0d5a1aec4a0832d069a0bd44c188e71002200c14d87030df21dcc3f08271136e062c0b349f992c226b44f289f50d521b244ae89f3129a21c428c851b05f20bf433b89ef02be10f44fc49f5935a27944b0894d10e20c6c18c803d13ea146c20489ef0d7527d64d6896105da1aea4f9c9ad13ca25344fa89f2935b27fc4d682ef140126b64a6896110e2272c1a789ad0d65279e4f3895a935b280418b88cf060225344ff851112c2159c4a086cd0d8e1b24488895f12ba19f44c188030df21da4153825302d226b42d28958940325344ff851113ca26be4d786ac93ff2584438894d13960d3c12589fd83ba0bfa4fdc41b081527e62f189aa93ef106c35249f58cf60bbc28c49f393ca253433d86ad135e14624f8c1d905f527be1a8834f009d2796125894d0a6a21c429b803d063225844f282f90a161aea4f2c94d0a6a21c429b803d063225841a789cb03b60bf428689e512b627b62d3867c93d7169433e49e98d921ac24f2c96113ca1b244f3c65312b92796358896093c71f844f0c8131005277e04c809713b527763fd87ee93b706444d3c9a7000527660ed82fc93af019423c49d580ca095a4e9c8090b5a274637e87e4939f024c13949cd892e11e44e4c9c90f71272e2b6856b009d272638187ac937f000c0b889be938f14d401e471b8e362716017870f8dde1c3a4d6c2f1135a059c1808311062e244446786c1054e265c40186f90ed2094c0b788b5033a26aa4e1c6e90005270600189bf805e1ba44dec80f0e1926ee1388801137320543b949b790e205a40fc803d0c9a25644d9c5fb0b5d26be4b080e101c621c44d7804f0ad6145c204803d0496076c32781f90c960bdc4ac895d065a0d3419e88e7122226cc4af89b58d8e1ac24d9c6c10536265c40087030ee609c40c589ad02cd26be4d7896093631b1c35949af869e077412582f6935b169c4d5c65312b526a61e884a2934f010437688110e35269638d804093471a0434285ef0536245a4d0c4ab076e175a4cfc19d0bbd26761e885da932f17ec34149838d7a124c4c18677133a265c34185fb0c12256445a81790bca181c2e483a912452676146829b05620acc15388e7116a2264467899d12ee1a042f285ef0bf6181c4ad89591246068c0c2801f03a5267633d807f133305dc133498389261af44c1828d05360acc15388e71132233c120867d13321a04256897700fe122c35082649307124c35e86830bca17ec303899912b2248c342897713060ea434e85c4933701fc24649998bde17ec4ad85a312b1265e4bb8684932b265448a8993122d26564ca88ed05361a124cac685053623ac4c9c5ef0d01264603f8266931f234c2f788d4930b26144be498d854e23724c2c97f130a06144c5c8dd13130ac44534987926e17bc49c498592fe0a7c14d81851155260e256897709120ea44c0c9811282133c48f4981897212f4491497f851a098c4bec97b11ba0a9c460497b852a0a6c462497992f2259c4b685e712e125e64bc89630bde25924bcc5e90bf625aa4bbc97712f224bc25c893292f31314259894092ef24ec4a484af12bd) (ReplayFast.packedGroup 6 0x1ee2014c227037d00060448029106e0004049882101660ab4159881f104a283c41c422d956220c2059c001012620840148837016602240048007107208b440f82570ed21dbc37c86ff10061ed43428a6b0d7a20a411a882506861aca11ac6bd0d821b0c41a86f7105d08b641c822d0d0a08d45078824846b1af436086c3046908b641c80ab000e0014401880b0eb61be437f88250f5e1cec53580bb10520504417822d069a208a11ac835046a20ba3adc3431492207c004800714791c8e408877c8def08d440f800b0012001c29d86a90d4a0c043218251106229dc3b64235903608d429f8541007a1ae6325845f864e1a9a11ac81b0d521a9419483270f4d08b6120881b050a0a2c15c818b103a008440c86090c1a180c2f28835104e20c4275845f0f35000601488370112000414682a10566280c4104001905600a441b80b3011208b4412883914be000434286bd0d6500064158089016600a441b822d104a20e452f8009000e0014401880b0df21bfc3b4873b04ae02ec40f811114922084415822d104a000434286bd1072297c3594001905608b4412800b0012001c00288031012202c37c86fd0dfe1da43d787a50e76095c23d80bb103e20a4513882f107208d441980010dee1b5c41a42358e46289440e88310596061439c8822845b08b434286c31072290c417422d8016001c002880310161be437f87af0e7611ec05d88290282289c41740019056119c3d2813110661bdc41a8a13104e000440e82cb046a0e141a286b880031e943ad8009000a18341168819037e063400046f78f3e1bdc52247a78c9200f23cfc00b000a181c52746f7801600141db83d10dee209a39cc2430616098a391c18f14ad1bde30383e6832f010437b8722805302cc0448817012602444108029103e065c14682a51405065e4108029103e27cc0048007000a095c0cb87690ede1be437f87350f6a02ec535882909da20bc0a08a16805327cc53180290fe2282c41240298052062c003800514d220bc3cf86fd0e7202ec0a08a7510491e7e3ad87a514cd1d763f588150f3d065e4108197142e0504417813114da207c0058009000e001434b869315520b1c2f28827103a28ac0df87590eba1be437f87af0f4e0fac22285a10a4214ec23b882894571794004800706d6089c12888350eda188c37e88310fca2ac20cbc821032e285e5408824832f001400380bb0e721bf43d2875b1042002c00486970d262aa416385e5104e207411683e7037606fc10d83bf032d205e05980891056205c1468ab7104227cc5478a0394fe20924f9c6c71071205e40b89f3105e294c41c49f3902e002c003800513e6136c2728829104e11ec3d786f90e6a02ec0a08a17104927ce40b8007000a27cc05d814114fa20924f9c00b000e1cd439c86f90dfa1ebc5018a64902f28d441289f3102e20ba4f9c00b0012001c002814101761cd437c87690f5e1f8412b847b103e20a423384db13e6129c22082450cfa169c2d2883307ae20c45588a2b0bda2072547ca8f09ca209c270882f051a002c00282af103a1a542f286310c5620d4418845115622a641f54a8f851a1a5a544c7af10261f5250bca6b0f5e1ed437c86ff0ede285c4108a81858629fe538882294ef1bf43f285b2942f285c3d087590016002400285e5150206ec1f5881d08a229da53eca9b103e002c004800714fa20a412b876f0dfe1ed423d4a7d94061bf43b68a8e94a715743584a038d26179423384a7076e002c002875b0f4a0f9c4138aa9153a280c4104a4f88a20faa523c5490b1102ce25680b3148e024c26084bb097e2ae44104a47811220ac523883714fe20e2523c82b016612b40448a47104a28d455d8a8f10421da454486f90eb2294a523c0891056291c4198ab3104e02cc25680ab001200141b18a7d0d262aa452785e50c6a18a4410881d106209bc0dd8aa71561293e34b8693155218d44108a4f05bd29f653e88388c8b191401e4abd86421aa23afc7010ebd2aee1618696957320dc4178827102e2aa255bc00b0012001c146829d05260a6440e881f104a28d454d869509b613942f2862b1052209c4188ab5947227da544ca891071291e5238838949f28ac40e8009000a063c13887730e061d5c0dd8a4f10712ace26884cb105e289c4144ab1801600242d84aaf8752171254ac6491529283e1a18a488fe30a340058005054a0abc40f881d0052068c34a88330bca18d44138aaf077e283c3f84aaf8bca062c0d186351066209c556c3bf0bad29c619b8a7094cf002c004800500520af40c586950bca2a740dd8a67104d2aae123834d05f12aa60058009000a1a5c34982c7058617943178629103a209441a8831044e06fc2d88aa7952e1d62552c56f0d612a8e10a804e95431bec3eb4a9f8c2e1a4a536c2bd0d2d1dee3bd830694a712b40048005153e209c268882f14a61a5c2f282d914d92a7e3498a9d801200142f2863514d92a6e1678696951f002400382570d2e0b3c40f4a8390261da250bc009000e285a540c00b000a179454083eb08a220d2501c4e51405291e2568a8f095a119c52384a7105e0f445414a998f422a5e40987e0952b192c01e4a9390162a463ee873a951f20a426384cb105e209c2ae8a8d87a212a2545c3a509111e1e3b988150f0d2a262568a891052132c4138a0394061a4a544c4ad148e)) (q (ReplayFast.packedGroup 6 0x1da40b485a9095a20ec40d805f00b6014401a8033071a16ac5758af710fa194406e8855034607440e68621051a0afc15c82c510c21a2442e8853109e2b241cd839110022014405817110ca1c0c37d86ff0f721f5c39d827910d21bbc036802f0e1a1bac374800300ce12641f0c3e1016d01b609d806d01691bbe41d881b00a2023400186e90dd61c34017806d060a095213cc84f095a00c426b846710e211440a0858b0a420476041848e81bb16ac1c68879035e1f84256883b10361a0440286fb0fee26f443880dd023a09e4146874110c22b241c8845110ca198c26e86ef0cae213c0c9808b00061d44376c8110dd91d06030805b0c420f4420046ef83c612b42d58681100a1bec3eb88010e061dcc41d881b00a22b241cd886509ba195432b884f110a09c4047832d00821c64375870d005e04f4523427982d2017c02d819d039904764de8871095a16ac340880b0dfe1cec40286fb0fee2004381877310f21f840b4805f00b6047457c81d70c422184564886509ba2bc4427411d8b5621e40d78169095a20ec40d805f00b601440c581d1039a1884146886115920e6c22888650cc613740f18205109e064c3a786eb0e1a1d1c017817300da04f405a40dd937a21c425685ab0d02201437d87f710021c0c3a0867f10f206bc0b4883b1036017c02d805110d209e40c581d1039a1884430850507360e4422882d70cc621740f182050caa064c3a787510ea61bac37786f30e1a1bb438e802f0006010409f809701ba1534198811c84f321a425685ab0d02200438187b90ee619fc0b4805f00ba016c13c80890126213c57d828d052a075c06788530c4201fc27f4afb90d205a425685ab0d02200438187730f7209e4049884f0132022443888050df61fdc3eb878b0cfe1da441d881b00a209c41968afb05a20b5c429885d02e20cbc4428afd15fe0da4523c661148e1aea57fc66306ea1954208813f0e371c6c0204afd865a0c041b386ad0d7614842a4858495f70cb4438805f00ba016c0eb80cf0c42019443084ff08a201fc331885304aa0c041b2837d10b909e643484ad092e152413c888495f30a3413a42798d760cb413c4af1854209d24dec4ad0b561a0440586ff0e76201437d87f710021c0c3dc877310f206bc3f08af10c422184564839b10ca13bc26b884f10d20a840498275012620ec40d805109320f7c1f08663016e02e40f1820501da064c01789bd0e9d2bc61c68169095a018402f805b03a2075c0c58af095ef09fc43c861b15c12bc6578839d10c213e426f8401109e21a41db8af581261262579c1e703c60dd2578c865051a13bc26b884f15da21a2575c06100be1af4575887d0c3619ca576c09304e92bae35e85a9006a00cc32f86c10ca2217456d86a684ff09fc4c8c65310f909fe4c8827e95cf04e4198837293231b24442427f8f5e264413f49db80be01741538295158221724c8c169095a017c02d85e50bd217ac2d581d71102218416984f109fa214c432884f0fd701c423d427f8fc205a402f805b0b5a2bac430839d10ca2bb444087eb051a0734146805f00ba221413f885505360a5442e814710a509fe14686b3068609fc42e82a70566214c4c8884e8fd705a45758861073a21945768881095a017c02d86871002201438186fb0ee61fac3eb89db039a062c2eb83bf07be221443484d709ba21c442786b30d620cb42a4827110aa0d0c42e86c3028216224edc4ad15d621841ce886515da220434388010e061dcc1c8888513b61acc196827115de21524edc8850cb605a4578885515ce0cb457982d7109e276c1394ae795ce2212579c04500860cb41ab8af310a60c5c12186a9090609a2579c8551076206c028824d05c609cc26e89df10d12bc63598aef869a21624edc83b10360144045808f13b52bb6030805f0c6219ca575c06100be18cc3394ae982de16ba573c6530d661b2443e4ae58bca17ec571c87d15c3221456fc06100be2b76364867295ab2b5456dc31110b12b66386802e95ab2b5455b888495af2b244304ad580be01741c186cd11092b4e19e838295a307540d18854959f12b427e884f159b01c423c4acb8c420ad44284ac98c022b1e1ce85ac958b28e42d649c38dd6270a561c3bf09292b0655c885495772aec4054abf8bf621f255dca3b08f12ae61a18384956f0cf442c4ab3873a16b451b84749553105c1d94aa788d2146252ac6e1153a28fc3248a54953b1aa4353854515292a6615f8a8f8346075251fc325147d2a060d385de94ff069c2ee4a7d857e0a0a53aca7514ef14fc32686a494eb297435286a70a8228fa534c3d30bb5299e2138a658a8200f2531c4230759297e21183b29487290c52f88ad0bfe249252fc60b0bfa22da52bc92d0c0a25a2521ca4312c9293e191864d0c9e293a529c5a30b912946191864b0c92293e4e3803d14930c9435443238d4a1a9c19189c6948b0aa400b80ba948724a430288ba946b147c28b853701c9271e29b89c694570d0c35a4a2786420992512c3cf0bb5285e26e8a509417190c3354a038c3217724f9c2a710631b0c342482f93c61a02415c32d0d6520962d385dc904306640e9481f83360a1a40cca870d01205e3fd87a48fe300240038a3d0d091ef651e86828f4f062c138479f945a200a3bec2d50d2d1d6e16a86948def1c0c3dc8494846b201c3de40b3902a) (ReplayFast.packedGroup 6 0x221403c85a9006a00cc32f865110b21b1c35386a5062e0c04290885308f228c412c44e190c212b403c84e110ca16a401a80330de62b8c32888850d8e1a94582c53110d92b8e4428ae300f212b436786950c2e21e457587030fbe16ba575c3bf0d9e1ee424a85490d612b8e030805f15d51bce2f285fd15c502c603c84ad00ca1bcc42780b110ca2c1427e84e110c12c1603c86f3109e02c44328065095a2204582887109f22184300839d15692c1644086f3109e033402f805d160a1af4361888510ba2adc1c24b0580f212b45728aac8163033425684f500fe13cc440885310c2180457d80b095ff0c0435640b18d0e1a0435e80b095f304dc2c44ad180be016c14682a115a12ab641785ae8de71bcc0558079095a221457c8881155a1af436686c910ba21f415985fb0d122bee4f185ae955b02ac379803115592be601886c7155b1aa42418084948f06a42f14a1f8352177a3f6c52d0d511e3e205851e8e771b2435347018d921a92379c0ab0de51bee380878e8de700c442c8317010513861ce8a390b6501e60b4809d110201e4379885102de291c429407990b2027444080790df21dd437d885d0e76214c16a884f057a21541698851051a1cd40b4824309c221a404987ed095a02dc05a80170282218427b887089c301e437c8775013a220437d885d0e76214c12182d5109e0b4c428828d0e6a05a425684e109ca21c44308141002e02ec3f6c0650f4b0c5c134473b8d221a3c146816900be016c0b78851058e0b740e88855109e062c13a827101260cb443488850d6a1c362b3886c8df7027444086fb05b20b3c428816f10a51bee0b4809d11021bcc428816f10a61ce442c46f380be016c0eb86310c3e1bae43e86e98ca621e21e5c6c508a2198a13fc05f00b60b1c0eb40dd8bd21a0204ec4ad00f21be43f68803013a21740b4805f00b6037443c85e90d0e1a0414682b305621b0c427885110e2073427184f9031621a4556886081bb2b94343828d05360ac442a885100be016c0d181cc813b05a404e885101ba0a34572868681bb017c02e805b03ae179434386810d7a0e1c19088530163276c442409d80be01740b7860310a60c843438681051a0f2a03cc0dd10a2287c06e88510de605bc429816900f2213c03f809c80f30374428816f10a605a404e827f110212b403c80dd10a2180c582828d0d0e202c37f873b10121bf43d288010e061dcc379816f10a605b43f0883b103601440328af90126023442a82b710ba02c405d8141027621c427588610df6000c37486eb0e1a00bc1cd85ac8df70e441dc83e681630374428816f10a62c1403c827f11021bcc2568603051a1a1c40087030ee6202c37f873b00ca2be40498855056e217424188050df61f5c3c5816d0b52005c0da80b110c213ac4388afb0d860dcc196881b00a22bfc2c2858901ee104c37ac02f0e261bd43bf830895ff00d40198549110a1ad435686c90ca12be614684ad016e02d400b81b310c213ac438814110ba0adc13a88548e6309d40d980b68de709fc03c80dd10a205bc42987af02d212b401888650e8e1cc443886f315fe099c1ce886109f20212379c0dd10a205bc429874702d200c43798af9161702141344af981ba214450fc16f137a214a398c49302d215dc2818747143e1bce0668af680f309fc44087e110d22c2c0b487e101ba21440b7816d04fe2c1403c8031010a1bca392c52508f11bce06e885102de214c0b48af880f3213c43488511102180c42984ad08de136426b886110e22c44402880b0df61bfc3c587d70e7601e417384ad0c06135c43884d910c2005c2338321013a121424185ad07360e44586409d8e8e09a203cc017051a214c41d881b00a209b415b824110ba050436180bb01720194031826906020dc41ba81170436027439687310dd61bcc392871d00f2010407a84470b152c461468686961f063c2eb4b0d851a20ec40d8051091e019412e8b0f0d12202c37f873b01762c3409e89c0961f1af43544b0d851a02ec05b81410116217415b88549617139c26e886116132b244324b0780ca11ea582c0dd10a205bc4298169148d2c0e1cf85ac95f70ad40a086c30d12201440586fb0dfe1e2c39d8375036a02ea13fc0dd10a205bc42987e10f5e05a413f8afa96031dcc40a873295ff1d1c23d806504cd2bee2d6860510c213c457d886495fb2b7c43e4afb895a11ec3a3806515ed09fe06e885102de214c0b4803104fe218427884fd010a2be63a38af7937a09a2578c83b10360144034806f138109fe06e885102de214c0b4806100be09fc43e8a4715d71a3c3488672948f1d1c50f47538c2e2b7a13fc0dd10a20e7443284f5109e005c27688710ea621a42d5816f10a605a425684510e8e09fc50fc263137b0c5c42c427f859e09fc3b4c14110b91d1e12188588e831b1c352427f851a0af4167885510ba024c11386c50172198c50f873681bb05a42d4805f00b600d4019827f10f20374440861f03a2075c0c581a3051a1a3c16982dd10aa214c427827910fa19443a0838d0ea61d1c434475389ca136c430839d10c91d1e42784ad00c2016c249809304ea1ddc37f886d0f821a9424c852d0a620edc20085008e831f843d784ad0b5a17f443084f10fd6219213cc06100be19ca06ec7e101ba09e457186ef8bf616b213cc5e50b59037613f88790fc2))) (q (q (ReplayFast.packedGroup 6 0xb5427a8b2e870b050457187d30b090b0e369805f00ba0d0c16183848fa702cc3e940298e1a00a402380430a6214ec2b9470d8e1a2212598c24305f12cbe03f80d8965b187c4284ab980be01743668ab896570f4437446fd8d7e133c3038b290dfa1a0237cc6f90fc216b2594c6bf08a2133c2c04a178142285a593c07f109d1d5e26987568abb0b8403f82e6805300d40188029110a15742b38546964b13143404b23830a075a58dc06100be19cc34e866e9633018402f86d90c2e19ca589c3d110f1281e5038040961b018402d83d10c3a13942024aeb898a264a567c07104ad2aee2618a0f88a216024f0c4cd00e22aec34347e580be0174146829b028e21723c6c4cd05661a12381c05f00ba2782014c8850052092c42c4691848e2162284c7c10fba1dda014c50900521f942a485210d221bfe3668ab70d651a4633e885d0e0622042d388710b4a21e44328869095e21d44e6886109fa1ed442786910c6a18bc0a0885110fa0abc36282270b0a1f543ed86f90dfe1ebc3c6847906ea0c0458649cd877e0e7424a89c908e91ed6030805b008e00d41ed83b30801096636385e50bda1a5442882dd05a60964427807110a51c0e42e886510d221c4257805f00b619fc36184ff0e0627cc342868110a60a34158829b0bca214442a81d703aa06140d189cc8e0712bc030805b1002200c38186f90f721ebc3f0849508ea0edc1c684010bca16362d28875013b02742d740298a12219443485490a42018402e805b0b1a163c58c80290f6a220442e84b31542283c40088030e061be43dc87af092a11e423a83b700ca0e3406883ff109e21845718071077e0e7442a885310f221d41208ac18b4619f2550c05d00b60a3415980d7109d283e030805f1625273643c85e910e91ed6550886510d200a444084b316321524290805f00ba2b3c4278a0f110a2b043438aeb10a601c44e6847901261ed442a86ff06861dbc1c18b1186020952575c5e500c2017c02e8321070e0b2c428867315d5283e259880110061c0c37c87b90f5e2b8c23c885500e2214c50788848fcb2a844328869005222042598b190a921484023804310e215d43f2885d159e213c5608b111002200c38186f90f721ebc571847910aa01c450788529583017c02e828d05422b02588c06100be1a1c34285e50d7e2c42567c4b300c2017402d80d701a20b5c146806510a211e43d687af0e061be43dc8803092a1a1c1db85e50c1a2b3a3f2c4b300ba016c36187e4954321944348029110212cc58c85490a42017402d804700861af42c788710aea1b3442e87e58eae213c06b80d1051a01943accabb0d091d5e15981410d0a161437ecaa1100900a602380430052163c363857480531a5c58c886910ca1524290805d00b600c458d858f0eae2c8c3ab8853051a12d403884790f5a1ebc3d987030df21bf43dc87590fca2b8c42a82c3058e21744288693092a179459288790c3a184430b886110ea21f400b816f00512c962f283b700c2016c1df88610c520ffc43a838d0fdf05bc2d84757851a29b416a82d3059e2154427885110ba024c25a84970f721efc38186fd0eae1eb43f78693164a218400b8b27146221d2593c5e50c22188c43c887d031e089c0de4b258bca018402d861d10f2063c23a85d7071a2c761db83fe96370a3458c886510d215242908047008621c42ba84af0d8e1a4c58e885314da0b5416982cf10aa213c428885d0126050424b87b90e061ccc3e980b90b0a005c58d4b1d8d26219402e805b0062093458e8b23909e2c7e04380d0963b12bc03884790f5a1ebc38186f90f721cd43ea84970126215416182c710ba21440a08a450b0a2c6e43086c50c5e21f258cc86910ca152429080470086022459188710aea12bc58d88810d8e2c6434b8853163e0a3442780a700e20b0c23c885d0f5e050437c873501692c6e43484af0112018402e805b139a125c03287b916361c0c42987ad100201c423a89f3109e0e3442e80d905ae0a3458e4b238112219443485490a42018402f805d00b6163c58c8853164622042598497139a1ee403280710e06213c3d6880101b211d4146838d0d0e179420388610c0e2c42591c8650a4215242c78b1910a602244348b1f109e12d403889cc963f017402d8031163e0b24590c08701b12c7e02180a896332c6458d4b15856a2c5258ec68710a21794306840710c12c6e02e805b0086029405482bb01b12c660448869008601940548a6d110212cc4e64b178166200258ac60d0d0d2c4e34386850bca1b04588c67310f92c36032807104ca214a284c50910d92bae304887c95c7024c24b4acf880a218213ec05d00b6010c06880d904fa02a2379c031010d13de379825489c31384442806100be1b3c33944e189c22212276c5570b39138603c85af095a1f7c38184e10c5e185c4308aeb10f113863f286fd0f661a2c2d484ad006a00cc32886a50a42138443884f709da21844328a31873a11d2270c68b006616a401a86510d4a15dc2708b0510c9138629087e50dfa1ecc348868b016212b401a803108de11d42a3839d10c22b3c42986b10e8e099c284815d0cf9096603c85a9095a00d401984e109e2219451882590d1618bc32885af0fca1bf43d984790a421a92547c05f00b60b1c5474a318bca0966442825915f91bce059876684b312b427084f110ca) (ReplayFast.packedGroup 6 0x3e2020c72100811c4e38f8040805f1c5c01747118e2200ba378c713005d000e3788002956717ac55949df801e277a3abc6c30ead29463708a5080db0a940364a598c562962539c24314e52a062f68ae894ff1b2459f49f38b4e29fa4edc5a715011fc614689da84570a543f84229897227ca0a2c0570455050e02a814280ef01540a24007800e01da0c9c057045105ce004817282eb00240ba409b801e026a008c011032506560088194878f004c1e343c980260f221d1c00b07450e8600583a0936f169c4db401b800a006a00cc0050031114e02c8452803b001400e4075800e01d25cdc62917352e9e36e8ba697330b2c5cc41478dba051a5b8c06116e12a3e30f8a8e88c30184230446580c21192231c06108c508e602f8238846f017c11b423d80be08f211fc05f047d054602e815082a701740a9423b80be08ea0aac05d02a92e4602e8b90977b105c2054bbb8c561a625dcc4c115c52ede1238b8a976b05041528370972f2e5c19e893c887710ec3394bb3803e1012403c01f01b11dae403876a97630db434247198e320102105c20b041209c238ac02f0f9e1c525d7c21903ad2eb613780b48ec7062c04482748ddb1bb4001470f845200bc38787628f2f1ffc3cb4bab84060804138479590221e525d4c653126d2e9e18886a6974b03f40434ba3803e033a5d0c16102be0bda5cfc1eb05ed2e760b482529737139434c4b99830a1ce25cbc93d0d9a1aca5cac5670d752e4e235867c9723047c07d8152971f18ac34a4b8d8ade1aea323c3a70b89191632386448f33203c3cc4b8b83460a0a5c4c039006e19425c3c4690a621aa4553835b8a2e07ec07f89f500790d661ad804906b1287e2d38a1e970b024c25f84989707091c17b82fd0696039a5c0c68516ff0db41294a658a8a150c01e453f8a7e29925bec54b0b1210b424a4b7b807200ec1954b798d9e1a4a5bbc4af08e92dd61338263020e02125b8c42108c12c6e36786b293df05e42e348058ace1ac23f0cb1b0d9e20144f787e116730d3c3594b1b8ade27a24f7c6cf0d62159c47d49e18c46173240ac3550d69201642c86cf09261634354830106220c5c42e8853169621d4030805f0d9e1acc339834d0bca18c442a8851051e1eba3f0c04f13de15c435a47af82de1ebc57447b98816146a38cc80f0e311ebe5148252815f041c54a40ad96ae220443a89e1015a17942fd8b1b10f902b60148b57110221b4296887110f22d542c6853110ca124c4bb806100b614845928b4f0fc2200c4028801071a0e7442785031026201c40a886107fe101c3d7878b0f720edc310861908f21264428887d015a024c0578855110a28ac35d885d065a2ce25aac6bf110a27a443e47e18b1a21b4298886509262d5c296897710e22204030805d00b614845928b4f100620041c6839d1026205443087e10f5e1ee423c806516aa0ffc06883b716e12dce0b58b6f8606094a5aacb57013a22024f0c5210b1a2d5c436852d10e214c42498977110227845aa885d10ea17a436180dd1006204c3f0809c96ab21b42988b570b1a124c2968521110221c44bb89e1110a21d444085e90fca1a1c55cc80310261f8403c85ae8fcb1b3414687e515722152500c475146e16c24f0c8750bd2219402e805b006a22145b786bd0d8621744f0884f16aa28041d98b36940328045b8c08909312d563dd87b9102620543d7880108f22d543434a0180ba016c06880d700ca0b0416682d710aa214c500885096df17a42e7849300c2016c0238b4f071a0e7443083db07fd28be2f3839d07ca28bc23a425984b213825b6c2270cc52cde030805b076e0efc59b4b5b89e22d6a3d8c8070f612dae123867c8fc7201c3f14b698d8e22122c6c58d11022d5e01489b511091cde4038736940305bc5004b39844e0dca3d1c8070f451636434858d11092cce26c8b3895d721c429588648ef31e443bc458d8b1a21f401489e88f1f17a42fa887510c213645ab4773909e028442a458d90da14c4436852d10e221943b984ad0f1e2bac40188130fc21632595c6cd0d6116362d388790bde1632575c6bf0d022bac2fd8b328f1f21b42358029008e00d433e824b0f1e010c01880e49627090433e4ab7848a19f23b9c8850a4200a4436846b0a5a21c4298886516261afc5928805100e1f5c40088150ee6128c25280891656028442a8ab710ba0a6c139832d16692ade3668ab70d692cae021884f01461afc2628a2b10ba05042c5845116562182589c607162621825b3c9dd0f7d2d96030805b008e2d8e1ed8404941f12dc5074b6181a2213a5afc19d0bb92d5e2f285f516ad2c8e1658b2296bb13543444b5b8c521e6a5acc5e50c0e2d5e3cd886096ab019414680d89627018402d85e50bde2c4c202479b80c2016c3cd47fb876e12523fcc7fb0ff12d4e22883e496a3181c2648b4f8d022d363cf84749697190c030805f0db2188c33a4b498b46061430a85c8828f017c02e82cf028d1f9614689db0fca214a38ec71d00812786381805f00ba27844298321168f2adc1c14b458c1e1712381c2b305420ab442e88550e06214a5a1c0650112033a5a0c6430e752cfe030805f0bca19ca59ec2ad0d092b4615a8ad110a12cee2f2860715f928ae3668a2a8fb71f743ed4b3988ce26a2599cb3310f12cde1ff8860966b00a435d4b338b4621d2597c05d00b6)) (q (ReplayFast.packedGroup 6 0x28b45184cff8b1610bc2294cfd896a2b8a67dc6d9153d33e62b586b099ef15244f44cf5892a0edc2f04cf38606094c678c1e306dd33be0d085e0998700ac182825506ea03d466181448e931b0c25c8305027e33aa0bac74902e91b4636886b099db0a3c198809904e52ff61828bfc99d71a14542837099d30cb435d4ce78d0e2c5c5614ce58d961aca671c6970d2618ac16f4a4580e229124fbc16f0c0a27da670cb170931337e2988cdd88d2123a66dc3070de21dfa525ca4b04a9336604c849699af0cf466ac31105ed334e14681cc98db0ab46364cd1896611e2667c37301de0dba666c6cb0d61104e208841308e9332e664837101e203b423c4cc981ee331e0798478998b1b8c3544cc388a2162a5b7c17116dd33062398256997f180c0b78a9b95f61a0a372c6e5153529160b78a4504ad32f62748cbb85ba1a5a65cc227037132de1ce8ac489ef12d403884f715c532260b785ff044e32243c5836e8fa72b0c3e98aba996b12bc659c141159a2a26544858499630e740b78a00995f18741ea4cad983605c4655c07319530e7c1cb89c0994f12bc57189c917dd329621f851c994715244da412382460552650c6c5141d2e160b885ae96cf2d9c2eb475d877e17e400b85d70eba0fa20dec18f01260efc2fc8017170a1efc3e18a610e3e1de40de80b906d209da64fc3c3078a269a64ec327065200f24fcc6a70d4a0c9c19489f8993731dc4b94c9986320c6c532803d084a1a9264bc65312e5325608082fc992712d45664c9183de0bf20f6c2f903da0bfa647c1850b8d323654b87f4991709cc63d83310e3132263f185ae990f048c0a84c85869a0bda641c013138a31f2640c2cd0e7131fe09280a298fb10c408d89a498f709cc103827498f3019c12a4c778ca625ba2dfc5bf0b8210a263ac6030d0531ce26a84bf129131c61c6848898df1b7c3544c6d899a01c459e836d86da0952635c4b3092d31662fd88b688e301ac2388c5898d307ec1954c678bfe2ba2632c5410d5129763268a5c8b3f167c02e806100521682631c53b18c3119c245459f80ba01842cf4c5f8026003c24c4c2b8b4630aa4d4c4df13513176304868298b7088c3314c598136125a62bc52115fd3156157814106e5314e2448c51882e0eba627cbd9091d31361df83e498971c243884c4987721252623c13f01ea1612622c065091d310e23384d9091131062d1863e93ab05a44ea4c3f89ba122a61ec4690a62122a3e0c4fd0f8130ee2e385cb0c520eb261cc059178d1f1627e87c4986f10f42054c2f985e145a61ac60f0b46190c2e34c33896e114450780f10b1130c65ec851c985f04a428e414382861c4c3a24c2d8b12104c2c24bd981fa020a006c013001a2f6441f4c2b8c262672614c853009d309e25c894a984b046c2a589a49847134c59e4c2180c6125a60fc3a90b9930761d48488983701ac23c4c19886612521c9c71907262692192c5310d5211a4192835a982f148418086a8982b1aa4353864f138d304e30c899c9823131438c89a517e21d64037806907272b641c986ec981f2fc45f74a458ede2a4451d876d102e01c42638017073a28c4522857f07d5300e27e8c02981b139c1e884a69817081410481b8980f13143428803145a301a604c719134a2b645f8839f08ed301e38c871d134a2b645f8839300063016035875887270e4c23a4c038c521a4a600c53714912f5e27e8bd697ff04e41b84bfd80e609525fcc5dd02ae17225fac01707d50c961928bf9147d0d6e35486a506b614625c3c5310d521a940fd8469170e2fd4326803d01fe041c28e848f17f710fc5de4bf58a621aa435281fb08d22e1c5fa8107007a2fe64fa8bf7967e14725fac4690a62122c24784f117e710941d74bf18a4a148c4e24a3380e228cc5f74be58a462f925f7c4c71599136e26d869297db21dc423871a97d714842c04be988ce13745f3c0a109492f96225858097c70aac3424be1844e0dba5efc0a105091bde37b880097bb11ec12b838d02d2294a5edcbdb126612c44914bdb895e12dc48e4bd185921a5a27ac4f517a12f6622883e897af18743494bd580b201542c44bd390da013a5e8c2db0d2d2f3e0a186f10e892f36291839f08e92f2e5e582b1054e22925e5c8ab055623125e4cbc9053e0aac4604bc9914a0a544534bc7889e112438d449b8126126a5e2c9690c0622fa322c645007a2f0e1d585ca9783069c2f14bbf8c32176a59fc12901c929e6058887494eb22fc4b78b0f11e11f7609680a48a13125c28482748f9f1f743e749cd8bfe18244b34813848a19f40ae826290230914132402580b60092407c80f114e0a64443480f855e0a5c44547ff912e024c47247dd8fba250426088988fe7123408484888fbb12e426988948f9f257c4a484bb11411f1630e86988f8318a434c47af82820abc1ba47878f0e0dba3c9c16d0b5d1e462f687ae8f0b1b8c53a409d8bf602723a7c4b113991d2e19b8a788037014c00d401980a6006200ec0530039006e006801a8033003400c401d801a0072017c785005d01063e780408e171f3c38547138fe61c4a378c7f30de1000e3ff80028e931ffc3a547298ffe1ca2384c7ff0e111cfe40887c48e7b20443a4472790221c9a396c80f0e9d1c86407872c8717204c1c5471f8f221cf207cc7dd01f11c5e3ee87c087171e4c1c540f98e7e) (ReplayFast.packedGroup 6 0x29fe56e8884905f19dc2da80ad0b66122c01a80b1075e0e343d388810b5617942d3815d02c6334c3198851105e2744404868305560ad45938852905f02c41c685b50b5a21d22cfc5b301620e343d388810b6a21d42d5888514fe2c6454c815d02c6334c2cf88710b5a12e44174cd38b6a21d43d388810b56017c02d887d0c72334c6a64a99963216d443a87a7110216cc4428a7f006a02c41d7838d0b562a6430c880310fa2a5c3774b198f4e22042d98885092600d42da80b1075e0e3443a85ab16ca2b7c6bc8d4d10f916ce01a85b501620ebc1c687a7110221d42d584ad07ee13cc4278079160e17a443c8ad10d0a200c54b85b2960f1a04575c9e30b6102c62da80ad10ea19dc058466f98860f6a2dac5a310f216d44c8806100be19ba2dac06100be16d4583887d110a1b24338466f8c8619ba3dac86d0b1a12e42598aea8dab1ea4229459f8daa167a3d3c7a710ea168c43c89910f4e2d2c43a47a78f6a35fc43e87a709c221a46bf887d0fc222123dac7a70f6a13c443085eb163221e23dac5e50b521e9c58c88790bd6218427287b4963335fc58c887c9aff00d45ab85a90cbe00cc4428b598ca21d025a3c5fd158d2cd628b8bd28f4f2da4442859f10e21a4c2f28b570cee00d43d3887d153e188c317887910ea21841d7848910ca0e7426187e110d216b435887df0a9202cc5614ad380be017456947a78cbe1a4c5ab8033006a1a942da86508b571af42d5888116ae1a9401980350f4e21f43288b078b461ba212ccb1910f21f844348b4b04b221d23d3c5ab1102221458c887916961f8443488750d7a2d5c352867700c2017c35886730a9217943178861077e1e9c2cf8871096e2fcc2448865073a125457ec5ad152e1eea3d3c5ab110222143f0886900be018435e86730bca2d2c27088748b5716ac44247638ca21a922d5c5a5008a010c02380ad0b562174361887109db13b45e945ab82ca19e466b885884bf011c0228043092609b46c1825f10ba0b3461485ab10a20a34442805f00ba2b7c366887d18ba200c541876306022d1a3b1c26d1b060a3402e805b00860954032827d8152034212fc8850f4e16ac428888515be21f430482270cfe124c1368d8306c60b8412f828d09721a244018809101a28b43fc86fb06de0cb442c831704862cd413e425f8b562144442825f0c122bf212fc8850cfe124c1368d830b560d8c170876310e212e41808851051a1a244018809145a1fe442c824304be22146ba827c84bf124c6c1828d110a19fc1b182e10ec621c425c868910121fe44018a2d06022144121825f04fb12e4442806100b600cc01a8adf10fa1ab411383cb10c2101c328838d1afe170c4328b0704d1097e05685a3166a1a7413e825f0b8d16ae44285ab0f4f21c43b1c6cb0b3d16ae4428047008a010c249826d1b060b4461482d710ba0a345ac85ab0ec62b7c182830306021a0c40089b919da00cc01a87a70ca202b435647a795be21f414685a30d0620044dc88090ff220ec40d820b1872198c1b287a70bb935d601486b08ec71a0c40089b910062a0c02f805d00b62dfc12a816900ca07443b180d096b31af43618d748b57011c0228043092609b46c182d118520a34442805d00b6360404480d100ca16ac4328adf14fe21f45ac88748b5712cc6838803145a2a0c5b08257071a16ac0b48a5310e9360e02e805b008635ea6c0c88500c2016c1468adf10fa17ec303887510c21e6c2028865076e12cc6708d069aff184c3cd4d7d80ba016c15d80d696c3017402d847b00ca01c45b04d7b8152035a6bcc05f00ba016c0228043008e0a34568884f01ae0364054807f035230a40ea82ab10a135de03f848a9533124c02f805d00b6011402180470d061a0414684b3098212f4432884f10c2036406b807f185202a415382ab10ba21443108a989aeb167c4384d738c6235c616386949adf0c5c12182f69adb20044dc8275012e09c408b820b193d35ae2648a309acb099c13181071ac935a61218263062b0c4c18a803c9acf09142d2826704c6171c2e48107084a35960fd803c9ac717ec3404d6185a60b540104d5f8b4a172a6aec427021600f26adc2431a9d35666aa85410a7e2a546abc3190d4d355635486a506362a526a9c6cd1aa30d143594a5b8da6296a6a7c07f04c935364cb89e30ddd352e04080e6994b11a46528aa69a930a3c1384d47827e14942c24d458cf6350e1418287025602926a0c107010534fe1fb8a629a7b18ac3188033006a194255fc03300620d0c1a6832a89db1b2c2764a7f94fe2afa69dc2250e3502c624780b1091134e61c484949a6f011402180471a6b11a45e94c0f80e2050468c80bb181e1c1c00e4d338d0a1a1c35f8a7f10f913b6030805d09d932b665684789a6313cc041406380c6270a697c1f3047534b607f80e49a5704040734b7f852a2dfc3414d298d961a924dfc39f072e26fa693c4990862125a4e0c793138134960b689c09a4705bc12b4bb7857e0cdc5db4d21812602d268fc79f08f527de03889f69a3b19dc2ee4a398bf61a224fbc39d147227da68dca2d08f53466181817104a1345e110816d0371345654b8a809a270cb435a4d1190062a5c5744d0f90062a5c5644d0d828202d2685c34d0d6534260d18b8b039a083c11d4d0789661a12682c6c90d650806103820106dd340e0d885ae9a03)))) (q (q (q (ReplayFast.packedGroup 6 0x2b244404343910a09645bc85e50c5e0d0a3d0cd3d0d291e063638779937a1aa23bbc6c7051a1a543bb885d055e34f44284777808a010c02382c3064221541498c288ea31b3455e444b95b61aa21a1cac710c10a760c686e8832b011c1ed418d89da21c40ca8861053a22041a186210c32214443e82b51472200c54b818d10fa22042258750831b13b4438829d1102065443083430c42214415a861910fa28e440089b9031a0f442ec886914062bb442a47519102018402d809d07fd1cf60ab8b74889721f41c686ee86870a741a1819510c202ac2d4844a853b0d0c432819510c22c34434861d09da21c4263818d110a02c42ed873d10aa024c52d8717053a1ddc13a473d8c3a02c4396c1a90bb91b5e30e82d385a61b1c34a444b89da02c4030805b006a267428184478766101a1a1c19510c20d0c0d48a0286870d0c440819510c206344428855053a34ec2238801137209d2223c885053a13b443884d300c2017c51c86870d0a21f42f286bd0ce50f9e3668356868722140ca88610c3a13c436386928377122453c848e832b065444081bb0b5202b44428033006a2d620cac885032a09de37f885c832b13b443881bb10fa1afc228814109a206541598b5d10161f6c2c485490b16203437d8801137220243fc8885031a20ec0288663086a087c11286bb065a0dc407b834310aa09dc6a48309011e2c821a1c4ed10e206ec43e86bf08a20504268819505662d7440587db0b1215244428aef0d7506ee44286c9110a1d4c440819509da21c426883dd031a16a4030805f006a19cc30d8851056a005c5118687075e202453081bb1612082644284ed0086011c1048467066b11a42b986b0841316a405680790911065644286010bfa22043a9887c831b02c40c5818d0bca17720c6c885032a215414e84ed10e21de443084d1031602c42f185dd076e082430d861710a222040c680170d0e2024405881715220fa41f3844708960e441a1833501710d0e41d80511036023c04589a6866b13b443884d10d0e200c54b883b00a2206c09b813d134a1e4c4e24209831602c444285e3076e17740ca8855053a13b4438877910c213442e785a900a2206c43e8451066a1e2c3eb87f70686220432086bf147206bc40188091506205c1f2839b0b66198c0f1820900221d44396873d138a1d840b9813d1986064a1a1c87d066a1fdc3bc8861031602c42f183b70bba16a4056861f10a213b4438887d08a2134400b83e90f422a5c2d48033006a19441038d030cc50cd627688710ef22184228818b016222142f183b70bba065442a829d09a21e8c54383e91472005c5968880840f1af435241958ef221840ca8881151e214444282c310ba13b443884d1031602c42ee861710fa1b1465187d8832b0654103885d031606bc3bc867f10b20c4444285a901622b4c36b86410bb9081e3bc8861032a005c4428acb0c0213b443884d1031605043618b5d10162a446bc80b8832b1a44428818b110a065442e834314f906560238045008621445c58c29110a2b2c3bc88610c0209b4276887109a2062c2e781410d862d74401880b101a2a5c54887db0df62bbc1458089017201b459a8207032a28643c08d7f02360cd26bfc60109da21c4028881b0b1230b41f1871102e216c259ac88515de13b443881410156010c018837110b20c0417c80e7014a11ac59a4b8b910a062c15c8aef05052b2e14682b505660ab4428885d10a60d0c1208b8a8ef3062c3bc8855140735fc4408acb09da21c40588885140621f46bf888109a628e440080b31822296c6bcc24901122bbc1454c118162178a3bcc0b1110a062c501887d09da21c414e8d7918221de44068d811473134c35f8a389af302c40c580931b093046442829d1821296e1db83d1093221a214ec299053a0a8442e885114b62202608c0b10316280c43e85cf09da21c463d8d8310ca131c6bf88811af21afc51c8803100228b40598c111b0b21a41e885e2982313b443884c71076014440d8c6b1a4e153438e8c11143205b40084d838162280c43e84ed10e235fc44084d309da21c435f8a3910062a5c2d480ad013a35341c68d37091135fe0588d7e9b0322046bfc61d0bb935e60588a0310fa13b443884d30d7e16ca69dc0890126284c43447d98c0a050411384510b121f643fc83ca99a70da40dc4c19938a1c1c00d4b378312059a59ac0b116d51c3627688710d061a0425684b90e192c9e1588c7496431c8c4d24ad180be016c0eb815703a92b2e5658ad09633019412a807f10a52b8602e805b00622c8256ec61510a12b5e41d805110362ae610f8d3a954320040598803145a017402d84b3166e11e424c8065011203423e8c35f02be0bfa2a7c1970fa2153a54cc43518311dce0bf826889db22143b980450086011c276486d90560dba417c22706e91e9e038884e8ee714b4436470d85362a84159877310d116d6300839d160d02c605885a710f116ce2fd8aac8b5705a455640b18b561c3405845ab8b6a02b433b80450086011c01a840b166902c62da88750f4e22042f480b110ca16ac43484b30d02200c54b8ad7008e173c1ed85b5016200d41d9806100b60ffc2d585b510ea1e9c44085e90162219443484b315721a022cfc09d10f9070e14581c3050902c62d980350b6a02c41d7806100b6167c434882f080a0f4443c8ae11321) (ReplayFast.packedGroup 6 0x190c43a427d80f221d413e88810c221ba213ec5e509da21c435f84cf103209f22cfc4cf0d01096e0b483010162011402180330062011c33e825b18520cac5bf8b6b10a909f63fb84ed10e21afc22885e50cc62b5403c887510ba089c13e8850866b011c0228043185213b443884c5100628b43fb807910ea02c45668b77109e0e342cf887d110a1bfc42e833500f221d427688710162214430482270796218432988790c262fe2337c6130dd1167e4018a2d09da21c45bb838d092611bc33f807910ea02c432185c50c1e189443c84ff154113d64048a61100628b42768871098a014440d8609044e2db41e581bf0826306219ac33509c305e42e4433580f221d413ec6150dd109e6366831115a50966038829304a9082603c887500be016c0bc816103a106ce03f819585a2099a0c6c07910ea1854058804708ce0f544cf40ad8da613d203cc88500f21b1c4428079031a213c0ca80ad165e1df412c8864815b01e444281950fc221a43a98879031a213c02e805b008602b40d988510bda13845e8827c815b01e444281950fc202b4058867d09da010c02383350de506ce03c8b570d4a063442782dd0f4102b63a3888500f22d5c36386a9015a2b6c42e40ad80f22d5c44286c70d5200cc0188363013b092c1954079910a02b444081b300f21b3442e86bd0e1a200c54b86c910fa0634427805d00b6082404e80d88413011c0228043041209e442a80b10d2219f469a86f28413221413c8855015a22040d980790d9a217435e870d100202cc4018a2d152e1b2443e818d109e02c40228043008e112c120867d0412099c032807f10ca11ec1c6839d10c22f4c23588690b3e02746be459f80c2016c04480c1163a1262104c66f110a09e442a80b1048219f40c6884f1102112c05681b300f21b3442e86bd0e1a200405986c90b5213b4030805d00b601140218047006a098406780d901120284434849917a60edc234820909fe055c1d98401182218e213cc0ad0b3e0cb442c827910a60c5c6b782430e0705641314279910a01e4366885d04f2214444081b30d7a3444386459f84f2214444280790d9a2174440829b015a06cc35e870d100226e44018a83031a213c02e805b008a010c023859f185205bc1398b4304ad167e44280790d9a2174440829b03661af4386880d0df61b2443e827910a2089c1b7830106e613b443880ad10121fe44018a2d031a213c225881100ca01fc4328b6d0afe11e213cc88500f21b3442e82790316220414d80ad03661af438688011372200c54b86c910fa0634427805d00b609d4044809d01ad111e18b86ac84f3016c02f80ad039a05a444280790d9a217444081b30d7a2bec38640ad90b222040d9888500f21b3442e86bd0e1a200c54b818d109e01140218047015a215415d82c518522ba442840ad910a01e436485a9015a00cc01a827910a60c5c278427984da22040d9888500f21b3442e86bd0e1a1b2443e85a9049a0b8413c88650b3e1c0c43084470c421ba2223c06100b600d422347039a1e22022cfc88500f21b3442e888103661af43868803152e1b242cf4279910a01e4366826d051a22040d9885d0d7a1c344018a83152e1b2443e85a9015a0634427866f06022c6404e805d00b6010c245827901a119be44280790d9216a40568033006a13c632886ac83672b944404079910201e42f285fb0365112e2768871095a131425c87b510ca21a403f8c60868711ac50e427988ce02a20cac5a9015a00cc0ca4209848226620ddc2d109e601fc40340798b5202b4440803300f2065601a876280f313b4438807910f2221456f861910c2133c30d88510b5202b40ca8803152e16b456485af071a0824432419589da21c40ca875110ba1b0c1588688832b0114021804718521fc43434079910a16a405684ed10e202c40228043008e173c03c84ad098a12e4267886510d2218423383430d5219f424587e906020914032877118521fc412a40798b9e0634427806100b609e44018809152e27740dd88610b5a16bc1c6807907fe101c1db81950c66175c4288a81031e214c42a80a11af906ee13c8803152e16a405685ad15920e344328d37037509e644284ed10e21a1c34087e50d8621720d9c27910f9063633781b313a220240c6887909da21c4225888109a617a43818686889713c444285a9015a19bc0d987e90ee2063443c84ed10e20114021804708961a94354885d06021ddc362887d0ed230a4129879100f221443188b788ed319bc2d480ad0ef113c644285a9015a19bc0d989d110121fa437d818d10f213b443884f111021a9435483010eee112c42e814110560dc2225c66f0b5202b4225466f83662744404818d110a16a427688710d7a1b2436389791102134c34044f189a60372101c37106ea080c0a2429d867a1aca0d9c1b3053a21f40c688790b5201140218047015a0d0c43085eb0b5a0e3469a81ba868721e41a1807909e222042f485ae86870d0c442887900c2016c5bc840716ca22041c6878f0b590d0e2d480ad00c2016c02385e50b5e16b403c838d0cde0ffa0d9c5a9015a13b44388865098e0a7443e88850d92063443c834311021c0c2f4868710162a4440489dd1606018402d87a310c216bc2d68079071a0e5c20383ff0c660edc42885d715021e4c0d9885315e202ec3a887688f47219414e887d0686)) (q (ReplayFast.packedGroup 6 0x148429182c90b8e1a4443e82e3049e0cd42bd857f18d6022406782e103a2062c6a483690cc617bc3bc4335828e13b44388b7d15ae0dd2171c047008a010c0568c29028e0a3c27688710d861a1440089b919da200c5418bfd10161f6c05988090ff220ec02f805b00a2206c129830309ea2fc442881d103163524197836716fa2692164c047008a010c0568c2900f221d40b485c315fe094a13bc047008a010c0568c2910aa051c1478027110213b443886c3014e12b43428801137200a4430825f10ca0824273886919da200c5418bfd101a1bec0598a8700f221d4058883b00c2016c028881b0b92171420081690d220edc129833510fa1254181852317e2152c2bd8ad7134a0cbc1b9425f828e011c0228043015a30a442a828f004e220427688710d86029c256868510062a0c014886100f221d405883a9160a17240b48d37188a095a104c147015a009c4278047008a010c6148855051e220427688710d86029c256868510062a0c03c8875016201c456781690b920e3468d40a789da21c40a3802711021b0c0238045008602b46148855051e00a4430807910ea018402d8407080a1e6c1c68865098a1a144018a2d04120f44434825f014e2d82104c02700f221d401488610f36018402d8407071a0b240a38047015a10141b1805d00620f6c13b82e3163e02c424f82090cf90b260a38047008a010c0568c2910aa0a3c44084ed10e21b0c43284c50d0a200c1b182e11a362b843d3402780f221d45a5887d0dd211f4427807910ea00a443084fd0162215416481690b8e051c022804306c6009c363869f06be21645d085dc88fb02c403c887510aa0b240b485c9071a11f40238045008602b4614802910c22d6c4328147051e13b44388071028216342728869012611ec05a871f0f6d1636055807910ea051c056836316d2338a164c47d09da21c40a3807910ea011c0228043015a30a4014886116b6219414780b117a60b24427807102822b3c3b78859152202d4049886909b7092c5c942c980f221d401482c910c111f6276887100f221d4014886116b62194263884f05932da460142c38052218403c887505921f0213ec3110d5109e61c685cc84ef01e443a802910c218b45684147828e216212dca87015a148419a858c828f217413c8884815b02b413e8881028e214438682b110b9051e056828d0052218403c887500be016c0c2862d03ad02b612d885d028e0b0c4428881015a096c42e802910c213b4030805f00ba016c13b84070ea20c8458286cd0a060b341c3427784b6217413b8751071a1dda225c06504c902b612280ac84b7112c12d886488970b0c03c88750162112c0bf85c8889713b4438827d11021b0c13b8685100628b403c8875071a11ec122806502fe2bda161c07910ea00a40c6886084fb2d5c3c0888484ef00a4430807910ea13b4438827711022d6c43284af098e21a442782d5173509de276887109a6112c427425b80f221d40148861075202c412d87470b95096e03c8875005221841d480b10d2221f40bf866f0b91063631286130dd502b605880450086011c5c98bd2813b05fc5ba4035851e094a014c0290d2202b442e827d071a01e443a84ed10e22d2c44084cf0d8622143808b3b0a422c145a78864805300a44424033849619f2014c87d006600d44408607005100d65ab8740805321f4374827d07ba00d41d6887d006601e443a80290d5a13b443884cf08a202b40228043008e096c434809d0c2a063442882771851096e03c887509da21c442e86c501621a04233880904b61fe42e38b6d15b900ce2768871015a217443e86c508a209f41c6807910ea02c42de80331102133c30387a10d0102761ee804707aa02720c6c60709da21c426783dd01621bfc55b818d10a10276058878e80672da45ab803300f221d413e85bd015a02c401886930d520b0c23e867d156e0272161c27d07ba00d41d6415b8dba1a92056c8850f4601e443a86d314b22144161885516ae09f41ee8035075a02b442787e502c2056c3ec84ed10e2134413e803507ba0eb403c88750162011c26d85c710d20f5434885df10fa21e4228818f0eb91f9613e803507ba0eb43d186d301621f94349847d0cf91f963d1827d00f221d45ab87d98b7a28523dac4670cf91e8e440888500f221d42768871099e09f41c680b116761f943bb8a150d2216f443e84510d7e1a243d0c809102e0f941db878f8ca61de62ed88788eef13b443885210b1a2c146998865100628b45bb4029960a2194014852104fa0e34276887113d22d545a8887c8ed32884344427d816201e443a827d0b8a1a44375827d016201e45fc88748ec7055c2ee475387aa055c2ef427d84fa220403c88750c2221e431189908e8f01e40bf88748dff13b443886bf0e8d09f62f2827d0dfe01e443a861510a2183c43e84ed10e21afc43484b704ee214c3a3c74710321fda3a3c4ed10e211445b6885d0e1b22143a886cd1ae909de27688710d7e114425b8be310121fe44428b6d04ed1bfe43c899104fa21a443c83bf09da21c425b85e500f221d431386ff10aa214414f86871012277458746ff8d22221437f86c90e021cec0148abf0d691bfe03c88750d2202c40bf85ca8de7090405082bb050d09f613e887d0d2201e443a80b1008a010c02385cb02b61bcc2358bd28de702c433e469180f2) (ReplayFast.packedGroup 6 0x111c132807b0fe10c7e0d18286863b0c7c18e803c8efb1b0c159875b828233aa31dc75b0efa13f431d4a45948a223c14d888a948b0acc15088dc947f168464385989473206450e86a70d4a150c4274a3395ce30e2512c6c5044e3152511c17704c5287e35486a5143b19244274a0388ce11a449f417b8cf605ec193826893ff178c2ee861307a926760d4819b0c7d1206240832706522672240c67b04d2271c24089f990761ab24e5c2fd024e039a4e3c67b010209a2187c30f061a00f24dfc613008511fe33b85cb075611fc4dec6ad13770c6c18c803c935b1aa4352831b1075267633b803d10762f0a4ccc3190e19264636488588abb098c2ae826890bb1b7c42e48858cee1aec440c4410bc521f64698937117222740dd892690f3079c678487581ce00f409388718632076c17b4027804e3572434c0271ac121960138d6490c3009c6b4485d804e356242cc0271aa921560138d6690a7009c4fc4851804e3262427c027193920ee0138a5c86b7009c1ad482b804e305240dc027170d0c8e0138322864b009c1924645804e191229fc0270a7d02be01380ae9033009c54e4811804e299a3f8c02715291f960138a548fb3009c5274785804e1e123e0c027147d1ebe0138a508f4f009c4e347a3804e26b2010c0270041008e0138022807b009c01e47a185fa0bdc0938d2a8f3f17dc0c789bb0d051e6e2f48b848f1f0f3c2f045338bd216b2297c0270a6614bc01e478988ce137424647818cf626623bdc4b30d011de61628bde8eef0a9463c476f804e3274353875d83f209a23a3c02713951cbe03c89c48e1b009c53246ff804e061464785c9084a359218ac02706291bb60fd81f904d51bae25184ab09ce028a374c1010b7103ce148818f0bda05bc2d887df0fd227fc4dc875f0ee2175c1388275181606e412982570866045c0f2836501e61c643bd453d8916123c27583ae8a73009c29c853d00791a4625b8ac28cdf17ec54d4605804e0ea460e85c50b921fcc21381f90079179e0c785f90bad16e609280e48b6b184c2ee458d81c20bf227bc3cd094513d615088c089db2b641058718893f1e7c343447d833a074a238c4b11565106647f816f11510f6e49383d78bfa0e742618b5286d317ac2f3892886cf235432988d2866b106420542e9898e32ca171c19f05050b2603882a51a190b0e14784af012601c40a089cf160202d2154ca4b139d09fe1ed82778806101420e83b284db05bc519425f803e075a0dec2a90379063625f818c84b70a4c4e74209804e03f401e41d1854632220dec605148900260048d24836f00244df418d852e06f20bac013193d051e26485b482870aac65f40b1852613da056c0550285029e4198bec80f30a8c5b9406189862f9202fc5ed0f2501760098c7c80b7169c5e0405189ae318a027c2471909011e21e83d6808b16e45f94043944a00c6013804e80532a8c013c07910ea00a4430818d028e011c0228043015a30a40138031054e0a9444082c3109d00c6442803111021b1c2768871028e01e443a803111022d2c43e86c5008e011402180ad185200a44308b5b10ca009c161884f00e22d5c02886950d520b1c180885104a2089c54181748063009c058803110ca34dc5b588588063018402f803114fe21f2018c4ed10e213140a386c3008e011402180ad185201445c0805b0cfe009c0a38363015a01e443a80b100620c0442c82470cfa01740bc815902ae02ac5c182e91726351202ec02710b2091c180805b016200c40ac805d17062e4c434405d808e011402180ad185213b44388147045220243fc8303060a016c361805100f221d40bc81b680b713b443881470d86011c0228043015a30a433f8051004e0d8c03c88750162017c02d85c7014e0174348880904b621f412488590ff22ff41298acf06020c0c35486e7190a057c0e881b789ea2142028c169014e01420bac7890f5d029e0238045008602b4614807910ea00a443080b10b920ea44328027071a13b4438876f150628ec401805d11020b0c42784c70fd5017603c88750052218405885c9075221942768871028e171c348887d0d8a13143424051804e01e443a802910c202c40b485c9075221942e3869110fa0e340a38047008a010c0568c2917fa014402e888080a3011c0228043015a30a40a38bfd09da21c436281691076014440d82c304fe213c42884c7028201c45b982271a361cd43c487f5016a02ec62a8117036e2db432b8bc680bb01e443a802910c202c40b485c9075221942768871028e171c348887d0d8a0e342628685100628b423a8047008a010c0568c2900f221d40148861016205a42e483a910ca13b443881470b8e1a4443e86c5098a1a144018a2d004e09241c68bd3172621a423d824f016201e443a81690b92011c0228043015a30a40148861075221942768871028e171c348887d0d8a13143428c6d0a46200440686fb0166009c028881b00ba2bcc1ba8711044e05d202ec047008a010c0568c2900d609b40a384ed10e220ec40d81390af6125423883b70e5e287c37683c310f1009e0a38363008e011402180ad185200a4430807910ea13b443880b100be017402d8855051e009c44086c3014e12b4342880310122004405880d145a2a0c3fc89b901661f6c37d825f10ca2ff410480ab09ce21a46768277071a0fb423d8b7700ca))) (q (q (ReplayFast.packedGroup 6 0x1341ab42678482099a5e0c41911852eee478829511b12e6e1f783d4971723fc4828d4d12052e0e1688264931b130c4a0497b92f623bc147891892f725ec4c64b698ef6132448f4a278482289a5b0c97312c21afc4ba4b57929625d458789e30ef52c3e4b489730dde25d251fc97516d223621dac3f5083a0ed21acc3ef0761056e0ad8359161e2ba20adc15b06b22e0c0188a3f0b4a17045de8ae916ae2d825c3c97112db194c4b6449d893a0f525c1c12f024e2a9a5bbc22712252da64b4897311e20a546a64a3f80920d642348ae901ca2d6c01c8b55075d0d660ad8359147e16942e08b690062038c0978bbd0a352da6125821516cb07740b34b43869e2c661a88030947f0d64125815b071a0ecc55483b1007200ec20e83f707f22c6409780310052077451f8635088e2d0c59b4a3f825e00c41a4834f06720774014824b088e021c5a181670312071c3198b690aea02a406a8a3f0d7a2d925b9ca450d052da623585530a3a1b9c17686aa96cb1fac4ba4b438cee2d0a3f5c969123625cc478829b1a991b9645f8b2712350d661ac86770b6e0ecc554803917ee145a1acc15b06b217045de86e48eeb25dc3ba8a2d15062d9449d87eb11412d965e5825512022d9403888e10f3e22ba5b2c8870f3e222a372cb610dca04bc01880290426059c33d8b570a3929b65e486828dcb146c06f80310052084c0b3867b0a2d0d660ad8b6907de0fdc1d98aa916ca00e45b0803b0062039428d8b730a3a11ac02d857516ee18d40c486e506b21b6c5364b778d5a1a9436f86e30c7205dc5bd4aed95da24f25b9c0e50a361abc3524b6987620eb42d285c10072105c5b0cb6116cb04bc093851a96c300c401480e50426147433d816696bb0d541a9803096b703f407249818b4a06b225bc9811256252425b895e835b092433e415b82b606b40258ca516b303945abc0ff0d592d561fb848a86ef178c0b0c1610cf9056e0d6837702b610241d686130c4a2c02584cd1f0d01035e06a80d70206021a580c90306c3194c480435d927223543f5889e83bf11ac251415b835a01340258b0106ba056c0d6837700960134580836106ba17042d28b0903be0e9c5a8c7c10d592c7618e899d856e098a0efc249075a26740b3803b03bd2c2602581ad009a2c043d7835c960306b4025856b0eb6039401c83ad07de0fd42214377835a01340258aa9076600e4072875b06ba1ab41bb86a48eb715ac28d427b859a353a0d6cb51163a06b43178623076106b658e824b009a012c19681ad0b4a18942e08627075a00e45808b090aca155422387af0d5a1a94043835f06020bac35e8167050209ec2cb875a966b2f2c344475b92ee25d448d896111462f2c3ad4b09963a06b43128b08960318942b58b08835b2c741c685e507662aa41d8803b083a18643198b430cee11ac5808b350aaa06b42238188835b0134356897704960bac0b381ad066e08dc33884470d7a2c8659088d8960315ac5804b43961e1472590c975117e25a40b78b06963b2d4458e8b211686184464d4b5392d60efc4944b43963a2c8419683b10c6a2e9c22386ad0d4a0c0435e8973117e25a446c81d112352c765908b4316392c2658484db8b4a136a5a8cb0f19492d2e4b08c2712e92d0e2aa8b3b8d5a1a9418886e6966b2aa45804b2f84c609a41688084965b25244a186ef128d2c862b58b1c963f2c7c5908893097624ca590c4af096a226258fc941125e131c44a4b1d963210244de4b198a362c3e17686ac961b169c234867c961317042d2824b075a105c20e851b08860bd41ec8b058bb2059a3bac77510061a0447788a104b6252257dcafb11ad2c0628b846907660ec420e83ef08852bee46088d511a225ec6a643f387e610741d6458d862a163257bc21506bd2bc609280a895df03645dd8024955f18945574831898a20c2576c4c5096625842a9894a940f0614165826a8f0b1b8c63287848beb0ab42fa86868f4b157c2ad80308867090c3d243c7831e10cc40089b91ada09d4138820b078e045c5034ae988d232945de851c95cb09141344ae1891e122403284ad1762095256fc53108d220ac352883b01fe041c652851d177a123a56ec17708f92b6e211831c95af168c30a817913c92b5630382b1044e1da2569ca0309ba35da568c18104d52b363b081928f1301fc3c447698d82133c3b483ca9597168c30a85dc8ae31b041588be08adf15c42b74ac78b4e178a4dfc6c9147115be2b780308c0b168c4df44a18b46184c30241ab849206ac14584a100b52afe182837489ef136427b4ab38eca080a551c19f05152a860cf8288953b123c0608488953716442c784888f1f18843c74a958ac23332549c6a5143a31ba523c5a7148d088643c8221037d01a60348008951f246c3608972950b090415c831e94bb1c64382c705003908ee269860914ba28920f8c9e3168d07560ea81d303e208ea53fc24105720b8a53ec03d0756122253cc2b5002e1a2454980b6887310e41ea4a7182fe099a533c1ab06a60a0a532c3cd0951297654286888b2f009406a80cf0b2e13fa52dc34d0d7529666538093159e02c42928523059205c466d4a55884e1b7452a838306fe041416d803d03de0bec5c8811f0a5a039a52ac42703ea00f4080824b05f1294616c837f070208cc082803c85830b045384a4f896633843bd4a4b862e) (ReplayFast.packedGroup 6 0x11a40ca8a63071a179400b83b10d4a1af409187010c6621744bb8b208247062400b8639032a11a41ac8aa9076a056c1ec8b3b19d608f4091803102b207140e0821687b319ec00b81950d5a11a4554815b0eb506262348017076600ec1ac8aa9076a0ec40ca8a630c3218840c486ad07b22cec6758ca50aaa2c121ecc469076600ec53183b10c420624554819502b62dda00bcb9b032a170400b83f708d20fcc5e8846b09fe11ac1ec8b34802f2e6c00b4b058cf619dc28d844305e22c125bbc67b0cee2ddc6398ba1110a2d925cdc1950d5a11a430983ad083a2f4430785c10cf619dc0ad8c73167633ac5cd85550a360bc40b385d9047931ce33d875a802f11a463983ad083a11ac1ec8bd10b82065400b8b3590ba33ac31f823d024719ec33b8d10802f11ac2348977032a1ab418886a50d7a298c63983ad0072021c20e8bd10b820e342f28ce30e02189c0128cf10246005c06880891a06200459a89749a07152405984971295330e66188e299e300942358469010e0f6433d86770a36110c0718cf102aa02a4068846b08d2005e4bb801699c711a45e881950d5a19ec0ad8b3b0eb71d6c6714c73832a2e7e1d389bc94c706540ad824314c6340c21184870a5e0c545cf8b548617090c185827a94c706540ad8d0314be31cc5314d1b84d203341314d11806206645b24d03888e0652678c031034a2d92675c0e30ab2146a3adc2f103ba1aec3ad8ce099c70bfc28886ba973711ac5cd8ca496cb2d940184ce18ada00c2585c243061632045854c738b82090c1d3831516aa0bdc59881db0411311641e885711fe22a448080f311b506560ca8906984f11a463c8ae9177a302e0258b5a832b0654363881b0d4a1a9c2118a5f0f4e07dc2db8c3a97b7194c4814a0182de12bc500498d97b6247c4c6892e838709a413182d50109065648381c3032a14c453186250c5a14b4290838d0bca30646138c0b120a14c42908be591ee300c47c4bb991621dec4574195832a241a260c46b0aa6145a141c283017e0a2a25ec4bd18e6130448f4a1b94362fd2117c12d024a146a07dc0fb01c907f611781fc96f72364153891a96af090415c8262832b056c356819516ee34b44cac5190a3a15ac5de419583861a9435e8d290e021ab460c85c102b60e342f2867b08d211ac4bb8be50d7615242b58b9b194a31141d6863f16f62d5c5c38995100202cc6378b0900ca06545dc4cbf928a2b8c44e4c458bca0fdc1fc862d074e213c4828977166a20040598c4501520b8406b8bb8988b3114044849711f1311665f8030896b31144a4893b096a2282622cc45125e1304449482f922a20bc45c4cdb91da194c4754c4d91be239c47184511899033e17080ce9987237c56188ea989b237c62688ea997f19ec659c1a5051531be49b892f12661a4448e4c6397aa21ba5a7cb0901ea2d3a0e1c1c3120e2f960ad8b778ada1aea253cb77116d070e253846915522f941d9803901ca146c64f81c296af0ae463741c3894e11a45f2846b18c60e342f281c316ae24f20e1c4a708d22aa45f283b30072039428d854907620fe41fb86ad0d4a1af41ac846b0cf6318c0ad838d0ad628540aa8b7b194a24140e1808504ba31bc6bd41c38c7225dc2f286811006200454b80b3165a125c04480d103862ee2652c05b0061129e5f284a700962ef4617436d86da1a0a5dccbb911b5327e2ab890696b302c445048959a9a24d2253cbe5094e1ab46968ae8894f22545f28c63071a17941d983b115520d6449e803907ee14742dc84a716af1a9435e8b56912b2f9444a856b177a2d6428e4c9d852a0ab44454c998332059a644c031033e0a0c14582c50149321e0d085e2990b06041314c7d92f62bea63cc51714221472631cc63120d31be14181a5006131965748c3d142304a45ad48958a2e284455444bd912a12f44484c6397ca1c02508c517142231860258bbc97db2aec484423d8aaa110a0adc15b084608f45f685b70b8214c461d4be5884614c41d94be397c616b45f2423d82b614c411e41df8ace077a5aac24316a908f60ad85e514be298c3098625047a14b452f838d18c214844ba89e7127a13145a747758f4e0c64415423d82b6297c53186250c5a17043ba834f067a08f43d3831903b607f2613c567184d318635e87d910a51e7e14f879e984f298c69f83ef03bd2d7636e87d890a725844b986c512351dd60ad8531184e056c5f685c10b6e108c2f28a631a7e30ec1fc86130c5a1894483812f0a420e342b385570d5e15ac60c882b10a6302c180832d16ba02a417088c301ae1dd2084c109021609a262ac2b904cd309e0ad853117da17042db815b0bca298c69f83ef0c2618b43128c27120d2c761208b1c988b13342598894984f108c61d852103be14b460c8c0b12ee0e344828b4f1791306636687d898230aec1314c0b92ee0e3435e88531822302c60ac95f12e21b1448c4c0b9796302a608c93912661b144854c0b893e11d211dc2b30475300e2598b4e97f30aec1334bf7863a09925f6c15b0a62297c0ad4be5926a2d3c4b34be38fce274451d88090d0211d449d4b55862a09a2508c4690a2e14646288b5b16a917d64ba8bbb0d05005e4ba892d117e23644b7894b11460efc2fa801714212f4e25e84b312392f4620b83ac979324dc3298938977323e45dc888c978f245432989169787)) (q (ReplayFast.packedGroup 6 0x7ac234853107760c041da86bd0cca005c06d88d916f62b8206dc1eb0a620eec1da8665002e337436f866908d2036c31980f904c208bc03f825d0aca15a401181cd033200c21dac53107d107ae06d8633125a03e4314896912de25d42f2893d03d625841fb8d0f164907ae57685491526154c5bd8ce71295036e3d789070c5225d407c83b5117e0fdc4b480db0286236206dc31701b607aa1dac8bf12d225bc2f28a9311b20aac1da86df0a5a12b45768c3d103202be05786a4876b1a1c68a880281f31ebc07c420789e635da07cc907076a18a44b7831913761e9c32483f9040e03e21fcc3b506360c643d389bb0c92005c18b862908d22a9c1fa851706b60bc417680e30c7a102433483f9006103e64ba831716f6246c07c885d12c10ed61da890687770eec35443b5876a0fdc4b0891b12ea25bc31480db03d62dec07c88190777199435640f991b217944b489750d06200c54b8b851506213441c8883127a2c0c26280f90a4a2b642c38633125a0e74584806b0776270a2c3c8d912d222fc590816f198103e64ba84c50bca1a0c4018a9712d22c0c46c8a83145a213441c88831a02306c07c43b58dbe1fb20f5c4470cca216206dc91b0c5225a44ba884d1072220c2f285210a6214d43d385370a5a24f44b083f7164a13144018a9715062c0c06d88d916f6301468080f9925a18cc45f8b2102de0e5c53189c081b7179449e8975164a200c51684c50486036c17e81eb13ae2d5206dc96f0c5225a449e81e112ea13142f28b25100628b454b8b03049a2d9412180db01f218f40c08b2e81f309342f28b25101a1bec40587db03c2213441c88830cbe0f7431988bf0562197432d8587027e03e41b88065065a0ed22c3cad9138a2bbc38c87a90236161a5b2c8391106331c37a418984960622514c5b1145200d2109c21305f128de51b8a8090cf14c440c83e98d4a1fc405780ff15d2337202cc4690911014e02c805310ce0efc1f443bb87760e2a189c3130302090c1314b5980320faa2c6c2430b1a00f2216c581138a10b43d4858695f300bc4e287ab134a114c57c4587934a114c09c8586966b230c0a188a880ab015402b8372960b213c356486f98c6218c262886e87df11a427583ee95df271437a8bff13492a4e29686df1525298e039830504a1297e36f86aa940333742798bd893e30ac415988868c53326c3218629120d266e47688a70ae223723bac4f30ee9265625689770f9e1dd6234899a8eb7232414a88e08a1f11a4040850e8e8316f400b430d861a07bc17b46678eea1a92315c3190f4d18a64b78c970b4a21743d783f7002e17942e581690b6e056446c897502fa055c3d386a50d5a199c334830106362dfc01e88f10852102410b85c186960d24018421784960bfc10b80e3006116de22381870f4d143e297848e87eb11a4297848f1a6212221f7c52b091108be244848f00fe14120cac629098a08ba0adc7e30fad005e3ad815b14be005a0adc15b0329033e01280ce83db213c68d41d98cf614340f6415b932a17042db875b002e108c61d89f10b821d6c3a080170846056c3d385370a5a0c6441586e703b20eb41f783f51402110c287862a940300c4071862a93e31d6c00b84230c4a0eb21dacb55048607ac1da499582b61d0435d498b917624e44b2895d14022352191c6dd0645225635f891690e30c644f8475b8a62005a3a0c0170a16056c0ca87a70c57092c0f6430f9272251c47680b1113d076618781d9007918a648e84cf126512d6547897487ef25d44b086c312350f66464816f115d0ed618a82f683fb0c340ecc1d903f90ece5b48680845f1324491412393160a6c14f88aa802f005c0ca86ad02460c641ac41238d5a048c00b819517f6147417786a50d8e1b640e5c9ed1935048e10381cb045e0ecc0918017032a298c0ad85e5076a2fec28e8c2f07b218cc1d886ad0fca2144178885d0cd20fe4018856512ea2dec1fb43f98332085a1fbc683100202cc4968961099e25bc2a48ac312950f660ca8017076a2fec28e80e1045e0ecc0918a630bca18f4356838d063200f41d2897515da2c821dac1950496005c0ad83b486bb058c14141cb840e1ab40ca801702b6298c117812307660f645fd851d01c218dc6178319007a0e9418882f106020fe41fb863904960e3459d80870a9217942aa8553006232240cc8af1042e072c06b84b502a20d721ecc24b076b21c41ac43b38e02065400b899501c2038c1258123045e298c0ad838d0bca18e431b83f707f20fbc0ef86bb0a9215ac2ab803103ba0bdc180831919ae00f40aa83a5010e25dc644820706bb2bc457d8c7d01a20d7449d88ef16b225221aec683100628b41ae889518da353444d43598a2e146420b80e1007908f607182fe845f005c0ca81c58b4e00ca0c6c24b0b4e2d940d380308313076c0b34123832a005c2db8032802f062423483b314c6005c1d8863507f20fdc01c8aa9024611ac33d819502b60e340c68ba70d4a1a3436d823d045e071211ec08702aa036405281c5850a25bc0e0c883109a25a445f88d901e623c20c6c741002d062633b801708d2170461d803908d6048c3148bd10c5619ec0ca8a6302b62e9c35286c70d161a3436d8087004a063411780d7031106360aa8aef014a0626142896f117e24b44a588f11236063445141238c2218741d8401788d6) (ReplayFast.packedGroup 6 0x195c32a87df0fce089435989b9141a029c1a68ced189911c63638c730d3623ac44e82c308e202c2187c6c50d8e0c3c4938ca3141d0c3e2578c730d3623ac44e858307090b26363896b0592148435483010b0e0c3c45d82a30f21161e6518afc861f31cc34d88ed113e0c3c2c1c2c308e3152468942c9895e11c416488bb15021f7c3f387e9016628ec3b887250bda22ec43d8849106a12bc4c5839f1412197439789a50f5204e42a684530b050b266718bd518e61a6c3db88ed113e1c7c04982c886d312bc36387e30f621cdc3b58a6b06d2194c43b8c67168e22e449382a50d3622721b4c4af0f621c94535876b0e6e1f8c4b5887b150222ec5ea85210d520c042c385eb06d20a945494587950222ec43d88490b5a161c1ce8777152624a25eacc9319c62a4e34d889e8c571a9431586a694ff13f431a8d00945f19fc34c8a1d8db22a4c42c46b9993e28ba34cc69912090ed636486b90f4e287438042cf96ba0ed4167469992022f544618ce717b50a261a98a7e814b18d463982c70d321abc01884fd033e02941444bd597aa2412550c2c515412f565ea8c9f182d2dc63398b710cd9305e5ea8c17120e1b4c2b6856b1aa200c2656cc93114531164518ae311e1305e6228b0095fb25941b4896512520e7457e84b0816302c460b8ca698e718d46b84c4597aa23e447b88fd11e60fcc48388ff0ad615b40188d05065a0d4c46d82c3111a2de461388f5073a31121f9c6d90c460fcc3494c278db218c46884b798c5e13f45bc4c0f884211925eaca2f12091c960398724852712bc1494af989663192537cc2714dd29e62988a7884771afc11d41ab86a606aa52ac4d514a91a8e3518ba694ef1b7c35c853f143d1e16371878514ee1f0234dc63509fa1a6a276cab109d90a961528c0e95df01545774a5997aa2be2149c29314b131960058cac90eb1b146954787851e1e1a3f5ca8f0fd503a643a80e88fa7130c3e94a018a62280253ccc6500b11df625c877c86ef169c1bb4a558c1a29e23b4c6070ed1292e1218a4a8d471a8c52a476f80761dba613cc7314e12da62438c2693ef132c4fb42c9898e0b223a4c2a70e9107ae23381ea896312c456145b58b4616d2569c49315a5289e2d28cc092f7155c66640598a62016244acb69112912f6126897a856f0adc513449d8cfe12f208fc441093903ee08f80fa804f07ec013425f85ae097a695c1e315e634a62be8662997f01cc2928cd093c3153409c85848f372f343cd8a0915b2197438c46ed8cee2792195ccbf11d503fe34b86ad01fe0caa34bc41b0ca119d649e897312d2252c4b789610d2e24b22fcc6ed12d10fce36c882b0c861a943d381f703e627841f986748be707cc3364387870e23522f8c5f30bf217c445d45f3925217cc4564d258836171268fc18516ad21560bf88548dff091437f42a980e20a4c154469b85ba1a6a68ac17f13c9344616e86949a1f2e6c35d4d0381fa0212680c2dd0d3128be4da89068d2f0efc2288a2e870f231436288ce82a71a5c1c384fd02a5005e48389b5002d33c629a87a7109e07e43534a7190562904427409d8e820af4120817f013a29c46af8cb180f620ea376c8d9125a22fc0de88a28c7723644968cb1117d0ed636e83b515790b3e67383230dba0b3c6008abd0f4e18ec04286ec946728cc5b64ce78db21ae43d38a1e943b287435447878f0e3522671c94712722594238892899af0e74496426782d201941334ab5873a0994131806502d22ad2663c1410175127e259849f19a10d6e234853106b52da636086c312b9225644a89109483193429a86a4802f005c5208b688dd3145c374851e8cd301cc3344345868a0d1c0184cc18c9e05f42e54c738f4e1a740c385ca98c723f447b88c311e60b244464a6f99ba143c41d8a6f0d5930ee41d86ad0b9607dc1954c2f8a6219c25ffc8ff0b66240a5fbc9450ca6251a5f2c8fd11e6236c47c8a6311192f0e5c486ac9737012c5e14b7786aa1aea5b4c3bb160128065008058966b10542d641df879a077a333c2cb17ed08ce119837c88c3190c364866687770eec3128017166a15ac2ab86430d921c0439d87a70a6a07cc2304b65954e33740938b5a8777005c4eb83ba95b70d3c6824a938f4e192c6ab43bb920a1ebc1dd46b7867a1ada029c87700a6217a1ddc0170776275e4c887a70c960c6439d49c196d22492402c91312b2250c4748a6311350eee00b8a930776155c35843bb802e2a4c4338adb100a18cc59a85490ace17944e083bb13ad270643385210f4e1ae4340880b0fb621bc4018a2d152e23fc411883d11e623f45f288f71152230c6a3839f072e306c4e04805802e2a4c43385e515b61a0440080b3100a2cd42a48b6496d3258c561894287771c0450e83ba96cb240447c8ac311e92cd600b8a930d612c861a986b295b720144bb4a938d92005a531c1411a41275e59a88fe8ce311a428c8b5b091d118623086708a1f00dc28747cb868e15b435b47398e72241a334c06b036d005e4b78017192d18f613e83248c5314c423486a90d4a0c5c4278425083631e466e45878b5e06dc2d640f98d06200c5168a970cde16b40b8839f036e00bc07c8c1a87f313cc24443e9833607321dac2cb06421e9c0c0824504c50a560c0803c83d709143c4820715b609ea0ccc02f01f31f2c29340db852a09ca00bc7af12ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200c54b85ad05911d4e23480328da31d4c36881c50a622e5423485670a2e14643f18b65024e00c43a087908e6f159c39b8d0e8ea714c4368856708d2145c62881c50ace1d4a368c7a90fa21f2c2d187c50f52071438f84690a62306428b87ed0da22ef240dc607124917f62fe89668f8b14c43e587410f521f123f6c4690a3208bc33880df18751f8e2348517009a01245de86708f9714c43e547d18d960d6a3e5c4690f52145c62887c5838a1d4a3dcc6c910cd1ede0d083d50bc1016e2b6805a8f5315b42b5805a8f23169c368478792ce24944ac8ad5116d1dde11385b90fee0f2c4958143118d1dc64b8896511aa050c45d46e992ce249437e89588b731f8c54385af14da05bc46b43578dd2102c19a80390b71047e35886b30ada0d5c10a811e8ed714c43a9cb650d75071623481c4823f047c2f04737875a28d238fc6c70e3d17b64b585ed16da22e238fccf90e3e3384358472f935e1acc2b683568e3f1acc1a7881a8e0b194c48a46d38da61f2a376c8f911ee236c67e888c89a3021c268856d0d730d4435d405b80b600c22fccb47191a2db216ac2d50f89134604384d10ad61b1c59c80308b3b0d3c35d44d1936a021a232c41f08c9021e04e85a7010d05860ac82fc810f0584043859d0a160aa211ec4410bb50586043809d02c2092c4f68b930a2217e4097823d195e1342345c495128d17e601881dd05fe048430e805b87aa016a0b0c087013a22040b0804d009619ec28881a90fa10766468894311d2096c44d415192962364478825b1145036649e8cad1295021e0a88a1d0dda092c33e80870b3a1434154408783b20274125867d1726021c026804b06be06a42ee85e50c3e184430e8025131a0eb42ec80e105da14340aa86a90d161a346a280d900ca24f44968cb712d11766154851a875b10f452342a9849614d43d389bb13b1089648d8be1117d048601485dc810f1bb40ec832d013a092c2e08b93044a187c30e802507aa32942f180e3025604840af82fd127a0c0418d83171376021c29a851b13ea1a2c06882a8844b076404e85dd00520cec0718853013a076412585c1065a062c0ce815f05fa0c0418b89731236236447883ad117d076650e822503b1167636e827c83b302740ec83b188d607120ecc09d0b4e1ae4026804b013a076430e8042875b089c3c341d983b2027435c83ad04960ec43828439087a179c28d859d00962e240aa8ba50e5e187c2ec80250e3e1aa4345868d01b217e2397c5dd033a2e840d48a43060224f448d892d11b223c445f8969073a05bc51447058e0a167618b859c8e3f0c641788b368e0b1ae4025809d148e02a438289b7004a0eb42f18ba113760c6c2048155010e110c21086a50d16034449e892d11b222fc45189f712d11c162ed809c8d731ae4376c5a701391ae604e86b90c3a00cc33d823d8bba069c0af823d00611ae604e80330cf60f54268c5e3194a057c11e43ad89b6027430885a3075a012c02685dd0da2181435c84d08da310f42ed46b98a6a26ec5d044d18a2e055c37643ad813a0eb430885a309a207663d381d9006513462cc80e110762e7c2e243a7874e26ea1d6c09d0c221ae404e86110b4614d43d383ad09a11ae62d1859901c220ec3a985c68b33146c3dc84171a4902762cc809d0aae1b42171c2c705c5166604e85990d7116364a1892512c623a42c688b68b3b090c59882f701c205640e142a9929623c415488d88b33326c42e809c85530aa445144fb89a2171420d803c89a317240fc85c482a31b6c29687ed0c5609f418d89bb084227d42ce859919d613ec0a8409d813a13442b389b48bf325842fc893c844b1b7411244d189a2241a351c5a50065084e10982fc89a3287464d41bd9212223c4558913037a2312263c6d91ae5130e261891d098e2242261c4c309a2224a167c46b0946129402382ce8ceb1014201841d08c917c64ac895d168e248a2f6c5f112d622e430589268bd70b1c5c743358a3e0cd428c42a5898e0a92171c24706920b8a2f3c6ad085226ea191c28f04e50b6e1af82f685b314dc3d3883b0306171a167cc7f0a3d09b623584a3008e145a0a9c0a1103d027633f8699013a16dc4a5809d0f5e0274167809d0cfe1a642db8152844b1a8c13e415393ce24f404e867f0d321b7413e8521044a12bc46c89690cea054c14682d905b622fc13688a282a71b7413e83230f4e07d41888c0106fe0cec0a9429399fa1eec3e18a830e3e0a4a2dbc6d3053908965ae809d844a339c33f8699044a027464d8243062e1b1c35386a9171233c40e1409d8cfe1a6404e82248b1b0efc2f3445d88ba10022c3c243062a2184132818700f600f204ec24314e20c5c2c3809d07e61a7429b85b703850fce223883b0c9a193c070858d14e607741af812f00961ee204ec2bd013a2152112c2250cfe1a641f9858712dd0fce33f8699044a0fcc2c38c96843f0cbc10f837281731c1405c45878d8e160e4158a4113750da655c86fb06e50896112836912dd11c609c858886d3194c517822512e50c3e09f8abe844b28bc11282c992c6194c4b24225945e0d9c33f8699145e2f1c4c18bf717921b1c25783690f161f5c3fb82c90d8a194c11288b90546089c2ff8b6d10da195c32a844f06020c0c18286a9014e14844f042258d8a12bc363830f0a461494238892708a20e745a385fd0cc6) (ReplayFast.packedGroup 6 0x2c04340880b0fb621bc40080b31372200c5418a2d152e07fc1a786711272212441a895d128e245c46a896512d61a2c65f8bcd092e28241538b85085a29640448ad90df2227c38c88bb154233b4476467186ce1a0440587db10de2ea43578bf70b6b16cc3408803152e2ac45c286ef100202cc5168c5f18d619a44c18cbf036e025432a8c08834319c448286710066001c2b381a1034f069c2da41a18342240c2fd88fe8343240c2a4897711861a0440080b30e1618840d085e1076e125447c470b91fe10642d946f982de348c2398b068da31884677467184960d3c2f8c51113d9016e4ac88cf18ce22d2019c03300b62c022abc929159225920adc92b12e2257c4a4891912ce24ec650815b168d08ae354822b0d4900ce1a785110aae00ca2aec7a70a1621c2288c67b0a2227f22abc56700b6001c4bb85490b4a2e1c4bc86811006200454b80b3178e27043958bc91592194c494405b8ad6159c02d451f92b624cc49184b11281143e2f8893289eb143c28f44e18c320eea164cbcb0d0909b630c85e0800f1ee40034217804e1d720b9c62d09c103fe1a98aa281cb327427a8888800f001c07286bd01db2b7c10b40e581ca155c3e840e5800e03fc1d480ed02e603941d284690a62146428b8c6104d903fe0b980ed0ed5039600382c9075205cc07684690a6214643a98517177a03fc025803701c90b2629882c88a1f10f419a44f7824e1aea164c00708d203b416443f988d20b261fc804682e705cc16480070752143c27b453382fe357a27bc5311076111a0b9c2c901da05cc2998007074a0e3438f896712be11a412185310ea6145c103835912322ef44508a5b03ba13dc21e88ef00ca25243e78377047e25e437c87348a6705cc16480ed0e3e001c3ba88a112be090c23485310ea60c5c2238c4319be296c28b89190d2e07bc4a4899500ca23bc14c823f05ee1ccc19689b9139d05ce164800702e60e9418a838d0486093407683dd0e3e11a423785310a321d4c2238517040e0d645c881f9081610f452d81dd0aba25fc27b837700ca06bc3e789790d12200c4058a97152219c4299880482e71c7c07682c90f7a25e4003877508d2090c12683dd08de14c428c8753062e111c6218cdf14b6145c5c88a450d2e07e44ca80650d1207842ae880b035e2a443388805155a05cc3a6870b0da11ef61218b0c87eb172c2f281690f790b2600380ed05920ea429883f4859303b416487c687eb11a428c80e107e91f1e38f8971000e11a429885191402145c5de843d06ee25b2164c53101da1c7c2348517000e146407083f5177a10f41bb897914b60e343a9897d05921a0a357c65312c508fe0a082991a4103b60768007075208fc58082798c26294c0ab85b4847f08fc076426d960a2e2407240ed84da03b438f897108d225b42d3867d04862412136c26d000e0e9438f80ed120a15b42b5827884db14c438f80ed120a1d1c1a7800708d2016466f8a0109e6147443886971a821ab210bc5310c521a94354826d03f61942076c5310ada15ac076803083bb2c14427875c81db07742b6821708d21c7c00387c70c5220cc357820703ba03b42b387dd19ba207c1208cb2906725e4415c5a7156d207e1038a4500ca1f3c344880b15222f923f6c415082216023f1c8d50bf623423e3c1dd0ada1f1c10bc21715d11f1e0038cdd07ea041c5e145ed8c72008420041dd8ada15ac0ee803087eb11a42448d3119b907760ee8007088e1ab44dd831906360e941fa41dd869e17b40ee8d6e8da300743e386530da2251a3e3c8e71116331c46e46d18ca6257444f8a63122d19c64ad887d128a23ac53189148bdb15b42b5800704da09e64dd816484db11a41d2841b14021472023c4690a322f6466e4007800e011c35e835a808f001c3e88047000e1b4438f835b0d922e1a023c531008d07de0c38278808f1ee402340cb8b4a05f42e340478da211a40038517008e1464065826d095613740928c7f0492296c4f58c51185d032e00387530da2032c58041d5907600f435681f70b8d032e003871f096e19c423485190a2e1b4407080e304961ea43e382ed069a19f43568045107608bc66f8059178e18dc4bc897d17b21a040b180cd019620240ea87f90ee2194c2f647c785ee26ec20480308f530bc43d186ac8ea71b341ad4671809a11a40038517177a01242ce86708bdb249c4ad896b12c616cc22887690bda05a45d7472b8d02202440b805310161f6c3fc8803152e20cc4238927128a256c4b5896308a21bf461986630b122cd432a86e982722ae2003c7b9000d0c9606e89e30a650596125803103ba2d0c17b400782ca001c11fc4690d4508ae5c48c68842f34b45e18b3e800f001c0b2c6d1160103b63668324800f14c438f86d10f521d4c33c874702ca077417b830102c60ebc207803b008a0e344bc85670aae12dc2b6856b0a9211a42378d6f10a2285435e8b87042e1a0410c823f10062024400880d19122a5c40b80b30df631f457d8cdb165a014c5e3822b16fe0dd41b68065184203b424585050156001c39587290de21f1c0b885290dd225920b2c6d10ea61c7c3d485570ace11a466e848900ca141406684890a0a2a7433c828502ca1aca3e5c8951829059635e86cd170e08bc33c8979096e1a044be880315060d9c12a830102ca0bda3e2c8510d511ea62b58b428593)) (q (ReplayFast.packedGroup 6 0x14621abc3990e350bce17989ec86a725dc49d882910c62104499892f0062242c49c88e1126a24743ad88c90d0210ac6a6874910021da41cd89b919da2ae219ac9cd18b222f216ac1b912e22594300892883730e8c2fe892a82cb24ac1ce8966819f033c07dc0331369033e06781b91209033e01989e90372240c0dc836102ca11ac0dc8049009a00cc00386bb1aa60d4c10a8357066a0d0c2528b5b07a212b428380cf120623dc1d1868110062a5c16a850e819f168c5658ab701f6033a16ac3a305aa2c921d1c5fb10350b564018a9705a90cae4848b4712250b5647a8b4711fd05960dc816511f10b4e52785d504e90a8e14d8912853b2c0c5c28cbf13890a164ad85ef12b908d62a68cd884230a6c4c44165806627a40dc890302ca0d840dcc34f034f00cc35d41a1997e1e6a0b2c0330b3a354c4798007092600cc35d859d02ca27a44bb81a1034e24140268493042a029c1a9832d03fe236c2a5854d053620c44018801101a28b405986fb14d6317c6658055134a20c440686fb10121fe44018a2d120623fc2fd8bcd138a21d455641a7892600cc00389770d7608542ce8049009a169c2f18121076e179424a871710161a0448241a18066167447e41658066167421640a78b4627fa019c0330e8d0296366829c8067354c2b580070066029404e8b1b0d9e185c10a820f153e17845b883f10ce502962b380a711f202942b38007014e1a6401989770d920ed4590897d0d0a001c2a480330ace25dc05283bb014e1a6436483b511ee05941ee865f1006200440587db10de240447e88f3034e02cc24a83c518be28b45358a9703fe230c6a381a111fd069e5058643088a2fac35241a18bd22c0c5c2802f138a1eac4d2845308e1059601980a5077615ac3648b71041e3412053cadb00650296019856d0ad6029430785a302423412052c033076a00cc05284e113e502962b380330ad6029456d800711ee241447f88f51782051a052c61b0f6d00ce003803309a2240c2b3856b0066001c04e81a102ca13442b680a50bca23fc2ff82d31151029605388f711fa230c47f80a50bfe22a2053c0a71485059601981a1000e13444818211000e00cc268809d0ada15ac2b381b902ca069c4c641658066001c04e85670ad615b42688211037205941268549050a0b5415188fd1046215c47988f911fe22a446d86ed111a203c11387bb0f8608d40a08385152e1bec3eb8375185a14942d781e70de90a8e01980070dae0272149cc8d07950a2661c8b6c837306e447e84af11f106e6142861d0a9223f447988f9118623fc0528419115216bc15182270fbe1fa4059875f0372062c67a40a591f2215c4118549014a236c1498a7f11190a1605388f511e623f447f88a908a217e2108c0070066134447b41a785aa2c7a0d0c007013a15b42b586110b4604844d84165857a090453340a78c3e1eda019c1a1170e159c0d08bf702ca159c0d08033000e25dc0ff8549014e069c4b585f711760a244b5883510f623b44d188010166125c24a80990df1069e2f285ef0c12245445c828911d60a6c342880101660cac07fc2d110a9029e0b285a90ace0684019824d000e25dc0ff8549014e24e443d884912ba245c4b5877b1002202c05987db1412125c24a86911a8e02241e180ff11da069c48140ff8ef6202c3ed880101662b8c04c8097134a1c9c3ca807516121fb41d140a78ace0684019800712ee152410885110ef6200405984970112203437d880b0fb6202453081ff04820d4c142828b01fe0a3415d818b0ca626ac48a889d1172351c3ab81410122089c0dc852316fa20bc0f380a68a23159c0d08211000e25dc2a4877b100202cc40587db10de200c5168a6b10121fe40b2803303fe147c2f888db069e090c28889ea8be3194c1ee877b10161f6c126895b122a351c32a855d8ef620040598497012e02645718c5f092a269438e8727140a01d41e48d391611147e4bb8c5f092a2f1c28f86531a8e249c03086e88423068433841658ace06840b28bf6834f0d3c121828b042235ba0b2c033034e240c2b6856b062e05920d3c1a10d5e06844bc80070ace25dc34088010166152424a83b71006069c54b85b30dde05a41c6836100660d3c121856b000e0c5c539855d0866098c35680e1010a03340648c0f07fd069e340880101662f1c39584950ca62d4a0d0c0330342069c482415b92e2259c49d89491232257c43f884b106e25dc1ee8b4702b61f7c3f38a970a46149405987db0fea1ba424a41a7806606842f889030bca15ac2b386070c1217ec47f81a70f6e22b22f8c0330342240c01981a10ace23e401981a111e600cc0d0842d000e159c4bb8681100202cc2a48495076e202c3ed886f0be2168c0d38c870d171a2c47e46e988a20ef41e586e90b111a2e47a8ad5115117c63408801016631ac24a83b718be200c5168a6b10161f6c40487f9152e23f46a381ff11fe2ffc5a386ef160623d41cb86d1115200245b6816d012a30e2216c00711ed06861a782430be100ce0d08b870ace068401983dd000e25dc2a4842d0d1624e44ae8947122e23544b58229100226e4059849518d6240c1a785110ace251c41a887b03fe1c7c38588ec8e3f091c4f5470b99da1be604b81748d171a2c0d083608d17001c2b381a10a9200cc1ee842d069e14443514671800e2ea2216c97712f2) (ReplayFast.packedGroup 6 0x27a405e80d30482055419a8031116e2ee467c85b3100605a454b82630dde2d1c42786a10d3e0e34456840908aa10a2069cbcb185223443f180df0d0207c446340bd926a232445785b302d202f2009c0a70066033c0698b770061003e009800f0932210a069c007001a00cc4f485cf08561aec19680d282ab27a400381770179037e0d1878e817b090454281a318aa2d5c15c8b75017a34bc0e640d392ee1a1440686fb00aa20040598803145a2a5c47b88fd104620f447c88ff17162ffc5e68ccb00b62d1c1cb8879005e15343ce83c90929029e053800d1209029e01980cf001a343c0698031014e25f406f8122821f1c644e180971a4d029e00680331a1e236c00389770d0a20044dc80d319d209c40c580a681bf168c30a82d9191e166406f883a81a7003401989e912060034069890481af152c24a40d3800e003447b88f301a60a6c46d40d3800e25dc06780331a1e00c435d88ff065a043c2fd805711f2016e342880d0df616cc43c8803152e17ec5588b0300aa20040598a2d1996271432b8a991349015e009800f149e210a012c8c715f60e74468400d8066296c01989e9019e001c0d3832d06a2015c2c185a3006218142158ad700b60b8401280d3001a24e44ae8947122e23b446a82c3113d034e4af83c31275009601284ff1af6055408180a90b2d016e0038243062e05fc4f2843304c61d041738cb10b95003606b84ff12ee0b8416488011372016c00680d281af181c30488ac81a70b8401284ff121a2374462825b01b6223c04480d6801b003446788c715aa2292006c65712fa0b2440686fb100226e4404881710062a0c516802513060034069822704760dcc0988d7b15aa2242069c0551162229c456881d199633b44d28cf317e227141cc8c0280b724cc48581c71239015e01989e9034e0d4406981d9000e033c19681bd12ee015c43d8849106a25744a38971122e259445d8211164e180c4018801101a2a5c51680b30df62c0c6658a990ee2093402d81d190f22ab202dcaef0dea086c1b74057806627a40d3835101a6076400380cf065a06f44bb833500ae20dc425895f006224644778967117a195c14b822700b6169c18b8243049a0f3c21585e30cfa057c0ab82f305fa10cc2218065088a1154562866304120e7c3fb87fd03c21ec437d8ccb15dd016e45e822711de0a5c425883711ae16e40e8878b0fee0c0c1828a3280af00cc4f481a706a2034c0ec8335000e033c19681bd07ba173c4bb8681101220343fc86fb00b6093402b8031128621cc47489591226129c215829b0cae333c1b98d290ab9015e02d803313d2069c1a880d303b20cd400380cf065a06f45a183cf062e090c126800712ee1a0440686fb100226e440487f910062a5c01989e90b661bbc5818ab102d20e344bf843304c601941738d1b01920ffc22285a70cc6178c02b81e303161d6415485250dea09c44cd42a9901a1bec4018a2d1222332c0cc405b806627a40d3835101a6076419a800712ee033c19681bd0d02200c54b805b066a0b841a8832d163225f434082a90087169c02142a9879e20044dc88090ff2001c054824b0b4e178c0c5815f06ee0bcc22182a904e22372179c515081226ec17e42a9888a0fec1fe8b6d01ae22c445388a50586221a0ecc621039106f64bb893b1052218c4998031121624e44708935053616cc4cb85fb1012200440687f913721bec43c81bd049a0aa445782270ae22db4667844f0de906f646483d91a92062c3c740d3806627a40038977037a0764069897112ca24a40b2c39d0c02051c584816902b7019421940d3800e00cc4f481bd03b20c5c12180cf034e0d44018842b065a25dc0dc80d3106e212c43f895f12922464495896702ca056c5a38be3156a15343f485250a4615ec146836881a706e4003803313d206f40ec83170486093406980cf034e0d44018832d12ee0724179878712250bce3408803152e143c4048817001a203437d8a61145a10ac2d385dd0bb6062c0ab83b712fe0f5c5e68909104e22b432b8ccb1a2e2bba0ecc93b1266242c49c891d07460aa40e3cad5115d06f606981a706a20cb401989e9000e25dc06781c7037a25c44b289290c020bca0dec007019e00cc4f481a7065a0d440e38031085625dc0dc81bd106e212c43f895f12922464495896711ae05940ad8b47097a2f8c2a687e90a4a148c2bd8368837b06e400380cf006627a40d3832d06a2071c01881d902aa13fc4bb86811006200454b89b90a1e072401282e11af606f20ecc0e10a6e1e4428d41bd837206f40ec8b470eee22b20e4c5a716bd071e49d8939126a17ec1a940d3800e13fc0d38351006627a44bb85e50c82034c12183170552071c17e81590866098c032828d05a207244b8896512520bd61ce8b08839325dc0e483b312ce059456241c99006202c54b8a910a1e20141958b47123e237c11f8890838f090c0708155165e071c0e482651af6340a154c317048625dc49d8933125e242c49c88e1126a1a042d9880b02d22a44219826300ca0b4411f889281a700cc4f486410bca001c27f81a706a20cb44bb80cf06a60bcc15486770cf600c4054819d0bc610f42ec80e1174a0bd40aa816702d2071c06983bb12be0f0e4a4891911de235c16188a087771a0440089b90b660762179c9710d02200c54b8556855300cc0d382f30552))) (q (q (ReplayFast.packedGroup 6 0x16542c885930b1e15dc2a985550ab20fcc00a89750bca25f430486070a92001c576894b117e24b434288010166125462283b7176500560038975019e25f43418801016626e440488170ff2200c5418a2d0a92001c49e88f112362bb44a588d9188a33b45fe8549092a0edc24b8089000e00c40ff8883109a20e454c89a50e7e0054496861313b500560768c0308f6149c032841301a200541f540ed87be0e6455c866281b7001c2348adf0a621b9c2c88a9b14f20eac574874101c20752067c00712e603b40038969000e25d406780db0ab215540038aed0b6605a40c640db81b603b6003890681b7001c37385490c5603b435483170dce1aa418080db12d225d44be89970cde200c4058a830fb621bc49e884d11b219a412a40ed8a161e9c01381ef04960bf206fc93d19ae25a2067c007120e033c295846901be18a43e286a900b2337c4dd84ef13ea30c206fc469000e2a6c1c680db8fd625d2067c469000e1b9c0678971122e23b414d85310c521f1435488d501a70c0457040cf800e1b9c234853101da18a43e286a919be0c044dd806513ea147417782f10b4e033c0b48167033a258446c80d3115605bc4b440d383721e1c3bb88be819f06e446c8969097a09443b689d10b5d030e14c88a0817b07d40fd838280c7066456c806319a1016e1a686b4805322ac15a888e800f25ec003400d8b462ada003c00d0d7a001c0148cf900af2c8401840298ada2052003c00d0d7a016c67c80070da602f2003c00d0d7a001c02d809d19f2015c061861719f626bc08f856d0e5e1acc014820f0ce60fc42f040c3801a015c47e89030d8a23ca02dc05b0186003435e8cf9068a1ad2061c05b0ada15ac05ecd530061016e02b88f3001a23f4361890480af003435e8cf90d7a00ce5a186b2804b04240e1400d81f600944828025001a00cc4f48971076225b2012c033001a02f4012805714b6306402d89e91601016e025846b0e6d015e0128c19017a003402b8b9b1729015e01284db0019009600380bd001a00cc4f4804b08d6033c06f8979004a28ac02b8017146a10f421b8aa90686128c04480a1095a141c2f6868100b6202c5488c6280af00cc52d8025817a0034019804b019e009435883e71729009606f80bd009600342358033004a015c1e686ea80af001c28382ce804b02f4006802509ce077a012c03300ae00344f480df12f2001c235819519b61a04401880910022a5c40b89b9179203fc19680d30686128c04480c30182036c012831704860992069c007006627a428783b701a6194c2ab40ff972a003206fc0bd001a2e341e9834301be0a0456340df801a00cc05e8cf90d9a0ec468740d7871a11da069c96b07b6258a05ec033019e00340188b9508d604ac09384f50685029e1228b9280271c4456c8003021e025c63d400d8066004c02b800d0f5e240a006c00d0066004c1b080578d9a1ada009c057006627a4009890280b70ae40bb819b16ae34bc0e74057801a004c1b0405594e214843d3869d03ee300a009c0130066296a009c00d000e004c34c805513ae25c202ac00d12da004e0098055128e275c47c40558026015401989e912050156009805513ae23b202ac01300aa25f414d83b5122d0156019800d0026015c003897700aa260c6838801137202cc007805b13ae245c2fb85d30ba2126404989d70bca22ec4bc889f0d760cb46a480ff11a9016e6838801016600fc11a8803145a29ac54b865d00b6245c42d83b508c22694462829d1225016e4eb887b00b62354121831710f6016c46a8d07100202cc01f8235100628b453589b9101227741698093113e029c0c785d513be22ec1c582d1072e098c0c28964814f025c53581750bad016e6838801016600fc11a8803145a29ac40686fb137220244ee8a83197e0b4c02d826f19e6301a02dca2d14d61c2c2eb405793ae25aa02ac0071272275c47b403f878a035a009c00d06c2197c0068bf70cbe0034003897700aa090c18b801312f217bc3048987050a261448a88eb1172341c0c2880b0866098c548806505a208fc44e401380aa197c006800712ee00fc5d48057178e194c18b8243130a001c5d48983019e00cc475801308561a2440080b3046a21dc40686fb137220245308803145a0c5c121824d0066195c4d2871d0e461c2435d832d1996016c2b8823b0612088456a801a80b722e40c28263139e0b4444e403f80aa197c006800712ee2f2402b8705000e197c5e483170486016c215803f053625fc2d588e8807f194c3408803145a29ac40080b313060c5c121887711d6258c11a85b3007e05a4196832f086629cc4d2806501fa1d645978bf102da22e202dc0cf0066004a02ac00d0e0a00344be8033000e25dc34288011372260c059800f0cbe033c02a85ef0c12263c4758235002610ac43b80330cae1aec38e832d1432016a02ac033019e001c4bb800d12fa1a144018a2d10121fe440089b9016619c40078983002610ac5358a830cbe194c32b836710ee23ac6768cbf0e3a286402a86bb065a016e0088d4880ab01e4144403f8d0a203437d8055100628b46658a970b662c0c02d8879007e15342da8aee80271ae4018400d80662cac01989e9001a240c0068905001a23cc00980a7001a00cc0678b770c0a1a2c0d18aca8027029c0038977019e00cc00982a705621aec1aa828d000e) (ReplayFast.packedGroup 6 0x2262087c55b14c903fe35386a5063214fa076c61f0d29036e133847a81ab11ec49e40a9807a20ec3234017802e02a427980da802f005c16b807b02962e8a054c017003e0b5c06a807f015103062b980070ae9005e060801703d602a605480da81a3109c2a340a985ae01ec0a58806802f005c12080a901a201ec06d40d1856e005a054c0c105ae01fc3c0848d0cce108c1034017802e06ec0a480a8802f005c05440cf962e31aa00bc0d10c6a033c06082d702560524096880700ca01ec076803b01fe14fc00b89770a4217941908479070228b435e86cd10061a044ba4017972e005c49840ff82562bc43a88a73120d036e0bb824506422cba068c0cf01820b5c00f80d10096027c0a48855037609fa068c0c105ae007c07f80db021e00c41e680d0821f08c40bb825e81ff030416b801f00fe05dc42a8821006203441e6827681db0c74119803c81830b5c0608177064209aa06dc2d7003e201c20284030296107418e8ad10079034605481770336074a067c2d7003e188456e40a78b46184c2e2406384860994430808103f200f2030c00711f5005608f8015000e018403188f080c311a4298851706b62a9c0308007095a016461e838d082e2da41ac8b51049607e4186837b10c228fa031c01506b614c455384690a2e01840878363000e2134441896912c217ec6b185b3100620244058a970ff22a44587838d00b2337c0328063086a029c1ee8c4309e6252c451854d0542024c69080b70afa198c32b81b514b9029e2fd80071ac620243fc84350a6201642d9896108d224b422886630ca6195c0f1896f019e13742d380a7008d033e4b08883109a252c117854d11b21c640a18acc80c7001c4b48d6310062a5c587838d10161f6c2fd801506b614c455384690a2e018408789610fda018c4968c4301b5018e0038d6310161f6c40487f90b6617ec0878961110620e41b186fd08a21624331865701e2078c06d870f053e03b2030c0070dce018c4b98007037223c46288059095a0182031c531000e13ac1f78c3d177a105c5b480fd009601344dd824b0f520b6a030c061000e018c4058a910aee2134441891b0fd60a6c1c6843500b2337c27784d700ca228c4a58d21026a195c2a740639ac60a8c3444061800e246c4b487eb0536358c1c6880110160fbc02c8cdf01662a4449684ef09ae0194451894b01260f8424d4015800e25d40038973002a1af40038a8f0fb22d84087852d157a154c2bb8549107221344418969127a2bb44a58bbb11b217ec343880310022a5c5168a8301662c3c2d78b03170a125c1cb866900c601566648254802b001c4ba811f01a200543c280cf01a2005400388f100aa181c30485ef0bca001c4b788bf0b46018416586fe80c3001c4968c2b12962bb449e896106c615245dd80ff1a0d015600388f102260c842a48061000e24f45768007125a220c12686530caa195c4b786131856252c02a855d0d5a03ac41d41138a9201841b1800712c22bb45dd85f501ff03fc4004111846a252a07fc0b3137224b4441884d0ca6195432b896f0c2630ac4a58235092a1c4c1db87830bc2062c199827080c30d8c00380ff06420f740ca868110161f6c4378801137220243fc8961127a1bf422880610a4214942c486ad1076198c32986550cae25bc08988a3022201ec14f8a07117d044e10c884d107202ac09b80230e322b6411188bf0c2a2c8a088c84d06c603e405640ff87ba0654340880b0fb621bc40089b910062a0c41c884d12c224f45dd88d90dfa114403085250b1203e41058655015a1c646368acf03ce2b6207cc113022209ca067c0cf000e11a406880150b4605545dd88d901fe181c49684a101f212b45d840ff800e005406885a302aa23645dd896106c617d44018a8301f224b426780ff1726092c48340ff800e152407f894a82ab14c4234832114de1ab45fd8ae91076170c57280e118f103fe340880b0fb6200405988031506001c4b088f1109a2eec46c80f9125a11446198589046a125457183bd0cae02b207cc5a30c260ea42e489d519bd0346003897501f203fc06840f9800e25cc00a810f0a5a1b8c55e8577000e20e4426888312d224f45768bbb11b228fc2fd8d630b6603e44018669145a33241b6410f8dc614b431e40ff802a001c07f8973000e043c00381550aca15a44b48961127a2bb401885b3164a05a44018a97161e037c1e8817511b20c840d386ad0f4e07f448341a792d216cc0b48b891616241a0bacc670da222fa0aac54912ee1a04401880110162a5c51680b30fb621bc4bb884d11e225a44b0893d12962c3c2d98497188a05a404b815511b232044834155997e06da07fc0ff023f001c4b940ff800e03fc087c5fb12d103fe00a85310a92001c478896912c2036c2b48565006207fc0768bbb054203ee56988a281db001c441884d107214c44cb8d4d0cde2024405838d0ff21f6c6218059125a12b426e84510736228c2c48663027a04dc32a81e30e35036e00388f116961a044018a970dde0e3402c8cdf01b62eec150807f1145036e4a5880101662d2c4018a9712c2202c3ed89b910121fe41b180db11b2241c1858c4481b71bbc5c28c670fda23c444188390416036c49684f31889036e2288c330e1e198a00ac01501a3001c4b980cf800e31da00ac00712e6001c48380cf0b46036c00385830dce)) (q (ReplayFast.packedGroup 6 0x9e3638032801f009c00785b70215003e01386d9021605846858cf7001d009e04e8956801f009c30b809d12a2009c318800f0fc218bc0f989070202037c0e0400f813a003c08088fa801f009c30b862f0c621794085885d001e24bc48e88af126e2384637818f077e2d9a007c0270c5e185c31881f3001e20fc4138925118e22b442f890911be249c14880f300a61db44e88a8080a705bc03c8bfd04ae01ac654400f8216009c317885d131a185c31881f3001e27043df89dd0b19003e36c810b10b21484013862f10ba263430b86310bca0e7423a87ad0f6602cc4e88817001e330c029811f15860aa407988b0823f009c1ce86170c62179446987ef1171042e47d809d804e185c36c8867013902be40c853b015e07da080c6d9023e206202dc061120d009e36c802710b2241c36c802710b20182013c10b0c961b64408870d004e04043f086b30d62036434a8379041e030411b805b1ae60822080c10b0c961e9c4ab40278216192c38687a71022009c02d88fa81b31acc09786b0804f07fc36c86950216192c40880d90fc207241748b79004e03044d740278c961fc408281010f4e009c17982df06132aac47d42f3868e0e0a174c6d901b20724085864b10222dc20e4c43b13d1036608581f3039207fc36c8693095a192c386852105d207cc36c86930c961c3429084e509fa236445f896912de28dc06c41c98db21a4c085864b0e1a20440e482f309ca2dc42d38a6885e7140433983f10b4e2efa0e4c69309d22f5c0e442e9917e25a449e8a570c7507260e482e38b4e176a0ffc10b0c961e9c01288fa82171b6435286a7021607fc2f9803c83ff1b6417141f38db2188c32181ff0d4a1a9c08581f3007a0b8e20f866a83ff190c31186d90cd903f6121831708660bf407e81fe85c322cc00388be85b7053c27c85a085b314ec52f40d18d52034435342cf86520b3a169c8cd000e2362164c5a51a290b1e2d18b44858701ec15d8264857b06ec35642b78ac20ada15cc46d0d450ade2b18030839310e4339412d888204b401841a38346186c41241bd8b76123a01bc04b006d049e12182fc823f26ec36c854310b1044e02c895681630bf417b812706bd016e26881bd09a2253415e84d1023e016c05884c702262394268893f09a2009446684d10a42329c44b4113984e016a058c7e112ad016e26880b100b60b1c472405b858613440e48cbd057a044c15c80b1023e0adc0128521171e0b4c164805b11da1b1446e405b85c6016a164c94f05922482169c853129e24b4164c2c91199016e2b7805a85930e7444b890f00e205045448476858713444a641c981620af408f85210392239c4a08c73058e17ac49180ed12b21d3c4ad41c981620af408f82b7004a148416181c90c3e03b434982dd0a010b0e34d8c73111623b446e88c111c61b1465a41c989a2254426880b1057a047c15b8521124224fc3a781c9058617ac47641c98fa61b145e340b1857a047c15b84d10a420724058869b197a263434d8cbd129a0b744908b8f05860e7423a87ad145a02cc3ea82c915862542164c947121a1b1455d42c39286244c4b289630d8a1f4a058c2bd023e0adc26880250a4202c415c894d112e23344a982c30d8a243a161cbef145a1f541748bec81630af408f82b709a200942908b1f0586225c05889471196243436282e881630b2405883868393187c0e442cf97121a9a164c0b1070a2312161c8cf1282226464989c919f900ce5528032857b1344498411f8a921ac408f4113857212b465d8112857318d452642b789a20c445d386dd084e294419e89568553231c25888ca83fb062c0fe42a38cee05ce1d48172853f12744a488a1097e24aa14ec53914f90a16142894e85130cec01842858bf6254a140c2cb048a0c84511427f929e16cc4a94277884a123a133c491091e119c28242398c72119420341e983d208e212fc2bb17bd096e03f825189de07da11dc2b906261c34223423385a218b442a42318c02167a110c53b0d51086e25c858481ff03fc41d854106361aa2104cb9b0d65057e2128488806f01341af4025804a13440de8220804b00942238221062e00dc41d864d0102018c219868f0b86124201bc037004a0824118815f0442111c36c86c70ca2109402c84890cee086c34685dd193508c61108243062e1a3c3814209844200dc01284470db21b1c36e86db04860c5c6b782fd024e08241328d4b08d2204a104c24305fa049c15e88690d1a1a3c1af8af7009a303c043867708ce11a42ee8b631a96072e5f98490810f12242458425041100de012844704421b643638243006e07bc0ff84690395009611086c704860c5c04387a1004a076c3864221862e1aa41108007010f14c40434221862e1a9c35482430f4207bc386802582b200920ffc243062e07fa10dc243062e098c1328159010207fe4e58d6e83fb0cb46a441f78a76122a0f8c6430e0107ae275853b1839033e0678d0683bf137c54641d98fe2020402841cd853620c20e3c32d1449070e0378478837b1b1c4ab41bb884609a408484870a8d06e6032807f08f224f20daca030915069e435800711050656003894c82c3090c36c8859062e1a9c3f88109020205820bac7ff127d028e09680a282ab0674565414984962762095cc850079047e043895681f7258426980fb1695044e26189230996) (ReplayFast.packedGroup 6 0x1641fc8c4309e615244a588a3027a086a016c97308a224b4075838d02d225d42d4852512ae24f466f8059002a34c2015c02b12ea25cc2fd868110062a5c2d6838d136605a440587db0b520d8c441884d044a0814016852101e214942c48957127a152402c801511b2011c0b784dd0326252c3b0854d047d0056190808d002900b62fd8681044a08140158803152e26cc0b4880b0fb628b41b18883109a162c2c0813d026610d445180410eca064c0a188d90642005e16681b904d5000e4b9897516c217ec3408803152e26cc0b485ad10161f6c40089b901fa0d8c4b088831072213400b802d081e10541ca84110fda162c1128435022a0814056871d00821d940c98143056a06c446c8003163a23c40458274802f25d44b985fb16c21a044018a970b5a0e344d9880b1522200405988090ff228b407e836312c2220c41c884d002e05bc0b888bf03c62b64388844508a211243cc8709125a0074034893d072e19a40db84790af215fc04a894b0ca625bc31083d10802007c45182ad0175025624a8497012a0f2432c8c0880d31144496883911061c443cb838d08de0e84051806500d2228c279811280d317ec340880b1522200405982ad00d1028e66f895680d311444968839109a02dc05d8089026e15f461c8d390cb2252c509896e802f25cc4ba8b610bf61a044018a97136605a42d68801016620244ee80fd12c223641908017011a23c4034839107120914496827b04c6228c1658a7501462bd44a540a39666028c509406982d20c8404688f108de17ec3408801137220243fc888310722134034828d05960b3445f88a302da0024388808b0f2e09d41d081b108a20892034c16906420234478846f0bf60d8c4418839109a09ac032807f00d2228c3888797074211440f1800901162952046c241133901a60b68281117d005e46c80fd12e625d45b085fb0d02200c54b89b302d2005c0b688bf05961ce200bc5fb0d02200c54b85ad127a0e5c56485a901be23644d9888310721c443848321127a01a40b485fb0d02202c54888090ff2200c516836312c2220c41c84790472023445f81e3003a005c5ab857f11460a84478408d864224f44018a2d00d211e429086ad02d2220c4268009011a228c640805a811b255c290893d02d2202c5488801137202ac15a8d03011a252c235851d08362c74478808b0e61023604680cf0af602d211cc43300b501a60b48883109a019413582cb059a22fc03488a2844b1a045108662842f181c2cf4127810220ea07ec90716c21b9c4ba80fd12d2160c4ab40fd923625cc2d485fb047223641218317059e1a9c3548427007a07e410b81ef10c203f46b782fd051a18a419686831a9a340c406812705a21bec11242398bf6220c42682a70d0635343378803071a2a0c4ab812704aa019466f86691279049e1808127127a14c435441ed8a621ab20e2c5c105ed0246048808d134d04c64a58007127d036e54b8a2d01b616c2093c0070b5211bc06f839f0cbe0d8c5478883109a049c46c8b7b06060c1433781b704be04c2093c0070b5211bc06f838d0bf6197c1b18a8f0cfe0c044838243024e148429687a70a6a2584373845f164a1dbc678886503de200c03282fd145a3344285850d1a06252c0f682d1019202fc60681c5047104c64b084c5180a1484093c0070b5211bc06f839f0bf6197c1b18a8f0cfe0c044418839109a1aa43738577024e13044a5877b0966200c2d98a2d03ce332437a819915f1049e2d4865f06021ab45c4800706c619fc35486e708de17ec547890708361e8c34b81e103f2097c46c88610866090c0938d6f051a340c68d8513065a265c1688131117d097e2bb85fb000e197c1b18a8f110620e418282a70332265c3378803049e194c516849f08f225bc4a584ad04bd078e33181e3040a1c3a0dec70d064e1c340c38ae50e1a121c51340d98216090c06c870d0a621a740c382bd144d036612181df088e20ec326808116aa06f433e4057952a036402b42a98576353a150c2a101750a4e33b899e824b0cfc1a0803081cf0494073429199a211d460d8caa84bf0f442358553094501560398054847f10d41028718846f18044e9823083bf05fc240409f8abe027c0ef421d82e226ca107c06b04ad032e0fb807d1076032c14e420989c62f9a080c4cb020103ee07d8974825304a427b403f895e00fa0ffc4bb047d054e124815283e7090416141c98482097a0e3c2af197107161e684e7095101861a680608383001c4aa418f899a01c45844131901a1bec40487f9044e2db41b984450262166a0b0c179193104be25986f71a0d04862598b4d1a0d043e26f810e820b0cdc188827d0d4e109c1c0837f020a07d401e40ed8cf2058c143409d80fe2fe2013c12f0241009601c8b891609003e0128007001e326c0128007120e0714268402592ae1b1c35988fb12ae1b1c04e86b1069e0adc4c18351006211041a68549004e003c4a985b7004a2334487893f11ca058414780ed0c3e0b7434985e102ea12b40c5850882c322cc01288cd031e253c63387e90df616dc48780270d8e058444b81c70d65063e01386c7031d0586459890f004a23345eb892102c2253c0c7c10b0571058630582270526319a08fc65312a1042e4d6870d0c9e355a080c21d06ae2fd2079c34d11f502764a88653001e254a029c65312a5)))) (q (q (q (ReplayFast.packedGroup 6 0x7564ab80f3037a253c386800f12aa04d44a680a5121e1b0c4df895300b610cc02781690302048c33740f392ae26fc4a980f3127e016c12187b50b4e047a079c00f12aa04d44a680a5121e1b0c25c80f300fe225c159868510162a440c187ff00b6013c4ab40f3826a2534007895509720234247838d01e2253c007895503aa03cc14289d283ab26fc4ab40f1891e03c41d585c3160906fe0f486d48227003c4aa80a5121e0a9c09a894d0d8620c411486850d0624c449f84cf06862484459813702260d12095c241109e07cc09540f5885e03d203ac20505d21ca403a41898d8604e41a8837081a304d436480d111f5006e518806900360dac0df412980fe2e0a027c317009e2aac0ac84330252352a0c1c0a5121e04d44a6800f12aa019403f889709a63432069c0d30d59009e2d189e9004e3412096c6c903a904261c0837d0dc2060a052c8fb014a255a07ac55104721f32073c5ef12a502364ab808d121e1b3447d867b01d209f2046c12d10162a440078955026a119c0608a03129a1b0c0848953011a23340ef827f02d2194c4a8804911ca23ec219806500fe07fc44b408d8212254c0078955026a2534361812d10161f6c40080b31372200c54b84670182280c33d8677054e23ec07481890d5a0c044dd840f011a253c142827f0caa1bbc633821d02d20e34459865312a201240ce88e502ce08d4175836d0586221409f80f5081a162c22285e6811b003c4aa8135129a1b0c47d867b01d204b408481890d5a0c6418d830112a611fc046816902b2055c5bf88e5069a039a0c4c9530312047c0078955026a253413c892115aa06ae0aa88b28313003c4aa8135129a1b0c47d82a712a6203437d880b0fb6200405989b910062a5c23380c1140619dc416894f050a09fc32a8c67043a05a4459865312a201240ce88e5031208d41058651047a103c0f18305027e0db41ba80f50cc2162a084c6c91032042447d412d801e255409a84670182280c4a680f3137e1f944668229121d03ce09a894d001e25544a986bf042e1a044c98921067e0a12024c353026a06ac02480f3035223ec123828b025a291a1a9ca5b11f50ade36082a70d06200c5418bfc81cf039c145413592ae0adc666408f826a023c05a4351822e046c635408d801e25542f285ef0c0e25440468920869f11cc68c8198868f05a413f42b792ae339415b8957069e23ea144c33905110ade15b8956868b253c2f489508687003c4aa860d0bee180c490895104f2253a1a0c45b05b503be077858a867f09e44a842ff8d92190c39d8859084626ea17bc33104bd039e17b82ff0636039a19ec34d1a090ca640080b31531026604c82730236033a03ac47b169e01d2072c2790c2624f461588f11146252c04988d900e2003c4ba84cd01ca168c19489b9016609d424c818b076e177a19dc54912ae14bc1fc4279875209e20b9c5a502e50cd60bc861508f90cce0ef80f1090a357a0eac109103106ce245848900fa0eac2d281d4804f183c013410993322642068ca1f000e0c5c12180d103660564084432b8d7a28e2014c9f1005106460c8832f04e107462f481d0835706ac2b743298f5a1d9c5ee4327832e1eaa022c0450cf90bce1228772855701ac039826a829325a46a6897281d315142a1870d0a6226ec0748148832b16945574131855605bc51e8c74818304c425c81950cfe2d2a024c04d0092030216cc5a30ec6171a0ecc1d905b104961248d42822718b417981131076049218ec467187d0aa612082a8856b0c8466240b9856a02e2051c67b01450c4e0d48d1c861b172c62085cc85e70ea462141c1838225d2135c26b03c5069e11e81e2822b069c5e74091822a069c0484291834e04541484101834e045408042e9822a069c6544013822a069c00942e3822a069c2a742df834e1c3a0d0c115034e068216ec115034e2ae2167c1a7022a19a20ccc1a703310a960d382a4859704540d383c68587069c08a84ec857b069c37a4009822a069c00441b7822a069c0db42b9834e045457c42b5834e0454645405d834e0172157c1a719050a8e0d38bf0854304540d38c06815b04540564293822a069c1c94281822a30e213dc115034e3092135c1151385097e08a81a7134908fe08a81a70e3908f60d381150e31065e08a81a7032d08e608a81a70e25010608a81a70081086e0d386f0841b069c38a402f834e00ba102c1a70e2107a60d389c483c7069c56c41b9862e016a0d9c317192a0342001c00312d1064e2d38c12830708340f441538a42111a09ec3d10c420a4c4d441378c420f441714133858a054a054c2490151045608a8844824b307c0c1870c822b001c426401d97a6247c264892e800b069c0028c4b0039044e26c83a905461fca065c4ef019503c60de848f0756213c572408783de021a054c0a10ef21d0c5f484410249028e0bb81b2812b0904190899c811b168c054406999fe161202cc961098a24f2023c03d0a722a2a016c4d514362c52013c23d004d00ae5dd8014802f003c45f82ab12e900560078974800725d45b089730bf61a044018a970b5203f44b089b30b5a05a4001802b08a200b402388d9002e00544ab401792ea2d844b985fb0d0203f44018a2d0642005c45181c31279011e4ba85fb0d02200c5168883109a3194126892d071a17ec340880b0fb6258449e89570a62) (ReplayFast.packedGroup 6 0x60e00782d482eb003c14f40fb801e03ea0b6c00f0f95058e007822e82bf003c1fb4135801e17d2096c00f16c104a60078b0e823f003c25b411b801e2cea08cc00f0f9d044e00782e68217003c45e40f3801e2462076c00f0dcd03a6007850281cf003c17240d9801e23ba068c00f0a09032e007863e8187003c31b40bb801e1902052c00f0c710236245848f09b22fca030c00f148a23bc061891880a7119c451805311e22fa450b80a116d6110412381630b820a2a029c06112e621743f2891b1146005414d805312d2023446c803310062a0c052806500fa09543f8830103da009a019c00f07ee258400a86830dca17a4019896e814b228c26e80d0811b003c029896910ba1f941fb801504862b4c3c48317025214c41c681bb178a1b940b48aea80a72174029831701b1014e007801510ba25843218195125a133c3f2891b05360fdc46c868510062a0c02980651622032a029c0530639018600788a309ba119c00a865f011a029446c8bbb00c225a408586bd017603f418880cb01a330f401340cb80ca01f441d86ad090e16941fa85c48177042c35e846700a2032c29d806500fa17941b6883b15fd0296007830b04b603f2046c00f08ce091c5f480a116d60b0407e80510f4a0d241ae40618b52197c451806100c714c4013406189ba119c00a8489071a1f1435e8148800f06f43544005800e0012027c42702bd012618a806280830b741478375043e0c0c0d340338d0a08c406081371259009e002895680230a9c5b74005800a23340898803145a2a5c0078955026a253447d882d004e253c0088953025a1b244988033098a24fc5e6804900822484300839d07722e14155847a8093003c4aa8135129a001446688fb0022254c3648033127e04b449884c5022620040598cf709290106052890f001e255409a894d000a233447d801112a61b24019893f025a24c42628027129e044c40080b31372200c5168a97105a0edc19e88e519da06844a88d0503fa09b2008c027129e00144668113101a1bec40587db10062a5c0078955014a243c1538135129a1b0c416821d1a9a0e3432b80110082013c0f180610caa08f4329813912a21624024866115ce2392030c38d001e255409a894d11f6131426780c1126224846218053849603a2027c005119a044c4018a9718ce22cc0078955014a243c1538135129a1b0c6a6880b0fb60e6c3f686531242030409b895080830014466811310161f6c4018a83001e2554052890f054e04d44a686c3060a2ff412a893100ca311c04684ad091900460278027129e02944878005119a044c21a85490cae200c54b8c67100226e447d80410eaa194c52d801111ca33a46a4404f800a233408988011372029448788fb0a92046408d8a5b06462392013c005119a044c40686fb100202cc4018a83145a0294487800f12aa04d44a688fb054e20b40138951009e22cc03c865d0ca6254c09686c9168207c44988033060214842628725127e306c01f81890525013e0138951009e0014466811310062a0c052890f001e255447d82a700c2014c4a9406196820bfc3138301173a1732029c027023d013e3218052804f009c4a9804911ca06ac00288cd0226203437d88090ff2200c541800f12aa029448782a7026a2534361882d00f218241138ae70cae2db41878280800b00140b682f3014a243c030800f12aa04d44a6804f1262001447d843302d21314361827e80c3255c02780d0800b255c032800f12aa04d44a6804f12621314052890f0d86039c29085230a4a0184472829b039a200c405880d152e28b454886fb08f603cc0ba894f073a06e435486c912a626cc0b488fb048603b413181af05a2225c0a080bb15e600120bac05b048627aa079c065001e255409a894d009e24c426280a5121e018447281cd100628b423d838d101a1bec4058a91152e0a6c07385250a421b0c416867b01da03cc168825d112e1aa40a086c9016a254c0458175129e2d2408f417593662bcc17440f38cf603b4032800f12aa04d44a6804f12620294487806111ca07344018a9701ce14840b6800f12aa1aa413186c902d206144a989b3129d03b60078955009e24c4052890f026a253403088e5039a203437d880b15222024530829b00ca039c29084c5116603b40b686a904c603cc364816900f6254c44b8a250c12071c0a08bac82db0c5c47d40f3801e255409a894d009e24c426280a5121e1b0c356826310761fc41a340ed9166003c4aa804f126202944878135129a018447281cd101a1bec40089b910121fe414d806501ce149429084c50d8620b412e82e70d5a1aa403d86c91076254c142827f129e089c5b6820b02da2b9c140406180ca003c4aa8135129a013c49884c5014a243c3618061112e340c15981410f1a202c54880b5011203b4120873d050d03b612e830880c301244a8806501ce003c4aa8135129a013c49884c5014a243c361882d01a20aec4a989930bde202440087f90166018458980ed0112028449f8a0901e50186027846d00c20722079cc6b0a4a148c2bc854d05ba198a073c00f12aa04d44a6804f12621314052890f0d861d6423c829b145a2394401804901a21a040738950809f003c4aa8135129a029448786c3011a03cc29081d500fe120c44b84d305661d5c342854910162a440c1808912ae12940ba804f00b5)) (q (ReplayFast.packedGroup 6 0x1614616804e80ff02dc13681c709ba2f64628819480af016c0318015000e2364011811f03561a144018a9712d224b43008b851296258448d883910161f6c40080b3150600e402283011376103c12a8065091e31440e385491892311c610826a8073038403f848f091201f4068402981fa008e0118057008e07f400380230052241c29d84eb09120e940fb81eb13761ab404380810106041c01c81f903ea116411781c70b3630dc06380c5080a0fa4052408789120e945ec8082805307f401480231936168c0d6403b81c220ea014c1fd005213bc29d82510912314401d82808103169c5b5403b8a7600a42778023048e094405b8231045e00c41a481a5050500e63568087038900a60038081005207f429d80070456164401d80388053001c29d81fd011a00a4356408d9712008c29d800700520234212811c811b091c01e81ef05fa2f6429e4023800a008c057808c816f07f462981c6811b008c277853b011a016c0fe80a3891206cc1d585bd1379023601184ef0a7607cc0fe8c70810726ec125810719221ab2011c02309d6001c040c53b03fa12240fb805197b201fa011c023008f217402d40238046005201dc1c717b2020a011c007004600a402d4023804614ec35486ad107600e40708906807307f4136807f1535008e0038023120e00a60fe853b13760a7c4fa8851189e009a011c007005214ec35486ad0046241a014c1fd0a7601441148bd904d9008e48d892d03060a7c32881e1171207f4015802300520cb446c808d17b22b8401c848a80532dcc40089b902a1008e5b98803152e08b440089b910121fe40a888d912e60d9418286630caa1134478800f83d2073a003c005000e05b40914007837200140318007007607f4103400780c6008c01d8007092606d2003c03b0046011c08c803b0046011c003800f03fa1aa4356848b091e03b4332838d07da091413481570bc200a203fc02717f609b2023c53b09d6011c245849102f60e9453b84f08047008c0318081008b03f43f886ac804700ec29d84eb00460112023c1df03d501160fe828104221222011c023001e14ec223809110ba00ec27581fd09120e340a4403b80c6001403f82410d521ab401d8467008a011a01dc6ad01221aa403f82a9014600ec0cd80ec814701fc15481750d5a0244120800f004629dc0c1868910062a5c4b48c9b0b5e05a45ab80bb0b4e0c4c33e407f8146030c48d800f00461ab453b8091030601fc0ba868911e225a44518839125a25cc0f9894b1016024c1cd85b3152205a4483843300ca348405b808f02760f8c112865505b901fe03f84ef0395024609380908147001c061811f001e1aa4356896112d224b43008237155a0e340b480a28187003c01184670186135c0ec8489071a0524028808113f1030e00386a90d5a03b40238649075d00a64b4832512dd001e003802901d9028e02380ed02c6271c3f8404788ce123c244808109ae030a01dcbf3032900e62c88c51038d00a632181bd160a02442d286ad007200ec130864480470014051800f008e00a40c08543004600e4079831704761aa4061c7f101d9028e0078047111a0acc479409d92360ac445f404781e60274120815d03fa19f2011c02303fa096a011c00f005205dc0c0803900760a34079800f0052028c023802303ae29dc1208d0901861934199829c8187008c061812503a6067c69741d7801e03cc120828d0552098c0bb80288303003c0798241051a213c154826504c6020401e81810051066e04087f082db29dc0c241258046030c0eb40a388ce028c0cd812481e70a3403080f300b5048e195816c81e70c5c6ad40d981b2048c079429f83fa0a7c5ec802704da105c54d429f83fa122c2478591082e071a0e7c32f05ed041e328803d0e1a122c08386ac811b009c3d182fa81073144247404f8a52086c3e4404980c607f408d8289067209f41bd808301a2122c027804917b209b421f80268107018c0fe821f038e09b410e80e1009220ec041808c833b1494291830704361dfa0bcc179033a073a124c6e3044e1aaa015c005005506a61ea8a4682cf168c0d4888104920eb411381c10d5a0bc44dd816708ae16fa14cc2f90cf609b214bc227088d0a4e313828a851f26b4353825d13750a2e2d289ee850f099c12e803c846b0c5c6b78a731a060564134421f846a087c01842858d4e1a9412e87c0838714940e14281838e2844013421197f62ef4605826c834f13cc5454139827e04e40d341b589b206d2085c3cd0955036610880d9052e042a111c60105e908563798215039102be27781fd015d0406111810084ff181c15b41dd80760772048c1df0121009e28e802684db146401342678a6e009a070c0e1004d038e071802684bb14d401342358ad2009a118c559004d08be2aa80268453154c01342278a5a009a10fc565004d08762048026842f11ac01341fd88d2009a080c60b020102be36f80ae83e71fac00a40f183aa29d2023c4eb008d02460de80f0811f0a64047402d8c1a00b2000c0010121002e00582e883e31b9400a412b857604aa0e2c247038905862d2816083770b140dd40578d96015a0f6cb7b002907565e28014837702840dd41c78a2e009a0e0c51b004d06ee124831e835700145bd400f801e07020d0c00f06190656007826681fb003c07e4003801e000a0c2c00f0969) (ReplayFast.packedGroup 6 0x200c54b85e9098a2e14581865d00ad00960008961123600dc0af8007004a027415980311145009649e8969098a05944018a9712de17a458185491012277441c865f004a228c01888bf00be197402b894b042e013c47880f10f3e0b2c1578397169d015e40587db100202cc2a6803f032e097c09c87ab054601a2012c24d10062a5c49e896912de17a45818a2d098a20e40a081c3004a014415e81e91296197413d877c8063090c18b82d11706292c131807b04ba0a52012c24d042e124c4018a97127a25a44b785e91606152440686fb10162a4451684c51072050402e802500ae0d2c1a4852500de00c423b80b501be0224085405d92d225bc2f4814100a2200c54b8b03101a1bec40489dd1016131441c88f10cba01d403081e9035e1e7c02e80f080a3203437d8803152e014203ac1410fb62a44292806f0b16023c07a4061857a08345594057849a0094196805680a32bcc2d7402f90062a5c4b4800112c2001c49e891b107200dc32f815f00b601840d181d5013a22fc3c9801b0086236200dc4c5100628b45e6880b0fb620245308725026205bc017820500e22c1c5c087ab0e12006a021c93d098a25a4028816506960d24496861900850186003893d000225842628969100628b45e6880b0fb620245308a83123620e401b865f02be23c414d8061008223643928011005e08143d5870900ea180c098816f00e22c1c5c0801b88e6006a03ac06700db064c49640679012205c4018a2d098a18041ce8d6b031e15e45ac4061923623c414d8007127a00044b084c512d2200c5168bcd00b6203437d8801016626e4541883902be252c088854b001e0b4c392801103c607a411e81cf17560dcc2bd8290801f246c478829b000e24f40008961098a25a44018a2d179a203437d880b0fb62a4441c80370cbe057c1268243062e059403081d5117e019c0078525027e332c034832f064d003e4018a970f26003c023c29b101a1bec40089b9100628b454b8273008e025c03a4067815607fc089844a80c324b430c81af00c2228c00f82d115b901864058a91100226e40a080930171015e0e882bd06e10146123831700a1013e37980a10316268200ecb030039011e43c85ae8083085c4154037800203f2014c9ad051e099c41d401d970a078a000c047193600040148c2b003900a64838037003a00040148c9a80770c5c68f4029809e00a201bc01d000200dc01580610466036201bc01500b625cc63b8185000e24f44a58d0710062a0c51684b3003a00043098007127a03fc1138029006e20ec34f88d901ca03840a6810d00ca2f7201bc22704860c5c01d829705f2084c01b402980520e9c05340378c9a29ec01b840b0381007602d8001030a010400a897312d2007446c8143117e015c63b401d80820004003801d1935015e1e8813d0da21e9200ec31704860a5c5c4801d0866098c04280bf013e043c0c6401d852e07e434b801c804b090c01240418aee001c0208015030a20e448d893d12e625a44a588d903da17ec0a486830cde0e7c1678803093e2a0c5fe834e80a7066415c4041852e010400a40519ade08d40ac8c108083001c5c48227062e090c0008185123624f44b98969129612cc2fd86810b66200c404880102d22a5c3fc80b30866098c2d68085018e0334064838d05a222fc5b684450b360ffc2a487fa80671c8411e832f01350006000805a8053089c35640018002005200ec229044e085c0e340018002001c00e8229044e085c014826d05da03844fc402981fe089c10b80510d5a071c13689bb06360bbc1788bd101c6087456080310b4a058406584fa803b00740c28007006500960e48234803b090c18b8001000e08a41138217052e071c136841b007619440ee81f91a06098c27182090049000600a80010052061400388d9123607b400e8973125a195464d894b127a20e42bb804111e2013c16c816703510106342880d0df6200405989b91012205c3fc8803145a181c13f80990cae08e411f82e30e8a1c24571807700820e642098b6d16b1014641d869f01c20a62027c247044e03fc41d869f01c20be42e0822f075a0702000c01500520614003801d009e25cc64d894b000e1a04496893d062e0a5c41d865715ae0bcc170806500f60ca458480011145013e2f282c8807700ec14b4001871e000452a4045830e056a014c029002900ce0d580df029100a6003818503060074340896910062a5c06f85ac804b009418b86ad0486001c04280c70b3610842318651009a076c0584007800a001c0af80470309001e0028015000a001c483402380ce022c05a40078066008c0148643000e06ac03181fd0d5a26ec1d580d28067001c46c4023800a241c0fe805300460144003802303da25a4019880d0df6202c3ed8a9110062a0c029894b002a008c0608961123620e400388d908de018c02b80451146050402788f1048e01fc196874900fa2ed2027c14101260044036804e80a313640038063008a310c028848a80fb0c0c027404589e6069c24589bb00fa011203fc063000e01fc4dd831b074a069c08e407f80c6011407082f880af018c003854904da0384022831913760e9419d405383fa241c02b8007004611bc031807f0a92236400a8839123607b4029896912c224b42698b3d0eae0504300880310162a5c3ed8b85009e311c07b836c809f))) (q (q (ReplayFast.packedGroup 6 0x19412b81b1054209c408b8274801f09e4007401b9936000400b82d70022006c00f83348037006c56b80108037000400b82d70022001c4b08973025a05cc49684cf0c0e114464d8615044a08640bc401791e2004446c800712c225cc41c812d00020d8c4518c23100620245168a830ff2005c45f890701ce1824329896f01ca24b4228802d18b60e3400d893d04b206745f7401b80020c4403181fd00921ab4247883b17b2040c08482fa802f326c0aa8011800e006400b801112d223640038961025a00040a188bf003624b42678002803702a40608002802f001c4b088a309a6000a008c97312d217ec46c8007025a23c401581351006200440589b90fb60524008801700330164001401792d20e344b081fd002e12b40318488802f0e3454b8c67150620e4000836300c6122457084f3125a11441cd801701ee03ba008c8d912d225cc2fd8007025a04d44018a97136600ac0a48a2d12c220e445184d3003224f43928a9716062e14541821b036e1dfc008401991b2001c096802b02920e340fe806301a6123c5ec826d004e10fc4fd401788a217ec112820b05be05c40f282528027000416685870c9a097408d400f80c607f408d80a31076137401c400980021d2c123800901c220ec08d81db050d003610b800c801706f4000832101221ab2004c001066e3352003c0010f0a0024003893d099a228c264892d00b60004188814f0dc6089c124834105b6194422c8289017900260008785193625a44b985fb0026002c00086e30012236400b800f0d0d005e00b82ad0376228a009c96912e617ec003893d0002002401588d90d0e200c54b8a83025226cc1678b11044e3312008c00106c601ac107825503ce0c1a005c00b1935003e4b9800110062a5c6338907117e0afc082400b8012002c4b989690bf6236400086e3001e1a1c1468105120d003e4018a9718ce241c5db88be801725cc004802b000e15dc41c893d129625a446c85fb0d0e200c54b8a2d150604a44d98b03170a01540294009844e0ad4000400780021b8c29d827d03fa0a143c2822103f61a5c3e0828104ed00060028015000e000402c8009001e006402d800b001e00444b7894b0002258448d8839006e0024321815f003606ac46c868510062004405880d145a2a0c05987db0df61c9401f8013096224b400e88bf0cba008c12f8079054607a43f681208047278462b8188803b1894321828a80271a1440080b3007e200c5418a2d0e4a20e42a68013117e197403c82a0803700dc321803b088e027445f852104ce09742fb849f008a00f2008c0370022002200cc217130100462d1860f0e59003e0058009006e00040af891b12c223c40e68803145a004400788d90e4a25bc47881cd100226e414d819110062a0c41c8013117e1e7c03c83310cb60a82009c6430525003e0008961123623c40e68803145a00dc0048643001e0e3429940118002258448d88f1039a200c5418a2d006e00243218c35058e05a41c6800f11b200d418086ad0a4211d2007c47502a6016a005c0071279002600a80370002057c003891b127a25844b484c5001207c40e680dd11e2068c4b7400990161f6c4018a97000e24f40008961098a25a448d8839006e197c0af801d1a8e00240d588d9001625bc2f48b03170a08340f48765001e006c45f80111146004c09988f08027203437d865f0cba0514573865b04bd00464058a9110062a0c51684c500e2088c152400f927a200c54b8839098a202c3ed8d470bd22c0c5c288010166197c4a584b1007e06fc2c4865d0271002e00488d9000206ac003893d12362584262880b0fb6057c00e8d4712d200dc005800f0c0201b2007c93d098a25a44018a2d179a20e4541801103d21c1c1068765101a1bec40488170cbe006c45f81a311e2003c00c8137125a037c6b5814704460fac127857f0405003e4058a9110062a0c262814100462b3c0db818e8017002446c80010356001c49e891b12c2131440587db02be00746a388010166200c5168969107200dc4a58bcd025e002c0ea81a311e204444018a83002207a440081ab016626e400983c10416097a005c93d098a25a44018a2d179a202c3ed8d4710722a0c4a58011025e033c40080b30cbe006c45f81a311e2044467e894b012e20e44018a83002207a40f1880d0df6200405989b9145a24f4009800b07820354583825f0066093c1008d48801300744018a2d152e001c49e800112c213144b4891b107200dc32f815f005e016c5e68165001225bc0128141114600c445f805f0cba196c09c4009800e24f40008961098a25a44018a2d003a00bc5e6805b049a246c40587db02be351c40080b31012298441c80370082252c067812f008623c46228097022233f4018800f03aa22fc1e08b7d0012011c1378cd2805f2004059880913ba200c003893d000225842628969123600dc146809d05660a6c45188f1034604ac4b785e9005e252c06d8495071a037c1db8633003e1172017c217009e085410f402590062a5c49e89690bd22c0c262880b0fb6351c41c858900a2196c0df401d901a1bec4058a9110062a0c5168a97000e24f40008961098a25a448d8839006e197c0af802f12de17a4581805b004a06ac46c8725170a007410681e900361d9438388bf00ce0a944518057129604cc478865d028a2b9c32d823c80af) (ReplayFast.packedGroup 3 0x40158017003622fc483860918ba0c444018a2d1506194c4b785a3001e24f402c801d0c26007c03280230d5a171c0be8286804700a4000831110761a740a580e10219007e000836304ae0db40b4816b033a035c529401d800e004400b801b120e25cc45f88f1025a00ac46c8c5d1012194c4b7800f00b224f440587db100226e440b87f910062a0c516800106221824055896110720d8c49684510cae316c00e86ad0a422ca42c580f9003e0e341cc81a1022a05a40398256803f0f9423b843100e602b200ecc5d10121fe4304845118b6195c40089b910062a0c0148001062220ec34e822501d6052c0708655021a)) (q (ReplayFast.packedGroup 2 0x200c516893d0012258441c88a3004200344a5811101d233f404981c30a96293c1db8011125a184c33a804b009a1812008c6090d02202440b845102020892007c003000200245cc89068017000c005800880070024003801900c603ec0014009800e00440078009120d003e00888d9000e25844b98839025a) (q (ReplayFast.packedGroup 1 0x1400a800500020024001800702fe0252003c97318ee001c00180090016004c483400b8006003c45f88f10016001c02c812d12e6182434088010166) (ReplayFast.packedGroup 0 0x6000437082850c961fc41438a488007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156351 : (runProg 6 (evenMask 217) (s2156351,get4 s2156351 0) p2156351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h21 h37 h49 h53 h54 h81 h122 h123 h126 h181
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u117 := (R u53 Z2700 53)
  have u55 := (R (R (R u53 (R (R (R Z2723 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u61 := (R (R (R u53 (R (R (R Z2725 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2156351 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1116 7),Z1848,Z2661⟩,⟨⟨Z466,Z4010,Z466,Z466⟩,Z1365,Z2150,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R u70 Z668 70),(R Z4084 u29 29),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,Z2271,Z3339⟩,⟨Z882,Z1636,Z2456,Z3609⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3909,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1174,(R u70 Z1947 70),Z2683⟩,⟨⟨Z510,Z4029,Z510,Z510⟩,Z1385,Z2214,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z720 71),(R Z4104 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1520 126),Z2329,Z3388⟩,⟨Z931,Z1715,Z2487,Z3653⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3957,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),(R u71 Z2002 71),Z2699⟩,⟨⟨Z557,Z4048,Z557,Z557⟩,Z1407,Z2233,Z3282⟩,⟨⟨Z758,Z4124,Z758,Z758⟩,Z1566,(R u126 Z2371 126),Z3460⟩,⟨Z981,Z1757,Z2583,Z3722⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3992,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1312,Z2059,(R u55 Z2869 55)⟩,⟨⟨Z616,Z4066,Z616,Z616⟩,Z1423,Z2255,(R u126 Z3305 126)⟩,⟨⟨(R u81 (R u65 Z832 65) 81),(R Z4146 u63 63),(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1586,Z2416,Z3545⟩,⟨Z1057,Z1803,(R (R Z2645 u119 119) u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u55 (R u7 Z1129 7) 55),Z1880,Z2665⟩,⟨⟨Z474,Z4016,Z474,Z474⟩,(R Z1373 u123 123),(R Z2164 u122 122),(R Z3078 u58 58)⟩,⟨⟨(R u70 Z677 70),Z4090,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1506 u29 29) u62 62),Z2303,Z3353⟩,⟨(R Z897 u66 66),(R u1 Z1644 1),Z2460,Z3615⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3917,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1184,Z1952,Z2687⟩,⟨⟨(R (R Z526 u67 67) u73 73),(R Z4034 u29 29),(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1389,(R Z2221 u123 123),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z727 71),Z4109,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1526 126),(R (R Z2354 u45 45) u62 62),Z3415⟩,⟨(R u81 Z939 81),Z1733,Z2541,Z3690⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3971,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u81 Z1257 81) 121),Z2019,(R u126 Z2793 126)⟩,⟨⟨Z567,Z4052,Z567,Z567⟩,Z1411,Z2237,(R u126 Z3292 126)⟩,⟨⟨Z771,Z4129,Z771,Z771⟩,Z1571,Z2382,Z3489⟩,⟨Z993,Z1769,(R Z2591 u122 122),Z3746⟩⟩,⟨⟨⟨Z425,Z3996,Z425,Z425⟩,(R Z1320 u122 122),(R u121 Z2096 121),Z2903⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4070,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1427,Z2259,Z3317⟩,⟨⟨Z845,(R Z4152 u63 63),Z845,Z845⟩,Z1595,Z2421,Z3564⟩,⟨(R u70 Z1086 70),Z1824,Z2649,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2675⟩,⟨⟨Z481,Z4020,Z481,Z481⟩,Z1377,(R Z2169 u122 122),Z3098⟩,⟨⟨(R u7 Z691 7),Z4094,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1511 126),Z2315,Z3375⟩,⟨Z916,Z1696,Z2467,Z3620⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3925,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1194,(R u7 Z1976 7),Z2691⟩,⟨⟨Z532,Z4038,Z532,Z532⟩,Z1393,Z2225,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨Z739,(R Z4114 u45 45),Z739,Z739⟩,Z1540,(R u126 Z2361 126),Z3425⟩,⟨Z952,(R (R Z1743 u66 66) u97 97),(R (R Z2565 u49 49) u58 58),Z3710⟩⟩,⟨⟨⟨Z315,Z3982,Z315,Z315⟩,(R Z1290 u25 25),Z2028,(R Z2802 u117 117)⟩,⟨⟨Z575,Z4056,Z575,Z575⟩,Z1415,Z2241,Z3296⟩,⟨⟨Z786,(R Z4134 u45 45),Z786,Z786⟩,Z1576,(R (R Z2408 u45 45) u63 63),Z3500⟩,⟨Z1000,Z1780,(R u55 Z2600 55),Z3757⟩⟩,⟨⟨⟨Z437,Z4000,Z437,Z437⟩,(R (R Z1344 u25 25) u59 59),Z2130,(R Z2909 u119 119)⟩,⟨⟨(R u6 Z648 6),(R Z4076 u63 63),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1462,Z2263,Z3321⟩,⟨⟨Z863,Z4162,Z863,Z863⟩,Z1610,Z2427,Z3570⟩,⟨(R u70 Z1095 70),Z1830,Z2653,Z3791⟩⟩⟩,⟨⟨⟨⟨Z162,Z3899,Z162,Z162⟩,Z1163,(R u70 Z1940 70),Z2679⟩,⟨⟨Z493,Z4024,Z493,Z493⟩,Z1381,(R (R Z2194 u41 41) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4099,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1516 126),(R Z2325 u125 125),Z3382⟩,⟨(R u81 Z925 81),Z1704,Z2482,Z3642⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3937 u63 63),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,(R u71 Z1991 71),Z2695⟩,⟨⟨Z552,Z4042,Z552,Z552⟩,Z1403,Z2229,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨Z749,Z4119,Z749,Z749⟩,Z1562,Z2366,Z3436⟩,⟨Z973,Z1748,Z2573,Z3716⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3988 u29 29),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1294 u25 25) u58 58),Z2042,(R u55 Z2813 55)⟩,⟨⟨Z579,(R Z4062 u63 63),Z579,Z579⟩,Z1419,Z2251,(R u126 Z3301 126)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4140,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1582,Z2412,Z3509⟩,⟨Z1032,(R (R Z1796 u67 67) u97 97),Z2630,Z3761⟩⟩,⟨⟨⟨Z446,Z4004,Z446,Z446⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2140 u41 41) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z656,(R Z4080 u29 29),Z656,Z656⟩,(R Z1477 u125 125),Z2267,Z3331⟩,⟨(R u81 Z875 81),Z1618,Z2437,Z3579⟩,⟨(R u70 Z1102 70),Z1841,Z2657,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3859,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1118 7),Z1849,Z2662⟩,⟨⟨(R (R Z468 u66 66) u73 73),(R Z4013 u63 63),(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R Z1370 u123 123),Z2156,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u70 Z670 70),(R Z4086 u29 29),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,Z2272,Z3341⟩,⟨Z884,Z1637,Z2457,Z3610⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z3911 u29 29),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1176,(R u70 Z1949 70),Z2684⟩,⟨⟨(R (R Z521 u67 67) u73 73),(R Z4031 u63 63),(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1386,(R Z2217 u123 123),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z721 71),Z4105,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1522 126),Z2340,Z3390⟩,⟨Z933,Z1716,(R u121 Z2516 121),Z3654⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3959,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1249 121),(R Z2005 u119 119),(R u126 Z2790 126)⟩,⟨⟨Z563,(R Z4049 u29 29),Z563,Z563⟩,Z1408,Z2234,Z3283⟩,⟨⟨Z760,Z4125,Z760,Z760⟩,Z1567,(R u126 Z2372 126),Z3469⟩,⟨Z986,Z1760,Z2586,Z3724⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3993,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1317 u122 122),Z2060,(R Z2885 u54 54)⟩,⟨⟨Z622,Z4067,Z622,Z622⟩,Z1424,Z2256,(R u126 Z3306 126)⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4147,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1587,Z2418,Z3546⟩,⟨(R u6 Z1069 6),Z1812,(R (R Z2646 u119 119) u123 123),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u55 (R u7 Z1130 7) 55),(R (R (R Z1901 u69 69) u97 97) u117 117),Z2666⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,(R Z1374 u123 123),(R Z2166 u122 122),Z3095⟩,⟨⟨(R u70 Z679 70),Z4091,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1508,Z2306,Z3357⟩,⟨Z898,(R (R (R Z1661 u37 37) u41 41) u49 49),Z2461,Z3616⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3919,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1186,Z1958,Z2688⟩,⟨⟨Z527,Z4035,Z527,Z527⟩,Z1390,(R Z2222 u123 123),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u71 Z729 71),Z4110,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1528,Z2356,Z3417⟩,⟨Z942,Z1736,Z2557,Z3696⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3973,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u81 Z1260 81) 121),Z2022,(R u126 Z2794 126)⟩,⟨⟨Z568,Z4053,Z568,Z568⟩,Z1412,Z2238,(R u126 Z3293 126)⟩,⟨⟨Z777,(R Z4131 u63 63),Z777,Z777⟩,Z1572,Z2387,Z3491⟩,⟨Z995,Z1772,(R Z2592 u122 122),Z3749⟩⟩,⟨⟨⟨Z431,(R Z3997 u45 45),Z431,Z431⟩,(R Z1321 u122 122),(R u121 Z2102 121),(R Z2906 u119 119)⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,Z1456,Z2260,Z3318⟩,⟨⟨Z856,Z4154,Z856,Z856⟩,Z1601,Z2422,Z3566⟩,⟨(R u70 Z1089 70),Z1825,Z2650,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2676⟩,⟨⟨Z484,Z4021,Z484,Z484⟩,Z1378,Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z4095,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1512,Z2317,Z3376⟩,⟨(R Z921 u17 17),Z1698,Z2469,Z3623⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3927,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1200,(R u55 (R u7 Z1977 7) 55),Z2692⟩,⟨⟨Z537,(R Z4039 u45 45),Z537,Z537⟩,Z1394,Z2226,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨Z743,Z4115,Z743,Z743⟩,(R (R Z1558 u29 29) u63 63),Z2362,Z3432⟩,⟨Z954,(R (R Z1744 u66 66) u97 97),(R (R (R Z2566 u49 49) u54 54) u58 58),Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3984,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2034,(R u55 (R u53 Z2807 53) 55)⟩,⟨⟨Z576,Z4057,Z576,Z576⟩,Z1416,Z2242,Z3297⟩,⟨⟨Z787,(R Z4136 u45 45),Z787,Z787⟩,Z1578,Z2409,Z3501⟩,⟨Z1001,Z1789,(R u55 Z2601 55),Z3758⟩⟩,⟨⟨⟨Z440,Z4001,Z440,Z440⟩,(R (R Z1345 u25 25) u59 59),Z2135,(R Z2910 u119 119)⟩,⟨⟨(R u6 Z650 6),(R Z4077 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1466,Z2264,Z3322⟩,⟨⟨(R Z866 u17 17),(R Z4164 u63 63),(R Z866 u17 17),(R Z866 u17 17)⟩,Z1612,Z2430,Z3572⟩,⟨(R u70 Z1097 70),Z1836,Z2654,Z3823⟩⟩⟩,⟨⟨⟨⟨Z163,Z3900,Z163,Z163⟩,Z1168,(R u70 Z1941 70),Z2680⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,Z1382,(R Z2195 u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z706 7),(R Z4101 u63 63),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1517 126),(R Z2326 u125 125),Z3384⟩,⟨(R u81 Z926 81),Z1705,Z2483,Z3645⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3940,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1213,(R u71 Z1993 71),Z2696⟩,⟨⟨Z553,Z4044,Z553,Z553⟩,Z1404,Z2230,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨Z751,Z4120,Z751,Z751⟩,Z1563,(R u126 Z2367 126),Z3437⟩,⟨Z975,Z1749,Z2577,Z3718⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3989,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1300,Z2048,(R u55 (R u53 Z2818 53) 55)⟩,⟨⟨Z580,(R Z4063 u29 29),Z580,Z580⟩,Z1420,Z2252,(R u126 Z3302 126)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4141,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1583,Z2413,Z3512⟩,⟨(R u81 Z1035 81),(R (R Z1798 u67 67) u97 97),(R (R Z2641 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨Z459,Z4007,Z459,Z459⟩,Z1353,(R (R Z2141 u41 41) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z661 70),(R (R Z4081 u29 29) u45 45),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2268,Z3333⟩,⟨(R u81 Z876 81),Z1620,Z2439,Z3598⟩,⟨(R u70 Z1103 70),Z1842,Z2658,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3860,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u55 (R u7 Z1120 7) 55),Z1850,Z2663⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z4014 u63 63),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1371 u123 123),Z2158,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨(R u70 Z674 70),(R Z4087 u29 29),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,Z2274,Z3351⟩,⟨Z886,Z1638,Z2458,Z3613⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3913,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1178,(R u70 Z1950 70),Z2685⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4032,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1387,(R Z2219 u123 123),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z723 71),Z4106,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1523 126),Z2342,Z3412⟩,⟨(R u81 Z935 81),Z1730,(R u121 (R u81 Z2523 81) 121),Z3656⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3961 u45 45),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 (R u81 Z1251 81) 121),Z2011,Z2791⟩,⟨⟨Z564,Z4050,Z564,Z564⟩,Z1409,Z2235,Z3284⟩,⟨⟨Z761,Z4126,Z761,Z761⟩,Z1569,(R u126 Z2374 126),Z3472⟩,⟨Z990,Z1763,(R Z2588 u122 122),Z3743⟩⟩,⟨⟨⟨Z421,Z3994,Z421,Z421⟩,(R Z1318 u122 122),Z2061,Z2896⟩,⟨⟨(R (R Z627 u69 69) u73 73),(R Z4068 u45 45),(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1425,Z2257,Z3309⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4149,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1589,Z2419,Z3550⟩,⟨(R u6 Z1071 6),Z1820,Z2647,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R (R (R Z1904 u69 69) u97 97) u117 117),Z2667⟩,⟨⟨Z478,(R Z4018 u29 29),Z478,Z478⟩,Z1375,(R Z2167 u122 122),Z3096⟩,⟨⟨Z682,Z4092,Z682,Z682⟩,Z1509,Z2309,Z3372⟩,⟨Z903,Z1693,Z2462,Z3618⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3921 u45 45),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1187,(R u7 Z1965 7),Z2689⟩,⟨⟨Z528,Z4036,Z528,Z528⟩,Z1391,Z2223,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z730 71),(R Z4112 u63 63),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,(R u126 Z2358 126),Z3422⟩,⟨(R Z949 u67 67),(R (R Z1741 u66 66) u97 97),(R (R (R Z2562 u49 49) u54 54) u58 58),Z3707⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3977 u63 63),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,Z2023,(R u126 Z2796 126)⟩,⟨⟨Z569,(R Z4054 u45 45),Z569,Z569⟩,Z1413,Z2239,(R u126 Z3294 126)⟩,⟨⟨Z778,(R Z4132 u45 45),Z778,Z778⟩,Z1573,Z2389,Z3495⟩,⟨Z998,Z1777,(R Z2593 u122 122),Z3754⟩⟩,⟨⟨⟨Z433,(R Z3998 u45 45),Z433,Z433⟩,Z1322,(R (R Z2112 u73 73) u97 97),(R Z2907 u119 119)⟩,⟨⟨(R u6 Z644 6),Z4073,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,Z2261,Z3319⟩,⟨⟨Z858,Z4155,Z858,Z858⟩,Z1607,Z2424,Z3568⟩,⟨(R u70 Z1091 70),Z1827,Z2651,Z3786⟩⟩⟩,⟨⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u71 Z1153 71),(R u6 Z1923 6),Z2677⟩,⟨⟨Z487,Z4022,Z487,Z487⟩,Z1379,(R (R Z2191 u41 41) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4096,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1513,Z2320,Z3378⟩,⟨Z923,Z1699,Z2471,Z3633⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3931,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1207,(R u55 (R u7 Z1978 7) 55),Z2693⟩,⟨⟨Z550,Z4040,Z550,Z550⟩,Z1395,Z2227,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z745,Z4116,Z745,Z745⟩,(R (R Z1560 u29 29) u63 63),(R u126 Z2363 126),Z3433⟩,⟨Z963,(R Z1745 u66 66),Z2568,Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3986,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1292 u25 25) u58 58),Z2038,(R u55 (R u53 Z2809 53) 55)⟩,⟨⟨Z577,Z4059,Z577,Z577⟩,Z1417,Z2243,Z3298⟩,⟨⟨Z789,(R Z4137 u45 45),Z789,Z789⟩,Z1579,Z2410,Z3505⟩,⟨Z1002,(R (R Z1794 u67 67) u97 97),(R u55 Z2613 55),Z3759⟩⟩,⟨⟨⟨Z442,Z4002,Z442,Z442⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2138 u41 41) u58 58),Z2911⟩,⟨⟨(R u6 Z651 6),(R Z4078 u29 29),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,Z2265,Z3324⟩,⟨⟨(R Z868 u17 17),(R Z4166 u63 63),(R Z868 u17 17),(R Z868 u17 17)⟩,Z1613,Z2433,Z3574⟩,⟨(R u70 Z1099 70),Z1837,Z2655,Z3827⟩⟩⟩,⟨⟨⟨⟨Z164,Z3905,Z164,Z164⟩,Z1170,(R u70 Z1944 70),Z2681⟩,⟨⟨Z500,Z4026,Z500,Z500⟩,Z1383,Z2201,(R u126 Z3198 126)⟩,⟨⟨Z709,Z4102,Z709,Z709⟩,Z1518,(R Z2327 u125 125),Z3385⟩,⟨(R u81 Z928 81),Z1707,Z2485,Z3651⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R Z3951 u29 29),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1214,(R u71 Z1997 71),Z2697⟩,⟨⟨Z555,Z4045,Z555,Z555⟩,Z1405,Z2231,Z3264⟩,⟨⟨Z752,(R Z4122 u63 63),Z752,Z752⟩,Z1564,Z2368,Z3439⟩,⟨Z976,Z1751,Z2579,Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3990,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1307,Z2049,(R u55 (R u53 Z2819 53) 55)⟩,⟨⟨Z581,Z4064,Z581,Z581⟩,Z1421,Z2253,(R u126 Z3303 126)⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4143,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1584,Z2414,Z3514⟩,⟨(R u81 Z1041 81),Z1799,(R (R Z2642 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨Z460,Z4008,Z460,Z460⟩,Z1354,Z2145,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z4082 u29 29),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),Z2269,Z3335⟩,⟨(R u81 Z878 81),Z1634,Z2444,Z3599⟩,⟨Z1105,Z1844,Z2659,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3861,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),Z1851,Z2664⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4015,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1372 u123 123),Z2161,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u70 Z676 70),(R (R Z4089 u29 29) u63 63),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1505 u29 29) u62 62),Z2275,Z3352⟩,⟨Z889,Z1639,Z2459,Z3614⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3915,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1181,(R u70 Z1951 70),Z2686⟩,⟨⟨(R Z525 u67 67),Z4033,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1388,(R Z2220 u123 123),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z726 71),Z4107,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1525 126),(R (R Z2353 u45 45) u62 62),Z3413⟩,⟨(R u81 Z937 81),Z1731,(R u121 (R u81 Z2529 81) 121),Z3658⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3967,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1255 121),Z2016,Z2792⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,Z1410,Z2236,(R u126 Z3291 126)⟩,⟨⟨Z763,Z4128,Z763,Z763⟩,Z1570,Z2377,Z3488⟩,⟨Z992,Z1768,(R Z2589 u122 122),Z3745⟩⟩,⟨⟨⟨Z424,Z3995,Z424,Z424⟩,(R Z1319 u122 122),(R u121 Z2093 121),Z2902⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4069,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1426,Z2258,Z3315⟩,⟨⟨(R u81 Z840 81),Z4150,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1590,Z2420,Z3563⟩,⟨(R u6 Z1074 6),Z1823,Z2648,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),Z1905,Z2674⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,Z1376,(R Z2168 u122 122),Z3097⟩,⟨⟨Z686,(R Z4093 u45 45),Z686,Z686⟩,Z1510,Z2311,Z3373⟩,⟨Z907,Z1695,Z2464,Z3619⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3923,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1191,(R u7 Z1967 7),Z2690⟩,⟨⟨Z530,Z4037,Z530,Z530⟩,Z1392,Z2224,Z3247⟩,⟨⟨(R u71 Z732 71),Z4113,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1539,Z2360,Z3424⟩,⟨Z951,(R (R Z1742 u66 66) u97 97),(R (R (R Z2563 u49 49) u54 54) u58 58),Z3708⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3980,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1286,Z2025,(R u126 Z2797 126)⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,Z1414,Z2240,Z3295⟩,⟨⟨Z784,(R Z4133 u45 45),Z784,Z784⟩,Z1575,(R (R Z2406 u45 45) u63 63),Z3498⟩,⟨Z999,Z1778,Z2594,Z3756⟩⟩,⟨⟨⟨Z434,Z3999,Z434,Z434⟩,Z1339,Z2117,(R Z2908 u119 119)⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1460,Z2262,Z3320⟩,⟨⟨Z860,(R Z4157 u63 63),Z860,Z860⟩,Z1609,Z2425,Z3569⟩,⟨(R u70 Z1093 70),Z1828,Z2652,Z3789⟩⟩⟩,⟨⟨⟨⟨Z161,Z3895,Z161,Z161⟩,(R Z1158 u119 119),(R u70 Z1938 70),Z2678⟩,⟨⟨Z490,(R Z4023 u45 45),Z490,Z490⟩,Z1380,(R (R Z2193 u41 41) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z4098,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1514 126),(R Z2323 u125 125),Z3380⟩,⟨(R Z924 u17 17),Z1701,Z2480,Z3635⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3933,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1210,(R u71 Z1988 71),Z2694⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,Z1402,Z2228,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z746,Z4117,Z746,Z746⟩,Z1561,(R u126 Z2365 126),Z3434⟩,⟨Z967,Z1746,Z2570,Z3715⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3987 u29 29),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1293 u25 25) u58 58),Z2039,(R u55 (R u53 Z2810 53) 55)⟩,⟨⟨Z578,Z4060,Z578,Z578⟩,Z1418,Z2250,Z3299⟩,⟨⟨(R u81 (R u65 Z821 65) 81),(R (R Z4139 u45 45) u63 63),(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1581,Z2411,Z3508⟩,⟨Z1003,(R (R Z1795 u67 67) u97 97),(R (R Z2618 u49 49) u59 59),Z3760⟩⟩,⟨⟨⟨Z443,Z4003,Z443,Z443⟩,(R Z1347 u59 59),(R Z2139 u41 41),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z653 6),(R Z4079 u29 29),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1476 u125 125),Z2266,Z3328⟩,⟨(R u81 Z873 81),Z1617,Z2435,Z3578⟩,⟨(R u70 Z1100 70),Z1839,Z2656,Z3828⟩⟩⟩,⟨⟨⟨⟨Z187,Z3907,Z187,Z187⟩,Z1172,(R u70 Z1946 70),Z2682⟩,⟨⟨Z507,Z4028,Z507,Z507⟩,Z1384,Z2211,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z714 71),Z4103,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,(R Z2328 u125 125),Z3386⟩,⟨Z929,Z1710,Z2486,Z3652⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3955,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1215,(R u71 Z1999 71),Z2698⟩,⟨⟨Z556,(R Z4047 u63 63),Z556,Z556⟩,Z1406,Z2232,Z3281⟩,⟨⟨Z755,(R Z4123 u45 45),Z755,Z755⟩,Z1565,(R u126 Z2369 126),Z3456⟩,⟨Z977,Z1754,Z2580,Z3721⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3991,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1309,Z2054,Z2859⟩,⟨⟨Z610,Z4065,Z610,Z610⟩,Z1422,Z2254,(R u126 Z3304 126)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4144,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1585,Z2415,Z3515⟩,⟨(R (R Z1054 u69 69) u117 117),Z1800,(R Z2644 u123 123),Z3775⟩⟩,⟨⟨⟨Z463,Z4009,Z463,Z463⟩,Z1359,Z2148,Z3052⟩,⟨⟨(R u70 Z667 70),(R Z4083 u29 29),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),Z2270,Z3337⟩,⟨(R u81 Z880 81),Z1635,Z2450,Z3602⟩,⟨Z1110,Z1847,Z2660,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156351 ok2156351)
