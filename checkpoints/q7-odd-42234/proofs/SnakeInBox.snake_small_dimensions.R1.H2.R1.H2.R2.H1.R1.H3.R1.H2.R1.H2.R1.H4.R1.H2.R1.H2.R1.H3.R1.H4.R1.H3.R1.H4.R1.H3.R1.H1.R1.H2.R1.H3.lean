import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 123157785346106) (lf 58827831877675) (lf 58827831877675)) (lf 118211393151171) (lf 9445746397716005191840)) (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (lf 15906513101) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 12214902838) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184553) (lf 118761685827734) (lf 111225898279995991730552880)) (node (node (lf 11476967587) (lf 17046839422) (lf 11476967587) (lf 11476967587)) (lf 140200686117023) (lf 53332555767885) (lf 141304358756543))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 1053944579064422562) (lf 136352327729216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147913) (lf 15906676933)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 1387141674337476644) (lf 139654620758136) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14966972619) (lf 68727060930661)) (node (node (lf 1946378261) (lf 16644087928) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 66526426865737) (lf 2072825)) (node (node (lf 95119098552483) (lf 98967321215016) (lf 95119098552483) (lf 95119098552483)) (lf 96718788228421268288241696) (lf 139103322218653) (lf 70927023743041))) (node (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 14227914836) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 57731273269289)) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1515577) (lf 123709085573321) (lf 139104127639725)) (node (node (lf 6375596059) (lf 15301640199) (lf 6375596059) (lf 6375596059)) (lf 68723839311901) (lf 136903762043033) (lf 1040471)) (node (node (lf 100617059377319) (lf 100067638165556) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 123710025162959) (lf 141304358969585))) (node (node (node (lf 1679517) (lf 3440961) (lf 1679517) (lf 1679517)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 1531274456747122708) (lf 140203907735787)) (node (node (lf 53330676293661) (lf 13422960712) (lf 53330676293661) (lf 53330676293661)) (lf 9298010295745849426076) (lf 122610379350171) (lf 1153058409375531192)) (node (node (lf 97318121824393) (lf 105565330604086) (lf 97318121824393) (lf 97318121824393)) (lf 125907571876035) (lf 1843297) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 1876069)) (node (node (lf 663569) (lf 3473749) (lf 663569) (lf 663569)) (node (lf 106114751766697) (lf 16107044966) (lf 106114751766697) (lf 106114751766697)) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405433594008) (lf 53332287348821) (lf 141303419363537)) (node (node (lf 29139809902627) (lf 105563317338136) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 68725987057693) (lf 140754602934462))) (node (node (node (lf 73735) (lf 3359011) (lf 73735) (lf 73735)) (node (lf 7315234859) (lf 117661166649416) (lf 7315234859) (lf 7315234859)) (lf 128106595131529) (lf 7449927719)) (node (node (lf 46731190509587) (lf 3424613) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447589) (lf 16040845519) (lf 68727060930605)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 53332287234073) (lf 2072805)) (node (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744829) (lf 9298167940976408625308) (lf 70926889590849))) (node (node (node (lf 7379454313395251101828) (lf 3424565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 12175256455500821782594) (lf 66527500738633)) (node (node (lf 100615582834835) (lf 3457393) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 132505178579145) (lf 9298240007368016167084)) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 119311307448473) (lf 712759)) (node (node (lf 819750800901554310) (lf 116560312827956) (lf 819750800901554310) (lf 819750800901554310)) (lf 46734143692867) (lf 140202833862815) (lf 141304358904001))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 136904835670185)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297269) (lf 121510599237829) (lf 140203907735727)) (node (node (lf 123705863954585) (lf 14362484822) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 999920078253801626) (lf 1711438235534458940)) (node (node (lf 101716705222821) (lf 119858981978166) (lf 101716705222821) (lf 101716705222821)) (lf 117111747322053) (lf 106390194929471084095537184) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (lf 99135754527527676485861384) (lf 1603340847951945764)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449747535) (lf 68727060930667)) (node (node (lf 120407194820755) (lf 15033475168) (lf 120407194820755) (lf 120407194820755)) (lf 1414164371881812010) (lf 53332287348809) (lf 141303419314353)) (node (node (lf 55528894275619) (lf 123155503644696) (lf 55528894275619) (lf 55528894275619)) (lf 7084410014100092207262) (lf 123709890977997) (lf 70927023841401))) (node (node (node (lf 1122439) (lf 3326245) (lf 1122439) (lf 1122439)) (node (lf 7315365933) (lf 131954818023496) (lf 7315365933) (lf 7315365933)) (lf 7969930299079227113608) (lf 66527500755045)) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091751) (lf 62128917192783) (lf 110016824868412175078228012)) (node (node (lf 12684894365) (lf 12483354682) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 119311441764553) (lf 1876149)) (node (node (lf 8412526040113556504708) (lf 123156577386536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933595545760) (lf 69825498701915) (lf 70926621089889))) (node (node (node (lf 9887797121271134814212) (lf 3359035) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 66528037642281)) (node (node (lf 118209782161559) (lf 3424633) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542169) (lf 8855378520966094717072) (lf 62129856929895)) (node (node (lf 14966579355) (lf 16912539772) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 136903761928345) (lf 17249018089)) (node (node (lf 89464347826477860678582308) (lf 125356405981236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042021443) (lf 140202699612367) (lf 141303956250849))) (node (node (node (lf 1433745) (lf 3375433) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 128657893703776) (lf 35737416605737) (lf 35737416605737)) (lf 7315497029) (lf 1117020815994978472)) (node (node (lf 7969822190145161576596) (lf 1106053) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107875993) (lf 121510330671253) (lf 1144046262788374702)) (node (node (lf 7084274890716363292816) (lf 835601) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96114251522628260181950494) (lf 122060489179290) (lf 14020102025498287898684)) (node (node (lf 128104984289417) (lf 128655075131446) (lf 128104984289417) (lf 128104984289417)) (lf 8412670170696942895236) (lf 141302345490653) (lf 3514795)))) (node (node (node (node (lf 73733) (lf 3424537) (lf 73733) (lf 73733)) (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 59930565189709)) (node (node (lf 981871590655615122) (lf 1089638) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 66526426882073) (lf 8892402629997261095088)) (node (node (lf 55528894341157) (lf 131951596797976) (lf 55528894341157) (lf 55528894341157)) (lf 9371806279240076607646) (lf 139103053766869) (lf 70927023808625))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 12684992683) (lf 117661971955796) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443753096) (lf 62129454243913)) (node (node (lf 117110136283283) (lf 3441003) (lf 117110136283283) (lf 117110136283283)) (lf 104465954168982) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 14832607389) (lf 14362001415) (lf 14832607389) (lf 14832607389)) (lf 35738221977645) (lf 136904298930391) (lf 991335)) (node (node (lf 56628540153895) (lf 131952670539816) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 123710025195735) (lf 141304359002361))) (node (node (node (lf 1286277) (lf 3277119) (lf 1286277) (lf 1286277)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 132506789388489)) (node (node (lf 6715326495144419672198) (lf 3539321) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279119897) (lf 1744981) (lf 62129856897071)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 1558297154291458122) (lf 16712016057)) (node (node (lf 101716168335525) (lf 136351522422836) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 8265145767599913156766) (lf 9482770506746634698944))) (node (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832738507) (lf 1630363545496281130)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 122610110881943) (lf 1974385)) (node (node (lf 1335331) (lf 16643981329) (lf 1335331) (lf 1335331)) (lf 106115691372719) (lf 53332555816989) (lf 1153060608667254972)) (node (node (lf 8560118009301034123400) (lf 139650191573046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 123709622460577) (lf 3211529))))) (node (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 927851487757353094) (lf 9445746397716005126304)) (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (node (lf 106114751783081) (lf 138553766936676) (lf 106114751783081) (lf 106114751783081)) (lf 14832738501) (lf 130857723322570)) (node (node (lf 10404224882845128286226) (lf 12483338298) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184537) (lf 999917878962077846) (lf 111225898279994892218925104)) (node (node (lf 11476983971) (lf 92369177608216) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 68725987057749) (lf 140203773386943))) (node (node (node (lf 1220741) (lf 3440925) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 1387141674337476628) (lf 139654889193596) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 16040714443) (lf 62129722662989)) (node (node (lf 6241394717) (lf 16912523388) (lf 6241394717) (lf 6241394717)) (lf 103366643761306) (lf 48933972287513) (lf 2040037)) (node (node (lf 99517145063587) (lf 100066832859176) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288176160) (lf 8265136760400524181660) (lf 70927023611969))) (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 50033081278531) (lf 66528037642341)) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953558581) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 123709622493385) (lf 1040439)) (node (node (lf 100617059360931) (lf 102266661453876) (lf 100617059360931) (lf 100617059360931)) (lf 13624729795) (lf 140202833862871) (lf 141304358969569))) (node (node (node (lf 1679533) (lf 3473729) (lf 1679533) (lf 1679533)) (node (lf 12819226791) (lf 14630568026) (lf 12819226791) (lf 12819226791)) (lf 1053962173398221003) (lf 136905372803273)) (node (node (lf 84628054252196339615170568) (lf 3416479) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719541) (lf 1531272257522401300) (lf 132507192090831)) (node (node (lf 53330676293657) (lf 14227767313) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808193998979228) (lf 121510733373595) (lf 2072701)) (node (node (lf 128104984289447) (lf 109963377180726) (lf 128104984289447) (lf 128104984289447)) (lf 117111747289283) (lf 53332689952801) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (lf 57729259970569) (lf 59930430971973)) (node (node (lf 1187977) (lf 3490133) (lf 1187977) (lf 1187977)) (node (lf 132503030833321) (lf 16643981414) (lf 132503030833321) (lf 132503030833321)) (lf 1695823) (lf 130857655943338)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405299277976) (lf 48934106603593) (lf 141303419363505)) (node (node (lf 55528088969251) (lf 109961363914776) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 68725718556749) (lf 1153061708313116862))) (node (node (node (lf 188423) (lf 3424547) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 123158724870216) (lf 3288703013) (lf 3288703013)) (lf 128107668971721) (lf 13208364209916567142438)) (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (lf 12685090997) (lf 8781650092566125297862) (lf 68726792429645)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 66526963769369) (lf 2072789)) (node (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728441) (lf 1826911) (lf 70926889525345))) (node (node (node (lf 237585) (lf 3473717) (lf 237585) (lf 237585)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 12175328513094859710530) (lf 66527500738601)) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 132506252353741) (lf 9298226494919463764140)) (node (node (lf 14966595743) (lf 16107233392) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 136904298930377) (lf 2039929)) (node (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 122610245099727) (lf 141304358772929))) (node (node (node (lf 647185) (lf 3457347) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 1117024664621449416)) (node (node (lf 101715631349897) (lf 3539325) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719529) (lf 14832836821) (lf 140203773485263)) (node (node (lf 123708011454623) (lf 14630920282) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 122060556427418) (lf 1711438235534327868)) (node (node (lf 101716168319113) (lf 123157516910646) (lf 101716168319113) (lf 101716168319113)) (lf 125908377215173) (lf 106390194929471084095471648) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 114912455614661) (lf 1603338648727093284)) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449731147) (lf 62129722712141)) (node (node (lf 120409073901723) (lf 15301640197) (lf 120409073901723) (lf 120409073901723)) (lf 1414164371881811994) (lf 66526963769431) (lf 132506789224625)) (node (node (lf 29140078370853) (lf 125354526933016) (lf 29140078370853) (lf 29140078370853)) (lf 9371810785588751548590) (lf 139103322218715) (lf 70927023841393))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 136352864600136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560226109437932765320) (lf 57731273498697)) (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091735) (lf 53331750395977) (lf 132507057873125)) (node (node (lf 14832378013) (lf 12886007872) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 136903762043093) (lf 1745077)) (node (node (lf 8412526040113757855876) (lf 125355600674856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9445602264933595480224) (lf 53332690034719) (lf 70926621089857))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 7449600047) (lf 14362132566) (lf 7449600047) (lf 7449600047)) (lf 129206375243971) (lf 62129453998121)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023605) (lf 8855446076609906966672) (lf 69826572574827)) (node (node (lf 12819095703) (lf 17046683655) (lf 12819095703) (lf 12819095703)) (lf 106115557138589) (lf 9150593986187708924056) (lf 17249018073)) (node (node (lf 89464347826477860678582280) (lf 12080431156) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412161093) (lf 140202699612319) (lf 141303956250817))) (node (node (node (lf 1695889) (lf 3408201) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 7315628109) (lf 1117024664621220008)) (node (node (lf 7969822186296669536392) (lf 1089553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297257) (lf 14832803989) (lf 1080995317913600174)) (node (node (lf 8264866511433774596240) (lf 1187942) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405495) (lf 1810525) (lf 17249050845)) (node (node (lf 6789194545579406164104) (lf 131953610063926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 123710025212065) (lf 3547567)))) (node (node (node (node (lf 172037) (lf 3473689) (lf 172037) (lf 172037)) (node (lf 129205167022243) (lf 12885737536) (lf 129205167022243) (lf 129205167022243)) (lf 119311039013063) (lf 15638241477)) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 138554572243056) (lf 33538930286629) (lf 33538930286629)) (lf 14966989007) (lf 59930565189677)) (node (node (lf 981886983952621714) (lf 15704563818) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 53332287332425) (lf 9445818464107209818288)) (node (node (lf 88253503491431971867082756) (lf 136349643374616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1581121) (lf 121510733455517) (lf 70927023808609))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218155) (lf 119860995244116) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 62129454243881)) (node (node (lf 99516339658901) (lf 3457387) (lf 99516339658901) (lf 99516339658901)) (lf 101167352037526) (lf 101553310987325458780586000) (lf 130307900350669)) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 123709622509721) (lf 991319)) (node (node (lf 56628003266595) (lf 136350717116456) (lf 56628003266595) (lf 56628003266595)) (lf 5033730115) (lf 123710025195727) (lf 141304359002353))) (node (node (node (lf 1417349) (lf 3309887) (lf 1417349) (lf 1417349)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953443865) (lf 51133264076821) (lf 69826438324327)) (node (node (lf 35736342749209) (lf 12080783412) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 1558297154291458074) (lf 16711884985)) (node (node (lf 92919941079177) (lf 138550545711156) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 9371954918371161129118) (lf 9482770504547611443392))) (node (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 15301656676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906480331) (lf 1630362445917274154)) (node (node (lf 32437673631771) (lf 12080021509) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 122609976533143) (lf 62129454063665)) (node (node (lf 2885984291) (lf 16644186232) (lf 2885984291) (lf 2885984291)) (lf 106115691372703) (lf 51133398294605) (lf 2089087)) (node (node (lf 8560118009301034107016) (lf 105565599039546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 141302345441441) (lf 3227913))))) (node (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 12483084346) (lf 58827831861283) (lf 58827831861283)) (lf 963880284776317062) (lf 9445746397715736690848)) (node (node (lf 270353) (lf 3391829) (lf 270353) (lf 270353)) (node (lf 132503030849705) (lf 139653278580836) (lf 132503030849705) (lf 132503030849705)) (lf 15906480325) (lf 130857723322538)) (node (node (lf 102815008792731) (lf 12885991488) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 122060220711062) (lf 141303419363565)) (node (node (lf 93469629776035) (lf 98966247473176) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309471) (lf 53332555767837) (lf 140754603065566))) (node (node (node (lf 1351813) (lf 3490077) (lf 1351813) (lf 1351813)) (node (lf 3288703019) (lf 139650862661696) (lf 3288703019) (lf 3288703019)) (lf 128107132035269) (lf 7449944167)) (node (node (lf 46730922074131) (lf 3375461) (lf 46730922074131) (lf 46730922074131)) (lf 1387139475112755220) (lf 14966972615) (lf 62129722662957)) (node (node (lf 85837127663781805736280084) (lf 17046741118) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466155389082) (lf 66526426865689) (lf 2040021)) (node (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268019740704) (lf 9298167940976811278492) (lf 70926889590897))) (node (node (node (lf 6198790635083801870468) (lf 3375413) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 58829979639883) (lf 62129454227529)) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 132506252353743) (lf 132507057823917)) (node (node (lf 10805829787) (lf 835591) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 136904298930389) (lf 843863)) (node (node (lf 783718705347707014) (lf 105565196386356) (lf 783718705347707014) (lf 783718705347707014)) (lf 111063963566275) (lf 123710025162911) (lf 141304358969537))) (node (node (node (lf 918828892453732484) (lf 3506497) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 136905372803241)) (node (node (lf 84628054252200188107210760) (lf 3441021) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974313) (lf 1531274456545656852) (lf 132507192090799)) (node (node (lf 87046200935750735069642768) (lf 14228267092) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 122610245001371) (lf 68726792364093)) (node (node (lf 128105521160359) (lf 116560447045686) (lf 128105521160359) (lf 128105521160359)) (lf 125907840311491) (lf 53332555735073) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (lf 99135754527527676485877828) (lf 59930162274341)) (node (node (lf 1319057) (lf 3539285) (lf 1319057) (lf 1319057)) (node (lf 132504104607917) (lf 16912449638) (lf 132504104607917) (lf 132504104607917)) (lf 5436465227) (lf 1941613)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 66526426882133) (lf 141303419347177)) (node (node (lf 29140078338083) (lf 116558433779736) (lf 29140078338083) (lf 29140078338083)) (lf 140200551833775) (lf 68725718556701) (lf 140203706269886))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 119311039013001) (lf 1908841)) (node (node (lf 29139004497941) (lf 3506533) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 1712209) (lf 68726792429613)) (node (node (lf 14832345243) (lf 12080701492) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 66526426767385) (lf 2072757)) (node (node (lf 8412490009117514285188) (lf 117659019165736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7121298999747529801888) (lf 53332690034775) (lf 70926889525313))) (node (node (node (lf 368657) (lf 3506485) (lf 368657) (lf 368657)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 57731139051561)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 132506252353737) (lf 9298240007367613317292)) (node (node (lf 10671579287) (lf 16643981319) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 123709622395033) (lf 8121032761)) (node (node (lf 57727649128485) (lf 119858847760436) (lf 57727649128485) (lf 57727649128485)) (lf 46734412128323) (lf 140202699612375) (lf 141304224751841))) (node (node (node (lf 9961593105864873607174) (lf 3178821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416622125) (lf 125359358771296) (lf 35737416622125) (lf 35737416622125)) (lf 6241787981) (lf 1117024664621449384)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 14564368581) (lf 140203773485231)) (node (node (lf 123708011454621) (lf 15033573472) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956091) (lf 999920078253801626) (lf 14020102025498287898684)) (node (node (lf 128105521160357) (lf 125356540198966) (lf 128105521160357) (lf 128105521160357)) (lf 7822338331541218279556) (lf 106390194929471083827036192) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082649251) (lf 117660629778496) (lf 102816082649251) (lf 102816082649251)) (lf 119310502125765) (lf 13134568226422339960868)) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989319) (lf 62129722712109)) (node (node (lf 120409073868947) (lf 15301910628) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272302936090) (lf 53332287348761) (lf 9445818464107210014928)) (node (node (lf 55528357437477) (lf 10201382936) (lf 55528357437477) (lf 55528357437477)) (lf 9371810785588751548574) (lf 123709890977949) (lf 70927023841377))) (node (node (node (lf 1368199) (lf 3424553) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 8560262138234951729288) (lf 57731273498665)) (node (node (lf 99516071190675) (lf 3359083) (lf 99516071190675) (lf 99516071190675)) (lf 105015642742935) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 12684861589) (lf 13422878792) (lf 12684861589) (lf 12684861589)) (lf 68723570860077) (lf 119311441764505) (lf 1135043460841767092)) (node (node (lf 1368103) (lf 11275124776) (lf 1368103) (lf 1368103)) (lf 9445602264933327044768) (lf 69825498701911) (lf 70926620958785))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 129207314784459) (lf 66527500509225)) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (lf 31339638497305) (lf 8855446076609906933904) (lf 69826572574823)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 1794139) (lf 17249018041)) (node (node (lf 89464347826477860678565896) (lf 128654940913716) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505183301) (lf 140202699579599) (lf 141303956119745))) (node (node (node (lf 1302663) (lf 3457353) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 136354475212896) (lf 62126769446957) (lf 62126769446957)) (lf 14027432139) (lf 1925227)) (node (node (lf 7969822190145161576584) (lf 1187973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297241) (lf 14295802005) (lf 9372026984762365821102)) (node (node (lf 8265006124671624773776) (lf 15704662122) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 53332555817045) (lf 17249050813)) (node (node (lf 8560118009301034123428) (lf 136351656640566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172896167501956) (lf 141302345490649) (lf 3383707)))) (node (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 837765199746654370) (lf 128655746220096) (lf 837765199746654370) (lf 837765199746654370)) (lf 114912455614601) (lf 15638241445)) (node (node (lf 10403111059) (lf 3408225) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 139654083887216) (lf 31339638464533) (lf 31339638464533)) (lf 16040730831) (lf 68726792478797)) (node (node (lf 1286173) (lf 16107217008) (lf 1286173) (lf 1286173)) (lf 104466222637226) (lf 66526963769429) (lf 9445818464106941382832)) (node (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356228145) (lf 139103053766861) (lf 70927023808577))) (node (node (node (lf 79790579942186610048679940) (lf 3309867) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 50033081294923) (lf 66527500755017)) (node (node (lf 117108525703317) (lf 3539307) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552431766) (lf 101553901283135817486237712) (lf 130307900350637)) (node (node (lf 2214846491) (lf 14630838362) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 136903762043081) (lf 991287)) (node (node (lf 96218610196643) (lf 138549740404776) (lf 96218610196643) (lf 96218610196643)) (lf 1450199766641705027) (lf 140202833862875) (lf 141304359002337))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023593) (lf 48933972254741) (lf 61030076833871)) (node (node (lf 53330676293663) (lf 12215001142) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697948) (lf 12765570287955624935450) (lf 141303956185305)) (node (node (lf 128104447402149) (lf 139650057355316) (lf 128104447402149) (lf 128104447402149)) (lf 112713432342723) (lf 9371954918370892693662) (lf 9482761497348356702400))) (node (node (node (lf 1695903) (lf 3293515) (lf 1695903) (lf 1695903)) (node (lf 97318524526761) (lf 128658162139236) (lf 97318524526761) (lf 97318524526761)) (lf 14027432133) (lf 131407546245323)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 122060287959238) (lf 111225898279995991999184976)) (node (node (lf 1306066984232058915) (lf 16912621692) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200686117047) (lf 68725718605909) (lf 141304358887647)) (node (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 9445746397716005191888) (lf 3178765))))) (node (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 963883583311200390) (lf 9445746396616225063072)) (node (node (lf 401425) (lf 3424597) (lf 401425) (lf 401425)) (node (lf 132504104607919) (lf 15704342630) (lf 132504104607919) (lf 132504104607919)) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 13422862408) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405433594024) (lf 1777753) (lf 141303419363561)) (node (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 68725987057741) (lf 140754603065534))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 3020251173) (lf 116561655005256) (lf 3020251173) (lf 3020251173)) (lf 128107668906181) (lf 7449927751)) (node (node (lf 29139004465171) (lf 3391845) (lf 29139004465171) (lf 29139004465171)) (lf 11363464596172608667668) (lf 16040714439) (lf 68727060930637)) (node (node (lf 10805813403) (lf 1105937) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 66526963769417) (lf 2039989)) (node (node (lf 125905692565667) (lf 105564391079976) (lf 125905692565667) (lf 125905692565667)) (lf 96718788228420168508112928) (lf 9298154428528259072156) (lf 70926889590881))) (node (node (node (lf 7379382255801213173892) (lf 3391797) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979607107) (lf 62129454227497)) (node (node (lf 84023517546408279781031942) (lf 3408241) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136309) (lf 123709085556937) (lf 9298240007368016167116)) (node (node (lf 10805829783) (lf 1106022) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 123709622493337) (lf 843831)) (node (node (lf 819750800968704134) (lf 109963242962996) (lf 819750800968704134) (lf 819750800968704134)) (lf 1613893) (lf 140202833862863) (lf 141304358904033))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 5436448843) (lf 132506789159081)) (node (node (lf 84628054252200188107194376) (lf 3473789) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107974297) (lf 12544200349672429617172) (lf 140203907735759)) (node (node (lf 106113677910169) (lf 14362001425) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 122060556427466) (lf 1711438235534458972)) (node (node (lf 128104447402121) (lf 117659958689846) (lf 128104447402121) (lf 128104447402121)) (lf 125908377182403) (lf 106390194929471084095537232) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485877768) (lf 1603340847951945796)) (node (node (lf 1450129) (lf 3359067) (lf 1450129) (lf 1450129)) (node (lf 132504104607913) (lf 17046683750) (lf 132504104607913) (lf 132504104607913)) (lf 6376005711) (lf 62129722712165)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455803985946) (lf 48934106603545) (lf 141303419314385)) (node (node (lf 55528357404707) (lf 117657945423896) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833759) (lf 123709890978005) (lf 2105473))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 4094009381) (lf 13422608456) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769540) (lf 62129454243941)) (node (node (lf 46731190542357) (lf 3539301) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 53331750412361) (lf 110016382146554406048989228)) (node (node (lf 10805813397) (lf 12214919222) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 123709622509781) (lf 1876181)) (node (node (lf 8412526037914533249156) (lf 119858042454056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9445602264933595545776) (lf 53332690034767) (lf 70926889394241))) (node (node (node (lf 630801) (lf 3522869) (lf 630801) (lf 630801)) (node (lf 4228243499) (lf 123159664394326) (lf 4228243499) (lf 4228243499)) (lf 129206509478091) (lf 66528037642313)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542185) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 12819095707) (lf 16644104312) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 136904298930329) (lf 13872528070709319761976)) (node (node (lf 57727649128457) (lf 123157382692916) (lf 57727649128457) (lf 57727649128457)) (lf 55530505150531) (lf 122610245099679) (lf 141304224686273))) (node (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 15033221216) (lf 62126769446959) (lf 62126769446959)) (lf 7315529805) (lf 1080992018976014504)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184567) (lf 14832804037) (lf 1144046262788374734)) (node (node (lf 123708011454617) (lf 15302008932) (lf 123708011454617) (lf 123708011454617)) (lf 96114251527134608588390430) (lf 120960977551514) (lf 1711436585126035516)) (node (node (lf 128105521225897) (lf 12214648886) (lf 128105521225897) (lf 128105521225897)) (lf 8412634141899923931268) (lf 106390194929469984315408416) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 123158187999296) (lf 129204361715875) (lf 129204361715875)) (lf 128106595147973) (lf 15906709733)) (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 139653681234026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027448523) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 835589) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559963) (lf 66526426882121) (lf 9445818464107210014896)) (node (node (lf 55528894308389) (lf 128653061865496) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751483038) (lf 121510733455565) (lf 70927023841345))) (node (node (node (lf 1630343) (lf 3457321) (lf 1630343) (lf 1630343)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769480) (lf 66528037642343)) (node (node (lf 117108257235091) (lf 3391851) (lf 117108257235091) (lf 117108257235091)) (lf 104465954168998) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 14832345237) (lf 14228185172) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 123709622509769) (lf 1040505)) (node (node (lf 56627600613411) (lf 128654135607336) (lf 56627600613411) (lf 56627600613411)) (lf 9445602263833815416992) (lf 105785658228184424395685918) (lf 70926084087873))) (node (node (node (lf 1679505) (lf 3522875) (lf 1679505) (lf 1679505)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 118209782210711) (lf 3506553) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119913) (lf 8855446076609772716176) (lf 62129856897103)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 51133398212635) (lf 16712016089)) (node (node (lf 97318121824421) (lf 131953475846196) (lf 97318121824421) (lf 97318121824421)) (lf 55531042054213) (lf 140202699579551) (lf 141303419248833))) (node (node (node (lf 1433735) (lf 3490121) (lf 1433735) (lf 1433735)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 13758980293) (lf 1630363545496281162)) (node (node (lf 7969822190145161560200) (lf 10201636888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703145) (lf 990910679573102740) (lf 1144046262788145326)) (node (node (lf 8265006124671624741008) (lf 16107315312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117051) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 8560118005452542083208) (lf 138550679928886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 141302345474265) (lf 3178761)))) (node (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 84672462880915) (lf 3440993) (lf 84672462880915) (lf 84672462880915)) (node (lf 33538661720085) (lf 138555109113976) (lf 33538661720085) (lf 33538661720085)) (lf 13893198023) (lf 68726792478765)) (node (node (lf 2214830107) (lf 16643981317) (lf 2214830107) (lf 2214830107)) (lf 104466222637210) (lf 53332287332377) (lf 9445818463007429755056)) (node (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 96718788228421268288241712) (lf 139103053766813) (lf 70927023743073))) (node (node (node (lf 79791760533807327459983364) (lf 3440941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 50032947060803) (lf 66527500754985)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104465886920854) (lf 114912858317001) (lf 139104127639757)) (node (node (lf 4228128799) (lf 15033491552) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 119311441666201) (lf 1040487)) (node (node (lf 100616656707747) (lf 139649252048936) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 123710025195679) (lf 141304359002305))) (node (node (node (lf 1417373) (lf 3408193) (lf 1417373) (lf 1417373)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 1531274456747122756) (lf 61030076833839)) (node (node (lf 35736342732825) (lf 12886089792) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401632412) (lf 122610379350219) (lf 141303956185273)) (node (node (lf 101716705222823) (lf 102266795671606) (lf 101716705222823) (lf 101716705222823)) (lf 117111478853827) (lf 9371950412022486253726) (lf 3162371))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 131956697071716) (lf 106114751783085) (lf 106114751783085)) (lf 14832771277) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 12214255621) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 122060287959190) (lf 111225898279995991999184944)) (node (node (lf 11208532131) (lf 17046683665) (lf 11208532131) (lf 11208532131)) (lf 140200686117039) (lf 51133398294557) (lf 141304358887615)) (node (node (lf 32438747504683) (lf 117660227125306) (lf 32438747504683) (lf 32438747504683)) (lf 118211393167559) (lf 8302034753247350751392) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b463b486c991c2231a362c325063a04ac56846c38d8a1b0a363c6c700c61b2260dc27900da201c4204c198c8e2e7a60bcc170e861d2452e4c1793ce1d044fc4395951e1d045294393872a01ec1c941eb83da07ac21c43a987560ea415b435980c2018c1ac4c1589721b4431c86910df9304e28484de98230dec06682b8940f281c1968a1c981f1ebc5e74c0d93a61d1c4e04c0b92321d1c4804c098e8e268a442c8e3110a137a592c0351649301e37483890f0d301614286e90e39300e28d8b9a9803065c1eb8be897ff0e3c3c44bfd8e8e27b25fdc38f0bae1e225fcc19715f62eca5fbc94f01012fd60a9850497e71d1c4f24bf18e8a2902403c8db100d2bee57d82a097df0f042304bed8e8a29425f5c78d0f0a0ddc3ee4be989be22ac3094be7870e0afa580c62f07ae103458084de97cb1ee43c24be38d2e1d9a5f0c2770e052f7e317860e97bb1a841eb8bdb8ece2cb426f488791a6221a5ecc7ab0c8a1d9c5ebcab30c2122a646988a89033234c40c4ba18c6a2e825eac011013a219a5dec6a116d92ed64af8bbd17692f4e2968b1297531f0c5d44b1396261d3a5e8c52d0e9d2f3e19e876a9193232c4644bcd89721032581c4e11117222c58182a29017202c03648d182c61ed42f488d10e9d2f2e3df8b429143228c4504bc98d221d9a5e3c011022a219a5e2c68f0c212f0e574867897830f7c3354bbf8d42183a5dec7c5011e02341be82ef07692eee193876a97730ccc3b5497592ea1b8438d4b898306087a029c05317112ede475884f0541014e0298ba8967f17a43b588e11139149e3d884b90a4e179a2d1c6ff0d9e1e1a02bc0d1167d014e02980570b8617342d2872b0b452ed63a3895c9767065c30845a380ae014c5c48ba90b8617342d14bb18dee1a0a5d7c68d0c1d2eb628f81630bd12eae28d84b90bcd2ea64c08ba78e7e25ca459c8d311652e960cb82a115f62bca5d1c2a509ba184a591c0d101e9234659188d09743065c3094b9f84ee1bfa5cec7ab0ecd2e6e1eb84de97330bcc15d486788c215c23f9c7f310cd2e5e596876e972b12e43d5870297271dbc559cab311512e463db84b90e052e3e1ea860e971b1ea45c5c6970ed11a6634c83d90c1d2e264b48b878e8a25ca5c2c15f015a03823f1c8dd0fc51ffe3ff806c845f08bc11583a6970702b41514b818162138a5bfc73912f52df6169832905412dee2ba84de8ffb1ff40284b798e422daa5bbc72516d52dd63b587ed91ca1fb442482a296e71c8c5b54b71816213825b7c64916db0f5c30747e1960e183a3efc7e10fbd2dae4bd8b698e7225ca5b3c0b105452d961eb860f16c722ac26f4b61840208142ad855901fa0404223844115952d7e0cb8b5d15f618425aec0b1032e0b54152487991b621e21aec3c108ee0fca1adc35d00be0d6a1aac35706a92d6e17582b696b31e143c4838115cd168624380650b421b2a5abc48307d92d56536853914a12d4e5a98a2b0a7228a25a9c53d0a96293a5a8c48307e52d3e528862f14a5015602a805701221b2c38f4b4d85aa00ec0734b4b94ba14cc5254b49969228bc32689b4969318cc31a89a8883713fc20d850495a7167c5694b4786fe1ba43c54b458dce130c38e4b4386fa1e225a0c54d0c092cfe29a8500967b1c7c12d8714967706fc15d4875919621d259cc1fb04ae07da408c6e115c91fae03687eb10212cde1998312966b2214471889c96670efc20146c38d86019241ac8d310692cc6597876a96230df45884b2f95662122596cab3110d2cae1b982b896530e1c18f4b27908e205a592c26301012c8e3f6889e9643217c423c8e3108d2c7e2dc84fe90a3007400d872710a1229e47188a6963b235c40ec8a310392c6e3f688d09043236c4104b1991a2234c4304b178d4218bc3084837865a1daa3f7c7ef106d2c562e5845b0ae12c4e46788e191c62382588c2e305712c3e29785c309fd2c362c7856a909f1fcc4274b0b86020a3c0fc435586aa0192584c8e3108e0a923f8c7f111152c1e27188ab9156232c4444b05854a222c581c8a310992c064398aff91c6221257ec61315f72b5c4254af98b9a141247dc5770ed5214615288fa8feb1fd442848778fe221da57bc5310a012bd617482ba91630ccc1504845908a23b44584af387ae184a103c24b040d2bc643c88db10d92b9e2538ae695df086c3454aed8d1e19e2575c6970ced2ba646f88b591da22d2573c26701012b963e0878495c711ec2b7432184160c82570c6e715bf1eec3c24add914e238c4674adb8716175c3c64ad9822a15aa56bc7ef11552b5628384fd154d2b26000819915912b4e2ce806495a31a14345824508f60192567c263030920263dc87888fff20243f2c0510fca1ffa566c6d114dd1f7e3ef800095970004564c0510fbe236c3fe46c1900e236c44046bf8d821afc0324ac788b62b162e8856695870d1c18f4ac18d422afe19e8768957b1e4c3cc8a770e4229d255dc3fb08ae0f1255cc00100da1f8c46e8808956f20240364ab581f2028404f4ab38fda2392558c3c10d052abe0688500955b010c0fb451785a62782166c2cd149e149c51442cd8a26145c51542c7858e0b344e24aab95522a04545862f15312aa65548a7b0c6e29fa554c6310c862a22553caa7155228e42898a3c955314742868a4e954f291c52c850914e92a9608b800300c9) (ReplayFast.packedGroup 6 0x1a8c25b86fc995712845f74b0581622c146534ca9897214a42f34ca78a3e2dc2652c971128a1ffa31fc63f14f5328e29a8ca181a213fa64fc4b30bcd32760e6839e993709dc1cf4c9981a20ae264bc32f192b064c1504c9385de285a648c2f5132d323e59a84de991b323451e850b145532362848511144d322e2ba84e0991309dc167839e990f1974517496b92d60034004800b10ad321641288b516c219e2640cc8114ba320e39f839499031d0463fc745151d16062c08c7d87b2137a51dca3d147616b451c49a198fa0b7416989a098fb269c16b89c498f70ca44874c7994ea15dc5334c778baa175c0064c758936129421b4c7384361b12638c4b709621ffa211c423084e1c6261fc8a30e7a233261dc15102312fe6130826503092d5e03f84a10d1608ec10e4acd806e00cc2804ac182c617aa4aac0d90a0125463a1894f8e7e27ba4a1c94312972a5c34b8a8492931b4433b494782a2045a4a1c60f150924fe34b860e926324c4548869714fd24f6547893b8e8e27e249bc15501b524a61f484308a27144c4944935959a29c2499c6470ca22a02023c08b008d0b2616489a30596260a164c2db0592261a498c6910d4229f2289c513149e14644c8492f81aa0ae2289c5130a56263a496c8c30a262372495cbb90ece1a844e8492994ea296428a899a92370ccc350891b165e1da2493c061022d248e341823b0d9923be0c088ee9237065c458490f859e065c150490187ce23ce22e83c484771a0c11d868a91e3058c16d83a691df08dc0d54195832a1842476c63517f1238e3d68ac0802b247400a48dd921a23b246dc90911c5234e48288dc919b240446d48cb9246234a461c9111199228e49088ca9133249446148959236228a448c9071131223e47e889490fb23dc448487b9232223a435c91510f921a647c887a90bb240c4354857921e21a2040c8f50101020e479885c806300840184017802e215a024c02516ad011e0108048808b008402240418042011a014c083005100f6041803c807f020c0204029805200fa01ec029007901060148040810323c4040400d801a0202005c00b010100260048080802b252c00a48ed92760052471c93700292376499801491b724bc00a48d392a20052466c93f0029232e4a780149187255400a48a39292005244cc935002922564968014912324a400a488f928e005243ec943002921ee495801490d724c400a4869927a005242ec927002901de03b801480eb01d400a4037806e005201ac035002900c6018801490af23bc00a407980f20052019c0330029014642e805090632174418406d913201b2000c8990001214e44c887c9003230c40047e7919a1f9a416c8cd1059205646688148ff723343fd483f91ba21ea41dc8dd107520e646d88389027236c409417d91a605f2415c8e3112120a64718852901b23b4406482591da223a411c86910ad207e434881e824b228c092480f914622521dec8cb10d60ef2119c83f046505f6415817c901b20a40be4125904a0492402c823024901b6407806c900320340364051900a01423f4c80100a100063f480008fcf1f9c0004ba58c9a2e925ecc6a117b12d963198b64977b18e45de4b59806e2d6260ac7ab18292e161688b8480ab023c02a4b47860a30fa13dc635176509e63e48b46810f021c13d4165810a05920cfc08704f1067600e819e833700740cd40c7803a0672015c02b018d0f6e00f83da8977022425d403f803200fa01ec019007912f604484bc808300640204b57846e30ea599c03716652d460138b56957b009c5a844d581221352203c037080d101601b8404880700dc20143f1804e0fc2024c0310091135e04884d6899f024426744d38122134a268c09109a102fe01180be8183008c0604293811e0a4a148c08f05210a5e0478296844b1e7c55e4171811a05c20bbc08d02ed01160188044808f00c40234207844a081a0b9c08d02e52b9e01b8ae681b300cc06c40db8066036a0e3c035038d037601980dc87db009c1f640c38046030a14ac08f052906ce01281b282eb02340ba41c9806a07220e2c03503890fce01383f287df009c1f743f5804e0fd20d8c025036106b601281ac835f00940d741ab804a06aa617c08d185d30f60118c3c97df11dc5f7435d804e0d72637c53909f931b60b182d1074131ae09c85a918d3018c1b14c67808603d2632c45b0acd318e22d868898c3116c3414c5f8952126c38e4c478e2e127438f4bf397e60dcc4f28377188d317622d84aa9177232c45d4c5b808603da424c8d3109122de47188b698b3049c1d84c5782a20c7a62ac6b70d720192403c80700d9314e11d821e98a3170c3c44c4f8b120d143b54c4d815a0d14151480380a222644014c4b8d221da2624c577147517e62fc871e95a32b4437e4c478e86292a3f1c7e3000131162b98566988715dc5e44c4184320c7261fc6690aa21d8261ec09b0252030261dc181036130e60c1831c986f15dc3b34c218d9e1e325f9ca4118422fca61ac6690a7a1d82360c4bd0d8201b2619c21b063930c62e6878c985f05140938172984f292c611c73f1481308649b896505d62cac15b8a411842291c0e08c23184d30b63a28a3898571f54614c6690ec1308e3e28c22984f1cfc5254c2588b20f12611c7870f1212a40aa808098431ce45204c1f8fae133438e4c1d8dfe)) (q (ReplayFast.packedGroup 6 0x37ee2a08d649abb00140018007058235d44908727111e357448282cf05a223e447b887b1bf6380a702c669112137ee6058059004600841c78dfb056a03b470280f29bf7016c010802503e607dc3328dfa9c07302c15c80d11bc935761608d751242302c1be82b91c06302c1be80050006001c393888f10fa0b546ae88f89bc700146f14e0989520202703c58309bd38162a781749abb001c001800510f635746f24ddf8f82377a6aecc0b05820adc0e082b9000a000c0038727111e034406b887d01020b442ea8d5d11a5380e0688d5a9c030c9c2c1876a9bff159c25486829bfb1bac2e8878c9bf7096414a4df9800e001400187231afd37de3c687070f1137d6492837d18a137ce068853b163d37c61c6838f010137be3c78c0b000e001400187b30f321ec4469892512222f2c1be8d790b92170c3c38265056e0afc17680da9bdb302c02c8be50f12099c379838f093a05c43024deb870e379a6f4c2630389379e39f89249bcb1d144864de384ca07126f0c277067a30726efc7c51ad53776470885e9bb7071415f4dd98f920df43c34da18a0e001c0028003121a24b428c8da111ed123e2f7848f0979375e3508b6e9af3171c6bc4db9800e001400185250a1a23dc46e8db90b8635b43c24dd58afa1daa6e9c57d09c1374613b8dcf89721c0264ac339192937361c4831c9b970ce4150822b073d37263d785831771371e37087dc9b8b016401180210a6a370e0778d4709fd370610c83249b7f1ce44514dbd8f6a36ee3908920807b33e401e4db98a76008c0108169019e03ba6dbc25d0d0936d610c8389064936ce10f8322998b064c6624cb3867632ca6bec0270042199c6be4db1804e008c27b4daf867a02c42c1851f160536b613083249b3f198c6cf44e78a46139a5cdc0b1173536ae24f85049b33153c6cc4da98fa6198c3b04da7832e36963268af29b471fb43b44d6f8cca35ba354c3430d51368617f8d0e9b3f009c01084cd0a6e10e26cec5ef01ce12e401f4d9b8006001c002872b11b536661818d0e9b2f001c00280030a72153c2a5890d10fa241c1eb888a9b2b162c3b34d0f804600846874d938a9e343a6c8c3bb0891359e3df8d669b1f044c2b886810649347e0588d1e9b1b096c1494cb786d632da6c5c7bd0f09362629f84fe9b0f09ac25687029b0b16f43c44d8383820de415e4d818e6e24926bfc8a30e7221ea6b7c021004a35ba6bec4cd087135ee2e38ae09af317240404d77914635d639c89189ae71cec4864d719aca23726b7c28f03f535b637486e701012e6e0cb8b9b054935ae02d8021004a07dc0fd825705292e8600380050006199443d8ba110d135a63e18d589acf1e1c2eb85d506fe02026b2c023004233226b1c19719a624626aac6571aaa24526b0c73f10f51f861eb87e09abf065c3238277011a21841cf4b7182c62dc459a85e89abb1f143c44d5b9aa224326acc9251aaf1cfc48c4d55800e001400186650cc621a45d289069aa70f641e88aca9aa3001c00280031a9f1d1443d4d4d894215ba6a5c14f0721352620185049a8f052c0ba46ad8d5a0cfc3b84d458332184235dc6bd0d7601926a1c06100be1b2a6a0c663087134fe2ba8ca69a7b1acc38a488b8a1e02c444584e29a77133421b4d39877e101a69bc50f16e134d618f8239064934ce13b86510e0134c60cb808c9a5f191c369860f1a5b306467dc8a7118d12ee25d8cfb110534ae1a0815f074d34a60a581709a4f0e1c18e43db88d20f6a692c96d001600244614d238ad615c409c847900c92b260c88ac89a430d0c3568768892b00bc3f2849496b32d6427e4d1f866615f45814d1d8f96314268dc14d01b1125624a8143156d346605182a29a2f0cf41688849054134563308d13808610d2688c00b001a00ca687c16f01ed34360bd82270411190e32189b29a171c943918a3e9a13208c4754d0782de18025b3c2d116cd341620b83bf07dd2f16323819717890236454861080a73414046809100a6181a682c08d0122181264dc68f0c1d15ee2bd84de8b130b5c1678a208b0f0ca464d4335866a16243fe85870d4e1d9a2c4c589066e1daa19ac3350d531aa43b44d03878e304a680c2db02c60e9267fc53f194133f61e0847707dd33ee0ca87e499f31fec3f44cf78d4e1bf267acb2f177133ce16a8b6699e309cc35486fe99df022404285ea98e302246384ca5922e3292590c2d1164133b6412889a99130ca46444ce999d2159a675c57919d51a4e1948c6c896b12d434986fc99d703f42ad4ce982a215ba673c5ed08da17a2672cca11329338e0e182b6817f04a404d80be99c320a442f4b838786127c201433186622e0a66fc5070a3a2a9c650899a84530cd43b4822906213376356819499b711d42674cd98792137a66bc32d02c60e824adc95b00120034005888e9893160c6244cd585da3262669c6350c2533460058868999f002c4514ccd91d2332e45085e8993f161c64f4cc981a203ca663c2a1192e33160c48aca998715046504cc1815613821e6c807156e1ff41e687e29737213440e87f1109621d4058851f00760f5c5cd8b4d0bca104265fc18304392c861948b20997b03e42b543cd879a137a273c3d709cd32ee29e8438964302c46368b21054532e61088684996f0ca40ae83a0996b0cc4659c0b3054532c60068009006932be36d8a8c995b) (ReplayFast.packedGroup 6 0x240c490840d11ee1c94484892d154a22444888d0f120a0b3c47c8d7d0cd235aa206c919121a240c4908007000a000c287840c9233240c49082c10a0e001c00280030e4a37ec484887d125a2a9416a82d11122244447c8c2b11a5240e16085071816008c0108007000a000c16982d705b2234c47c88f719923682013c919000e00140018dbf120600942838c0b000e00140018aa51222009c47c82f310f624b44488d7d0cd235ac7018760954b302c00380050006147c28488f711ba0bd46fd4027920637e448a80250a0e001c0028003004e1c844658d690ec224b444886631aae0054492891b1af22172496c5071816001c00280030a46142c6b888f6804f240c6058007000a000c17a82ef10fa2414058802710f5240e00380050006383446d488991ea302c003800500061c94451851911ee0bb444448f59816001c002800312221c94451892d0a5623dc6cc80d105da3712431ccf51161215e3928920804b009448c484b8f761e1a040c14d01b501763238d3080b30f5c5838da6804b001c00280031816009402c82f31b7d016602c8de4804f37e448a81970c6a009c0108007000a000c390875b11960cf4153884b15ae09ec57986a1112224742668d4080b301646f3405b832e2c2202cc85700b2302c6fc8915000e001400188690c6a35cc4828d5d00b60e1c2e68d630f121e343678d6d1bc6005415f80d110fa23d4488886300ba0c9c6938261010237f410f48639aba37e448a8007000a000c4308863163623243a78c1912421a843dc88ca91eb001c00280030f8636fa02cc8571816001c002800310d2009402c8d7480bb001c002800310d2058c47883a104ee0d9448e8d631ada1e3202ccd73120a240c6ed8c0b1bf2245431a80251aba23d402d8059000e001402e800318f6213442387f1119e1d3c49082f50e4a21f448480b1174a224429e873f09c224942b985cd0ad613fc0a68aa490af001c0028003004a357442b8d551bd5376e1948ddb11f937ae4818c0b000e0014001873912420ba417a8725111e21f44848ddf9a3e38526edc007000a000c196872d119536de19488ec9aab302c6f58d549aeb35d447e4d55800601646b18119000e001442b8df9122a21a431a80251aba302c6db888f1aaa213442387f1119e1d3c49082f50e4a21f448480b11ba638526dbc003000e00140128c0b1aeb0ba46df4d55800e00140018869004a35746fc89151816065c6aa82f50e4a21f448480b1054e0c9c18f4d73804a302c003800500060bbc6df4d639816001403d80d71bb535560038005000636fa43bc0d7057d168e1a280ad054d00966aa8d57124a001c0028003004a35dc0028c0b06fa0adc3e281c504ca1e1a012cc0b1aaa355c492837d057200940018d75124219a46ef8b47186a384a2b1cd6303890fe6605837d17960fe40aa82b887f3302c1be8bcb0f7e0adc3c382651c110096003800500060fe44518d73120e158c4848d5d0b4618b4003800500060fe4451874f119e355460588771aca36040038003000a21f4605805906fa0ae415b80d71b6e24440b9802511961efc3c383b503c6378a012c8e115fe37e448a8023000e001400180250b06380427382ad0162223a6dbcc0b1b630df468e48778ac6001c002800307f2228c6aa8c0b10ee0ae406885530e6e34744924d6384ca36da43bc007000a000c4518d5510ee302a2b1cd5d0b4618b4003800500060fe4451874f119e23846aa8c0b1ac6158c43bc37d1b01158e2b18007000600144518c0b057213e46c08df910ed158e0028003000e1ccc4478c0b1b6215cc39588cb177221741b98b2b056e035c0018005000e1cac4658db10ae637e448a80590ed61d9c193868d0d2e0c7c18e8895023215842b1825d09fa1a0c25380809b3337c46054d63800e001400183f91c1d22262a38d0e90ef1e243e4866a87f3168c4838d55000e00140018ba107f2103639288da87f324446fc8915000a000c0038727111e18b41eb83f910d2103445687f109be160c70a440d9bf2369c48a43f99bf2245448880050006001c6b7887b002a12e44448df9122a0f5c0028003000e1c9c44788ad0fe221dc20683f911ba37ec5c0887c974337e448a80050006001c393888f120e366443e872512120f5c0588b07000e000c0028727111e1c944848df9122a0f5c5d0801510f622265de8e148b47241c6aa8df9122a001c00280031aea2484393888f0b4621a4392890907ae358c4888d9910fa02c444484e29ac737e448a8d550e4a24241eb8003000a001c39088cb0e4e223c2d18869032e19342c18be89113222456b8d628b4737e448a8c0b0042001c0028003004a35bc0fd887b002a09ac3198e030e421c9446589090d421cfc5de8925114e0df446385a29be314d46b24d639bf2358c48a4d979be2302a6adc16301c135660e282b69aab001c00280031afe001c00280031c2a35744828e0d1212356c4888d59000a000c0038727111e0cf46fc89150f8635e44818d970ec2355400a891b11c623e447288a910f62ef47024d7998160e1c3c382b70f1209946bc4d5b9c2e356c47b4e17800a000c0038727111e383448489051aba36bc70ac7211195384e49b87889ab737ec6ad4e0d8e4a3832708c3870f0d383e6b988a29c1b001c00180051aed382e3dd87889c071f146f34dfb9bf6302a6aecd5d1ab1))) (q (q (ReplayFast.packedGroup 6 0xd943bf87830dd6128c3738a871512238c47288df115221243fa8aa518f60c4c51789b501f20bcc5a386690ae21d844ca8a630a0e0b4468f4b6b80a6002c004800d10f5234e029800b001200344694b2596be26724c0c73b0e8a2a2a040c09d010125f639d874515161d143908a8c92f727dc39089f492ef014c592490d801624324bac2cf081200a40ea88330fde211c46a874f0a3a0a8419e8a4112e71cac546496f903e22324b6c0d5004125962c18c1292c30b0c150495f870e0ada4acc0d105ce0aea434c011022d014e0298b7312dd09363ca876681230ccc6d1408f8f5e1dc2039c33d176d01c6199876880df06fc15b4055801e0302029c055174e2604029896d12e62de44be873912f61ebc5da405580de2de44be807100a625b44b9805515ae1ce44bd88e70ece160c392896480e32e9c4c086a112ea25da037c973174e260403787b916fd01be02a8ad711ce25cc5d3898100e201bc039897d0e7225ec3e087c512ee257c39388e312b5021e1d083a7049a021a045c6e10f920ddc3c3405596ee2de44b2808b12ee2e9c4c0897d16d61f044ba80550c5a198c687860e80ab2e9c4c086090122023c38e86e100a9022e5bb8b7912fa25cc3178869030e1a84029896d011e022c038806f00e625945d089611ad22dac393875b1a9a256c0fd827b12b135a6029896d16f225f44b9862f0d422e844b0860f078e21a4048808b08722dfc6a6c07100de01cc33487271a9a25626b3c669087135961eb8d638b062e3a6aec37d16b508b61168231074d11be239846f0bdd355e1688dae970f07ec0fc817f03610d061a0858d0ed50f4e2c583d309bd2456137891480a72e1c0294b6983060c924b4c0b1054d014e4b48b6900a625ea6aacbcf17532cb46e940539752014a6a8c32d0ed10cfe19f839e9a9f11742b34d4d832e256a69cc2bf03ca0ae2691c1150645344634b86109a1f0f5c4b04cf5910612f25c7c6a1171e183a664c58317b71a445ed4cb18afa1d9a639c697174131566ee83a09857160c5e44aa58c8a2a9260ec1150add302e60a8583118e23845e44be589720f5c37e8cfb0c1d2e862c1851b16c925d6048808f0d1a1a5c4ba4b8f95ae239c3b340538a72014a04cc0f701ea026406e4acb83222b2a584c4371a7210e20d6c373035a04a456141ad8e62017c1b982e3055a0adc18e831f0306049c0d681d707592c1e1a7831c95a71cfc507402180420aea567c21b0d112b3633e8243159e1b12564c7ad18392a963478b6c92bb173c088856a92af121c09c8064926f13342a185fc8d571aac5c7492d87021e22466c37f0f0d23064ae800b001200344664615803e007430a46af80a2230435749259a9a15aa43ec95700160034004887c92431e2449b82be923b1d243a38a529233109c5a8491584ea1ffa001c0031a4524460018d108d77000c35d490d800632c2484c00318e501de001807680eb000c03a4033800600ca03cc00300f100d60018034920f000c5664037800600da361c0030d851b1600186c4920b000c62a45a1800616821aac00306a9240e0018ad280cb000c03246bf80061afa47ec47b08c123e62a480ee91ef11dc22f48f58256045a447cd4f11b92226110824690d31a843084771867a1dc20cac3d907a22b220c5c611032a062c56543f983220a92012c37d00470bac15e40219bd20ae2001cd510005001e0588058800b152c6d4400380421e3c6058007000a000c46e80231222009448e83f911961e9c3d787951242234c49282ef06fa21a46b6878687f3000c003800511ba008c488802107f236f448243f98006001c00288dd004a247401189110042302c39088a30f3624945e585d71ada359a012c0231222302c0108007000a000c3d887ab0f6e1e7c49088cb11a6249417783f8804700843c78c0b000e00140018023002a0094490872111961eb43c98df511a500960108007000a000c3d28def1195008e6058007000a000c01288d3004623e41758d6f1aed21a6605837b081b035c15c4023800e000c00281cb0046228c6c08005000e000c01288d300421e3c60585c306fa358c6b6878a8047001c001800518160094469802300421e3c29c8d9f05de2e843b04025804237e448a8007000a000c01288cb0f52248439285391b3e24243938907111e0cf4206886910af0b3c5d2440d80421e3c60582f3004f19943b0402580420094492879d1b750096010878f18a235ec6cb402380421e3c6058007000a000c283802311ee0094451802711ba359417689050f521ecc3da879d1196247448889251b72366a013c007000a000c01288a30042143446d8d9b11961ea444488d2804b008c47b850700421e3c6058007000a000c17a87251bf61d843908909121a232c284892d122222446878663120a1eb400a40238a0e00843c78c0b000e001400180df0046242428785230a4a147c46e8891124224446cf8015004a234c39088cb0f2637d2012c007000a000c00a80210f1e0e6c3d687a1119624942e18c5117ca37b43758d968047215c0018005000e1cac46588f50042302c28c87a90f2223744698db1124900866058007000a000c012802711fa008417482e7114621f4292873311b5008601388fd004a141c60580230042001c00280030e4e1ccc45189090a4a143447b8cc911b9009e0128507000e001400180270582) (ReplayFast.packedGroup 6 0x17344288c9914d207044ce8575137a0b6c0cb8b04811f014c3a587270e461c944be805d005a1f0c3e287c10ea21d543be825b0f1a1d4c3c7808f0572055448681c3038226bc4bd89cb13ae273c4e889c9193213ec3178cdf0b0601145c789c7078e10d24bdc7250e4622cc64c897b134e262450f8a19142618bc5af497b8e4a26b44bd89aa935b2afc47288a90e4609ec4d68d0a935f1a342b18930935b0cf455f88e51152212413d8cf3132525ee4d88d57130522ce5288a1514ae26b419e86a1059e23b2047c74713da27044f389eb13e627944f088510b0618bc3508cdf1aae023c12b89e3130e23944548d31162e268c0c3804303f51df63a382b713da27044f589f312f627944f085830c5e1a8466f8d57011e278c4c388e5115234c458b89a3030e2ab212dc02d0ea61d543a887c10f8a1f0c3a387250e461c84393874b0d9e1df44598963056e27b44e089eb13e625ec4f288c113c218bc3508cdf1a66096c6ab89e31346261c02181f892c7099448648b39166296c4fb894181ae13fa459c8b309fe035c06789c113d627944f088ff9aae261a459c9e71472272c5278a15057203346ab898e805b1d1c39287230e421c9c3c38789005a29444f38a3914b6272c47f8265124224340aa82b905e60bd44d688b3131d2436029890c92431a5c3508a550dc2295a47fc0530e4e00b44e5872114b61c9451c874713ce1c8c52887890f0e0adc15f82f305ea05544d68921131e18d40048b5f0dda1ba4498402d8f121e1c3a387250e461c8439388510dda1ba4132802d150629244ed89f7152a2a6c31782b70d1e0bcc17a8b25137900b63c382650dd21bb43a387250e461c9c016893114fe29144eb89f3056e0bcc17a89b9133222ce31a8b5e90a3014c2eb8c7700160024460803500660afa016c6f90f12173462887870d9e1d1c39287230e4e1bb41308265126200b401789eb14da273c15b88e3192500be6248b9c805b1c8c37c89310b561d1c39288e511be22a44598825005a23fc624802f16fe290c4b1885113f923fe391872713d629b44e782b704f60bcc4d8402f8e462394459802d11d2228446f8825110e22a437c89310b561d1c2c187ab16fe30ec47f8cef10a100b6017802d128218bc31548ff8e4e27544f88ca719220ada428c8df0e8e214447f8c8513d1214647288491152237c3918727056e0b041798851190a29844e6827b135d30ee39187271406277c4e1827b056e0bcc4d24b7f8b560c9418e80f90256156c61d89e9013a0afa4bec05d0e4a1c8c3908a4114a6245c4a28971151a25f43678b7f18a21e2453785ab0bae17342c18b6b14c61bb43748261150e24c454487ab0ece237c4128c850ab6281407c832496ff25f43918a7b0e422a3402e8a530e4a290439389d30f861f143e087530efa34bc5378a1b151213fc27e89ef19be238c19e8d57145e23944ca83fd1092033c065887b12c22dac59cc18717f125f63918a7b0e422a3402e8a530e4a290439389d30f0e1e343e187c50f821d443aa85d714de286c5448b6b19be238c19e8d57145e23944ca8849193227bc4b08187032e26d40218b3880bb1c8c39387490e8a25f45bf89d313de29ec6a687870f1a1f143e0875514362a2415b82b911c61a840aa88e516d6070402e89b49a9b1d243a289ef0e4a290439389d316fe25f469787891a9a2a243748b6b0b92055453782b905ea0bbc6b4c9951aae286a6a6c74512fa2dfc3a489ef1a5e1e24367872314f61c94520872713a61a846a68a6f0b922dac13282b705e60bbc4da8a1b0c8e34ca6a6c6a10e8a25c44a2874913de337c2c185090f5628bc3b388e51152221c2708cc1194e304c0598995032a154417a86110c5a1d82697c72514821c9c4e987c30f8a1d545378a1b056e0ae46ab8265132a03345b54cdf8f5635325cdc2d5173523463478d2e8de3136466f46ef8a56234234dc69b1a8912ee377807f0de1022604484ba97cb19145f243358f560cd26afc2cf1abd35963508ac89a9b19146b24b9b8c9a2e6a699c7ad1bc1065600e81949a5f1e846974cdf8a3e337a66bc7af19ad234616f88d09a370b3c6db4c95859e3252687c7b31a652d5e2548b5699bb18d466e4d038f2e2f3a65fc2eb1b050f6e1dd83da976f097465f4bb5813a346a5bfc7230e8a29ec3928a4116e625f45bf86eb094e12a424e86e7150e1e24544878f0f861d443a98a6f0b0614245ee8bdb145e2e9e1e3842e96ff1d1439389d30e4629ec3928a4116e625f43c3878d0f1e1f0c3e287510f821d4c252849b14de286c54485830a12238c5ee88e5145e221c681842e96e71c9c392872312fa1d143a4836513de290453d89d3071e0df41c68387143628145b58b7316fe2a2457287c10b8e29bc2c187af1b922c844728995110e21246098c7b07ae26d45a38a2e96ff1d144be874913de2dcc1c7838d16d61c9c4e9837d14360cf41c38a050e4629ec3928a4112e2245c4a2836511c6237c3fa8825062207f45bf87850b56171c2e884a114de298c345858316c22a1a5bfc7450e4e274c3918a7b0e9227bc1be8a1b070e28144be88e311ca212463d89b5110e1eb41c7838d16d61c9452083650f861d443a98a6f0b0614245908bdd182626545178b79878e010c5bbc435093210e25b9c38f071a2dac39389d306fa286c19e8387140a1c8c53d87251482)) (q (ReplayFast.packedGroup 6 0x258c15f4d4d8baa1ce439e89ef0df21d2c3b18d4d194614ec29f8a4114de1f74517858309721e144b0864f0d9e2a1c3488bc91b5f1b2437e4d4d8baa141c39c8a1b0e7a27bc37c874b0ec6265416f874f0c9e28bc29b83ff0fba1e243c283871a9a369e2518da18ae22be42b38d9f825a2d3a6a6c3650a0e1cf43a787390c9e26544f78a1b145e0e1c2988537140a27a45378d4d19ad366e6cd87a50f4e29ca6cdca750f562a626ccc7a50f52287a6cbc389063a09843c64c5782ae315a381c2770c8e1c0c235860e843b1a2434182610439360e029800b0012003442e4d8184be0872013c3010fa6009a6bec49f0786117a22cc01308b2087a6bcc05308aa01942ca81070ad535de06a82be969f05345a74d7582ae35ce0a7856a9ae304341914d6f82de18126b6c6e70f0935ae333871e9ad331246afc9d90e72274a6adc153013d35366ee883697bb142c5ee4d2f91921bfa677c15502ae0ae2649c759076932460e08b5a907f14f45c1444981a6044404f412593ba1cfc4e940a98f56160c5f188e711762bb457588df104a232447288a911d21a5c5c786990c221bf437f83d102f6089c258824b18e22adc41d883f0fc6081c2248101015233ac19b85e3024931263938b9d93a61cfc5ce4c3b84820c72566c05308ba1154086811500ca2b3403b4bcd80a6198c266854b1b5217f41818301008a350421b83bf15792e9e2858b64973b00b44ee4b7f88f211825bcc5090b5a179a4efca050e8e277a4d2ca03032e26925b9c15307212dc62b88567025a045a5acc42f0786101a5a9c05f0b512d3e04e81168efb014c3c4877d0f092c964e289c1130a270c165c2cb06ce335a4e8c6a113a22f3c50c4aad8c8a0f5c28d8bcc949b18cc3178a3093e7014c004891093e329044f5c9d31ad229ba4f4cc49147a15f452f49e1842a0c724e6c49708ea134a4e3c35d0ae2159c09684830b5126be28f8b70935b070415b497d81620b446ad417782ea05dc097804301e51b1602982190d8925ee09a836292cf0e3447f49618baa2486375878491ff1bb43c3485184ce1bca3bfc5d50eab0ffc27e425b80a6002c00680091195023e21a843708fa0fca02ec7c310a23142016c721005a0d945b9805d14b62a343a389f706fa0e1c0478a23141a096c53b87c310a1096e2ea87270e42276c3928a4904b613f465084a7133a1e143c78b2084b71754393872113b61c9452485410ea626743c28b210dce1edc54d405d805a2dcc39287230e4e017412d85d50eaa1d1c3bf88510f0a1bac37384a7094624c427e85070a8214f447f8921147e29144f289c9144e290c1be8c151426231c47088e2924324c42c1892116ca29fc49cca7d0f56302a490c9e3138e262c1be8d57142123fe28387250e4628f45368b5316ca15cc2be856714bd1dfe2ea83650e4a1c8c393878f0f861f143e0877f0ea613f424f83ff124223fc51e8a6d139e285c5398a2b157e2acc5de48ff91fe28fc52289e51392284c4718ca1067a23ac4c687f318d923fe47f8ba113a228644f68d571942264a490c68d0d0624c247fca1113c6271c6ab8ca113151d5602e825b0baa1c943918a4114f61d543e187c10ea629bc54484fd19be0ffc51747558eaa286c3928a410e4e274c02e825b0baa00b4428878514de129c6ab84fd0a8226523aac0530e4629ec3928a4100ba096c2ea802d0f8a2d6442887850a7a29bc3738a2f19be2a2212dc05d005a096c3aa8a1b07020dfc5b547558e4600b402e825b14f61c94520872713a60d9419e88ff0f1e1f0c3e087810ea21d543a98a6f151213fc6ab86a11abe337c0a98995136a28bc4bb8b6b0086242e12c81f891ff1c9c016805d04b6274c04789ef05860cf43918a7b12e225143928a4110a229bc2c187af1aae2f3c4ca88e5110e21244b082a31966065c05589b5032a0c1461a84df0a3628ba428c0530a72170c27f878509fa1df60a98ae684b7023c39287270e8e27044f2877d12ee23041bf826704b20e244f089df04b627ac2e187c30f09096e39389c10e4a279412d872313da355c6e4898711ca22a44248c7b13460c1442887c10ea227cc0fa8187162d21463b08c350cca278c5de89f28efb0e040a985d713c213fc12dc5390a8223fc4f5408f80a60e3c1c6897700160034004890712221d6c15d405d80a600b45b98a530e8e279c1c7838d00ba002c006800911b901760168b7314a61d1c4f3837d142a1c9c4e5872514721c8c528805d0dd61b9c253849d12421dfc52a8a5711662d3c47188e511522a943078a29078e2d1c334842f131e355c5a9405d805a2dcc3928a390e4e272c529874713ce0df450a838713fe01743918a510f0a2b943c787c30ea21d4c52b88b3149e2d3c66f85831aae2e3c5148b79131d017619e89671272242c1b285ab0b8e17443c184a1149e29342c18dc911be1fd4412831103fa2d843458a54805b1c94391872100ba00b40478a511472296c3be85c7094a12a424d8a4f0f0e160c3c787c10ea21d4c52b8b4f19be096a3bec05d0e4200b40478a5b0e4a28e43918a510f121e343c787c30f821d443a986cf094e12744908a4f14ae2f942c18b4f04b728a45d38b8e811f17543c4878d0ea6129c27e402d80ba1c9439187210e4e1d2c4be8747005a1f0c3e287c10ea21d5412d878d0efa023c5418a5b14ee29244ed89f71446) (ReplayFast.packedGroup 6 0x2a2436782650176194413b81c50e9e060c46a88d9160e23243f98a050dfe343c1d3836b06d208b41958c70811302d439c874b03c203544ca808914de14ac56e844b066a1d3450d816310f216ac2e68a63069e0c7c07c8b1d0aee1dfa58ec5e919da156a1a7c327069e32f454648798f1238940f38b1c8e9b03541718ac3068e0adc617831d18720eb412e82350066244410f8c771631112e53787a70efd0cd639c8a0515ba02245378971128a245c05a899503c2035419a82c10e9a0b7c17082b7143626d4396835f037e2a3448880330916175458c8401150e0d4c54486910f1a1b3c2518ccd1b42239c46f8a63119222ec2bb86ff0cf2321412582010b66306a1a9c7c903ce1e2a19acadd0112078406a80b50e722dbc50d82e3056e0cd43e481e70f1617544f98257075e0ed41a98172866b1ce405a808915ba2dbc50d82e30e5a2a3415b899514de14ac0f08a89199628144b8891701aa233c46b88e11056228419a8879199a16ac2ea85cd13e6298c0e18577186e15640198bc90bce1a9c24683b9089533363c68963094e128c58c8da1150e310c5314ccb8e9e1cc45544b6f8e722b7405a8995011229bc0f080d50e960e6c6668ccb14c617345b74ccb8e72022453780b5132a14ac0b181e101aa2b74666872d07361ce45028a6f0e962a343ee832d11f615dc3c488e90b56332a666c1630e7214ac0f38c3114c628143c687870b561eec546832d197b23ec2bb8ccc96df1cb43ee8788817714ac32880bb1a012b7639c808914de02d44ca81e101aa0d941c3838d06fa28144888a1b0baa0b7c3da8add16de2b84546832d19ae124442f8a6311c220a441b83130ae632f25b7c74b163b1cb43ee4add8e72286c3da82df12221754502877d0f0a128c6d08a6309221dfe3968a8c89230cb466b8e1310bd02260f080d50b8602243e3878503cf1ba43738910811302d439c899503c22a2404485070a6e14bc5178a410c9e079c70c8a8d0f4a12444da82e117a2233c45387311bae29ea248c7391512078405a80d50112141c29b81e70b860d7c4888b19150e386454687a50a5e290429b8a2f0e62347453d8d4d15ba2a920f3c041145e2a244ca80c50e960d941c6837d05660ad450d81e7136a0a54398866a83cf1ecc32782df17a223643f988d50fde00ec13b81e703aa0e7c0508187064e0ab2044c1e1163a1dfc58e84090e722a240f085c30bc202d44ca89f3071a38641af8a8d136a124450d80890e6229ea381c9f3071a258c3c6449185c61f2c15b89630f15022635082e10ca21e9439c891704ee2dbc47288e711d622a446487f30e062f8460c8d2b092202225b7c7691aa20c9c6cb8a04963b1ce454480b5132a07843a58a2f0082193c3988a7b0cd62c744f9838d1c320d7c54689b50f4a1a841708bd1119e229c5b7873314812c762e18b1d09fa129c3c64b1d80fe1ce4544864f016a26541b2838706fa0acc15a8a0514360b7c3d98bd111b21fcc14a89b504ee1cb41cf832d15190a560fc81f7047a0a5258cc6eb0f190d7e17289ac85bb238461b41e785c200ec3a78b1d01c5078639c8db883b71f743c240ed98ee141205dcb190e9d02d639c873b14a638a41738c99071e0e345b585d5194629041be8a1b01a2256405a8e2719421414283853f0a7610045c18a2f14de00d43da81bf02fe26d402382dd0caa1d3c4678aff01da028405d84e1022e15cc2ba856914c503b615680ed026205d205ace291c4e0b9c39c873b0e96003c06480b516220aec15c838f12ee294c01085d5013e3284282853b0932129c2fd81e703b60784156812b0e5a1e143ee835f1b921c622fdc0f301da049c0ba85fb0f0938a639c8737151d389e39c87370e762a3c17383871932294a712c3870f1935e62df8d789c472fb453d4e2184ae0a4a70fcc070f0e1b9c4f94e1d8ad6159c086845500c9386e17a82f3008938663de8c509c2f1ce439e89ee9a53181c69485fc9c2b0c9c1948b291409323e2ba83d7191e2de2680c7b71a01384e47088fa9a0309dc6804217842e002a387c70f0c01383e1a5834900c9383622087fe9c132e2c34b8bc29c0b083c18e463f9c0a18fc4d94e058c62192c4da495794ea15d4533405380a6255a001c0530005244602989108d77014c35d490980a62422005c053001500260298008801b014c0064c7780a631da361c0530d85241602989048b43014c2d0435580a60d52481c0531205011602980448083014c0204ae780a62b9a032c05300c91afe02986be9c0738045418721150138063948723153d37ee62489d90e622a026fcc053063a0c7c109810d00c92c8e1788b229beb014c2cd859700c937c639c8a8c9bdf1fa407d880a9bdb09040d84deb961e170c29780d501ae1e3427e84a713e6365c1308325025604626f4c2f11931379e1688d189bcb1f1c6284ccf80a600346674bf780a617442e98bf69bc3014c6f085d70baa00226f1c69716c9378602985d70baa002c63b88a29bb71804302847f09a137261228243055937162c18be29b7b13f4282853f01b13346029800d19a1353639c8d4d1b731cec5294d4d8e72286c37c874b0ec61cdc5478dbb1b721f746a64dbb8a0e14dc29d8a2f132a193c16f874e9a9b1ce439e89ef1a9a1e241c7838d16d536e66a687390e7a27bc37c874b0ec6175c2e184f916d61f741c68db78f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x31406880d701aa2654292809300562a340718a6f1aae286c1be82eb06a6038454440e38e7238a439d8a53004a03444ca8525018a035c049802b151a02c406a8db114361ea419e82a31b462134423868d0fe2207446784e109c6374c071874f0ae60f1c3058a630c5a102c53d8567145e188c29b81a509fa0f0c01940e18f4a02c429287390b061384582888d15fe221c0c3881f119e2394071874f179200e43168a870f1a07dc58c8962812702c42e185d50b9a29bc5b58a63038215d42708b05111a061c40f897d01c6286c01c82eb050607ca015c7390e76294c06889950162149406b80c51c522f2c50d802b140a0ca4151884d0fe22074270897d01c215cc53781591c32362c3de838d0c0612744f9402b8e7238a45e58a1b0a4a1cec52983871c32382c53782df12fa207446b874f0e522aa2012c73b0e72294c714802b145e14840128011163a079420180930baa129c54687851c4a2f2c570878f140a1e3450d8a8906ca0ca4327874f119e211c414857883cb06742eb8b0681271ce4714873b14a600ac5178521004a024c53785830f4e004426c874b0806122c2ea84a709fe38942a98a051bd20ccc5dc836506fa239446f88eb1436221c42487f50fe60f4c65a8dcb062232dc1cf824b1949024e00885c3033a13fc2018b830a76129c4ca8d8b1c4a2a345028d1f14c6159c2fb8784804b1ce40158a2f0a421cec52984d91c521d2c012838f0bae024c43d8505077e13fc43b82b91bd2076417581e5132a154c50d80b11c322a343d4833d1b460a8c34688470c46233c53d86490e9d024e0df8876804b1ce40158a2f0a421cec5298e290126170c589887b037e009415f8a1b070e0e3450286ef00152dbe0d28a7a96271cec39c8a531c521fdc4d7c38d1027070415f40938e761ce452984d91c521d2c537809310f61fdc1c681c1197e0af450d82f10f6a26542a984ff0b5617344d7857514c51fde006840101d9024e0df8025057e0aec50d8365070e0bc43da8a0516422652015c73b0e72294c7148b13005621ec0df802510ee0afc15d8a1b070e0e341788a050016265419485d507fe149405882a30a062be4426853714c61fc46458a6e80571cec39c8a531c522c745b785d709fe14dc537838f0e761ce45298e290bae04ec04981cb0e7a37a4497899505d6149450d87b502c6355c5468e0b151200ac2b9857512ba298a015c0b1194e223457f881f113a03846ce802b10261fda5b7c00907fe2c1a58ec38d038235da589c73b0e72294c71483fd0a0214140768af90a7e14dc2d58cbf14c626545378a1b0aea1ed44d74b07833a17540044ab58a4a14844c54877871e21da2bcc2a3156a0c4a0f0c1e10af12b7606b837b057d21e63508766902b0dcc18f435586aa1de23bfc7a515391d363478b5e81131ce439b8089151d15e60ab84a904ce08b6004800d11310786254815704ce002a0cec0d50a0902d61bd897705c60de404ac9f30575022639c808903c2035c5888a1b01120e3c0f080d705720b9416082bf036a2c442eb807b016a0a6439c874b012a0b7c1168a8d0f121e343ee86cf161e265448b8971136a07145448a410ca209dc0bc85250e9e233c46a88e111921fbc1a08cf10dfe074435386a1033a20b43f4422d871e035c15c82e505820afc2eb8e19132a08b453742df8f1e1e2204ac08903c2175c1c787391c160394044838f03c2035c15c82e50e7226d4044838f03c2035c2eb8de5012a141c27f40958e720b7c04a8a6e85bf02241c781e101ae0ae417282bf00f607141558c38812b1ce450280b50e72265439c8089071e078406b82b905820b942eb8e0b05be025453142df98621b845468a87065a1cc453d863f16262e3204ac089071e07842eb8e0b01ae0ae41608739151a1ce439e873b012908a622e821c81131ce439d808914a502ee19688cf11b2238441487f3106e35441148311073e0e8409184730496056c3ff40898af202ec1c6838701122c4405a8b0f0b861ce44ca8a1b140a2dac52082df0a4a1bbe282836515ce126424f87390b86362c54687a9161e290427f85c30e720cb4377885f119e0e7c3a78dbb04d618b454487c70e391bbe19688e1105220dc6ea83130ae6298c07c85688af302ec1c6838706ca022458880b50e721cec4ca8a53143629bc5028b6b05be1ed42ea872d151a335c248885f14c6238457c8837093e3112225c00d0012002c46e434f8f6a234a19acd250012002c0e7c7b1002902ee0448b110e721cec05d844b14a6286c70c80e58f522a3205dc08905720b9416082bf162202d405d87390e7626545298a1b136a170c5878e1914822a342928de50f1a2a2436789630ca209dc58c874f150e23543488d2e8177022415c82e505820afc0da8b11016a1ce439d80e50b5626545298a1b136a29bc2ea85cd121a258c531824904ba058c29587390e7a1cec3c380bb151a02541a7831c8177058c2958945122e1eec5838a89140a02ec328827706d61d3c37788d511ae23642bc87ef11421fcc0e885ed045e31c2072c08905720b9416082bf162202d439c874b132a286c537822d066902562bb852b02c625c44a28a05065a124447d836b06d2239447488eb10322c6c45087f30e9e17a41d385af039e202c07280e7102a025401543358f121e343ee86e712c508b62958163136a251448b8e0b0f1a) (ReplayFast.packedGroup 6 0x235c57f884710560b7c45084e11982137c2ad8559151a17a42f3812108d603e409e83bb1796286c70a8c95198e1ff4410810284e726d432a8cff145d08ce283852b19c9064e06380890e72274c01289b505ae1cec5298e29071a064c449882b1636227420589951946290428e874f0ca22a24374878c83270e341248971128a245c2ad855901f20b645028ceb01fe1e3437686e9150e2a242228b61088232941978193192e09cc34a884904650b661c68dad1c49031e044873913a600944da82d70e76294c71485ab0b86175c2ea85cd14de2dac5318249071a031c54687a70aee0b7c42f889d119e102c4ca80d119aa286c19e8bcf11ca237c4248825192a0a8c150855b0ab2025c090818901f210f450282d9064910f64b88945122e32dc21f8443087a331a21fc971128a245c4058ca5087e1f9a205c52b0bd2179c3a78163095a18b43288a1b15121ba43e482870e390b7e470882b0ed62ee42ad8327140a03e459440c79c521ce439d8a530baa175c5b5838d0b8629bc04489d3004a26d416b81a51512194406387b10f7e259c3c38a8712c606744ca852b0e9e233c4538bc50e5229ea0cec0d105da0af2063c7391c521cec52985cd14c6170c53780c703390b6612e82be834b1ba4425419d8e721cec5298e290b8629bc50d87b50baa175c5b582490b9a298c2d5808913a600944da82d70e56290428e819d0e9e1ca431f419d919e235c57f88471056228426f8c951966156c2ac85e90bce11a409e848d194905e653d811b8e5e2902063c57501771cac52040259c52022439c873b039600944e98a53122e25c452080bb0b56170c2eb85d50b9a29bc5b58a63071a07046f48d5d132a286c4b987b5067a15dc305876a8177069439d8739004a2904529808913a638a4651899505b202ec0638a2f0a620d4c27f80d701aa2dac381887b1aba286c3958a8d0f1a1ea419e87390dda1ba45438a89189623944248b390541031e0d2873b0e72294c20480c700fa035c6a440c78e7200945208409034a38a4063840316d607046ae872b0e721cec52980251482067405d8e290e96102a063c0bb01121ce44e9873b14a600945208ca3132a0b640d28e2916322a1c0638b0f0a5e386406a84fd151a21ec25381bf18621e2c7128d5d02361e3c3e38a1b1c2a2a24625864f17a5031e05d8e2905be1ce45378e2901762c64543807f0112274c39d8a53004a2904651899505b206943a580c7140a38943c486cf094e1b9c5838a8910f6193c25c81bf17a2357446a87dd11921ca437e868f14f5031e39c8e2901762c64543808913a61cec52980251482328c4ca82d90396031c544864f17a2233c470817914362f2c546817b8666312a0bcc2d90c9e2f444678847066223643f988d511921ce458c8a870916058c5be8693196e08bc1b4878d194a1b3c25a40c7891614b416c873912e2245c39d8a530dce2b84618878b151a298c3e483330aee23ec50d886311ca23a4475860b02c6124442488a10fe616cc1b483310bde08bc2598ca48177022439c89d30e76294c0128a411946265416c81cb1c520d941c3838d06fa0e3c5028b6b14360ca41a98a2f0a5a02ec2978a6f0f6a058c349886110be21944248b1b11c220a445082a106621d3c188817b018d02ee39c873b14a600945208ca3132a38a41c7838d16d60d4c517852d0082122c1be8a1b070e28141b2808913a60b640d28971128a245c0e584fd09fe2b9c06280d505660ad443d81790a4229bc0708a8d0f5202ec3a7862d0c922dbc0fb45218a5a0ca416c87b502c61a4c430885f10ca20644248b1b11c220a44508b8505421d3c18880c7844e031a1a9c5310ea9031e3da873912e2245c32786491512031c570882f151a200c2378abe834b1ce40128a410e76294c04489d31c520d4c0d28365070e0e341be8a0518ee03b450d8329194613f415982b505a62654283852f0a6229bc02087b50d2621844248b1b05421d3c0c3862d03ed069639c8025148225cc39c8e290e76294c2bc8a1b034a31dc144c1c11ab9069639c8e290e76294c290808913a60094520857914360a246d88a6f034a265416c8353002214143c684fd01ae079c2988a89145e193c5e888cf11c21dac3b48c4b0aee1a845438a63120229ea144cdb105d6069400983270e562a341998a0512be349c595831f0382035c6178c77001a0eb43c686eb0512087a2bcc739004a290439585788c17058c3da852b05b2239447488eb10922c6c45087f305460a843a78ce70bda08bc1d380ad10061bec42180868af30e6c39c8e290e76294c0128a41034a26541a980110112274c3a58a8d0a420cf420585ab0b8617345378a630a56058c65e440b8a0a1e343c484fd01ae14bc0f387dc86a70ee439c8025148225c44a289170e76294c04489d31c5210041fe8a2f049606944ca82d90e5e1cac53d8a8d0c9214845e8840b119e281445388e1108e1aac6908c4d0ffa15e43c6860b14360cf468c83530541182e1758b5b1656035c4b145798802092c27d881318ed14863c787a718a229ba205c3330c920b645e888cf114e238442386ab1a420cc44588d1915950d4e0c887de84970e341c7800c834b034465182f118ee038e0e082bc81c3171c6c5402581121ce44e9802505b20b4c71487390e76294c50d899501270df46f440259c521ce439d8a53004a)) (q (ReplayFast.packedGroup 6 0x8b63eb8d6e83a717142e081cd801608b20c9c47d0906181a0bcc379076905964928bef0add056637186e513e504fe38d871504aa08d432d8290827b01ec03e86f2824713345a0403d82c2058c01e411b80da216c1b740df90b60dc2012c0251c2d031e2eb85d5121902ee3e4878681130e3c2e4878c80732f143478d2c805705441928c570472087a012ce290e72031c01c8a8d004a1e3c3d48b431435009639c80bb151200e4546802b018e1cec52980251c5202243a580df1bca1e343c48a6f0dd21b9c3e4858316d6290406b8ca306160ae206fc0c7005615cc39c8e290e76294c01c8a8d01762a240918a630ad603e404489d301be2a1c08d87650ace00944da82d706ca0e1c1c6837d071e281450d8b6b0626127c42a882909fa212458d885f0a0e0a8464e874e824715dc2be8a6f14821f1c6f28b0f0f0a0e3c06a81e68237159c2b5843b01f2046c3c687890d9e1f2433b8a1b1176239c55f411b86ca0e1c5028103866601c4072cd090625037e2b986e10f1a1e141c6838f0f8e2dac5378577158e298a05dc73900722a340158573018e02244e98025136a0b5c39d8a531c5219443d280bb01be286c6d88a6f046615dc2c1874f14c6290446785671862238445b843b0d9e039419383330eca281433b8d270d022a1a072c2730ed1037e39c8e290112274c01289b505ae00e454687a501761be401580c712e2245c39d8a530e960e6c19e827701ca2184472839f074e312c55f86a9027e048c543847316321f943c68789104e1bb43ee8b6b0bc2035c0b282b901be0c2a072c0890e72274c01c8a8d067a1e9401289b50ca200ac16b884916360a8c487874f14f6136c08d40bb86ca0e1c1c6837d071e281450d8b6b0666322442f88e11052312c55f8311150e1a340fe86eb0d0900e601580c701121ce44e98025136a0b5c7148bcb143600e454486510f6603941b28387140a0ca4644886110922c6c151874f09b602ea072c739018e38a45e58a1b004a26d401c8a8904ee1ecc328802b0112274c16b8971122e1cec5298e190f1a29bc36782330e9e233c46a88d9108e23243f98c951a1e11b42f284b9074e28bc19d872b0fca1ca452087f914f6065c5ae89748057031c714873902062a340158a890073382c1c682d8805700ac39c80c71c52040c5468bcb14360394537813d0e76294c119808913a600944da82d70ca209dc3a788d711b222843f988f1073e0e9c4ca813f1942064c29f8527145d00ae39c80c71c52040c5468bcb14361cec529803914c602244e98025136a0b5c1938e15065228147128d9702262dac25384a30a0a159c01585991481040e39c8e29018e0394537813d0e76294c119803914c602244e98025136a0b5c0818a1b06fa2d0c3e48a890ca21d3c46788e117721dac5e48a05064e2a1c18f8d971632044c5b541038e7238a406380e5039a29ba072ce290e7200e453180c70112274c01289b50e76294c6f98db1132a286c0728103151a0cf45e788e51092243c6798178820738642c98d8b1aea0e342b384a316d503960e980e48073031c39c873b14a638a40818a6f0072074c54687a902b1074e70c8bcb071a286c16c87b3151100e639c810314de031c04489d3004a26d416b873b14a638a401c8a8d1c321ef45e58365070e0e3414f8a1b140a0b644ca83291512161c430872b04a100e639c810314de1cec529808913a638a401c88cf11c22f3c0accdb1143500e639c810314de031c04489d3004a26d416b873b14a638a416f8a890ca21d3c28383a5132a034414f87cb14360cf45e7827711ca23ac41a88490fe60a8c1cf83a701420d940ac82bf01de06d401c81d2874b274c4da82d70e9e141c3a580df0a4a2f445208a2f161e13f41ff80d716d61c0c1c682b71b620c2a16fc0c701121ce44e98025136a1cec5298e290f8e36c450d833d179e2394424890f14f60a7c4ca8cf302350a7e068853b0a0631443c2838f15cd09464248cf31481040e06380890e72274c01289b505ae1cec5298e29046604f408185b30326094450d837d053e233c3a78651065e2a2214fc7391c52031c09e81030b66064c1288a1b06fa1cec529808913a633544ca8aff11c234fc61b8a4116861f2454482738d421cbc53d42518e7238a406381cd827a1cec52982330112274c01289b505ae0cf45e788e511d6212458d87f305421d3c0e688f104e626520c9c7391c52031c09e873b14a608cc04489d3004a26d416b8945122e2a345e58a1b032609241c68e0b0f1a2a24367865104ee1d3c46788d511b2211c46487f3192a343c63885e306760e9a0c9c739018e38a45468bcb143604f439d8a53046602244e98025136a0b5c16c8a890ca21d3c46c87f303261e347128365191228120c9c2d70e722a24328874f119e211c64a88d90fe623543f788c915fe09dc4b88945122e1cec52986cf1a1e1bfc25b85e309720e9c1d28a2f067631c44018251117e07440cb829f0d62138433a8a4106a61bca09ec7a70f6a2a345e58a1a82071ce439d8a53018e08cc04489d3004a26d416b8e290326040c4ca813d0e9e194454482d9151a0b7c44e85e902c6286c1be832f8f921e2216cce0b15c20e3c5b5413d919e235c16f88a1151a17a45e581631435040e39c873b14a6031c119808913a600944da82d712e2251448b8e2919462904139874f119e) (ReplayFast.packedGroup 6 0x10a4446835891a3172c452c00d0012241a446c7250ad921ee27f871189fa27cc328c0d50bf7100401b40db813a036a28bccaf152910a61ac81ed06ca0f1c316816501f2053c21485d10f061e042de85cd0a2e17ec00680091b06096c44a886b0d2e183c45287f50e662cdc6b445fb878e18b412c837f0e360ac42fd83bb8776287c3d78a728bf7388c2fd8a150e8a286a2fdc9310c1e2b5c4738d510ca9145e212847d099d10a61ac816503da159c5f7847709460f0424b807f093e0fbc03c8221084e10a404e810b09fa019439987250f0a145c0f7814f02520df431f85ff02e221ec2fd45178e22199c3e481af06b6091a205c1af048d0d6628b835903da1944205871c90b7002400a440b8ca2216c205835d0b0e2234467c3a7001922fe28d8a4e911b0d741f886690ade04543ac8033004121a66b0889890b719441ae85870ace0e9c413c0090ff30094667465186ba161c3c88387158a23044f98af90bcb1d2422545178ff20d62163c2c713ea0b0c51042c7858e145a1acc35906ba161c413885b0bca194242dc35d0add209e1ae8ac50ecb19442b746fb96c624fa328c00d0012249c1f94511950a292c51b8aa3153a0e4e66f8a7886b30e4c390835d0ade0e4c2b3856d00f60dfc3c087790e5a0d64095886907e50e4e1ae856f0ace216c37d87650725136e2888aa10f262a62094c09b02510e4e1ae856f0ace1bec03d8827084e03e43c8862d0ada19a43a78703072601ec03f83650bba089439385011892034426d873f0ca121ee178866c8df70e3437d48659536288c3db8a7690b701ec413825904ce208438d87810cc615b216cc2250b720ac416c8793074908961128aa315361e7c53b485595062a5464d8a9a909b24c43b4484b905e20d639f8a41136a29ec51789d314de2e6c4ca482f950a292c51b8aa3151e252c5d08a78904f0fc41fa8011124d2086212847d07e9207e23e871a8f23105c1df83f0889b2a8c54d87a1144507b60f68d75089a002a3bfc74514b51946502865119c22cda288c7910efd113628887250899200e13b8a188e9f1d3c3b2c3790e391136226856c8ad324c43b28a82889b1e940f6844d0a222fbc2b385cd0e4a07ba288c1ed00261444401861f1026207c005811302ae15a45f7845504360fb434286590ded207e131881d842a0612409c3890716002a401c51103da0d742b3815700161fe61c487ef87061c723edc7930a411d9654a868f15351ac65448a8711a2286a288c1ed0d62105c21387650c3e19742888bef0f4a002c0ab87a50016054c281864e8f4b099c12f86848a2314443ed81570f491f6e2b481070f4b002c4bb825f03091d9600983f306ba0184288474f937e2a8c5428a8f141e2a5c5128a9d04ee1b441968d648e3b254449e47038b72320237dc5cd06dd1ac600983ed00c211dc288c5110b0f055c0a785688a23003c08b856e889b0e3c1c6800a83db11340f68427082e0e9c27e8c80825304a408b41ed8c3607b2166c2cd146629642888a748adb009421fc43f151507b603e81ed089a004c00783ef00c211dc08b8586889b15b42e88567089a127c358842709fa1bbe392864e8d63004c30d83ee8d532a7c39d8a5a8d2b1d1452c465593fe1d14502412f81e603d409780c08ca329bc5028a1b13a61a4c4ca464f804a19264c08a588c7f0df40ed4613884e182e20b84fc8adb186c0f6807d0026003c1f9835d00c2045c2b685868887110c51f456d8ba215b22c3c3a70ad107b630d81ed0026161c33183ef08ee2b142f2c3a70acd178e39f8a7a8b6b184c49f89d5032e26da2c3c5870bc616d22c3c5870bc6159c226801307de0d4c2bc45e380261744562844d093e0fbc21384fd070e07ba2c3c1ed0026161c331865707e116d62e585788b0f186c1ae85670b9617442bccc83087b009455041ed887a1c940f6452785620b646418a79146e2a5c547894319f63052239ca8d0e8e27da0f6c61b03d90e9e2e58c80874b31fc52e42b194b61d1454641ed887a07b400983c707e60d741f8806100c611f42138429082e19a423985bb0b962b3c2b7831b05621c9c0d942b180fe0ac2112c225153a1e5453942b1830a071c1b982b50562351c39080f5074e14541d28521044b08943d58a788a432a743cb8a1e89eb13d452e443d8c3610f228acaa309b71cfc54643a589b60e9227aca7912ca292a26dc745072912d654e84b38e7e2a22239cacf097612aa236ca590b6a29d221ec43d124a0c5c086831b0cd60fa4032866d0342091c0f18184887b07b41ae85670ade172c2dd831b062e10f43bc87db06e607ba21ec66d087a068c39a44438b0629b221fc73f154110f60c281bf182d0b6654e874114ad07b600985d105b207b439180130ba20b640f687250ba2102e1ae856687771eb43d58a16874f0e9c1dd898d0a2a28f21ddc5090a1e26421d3ca4f1472147c4c743a5949e28e452b8cc914a90dbe48e89e70e8a27ba16cc567089a0b620f6c61b03da0c5c49241ed83da17442b384a30f090d866cd8a9b153e1ec453b42df804a2a7a0f7c02513ea1d2452c41ed8ba20ddc1c3807d0026003c3ee8567089a127c24b835d07de24942a184fd0e6613d4214831b021a17fc06e806502e203cc18381ef03da091a16cc72b0c360fca139c4870d0509460a9814d064908e6546857d14c508ce030806306c1))) (q (q (ReplayFast.packedGroup 6 0x2d5e0958c589683070c15f4b398f4e096a3a3ca8b0e8e27d2401c80313652c962c18a6e963b1a0c130868896372aa403b4b13834206123f7c8f901e60bfc0ba420d8dda083434240db81b61fba583cab300e1036e0e082b7057e0bc406d4af78f1a2ac42b34abd8b7213f2558c4a317dd2aa610b86849523041c0888a9100c924462b389110add2a4665c8074940f0ae415b8033038627ca488c15102511fbe0048911121a0afa36dca751336147c52343ef87de15b2212c427084a17f2369ca0d06da288a358c009022d182e2c78abc87df0fbc21384170bcb250c32743ef99fa0fbc24189010acd0c6e358876b17c6281a18bcb25139d078630d81e083db07b436a86d3150d07b654486db152107860f084ef03da2ac42f28399077e0f04009860b03c2120c1fa88210cc619a418b84bb0636017c39085a90fde00344dbc5bb09550c6e032810d027226dc38e431780260e241bb8aa9052e15c4096831b062e01941238727035d2b2e1c2838312c92ac630d81e1090613bc1f949e78cae198c1f7460b8c36182a4dbc3831b65182e30589e7178226da2f2c3c10d121e94558831b0ae2055c2f249b783c2120c1fa8427136e182a554c3890ba200324f3c60b13ce078427489b7877e07b44db856c93ef084c34449e783da182c1e083bf104215b41c4838b001a174437384aa8733055c1cc49c58b9a250c57387848f531ea453b8a9f0f6a288a305c1e109de182a4dbc387128607ba4d0c5d10dd631724c7cdbf16d51ea63d48a210f5e29d23d4c7a70f52285a4a1c5cd09f9182e305856c924b1a14344845b0ded24660a989f28c1707840f684ed0b9a182a0f6c61b03d923762af868309521bda3a7c7370e9d23665058bb913b1182e5a889190c151e8646c88dd14e61e8450b48dd8f3e1e8c50f48d994f22a743db8a24919f165403248999452293c52a8a531816295a290c9010ad91136290844c90f7099c3c24783830a01da286c5250a1a263a3b2ca7515321edc510424b849615e66cc8a990f5a2882125ca23153e1ecc54d41ed83c2092c0f681570abe26dc2bc8ab10bcb12a40064579849607840f6855f136e055c3c18df50eca179424183c70c5a0fbc43d8c810b32163c0ab85730ba215e243dc6630c9d1e0e55e801316ae00323b2c21118c6002a0f6c1e109de07b22bcc25b001234942bc886a8e9f2ee468483108e6f0ccc19689c483db0d7455e801103d90b264d082c914411ac650188371431179612581e1090634142f281570abe172c4db800d13e60fcc57b83ee8bcb07842418d050bca109c27e45e589060fd427484fc8b0f161c53b87a31445161e3cb8795142d092e0f084ef049515e600a87ab171d08762b4821c83db07b42b8439980fa053c5f7857086b32a0454f8b8f1531092e0f0835d157a00440f683590ae21c84125856c86b3078424183f5157a0d741e383590732055c467862d0ada198c334874f0e3a1cfc1bc89b50d6229ea1ccc1e1157a120c1fa84270f220d7427e8c8106b300440f68571049717342e8824b06dd087645388e10ece21520f6c12d029e045a0f0c61b0bca0e646ba821d0af227dc4ba835903da078421383df0e6e161c46e473792ea241a0f0cd7519fa1a0c254892503c117966ba821d0af227dc1c385e48af308741ac81ed1a9e2b642b38033006e33f4213850311ba15e42c3c741113115e60f68359043a2b646a780370066109c28184ed870e0dba1ccc21d06b207b41ae8587183a159c1cc86830f0612a400683f100f21fe433186f68733099c5588076843b08741cc83e703da35d41ac87a50af22d5c00484ed124a2262276c3991aea0d6410e87a503da0f9c2bc8b570012173427645798f4a15ac2b383ed022e116c02f8d810d0a15e444c87371146195c37b457987da00cc01b856708b62be4276caa911b90e661ac821d0f4a07b4276815716ae00341cc865d02ae209a276c359043a1e940f68d4f073219746b98d7f07db319400443999286279c1f6421d93ee07b41ac87651aea2b2c39284ed073208745ab800887330e6443d8578843b27dc0f683590eca35d4565821d084e0f7c468807911b2226210eccfd0ade045c02f821c959727dc0f683591aea2b1c006800913e600dc57c8abf88962aa63a28b6a93ef1e941ac476586ba161c4db876516ae159a3b2c35d0ec9279e031821c936f099c34143598c360d624d2c8c10e8e2daa46acad911aa159a4bac009094230720bdca0b15262a7c54c817b13b125ce1128a971546292c51b8a9d151e302c53c49718a0a13f42a08bb4923b291c549891d153d25960e689258e7e2daa3ccc9251495136e26d8aa3153e1e6454d494388ee0f041f6465189fe194427e493194162a4c54c89d90d22040a2f2c5d10b9a179446049278626282a290c5210fb61eb45124925946e142c52e491d946629d45458c0b1531245e5f88a389203173432748d786520c4a077c0ef056603da44ac73f143510a603f839086b307b46ba842902ca045446a856706b20dd41b98377182e172c0e6874311810d661ac842903da059408a88d50ace1cac6ba83c711ae1c742b3862d07122b142de800d04b6234c461889510d61ebc34b860f15ae239c55f873312b5235e1c1838711ad23663a0844a91af1c942bc85cb0ff123565f783c100f110a61ac872b085122364d289c28853) (ReplayFast.packedGroup 6 0x1e7410b83c10ade043467482d904661e0c0f0835d03ba186c1f1871d05e626b21f1c07f0bba351c1df8011078e18b41f183e587ba0194521820b064e0c721f1c3f5008e018c3ab87590e4e1404060836301ee0c7406c825d056d0d761e08ce9078e18b400685cb0c360d74334852686bb0f04674800d0b96004c60b87591ab10a0e3ce8217078215bc0868ce905b208cc3c181e1078e0a0c2e885cd0f8a003413e8725035e19a45f988bf05622f6c44c41af87ca004c0d742838f3a085c1e0856f021a33a416c82330f0607841e3862d07c60f941ae8301050627841938751075d0d761f2801306b90f9e49a8a7087c70f1c316800d0b960f8c334865f0a4d0f8e0098c1705de35620d7c1af0e360f74337427d868e0be430f41dd878e18b41f383df07c60194337827d0976077419389e086bb1c9c1ae461f863a09541d7435d835e0f941e3862d0cde27841ee832706b90f9630f83e50e37383c1aec35d00c90b6610b83c105b21e0c33186570022207c1fa8061128e15ba16cc7830e420b622c3c587154629e43d78a2485b31e0c32b8663103e0fd40318217078233a43d1856f021a078438d8c810b9600343a8872705b20d8c18e471b8f3a1e0c3318657042e0f04119881f19d21e8c41081e10fa6223c2e5800d050e1d6438d896311a9223e641882e903f1c943c147a38ba23224006479d83c21e0c60587028f3728b451f852313251c3e38785fe8f07085c1e085210acd17962f28aa114421e8c53a45e58bca1e743cd8a168bcb29e43da8a24884b27240cb89aa87e3095c12343ef86920d76105878284d3070413441dd8416077412342d984aa082c130881f00c908ce6748b7d163a003210bc1e107de085c3c787210466159c23b89e70f120894212861b19f908ce11983ef0e4217940f083f11956307467482d90ba21734447800b042a32245fc831c85b30fbc10b872105b20d741f743f183c208cc64682170f1e0fbc6638c0b12ea1e1c46188cb0dc21eac00a435d8cae198c39283f0842f0fbc10b85670c360d7210bc3ef0e42085a46ac2b70e390e9e2f18a84842f08cc1d38217195633a41f785e503c2235463185d1001632245fcc61b0ea22fe4392824107e219a40d94c898f82301a631c3a7042e0c9c1e3862d0c36278664485150e7e2a1c40e8a7a91ab32ac60e8c9d0b9a223a1d3c217046607841d388d51c0a318a1d3ccab183a33a41d385d10b9a223c4f0800a874f32ac6748c9d063a08541d3800a993b32ac64e421787de08cc0f08caf197a2b642b3856b1c3a044c12082170ea21e2210bc47713ce116c10b8868997b07841198c8d197a331e0f08233191a327430d83ef06bb1c941ae4caf84660784657856708ee37e2657c1e1046630cc6578cbd8b9a25d44474caf83c208cc6198c9d0aca0c7a64ecc1d10d1326e26d85bd06c13236567856518311a262b783190d1125d62e981151b6a25d2644ca85152e20745514c6595262a7c40e8a8098c7159c2b58477021a019262ec20f030931665448793151d306e3488bc318952fe63c487870ba22fe437941dd83ba09a2522cc1b1489306610d83248bcb1ccc2f284270c360fc22f2c7270bc9290e2b483bb043a183c56b88a711ce231c42689bd151a2a6c54a8a230da2306249ac583148508761dd856914f62a0c53f89b3143229f422186d104ee087449a45e58bca15b240ec93f15662e2a3c8c00b038620722f2c61b0f2217925edc745164b2a245208a87164a2f6a40ec81d0015304e3418b1d0ded08ce1f7872104652f06068871c84670fbc3928232976326fc4ee8c59144908ce30d823307de0f1c31683f10cc62ec411289110a2a1cfc5448a7b14822c945c74bb18c360fc41198bc1190124461128a8515462a745258d6314f10596488816517de01f40944afd963a2df45d8423384661c841f7423387de1c941194a5194f626d450d8c7b13a5280e559860e93ff0a5c12349fd8e8a295a119c1e107de302c1e3862d0c360fcc1f8879100c2018c21386630cd2250c4fe87c50e4e1e243c382330ba636341d783b3060605ca4fecc0b15fa2236393886590ca280c4468a0113fa2fa44ff48658776219451f8a49171e2912432c8650776294454189bd14b6276c0cb8be894a3270c4728887182629445c78a5690cb0eec4328a7297d314245f44afd98162e143938afd147e29245208a451356284c4e48c598d42346a57ec3bb183621942c18a83137a288c4ed819715fa31ea432ca7714da26c44e78a17059e246a42ac56907762c9460d88650b0626f45118a9510aa09dc36888a7126b231c37f486594ee29b44d88a17126a0cb413b8d6487770eec43248bf991a28a445f8a38988b2c945204c1b9536160c5394b25964a2a32605c7c31b09270e3b587371402270c60789fa97e3250c61884a708052d6e39b8b5b13852f4e2dc856681d30adc07482be97a324344f982bc978316e43094b8d813a00ca5c2ca0d1402160c4fe436d940a0db450d446d88da2a824c7c00b131d2df622d8dfe8f0709fc1234217842e1e0a011c033006a008a3c1c68512c61e0c37b4b6f8e8a27fa438c56b0ade17445f745198e7229ba187c30f0fea21c2286c50d14b2291c287899a8a1b143451c85191319082618a8313049e08225aec009021608340324b5b867a27ea39ecccf0e7a23021f7c61b07dd)) (q (ReplayFast.packedGroup 6 0x2c941f8470788b61de204bc56d012e0c6e3dd818a86231eec113c6e10f09025e2b680970f92062e48c864e824324140db40978ada025c3e38abb0c9d025e0128a0b153e28841968a81151625e44a6891f0ada18b453a864f07e2173448c8df70e1a1c1c1b2838f071a17cc1138a4718c2160c3788a930636319434b8de311ca237c1e883d9146622a444387f50cce138418989bb012e04840c54227804a15b41f8864f0b9a37dc1c7838d0be6122c1b2891914ea282c54f8a21065a2a044bc894d123e18b41a98ca30ce228cc4cd81cb17b62a4c6328b8b07aa239446f88eb11521fd43f98d1106260c44349822704060814416819a97b70e3c1c685f30e1a06da416c82d1bdd2ebe1c685f2970b0e1c70f8db696fb002c006886a964b0e1c6fb49198b9a246459243e787ce2a5248cc9e1083e1e8c6fb86e912312d4e358800d10cd2c962e689e10f4637dc3748a4307c92aee2de8c5113c2290c4e287a30dd214dc1f24ab5871a1e1a12dc38f04b5290e2e68153029e14642b8431b86362e1422183e70d2e35445098dc5142d146620f8518946b16f42ca816d0c0524261c4890900ed28ae39b876893cf22c418b49e18b9a1e124eac0cb0065214e055819490873644429884293932bfc653452b8c22065430745258a56149451e49ab822a01e24c2ca1b05a6274a218c4d30861233e65089591932172c2e789768ef308ec4674689925e01bc43444c78b22131c2fe43579ae2043412f831e86ab1ad40db83550ef215bc6748689163a0d5c35843558d6a11541aa4947801a349249bc2eb00de24bc01149359c1e37e234dc69b15663482492c3650d1a040a123c07908c108a6009822884230684108824692230bfc0b783b69207117411d48f5940a20dc50d48d58d3e356c0044883821a15c225ec883097917ae08a869f162a0c942e78219001112f655b84bd02ba17aa467cdf51c391c6e22e871a91971adc22a84c907d2165c24448bf8012334205ac2e307fe0ff405a892f140d0cfe4818e1c84e309c419f48af8c5a0f1c5d780da913305bc091488f824e05c2446c58f126d21c60cb8d108deb22dc4708be30dea2baa432c0d507fa00da296cab5131a14b45134855816a0ae2427c4cb00c921162b8812d0d75032606480329043158c41081c31249107e282841f09fd20860c1856285c30ccc18842d785ae0b844c246198c32036a40fc845054520266fa856a8fff1ffc51a47f987160e2400487f88f631ec44808df68fff289c2c18a2a8ff30e241c587f88f630e1c1f847a38ba235b23cec6e70f151e0e1c2838300151d9622e83c50d06129c6094759959e086c0c2845b0d0a099437b471b87fa0f12381c56b0ace043422880648deb15cc21d85668d3f045456c8d35063e15c46fa85bb027211e42d440039a6a000a30fc34918723172001c003063d10ae301842b0c01184e55d80788be7002466745bf8f4a31022ddc591119d158628280cf0aa5149e3d284268a4330ec0d5451997061412213c6e50d890f9600689f31a9106de22d86e30d0506260c481b710190a0e22b800c8467018c5a942178d3e1ffa107c24106c507862b88115041e082c01b8401035f0034089857081b706bc0f083e501b6202411940db8506186c06d848307ea109c682821687cb0a0c30d81af03c20f941198c0b138d08ce0d7828301b6120c30d823307e90f96141861b01b6120c68281af03c2271c1f2856c89df319420bca21067a2762190c32103890fc6012874687cb193c1f1cc510bee250a16cca9713aa340c50e428389de036a13fc0370066140a0d7c0db090614841f882d9050607840d78c0b07c60fd4334827e87c706bc0f080db05061484605848307e20b6432f827f8e4216a41dd805f026604e42df41af81b6120c29083f105b20a0c3c781e107c6164c2ca85f3089a019430d83f3035e09fc64943e38e42089216cc6570cc60fd2141c52101b615842af848303c20f1c31683e30a3216e42e685cb0b9e0fc41418427082e197428089f318260b6439083e485b3149c16c89028a4f16a409c831e85070fc428c85cb0b9a16e429083e301b6157c24183c707ea304c39082828a3314843908c8103c2148460583e301b615842418573078e18b41f885a900be04cc09c851907ea19a42df831f11191466391852087e31c9429043e38a42036c24186570cc6149a1aec7650a321ed41a8c7b1143d0c8612e83f085b30d4419042178c9e250c2b640db842e0f043c1872101b6159a119c613190108761ae89da81b70b6410b83c104661e0c00881e1078e18b406d83e3181621c42e985cd128e23d402f81270c3616ec1ef86690b7e1c9c2b4821d0c1e22bc4278865170a215452889ab1392346c50945bf8f8a0ecc6c687868b7721c44a380610a4f1c941fa43e381b60b6410b83c104661e0c1e3862d0e4a1c0c11283e307cb24444f087270a2a1cfc502833313a50f8e1e383e1050725cc11285150e7e321c5378a410a362c9213ec5cb0b9e00320eec4a90de906be2dd85bf0019036e16c821707821e0c0f0856f19d204343ce80db0f1e08941dd87870ba217344b1800d04fa06bc180895f06dd036e3ce8217078215bc0868ce905b208cc3c181e1050607742e885cd001a1c941f180db06dd0f8e30d83c70c5a0f94337435d946a29244de8a8314ee2e6c4ce41dd8506) (ReplayFast.packedGroup 6 0x24643c4836f071e2afa0a2c745089503ee2b680fb0f1e062c0a28311039e10ac0d341cf8622073c54c8a750f6e288464381e30dd632f20e7c311055a09cc64381e30dda1bac1c0800b001200340e788c283170514115818b0e5219b2115c0fb0f1e15b41158667033e193a156c7b30f6a29ca139c351142d08ae0a2818b034f1ca4335419f8f0a09cc3c4418b81f61e3c0c5856c828b009407d878f0ada062c54f80fb0ada15e41b08c6307e103ee2b68097004a03ec0a2819f034e1984327872f15322a4c54f869115161b4448e822b0f0a3144139cbf110a108ae50587cb1442354447388bb0cee10ec108cbd3034230720d3c097004a2a640a28a93033e2a7c34880fb151619cc327841f034210ec4a488bb11ce1cc40bd41a18ace367c2b8419f8e5203ea0a2c0fb0e5203ec04b856d033e0514339864f0dda1bac30c861d0ac105160a2856d004a067c37586ed0be60e0407d864f0ada1cbc3308d1d0a31067e07d81450ada193c30b87b0828b03ec01280970ada051437586ed0be6067c6a7856b0ace044408384550cfa1a044518065034e1cc41ad81a113fd067e2b68025028a1bac37685f30c9e009404b856d14861e243ee85f7163e035c3a34145804a288454f8a0b012e15b40a28d4f158e15ac2b3808901f211544fa80e50d1a2f6a0a2c0fb004a025c327856d0f0a32ac3ee85bb0d7a2fcc10685f281f7009454580970ada18b433680fb033e051407d856d17960fc20f1c7bf0f11067e0128097033e15b437586ed0be619ac327841f0397035c1f840fb804a15b404b81e30aaa18b454c8a0b0cda072c51080fb0b2629d45408a930d1e067c3678a8b129a247c108856b0ace1cac07c843b0946291c4a486f3117222f445b82491152212441188c70c221bfc37e822b1062235c1b5839d196a31c2108c09703c6155431680251532282c33681cb144203ec39685550c5a009404b8a99141619b40e58a2103c603ec2cf859d0ada164c0cf813d0cd6276413982110c9d09ce2aa862d012e2a6433681cb01f61664523857314ea19ac378864f083e0314068899b1392205c4be41e383c61cb40128a21033e15b437686eb0be6078c4ec864f033e025c3358025141615b45c58867083e033c70c859901ae266c53a8a4713ea0d9c59041e3804a067c2b686ed0dd617cc5108a81012e19ac3368a0b15322a7c3508d5111ca0fc41c787890fba078c2b686ed0dd617cc1c78a81115222bc39a82e500de3224327419f804a025c336856d0c5a09cc31f8c871516051654f839b15022a64549868f0da2282c0e585550dea231c37f826b033e15cc2b5856708762bac45c88bb1152239c58b817b1896061c17b8327055a04a41c081450759067e54c8a930da22a0434786ff0dfa2a7c1ac8bc908d6239447388a911762c5c4a48aed0456067a429c4e10fd702cc429463f8ada025c0128a0b0aaa18b454c866d039609cc51080fb0fd62a04549868f151618fc2b5856701f210ec4a488bd1046235c418c72d13b11fae1b2878c8c7f00942aa862d012e2a64505866d039609cc510863f01f5066e37f88b5118903ee5408a930d1e2a2c3688979129a247c54f8d51065a359447288e718ca306c5ea82751152232445d8205162e1bf44a4846b091a364443f883100a21fac0cd836b01f6040a139c0250ada09cc5638bae97b72a4455485f2975f0fc464e8bae84e709cc31fc56d0ee61e12139c0251502025c54c8a9f0d42282c2b6878d04e62b1c2b5808901f2053c4fa80e50be60dfc510427384e62f6c31f4cbd86fe0e042f9463f81120fc2072c32d1aa20d9c07240898c7e02245d7cbaf0f192f5613786d91ac9210e25184608b27362c2c987bd0ace128c4288788833f12341018843033d08465f88210885301f42144211883e084429f8bd501b132be1c6878c9957290c6184c9d871e1e32649c07d0022115c08b85708857164c2158d8b0dd61bb4416856a8343041c0888065034201d2644c41f1912034c4f94c898e3600cc20f4c878f7e1e12641c4a30de5318e3e58b4298c31ce45024c5d8f9624b260ec5f7163d304e3758c6097e3129c6d34845813a2f542b884790ad5158638d841f13e6053406980d7006615c40e38681030908a611982288a3315841f282330ace15ac0a685188ac315b41f28a430452100c2b08bf0845311746a7884504512fe621d894892870ffc4a14aa995522d7403b461788b6185c34147b198621ec4521837f083e0f925f9c45b047518fe31f878c97c72e2c3c4425b8f12099c12d4bdb88b6248a5c5c2671486107c5738da713e521e60a4815301e9219e2b5814d083d1c365448a7b188a21e2139c45504e5084620f8943169e0ff443341e38b1e159c6a78b0d0cfa1a0406d870d1af20444399807506b606860d0818503c608423d8c37f148627ca386c58f161a150c09484f68637121c2b340978ada1ec42b689010ada0c6c2b6818b004a15b41f88bdb004a025c38681b71526122c5c5856d0f92288454f8a0b148e1f1c53a86591466146c32d89bb12f2253448f8df706ca2f8c39889d897c7160c41b88eb0fe6237c3fa88e51092221c1708cc1059e32cc65b8dcb040608141e64bdb97b637dc1c785f297b70e346fb4b8b8e5e025a592c38b0d3e01d255dc56b0c0620b60a281270d611de623c8570812f15b448080970ada))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb41968d5111ca212402e87c30e3a330c4ca8b671891017629c856100ba1c720e1c147027231bc1fe83ff0a7213fc09180fb08d61f0c38e8cc305d2035406b827f12ca281c39381c304b2097c36981f9162610742dd85ff111e15aa235c147027214e409180fb0ec20174174871c873b1f542a783030ec1051e0a3836f073a32020a3ce230caa245c091814708d62a2450d8a2f0d421eb432283d714063542235c147024604e41b78a4d08d6048c64087270272302c3308784828f04e42a5812301f6051c5448a1b14a61a843d6832d0ed22394424874913de11ac2b0c7610e4e0bcc52841478272152c1b7814708d71f0c64042e985e60ba43694147824603ec3b0872705e611aa091c1390fa216d409182ef179a1862091c5b502721f4407d85610a7213fc11584cd024618142fe8133028e05c22b0c36f0ac204e2091c7d1099a048c2fe80eb1a8210dc1df860a8bf30a3c0fc81fb02fe37b40d883b7048617e22dac13901f61f443b0853906de03ec3e887610a72158664087d11816204457287a3071a0e3c20f42cb91d61fcc1654139805a04e220fc009001a2dc4421806108f2045c2b54139885604e41128561151a2904622870d11ca221c39389d319021c74653841e8ac304e41128c810a2a1c7439f872715a6330c5258a9d13ba267c2c18ca7165a24aa09cc139085729bc39f8a78827304e43938c8108562a345208a1b13a6355c30e442b99021c9c09c85150e3a1cfc6618a4b144a0b0c4ee413982720eee177871c827304e464080fb0fa61d8429e856b0ace19cc5c1850501ae2d3c030805f16ae0de44f9845b0946125c3658714872b0d9418941398ae604e43c787d31902145438e8cc30e4e270c472888713e21cfc5258a79133e329c4ee43938c6a344209cc727189204e464085150e3a330c4f8873f149628941b6ca790587355c4cf413998921c9c07d8c810e3a330c1778761027214f41478835149629e41618a84858b161c5028a8d151e29bc50d836d132a23d46ee8cd682730b1409c85a8858b121c1624139827204cc1db42c588fe1c7a0c5c641136503ee07d872103150b0e51b89bf1736267a12dc9dd146e30044df418b81f61c9407d872304b62814546842b13a60ccc1c980fb1482062c544862d14f60b1460587c30f0a0e543348a2f0b6a0f5c52982c30dd62a1c1b7881d073a1eb450d42c38f861e141338b6b071e31740a489ef1436376c161854f111626521cac39301f60b143e187850d9e096c546818b151229ec350842b13a618b433789b517c634cc2b08a1a858b096c53d842b13a60e4c5468a0503162a2407d8a6f188a1eac5dc88e510920b143348a2f0b6a0e5452942c594f6274c4da8a5112360e7416289ee872b29045468a6f188a1eac5ee439384b6290421589d30726062c12d8a8d18b203ec1dd8a7b0cba08ac1ca43bb84b62a34502818b151203ec31686a100e2239445483bb0cd22db451743bb95121a8403888e511520eea1c9c25b140a2a3421589d30666062c62c8a41151203ec6228bb911ca22a44438849072629ec32f89b5190233cc30ec71d083f330c4ca439394de18b4350839313a60eee5d989b4872719a451783d70a36381a139c9f3001204ba12dc0fb0e4603ec392842b031603ec139825b072616d4334841f0a7a13f43be878f0f861f142398bfd181a277c1dd86a114562394454827b181116d62da80fa87270dbc12dc27301f610ac0c5862d073a18741c98c0b0f861e14330866908d6283454189bd13b6288c12d8d1b0dd615a2330c77f071e0e345f68c2d13fa2dbc39b8745142a112c51487ad0dd60f5c40e8a548c3b03ec30e841f0a7a035406b84fd07fe0ff43be89f304fe1d7c1c68ce28c3b03ec30e81a70eba1e244b38961071e0f921c9c3930efe19a4235c7451166272a1ddc3bb141226e452289d7143e065c1678862872711ac3bf427381f61984334827301f61984334818b07261d5c0d346738ad6159c5c18970872719cc3bf87ff148a1cfc221839314951b4e39f8515153a283c5d88a848d7b2a6c36a8aa28d0329dc4ce8a2313b61b4c590467d890e1b32339c77f044a1cfc54e8a4b150a28dc5ee8a5c8cc31c74215818b01f618b428a873f19022a745258a85137e277466186a116be267a32bc07500f201dc5a94431806e01e4218463f83da1b4454b461d81f6069c3ae819e8c3308ac1b746178016216a2dac1a70eba1e240cf87851486258413383e48b3f1cfc4b9459d87ae28da2c9c4550b22159a2bccdaf0ecd15861ce836e88d711ac5f6451980122df2235c74514ae293c5148a390d422e821cec7c51685062e07d8663031620441ce846b01f6195c0c58811151e1994331842b190208ac0d38541106911ae0c580fb1022198c235839d873a3202235c0fb03162044331827301f6195c0c588110e7e2a143318a3714960f5c5518a0f0cca26fc3168a790b0610ac4ee8333032e2e6c5d28be9133e0b1452e8cc313f110ae39380fa873b14cc0d342ad82fe00d20d3c1a709fd062e0c5872501f5062e156818b01f6195c331862d073a29ec5378a8f150e29045178a8d0f2a1a5c1eb8a031b890e7607d8657055a062c331873f105d0d663cb8a1886a30f5c2da42f78a723202156c18b01f6198c139cc81045714e458f81a789fa2e0c0d0418b81f61f043c286e90f46) (ReplayFast.packedGroup 6 0x15c41c28977022a17ea2cfc2f30b7e167c042412182420c8c1f246618e7e29045378a1b132a274c2f5cd571519167e17985bf0bd5147e4c589971bc6264a0f6c2f3118a230a0f5c4fd09fe07ac1ff81ec88431084513851f1315108628d852913190d3627e84ff170605ca0e1c437086a11f426940398e3a00e442d87210fb2167c0e187270a2a0d344f887230da50d3629e80d105ea0d3428084210ec1070e42d86610a821c8439381c28cc3167c023872110b61c9c1a681c3828e070c28a459f8e421f6442d803900ba173c2e587a105e61c8c288896505d2070415d80d100820adc12f825904ce1e9434581f30486159433e434d8cc2034417a863f025d07b65da80cb8ae22dfc2b540398e3a032c39087d90f42216c3938723184e0ba4288802100722a3c5128a85153a26fc54b834d13b900e60f685e300721cfc4f54039952a276c5118a9b007226f2288c2f318690ba661385111166167c0f682e88bd7172c2e784f9121a2e62042c5cb0b9e002c04245bf870626b22b7c9bf152e0d361a680388187045401080d50706027c18f813501851206179871c85872c9c3ae41eb89fa13fc1e18173976a15c2065c72701961c8c0b9876310b615bc29e82c303d621a4240871c848309040d9448190b614f445e87b1090213fc3aa85670ad6035c33f89f28adf032c39181730ec6216c2df856f0bd621a43ad86730b96173c38e8783140d19ce42d87570eb21bdc0d982330ce51d5e3d8856b0ace044c22d867f07c91bde10d8821159e1a1415b845b04ce1bda2f5c85b02e616fc3b185eb022a2c543ad87650e3916fe39180cb02e61d8c42d81eb11a2233c3d8871d08f212062e585cf0f22090c0d9447989fa2e0c2b341eb8e4605cc2b7885a819705cc3b187d90e46216c065853d168e30d4179856f0586241c10d84790b96173c00581bd162606142df86cd090212140f545bf8f4a323223cc4ff0eaa0c8c06c42c38bd6045458a82c30b9e11e400442c3822a2c5427f8ad9064631ac3d885bf13e50a561618a24819705cc391876310b6032c020856f11aa235c3ad87570e3a1a240df83830529235e007885b119e1ec446b86730b96173c201895491af086c1798689037e1e0c58985cb1c39235643488d10bd6045458a875b0eae1d940e480491bda348a3b2c0d507060e1448682ba8adf1d8c22e87650f62353c2b7827d021a0864345826706c70c74122c24506c5234643485eb022a2c5420184fd0a02173c4f9847984321e9469182450cf9032e0b987630e46216c2a0830508f2032c462871c919f086c567868508b62e0c37b8267191a13f2462c0d1167511e622e87650f62353c2b78ce904fa30f423c80f109f623cc24283f48197032c43448c38a82330c64c8383010922f642d8765117a086c3ac8acf0d0a06cc22d86f7048216fa45ec53d10d20e9c04283830bd5008666180d105ea32642e5878300410ebe4bb82ba806b00cc01a82ba82e71c8428a40cb819604542808b15080504c61da83af026205ca45cca7b143226cc5418a7d116b18ec13b86d1159122ce53f8a7b14da2a0c49c8a2c9027197c005881310c919f6366867d15c51d9622e8afd0eca2c7446e89c6915f18e46e74891921a27cc5f388c0911f34d410f42c385862a8a445c4b9122a1c02441c10d064921fe696827a84df09bc37f48678716219232fc65f022a36d2432c113183201ec2e98b25035f11740d7465f8dda086432f886388ba1a2a3d8c2330cf9048622d888302410d5e29386b9120a3874635835688f305d40988356864701ec089856b0ae211e463582330b520c8c09b87b110c61184009821e90c7117410d80748133153c04c47db8f92218c3d18bf7197a1f6a431c7c90f121e8c65e41c983f607dc12b81c890b71fbc32740e385e2038a41fc301185120d60228b088bf30c042fc802690471f4433184cd1679205e1bf88fe90230c0c2a88da88fff34dc4cf47ef805a32023edc6e90f0d1f3e004800d00162242295ccc10a551f161b588d68f8702cc27047b58d4a35123d6c0430f591ece2848c8e8eff04443bf474f85321d3a31fc00f12d902162e788d0807b021401e402b82ae00aa1a6c6f90c7d06b61a681ac8bf31f5c2fc47b1822a23523d6c5490fdd12463d78490886300c4218477f98262d723afc361123900f600c803c805701ec015474d8c8e1d3233fc67f159913c63e98bcc82cb13c40b240078a46001a3aec51f12f91d262ba8b788e6f17346d0470d870e37aa378c5e10de11a063e58a348cc30b9c46743558f9e0d5232fc6ed121119562e48c5c8c3b25d456c46198a5e2af214fc5c3053d048e2dc8122858f0a64163460b8ef61f6a0e9c5c303a5116603f84588b6b11a46c843c1878223da029c24500a515860ae85e888d71b5c55b405d8e420172174ca6f15122a1c1748a2e883b13fc41f8504874f14f427f886509f90db629e8c8085d31a3c5f242b18e3e311c267405d8e460172115c147045628343408a488457070c0a3c1471495070e39f89f0828f28944ee836d154504e62a783050ec1017609c805d028e048c28a41478562017609c80fb028e14e4091805d0faa0eec3b0405d8272051c0918c6f0a7213fc0e1805d074d048e29c84ff024631ba0e1ca0515a6048e3e1877c80bb051c09c822b028e04e409180fb03862a245208a1b0d42)) (q (ReplayFast.packedGroup 6 0x8e39287dd17d6008c3c4838710a22b9c4e284a30a0a14d40b9456f855e389469a86e90dce044c44845658f92030a2b1c00b187d147e1d48d268a2f1ba41c4878c85030a0420e44ed8dd22332263cbf709772ce44a340e3871a038a255c725120111fe08880ca884f288407289f4884b28cc53a8a9915022f6454f4221801e0d6c11044218f0a0dfc3ee441d899e1c62205ca9315021a5c54f43fb804a29d216cc8eb10920b643f989e713f50fd60d08461019601845a743bb867a0eea110c22108150fbe04082be87cf17442e9800c87771fb43b843af91522c5a1d3c5d10dd61c1a1cbc009001a00c21bac6d115a10d463238b8e862f10a41c8897712150b6647288eb10921fcc16c8316869b294450242d9867a0a82096c5710ace04b4649427d82260e2c03d820e848b120c1fa423b953a2a143228a36841f223c19241e181d601120d9ca7f133226e40038a3083170e743ea854b086e20fc022412394961ffc52e405d822a017456c410d80c231a202ec779178d0126006800b006500865258a3713ba26fc4cf80071509000e01080030b7a017409184ed1815000e01080030fde16e402e40038e461c9c3908021190216e429c8c6f09fe000c08687d503161d5427884c713e60dd4024418b8b7213fc0018479170616442dd8e0f03c20c741b98375069a0f940b7815989321812086cc81004214e42dc810d0eaa13fc0ac871c8007044c0a9800282b31c9c39083a7083a035c3c1879111de0b6418e410d8e3a008464085b918de2e0c2b881130a7211e42dd81e10b2a15cc27f87230e4e31243908cc302e204343e881590c0a13141f2821d07060c7419385150316284c525842511ca340a0c5c18b146e28945428857137d062e0c5827d11ca22a42f1835102631cfc517410d804232042dc8c6f170615c4089853908f216ec0f0857309fe1c8c3938c490e421134613810d15962b9c15a8651047606145898569030e062c10782450ece2f5c2f1410d8e4211342dc8c6f170615c4089853908f216ec0f085730e461c9c624831d03660c9c2b485150eda2394454810d031604c41a88d3113510436179821d08021a22024ce0f00061a7c1cb831d0226043425d86c700910e5e1cb8934843b0ebc4f9821c82731f443328138875f0bcc2df4357893e10ba122ca8f153a28942b78a84841f15a42268aa30a2e0d5a0d9c39700061a7c0868df903660914107875910d10e5e03185911c3905660ac89050d0d0c8e3ea854b107e0e7441a40498092019430f83ef10d20c8c4b243598c762e7a1abca8d15062a6c51189db10fe26f2191c4c107f60a0c4db42e991562f7a16cc8ef1106083a0c5cb49031628b2162c7d10cca17e409c80408317062c53d427d85b21dbc3b5869706b108ae12181b084172b6410a820b0e0601da04cc30302de026210ec2f3173225dc15c41c38faa05bc2a78600836f16ec70e41b388ba353c2dd805313ed06be4a789f8828f051c089869f183201d20a3c07b00fa06ba098c569117229fa010c02d0041030e1bb8788804701f456d838b10ca04f2010c85b0042008c02e85cb0b9e030c0a383bb12ca1c7429e812106f20ae415b84fb0382095c02281c30ea204c2061c85b004601742e785cb0042030c0a3c71d0fa60bbc0908147012b243404a40c38e461c8442d802300ba173c2e5802107762594061871d06f224bc15b8a0704ba09944314147850e0de40984033806e00cc282402380461c72061c22505d1008e393802106e61c8442d82ef1656035c49782b719321c8c01185cb09f62f444b18a0704ae0974362831d064a383c2b28c2f078a0ed41ee878f0fa60ba2011c02300420dcc390872305de216c64c8b2b01ae051c15b80c31095051e29e83a70eaa338c00540c3926a018c22a8e1d090e2b3c2b140398886267a011c85b00420bbc59580d706e624bc15b859f0b7e01bc486802308ae10042b88567021a1c842d4847f0906121c25588f309761f4c14786650e3d008638e87210e4e216c010805d0b9e172c0618121028e1cfc01c412181a20bd41d78c9881871c842c3872710b6008402e85cf0b960bcc06181c10576034411540c3872e2f42042c285038207e201cca1b136a265462282db0589008638e87210b0e1c8c3938c4900720484331885b0a7a06dc010804504fa06cc042838301860c8c1fe8435078e19845478a25137e2a8c54b8a85067a0872191c08f120e13ec5a041b38e461c9c390853d074e1d5419187830f22012461d81b284fb109c0428356843b18d440e41218e3a1c842c387230e4e06dc01c885b00420874090827d142617ac50d427d8e4e1c8c390821d18920cf41f388e5115227c4212827d136229c4536869704f509f6210827c884b1c9c6248d0b131a109468b427d8b06355c28f41218e4e1c8442d81210b96173c213808504fa002c004875b0069109e1c184268a4f3714559893e88871cfc4ca41b790b606dc20e871c86af0d5c3aa84ff064627ca20ec53d05e6167c20e85bf0eaa07b606b89f2836f1c9c01c872103da2a8c53c8a4b0e462a145478a3717421a34417885b0242149c0db85cf039907b60f6871c87cf1dac3b483e70d2e110a2f5ca17142228646398a1c82430d5c09041c9836207220f6c85b03da1c84624873f148229bc50d85eb132910762cf82f31732141420e82b9037e) (ReplayFast.packedGroup 6 0x27418b8117085a004447e871883b7009420589d914162a045108a8b1a3626ea0e4c02514162a7c2058426837b0e345a040d381e223e40218306810b0bc4021808481871eb418380f0813b0a1402f8d430e3210b40e481bd03f1026e14282688113008c392809d0112163c2de8543161a1cac563856708aa026c3c7824b0c02030c40b882c81870ddc49a409b813a02242de858f0ace115439280230e5e1cac5868ac70a86030c085861d0136044427b86b10e660f1c0ed820c8187027404485bd161a1cbc395858f158e030c3928827029a2c3c32740c380f61bb4061822081131c94044872b06c1022639984ab0112027401187250e561bbc1a9853109fe034c1408008841b1dfc106880884ff010c58440db8c9626e2044c02301120f7c1f583c7013a1c94255827f0e56036c4c78867004a072a13fc3a706e9072e54c8a81153e1a840e541db8d1a00940e5ca9913b2282c5408a9f15162c1c5ef4089813a12ac04485990b2e37d4011829709d613cc0e5801107aa03ec0ed86eb09a600242178449080d076e04e872503b61e345f983810011072e392809d0956022427582970b32165c011831506ea1bbc38d827f09fe072c00543d5874e219c004437580fa116c5b84315813a008c1d3881310ce0c5214bc09d0b321c94140c6ed08421e32044c7330111088603d865f022d022601184ab0ad6022405f84f70a621bba044c0230ad61cac2b389cd013a11546a78ac70a92022427b8431017a204c5a784ff01f6101c21740db8dda17e2061c06100be248c366845d163502760118725013a1e3c3958c9b06c2092c2c78543161a151c2b385fd09822fbc27b8733017d02760118725013a163c2de8543161a1cbc39585670d8e030c1e383e915622fbc06d807d00fe130424f85fd0bfe10dc3e5812702e201943998043052e0a04110811685032aac7128473004a13ba061c09d0b7a163c0118b0d0a8613dc2ca809d0b1e16f42b3873308761c94397872b0ad2030c0128a9315322a7c54584170da20a0204ec733013904b639283f0813b1cbc04e802308121c9426c855507aa15cc2cc8569004a2a4c54c8a8113b22a7c505817b0666239c45d8aab15161b444a48375091a04b21f2c49f0786032a1eac09d09561c942b3856b087603e43958569004a2a4c4ec8a9f141624c4199836518420a0219bc2ff18cd091e309833700ca091c083800c866f01842288075022d082e1058dcc813b1cbc04e4315801a10c204ec4ab0046102439284d90aaa00945498a9914ea2a04347872b153e2aac54586d10dea231c37e84b1025a15cc2b3843b05020c9c04e8bea825b2f245c788e7117604b4575428b9c4a07ba140c67715d22132111c69111ce22ec4a4412d87b62bc42da41038cda01142194089816e152427b4023804612ac04486e1025a040c3c78784825b008c04486e10956173a081c72f0e4a009401184ab01120c4454f86e10bd6282c07d8a81020601f42e587330ae6166c6fa859713b2236448284cf11ca1c5438c88490f920a2c510811f98f626ea081c725004a008c255808906222a7c37085eb141603ec08185730b3637d42cb8905023e116c399868713b207f43ed8dfd06ca1d3a08fc2810be5040e3928025004612ac0448311153e1b842f58a0b01f62b1c2b585f301f21ccc1f2878d124a2762044c5eb0956008c39281030b26163c3958ac709a202243c7824b15760dfc376878a811312ac08180230b1e2b1c0448725080a193a044c103004612ac2f585930b1e2b1c2688725004a1cac54f8b0d01f2353c50585f30dda02244fa811f15521a3435d80e50d02288208fc725004a008c081858f158e12ac395808913ea2a7c58680f9153217ac5058a810d421e1407287cb1441040e25580230e4a040c0e7836082071cbc081813b0e4a00945198a9914ea12e454586390bd6282c4bc894d123e12ac0118675150204b42b98df50b32088c54f86a1171e10943b3857907aa237c47486cf0dae1b643fa88a109ae2adc166883b0fca17bc6868337023e0c52096c725004a2a2c081807d0956008c202869482071cbc0128725153217ac50584ab00462a042dc8ac70dd6116c09685990ae21ccc6188a9f01f227641b286a1020516e639280250be616e432745f983b60dfc3c645eb804a008c392865f074e1cac43385f28b9f1f1c3c245cb9a9e159c2b58455020e241454845bb874e1fe43c644d798621e141c087dc880b353c2b58403029a2be2096c4ab00462b1c22d812d0b2e101426b89a08b7312ac01186ed0e4a30c41bf81db8e56076a23cc687046a1c621f2cb1d0d0a336c12a871880471c9425580230f1e1cac37789e10f12099c23c836107ca1ea223cc58f0a5e11e2011c4ab0046163c2b38b830c321bba2a3c5471a0d030e3e580c28b2b04a40f3c13d029e1e3204ecd971905008e2558725004a28cc5498a7515161cac54f80230fb62a6425c86d10c721a4460a88c7116e252421d85670ae615e2011c6ef0e4a00943958a9f14ea12ac5108023034e282c2ca832d09d61c940d385351336159c2b58b8301f214140a6809d03ce30c41b287330b3f27644938ce118d9008e37787250e5612ac011859f1bea15bc1f8459f8ace15ac56c84791706044c29a8505176a079c71245958fba067a1f2c7a307020f922b7c3870add164661887050f11))) (q (q (ReplayFast.packedGroup 6 0x2fc42148c30829f1dcc2b3414790ce008c067812915f210141148402825b14944c6851d132104a60678d88822f008c59984030aa61cc431180131bd206aa08ac0d715f203c44ae8af719d2188c1e18113855a21da078c153029e06a457c404980120122077c11304fa004c06540c5818a30c206ec78d1b8e1e2206cc0d90be60e2c6c780f081b70abc1c38dfd028e224206cc6eb0f0a116c562833f0eee084c34340d39c4a0e1c062ce0b0de5030e11b821e817316044558698807b00f4208409f813e2a6406d8a7e813f24cc32189ba813b28cc1eb8a808113008c001807b00fe00cc0118981004a29d452c8a4701122a7c04e837f0fb61e243c68a9915161bb44b18261152630ac34888e71176252421d83f10a3e35dc5b8409d811200cc04e838d07e102763c4878d0dd21f72044c03301120dfc0f14089804a027c50580330112260452c8023148e29d403d807f14420fc4657838d0dda258c07d8d7716e202744e68bef07862be427e80c501a2266c2a98433008a0d7c4ec832905862d9a04bc011012d027e01983890f121e3413083f10eea349a04ec07f07ea06f403b409787fa36f2044c6e915bd01763708d3c8067008c00189008047008c04480330b7a1f1c44640338112017437080330f1e036404e87848067022402e86e10e4a025c077859b1bea241401987c9018500ce0778df501120174370859b120a32e448184ab0046232c069803300ea2a4405c809f02a61e32069c0ef1bea022402e86e10b36241465c89030ae60364255872500461cac08a803300ea00943c6836502920e3c5b981c90a9202dc069403380ba1c940118089012e12ac06c80ef0dc237d42cd8905022e32e448185f3001200cc06e41178986116c23c411581121b8439285ba81df0174563872501b212ac04486e10b9617cc1f68d4f001627cc01b8af901bb1cec22540d980ba12ac04486e1195e04b2061c28d0e2d02f64b381ee813b174c2e8872b0e4a131a02ec7250e5601743d4878f013a2d0c1f8409d81121cac392805d0f5217442e987db013a1ba425d409d8ba61744044872b0e4a1ea43c787db0f0e0dfc25d405d8e6612ac39280230112025c395809d07d60fa402e82790f9202f406185670ae2166c6fa828d168a1ac41cc878881871f245588bef09862d1438a828d0d9502f62b2808880bb008c04e83e907be0fac25580890e561c9402e8165017a2ac437486e70ace15c40d0882d0b361ac40ed80d90732195c0618117037e0afa061c04311f102f602e87250e5612ac05e8573018608343c640c3813a02f4274859b00ba059401183df07d612ac392872b0f1a0e640ba80c3025203ba061c42907ea030a05ec09d00ba1cac01187250956159c2b58bef01f20d4c05e8af706ca1aa4012811514e902f601184ab013a159c5f780890986127c02e872b07d61c9404b8549025210da02ec023013a0f7c25580890e4a02f455886e90dce159c2b8805d1bea044c2b78562817b12ac712812c813b12ac044809d01ba02f43e482210dce091c2cd8597125a2d4a123c0890dce15ac197814f083d088604487c90f09036623f8b52817b036405e85970b36037404e84ab0112008c392811704421e343738b530c9e14c44a0422181ba02f42b980d90e4a1cac106c365004a07220f5c7391309072653a89d914162a7c510899b11b2377434941178e4a12ac08b40d98e5e008c2a480bd0b2e166c06e809d09561c9404480970e56036465181c916a60e3c3c687890e1209fc0ed41c9898610e4094c04303b503660118549017a165c2cd80dd013a12ac3928089012e1cac06c86e703b62d4c134804308721c243c4877d029213cc47c40d98046037404e84ab0e4a022404b872b01b2076c1348129029e06a61f28570825312ac3c640d987221e3205ec0dd01121cac1ad809d09561c9401180970ace15ac05e80bf09ee14c404080d902521b9c20f8111029e1e2415f82b90e0a1c2c18581bf03b222241234129895615ac01180890e4a025c06e8567017a03e4395878d06ca009453a8a9f022b288420b859f13350366255856b0e4a037439780f90e56072205ec54909ee036405e8129169e053c27f87890f1a1c245ac40dd8956022439785650e4a022425581151bea15bc06e8117822e07ba08ac09d09561c9439585670ad62b640898283022a210c2518063021a002c39e821f1a4d045601180890e4a025c255809d035214c414540dd89561c940118089012e152408a80dd02260e2c07885710f120f94384842e822b017408a80d90ae10376255808900461c9404b809d0a9206a46fa856f0b3615cc39580dc81e30e2c3c640dd8a9205d439e84c30872010c0f58353060e028406e80f083d7009410641a98ace15ac56c8113050603640058461006e0e5c264892881b3130c1ab409d8e4a022439584ab0046025c03f807b0dd209e404e85730b3637d41108caf01b2004442280cb01f204a406181c90d86188c0c381a905920b7c4e182d911c9045e011853103d5030e0ba85490185036639787250046022404b86e9013a01ec255822116e2166c08b83e5195e09e439581db04d2036457c81ee84d315246894221811212ac28b420d93b22a7c2058a21058e0eea04ec4ab011209e4374807b00fe1c9401180970e56159c2b5872f0f1a09641c68389025213dc2a4830903b6) (ReplayFast.packedGroup 6 0x1462062c0c50a321f3c21a843707d6133446d851d128d06ae05784e082e317f4302813302e106a622286dd0ced069e3ea854b107d068e4a58aa28343296c3cb8a1482eb171429c84fe81cf25bc07341739a6a25ec18f4165887a10240248a4b110e05cc0b2817514f1067e0018a6a82cb05942048049150a22a454e823b0e422efc551417580062dec5354173915205d43908173154505d6525851b14f205962048049150a0594547417394962a1454e8bbd151d05965258887115218cc5798197137e04e44cf80b10a46138a0a9c1970c8e1a84046414f8cba2a3c5428197162d051e4248b671495045e60a8a8e822b255c523411393d229a453b85751491044665082bb057217142e089768217055407d41078e7e298a07dc5d900461772078c5d509f903be26c8c7f169503766308a0a813b13640014091941602444ec40898e4a000a024ca4b0b3a2a12019c09d148d008e0118003006616f404480490dd6116c06e878501de193a024c025009200cc2de80890f0a1e2437685f3071e1d1a024c08907e2012432740ef806616f410840dd88b61bac01985bd15de06dc2b88903135503160068616809300cc2de80d3018a035c02440d38dda32ba062c0330b7a2c7c57c85370bee353c2014089818a022401280d30f462a62069c089018a01f401985bd0df2193c6288785033e271425184a701ca03ba062c089004a2a4c019878f0f8e1f2c3de8a9914422a7c348864f07e203145058d511516037447385f711762fe45e940bd895a2f82044c025011200cc2de85f3017a034c0788c5081a7009404485f3017a034c0f740bd811200942f980330b7a1f1c32781e7017903be57c853b02e503961c3878881bb00cc2de8943034d031601985bd0189036e3538d94818b0e1c71284a3094e0f8c5e94089806616f4044864f10f63142044c07b006616f43c787c70f961ef4327802515262a7c54c8a210d2202f407c80891416354407288e713ea22ec1c68caf04ca2a2c6bb894908762dc2044c64f00661ef40128a9f0f8e2a6454986910f9628840118a470f1e16f41c4808907e230c454588e511ce37cc36788491192266c6cb8359064e26ec1af8b6713b102f601985bd0ad606a42fb84fc811300cc2de8bc9189615cc193820a8067008c00180dd00661e3c04486ed13c202f2044c0dd00661e3c044836101b6089a044c0dd0066073c2e885d317ee022406286b506aa1b842af8682817b00cc3c780bd01bb00cc3c7802310b617343c2878904ce03c40248bf10f46000c1bb835c81b700cc2e885d3098d034e2e98bfe81971ba455a40c58ba6174401983e7066902262f9834f128d00ce01180030c9e00cc06280cb01a6022401186eb08b62c545638375021616a418d86828113032c0128a750046291c0628a9f0b06034c505864f011200cc2f983f101ae0e3c06e8b1113b20ccc06d8147133602c45ba82c10571036e0128a750046291c0628a9f0b06034c1f880890be6193c06b803301960e3c06e8b1111b2239444388a913b230c43708a990de22a2c4bc894d1502072c4298b1681b302c45ba40cb804a29d40118a47018a2a7c2c180d31416193c04480331526032c5f88c3106ca036457c87370876115c54580fb01b62a643ed8a2102a620dc19681e501a20acc15a88eb1146266c0e487f302c6335c1d182db04d626ec0d181f481b7088c61540d98c9e00cc06980cb17e230c40128a9314ea008c52380c5153e160c04483ff093e1d7c0d38a330ae22a2c3ed85071bc6352c0b28a808197009454980c501a6008c5238a750c9e022401985f301e230c436780d913ea1bc406b8af909fe2a2c07d86f30df21f6c2c88a2101b62a0408a8233022e0ff420a80cb0c46044408940db804603140128a75148e2a7c2c180d3141620dc47488a111ce22ec196813b12f2253432780331bc638245758a33040610ec09485670ae2266c119810702c601942f78465091a1b0206cc64f0066022401285f301e230c453a8023148e031454f858301a6282c06c8af9019e266c37987db14420b2c41b40d9804a034c505864f006602242f980f1186229d40118a47018a2a7c2c186f30fb6288441b832d06ce237c3fa831301f206a2062c02501a6282c0118a4714ea193c0198763018a0c4454c80d91bfa1bac22d8961162a2b1c3968365190e1cdc07c877713b228841fb83ff0d0e0ca47018a3303fa0c3c55640d9818a034c012864f011200cc2f983f10e520e3c61886cf01ae2be41fb8a8b179628841888a0b0046291c5408aab01b204a44cd872d10ee0ae44ec81b505820ca4058881f0c55036606b8af907ee2a2c53a8023148e1bc41888a991466101425c85731601031601280d31416008c5238a750c9e00cc0628bf118621e141b287bf1442054c06c8af901a2266c590883081b32fc43c2849f029d0316012864f011200cc2f980f10189034e0118025148e29d4327808900660fc41c38e250f121b3c0698a9f01b6160c54980d90dce129c54c87dd15f230ac34880d111ca239c4cd8887117619e40fe8d27068e329c4ec40d9806602241f8802501a6036c07740d3870e1e2471280d901a6128c0a740ef804a022401980ef0be505960198bf118620df407d807d0112008c1ff849f080212645b885670ae206841198b5102161b0c38c8623052207a40eb82ba82a7)) (q (ReplayFast.packedGroup 6 0x181a0e1c16f076e0ec4139825900c6017c2d381c3051a074e0e981570982177a050ca9d152e2a3c54286910bc213643378a3700920c041f68bbd16ca088445685230fe2267c272816f122202840f880f6833f13640cf4429952e2a7434884d90ece067e2be819e884f02c43f043898e4a290211fc5c1001105ce1be82ed02de0e241d8823f1c420ada05fc0bf02e510963b1802d089910862c18b04883f09a418841538e7e054c4da4411954628945428a9d02a626fa207c57d171d1016016871c82b3170c27e81591bb50fde36c846a87eb0c9c199831d072d0b1e3c28ab504d1038607082c7156a00221f6c1a30afa2e9a110c50703460882188c3110f110fae2e2894087cf31543b543cf80c2132c2418d2883471d8c012840b079e068a079c0b701e50f963eb828f099a35aa1f1c7c7180e0f56134878481b3160c06c43cf8e7e29ec34b8a86834700b40d143c386f20dec00443bb84d21e2a0d6c1ad05c60dcc5958ac307670ecc0a6800e87672e340a68118858705ac16140dd872e03721d3c7c90dc21e1c3c28683094208321ccc33d1ba90c260588308818b0bbc062428189420a02097c541025d0e5e502802d15a50e260b782ed07690e062e184fc84eb146c32283d70d4a09d444288c717210dde39282f50a82034464c80030a02328425281570bb5052e178853f02950a9605582a486eb1ef40db896704d21e22123c6110c1e064412341438282050c49343678a763282073c0e709c10d6e3db888a84b71e6412d41e782a2079a1a7c34f06c108de1688236821f18bc3da410980461c3203ac10900e9035608780748183035403a40b7816e01d2008c011018104660088118801f003c08c435787fe14fc28143558aea1582145c7cb05150d3e3c784db0517259c14543478a820e9219fcc7709f906de4b3838f036d0cd611c8a40865f1af4546431b8b06329a18bc92f00de01d218ac02d096904be06882f5008e18fc393812e8223034418181108627034408842b196620a82039c073179d081e25a8025005a2a620a7c577067a303c597890e80a321b44378839100e014410385b319d504963348a9d024a053c4df41b1845606c403182b085931d0c16489ec86230e2c00441c784c6071a187c5c30f09054e471815311c90c264f48d54860f05dc2ad42fd8baa35b217cc6910371089e37586ed001107761138a4a80632cd401840c7818e077216cc4451c19023e0478982800f29ec0038a2e85973044004400793a626d40038994859327044d189e5130e001c4f141a59af606940658086834b06941348e0a858f1e1c0ab878485870e041d942bd9312269c0038a10856b05bc3eb83b68567032c14542ad850e0dfc1da429784fa1e1a149c6e71c4905e6143817885172d0c32a828a851b05bc2a686068107020c4c6428b8b8e0022142c96112ce0a0e5fd80088503055c07d427f85221c62134c5c704d109f625480fa84e70ec41db8259052509a62e4800884cf1b8c372800880b70b3c02d42478fc60f3c3f2423b8d0a1a2c23d845e846f0cf44b4423385d62caa114c3831b81089e2ba8a6a8447229c57f852a80631edc25c803084432d945aa4211975232c2106c38106fe0022105c6911292155c3b7412d825a1b6a0f4c52d1336291c2918a3280f3374c2be8b9680ef055c5fa407580ea01e403b800883cb291c2be8a6683c72a0c32389bc83b708d414941cf85ce32620e6c7c70b861e2a0bbc82511bd052e0218ca101a22c8c0a581768397175c2ea8008837312e43d585770af106de00485c71241051617c80c58faa1d8204ac7871541023e29183d71701021e1c7800881070f5c4c5403b89721eca01bc0431acd00d63d586a1186d00c60b185290bdd005e3688358802b057c043400d8aea2c12004c009104d002e1478667183d00265b58145134a025429c8947001600240068031002a27cc48680170f6e1e7c46981cd05de0df415e4017801600340048035012a150443e800b001a002401b88db13e6243457a895b016214e44a38031002a14f43e784b9011e020c00b82ef05e6234c45f816304ee00ec3298b4d10362064464887510c2227c5c88dd1081e23c468085ed08de08c4129833b0929025600588a4806300c44d240598cca2c2a018c9f3121a00c417782bd06fa2592018c009001600340188abf006f14cc48340318016003400488db0372025417989f3121a2bd44ad80c510fa02c401b80310396112c0018059039214f42ed84fc80b3002c006800911b622fc4f9890d15ea256c04787cf00b206da0e5c00b001a002446d81b90e8207320e4c54b039506e64f9890d15ea256c46980c510fa0b44047800d0016002401187c1170a25ac6ef885c818b0034005800905ea00d2047c8270e4a209c283800b001a002401888db0392112c287887d011e1c9c139408f801600240068031006e141c41388db0392112c28489470a161f3c0e580150a1e21f406282c106060bd417e830511a623044ad88bf04ee023c32e886b16d6065c0dc81d11066229c4238ba2811f209c005800d0012236c0e4844b006200dc283850b0f9e1c8c04741cb8cc634ea0e4c00d0a0e00240058906818b141c005800d001200dc018862d16d607242f986310c7a18dc06241c983921f3c283800b001a002401b80310c5a1c8c392808e83932dac31981b78e46) (ReplayFast.packedGroup 6 0x6467c803e81df131462f85fc818b131400440758f960562029c667099a3014134800b07ca0a3c373800902d60b0c029860280e31f1c1f18c070dce107a035c07500c901660e5827c806f2d5c1d94027891e17a2010c06b00421c9401381a7144a1c8455180c5067a152c02c844d1496000c5358dd511ca051c4cf804311ce23244548a9d0cd212043918a850d422a3c3178bdf162e0f1c0c380371b0e07ea035c723150a1c945258a37004e2a3c3198c7f14ba14e402c8a9d00d61c846248aa30d42051412c899e80d71c945258a3700420bec18289dd133e051439086a11545016601380210fa201aa013c725004e08841d24027933e31245258027153a29e40018a6b0e4634fc5428721110e2a8c4728034804f016453c80210e42009c3928a4b00e20a5406240718442320202cc0ef06da0d1c390804100e2292c3918aa3146e29e40108a8500b2337c54e405986021f4c147866500b21c9c0fd817f036101c66248347149629e43908294809317140044005800a15b401288e1066604443b180050092092c3b5802303ca01c454c86a10e5e2a02024c1110092008c00288b710522384199802514ce2a6454580a11526193c10583951a3902863e588170f96028432a86eb0011064e156826882af28fc2be8a608223012400281110dce1ba4004864f07e20e3c6f24123929a247c55c411180921f1c08840a181421e1a088c30f058e00140f740a186fe0f52034c6e10d09012600283fb11c20ccc002802300d202842bb876f0f4e247c4a687630f52366c3c7804b10520124549869d0222122c091836505c22cdc10180fd01fe085a091c6e70f1617543274111997a1e243c386e91bc2193a024c8e1066600140118069014215dc3b7868d0f4e1d8c3d48d9b0f1e0122050ca670f4e297a044c02514cd0126370878710521b840028cbd05fa0122034c023000a2384199876b004a31e2024c0690f09001639280890e4600144708333009200b4542802114d6292c2be8dd50ede1e3c3508a9d00d719942408760809300143918aff011200b402440698f0e0d940ab82e101f607f425086868093141c5358a4b00d215f453c8ca709be267c2a8804880d3151429c854f149615f409140058e4a0012026c60900990016001800480cf160c3ca8bb8800b0014026c73f0e4629ea002c04d0ef6238419987630532182439f8a4114c6286c0508dd515121e545378c810e3a14e41778111004e0014003404f861a1cfc1a6404d91c2340c3b1804d09b2000c39f8334809b1cfc1c4404b809600944bc404b80d601a4033804f00960134016897f0e7e32920c4c2050311018e031805f0b4d05d625885af0bcd05b62d9835481431e4c39f86a104721d9a017c73f136900863918725150a26fc39389dd032e00bc0108a79149605d40508721154605b41124175937e2a1439389dd004200bc0cf8a79000629ac5478197025e05d454e412f825e00d20baca4b14f2000c0ee8073144a065c0b6c811133e0b542104073832e0b3c039412f875e2392050c7210b0d00be64080a1005e1364097871c805f1c940108a4b14f228dc4cf89bf0e462a145cd8c4880431c945258721154600bc547800314d615f43938021038628dc4df864104b6292a010c72705ee00bc39180210e3a0bd41894125819e05d2017c723005e1f443e687d508223122017c02f018b1c9c4ee402f8e4600bc33180c50e421042062c723150a0a640178663153a152c3908aa3024a24f43508ad70e4a0bbc4738003149629ac2be876f064e0ccc0e9839702da2cac1d98814805f2a3c2a5802f018a24ea0a9c1530bc500be01784ad02ca00b40e48721089a312439187250e96000c61380390162104444a8193153626f41978e0303c609dc380805b118d064e19e8193137229fc53281971baa2cbc11b4193867a054c53d89b31006298436a863b1baa1b2438040eb863a0e141c18008805f152c0178193090e072402280ea8393152c0e487608327152c3b0860703c210e42428116805f00bc2a58761022e386c20241178a9603ae21c8437077e045a017c54b0ec200b401784391c361c72017c0610a961d840b2802d090611dc0c985fd1a5203ac0b48c7505ea002458e802e82cb198c3e8854b0ec205940e4c2f50809059626687d10cc6152c02281c908720efc1e781178e461c941f9402f92a21c841d28725022e2a5c39389dd005e23944548165146e07c40e18539153a2f144df848104b30c4c38e41f1953a2a8c4ee88a9133e1c8c5428bc5137e069c512833d028d05964ee872302c9045e54b8a9d154600bc47388c914f207c408b8a3683e31c940f889bf044a29e439389dd154600bc47488a111ca221c525808914d634fc4cf85510442297427a8749078e12b401b422186ee1c720f8c72713ba2a5c54e802f11ca22a45e281c38e462a12017c02f01431c94525402f89b2000c54b80a10e462a1454e868f14f21364017819e814302840cfc72115450516291842681432a5c54e86910852067c3b7872309b210940cf8a97153a2a14050839d133e051451b8049154a148c5b14145873a267c0d3854b137e05140f840a1884a2a3c05082ef127502863c78425033e0c9c26c800314d6028433487630386267c33489bf153a2a5c542872703e31d344ee41d3876e0ec4139825900c6017c2d3860103a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c44a854f0006011c1818d93073a05bc07a804f02aa00bc008823e800f00b4010801f00c61cfc0034063805a12043938039005a008400d878f003e1d8c03182c50cca1d843a085390341018e01680210316006e393801a80ab00242e081708037006c3f7404f81ee1c3c3028063026e213a01bc169019a03d2017c7d10a9e0e740b7830301ea00bc01b887902aa0ed4389822c806f0c0c0b787d1068e0262017c54f02de0c0c07a8d930fa201f42628099045a181c25084a5048a04dc1e280550191006e00d802d178200ba008c16f01a20a1c15a83b5048204d40e3825f030a00444ea402f8072006c092854f005a13fc2e081210e39006e391802d0042178c26c801b0006041c00f802d004200bc01b804f0422148c098404f89b21c8c00181070afa312400f80390d42013c47288871092139c2728a310c1a0b1411b8a10809f1c8c35084d90006041c624801f00720e640168021096a0b1444a4037805e1364391801b0006041c2be8c49003e00e404184e5110e23941cc8cb113121a841628998805f3124058802d0886008200dcc490e46007c26c8039005a008401b809d020e15f400d88e519621a840d987d1005e0b2200dc8a9110e212400d808f032e013c05882d509ca0fe415382a50b460d0c14c404f832e36944c5403798921c8c00f84d913261e6c0588037110e374c1c240378e46007c26c8039005a0084472804f0faa00dc164404f89b23124472872314320e641c240378e46136401b800302ad00de62484d917721dac1cb8327000600da017c1070afa007c01680211772340c6ea8397064e00dc15e401f8e4600e42a5802d09b2007c3e886630ec200bc0b282f3182e01cc00f402f8cc6133409c81a709e2054c02285c10b8a045c65d401f803e0e5c01c84d9005a00843938003020e013c0d38b9d005e062e3c984b4805f0ccc6ea84b311ca1cfc01788a914f6191c1c9404f89b2000c083802d0e4e007c1cb80210c162d6c6ea88e51092013c00f8c49007213643f78003020e00b42a5872716b600843058dd511ca212444a8b6708861d0c1828313035d007e016801f1901054e33184cd09e2062c2528322803f01cc00f4117822e0024242882280e700e4016871d0a96198c3e887610a220bbc0b2401f8072152c0168021003e0db43a181af07d6087200fcc4909b2000c083857d005a008400f860b112a054c53f80731371007e01c84d9000600b43ea801f0e3a0bbc1b9803705720adc1a583b3183208a40e2401f80721f5426c8003005a1c741778373006e0ae415b834906960ecc192825d1711006e00f801b09c9049e3d788368223301c17e81cb0621036e3c48cef052d019e17e8282807300b426c8067072e000c0838c4901b61c741c480210f2a160c39f80391aae34fc50d88870fa623945dd803680cf312438e83890042160c03388e5110e044206dc3890e3a036c47288871892160c088cca7007332041bb803881b7008425a84d91892019c1cb8003020e16c439185830f2a0bec33a876b06860c9c627824d0e4e044401a80db05de2cac1b98815006e0fd407c8c3d07661d4c2ad8127112620ac1d68887113a070c69f838b18b6264a1c9c6a117650e2e516891317560b621c4c02d08550e160018106806315d40188c02811f023c4d4437f888e110410082f4847b1c8411e436d8b821d5202dccd309ba016a1adc3d90af508f60168514841b2a7c5498a9915161b4460d41f982560eca0fbc7890f0a1b9c10640f388023092028c6d1129219e465686ff00a20f6a032c04305e20d6c0328b7707be07dc0df80c901e507de0fb823d03f10d6e1f484bf08710226083808886ab04ac114403785de2cac1b980371029041e016810686a723bc29042818f0e0a043414107820e00821a6c07f00f603ea1a3c17900110cd6101820105850cbe2ea835284ff01fc373827e86030e1c1f78b2884e7058c56085e908ce123429481e104e5021e1c6808685f7068c3b340e381a2038c6f0426f8db209ba17bca7514b211b42d6802314cd0bd611281dc8247082c0ee404b8096048a16cc04b0d5d035606a804b07ed014606a804b00a10b0e02580d505b1091e02580d5048d088e06a804b04450ab602580d519890a6606a804b1aa50a5606a804b06b50a3606a804b122909e602580d50fd509ce06a804b0979046e02580d5023502a602580d50151096e06a804b1909065606a804b0329096606a804b0799000606a8000847703543f1423981aa1f9a112c0d50fbd088606a804b156d085e06a804b1015082e02580d5100d07c606a804b100101b606a804b00d9078e02587e883c3012c3f241dd80961ff20edc0d500962d8209cc139102205920e9c9bb15022a7c549840b15162e4c1c941b78dc2259c0db83ba83931a2c250823a83631f2417e81b0838709540ed41938f9605bc0c988988093170402441b184f2002206ac0d51289067e3c387850f4a072a082c2ed06fa3262076c5d50f39035606a802512990356016873f12a500ee012838b063e0c740ac8c3301aa041435f868318ae1e243de87b90f1e1b841098065029a008c03d807d1532299c5458a750ee61ca43958a81148e067c1df83dd01da28cc01d8a58833f122426a841b0d29056610d821301aa04142298064828f1c842b686b5074d04464e88766807f162c63e40198096) (ReplayFast.packedGroup 6 0x14607480be8073000c02f8023001e0e1c03f806d04c2389400f834d0f9607f40038038803f000c011800f070e01fc036825d04c2389402f80070b861f746ae8025003d001e001800f0026008c0448071000e06b4399811300a21ba471285ab069a03440128a9f081629d4510899b148e0b7444e8bac80a30e1c011802b020e257c17382ab16520c040a681cb05260022003c003001e004c39a80ed000e0144373800901ae193a028c003001e004c39a80ed00a2001e00181a300e21be41c38023011201fc02f86e900da1f2471281fd042a015c1a688e70182034427d88bb004a247c5498a8115162764510899b0cf6001c21d8a3307be0f1202bc1a301ed007e0018a990026027c011808900d606b43ee400f80060e1c15c82bf0026008c00f8183187206fc192800f064e0aac0f3807101da00945408c79137627640cb81d2803f000c02b8387057e083c0e28233003e079c0318009094e12a4282864e80af000c009838705720afc011807f00f6017c0de89af04ca09743c78e25063a0c941d582ab02560c2c0868735023202dc02b834d00e217c42fa8aab09ee0f1c017c025005d015e01180570a6a170c2018dc30b4a106427b405f80f601fc1c380231c2236dc130806c80b30554134805880a304cc712402f80062a7c5498a81082e2072015c20f00be014200fc38700260ae41728233057e06fc03e81df1a7201c4017802b0396007c03080fa80fb350c6298362805f000c1198071070e0ae417882e50582004c18682af1c4a1b3c3738009027603b4012841700061ea401180890ef62a7c5498a8108162a2c5108a7518f2266c3b48e0902c6239c1f388bb049e06a4017406b80062a7c5498a81137629d44ec8c43156621c2030c49b0e31004e00180131a4e0e1c03082bf04ba030c61c8c53165203e415c80ed0e5e1cc403e8071038a34e417882330c4604b43d483c700d60204012841680fb000c39880131a4e0e1c03082bf1872097410f80c318a607f40768321046600e2009c38700c20afc009818304ba0c64107401380260e1c192806100fa26bc11981e700c6002425484a70a0a216a03ec00300260e1c192832700c20ae415f80ed00fa079c6db83ab004a2a4c54c89bb14422a2c34888b480fb0e1c011807d00fe003c0e24013870e0c94095832700c20afc07680230d8604d409c8153038a072c009817f001e37dc311807d0a0a13fc20a840282a7000c088878f011e03b4030813502561b0c03880f9064e0e1c15c82bf004601fc03d81bd04ca095c08c8e250b56054c0a88659080614040ab82e70e66154a0abc00300460224185805713d20c1c3b541518e32188c23e8151099e104c280415385520d4a0a8c47d0846133a09cc071070e0afc09c81c504ca0d347124139800601c41c3832501f20afc011801302fe003c03e8151080e03946fb878f0c460f1c3978ad5010104d6001812b0d8601c407c8327070e0ae415f89af1a720bc411981d90c461ea41e3806b0a261cbc040c023011227a43b588e511be221c41284df1476156a035c1cb09fe389428284150dce2cca030c38700460184035831c80c3000c09a83870046017c03f826104ba09547128e1112be018418f83a901020f8c1a680c10e6213ec068810d0616118c32d83c507c2188420e40818006008c1c3813500be0984708825d00c20c7c1d48e250fba170c42d40618006008c1c3813500be0984712825500fe2e341d9806108c602041a684fb0e5e0f141f086210c36133c38c80250ebd020609a802301f20e1c02f825d12be0984708878f1c4a16ac07680710b861f2c397808105ce0094001802301122a4c54c841703ca0c1c625405f841e087c02f83b2826b0e1c0118137042a04d209bc251001d04d639881fd026a01c41348c6301da000c01cc025007104d601180ed026a389407286cf0f1e216c06b80090dce00940018a9318f22a645e48691178504d600181338396193a007c31d001e0c92031c0030f0e018c3c6408b80060f8c04587a8813708641c1809a81db000c16f4037839a03b437480088023010c33382f1004613342a68269006e18142fe84390266120c00885a68263000c48f8a0b1526040407e80ea824b000c53a8a211336276454f82d10921036e1be80db0f12048415b8265039504863c28ab50395045e33c83350ced030e0c080c2821706440754107830601ac61c40f7986e1da44e7833d142d03d61cb8a0a8043008455040eb888e110417a40df83c233d2066c1cf010e03442ea835681930ffc004409d83e2225a04bc09713a9026625b8cf6811f1f2404784ed0395023e3e4892d0361020e6938e250432072a007c12b001d01ce266853702e101b6075806b83f20c92033c21904260564004844f08b201aa008c5490cce0042032c61105361da2031c2690fb901460fc831c809f1f1c14f404d9c162b84043401f870e1b9c13e810b02a2007a023c023011100e61258417041900be03680de805b06a4028401f80562da415f401b87e217941ae878f0196019c32740158ece1dac1a0823108e20b62001c0030479004603280850011000e392802d0042000c6114007867a23944248de705a222a413d88eb0fe618cc3078d170d560f2c0cc8191044a210400a81dc800700b4010804d0e4e018c01c802d0042006c3cb87930f1e007c3b184d9062a)) (q (ReplayFast.packedGroup 6 0x40e00181028233000c2054115800632f2089c003082d0446001824a821b000c3af4107800610fa07dc00302f503e6001850c81ef000c46c40f180061ea2074c00313010396001836081bf000c6cd40dd80061622061c003137502fe0018a74816f000c48f40a58006288204dc0031525022e0018a988113000c54f408380061f72040c003146501f60018a5880f7000c55340778006291a036c00313b101ae001899a80d3000c5454059800619aa01cc003150100ae001866c8047000c555401f800615b200ac0030ada003e001800f0c9d004e3568ab319b9003e012800300d600e400f805707361ea400a802301121be454f8a8118f20164030828500ee282c034800f00da00ac009407780d61b84712809b039501a6001805900d6282c0308285001e038c65140598006008c00f8039153e31e400a8a8114ea01ac02b80890df20164505812711ca221c03b8a33180601a203bc003153e31e41cd87a90e6601b6001840914ea282c09388e91142239444388df1516247c1cd8a4707e2052c096899b02da00fc26f8dd302c62eb41e880af014a009c2f785af1102037c105822503fe063c0dd880c80b3000c37080590b5601da02cc0030dc201640888023003e00e454f8c7900ae0e6c3d48077004602240e5805d043236d4193868701f21dac21d81770ab901ae370806d00fa1b14001801f07f6000c03e86e1002a007c01c80570f1a16ac030807b0102073c3c38025153e282c09388e9114201aa040c0031abe000c1cd87a901da270c4728849004a2a0408f8a0a80f7000c0118089003e00e403d857705bd01f603680590f4901b637081cb0f1a01b403e808700c101f6001805900ae0e6c00a86e107fe127c24c86710d0e1c6411a827e80db000c37081cb00da01de71283f080db1b840e5878d00ae0e6c03686e10f1a00e400f805700460224282836501a2009400189bb13360b6c031406d80ee0e4202cc0030c9e000c036802515160fc400180591416005454086b90d6e1a3402b839b003e1b8403e802b13b2004c68d814b137501fe1ff8087057d01f606882850046073c4ac8781176e1a2c6be850480db000c01c82df0006008c0448015003e00e402b868d00b201ec0368061050a241408e839b0f521be402f857711ca23a4475888711421fcc012891f1502282c545899b001e0cb40b183a30e6604b452385e90bde2e840b6803f0b5e009c06f888104da082a03dc00307f501b602c80dd00060d9401c868d00c20a1416f80030dc21e342d58039003e015c1cd87a9004602242bb82dd113a0094035c0030072007c02b839b0f52266c0078bad00d31ccc5234063800629d454f8a0b0922266a030c00307e1017e6a88c3714010166001864f00062414370805907e101760e5878118810166712808306aa072a02bc0030dc200945108dd9011e07ba01cc6b50f76007c3708adf033e0a0200fc003003d00be0018a591466291c5d38a80802b000c00a801f8f8e1b84187801f03dd005601280030dc20164047801b14420054359819f00061eec54f899b0c12008c044872f025a291c1848dfa802b000c48f86e10d661a0c21d802f0c12008c33a86f9007219643978115148e017c553806100ae017454f80510f1e1f24449880f1442221c474801509bd018600186e10d6600bc341803900be29643978a4714ea10ec0118089095a1ca402883a71056006c44e874880bf1964011808f0a7e017c23a84971afa0f0468a86230e6223ba02fc53f0e32095411a8291008610dc21c83ff078100e60018a751466016401c851b0e5e291a02cc0030c91015e01786b30dc21eec0a3813e80a3000c011808905ee2a7c63c85588073004c0018746805f1acc03440138006023c510801b0dc2008c5198a7501a20a143dd8a9f18f2004c3c68e251946021c5058a47065a1dac472888709be00cc3598dab0d05004e00182850f762a7c157808f14421b843bd891f0b56072c3c080e30492073c4dd89d9082e1dac59f82cf002623940b0815d10be22744248c9f0bce12bc10581f103ba216464b837104e100ae00186e11bb2288400f8a750a0e00ac1668a33050a034428d8501148e328c0e5878101c62a2c5c181cf13762c744ec868d0d66346c540402b8a0e1b84011885b01a214041ff83fd010e1e3415f81cb04ba0722007c00313b21eec3c786e11bb22a7c20b8023003e31e43b588df104a23944248013113a217c5108a75123e1be4044899b001e04941688163066216ac1b482b1045e09cc2ac401f8f8e06da009c0030046238400280f500e2022c63c876a801f000c6ec802301121e34712878506ca282c3e38124800f003c003878f1c22039402f8058800f000c16f8025000600bc0118387001e007c015813703fa041c003801301122a4c54c80391aba014404f806a80a309a4631403980062a6403184170d9e306a017c00300460e1c007801f0056041c4af8013000e06b439982e705ca0aac0318b29060205340e5800901ca129c07887dd0a6e03b40128a8113762a640f2803306a1007e0078387004601fc036825d12be007c01782e705560c02017c00300be008c007838700fe01b41308e25003e0d343e585f50be209744af8013000e1cd402884f7078e00e4178809f005d00e60018023001e0e1c03f806d003e09740fe800706020c9c01c8df10419) (ReplayFast.packedGroup 6 0x1f409987d702de05e40c0400b801a00bc030802500da002c05280dd05a2030c035808500223202005c02f05820094036800b01860b5400f819300d5002e3eb802f00c20b0403885070cce00ec1f2800b051e03e4024804d0456090c133806f0b4203bc1e1402f801a01c4012806900ee01b401c8089003e011c00787c70afa007402d80c300a6047c017829f00c1014e006806d001e00740448077008e15f4029811300fe02c442d806b010a018202dc00d001e007404488ed0666016a03fc2a3165e1dba024c28f00161f5c175804d02a607044b180490ea900ee01d83e480e30034012807700da022400f8047001e1f1c00e8061000e03d41998079016200f601e806a80b701c407a4043816201ac030803d853e216a01dc28f05fe010a00cc3450b1a02cc5ba400d8e5a1ca4012806d007a030c01c8197001a01ac03f8025007a006400f806110b6056402d80c6801b009409a802500da00f40618039032e01fc04f8b5f003a003401d801e801b0094036803d01860b5405f800d02f501fe0c7801e80cf02fc03b807b1915016e00c8bcb0f7e0df43c384a9008e02fc01e80c312ce1cac0b4807700d615d416a8b04807b216c00f8061007a006400f8db100c101360b5837b076900f600c87bf05d6036a01dc0a1003100c60688031019e32fc06440318a7e2aba00cc729003e1cb439580af004a006403d804d017e01dc28d808100f604742838039014a35a40458023006220cc030814b01a2030c06e819704ee07440da807f0a0100c603480bf00ee146c040807b023a02946b488a700c2052c02d80c28033007c0c78025007201a400f8047015e02fc39580770aea000c052872d1ad2022c011806100ce006406e82d1027201ac0188873113a216c0a58081097200f42f74031804a007c3968d69014a0064168806b01ba04e43958047007202bc05f806100ee2bfc014c14d0102006e0a5885a80331cac00f80470e5a35a401280a5007202bc05f802300c201dc2ba803b1066217c44e88c710b602e405f808b008e15d40018175014a05b40348067016e0a34018801903c6078403587fb01aa0a5400d80290296030c0cb81d480cf1a8c1ec82e906b500c6087819906722bea00cc57502c602c4006803101ce08bc0cb80188077007c39580470e5a35a401280a5007202bc05f802300c201dc2ba8aff108e059c66084df04460654346801d05420c9c19480f51652349c01d8067044e1a0a05cc0b306762c0a01ec3d702ee12e413a803c815f007c012803900c204fc011885b003e0dd400e813f01c204f439580770f7a1cb46b485c3053e04a4035849d028a05440b84097808e02fc2ba806916ca02040458003014a02dc04d86d1017205cc0b0832b015e01ac0c181cb012d05ce2ba8173113a226c45b825b0b66045a0b9c57502da05d40b940af8aea03f40ae80af110e20120b9c117051a066a042c0850301059e2bf87c28267029416880dd00d604cc061405b832e016a0afc0ff0f89056e0b98220813b02742db4059873e0e840ad815e8083010402c81fa82bf057c14641658cea007405b867706fe19e20a9c1f303ea199c02040cf82ce033a021c0430cce2e1c12181fa814f02dc105804b014e0772032c8a711c20192067c0cf0a7e0cda09ac72b00ed007600e818b01963802094c0871c310076030801d10b604a400f87c70269054629b8080826b1e2416386e7010d04a62e1801e823301840a9801e803b046400e80cb1c0504860718ca2818f1efc5e5837d0242031c0ce40978a7e034404b8357037a1bcc043878c81770414030401d823204a4010809b008e00e405f868d0e621cbc7018dfb00ee1a742bb801d0176061c08a80a50006044c6ab82b100d6216c03082c101ba034415c82bb0186021c1c7838d03ae038c37387f7026a1c6200ec047017e15dc32d86590186020400e8115811e216a00ec0bf0a360294001811301ba303c58182b111ca02cc055888719b2007205dc0470e5e01dc05f85770c460f1c05d86e910b6023c0e580a5181e355c472806b00c2221c0d084de81771cbc0a887c902ca02ec38a849b0229054631183c7008e01dc05f8577014a303c6ab88e500d6216c030888701a2137c283851b0342140404081cb094a01fc12b815082531dec00f4097994213fc09480968343141c650807a833f0b54035415d8b0a06aa091c16102ba048a08cc01f0c1204640c5818f90b6013602680608317026c045868f0071032e04d8691011501363dd804d0196072a0c2c1cb01ae1c420a3c1470011060e4ac8263039d0606024836682ff18e436882f902f7011c00f41778c9a30020b9c615048d05a617682ca81331eac04c41658f9207da0acc7cb02e5007600e82ac82af0de464840538f92014a0aac2e310a9031e13280c682a71f24159414d8aea300a042c6670109051e29b836c80cf086c03340e18f7a03820a1c025016d04960928110827f1eec0d2413b930a01a209cc0250185015e02b800682670d9c02481c10265004633380850f8e004209bc9db01120b4c51141358a0a126420d84028267034417882ba8037022c05f8069115e0202001c0030035027e001809e825b000c17b412b80060832071c00301c5012e001804a824f000c0a1412580060d3a08fc00303d10476001812c8123000c048409580060252019c0030065))) (q (q (ReplayFast.packedGroup 6 0x81447380a3015a22ec0b240098b8614bc27e8b0f01ae0034005804301a6089c004878d0916127c1b2872f00b21194010400b90b601840058db1003d002e42d8061003e00940058077020a009405f8019008e15dc006802900220184036806b003634fc0618887006e239407b400b8e5e009405f8019003e00340148011011601b401c80230d420194463885b004a01b401c800d0116011c00c8069025e065c06181870d42008c005801100c20b04049803d01020154020403d802201841be82c1062e14c4027803c8023007c42d80611b6201840128069003e011c006808b00da02dc00c8029017e15dc00880cb0136001c61b80910da203d447388df066622ec12d804d129206a42d98203040208142208447014d004601280bf001a00a400f806106fa216c023806d00320044082806b000201dc08e80d900a60c9c01b8c3300ba365c58c81c515ba0022000c72f000101561358b94809730dc3b3857d147900f6144833e806f0bac2df800706fa015c0e58b1880370b5c0cf806c801b00dc030801f1ad200343e3801b004a0294168803c80370464006c03700c2007c00780071ad2011c02a81eb001a04ec06e80a50226000c05b80bf0136007407a80c305a223ec2bb806b11ca239c46f888711761fd40d4815f003602043a2807d01c604840d08077198201e40b384df053a045c1e486290dbe012c102817c80ab007c01b806105821f2406d404f87fa0ffc1e18936806f009400f8d69001e011c01b885b00c2001c027805b0f8e170c016808f00a9016e0128037003e35a4027806b0032003c030800701ea0ccc00e8047017e15dc3b788e5110e329c3978076809f018442d804f004a018442d8105014a0064007800701ea001442f833300d2007404d80b7008e000c05f805f1b4615dc65b88e511ce237c1588887109222ec0d4872f00ee32cc05581170c4e1b7c110805b0186052c07180810342137c1e983c903c20634025405b842e02ac0c48c950472096416184dd0779015602a805280a3133403980510292379202ac507023e0fac0394053803203d4036806b1a3e01da028c5c50a6e181201bc00b0002007c016c7c710b60184297829f07d600dc1be838d018a0152000c01f000200a408a80028003009405f8019003e011c2bb806d0072002c000802d05f6239447388df109222ec3fa882500a2014c0528113029e0ac4061819101360074023801900d201840d48625000e048433c8aeb01ea01ac101844702be379c0254051813602fc00c80470aee02dc096836f00a2156c00380f5116203f408081990215014e0478022805b003c0114001804a02fc00c801f008e15dc0368039001600040528113181e0ac446f8199032220940168053025a0dbc028855b000e04c2029c019017e011c2bb82b10332026c00e8019017e011c2bb8c0f11ce22ec47288491152053c061806900c206a4090800700d6014c07a8de7189a0da41b5815a805b003c00a885b00230a140304001804a02fc00c801f008e15dc01c800b00020bec47288e711be22a446488bb104a216c0368001003a18440c8860f0032026c34d84d9011e022c04d801d008e006405b806900c205fc3688007005a19e410180f480030064023857700da003c04586a1006a2e3c47288e711be22a4424801111921fd44128bb30c22030c0c8885b078e003c04586750032011c2bb806d016e01a4030812106fa24dc03583b901e6313402b80f501220ccc0518225047600040ee883d013211a410480d50282156202bc23302ae07b2006c00d026d014e006806280a300340284007801a001a026c00d02550126006812480870034088403b801a0432018c00d01f500be00680ec805300340724021801a248a00cc00d011100560068082801700340058025016e022401c806d00ee022c3508107004601a43bd80470afa005403080190f56049404d80070da203d4199876f11ce237c45d87f504b603a40d48aed024e080c04e4019801a0b040448077008e15f401c80690d422e3c3b3803311ca22a44438b1704f60a74061885b1ba6006405282d100d6038c1b3814a8033141c1be8031062e04741fe8380802b01dc045806d002a0184006808901be1e3c023857d01161a84092800701ea0ccc021807e802b00340448077008e15f403486a100da2e3c3b388e51152221c58b827b04f2030c0488061002a044c6d14015801a022402380771ba6141c17580070b7e0a2c033811d03963282008c1990119002e006800b004a022401c806d00ee02fc2c1801100c2005407880a501ba00841688bcf0186011c03588e5110e00a200ac00d00c20abc012808900ee002c05f858300da02dc1cd801f0ef6011c0078057003a026c07a83330ede239446f88870fea209418d806b020a04b402881db04b6156c24982e101fe094c08d4011801a00940448077001602fc2c1806d007202dc00880f1014a044c00a8bcf0136239c45d8021008e00645ba82b1015609e40c881990a4e03ac575862500d100860068025014a002c05f808900da01dc0788583179e23946ab806b1152005400e8039004201a45d0827b0e821c7404080c3029601f2008c02500ee002c008811d00f602ec00f401180da007c030800d008e0e6c044805701ea347c035810510b5002e012806d00ee01c401782c100c2002c040811f0a16) (ReplayFast.packedGroup 5 0x232405e8438800f000c0058143004a00bc00480a504ee041c023806900721cfc3508023008602fc00a8577006a004c47388eb11921fcc1ac826f17c21b3c36b84b7012a3844091836501ea0cb41d14001804a041c000885b000e00840a3838f0819001e1c6803a8003216c017800b00060094004801500721a840118107001a006c1428077023a001c00080f48013001442d802f0016000c012802300d2003c04d86d10196007c023800900c2005c00f8037001a035c01e8db1004a002c01780030186008c01c8069001e026c36880cb003e011c05f80290aee15e41a884ad078e040a00bc02f00160094001801f004601a4007809b0da2032c0238019001302040dc80bf002e00440018025004600e4007809b003e011c03b8033023e002200cc00b00060094011803900d2003c04d86d1003e01840128003005e002c0a1809b0196011c003803702ae006c07a80d700ee051c2be80bf0052012c05488df0b66096a007c061000a002c0018025005e007c023828b017e15dc1be8037009200e4011803511d22e3c45083c7001e00ac42d8003005e002c01280470aee012406880d700d60114113878d0b5613ec27c8ca9086a0202007c00b005e000c01280230072012400f8047051602fc2bb8b8f078e00dc1be8031051201bc42d80c101e60062005c2070007000c42d4009805e15f437d4003800a00bc012804d003e000c3e385c300d2003c00e80470072002c03b857d00c20a7c00480408017007c0168003800a0184012802f003e003c00e8069007202fc00880771742020400380f50006003442d4003804a00bc0a1801f001e00740348039017e0134001801100ee2e84023809b0aee1d9c47388bb035223a445088e5110e029437c806b0016058c0ae803f02da009c08b88810dbe082a00dc0210a62006a026c85b011e007a020c02500ee020408f8b648003025c000403d816a000201dc35f000100de588800080630b8c000402185ca0002005c11d023e002c07c401b80020cbc043806f06be061415c4019800207b40aa401782de14ec03a40118e660002006c0cd0001002e2e187c700a10026039853707d50016398800180c2216c012800d0032002c08980a5003e35a40238043000201dc1cc88e5109200142e1836716ce01aa002c00d0016010c0128019003e35a40528047000201dc1cc88e71192239444380690116005405f82851a7e032c04d803b00d6005c0a580c28003002c01280a5003e35a400080dd05a2030c090806a80030094034800d011600640058113014a02dc00f8d69008e010c00081090b8603d4651800500d6217c00480cb0136013401880910da2)) (q (ReplayFast.packedGroup 1 0xe403b8033081d000642d8003004a00bc00580010186001c0158107008e00e4350802300120294021800d0a6e011400880770afa1d9c5c788e7078e) (ReplayFast.packedGroup 0 0x61000a000c01280090086008c083804700020044012802f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h58 h59 h115 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,Z4082,Z1013,Z1013⟩,Z1783,Z2484⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1193,Z4150,Z1193,Z1193⟩,(R u70 Z1947 70),Z2742⟩,⟨⟨Z599,Z3910,Z599,Z599⟩,Z1419,(R (R Z2220 u105 105) u123 123),Z2884⟩,⟨⟨(R u65 Z824 65),Z4014,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1570,Z2340,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1056 u69 69),Z4099,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1835,(R u122 Z2584 122)⟩,⟨⟨Z421,Z3762,Z421,Z421⟩,⟨(R (R Z1291 u25 25) u58 58),Z4166,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z1999 71),Z2764⟩,⟨⟨(R u6 Z638 6),Z3934,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),Z2237,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z872,Z4032,Z872,Z872⟩,Z1610,Z2371,Z3273⟩⟩,⟨⟨⟨Z164,Z3545,Z164,Z164⟩,⟨(R u70 Z1100 70),(R Z4117 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,Z2657⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,Z1375,Z2042,Z2788⟩,⟨⟨(R u7 Z701 7),Z3965,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1497,Z2259,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z929,Z4048,Z929,Z929⟩,(R u65 Z1673 65),Z2413,Z3295⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3616,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),Z2689⟩,⟨⟨Z550,Z3874,Z550,Z550⟩,Z1395,(R (R Z2140 u41 41) u58 58),Z2834⟩,⟨⟨Z755,Z3992,Z755,Z755⟩,Z1532,Z2306,(R Z3103 u123 123)⟩,⟨⟨Z983,Z4064,Z983,Z983⟩,Z1722,Z2435,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,Z2541⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3712,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1200,(R Z4154 u115 115),Z1200,Z1200⟩,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,Z1424,Z2224,Z2893⟩,⟨⟨Z847,Z4019,Z847,Z847⟩,Z1575,Z2345,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3477,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1067 6),Z4103,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1841,(R u59 Z2612 59)⟩,⟨⟨Z428,Z3778,Z428,Z428⟩,Z1306,(R u71 Z2004 71),Z2768⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,Z2241,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z884,Z4036,Z884,Z884⟩,Z1617,Z2381,Z3277⟩⟩,⟨⟨⟨Z190,Z3566,Z190,Z190⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R Z1874 u5 5),Z2661⟩,⟨⟨Z503,Z3829,Z503,Z503⟩,Z1380,Z2049,Z2801⟩,⟨⟨(R u71 Z720 71),Z3970,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,Z2264,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z950 u115 115),Z4052,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1695,Z2418,Z3299⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,(R u6 Z1912 6),Z2693⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,Z1405,Z2154,Z2841⟩,⟨⟨Z772,Z3996,Z772,Z772⟩,Z1536,(R Z2324 u105 105),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z988,Z4068,Z988,Z988⟩,Z1730,Z2458,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z4090,Z1037,Z1037⟩,Z1825,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,(R u7 Z1968 7),Z2755⟩,⟨⟨Z619,Z3924,Z619,Z619⟩,(R (R Z1450 u25 25) u61 61),Z2228,Z2903⟩,⟨⟨Z854,Z4024,Z854,Z854⟩,Z1581,Z2357,Z3265⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3496,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1077 6),Z4109,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1847,Z2649⟩,⟨⟨Z437,Z3784,Z437,Z437⟩,Z1353,Z2019,Z2778⟩,⟨⟨(R u70 Z673 70),Z3952,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2251,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z896,Z4040,Z896,Z896⟩,Z1636,Z2385,Z3281⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3589,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1127 7),Z4125,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,Z2665⟩,⟨⟨Z510,Z3860,Z510,Z510⟩,Z1387,Z2060,Z2807⟩,⟨⟨(R u71 Z727 71),Z3976,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,Z2269,(R u122 Z3089 122)⟩,⟨⟨Z973,Z4056,Z973,Z973⟩,Z1701,Z2422,Z3307⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3652,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1174,Z4142,Z1174,Z1174⟩,(R u6 Z1924 6),(R Z2697 u115 115)⟩,⟨⟨Z576,Z3898,Z576,Z576⟩,Z1409,Z2161,(R Z2854 u115 115)⟩,⟨⟨Z786,(R Z4003 u115 115),Z786,Z786⟩,Z1560,(R (R Z2328 u105 105) u125 125),(R Z3184 u58 58)⟩,⟨⟨Z996,Z4072,Z996,Z996⟩,Z1743,Z2464,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3434,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1045,Z4095,Z1045,Z1045⟩,Z1829,Z2579⟩,⟨⟨(R u65 Z396 65),Z3756,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1269,Z4162,Z1269,Z1269⟩,(R u71 Z1991 71),Z2759⟩,⟨⟨(R Z628 u69 69),(R Z3928 u115 115),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2233,Z2908⟩,⟨⟨Z863,Z4028,Z863,Z863⟩,Z1586,Z2361,Z3269⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨(R u70 Z1091 70),Z4113,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1851,Z2653⟩,⟨⟨Z457,Z3805,Z457,Z457⟩,(R (R Z1371 u89 89) u123 123),Z2028,Z2783⟩,⟨⟨(R u70 Z679 70),Z3959,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1492,Z2255,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z907,Z4044,Z907,Z907⟩,Z1640,Z2409,Z3291⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3610,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,Z2685⟩,⟨⟨Z521,Z3864,Z521,Z521⟩,Z1391,Z2117,Z2813⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,Z1528,(R (R Z2297 u41 41) u61 61),(R u122 Z3093 122)⟩,⟨⟨Z979,Z4060,Z979,Z979⟩,Z1710,Z2430,Z3314⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1184,Z4146,Z1184,Z1184⟩,(R u70 Z1940 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,Z1414,Z2203,Z2859⟩,⟨⟨Z792,Z4009,Z792,Z792⟩,Z1565,Z2333,(R Z3208 u125 125)⟩,⟨⟨Z1002,Z4076,Z1002,Z1002⟩,Z1754,Z2479,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z4083,Z1019,Z1019⟩,(R Z1795 u115 115),Z2485⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1194,Z4151,Z1194,Z1194⟩,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3912,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1420,(R Z2221 u123 123),Z2885⟩,⟨⟨(R u65 Z830 65),Z4015,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1571,Z2341,Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3454,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1057,Z4100,Z1057,Z1057⟩,Z1836,(R Z2590 u113 113)⟩,⟨⟨Z424,Z3763,Z424,Z424⟩,⟨(R (R Z1292 u25 25) u58 58),Z4167,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z2000 71),Z2765⟩,⟨⟨(R u6 Z648 6),Z3936,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1479 u89 89) u125 125),Z2238,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z873,Z4033,Z873,Z873⟩,Z1611,Z2377,Z3274⟩⟩,⟨⟨⟨Z187,Z3550,Z187,Z187⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1863,Z2658⟩,⟨⟨Z473,Z3823,Z473,Z473⟩,Z1376,Z2043,Z2791⟩,⟨⟨(R u7 Z706 7),Z3966,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,Z2260,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z935,Z4049,Z935,Z935⟩,(R u65 Z1679 65),Z2414,Z3296⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3617,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1153 71),(R Z4134 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1902 u69 69),Z2690⟩,⟨⟨Z551,Z3875,Z551,Z551⟩,Z1402,(R (R Z2141 u41 41) u58 58),Z2835⟩,⟨⟨Z758,Z3993,Z758,Z758⟩,Z1533,Z2311,Z3158⟩,⟨⟨Z984,Z4065,Z984,Z984⟩,Z1724,Z2444,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z4087,Z1032,Z1032⟩,Z1815,Z2553⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3713,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1202,(R Z4155 u115 115),Z1202,Z1202⟩,Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,Z1427,Z2225,Z2894⟩,⟨⟨Z849,Z4020,Z849,Z849⟩,Z1576,Z2346,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3481,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1069 6),Z4105,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1842,(R Z2617 u49 49)⟩,⟨⟨Z431,Z3780,Z431,Z431⟩,(R u122 Z1308 122),Z2005,Z2770⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,Z2242,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z892,Z4037,Z892,Z892⟩,Z1626,Z2382,Z3278⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3568,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1875 u5 5),Z2662⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,Z1381,Z2051,Z2804⟩,⟨⟨(R u71 Z721 71),Z3972,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2266,Z3052⟩,⟨⟨Z951,Z4053,Z951,Z951⟩,Z1696,Z2419,Z3300⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3627,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,(R u6 Z1918 6),(R Z2694 u115 115)⟩,⟨⟨Z570,Z3879,Z570,Z570⟩,Z1406,(R u122 Z2155 122),Z2846⟩,⟨⟨Z775,Z3998,Z775,Z775⟩,Z1537,(R (R Z2325 u105 105) u125 125),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z991,Z4069,Z991,Z991⟩,Z1733,Z2459,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1039,Z4091,Z1039,Z1039⟩,Z1826,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z368,Z3737,Z368,Z368⟩,⟨Z1212,Z4159,Z1212,Z1212⟩,(R u7 Z1974 7),Z2756⟩,⟨⟨Z622,Z3925,Z622,Z622⟩,(R (R Z1451 u25 25) u61 61),Z2229,Z2904⟩,⟨⟨Z856,Z4025,Z856,Z856⟩,Z1582,Z2358,Z3266⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z4110,Z1079,Z1079⟩,Z1848,Z2650⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,Z1354,Z2022,Z2780⟩,⟨⟨(R u70 Z674 70),Z3954,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2252,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z897,Z4041,Z897,Z897⟩,Z1637,Z2386,Z3282⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1130 7),(R Z4126 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1884,Z2666⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,Z1388,Z2061,Z2808⟩,⟨⟨(R u71 Z729 71),Z3977,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1519,Z2275,(R u122 Z3090 122)⟩,⟨⟨Z976,(R Z4057 u115 115),Z976,Z976⟩,Z1704,Z2424,Z3308⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3653,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,(R u6 Z1925 6),(R Z2698 u115 115)⟩,⟨⟨Z577,Z3901,Z577,Z577⟩,Z1410,(R u122 Z2162 122),(R Z2855 u115 115)⟩,⟨⟨Z787,(R Z4004 u115 115),Z787,Z787⟩,Z1561,Z2329,(R u122 Z3196 122)⟩,⟨⟨Z998,Z4073,Z998,Z998⟩,Z1744,Z2465,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3436,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1048,(R Z4096 u115 115),Z1048,Z1048⟩,Z1830,(R u122 Z2581 122)⟩,⟨⟨(R u65 Z399 65),Z3758,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1280,Z4163,Z1280,Z1280⟩,(R u71 Z1993 71),Z2760⟩,⟨⟨(R Z632 u69 69),Z3930,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1468,Z2234,Z2909⟩,⟨⟨Z866,Z4029,Z866,Z866⟩,Z1587,Z2362,Z3270⟩⟩,⟨⟨⟨Z161,Z3519,Z161,Z161⟩,⟨(R u70 Z1093 70),Z4114,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,Z2654⟩,⟨⟨Z459,Z3806,Z459,Z459⟩,(R (R Z1372 u89 89) u123 123),Z2033,Z2785⟩,⟨⟨Z686,Z3960,Z686,Z686⟩,Z1493,Z2256,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z911,Z4045,Z911,Z911⟩,(R u1 Z1647 1),Z2410,Z3292⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3611,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,Z2686⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,Z1392,Z2130,Z2817⟩,⟨⟨Z745,Z3984,Z745,Z745⟩,Z1529,(R (R Z2299 u41 41) u61 61),(R u122 Z3094 122)⟩,⟨⟨Z980,Z4061,Z980,Z980⟩,Z1715,Z2432,Z3315⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1186,(R Z4147 u115 115),Z1186,Z1186⟩,(R u70 Z1941 70),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z583,Z3907,Z583,Z583⟩,Z1416,Z2214,Z2878⟩,⟨⟨(R u1 Z798 1),Z4010,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1566,Z2334,Z3211⟩,⟨⟨Z1003,Z4077,Z1003,Z1003⟩,Z1773,Z2480,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,(R Z4084 u115 115),Z1022,Z1022⟩,(R Z1796 u115 115),Z2486⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3708,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1196,Z4152,Z1196,Z1196⟩,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z609,Z3914,Z609,Z609⟩,Z1421,(R (R Z2222 u105 105) u123 123),Z2887⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4016,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1572,Z2342,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3456,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1060 6),Z4101,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1837,(R u59 Z2599 59)⟩,⟨⟨Z425,Z3775,Z425,Z425⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2002 71),Z2766⟩,⟨⟨Z656,Z3938,Z656,Z656⟩,(R (R Z1480 u89 89) u125 125),Z2239,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z875,Z4034,Z875,Z875⟩,Z1612,Z2379,Z3275⟩⟩,⟨⟨⟨Z188,Z3563,Z188,Z188⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1866,Z2659⟩,⟨⟨Z474,Z3826,Z474,Z474⟩,Z1377,Z2045,Z2792⟩,⟨⟨(R u71 Z714 71),(R Z3967 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2261,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z947 u115 115),Z4050,(R Z947 u115 115),(R Z947 u115 115)⟩,(R (R Z1687 u105 105) u113 113),Z2415,Z3297⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3618,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,Z2691⟩,⟨⟨Z552,Z3876,Z552,Z552⟩,Z1403,(R (R Z2142 u41 41) u58 58),Z2836⟩,⟨⟨Z761,Z3994,Z761,Z761⟩,Z1534,Z2317,Z3178⟩,⟨⟨Z986,Z4066,Z986,Z986⟩,Z1725,Z2450,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,Z4088,Z1034,Z1034⟩,Z1820,Z2560⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3715,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1204,(R Z4156 u115 115),Z1204,Z1204⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,Z1428,Z2226,Z2896⟩,⟨⟨Z850,Z4021,Z850,Z850⟩,Z1578,Z2348,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1843,Z2647⟩,⟨⟨Z433,Z3782,Z433,Z433⟩,(R Z1316 u89 89),Z2011,Z2771⟩,⟨⟨(R u70 Z668 70),Z3948,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,Z2243,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z894,Z4038,Z894,Z894⟩,Z1634,Z2383,Z3279⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3569,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,Z2663⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,Z1382,Z2054,Z2805⟩,⟨⟨(R u71 Z723 71),Z3973,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,Z2267,(R u59 Z3061 59)⟩,⟨⟨Z964,Z4054,Z964,Z964⟩,Z1698,Z2420,Z3302⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3632,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1165,Z4140,Z1165,Z1165⟩,(R u6 Z1920 6),(R Z2695 u115 115)⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,Z1407,(R u122 Z2157 122),Z2847⟩,⟨⟨Z781,Z4000,Z781,Z781⟩,Z1538,(R Z2326 u125 125),(R Z3182 u61 61)⟩,⟨⟨Z992,Z4070,Z992,Z992⟩,Z1741,Z2460,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1041,Z4092,Z1041,Z1041⟩,Z1827,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3739,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,(R u7 Z1976 7),Z2757⟩,⟨⟨Z625,Z3926,Z625,Z625⟩,(R (R Z1453 u25 25) u61 61),Z2230,Z2906⟩,⟨⟨Z858,(R Z4026 u115 115),Z858,Z858⟩,Z1583,Z2359,Z3267⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3510,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1849,Z2651⟩,⟨⟨Z450,Z3801,Z450,Z450⟩,Z1365,Z2023,Z2781⟩,⟨⟨(R u70 Z676 70),Z3956,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1490,Z2253,(R u122 Z2998 122)⟩,⟨⟨Z898,(R Z4042 u115 115),Z898,Z898⟩,Z1638,Z2388,Z3283⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1886,Z2667⟩,⟨⟨Z516,Z3862,Z516,Z516⟩,Z1389,Z2062,Z2811⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,Z2276,(R u122 Z3091 122)⟩,⟨⟨Z977,Z4058,Z977,Z977⟩,Z1705,Z2425,Z3309⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3656,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1178,Z4144,Z1178,Z1178⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨Z578,Z3902,Z578,Z578⟩,Z1411,(R u122 Z2163 122),Z2856⟩,⟨⟨Z789,Z4006,Z789,Z789⟩,Z1562,Z2330,(R u122 Z3197 122)⟩,⟨⟨Z999,Z4074,Z999,Z999⟩,Z1745,Z2467,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1051 u69 69),Z4097,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1832,(R u122 Z2582 122)⟩,⟨⟨(R u65 Z405 65),Z3759,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1283,Z4164,Z1283,Z1283⟩,(R u71 Z1994 71),Z2761⟩,⟨⟨Z633,Z3932,Z633,Z633⟩,(R (R Z1476 u89 89) u125 125),Z2235,Z2910⟩,⟨⟨Z868,Z4030,Z868,Z868⟩,Z1592,Z2363,Z3271⟩⟩,⟨⟨⟨Z162,Z3524,Z162,Z162⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1854,Z2655⟩,⟨⟨Z460,Z3809,Z460,Z460⟩,(R Z1373 u123 123),Z2034,Z2786⟩,⟨⟨(R u7 Z688 7),Z3962,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1494,Z2257,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z925,Z4046,Z925,Z925⟩,(R (R Z1661 u41 41) u49 49),Z2411,Z3293⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3613,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,Z2687⟩,⟨⟨Z526,Z3868,Z526,Z526⟩,Z1393,Z2132,Z2818⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,Z1530,(R Z2300 u61 61),Z3095⟩,⟨⟨Z981,Z4062,Z981,Z981⟩,Z1720,Z2433,Z3316⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3668,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1190,Z4148,Z1190,Z1190⟩,(R u70 Z1944 70),Z2729⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,Z1417,(R (R Z2217 u105 105) u123 123),Z2880⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4012,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1567,Z2335,Z3245⟩,⟨⟨Z1004,Z4079,Z1004,Z1004⟩,Z1774,Z2482,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1798 u115 115),Z2487⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3710,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1198,(R Z4153 u115 115),Z1198,Z1198⟩,(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨Z610,Z3916,Z610,Z610⟩,Z1423,Z2223,Z2890⟩,⟨⟨Z845,Z4017,Z845,Z845⟩,Z1573,Z2343,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1063 6),Z4102,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1839,(R u59 Z2611 59)⟩,⟨⟨Z427,Z3776,Z427,Z427⟩,(R Z1295 u58 58),(R u71 Z2003 71),Z2767⟩,⟨⟨(R u70 Z661 70),Z3941,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2240,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z878,Z4035,Z878,Z878⟩,Z1613,Z2380,Z3276⟩⟩,⟨⟨⟨Z189,Z3564,Z189,Z189⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,Z1869,Z2660⟩,⟨⟨Z500,Z3827,Z500,Z500⟩,Z1379,Z2048,Z2800⟩,⟨⟨(R u71 Z717 71),(R Z3968 u115 115),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,Z2262,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z949 u115 115),Z4051,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1693,Z2416,Z3298⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3619,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1909 6),Z2692⟩,⟨⟨Z553,Z3877,Z553,Z553⟩,Z1404,(R Z2143 u58 58),Z2840⟩,⟨⟨Z771,Z3995,Z771,Z771⟩,Z1535,(R (R Z2323 u105 105) u125 125),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z987,Z4067,Z987,Z987⟩,Z1727,Z2456,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,Z1824,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3733,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1207,(R Z4157 u115 115),Z1207,Z1207⟩,(R u7 Z1967 7),Z2754⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,(R Z1449 u25 25),Z2227,Z2902⟩,⟨⟨Z852,Z4022,Z852,Z852⟩,Z1579,Z2356,Z3264⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1074 6),(R Z4107 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1846,Z2648⟩,⟨⟨Z434,Z3783,Z434,Z434⟩,Z1322,Z2016,Z2776⟩,⟨⟨(R u70 Z670 70),Z3950,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2250,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z895,Z4039,Z895,Z895⟩,Z1635,Z2384,Z3280⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3570,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1124 7),Z4124,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1881,Z2664⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,Z1386,Z2059,Z2806⟩,⟨⟨(R u71 Z726 71),Z3974,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,Z2268,(R Z3078 u58 58)⟩,⟨⟨Z970,Z4055,Z970,Z970⟩,Z1699,Z2421,Z3305⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1172,(R Z4141 u115 115),Z1172,Z1172⟩,(R u6 Z1921 6),(R Z2696 u115 115)⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,Z1408,(R u122 Z2160 122),(R Z2853 u115 115)⟩,⟨⟨Z784,Z4002,Z784,Z784⟩,Z1559,(R (R Z2327 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z995,(R Z4071 u115 115),Z995,Z995⟩,Z1742,Z2461,Z3335⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨Z1043,Z4094,Z1043,Z1043⟩,Z1828,(R u122 Z2578 122)⟩,⟨⟨(R u1 Z373 1),Z3754,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1214,Z4161,Z1214,Z1214⟩,(R u71 Z1988 71),Z2758⟩,⟨⟨(R Z627 u69 69),(R Z3927 u115 115),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1457,Z2231,Z2907⟩,⟨⟨Z860,Z4027,Z860,Z860⟩,Z1584,Z2360,Z3268⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3512,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1850,Z2652⟩,⟨⟨Z451,Z3803,Z451,Z451⟩,(R (R Z1370 u89 89) u123 123),Z2025,Z2782⟩,⟨⟨(R u70 Z677 70),Z3958,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1491,Z2254,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z902,Z4043,Z902,Z902⟩,Z1639,Z2407,Z3284⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3596,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,Z2684⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,Z1390,Z2063,Z2812⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,Z2285,(R u122 Z3092 122)⟩,⟨⟨Z978,Z4059,Z978,Z978⟩,Z1707,Z2427,Z3310⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3658,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,(R u70 Z1938 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,Z1412,(R Z2165 u105 105),(R Z2857 u115 115)⟩,⟨⟨Z790,Z4008,Z790,Z790⟩,Z1564,Z2332,Z3198⟩,⟨⟨Z1001,Z4075,Z1001,Z1001⟩,Z1746,Z2473,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1053 u69 69),Z4098,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1833,Z2583⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3760,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1286,Z4165,Z1286,Z1286⟩,(R u71 Z1997 71),Z2762⟩,⟨⟨(R u6 Z635 6),Z3933,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1477 u89 89) u125 125),Z2236,Z2911⟩,⟨⟨Z870,Z4031,Z870,Z870⟩,Z1609,Z2365,Z3272⟩⟩,⟨⟨⟨Z163,Z3530,Z163,Z163⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1857,Z2656⟩,⟨⟨Z468,Z3816,Z468,Z468⟩,(R (R Z1374 u89 89) u123 123),Z2038,Z2787⟩,⟨⟨(R u7 Z694 7),Z3964,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1496,Z2258,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z926,Z4047,Z926,Z926⟩,(R u65 Z1670 65),Z2412,Z3294⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3615,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1150 71),Z4132,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨Z527,Z3873,Z527,Z527⟩,Z1394,(R (R Z2138 u41 41) u58 58),Z2819⟩,⟨⟨Z751,Z3990,Z751,Z751⟩,Z1531,Z2304,Z3096⟩,⟨⟨Z982,Z4063,Z982,Z982⟩,Z1721,Z2434,Z3317⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1191,Z4149,Z1191,Z1191⟩,(R u70 Z1946 70),Z2736⟩,⟨⟨Z596,Z3909,Z596,Z596⟩,Z1418,(R (R Z2219 u105 105) u123 123),Z2881⟩,⟨⟨(R u65 Z821 65),Z4013,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1569,Z2336,Z3246⟩,⟨⟨Z1006,Z4080,Z1006,Z1006⟩,Z1777,Z2483,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
