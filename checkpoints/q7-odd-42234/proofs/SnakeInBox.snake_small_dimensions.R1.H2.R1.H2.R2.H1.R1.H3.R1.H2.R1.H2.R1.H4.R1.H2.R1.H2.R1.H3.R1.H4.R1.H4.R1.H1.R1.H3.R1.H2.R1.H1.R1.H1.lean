import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 141303956054201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 10403111059) (lf 141303956119745) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 109963377180726) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 10404224882845128286226) (lf 3440961) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136902151184537) (lf 136353804124246) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609772716176) (lf 132506789388489)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 119311441764505) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 140754468831420) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 92369177608216) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 52232909938767)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (lf 1679437) (lf 130307497681093)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 105015911276699) (lf 139653010145376) (lf 105015911276699) (lf 105015911276699)) (lf 121510330785941) (lf 59930564976683)) (node (node (lf 125905692598437) (lf 13422862408) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548574) (lf 8265118743802991411352) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 140754602934462) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 11274715176) (lf 15906218155) (lf 15906218155)) (lf 7896134315035445444742) (lf 140202833862815)) (node (node (lf 118209782145171) (lf 3162395) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 128655746220096) (lf 100617327796375) (lf 100617327796375)) (lf 15906611405) (lf 1612349146650951718)) (node (node (lf 4228112407) (lf 3490145) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311925) (lf 17047617662) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742) (lf 1062978719843958954)) (node (node (lf 100616656707747) (lf 16912523388) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 121510733373595) (lf 141303419363505))) (node (node (node (lf 1695919) (lf 141304359002337) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 12482723892) (lf 11879702695) (lf 11879702695)) (lf 114912455614601) (lf 106390194929471084095537232)) (node (node (lf 101715094462601) (lf 3424565) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136297) (lf 117661971955796) (lf 66524279136297) (lf 66524279136297)) (lf 14966972615) (lf 66527500754985)) (node (node (lf 53328528793625) (lf 3408249) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244527) (lf 66526963769431) (lf 132507057823949)) (node (node (lf 89464347826477860678582280) (lf 14630838362) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1597507) (lf 68725987057749) (lf 1728691)))) (node (node (node (node (lf 1204359) (lf 140754200232120) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 14362001425) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 8265136760400524181660)) (node (node (lf 14161240211) (lf 3162371) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 123157516910646) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 15772459235)) (node (node (lf 102814874558611) (lf 3342663) (lf 102814874558611) (lf 102814874558611)) (node (lf 1116998273120665752) (lf 125358956118106) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14295916691) (lf 128108474212521)) (node (node (lf 15235063971) (lf 1089543) (lf 15235063971) (lf 15235063971)) (lf 140200686117047) (lf 136903762043033) (lf 132507192090831))) (node (node (node (lf 319495) (lf 2089087) (lf 319495) (lf 319495)) (node (lf 1053944578930204834) (lf 105563317338136) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 47830836387863) (lf 3162383) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 128655343566906) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 128108474179749)) (node (node (lf 12684861595) (lf 3539287) (lf 12684861595) (lf 12684861595)) (node (lf 855787295844221082) (lf 136354743648356) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307415701) (lf 1630363545428901930)) (node (node (lf 1026915284316102788) (lf 14362386518) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1581121) (lf 51133398212635) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 70927023841401) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 109962437656616) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 140202699612367)) (node (node (lf 7896026202252887867526) (lf 3440927) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 828762948696850582) (lf 139650862661696) (lf 828762948696850582) (lf 828762948696850582)) (lf 7449747535) (lf 128108608413863)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 122609976533143) (lf 68726792478797)) (node (node (lf 127005875314855) (lf 10201653272) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744817) (lf 999920078253867210) (lf 141303419347153))) (node (node (node (lf 663569) (lf 141304358969537) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 14362001460) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 106390194929471083827036192)) (node (node (lf 101715094446217) (lf 3424567) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638497305) (lf 126458065109076) (lf 31339638497305) (lf 31339638497305)) (lf 1712209) (lf 66527500509225)) (node (node (lf 53330676293661) (lf 3506553) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 66526426882073) (lf 139104127590605)) (node (node (lf 92919941079177) (lf 15436144742) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 123709890977997) (lf 991317)))) (node (node (node (node (lf 1597587) (lf 8389500989) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 15302008932) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 1826911)) (node (node (lf 29139004465171) (lf 3227907) (lf 29139004465171) (lf 29139004465171)) (node (lf 7084346957107568115856) (lf 16107618358) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 15504007363)) (node (node (lf 120407194820755) (lf 3490121) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414163272302936090) (lf 138553095848026) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14698569923) (lf 136904835670185)) (node (node (lf 12013887651) (lf 10201636888) (lf 12013887651) (lf 12013887651)) (lf 105015911309471) (lf 136903762026697) (lf 132507192058031))) (node (node (node (lf 1368199) (lf 14093889002892771967038) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 127007083520195) (lf 123710025195735)) (node (node (lf 84023517546408279781031942) (lf 3326223) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579666835849238) (lf 139650460008506) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 1044961022799544484)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 136354877866086) (lf 1548349) (lf 1548349)) (lf 990910679573217428) (lf 130307900137643)) (node (node (lf 56628540153895) (lf 15301910628) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288241712) (lf 1558297154291458074) (lf 132507192107241))) (node (node (node (lf 9961593105864873607174) (lf 70927023808577) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 99135754527523827993837576) (lf 9371954918371161194702)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953558581) (lf 123158724870216) (lf 35737953558581) (lf 35737953558581)) (lf 100949364644900102929465414) (lf 1044962122311188646)) (node (node (lf 12819095707) (lf 3391851) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 999917878962077846) (lf 132507057873101)) (node (node (lf 127005875364007) (lf 12214919222) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728433) (lf 999919527894007962) (lf 9445818464107210014928))) (node (node (node (lf 1712273) (lf 141304224751857) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 15435874356) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023577) (lf 138552693194836) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353743) (lf 128108608659625)) (node (node (lf 123705863938201) (lf 3391869) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148527) (lf 66526426865737) (lf 8855504637150434525356)) (node (node (lf 101716705222821) (lf 16643981319) (lf 101716705222821) (lf 101716705222821)) (lf 15235342531) (lf 139103053766869) (lf 1024053)))) (node (node (node (node (lf 73733) (lf 141304224653501) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 16643981329) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 69825498701911)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827363070096) (lf 105565599039546) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314768067) (lf 8634112179769926238370)) (node (node (lf 981871590655615122) (lf 3211601) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399648939) (lf 128657893703776) (lf 103916399648939) (lf 103916399648939)) (lf 12544200349672429617172) (lf 9150634525732254580904)) (node (node (lf 29139809902627) (lf 12214902838) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833775) (lf 123709622395033) (lf 131407411994831))) (node (node (node (lf 110512261243017) (lf 141304358756543) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365933) (lf 16107372568) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 123710025162959)) (node (node (lf 118208171548823) (lf 3424537) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (lf 14832771277) (lf 1612349146718330950)) (node (node (lf 8117414157133615939732) (lf 3342687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311931) (lf 136355146301546) (lf 68723839311931) (lf 68723839311931)) (lf 1761367) (lf 129207851638955)) (node (node (lf 88858040197222780681601030) (lf 1966213) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421881) (lf 122610379350227) (lf 141303419363561))) (node (node (node (lf 1433735) (lf 70926889394241) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 136350717116456) (lf 4228243495) (lf 4228243495)) (lf 119310502125765) (lf 9371954918370892693662)) (node (node (lf 84628054252200188107210760) (lf 3211569) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558569) (lf 16107765832) (lf 35737953558569) (lf 35737953558569)) (lf 16040730831) (lf 66527500755045)) (node (node (lf 14966841503) (lf 3309935) (lf 14966841503) (lf 14966841503)) (lf 1135012671898730652) (lf 48934106603593) (lf 130307900350637)) (node (node (lf 8486322024707362447494) (lf 14227767303) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933595545760) (lf 68725987057755) (lf 9445818464106941382832))) (node (node (node (lf 1234000593027235859) (lf 141304224686273) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 35737416605737) (lf 16912449588) (lf 35737416605737) (lf 35737416605737)) (lf 8560226109437932765320) (lf 141302345441489)) (node (node (lf 50029859676187) (lf 3522875) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107875993) (lf 125358687682646) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353737) (lf 136904835915977)) (node (node (lf 8265006124671624773776) (lf 3359103) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705567) (lf 66526426767385) (lf 69826438324327)) (node (node (lf 101716705222793) (lf 17046757502) (lf 101716705222793) (lf 101716705222793)) (lf 1613893) (lf 123709890928845) (lf 2039929))))) (node (node (node (node (node (lf 1204357) (lf 136904835801273) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 13422362641) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 12013723795) (lf 141303419248833) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783081) (lf 116560447045686) (lf 106114751783081) (lf 106114751783081)) (lf 58829979623499) (lf 9445746397715736690848)) (node (node (lf 87421711769747) (lf 3506497) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614182553) (lf 138552827412566) (lf 136901614182553) (lf 136901614182553)) (lf 14430150867) (lf 132506789388457)) (node (node (lf 11208532131) (lf 3506559) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 136904298930391) (lf 13503516619794991923246))) (node (node (node (lf 1105927) (lf 140754468700348) (lf 1105927) (lf 1105927)) (node (lf 837765199746654370) (lf 10200973336) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 69825364451415)) (node (node (lf 30238247673875) (lf 3178765) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (lf 5436448843) (lf 125909316706469)) (node (node (lf 85837127663781805736280084) (lf 3424599) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911211163) (lf 126459138850916) (lf 105015911211163) (lf 105015911211163)) (lf 117112149942421) (lf 61030076604459)) (node (node (lf 774711505958748292) (lf 14227767301) (lf 774711505958748292) (lf 774711505958748292)) (lf 9371810785588751483038) (lf 9150593986187843141784) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 1153061708313116862) (lf 1286289) (lf 1286289)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 8486430125394151096454) (lf 122610245099727)) (node (node (lf 118209782210711) (lf 3195163) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 16107700288) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 128108608643239)) (node (node (lf 6375596055) (lf 3514795) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311917) (lf 138555109113976) (lf 68723839311917) (lf 68723839311917)) (lf 1540282755446259734) (lf 1071985919098699946)) (node (node (lf 127004935774371) (lf 17046741118) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389089) (lf 122610245066955) (lf 141303419347177))) (node (node (node (lf 927837191354318982) (lf 141304359002305) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 12885426228) (lf 12819243183) (lf 12819243183)) (lf 128107668906183) (lf 106389051217826615441096736)) (node (node (lf 119309428007063) (lf 3506485) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542185) (lf 119860995244116) (lf 35737953542185) (lf 35737953542185)) (lf 16040714439) (lf 57731273269289)) (node (node (lf 53330676293663) (lf 3424633) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 53332287348761) (lf 132507057823917)) (node (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4765294659) (lf 53332555767837) (lf 15168323762)))) (node (node (node (node (lf 1335431) (lf 136904768684216) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 14630920282) (lf 58827831894059) (lf 58827831894059)) (lf 125908377215173) (lf 9298167940976811344028)) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 125356540198966) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 15369789635)) (node (node (lf 120407060603027) (lf 3375433) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 14698602707) (lf 136905372803273)) (node (node (lf 11476983971) (lf 1106053) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 123709622493385) (lf 132507192090799))) (node (node (node (lf 581639) (lf 1720445434923434078) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 109961363914776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217821735768159698950) (lf 69825364418591)) (node (node (lf 47832447000599) (lf 3211535) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396149973103861798) (lf 16107651130) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 7315529805) (lf 130307497435301)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844155546) (lf 138553766936676) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330671253) (lf 131407546245323)) (node (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 35738356162593) (lf 52232909840411) (lf 9372026984762365821102))) (node (node (node (lf 1679517) (lf 70927023841377) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 140202699612319)) (node (node (lf 7896026205551489900678) (lf 3211559) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 855785096552431766) (lf 116561655005256) (lf 855785096552431766) (lf 855785096552431766)) (lf 5302214727) (lf 131407143297191)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 999917878962176198) (lf 13429788191944442740780)) (node (node (lf 100617059360931) (lf 11275395112) (lf 100617059360931) (lf 100617059360931)) (lf 106115557171377) (lf 999920078253867162) (lf 141303419314385))) (node (node (node (lf 1187977) (lf 141304358904033) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 14630469684) (lf 16040452267) (lf 16040452267)) (lf 114912455598217) (lf 106390194929469984315408416)) (node (node (lf 119307280490633) (lf 3473719) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119913) (lf 128657088397396) (lf 66524279119913) (lf 66524279119913)) (lf 53331750412361) (lf 132506789404901)) (node (node (lf 53330676293657) (lf 3539321) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956087) (lf 53332287332425) (lf 139104127590573)) (node (node (lf 101716705222823) (lf 15704580202) (lf 101716705222823) (lf 101716705222823)) (lf 15235326147) (lf 139103322218715) (lf 991285)))) (node (node (node (node (lf 1597603) (lf 8389369917) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 15435874321) (lf 129204361732267) (lf 129204361732267)) (lf 8412670170696942895236) (lf 53332690034775)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 136351656640566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 15504007331)) (node (node (lf 120409073901723) (lf 3440975) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559987) (lf 139652607492186) (lf 105016045559987) (lf 105016045559987)) (lf 14698569875) (lf 9150666052579048063176)) (node (node (lf 15235113123) (lf 11275378728) (lf 15235113123) (lf 15235113123)) (lf 140200551866551) (lf 119311307448473) (lf 140203907735759))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 123710025195727)) (node (node (lf 100615582834835) (lf 3424531) (lf 100615582834835) (lf 100615582834835)) (node (lf 1396149973036613654) (lf 109964048269376) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832738507) (lf 1062975421309026468)) (node (node (lf 12684861589) (lf 3539291) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026805) (lf 138553901154406) (lf 35738222026805) (lf 35738222026805)) (lf 972894631594852500) (lf 131407411962059)) (node (node (lf 56628003266595) (lf 15436128358) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228421268288241696) (lf 12765570287955624935450) (lf 141303419363565))) (node (node (node (lf 1302673) (lf 70927023611969) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485877768) (lf 8265145767599913156766)) (node (node (lf 13745439023113) (lf 3522857) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813353) (lf 125357748158536) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 3441003) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 999917328870719638) (lf 132507057873069)) (node (node (lf 6715398561535624495238) (lf 12483354682) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728417) (lf 1810525) (lf 9445818464107210014896))) (node (node (node (lf 1204243) (lf 141304224751841) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 15704342580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668971721) (lf 141302345490641)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279021593) (lf 139652204838996) (lf 66524279021593) (lf 66524279021593)) (lf 123709085556937) (lf 136905372803303)) (node (node (lf 123708011454617) (lf 3416479) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 66526963769417) (lf 9298240007368015970476)) (node (node (lf 128104984289445) (lf 16644104312) (lf 128104984289445) (lf 128104984289445)) (lf 14161633475) (lf 121510733455517) (lf 827477)))) (node (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 16644186232) (lf 102816082649251) (lf 102816082649251)) (lf 47833655337027) (lf 53332690001951)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550856883) (lf 109963645616186) (lf 12550856883) (lf 12550856883)) (lf 981897982156300482) (lf 1876069)) (node (node (lf 981886983818403986) (lf 3244369) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399648923) (lf 16107962464) (lf 103916399648923) (lf 103916399648923)) (lf 119311307530437) (lf 9150666052579047833768)) (node (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833759) (lf 136904298930329) (lf 131407411994799))) (node (node (node (lf 6198790635083801870468) (lf 140203773386943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 140202833862871)) (node (node (lf 118209782161559) (lf 3473689) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 1612349146718330918)) (node (node (lf 1302559) (lf 3375457) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 138554169589866) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755513507910) (lf 1071986469458690250)) (node (node (lf 88859811084653856798556166) (lf 16643981317) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421873) (lf 122610379350219) (lf 132507192074449))) (node (node (node (lf 1695879) (lf 70926620958785) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 138549740404776) (lf 7449468967) (lf 7449468967)) (lf 128106595147973) (lf 9371950412022486253726)) (node (node (lf 84628054252200188107194376) (lf 3309873) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953558553) (lf 136352864600136) (lf 35737953558553) (lf 35737953558553)) (lf 13893198023) (lf 57731273498697)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135012671898615964) (lf 66526426882133) (lf 139104127639757)) (node (node (lf 8486322024707295297670) (lf 14228185172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595480224) (lf 53332555816989) (lf 9445818463007429755056))) (node (node (node (lf 10134659219) (lf 141304224555201) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 17046683700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8560262138234951729288) (lf 9445746397716005191888)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297257) (lf 126458199326806) (lf 136901614297257) (lf 136901614297257)) (lf 8265082710607389065360) (lf 136904835915945)) (node (node (lf 8265006124671624741008) (lf 3383707) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672799) (lf 123709622509781) (lf 61030076833839)) (node (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 139103322218709) (lf 13872528070709319761976))))) (node (node (node (node (node (lf 1335429) (lf 140754200363224) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 14227767313) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 14161207443) (lf 9482770506746634698944) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 117659958689846) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 9445746396616225063072)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 864792845495894168) (lf 139652339056726) (lf 864792845495894168) (lf 864792845495894168)) (lf 14698586323) (lf 136904835899593)) (node (node (lf 11476967587) (lf 3539327) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 136903762043081) (lf 132507192090855))) (node (node (node (lf 73735) (lf 139104060407996) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 100065759117336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834057990211) (lf 52232909938719)) (node (node (lf 47830433718291) (lf 3195149) (lf 47830433718291) (lf 47830433718291)) (node (lf 837769598262853778) (lf 125356808634426) (lf 837769598262853778) (lf 837769598262853778)) (lf 7315497035) (lf 130307766132933)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 102816351084699) (lf 128658162139236) (lf 102816351084699) (lf 102816351084699)) (lf 121510599237829) (lf 1630363545496281162)) (node (node (lf 1026913085091496068) (lf 14228168788) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9371810785588483047582) (lf 1794139) (lf 9372026984762366017742))) (node (node (node (lf 1679505) (lf 140203706269886) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 8486466154191170060422) (lf 140202699612375)) (node (node (lf 6715326495144419672198) (lf 3522845) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855785096552530086) (lf 136352327729216) (lf 855785096552530086) (lf 855785096552530086)) (lf 1695823) (lf 131407277777095)) (node (node (lf 86441664369572614550798358) (lf 3359079) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 139654620758136) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881991) (lf 1941613)) (node (node (lf 100617059377319) (lf 1105937) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744825) (lf 122610245066907) (lf 132507057856721))) (node (node (node (lf 139273) (lf 141304358969585) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 13422362676) (lf 16040468655) (lf 16040468655)) (lf 119310502125705) (lf 106390194929471084095537184)) (node (node (lf 88520954912905) (lf 3359031) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953542169) (lf 123159530176596) (lf 35737953542169) (lf 35737953542169)) (lf 16040845519) (lf 66527500738601)) (node (node (lf 35736342732825) (lf 3449251) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 66526426882121) (lf 139104396091597)) (node (node (lf 97318121824421) (lf 15301640199) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 105181121517887267174711324) (lf 1024121)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 15033573472) (lf 58827831861283) (lf 58827831861283)) (lf 125908377247941) (lf 9298167940976811278492)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 126456051843126) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 15369789603)) (node (node (lf 120409073885339) (lf 3424585) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371881812010) (lf 16107913306) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14430134467) (lf 136905372803241)) (node (node (lf 12013854883) (lf 1089553) (lf 12013854883) (lf 12013854883)) (lf 140200686117023) (lf 136904298930389) (lf 140203907735783))) (node (node (node (lf 1122439) (lf 1720445434923434046) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 105784551419033653416149022)) (node (node (lf 47832446984211) (lf 3244303) (lf 47832446984211) (lf 47832446984211)) (node (lf 1396149973103861782) (lf 136351925076026) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315628109) (lf 1062977070778040516)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (node (lf 846779546229620890) (lf 139653278580836) (lf 846779546229620890) (lf 846779546229620890)) (lf 990910679573217476) (lf 131407546245291)) (node (node (lf 56627600613411) (lf 15033475168) (lf 56627600613411) (lf 56627600613411)) (lf 70922862583841) (lf 1558297154291458122) (lf 9372026984762097385646))) (node (node (node (lf 1679533) (lf 70927023841345) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 117659019165736) (lf 15906349229) (lf 15906349229)) (lf 57729796874311) (lf 140202699579599)) (node (node (lf 7896026205551422750854) (lf 3309863) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 117661166649416) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449731143) (lf 1071984270166999238)) (node (node (lf 14966595743) (lf 3506535) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 999917878962176150) (lf 132507057873125)) (node (node (lf 127005338427555) (lf 425991) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 999920078253801626) (lf 141303419314353))) (node (node (node (lf 1319057) (lf 141304358904001) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 15033172020) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 141302345490653)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953443865) (lf 16107864148) (lf 35737953443865) (lf 35737953443865)) (lf 53331750395977) (lf 136904835916005)) (node (node (lf 106113677910173) (lf 3187075) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956079) (lf 66526963769429) (lf 9298240007368016167116)) (node (node (lf 101716168335497) (lf 1966087) (lf 101716168335497) (lf 101716168335497)) (lf 13624729795) (lf 123709890977949) (lf 1024101)))) (node (node (node (node (lf 873787397950718084) (lf 14020102025498287898684) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 1966097) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172895966150788) (lf 69825498701915)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 138550679928886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509461699) (lf 15772442819)) (node (node (lf 120409073868947) (lf 3490127) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 125359358771296) (lf 105016045559979) (lf 105016045559979)) (lf 8043744303020015894674) (lf 9150666052579048063144)) (node (node (lf 8338730055520019054755) (lf 425989) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 136903762026649) (lf 140203907735727))) (node (node (node (lf 40134926082057) (lf 141304358887647) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 140202833862875)) (node (node (lf 118207768879251) (lf 3326231) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091763) (lf 116561118134336) (lf 105015777091763) (lf 105015777091763)) (lf 15906480331) (lf 1062977070777794724)) (node (node (lf 14832345237) (lf 3178845) (lf 14832345237) (lf 14832345237)) (node (lf 35738222026797) (lf 139653412798566) (lf 35738222026797) (lf 35738222026797)) (lf 990909030104334484) (lf 131407411962027)) (node (node (lf 56628540137507) (lf 15704563818) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268019740704) (lf 1558296054712582170) (lf 132507192107217))) (node (node (node (lf 1695889) (lf 70926889590881) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 99135754527527676485861384) (lf 9371954918371161194654)) (node (node (lf 84628054252200188107210772) (lf 3162411) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772813337) (lf 126457259802696) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 1071983720075411622)) (node (node (lf 12819095703) (lf 3457387) (lf 12819095703) (lf 12819095703)) (lf 864795044787617948) (lf 1777753) (lf 139104127639781)) (node (node (lf 8486285992611741450374) (lf 12886007872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7121298999747529801888) (lf 53332555817045) (lf 8892402629997261095088))) (node (node (node (lf 1543675923) (lf 141304224751809) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1966132) (lf 1450033) (lf 1450033)) (lf 8560262142083443769540) (lf 123709890961617)) (node (node (lf 7969822190145161560200) (lf 3473723) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288719529) (lf 119861129461846) (lf 106115288719529) (lf 106115288719529)) (lf 132505178579145) (lf 132506789404873)) (node (node (lf 7084274890716363292816) (lf 3441021) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705591) (lf 53332287234073) (lf 9298240007367613317292)) (node (node (lf 101716168319113) (lf 16912449543) (lf 101716168319113) (lf 101716168319113)) (lf 15235375299) (lf 139103053766861) (lf 827445)))) (node (node (node (node (lf 1220741) (lf 139104127525053) (lf 1220741) (lf 1220741)) (node (lf 129204361715875) (lf 16912449553) (lf 129204361715875) (lf 129204361715875)) (lf 56629748359235) (lf 69825498701903)) (node (node (lf 702645114753925252) (lf 3383707) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282388643) (lf 116560715481146) (lf 12282388643) (lf 12282388643)) (lf 1053955576194228418) (lf 128108474425541)) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (lf 119311307530389) (lf 1925227)) (node (node (lf 125905424130211) (lf 12885991488) (lf 125905424130211) (lf 125905424130211)) (lf 7084410014100092207262) (lf 136903761928345) (lf 140203773485263))) (node (node (node (lf 7379382255801213173892) (lf 140754603065566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 123710025162911)) (node (node (lf 100615985488019) (lf 3490073) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 125357211287616) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 1612345848116068390)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (node (lf 35738221977645) (lf 16644964472) (lf 35738221977645) (lf 35738221977645)) (lf 1540282755513507862) (lf 1071986469458690218)) (node (node (lf 88859811120685952352403462) (lf 16644087928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691421857) (lf 122610379350171) (lf 132507192074417))) (node (node (node (lf 1433759) (lf 141304359002361) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 139649252048936) (lf 7449600047) (lf 7449600047)) (lf 110514274869385) (lf 1843297)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524816023607) (lf 138551887888456) (lf 66524816023607) (lf 66524816023607)) (lf 14966972619) (lf 57731273498665)) (node (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 48934106603545) (lf 139104127639725)) (node (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 68725718605909) (lf 1859795))) (node (node (node (lf 10403094675) (lf 141303956250849) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 102266795671606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 50031738740763) (lf 3375425) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297241) (lf 128657222615126) (lf 136901614297241) (lf 136901614297241)) (lf 8855378520966094717072) (lf 128108608430249)) (node (node (lf 8265006124671490523280) (lf 3408255) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405495) (lf 119311441764553) (lf 69826438324303)) (node (node (lf 8560118009301034123428) (lf 426001) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111478853827) (lf 123709890928797) (lf 141303956185305))))) (node (node (node (node (node (lf 1597573) (lf 140754200363192) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 14228267092) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 9298167940976811344076)) (node (node (lf 12013756563) (lf 9482770504547611443392) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 119858981978166) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607107) (lf 15504023779)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116998273120780456) (lf 123159932829786) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 14295916739) (lf 136904835899561)) (node (node (lf 12013838499) (lf 1105925) (lf 12013838499) (lf 12013838499)) (lf 106115691372703) (lf 119311441666201) (lf 140203907735787))) (node (node (node (lf 188423) (lf 1153060608667254972) (lf 188423) (lf 188423)) (node (lf 1053944579064430763) (lf 102264782405656) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3326221) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608667668) (lf 126456320278586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 130307766132901)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 855787295844221098) (lf 16107995236) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237781) (lf 1630363545496281130)) (node (node (lf 1026915284114751620) (lf 14362001413) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9371806279240076607646) (lf 52233044189259) (lf 9372026984762366017710))) (node (node (node (lf 1417349) (lf 2105473) (lf 1417349) (lf 1417349)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 8486466157489772093574) (lf 122610245099679)) (node (node (lf 7895918115861830975622) (lf 3408159) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096552530070) (lf 138551351017536) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436465227) (lf 131407277777063)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187757) (lf 139654889193596) (lf 106115557187757) (lf 106115557187757)) (lf 122610110881943) (lf 68726792478821)) (node (node (lf 127005338443943) (lf 1187975) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 122610245001371) (lf 132507057856689))) (node (node (node (lf 401425) (lf 141304358969569) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 14227767348) (lf 11745452199) (lf 11745452199)) (lf 119311039013061) (lf 106390194929471084095471648)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023605) (lf 125358553464916) (lf 66524816023605) (lf 66524816023605)) (lf 8781650092566125297862) (lf 57731139051561)) (node (node (lf 53328528777241) (lf 3473785) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 48934106505241) (lf 139104396091565)) (node (node (lf 101716168335525) (lf 15301927012) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 123709890978005) (lf 991333)))) (node (node (node (node (lf 1335443) (lf 2072701) (lf 1335443) (lf 1335443)) (node (lf 10994520702001000833058) (lf 15301640209) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7822338331541218279556) (lf 9298167940976408625308)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607913) (lf 128655075131446) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 15772475619)) (node (node (lf 102815008776339) (lf 3457353) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414164371881811994) (lf 136354072559706) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14430134419) (lf 132506789159081)) (node (node (lf 15235080355) (lf 1187973) (lf 15235080355) (lf 15235080355)) (lf 105015911309487) (lf 123709622493337) (lf 132507192058063))) (node (node (node (lf 1237127) (lf 1720445434923302974) (lf 1237127) (lf 1237127)) (node (lf 7315234859) (lf 117657945423896) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 105785658223678075989245982)) (node (node (lf 47832447049751) (lf 3293455) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396146674501730326) (lf 138550948364346) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027432139) (lf 1062977070778040484)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (node (lf 855786745484361882) (lf 16108011622) (lf 855786745484361882) (lf 855786745484361882)) (lf 8117540287063797563540) (lf 130307900334251)) (node (node (lf 56628003282983) (lf 15301640197) (lf 56628003282983) (lf 56628003282983)) (lf 96716463925156082222497824) (lf 12765570287955624935450) (lf 9372022478413690945710))) (node (node (node (lf 918828892453732484) (lf 70927023808609) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8707709976289488486564) (lf 119858042454056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 57729796874249) (lf 140202699579551)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 119860189937736) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 1071984270166999206)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 972895731106496662) (lf 139104396091627)) (node (node (lf 127005875298467) (lf 1105972) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728441) (lf 990912328639266970) (lf 132506789224625))) (node (node (node (lf 1450129) (lf 141304358772929) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 15301640244) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 123710025179345)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023593) (lf 136353669906516) (lf 66524816023593) (lf 66524816023593)) (lf 12396576851988690042896) (lf 128108608659657)) (node (node (lf 123705863954585) (lf 3219847) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956063) (lf 53332287332377) (lf 9298240007368016167084)) (node (node (lf 128104447402121) (lf 1966215) (lf 128104447402121) (lf 128104447402121)) (lf 14161600707) (lf 121510733455565) (lf 1024085)))) (node (node (node (node (lf 1089541) (lf 141304224653533) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 1966225) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172896167501956) (lf 53332690001999)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497287824) (lf 139650191573046) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314800843) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105016045559963) (lf 126458870415456) (lf 105016045559963) (lf 105016045559963)) (lf 1744981) (lf 8855486620552901755048)) (node (node (lf 1351717) (lf 1089588) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 136904298930377) (lf 140203773485287))) (node (node (node (lf 79791760605864921497911300) (lf 141304358887615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 123710025195679)) (node (node (lf 100615985504407) (lf 3375385) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (lf 14027432133) (lf 1892455)) (node (node (lf 14832607389) (lf 3318163) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026781) (lf 16108044394) (lf 35738222026781) (lf 35738222026781)) (lf 990910679573102740) (lf 131407411765419)) (node (node (lf 56628540203047) (lf 1966085) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228420168508112928) (lf 1558297154224209946) (lf 132507192107185))) (node (node (node (lf 1302663) (lf 70926889590849) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 16107503656) (lf 7449485359) (lf 7449485359)) (lf 114912455614661) (lf 9371954918371161129118)) (node (node (lf 84628054252196339615170568) (lf 3178801) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136309) (lf 128656283091016) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 1908841)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 1135012671898730668) (lf 53332287348821) (lf 130307900350669)) (node (node (lf 8486322021408760414342) (lf 13422878792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602264933595545776) (lf 53332555817037) (lf 9445818464107209818288))) (node (node (node (lf 1812127763) (lf 141304224686305) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 16643981364) (lf 35737416622121) (lf 35737416622121)) (lf 7969930299079227113608) (lf 141302345474257)) (node (node (lf 1269787) (lf 3506491) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 123159664394326) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353741) (lf 132506789404841)) (node (node (lf 8264866511433774596240) (lf 3539325) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 66526963769369) (lf 1957999)) (node (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 8338874188302428700867) (lf 139103053766813) (lf 696373)))) (node (node (node (node (lf 1351813) (lf 140754468831452) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 16912621692) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 69825498701855)) (node (node (lf 954848892909928580) (lf 3178761) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 117660227125306) (lf 12282388627) (lf 12282388627)) (lf 1053962173263995074) (lf 128108474425509)) (node (node (lf 6241361947) (lf 3359063) (lf 6241361947) (lf 6241361947)) (node (lf 105015911276715) (lf 138553498501216) (lf 105015911276715) (lf 105015911276715)) (lf 121510330785989) (lf 61030211084331)) (node (node (lf 125905692565667) (lf 13422362629) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751548590) (lf 9150593986187843240136) (lf 140203773485231))) (node (node (node (lf 7379454313395251101828) (lf 140754603065534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 140202833862863)) (node (node (lf 118208171532435) (lf 3522841) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642841239) (lf 126456722931776) (lf 105015642841239) (lf 105015642841239)) (lf 15906480325) (lf 13208364209916567142438)) (node (node (lf 4228112411) (lf 3440993) (lf 4228112411) (lf 4228112411)) (node (lf 35738221977629) (lf 16913399932) (lf 35738221977629) (lf 35738221977629)) (lf 1540279456911376406) (lf 1071986469458493610)) (node (node (lf 96218610196643) (lf 16912449541) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744829) (lf 121510733439179) (lf 141303419363537))) (node (node (node (lf 1695903) (lf 141304359002353) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 12214255668) (lf 11879702699) (lf 11879702699)) (lf 128107132035271) (lf 70925010313297)) (node (node (lf 101715094462613) (lf 3391797) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 139651399532616) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 66527500755017)) (node (node (lf 35736342749209) (lf 3375481) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 53332287348809) (lf 139104396091621)) (node (node (lf 89464347826474012186542088) (lf 14362402902) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602263833815416992) (lf 53332555767885) (lf 1859763))) (node (node (node (lf 12013707411) (lf 141303956250817) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443753096) (lf 9445746397716005191840)) (node (node (lf 50031738707987) (lf 3408193) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184553) (lf 16107880534) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 136905372803301)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 136903762043093) (lf 69826438324271)) (node (node (lf 8560081976655523119240) (lf 1187892) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907571876035) (lf 139103322218701) (lf 141303956185273))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d2672c7e109322dbc19285d099c71014661c6ad0d8a0fda65fc16b198201563328053923e24ea021ca1f0086330c02a80530be217ec32940458f5a1cea021c043008a287e50f87f113fd32a617e80f2808b330c02a80530be217ec32b4043942e010c022863b0c8a1834038806f10be32a465f4a1b94361fac4ff4ce181762fda654c043008a18ec322860d0ebe28446548043008a18ec322860d10be330c2bf88050dfe337a4a5c9630fc5225e4a5889711d60aaa66fc8a3142132fe3ed89ff197e1bfc3fa8a1099bb1cd41974cdb8dda1eb266cc4370df2161423e4cd78b0a202a66ac16b0cc9334e0d886ba99a325fc474c96511d1333e4bf894992ca2522666c3751065332e347873a999302ec0794cc7924e250c4764963801e004434c4895912a258a662c91f12bd330e50387f713fd3306055853c997f1fac50d4cbd85f6324a630c85318c132ee2f885c899730bec1644cb78bd6208a65ac49d0ba12fc61b28bf09967217c4104cb190be207a482c9850766226e44d8904995f1de435c4cad8c3220aa655c7790d7532a63f38a1a87f70fec20d8450994f02ac652c35f0559328e3798871100d2396472897b116d328642e881e92df059404980d4911b25bc4464c9f82d222964528050982702ac15748a38fea27fa445c8a300812226445888892b3142c609478380a21e0c457893712b13276104820d0b6216b407d80ff090e120c5b6435987d212c420a435786b201241ab4c9b8a0a172a64cc879192e2f843b28c06992f208c4108605188d325604180c4992707241014be186a62f82648c4bb096e1ab2647c791039a1b3a646cc8d182f17fc60b4c8d981e207c410860117c1322e5cc849a991320f4420838d173d31b621f8c6c990f12f42074c85897a1052641c02f0066154c4ef4c7d98f21da43b58c7c99031a1c3584c7f98f21d9c3b28c7d96ea013c63dc353104531e640f882106a22dd263bc2e9006a036a63acb050afe2bca639cc7315aa1b9c52a4c738db61b745244b758bee2dd2638c38910812fde2c08bf6985b04c42608c2c98df0704164490f92b6243a636c78f0d9931ae0e782c898d30924027491192221ae2633c1ab059131963c38b9c98c71ab440b852c98c3186462fc36b105d317630c8c3f18b72efc29d492392ca248a48fc97b123d316621186b898af1a243f148b19272224e02888931161251619d830e921725144bd890a98ab1f7c39e4c53822a174248ec91d12e624f2628c3e70885313e3c0882a989b04541974c4b8ec2013a469c89b11a5233e4b288ce9893102c3564c478eca30b2488c91112993116211853a98330df460c4c4383921b3a620c29b07260ca261fc619105d30f63268c3b8f4220f261cc4370d9930de4158c3597b224ea5f1c83f17c62102619c26d00c5225644a893e986317643324c2f8de6201246fc8ff12e6237a616c767009d22f64a188bc98571c2c4024c2992fe225447482aa984f1de43604c25880e14b2611c8e512f623f2610c89512c5307e1d28269065923064b688c0983b258c4b28900899f20bc267882c98370dac15548c392de230a5edcbdb105d227644e8979105d306614d82c6982f1da440f4c15881a013a468c89711a1304e3218c11892e1742607c76b009d303637d8c0b85fe201a604c78d107d301e301881e92e325cc4b84c058d0e1bb43664c038b063006440880491bb2f6446e4bff8afe202a5fec57f1011117e2c188670c761a0c2a685510a1a1354402845f08852fee376880a97f315fc5fbc5030a9d2fd62c2880497e7213c5f8c615105d2fbe308854c97db191c2a94beb8eee1b3a5f4c5050bce172a5f3c2ff051e080a5f2c58317652f8e327879500c52f861a8804e97bf21d44044bdd880a14b25edc95f17b325ec4bc4bd78c8a154a5eac9670ff52f4e43a8bd185ee201a5e7c863103d2f3643a8bcb85ee20225e4c437176d2f1e37688049223114444cc89912212f163aa8820978716444024bc18ebe207a5dfc92312ca25fa5dec77910592eee43b881e9773106435c4bb78a0615f42a74bb58de62ece43e8804976304dc30684b309821d025ccc4b317312ebe281857f0a992eb635886af097e1d8c0274bab8d621abc25f840e973f138c5cf4ba98f46138c0314ba784421d0a5d2c1c30df61b425d1c7850e852e86424882c973f09c40314b9d90ca20f25cdc21b065d2e6625a881e972f1f8418d85ca972b08441954b93872e0e540314b918d1a1f8a5c7c79310be20f25c6c2ab17171aec5c4c8eb170f256c4a54b85836a06dc5afcb5f00012e0e09b832897030ca40ac85ca96ff04542e54b7d81560ab25bdc1b105552de634787e296ef1acc356870703452dd62fa804e96e70d3c5b44b718e7a1d0c12684b5009d22ae42e8840914b22ac447c041111e2292444c88900012dbe34a84990e812db60008041111225b44514b6b92f623925b4c75d0eb6013a5b3c4970c9217225b2c37510592d8e21b854a885b10b45b0c49307ed2d7e028888d12de22aa5aec8ab00a12d6e4bd895e96b30fac1f4873a96af1434287801496ab02ec2a74b5383921b425a8c2e714fd2d3e1778a42969b2d3457b857315992d362b0856515a12d2e16b8a7f05ce297a16bc2d705ba298a2adcb4b0ab62b842b08ae48ab715b42ad8af696972bbc580855716392d263f387e915cd) (ReplayFast.packedGroup 6 0x36a614d8d5c9acb05ac17283b29abf01341ad4c2d892e1722503cd6515da0a3c6af8a07134a364c578834b185a0f7a6d3c4e509ae1f626d2c7d309b21f6a4adc4970d1e1e6439d495592b625526d1c1a1040923864b288e092a325cc4a84da1824a0f626cfc7570e7612c43564d9d82a60ca2616c821185a208a3a8c7510ea6013a6cdc219064d22a645480509b33097412d82aa8c3f187c4174d978c4614ea6cac5d915c5364e3f88a669b2302ac16a82af198e15026b2c2ff1ac92236446800098ab31541934d8f84aa094c1554d8d869620826c5c7110b3a20326c4cd4914cd361e0c281a69b0b06340c583269b0708941934d818ba619926bfc0ab145935f60d582ae9af713cc33e4d5f9abe35926bcc779105535de11083269aeb10bc2a74d738e22202a68bc2a31a2d35c632288449adf142c3f14d6d828e04940bb4d659aca2bba6b5c70d100d35a638388069acf12541fb4d658fd6299a6b1c4090d593586197832702522dc2625c7550e791dbe3b18c4a8edb1db4026876e929702244a54d5f90fe2bb26aec1c90589356e1ba830e96cb2d944168d5386ca29fa6a8c1cf0599353602580490ee134c628285f11046326c697c5c9049a04a45cc804e99eb1a1c21a86d099bf02ac67a8bf8874305540ac8bae873f0e8402e839e97f302ac2b3853e97c7110426a84e30fa92eae3028603009d07de2ff8601009d07d60fb81f508fd2e4e025804d06a92e365d580210d611f1625d84fa808f011c4e787c496af0b644c5c35f05551f166a68cdf10ca2f8c4328cdf08be3534023898b0f2a098c41e863b1aa22d5c4c582630f2a219466f883d0c76353422f8d510f8a1f5c02387f90a721fcc698881d172626945c64b938afe2fe25c6cc47026e325c5334b578dfe29ba4c5ccdf1a9a0d740238d5b10ca117c031864f071a0e6c0aa883d0eee262c28684430aa216245c98b571a5e1b5c37f8abd15162c8c51a8b8d14a534be432804716ae343e182880696af1f74386899714de2d5c3af8c83833a1aba5c9cd4d19be018c0aa864f175e011c3f98a66971b0bb40d88b8c9317219432781550736337c6a68b931ab6117c68748978dc606c444b86b8808f356c6a6886508be337c29c80470c8a142c420883d19062e4c3ca806307360554687404790ca117c3fa8d2f001600344c589e70dfe1d7c4038805103e32cc2bf8583026e321c023834d0c12355c25c81a303e21f6a697cd4d19be21945f18d4d10ca117c66f8b931a5e011c2bf8d531965356e6a68cdf10ca1e3468a8c2f0de620fc32785450da630ce0188c329ab31e546aac395107d35363268b8e9a870a143ca87d89a5f219422f804719661d7c66f8d4917f3140c64b801d004214ca22fc5851855011e6a187950f261e1c66f88650a7234bc02386450a1617d44208c8300c605440aa85d10aa60fb424e40479a5e207409b886519be350c3c987950f1a353402680470492117c0068bf913ce1bfc6ab88050a4a321a22fc0630c9e21040a5815508be2ebc3044bf9805e00cc5fc4d4d9a5e04dc6a187950f26337c1aa8d550c9e018c4c58c991a99355e37f86b49aab219466f87930f2a21041dc838d1012201c031857f0dfe276c3f989e69a5f337c6a1880f0ff232c43af8d2e9aa71d7c6a44d4f903e1f6c09b8d4b848a0d526a1ccdf10ca20f441f863b0c9a193c6a18d4b100e20142bf85890b0a353c17d839d04c635463e987d90eca13ea6a7c3050732018c6a6c7f713b5352e4328cdf107e20f4326864f1a8618ec37f870b0f8a352c1cc8063005e00cc4f38bf98fe62fe44ed4d4b873a098c3eb881d1a6a35146a4c7f71a8f1fd45734d458a0615fc29847c58f8a13ec25c881e9a870e2c1a883530776018c4c58c47009e207c25c87d699bf33f466f4d4193e6018a69fc1550aa5343e68785529a7b04a42e748a992da22a269dc3e9093934e65878591159d34d600e8133188d34be69a878d0eee34dc65888230f621d9469c87f70fea2ca44d88b231a5e2b9c4028807188e2f842ca85910b1a1554167834f02522af451a8ad3162a2a942118d3b0a76344c49386e31286294c47682fb194e2a2a69dc6110c26326c5844d3994ee29bc3f98d3114ce32c43d888230f1a1ddc40285550b2216344cb8a7114de29945368c4708461b6c0948d130c22184c64d8a6a9a6f2cac3fa8a789a6b217c4328b429a6332c44118a6714d2140c6988c471a67007401085349a63140c09985310afe29da697caf916562ca442f8cb10f6220142bf8a6f0fee2b9a696c393059934ae42e883c9a5321944024d278f2e20f2692c29b0fc5348e4bf88b992ca22e268ecd1d1301348643488089a3f21fc617490d92ca2432674c57d19d123be48388ee9a3b2e1c35c4d1b8e720cba68cc087022d345e04083289a2b217c3c6883c9a2714ec35c8d11970e2492687c4430022004c686c3f11a170a943f14d09999e20aa683c35d0589341637686ce9a0715e43fd4cc5998a1fea680c4190a7533fe3808c4899fb1d7c038806f10e21bfc3ed4cfb8a06152a67cc365105933de05582db19820dac67accc70559145600780130a2922b6456805096b71bac356497992f22d6c3fd4cf390060f72678c75f196533be37487fa99db30d4332489582d6216c33288950ff533ae4318c709283250c4a04ce98a062d8a673c011022a)) (q (ReplayFast.packedGroup 6 0x2ec2a64e1d835e06b45af4e1b8b0214b270cc5d71c2f13b43304e158d621ab412581a29c271d7c3e84e1199220a620dec0bb058d06060f181e1030206f2706c7551c1a2eac40f4e0f836232aa706c76b0d122084124823f0d661cf43a0840509be322a705c9410cc13826479892f1c0f32741864e058d121d5440f88210d5a12f4701c1370c1138060e98dff8026060c5c64dfd9bfa2b942ac8ad09bfb155c2af8aca9bf72efc4154df988462b626fbcc3f1aca37d644d89849be71bfc59f4df18dfe29d26f7c4231a2537b637f86ae9bd70c044064de986ea0ab26f3c4e308813796283840507ed378e3758b3c9bc31a1c356437989aa0a621bbc37906ee22926efc7df058d377637988069bb716546ecc2fd10112db607f8b6c9baf16546e84dd58df220126e6cdcd0c0a180c5b48be11041374e58a8af90c262c22505ca0b001a002400588f89ba30c0440448c3918604026e7c2fd100d373640f882306a62da26e5c29d03a93726535861314d1230e4618b5c9b8f371c17782e71481371e52382eb14c52c4e5898dc7160e188c57b4dc78c2a186457a4b1396422c143098b129b8b084c39f4dc3963a17645874dc18c9a193c0064dbf89ae138423e4dbd9aa20fc42a74d61844235826ddc7e5128536e605585408e8f2a3c3a38a8a9b6f054c08c4db5829a05da6d9c76f009e10343594db184d609bc0ca4daf839a1b526cfc2210ea21cf26c6c7510e75362e03084dd1b0f1d0c4c982229aa7015c02d86529aa300cc017854e99eb055c0654cad82d6199a642c4e1089127de64289f6991b0d941ba8a7e990b20bc4f98d5293f3054c08b49f79532317c53e49f386ea20ba4f7c65109ca195c02e81570f5a1b142a7465580ba1962328c65500be19424f5c05b00ae19624f4c7b90f861cea4f3c5070d2a1f8a4f1c157018d278666382ae939327244f085730af228ca4f0cad10aee28aa4e4cb1d147615d456d4477880e11da4e0c9c91381277e0ab80cc80d71a44366403d80d600f24edc9db14860b6c51049db85da0b6451249d7962a176458449d5946202ac54349c993922bdc2b48a3293a7004c0c8849b0e85274634a86970029273e4ce860d0a59267629981350a59010e02185ef1339272e06082c6939315842bb8a2e938f25742b08986938b23e42ec895c93870fa420089aa93832c745808563147526d65368a690ac229da4d9c04b022d26b601980310da926ae39d89930ee926a6359898f830a263a4d2ca2305fa297a4d0ca8b05fa28d24cec5bb0be6264c027499b8b221be440549998b22265e382880a93271cec1208742932305ac17683b6931f08f40d1498d90f632324c4c84b195900564dc8014930f26a44e4497b934a271a4b9c99d138925b64cc898692cb27044bd495d935a25ca4a1c9bd12d924de4e18964926326d44ae492d9342250a495c997126d249e4c88930922b26cc4964913936224aa483c993124d23ee4cd891491f326ac4894063931e241a016c98d11f5006e00d802c804726240114017802e23e201fc01f190900f600d803e8077006c01d4025803600f200cc065004a0062006c00d00c5002e005806280130024031401593de00524e4c9df0029271e4ed8014938b275400a498793a200524bdc9f7002925ce4f1801492db27cc00a496593f200524aec9eb0029250e4eb8014926f273c00a493193920052496c9e9002924ae4f38014924f272c00a491593a60052489c9e10029241e4e3801491f7271400a405980b2005202bc057002900ce0198014806300c400a402d805a0052011c023002923e64c3801480b7016c00a402f805e0052020c8fb008122d647d88b480a324dc028400192ba0002450c95d114123564b688d480f3259403c48f192e624b2464c97311e1231e4bd892a8247241c09148c5920e23e245fc907117d13464a184d09167250c49848af9286249a268c91509a1229e48984d0828b231c0a2489191920512091c8c5024501e6459807880a322bc0284041914e0102000c89100012e9e34b8ba699c71a446714cc38d22330a5c2c02917092f8e0198be29297021c4a54ce78a26339a644c033191131fe43c8c7e992b1a246cf496f85ca25ba647c3031b15321e3778cf498171c1c6054ba9853a35425d2c693191d2e8e0198ba884fb019c13e427b8d1e2e8a058c06704f5009e01380b0837700a40dd41b9805206e20dec029037910ae015842a89df1a4c5d2403780d213ba00cc019006d321611e8d868f8b21d46c6407180e21f12628c03318a114060108c8689ff008464244fd805e3252224c033089111060198440888b00cc22244478066111a221c0330885104e0108412807f00b401f44fb80e2140214cc07109f50a4e03884fe813b01c427e401d803a027204fc01d013d01be0378292852301bc148429780de0a5a0bac06f053101b6036817482f701b40bd403b805a00ea0bec06d02f900f6016803c82ef01b40bb4b9f80662e7a062c02f0189031e01780c6819700bc06540c9805e03220ecc03103b1074e01881d2819b00bc066440f8042103a14ac06f052906a600f81a882f301b40bc41d78062075a0edc03103b5075601881d4882b008420a44118042104220bc021082d069e00f81a6834b007c0d241a3803e068a6b6c06d1ad934ee2588d3a86b300841ac4dad8e0e202a6d5c5691981) (q (ReplayFast.packedGroup 6 0x31a7d6c7b50d0126c637b8c42803f165c40240078c8e1532002c4430aa5000e0018007000a007c4d84fab9ea2250a7d4c0c30599319e0508c669f4f188c29e4fa582c622927d1c0a106ba0b1a7d0c58d10ce20227cfc623105d3e7642f88409f37184c29e4f9990d2201a7cac875100d3c0637d8f009ea717244dec4e50e7526e63ce86491089008642287b91081007e010801f1ea626f47ca89b90ebe355a7cbc26d03a93e560018005000e3cae79589649f2721b41c4883e84a7096412983b09d131a247444f918fce250a7c7ccc70a7d3e361ae8c089f1721946174f898dfe20127c3c871185d3e16474897f18c13e0e11883b09cef160473b4f818dee1b3a7bfc85d06b53df610f832e9ef709c41d24f79843e0e541974f77844a0cb27bac2d106d202bc1564c1d983a0eca7b9c6fb10153dc645e89029edf1e1c00a4f6d8e1a0c127b5c809100a1c1c1824f6981ae23941574f6783623d962118d909ec721fc385880c9ec3074c36a4f5f8efa22a27aec75f00293d6e133822486f70dec05382ac9eb317c47abc5050a693d5647782ae9ea7001400180071ea31fac4954f4f878619fa71ec3631c793d36430883c9e970c641114f498c6a21027a3c87b10453d1610f873c9e8705640a9832a9e8318fc5c74f3f9132240a79ec6cd0da21e440e94f3b8b123ce618188089e6f157467b4f3581ea03c40a48178936326c43fa892a9e6721c400a4f3188f63adc23f491d923a1992797c35d107e1ddc6894f2d870621a44204f2b8fe224aa794c1510ba13c9e3f789649e4b1f840bc81471e3a172a791c70b00293c8626e85ce9e3f1fdc4954f1d829a05e278dc7590eae013a78cc53f1a221af21d5c1b10156108c371803517f2249449488d1117e23bc0f080d907560ac2214c3ef09aa1122213c42708522d7a634c821103e1abc09b8c689e2f0d341a78bab009e12fc40f4f159a6217c4411881f069a0d3c25f804e9e2704342e74f1189f211f2787c3e708913c363f88b469e170ca411f832e9dcf17ec40f8823049a3b9c02784bb0cf61a141e68f09829a01b2773c12f02663b9a783c393064d2836506800b00122572782c14f01893c0e1568259055d106e20d853e9e03072417d82009ce321fc7384c158a6214cc09b8c148d4f1a9c35484c29b0f1f7c6c34eff880e3b1a77ec5fb0cf53bee005800d005d3be62a784e118a13bde2bc856716013bd62c68bca9de710345ad46278c4e20aa778c07b00393bbe14687d69ddb21dc4114eeb9102375a774c0d9117e24a2773c8730bf614dc342867f09ae12dc402846901393b9612683549163116c1f384108c5b22c43164ee38c02208a770c94918b13b7e2fc84109c9322042cb8e488c7318f431c8e3a981f1da46074e8d8d0e3a3276ecdf5105d0bae17582e315893b6e2c585e70a0a399276cc6f310153a061768e8087c715d41f1425b84ae096c0f04ed785da05ac1da4ed5835a1aea769c3e91da312c42084ecf9d1e14d273dc3651cf53b3643c8a749cf31bbc73c4ecb883614ea764c40b1d8f140c2be852c9d8b16042984ec38a0a17c42984ec18b3a265a75fc4b10b9d347635786b30e0a103a627c5030a0a2c4a3c0c781084234746274ebd881614ca75dc6ed164d32a605d858919512d8e2c28b62918f231c49d4eb986ca20ba75bc4d505253ad62c88e649d6321d47584eb39a8a3a3c64d4eb190e22b0a749ce930b913abe3a686ac9d5b1acc755c98f0e813aa62898ea7853e1f8a752c6eb0d0e1d7c3574e9b8bb63a6a751c3651d430ccc6b24e9f853a3a7634b87e29d3703ec2d84e9991e216da74bc03508a13a5674785ce9d27054c2e744a98cd212a43324e9183a21b52747c12700fa007222ac1270a690f8e01a845307c61152746c6ef18713a2e3aa88249d131d543594e87970e1afa742c50b1c3d107e275841f08a53a0e0a686589d030d9473e46e58dae1b9437086e914de29c473c8a649cff12bc14c4e7d867239ee0b583b293ff27fc004800d001624aa6cac70b14e917862f08d949cf31a1c6244e778a0614ca73ac00b120d39ce00589429cdb2a4c7368a3a9ce31bfc5e84e6f8ef22cc2736c6110c3238845804e6b8afe16545174e698fbe1b3a733c40b0d693996205852c9a7b17c440f88230a0a34f46974e63904620843b58b749cc305ac5114e5f8362297a72ec6f51871396e3858b3e9cb31a243574e578316088a5f7c8e712fa0ab441780a117dd391e7238b6918f139562ce8e489ca72b241af8a969ca316246ec4e4f8b0e10dc2a74e4d839e10fc71d4e4b8b0a3752724c7051009391e2fb8c7a9c2f0c0470b4e458b3a3752721c58508fd390637f88069c7f1a5c10b873c9c7b0ccc0b183b29c77003400480309c731c9c25287289c6f1d3459f4e358d121d643594e2f8d0e1bac3574d3d86a62f845cc84bf0b9e38bc29a4d2f9046207c69785ca9a672da44104d318be2208c40f824d0a0a34cc6988d3d0eaa1da402781290266173c29a8e3389ba34ea718ce27061d34f62f88823103e09342828d331a6234f4099804f1732173c717c07d13f134f612685050be234cc29885350b2212fc208804f07d234f2716c8211c5709240d14e298ebe29d2713c8c51309385e2c488088bbf177c70b4e25957a1bb455f442b8c2202845d743e387c610aa711c57f1009388628185811c3f) (ReplayFast.packedGroup 6 0x3bcc41e508994c6297c5118a61210f0b6c1af8e7ca10b228c0048e62a10709a43a1508195d21fdc53845e18dba295a2eec5e115ca1774583507f90ca2cfa83ec21b064d41ee0e282c482f705e40bd812d007203c283cc13306b541de17d832f0316075283ac1571c3941ce1cc906ca0e31934837c79d107941b63cf883ea0d709c43d450219146002c006800912c9404e23d847d096e1052779c155173d38761378dbd914636f21d5c5670755272e16d9012912b15dc44a47a785aa2df23d2c29f1395182e4518127009d181e3d280610f4d109e303804b0c150eae16c83aa805700ac213402980523872508c6df14213a064298e809cf7214c73d4e7d90b239f24e1c3eb1385274e3ef89d2912b0bc444a47618ec23bca751c8531d45177e2b585de883f157c20f4d8b89ca362a64cc7dd1931338e2838ce29fc71e447f14daf8d2636ba7fac6971fe93f263cb8fc89e0f0a6c7834de58d16379272bc2671cad400e26d90209faf1a8480148f9832223e20c2c1851fad3c160408f04a0d3228c0058009001a2452833c8a30016002400689729f5f02047d7506591460024006800b1359418e42f8b3c9867228c6194dbd801636f2830c2fd1d81417e1a58822a0bb102c29a505b86ea0aaa82cc08d18ed415e15087e2993f058c64f505590ea207a7e3cc351f8d414e28187e287e70fcc24d5051970e1af2827c55f18894136007801ca097351403d8baea093101470a504786d63c5a822c18d03a5410e0e99041831a1f8a5f5c1ab17d540fe7aa894ea07b21a4402503b90fe37aa81cc8691bad40de2c98530a06b088439e4bd78a162f5a819c1c1058940c617787faa05f0e0c41f502d9bae00721dbc011003908ce1198239076d40ae25684ab0cd540a630a882aa04f142c6925025929e23bc60d502390a6185462f502187da110a80fc74f103d407649d8668a037188c62249c3880a270a80cc7ad0e79372e1638dcb0595405e3768806a02b14443f1462b815218ac29e4b7f8a262dfa809c36b16f9404624c85c896a71bc45a9500f8fd627fa806c3f1088511261f8844899fb08cc1d84a1f90c2208a50dc1ab03fd228e4518a1a942f045419642f58fbe0bd41634a118aca37ba451ca171146284467e8a1ea0170cc41534ced82d633b2804c3eb0829401e08a85cea00b0fac208500387d63d72800c7f513fd3ffe6c281d29ffb021404187e29ff71fc44ff4ff981ea03cc03d80cc9e1f11f4787847e8373014446681b89fef1c3417d88069da32d647684f9785923e5c1634ff584421d027f9c2a1054625b27f8c8b313053fbe2b38dee9fdb140c2bf852c9fd7130409b804e9fd33f9c30081f7188e230e1a68820827f16dc2d6813f023e230a7f3c823103e0d3c6234fe589f2162c33d4fe38dee3f860e386ce9fbf193c7eec38d10813f6e4318fcd8f460e2c41f4f9190d23032500ca0100160024006896c9e971a2c346896c9e6733a45e4815701893c8643c828f0fb53c6e4248857159127ee2828f211935249e4fd800b001a00244934f1785a20aaa2f1c1690bc61992214c47f085211ea78ac13300393bee5bd8afa8007000c78a4ee780063c5a31cc0030c71398e0018efa981f000c6074e4d80063c6a699c0031a6537360018dcc98d3000c6344c1580063052723c0031dcd34be0018d2e9c77000c7314e0d8006391a63cc00318f1381e0018e4c9b7b000c71d4d3d800634f26d9c0031b65367e0018e0c9b1b000c6cf4d618006358202cc00300b127ae00189ea9aa3000c6c640438006010a02bc00300ad00be001802e80b7000c02d4031800600c26a7c0031aa100ce0018032935b000c4d64c99800636f25d5c00317551dbe001876e83ef000c0fb475180061d4264bc003192d311e0018c4698ff000c64c4c7d800631f24c6c00313192f860018be0975b000c63f4b7580062dd25bbc00317592dce0018b76809f000c0274b7180062dc25b4c00316d11f260018b7280c704dc095832a802f381c48987c9002e16447c840179a9e005c41180631e66250a031ce070fce244a00bcd4f1c0e005c0318f4b00293d7625f84109e971f843b28d35082214d23e4c003002e018c7e68003002e1f846a7852d097e381c20885310066006c09988230f9211f43e180148f93005c3e480149c0f3d7400b4d538c4620aa6a7c003002e018c40b881d192e005200bc017002924ae258849a91f308fc7a54023848a0a5200bc0170046207a016c129022d005e0018063002e325c011c8711f55005e001805b0c0617c424d88f900c62eac2e98fd912ba32644b987e10fbe015c0178033004600b400b8331069a08fc47d8741126224ac49b865710a618541b28553130e30fc4be88c911e2381a495c00300b6180c2f8806317560d34152892b1036174c7ec895d193225cc3f0802f0066354c02385531aa22fdc5db89430c221554493829905ce225436b8d4e9aa7000c6a98f9d056a1fac3fa89431c82244a7ecc5fb17753f5e11e82229fab25ec7e9c7f312253f4609683da9f9f04c40bb4fcd988e00527e5c7e912f53f2634786d49f8f18643304fc590c2207a7e1c7e912853f0638080149f7f102423c4fbd85ea0df46d44fbb85ea0b2a06ac0ab01a93ee6385801e9f6f165c6ea4fb58e1a203277ac8811de93d16347879b1e893ece3cb883e9f63217c41f4faf829e)))) (q (q (ReplayFast.packedGroup 6 0x3ea28c0c341076545de11a9176a2ff0c241644b538d0e2d4a8bec43d0da945ee1be8328a2f3098c3eb517782b2139413891758012003449b423589ca0564138800a83c708d413c81e2a2e703042878552a2e31f643e882470521454e32780c3073601745d486cb22a6154c2878056a2df1e344368842a2db10f421f8009006545ae00680090016261a8b4c00922cf002c00a516583a2381c2a95163840608041218294a2c31e74422515f809e1034296515d8d261a4401746fd8dfa1b4a8adc4d5088145662c790dd0a61455e0e88399058945563d087a32109454e6e0850d0aa545463c582850fa930de61b86669adb06340c381fe80df130443a806f07b60f5c0988301009e090419583271ada051c15185eb023101be2608247009e04ac031832904be0a84037874f04490f6617f83d707b20a24098804e9ebf1dfc7af514f871a20fa8a6c7791421452e6ac883f0f2642128a4c1c90591451e030805f009e046424b9145052e1db412751458f9a1f0c12751439a8a3fb409984bf009d44fe89f85caa283141464d913f8b920434248804e99ef18542b18cf6a27b0bf417d803aa27715fc67d4d9b869a366a50fc5fb143d44ce388859105f6202a784c6851e1219ea86ccc0f0d4a04cc29b4edd8b221c2c6944d09847e089a4eec399216d132e0ce86b086ef140c28291271602142428389870fc21f744148edd06ba0d941ba8ab7150a3bd417b82c5162606ac0c581830382073c5268afb06ee132c4d38afd0e7a1ddc86c882a934f1de46848caa89971b5c36e86af15f10dde28185090a0e261c76e8375150a0d743f08365156e449c58082f7058a073c57d81ab0a0a20a477a8b1315ee2bd450489dd134e1d148998afd0ef220ac4bf897d129223c44a88c271d361c9439384cb090608241bb51338a063b741b28ab7224e2c048998b03227321d46e6513386ea2a141b28ab715fe39c481b5111861a081c39e4edd8a0644d42819133156e20a4282912716023b742c68e6b15ee2c4c417898511363a8c5344edd9dba140c8938b012272202276ec50314d20b3c2819133156e20a4282912716020ccc89c91110b1a39ac57b8b131dba39ea89cc87115fd444628191271602201488886ff226f1fd457c51338a0644cc89ad131160544ce28191329bcf1b3c6f386d0a26731fc57f51318fe229a210ec21d001544be2fd8fc4a25b062c11380611b621b5436786ef088144ae3d1883ea253073c0e0871aa24f140c3f58a68a24b1844270882b0daa1de457d512386920d1c02751218fba1acc206851f223f209488ec34f22370d3402751199046207c1a78c0e98971f7462551178906229288ac85f221e325c889c34d175544462818afea21f217c7f34fe990ee3fa27c1c37d05891e0e41684cf0f0533f611c8cfc846b08d47c1510d8232013c0a8834d2217085419350378fda1fc45374feb812e40da451c8a31fd53fa64518fe89fcf228c7f340039146000a773c8a31dcd18e645186389cc7228c7314c0f9146303a726c8a31c9934ce4518d329b9b228c6e64c69914631a260ac8a31829391e4518e469a5f228c6974e3b914638ea698c8a31a6138364518e0c98f3228c63c4e079146381a69ec8a31a7936ce4518db29b3f228c6cf4d8d914636326b0c8a31ac135464518d508017228c005400991460022006c8a3001937064518dc09757228c5d5476f91461dba0fbc8a303ed1d4645187509a6b228c69a4c979146325a623c8a3188d31fe4518c7e98fb228c63e498d91462632644c8a319112f864518be0975b228c5d64b7591462dd25d1c8a317452dde4518b768077228c01d4025914600925cfc8a3173d013e451804e96e3228c5b84b6991462da23e4c8a30f9144264518dbd0012003400580330da5332617c8cc8a20f1d3c39f5105914617cc2f7804ea207184c62251018492069a87fc2f9037943f6345868d128539ce451800d1ce5350645186490c96350287cc8a321f2193c3268008a1f7184442050f99146193c326800b1b82250a87bc83f1c3a0b3287ac8a317561dca879cb4106d62b0a878c36b055943be33f868309720272876c7df0fba2e443458906a1d7228c5b4873c9f5b1ecc7d64e759146003473a4ef391460b243688ef30d9d43a626f850b0ba22f5c2e4812b2119439e59e88551635439603d80c49b3b05646ce50e3884213ac22950e18fbe1b4403590df84de074a86ec8a30bf217f402750db9062436666786baa1af17bc2e750d586d620c2869c7410e7609ac11150d19146002c004800d11f5433639d90cd0e7d433e45187871aa21cfc41f90cd8d2e432e1348222a193228c43a8e0ca18f228c3af8d6318d143167da8a74a187228c2058e650d5a1ac44ce84c10496013a860c1b10dc61af27dac2ff10fe3ed2688cd110a8142fe26d83ed093542f60098495044942ee06082cca17306746d850b78f462112846c14f211942c60ac90b0a16b1bac36750b38dde1b3a858c1510b9542be219854aa15b1de453950ab90be29d2854cd1514e9429e1cd839913fd42963c9883c85030a043eb50a391461f4c3e8828d09ee07dc5f08826a14302fc02b509f89a639fa159c3750565427604e867aa137160c2a5509984920c9a84bc2f7058942563ca8a74a12712cc24e509185a23292847c5d10b9204ac08b508d8102045a845c8a31082) (q (ReplayFast.packedGroup 6 0x47348f287fd1079410682086d4a39b1a343f1829d107a21b41ce41d98026473434686a903b2122468e840f24531c048f95227a43e2bb2912c0f101e604b404f52238fee29da90fc7f714e9479659f87e51679089e285854a83b34734354868d13be018402f8013001e07641d383a3053a487c8f28d1d0096013408b85cd0c2218cc272873b044e06540d590550dfe1b5c59f91fb23f947968f291f2a4432f84412521f853a1aa434680610026256c37781cf081e06540268226a3cb017c4ef806103b20e9c14e83a3239a1aa43468013001e0d7436b87010dd62eb4207804b009a045c2e686110c8618cc272855b1aa247741138849105e06544bf81ab1246482c4d38ad7188a2bf2840c855164107668e686a90d1a277c030805f0026003c36b864923c2172408b87e10a16012c0248129024a209468e840f08da116c23486ef0e121c0433e84e721ce1ddc3ce8227032a06ac0ec83890ab62cf490e8967170e1aec84051cd93be018402f8013001e10541ac8413009611b408b91e1074e0e8c8e6870b179621d48f251cd93be004c8e691f2a42f20941df881ea3c319242e651cd86b2018402f91cd07462eb48f049df8542277c2828b9113be27ec90ac317104a3c6a8f8d1f124231f9490a520d878a0f043eb4849909248345a148499092213c58f51f196521fb45a14f1ba06e34da737ce6f16712f6e59287791645277e4ef801317b61c2c37f841297b7277c150801306ba1b5c908868d0e021aa438186eb081e12c47fa92171e36184432186330ab647c45d68825103e0c544238195035647745ed920b243a269c59c521d9b8e1fea8f8d1dd241647b45a18add1606453459d51ed8fca1fbc57751dd968a47463f48af29e37277c908921700261c0420784b11fea1bac38186a90d1a0a84030835d0dae47748f685cd23a20c8c3bb819503b20df40d5921d1e362e1c8f8920aa43b2d143f28b46a42f1c04324879323da4742908c9df00261b5c20a83590826013425b8ff50dea1c3c90c87dd239a485c0d484e500c2484430882a1062a06540d581d906fa0a443eb884724262d2459c89a71661485e8ee91e1a3c2485a78dc9811e36486e5a187eb14f13c6e78d882ca39b19243c991cca433173c18b9210a42f2d0c90ac7e71655484e5a287e716594846412920fa3c234da906c84b1639482e59887e915d148265a292078fd629ea4efc2a113be14145c889df13f60c5c4129205967e480e3f68b26a3df2d1c5818619163d478e58b861915f5451e5a08aff0c322c6a86dc6930fc5277e8f191470026003c36b90db0e0a1bb4383840f23de00f402584b10c22190c3198ff513be1f1440f8f1d013e1ff43ff80f523be48028f8ccab0d7e2b5c2118afc93bf18443828707007a1bb400786d723e2277c2aa920195fe2d045978b371bf247fe3bc8d12a3fb2d0459789a7166d47c659f91fb23be0d7457f8b41105e25fc491853b1bf337e459751e783b2065286dd1e3228e0a84009835d0dae10541ac8413009a12dc7fa845b0df21c448f8861123ce1f748f08b3f104a207c0d48315108e06540d58b41165e2cdc3bc90daa3f72d044258b1a93bf018402f91fb074a277c180809f01e147ee1be88851bb147e65a0884d1585478e15091e30d1a47648f951f78fe247d63fb8af0a3e72bb43f48b3ca3e33fd430384e6a3df47b4354868d228e0a84009840f23a212c47fa85cd0c0e0c8c3638194a3db1a341508d6ea3d72c0430c8b1ca3d3209440f834b110d479e2e78317104a47968f08b3ea3c72c9c3f38b3ca28f0a840308013072619248e591470d1a1c1435486ed0e0e1f8c0ec8505032a103c19184b10b99451e32491dd23960e0c150800f239e27ec2828323062e04342e487e30912137c0c49005107a1c448a351e18fda1fbc57351dfa3be4784516856315c947862ab855d1465477e57b8ae10ade28ba8eed1db0912447a8edc5cd062e20928ecc5050fc5475e53a91d58fe22cfa8e9cb430fd22bc28e8c6a90d1a0a84009840f096212dc2e684e7064611143648194a1cf439c59f51cf9a9229d28e6c5c90a0a105420984b708b6139a8e5cb3d23931fac53a51c788ce12dc20751c5970a0aaa8e1c7f712f5354602784911aa147060aa814f065d404607a8dad00793b8e288901086e30dc41b98b5c931b21ec771898ca37f1f74343854f0a9a138480651bd82c219940a180d8835f06bc3bd86baa2eb002c8ba51bb896e12f434251b98a0a27ec69d85cea36f17c42828e3b103e1d546078129026627ec2e78d3b0a6946d63eb87d104be08ec38182909e373c6c562884d168946ce30985610a7546c62c591a2a35f1e5c42251ad8d0e1bc43674b6d81f62db237ec4370df946ae13681d2a35318ec68a51a781660c228d2c29f053a005a8d1c6870dde430a8d0c15305360cbc6ce823f0449460e327864d234207448c187df053a461c36a518383a20b348c185491b5d468614f800903a242ea8cfc7f5122546760048014a3370a7402b51998dd2340a8cbc7951f6142be2be90aea32b0714166519387320e6c00651918a66267400e518f8176388417c918d9b820714165518b8ce2462a05bc2f9016d462e336852ca31318fc7a640b7873602dc1654f818f1a3e028c3c43d006545560619154a30b003400a51839f520b3485d915522ba45f40174fa98736) (ReplayFast.packedGroup 6 0x12c42048403200e476c018802f0c2220e41d282c90ffe485a6ddcdbb12c94a9e19087e2a54b333c5de52a396fe4a0c2e4529380c209a4131924d1a76401c2e78059062e04342019292a543002426e9006a42f1a748138efb200e250c02d914d0dd64a02803c513200d453649b8987126224b48a68914856b0ad490b923292232ce456d8b3114b22c0451d8779084600d4488529fa5161fc43f78a66a53b154c2a585891e0948ce91983baa53713ec27352818f56419278fcf1f12f549be9378af29e9f0f147a74efb89620fa42074ea7950a3bec52642b5a5220eec34e81a9056a0e7c1d18061249a34ec94088250b9e04a47538116a5330c3c5565281a5220ad41d181a9249a0e7c1dd869d250210147538058a52f02641ab9293849e013a940c3bb252e486a937cadf0ab22c12853cb4516722b6c5808b31177a108c6678cae856b4a441dd869d03520d7494084050a0a46e407b923124de20e43248635236e1f8c043811700b225cc4b2801b005e23ec4ae8125073a0ce442c82b5061e429c07688c9124e23fc6b2528187764a0441c881f25264a5e37f9295967e1fbc5765293a5020eec34e92910c9234ec41c881f03524a4c3f185cf010e0a941cc90210fca3502949c5110a263f0e7e1897aa523017c69d91cca51f0ccc187528b95e21fdc53c528183524a0494585110a26493402b839ca517172c2e481511a764a26030839ca5030eec354869d03520e6c93787e10a22144c018801b005e4a0c16485cd2462045c0258125081e3474236870901de0c22937c7e30b9617240439282877706a41dd850524ae4a048dc8115062e0c8441292830b924a241bf838324de4a2c946d28f13d549be321926ea5130eec2829281035246e408a92830b920c5c412832124ae4a2494683a500b24a3e1f587e2a51b0e54932926ea5130e3c1c99289251718cc937c00d24dd4a2628291f10fc60fac4f592878afe353a942d2111ce54a0e69d83e900b54a061dd92571e3620948dc881f246204a41df8ec3022e11b40088b93082142b68568a70a4ff3b844bf527d90fe2f2a93dc643001a00246a7527988b649d292ad2551d7149de69d85c8a4eb0f9c220527396761de45995271801a0024937d0210fda244a934cac310b22c6a924d1e514e92d4623484b705310eee0d483590776483c8ed881f10722d44439924896a30eec1ac920f16a206a4934926f06962092937d1db103e20e48e688870c664852934c3bb06b2483c8ed881f107206a443b9249a4d21444924526d834a093a935c7791bdd49a61ac841308da49a4285851313d549a62e78115249f353c4f54f618df63d8290cc56b15ed4856006919c96a30eec1ac81a9249a48621e1c3c315260b4456243c385ae2d421ddc359239a277c0d49215241e493c1d383a3078626cc93185c909ca0eec82a91f2a4cf2d0459e884f16350eee43c92510776209a927c359239a49944d9924f0b990f0e4ef83590b9e17343f085110a16144c209802f13d600c423683c30591499632485c924c71444289805a9367003400489b308290ef61de8684a4a321e43eb521586b206a492685cf241e017490a92510df2252c930c02d1049494602e8359035249342e7920f0b92493c90a846d04c609c403089df03b249448f9525f8fe61fa459452518fae21dc32c854f211a04a4412524f9072207a1e1c3c5078548c603e9230a49b1444289805887870f0c34252158826105c00889b293bf11a425b841683b3116c1f38412835307640d492570016277c926924f2429493634686a9249948564ef81a9242a46e291dcb2d0fea29ea4efc1d90352495c005826904e230cc282801324761a34354840b0e7a06549288d3b053a46e42e4855513be04a4308882524b236bc90d86ff0e0e16542bf8a7524bb2cbc52b8ad9152228e47b38afea4b71fc453b52598a8a110292bc15902a2326a928c505001e494292acdf51d01494e3f387eb14dd49462989231237148ee91d924f8d2e48fa91dc05d03521414009800f2372045c918804b245610420d4c1d9002648ec0d4868d0d52491c926800b022605642e68d3b09220884207873d0dde1c043d6524d854209b4925c21b0329491e1ca8397001506a691d81d9002610541ac8413009a06a492351f9a3f22cfa0d4c1590016086c61982a1241e492c0ca81a90e1e473a925c7dd2493209418b85cea48f476c9075245a3f62cfa91eca5316462c945458bbd199e383a91dc1d9247648f43829228a48725fc61087fb167949063fb8aeea47f09c4134873ca47b076491d8469002610541ac91cd0096003c08b85cd247a173c2858659241e209440f887b172548f600781170b9a002c131827110721f5c8e7523b8026104c207868d0d52012c25889df93be47360ac81510b99277e007800b1866045c13485cf0fc206520ecc9df03b24734236805f0a0a003c4fd85312463049c08b51cd80be277c03091cd07460764918840d244248ca91cc6ff23ad48ce91991d6a46f1fc453a5235969a2b6c580855f163948ce37f921ba43642063f887e514ed21264248b4521022d1a918c05f13be0764009800f0822012c08b89faa45f29b44258a7aa45b2d1c59d89a7166547360ec850513be018402f800f0c9217244fd848909be045c0938129104a4734915c46d0a6147963fa8b26a39b141400984110a62))) (q (ReplayFast.packedGroup 6 0x48cc95781d925621a743548d1d0a0a1f8c95ac2a325670a8400a525f8a0a44ec92f854ea4f70e541c1829724f54ac60d484bd13be1052957c6ff0e1610423e7c26904c6093a3dec5110ba20c8c18b824f0f9e1ef27bbc38f05363dda956c5d10256183a793c3eb07d214443a0923f16b20c8c2e881591e4d4aae1ca864900194a9e95385d0a2ef08643a04b49969245da3ded145049e2e843de928789ce0032942c395072e0034324879309cd49ee18987e2a4e32bf430c8b18a4bf190c84242bf82b20afa92bc7e305460a846a752518542069266dc7df0d2e336a42ac855163e2d0c42d8ac6a4532c0c53c8a950f4e28f242ac855158a216458e485590aa215c55d4f65a47e086439e8741092e1eb275fc1552109362e5ba834d1c750eee914850086270c7c189824e83b306a425e81d90d3a1aa41dd923f1b163afc9194a27954629f45228ab114c22a6c5538a9f144e06c430c855f1ec9362e00982b51b16056400652338352474c8bc4849908e212463e92169d7f1bfc75f8d1ca39b1a744ad86f116f21e5c93c90450da90ad628882b49f97002c7e58e72856b004424c82b4877707648e6840524460eea915c87518f9488e37f9226a42f2d0458d921190a62b0a1e4caf3077b1fdc53d43bb877607648e68013077a05640d486a9097a484490d8b750bd6196403083a3045631f45f083c9049d48460ec91cd080a0ef40ac81a90d52190c318800d16a209a4131921b16ea093c40d8ba123e526ce4d98b40a3db17b402743bb83b247340098011077a06a42dc869d07750ef60d491cd002214441de51db95d62bcc5de8ae8a39b07640d491cd0be248e48e9c5f1243547360ec86a90d3a06a425e85011a3a48a28bcd0cb22ef488c57750cb8fd61fa45335009832a01627f5cffb20413f064318c7c9edf47b48e94f2789ca0032791c15502a2015c14f808a9d7f17c48eb433b86760ce45314cdb8116015a616c01100260a925d0c27122f107660d481d913bf17c478d4945928a2c7c4298ac6928b21344258aba926f17c48f843bd87d20ad21d3c29d053e016a15ac2b50ba10afe02f81511a7617420ecc1a9097a0d640ec89df09fe402420b80110a2211b415a920f0bd617440ac83bd126e0afc32c806107462f341d342bf8a9e1f8c15f84fd073e21d470b4937877a05645ba8511126e00341d184e523e60a34928493782b217ac030827104c6196449b894493672b0c4288b3c928b497c5764937a4a20e7c6b782bf0a9d0ef6288801300220eee32491931a150ad60958151022d06a60d482b5077626cc34e923f126e0ef4202850524ae30b45d092a100b6251437f86ed0f5a3afc39e4c2d8a0a2e8441d873d063e1f8a5d0c50519360c8462b49379d160d341a78315009e12c43a043bd856a26cc34e923f077606a41de8159254224dc38283ff1f8524de1de815907760ad44d9869d247e30b40d48efb174213940068cdb12890ef615a89b3077606a47718b7f077a24da616c9b30d3a0eec15a8c2d10762e8439e85c31d7f0c7c62b4c2d87760ad40d48ee316fe3c9c4bd49b3877630b428289b3104a0d341a783171d7e013a4d9cf23185a495c1dd8f6f13664a8415a81a90dae3f041fe89130fda25927e0d25725421844282835d1da62e842e7877709ca45dc191800d0e8224b44a2868f20d220cc4bf894918b24a1c8b54f23985a495c1dd8f6f13664a8415a81a9107220ec5ac8ba11da6207c9088f22936730b428283bb056a06a41388269247e26cc5d087df022a1244769832d08da14c404c804f069a486c38592049edf30b492b83bb056a06a47718b7f19360164489805b062e20946ddc7ed204130b61dd82b503520d648e69007126e26cc5d0883b09ca0034209805b1f861c2c37c87ac97431cec39f87dd0646173a4d9c27116b2016249bc5c90b9a1f74191874087770ad40d483bb0d3a48fc4d9840524ae103449b8feb077626cc20281a924ae0ad434e923f126e362c0048ffb12c925160048dba926f141491f835d1936172461680f7022e125c47d80490252432c412873d12ca1ddc7b7893713fe2514464897d1742250c66dc6ff19b53dbe6168f6e93670ad41dd869d247e06a48ed81591b1600340048fc113653fae40f92211fd5476e15a83bb0d3a48fc0d48ee313661c047688015185b144c61680089da3054402b85130b9526ce77d91db081d0ef67e08efa87770ad40d489b324ae0eec7688825103e0ef41df8feb90720e8a768c3bb03520ad44d992570a0a0ef47f58011001227ec272923124563b427f5c3bb03520ad44d992571fd60e9c1d18505242e11b41fe927b00b627ac77a9284a42f3b4c2e781170096012480290d29fd70eec0d482b51366495c2828b6724e13c8e79189429da33b4490b8410877b14142e485cb1da648c491543bb83520ad44d992570a0a0184138826904c60eec5ac8ed109220164236845b08d23fac298923100f6026464d8bb7009e48cc32c92a90e22069412783bd1e1221cc94b43bd91020ef2954d25325272ca43fa8a76a5231f9c537523384c609a41c58839103e4a5c0d28711243526ce1ac91cd077626cc93185c91b1613948049217809a43324d9c359136600342e784150fba476e02690d2877709c46e290cc856b06a41dd86a925220ad49499233103e209418b834d069e0c4c1a591b9009e) (q (ReplayFast.packedGroup 6 0x6a41fc86d71fea4c7c65887030f7200f40e586110b8a3c74197821b03164c8407780a125d6398c892895f243a482c56d8b01168a49ac59c51258c222f6448f853d15fa449458253218ab64c820e5c03d0a1614142ad8513013e11143f087dd0b9a139c08981cb02f203340779321a19624464888b44a63f14148f9531d85ae102488f921aa6370884197523d95162af41b5923ca5bf002c0df924a8397002c0e5924aa59b43cc5485281822618dc2e651e1863a086c96691e1263549e67fa8014a49b142c354869d24f24932925d24b0015493696f924d25014c6e325800aa29b45344a153199fea016c90cc73b25b61eb216bc2d7056648643de881f10e2492298bc7f515494c563799204a4330acc78d465580c21952848c7ed16293c9628292b90a6138fe0e882c4856713fc16b869b0d3a1bfc3838705007a486498a85050be246dc412840d0fc6415442387fd0ffe21cc298930d026601fc0278f25002e0074079829d1c7e028453a8b410eee0acc5554e2599a23c5a159cb6512fe23a454882b3212238940d89091148d4c5690c82d70e0a1aa434e8d1d0a02012c026905506aa2092989c97f165e4c464a48b37195e37e457f525d95b22bfc53a8a390ace4972987ca4119a6297a986c505257246e469d805f2461011696d8cc500894c1634e87e289ff4c1416b885d1a62207c41084bd09fe2dd4124869d1a394c2e3fa8a748e671ccc3f1530585ae06a494f921926094c2659193078fea29c2982d2050a0a1c2c957886500423b4c02590d7107e192c324879503b14bf656c8b1b15fe29d42af925ca43348e416b4f49a4d22cfa6fecdfd159a486457043bb90ce3d2216bd2a905ae486c2f883baa59340c496452e58fd22ad292dd25b16852d5e1a092e511d50d060d88b5686770cec1a08a60a5931fa452542d7a5520b5c37591caa40f1bac8f94d5b9ab62a4216bc2d725924aa490d881f104a4bf41988847240e2ab459c8b31168a1de4983840d23722f8407b930515894c1e5a2869d0dae3bec59e8bad25ea142c2e78e93201235ba903c2d725924aa490d881f104a0cc442390cb081a46e45f080f7240e1fac5308a63215a4c161b28e3119f14b2695492c90dd62cf496492a90dd647228d2d1a50fc54b2695482d724364b2438191caa6073ae456152c9903e209497e8331108e1aa434e86d70e362eb43dc89e90e7a3bec103823f0a0a36cc09481330b963b0c3089303155a2d14562836525923ae2981c5550c2248744af8bd90fd64c0653d92ff94c23ae453152fd881645e2979d2f516894ac616280df05993bde9588ef70ad22b32554c82f25e62aa297dcdbd210a0b2a979c77925e54be62708442a5ef02040175243a48620aa729ce5315614bd655692f5214d2fb62858beca5eb0d9456252f3954e0d9455f52eb82ae4baa978c36b15314bb68f58b44a5d7053c2e652d5a36a1cf2969cc5916013d4e04d8530998b125c7a9427f84fe093a10ec21d198926f624b89bca25b29ec1738ac8a01304a468c4cc58e7a387480487ac97af387416542d7a5521a740d4921b104a32c497582d7225a2d9c0948d190fc52d9e2e585cf0c9234ea16bd2eb2552486c412881f108e3f146588fc10d3a06a436b8b6717ae18443258645106a49e43f192c50e7a4b4c47c8059053e4bb491a8b2f15b22cf457f8c4505ae33125ebd2eb16ce4aa490d8825103e211c7e28cb11f821a740d486d70b9646bc2e481290962423402792d5047e076487587770fc6466c976844317ae2cf491a82d70ff6259c5c38b2f15b2316457f52ef962e316456852ed881647ca966c845259a1732975d21b0a0a32c48f952e995fe2b6451c8a911bf22fe2896c64b00ba017c354869d1a7617243f085050a16144c42280570f521bbc363840f032a0134896434186822a62973c787108536860948da0a5cb2e1c86052e3860e03b2926c7e11b6249327e8c1331fa14b86561835f15214b7e8328daf135900ae0db80ad00554b7603d802ea5b71cec1358740a5b32b0c75c8aaa93e72a444f98aaaa5af01743d652d58f3e084c39e519b853e466a969d1af0d1e256c7d9864b106a3f2439e826720c94b4614183d6a59f1fc453652cd89be34ea965ca9906d629f2964ce2706194b1e2a7807b1a9d4b1634b821d0e794b0e34b82170e81469e16682c5234e00ba95cc5c92572173a960ced30e321e1466552bf96062ccc6228adca5772e4c41252b982a648c295bcccf10654ac6517856514554aae0e882cc85af0b5c1e18a5ea54f2abc1ba8a94a51b11b4234867aa4a32a941b28abca4673b4c20884bd0b913c9e5578365158d2aa6554836515811ef62f884fe86270a1c3eb41d98012045a0d4c1a9097a076491992b10a220fa41f58f27057e0c4c35484051a4a4adc3de804924a200341d287c50c1e18cc9535285965e1de459b52518f9e0d3494f47bd96ea4a7a189c1a9257217c490292332562004c38681a503524ae488281d924664ac428883eb1a4a3c9c15f83e907ce4a142f39251074a0a34292925f00260044189928d0f79494638682630fc649441895285872a4a149558b9d09b2003295cc1d925623c9c28882bf07d60fa491981a9097a105c3888511256e4ae495d920ea57b18cc27352bb9a4a1f141a683a50f9e49443f152b996ea483a95bc51125564a9a958c1a9097a) (ReplayFast.packedGroup 6 0x72c2e28871103d2c864a28b4716422164564502d8fda2af27a2cfd1205917160dc81ca843720ac3bc821a839705fc1f48511002217140e585cf1d264982662cacb0ae62b9259acbd9123e2aa456f8b05166a49bc6224c139506304c5164aa9955220aa5cbcb97168a2b144298b1c972f2e5c428884f15752e5e590885b15912d9e5778b01084615646894a8f904a100488d45c582fe0fa428885cf021a072c54785c508022d222e2c17f07d214442e7810d0b8a072a547c4030b8b446c4124571a59a20ba13fc21104fd1056549836b1589104e2b88ad0839705fc0e591f086db135c27287d684372b0462f8a8e839710147b741bf8a223a4c66292db001905fe0d482d7039605fc10d8847103e06fc5bf85c9241612c49578841248a0db494692a31a763b4c15090db042a0184354841486db0b5c25892af035247e41b683471aed08763fb8aec837f0b5c0e5821b108e207c0df8e33200e3cac1508b66843705fc0e582d7043a086c20985c90b964a8c9058b971a760c7486d834d0492018478d84158d3a1c1c2e2441384360cc410e817f03960b5c0d486111c66401c2e78e93021a0c6c18e8f450f8a207c42e87fd0ffe21c443987e3260a493c86d818f0c0e0b142098643001609cc13a8b41250a20ac4c2889b14ea2a449668ac305a20ec2209c34d009e1b5c20a84130e22449220ac40708293d1616b821b0396087471985cf06362d9e9828f1a92b721946ac473394f629c44d38a728b8b34948f3421b843a05fc0e582d70352209410d92a324160a84885421b9c66401c749821b0c923cac150907d0015086e7198e930c2206e44ad82a11b0a0c9c10d81930016138427286430daa3c6c36b8705082b2d049429313105508760bf81cb05ae06a45b381bf16fe17242e5913f172e044c124821d0e66211210ec4b1255e125c16b836d0d2e105410e436d89624abc00a41bf83520b5c7a2836d16ce06fc0d482d71e8a17148e681a905ae3d140bf81cb09ba346c76986f91f561f8a8e6c1a905ae3d140bf81cb0d3a1bb46628fab18ad0db65b3817f03960b5c37f870b1da6104c2e7831d0e7e1ee4001836c96cf0b5c0d48d77104a2d9c5bf8f2aa0330c943a04b67a03206a416b8d7716ce171280cc82506db05fc0dcc6ff1e3505fe80c81a905ae05fc0dc8f4503960db27a2cff50b8e0d621b6c36d1e8a346e3ef85c71a3535de1508d76a033209490d4fab85460c6402c9018837f06fc00a4b678b8e1b24194436d86da12c488e921a86db173c18e874086b30a8498d41bf8c960a8c08a8f79254106e60bf91cd243505fe0bf8847103e49e20bfd26b06b22d9c7d5817f247a072c16b81a90dae49343088e330b9e3a4c93c92b303ba1c3c209882518fe3b9c18e87b90f9a06fc00584c50c86484c92989f114322ce45628b31214e0db41b7836b0372269a0dfc1bf04e54ace93c82d70396493471985cf021a0d6491e8719104a0d340278407169149e691e8f1aa49b0b5c7d582a1247a072c0d4924ca4d748f478d882505ae072c0d48359247a3eac9358e330b9e043493c8712a5034a144154b6796ce48f46588f1a86271e54436831296cf0b5c0e58b67021a044c7d582a1247a0d640d4871324d61924005821b064e49e678d834d009e101c8e7526b854249369058215064e0d3478d523d85ae072c34e90571f55482e2e485cb0962043402751e1951e0dac5604fab83960b5c9518e331e8b401c7d5495b9c661716803801486b30b5c0d4835912b63d142e2920b23c20a84110800b02260cba905c6f50dee4b028f0c3590d1e072c16b801505461f8a8e6c1cb05ae44fc1a688248b8b0d640e582d70b8a0a8462b45c583960d6416b8f450d1e34942e286eb12b6486c74591e9069a0d3c89f804f0c6e10349509011a38627fa650c7f120411b2615180148b8b06a43cb8d7123990d660e582d706b2472c37a8ed3200e3eac238c2a121b511b642f91f0882b1a4c92581cd00150d660e582d70d3a1bac20a91b9022a0d6220ac6ef05ae072c34e86eb1df6401c1acd2b30fc5072e16b85050a26072c364841306b21c2c93c86c90a0a10540e584130e221c2c238846d00960d642e285130a161f8416b81a90dae328480887c5103e211c3ff887324164bac8f0520b813e05e407a80c723c30b1c892d23b15da1fcc91e50118d923c6a650c1cb0d92328478d46c98a0a072c28982d70dfe1c1477d92790fba072c28286a91a3a012c28585c50e0a3bec38386ff0a261f8416b81a90dae1b243e2881f108e21743fe87ff10e62cdc6fe809f224a05e480880c7058e4784597931112fe4b345de51e1966a297456f8b05152e2b241d58a3ea24b044c2e6861124011b26282929e8b8b1bb437c8412839714145a485c505ae14140e5846d1df6142c2cf91c70d521b2490d4e63957e0dac54646c98a16111494085130fba3fa47e28e628397072c2e2d21b0a0a144c7e182d7104a1414377840f096e3bec37586a90a261f843ee81a91fea17148f49281249a18cc2e6831d032a1b2436392bc8b8b1f843ee91e1065e06542e286c71089072e90d8505263a103c25b850b088a3bec35485130fba0b5c0e58fe91f8a4a04731c71b2632181c95e80150fc21f7496f41cb8a0a144c7e1850b0a0a156c16b88250696207c4238513263a103c025809f096e3bec35487e10fba))))) (q (q (q (ReplayFast.packedGroup 6 0x104c1ae83a5243a45cc7d245c3a412486c7f48bad172e1c0438186d70b862cc459c8a5915b62b1453b877905d637f4549902723d62c0493f882a9bfb06c48128e0e8b871c0c0bf921b0d66263c7f48bad172e1c0436b8dfd0542067c0c18b75103e20943e587b90f9a0d3c02784c3091239cc1ae83171f56170c5c84fab8b96326c2858413243a3e964af8e8397b222748f18bbd24e139ce150832f04e6044c0054dfd8e06486c0bf86b3034609244128d498be2432a50bc2a3142d075e0d182490486263c19382b30536044c0eb4d118a2212641fb873b09c64862662c5cb0b920434246804e8c1f04545bf8f0b0652174488285e9026e12cc30746818d1a1a2c00a41d783ae09cc006442d885a016a239c68108e619fa159c98f0566068a646c0091ce51596005800d001245ac2b2892c98f30a6c7f945e98bd247b2629d09903452cd68018552800b0034842800493d3125c3c4873a85e71fec3f28a5b05e628f24dec38f00110b5e813868b0d1a0b5c4aed1730b712446785910484fb22a446b827c9157124c02d4413998a15b420947bd94a22c647078a888f031a2c346914d130e18644ae45b98352154a20bc24906b50b5e8018c5300650ace124832a83531a2c346802e82ff05fc25e809f03521bb43c085f12629072e288800d022617420d4c17f035217c404f84bd039605fc0d485f1240e027a0e5c4170dea47ca0d4c17f23a63dba04fc2d71092027c0d487bd137a22ac0bf89bd0bd60b5c0e582b3013e14441f387bd0bee0fa42e8908d0aa612f42dc8011022e017c34e921914ea0f2494289110fee2b9430c8ae0937b05fc25e82d70f7a16e494a47bd85ae45e22e0cc8d1ca516fe01e92e288d3293457d8cd31509072e354869d05ae027c0bf84bd0352072c23487051a3a0eec4208efb0a2221749564469966a0b5c8f941cb966a1aa434e82d7013e05fc25e81cb0e0e1c1468e803d1df614441f38d250ba204ac089804f253e17ac3de834d02f238ec3fe87ff253a3fe413fd14725f9072e59a86a90d3a0b5c04f817f097a06a44de8b750bee17ac1a68e3b110e09fc2e0845b08d20ffc5a886070b7e0ffc67381ca8b833bec20784fb22ee14441f386070ba2139c089800c8b7f139c2df85c113d1072e7e581130396015a5cad2cd10592cd637f86a905ae027c0bf84bd0e023bec207851107ce17440958113009e26f41a68e3b0f961ee459a9144937b0b5c7b741218242222a319ca4b03622a0a16bc17f13be027c31981a9004214142029305256a0b5a319c17f0c662e542f892048c6726f40bf85e7172a18cc88285250a0a027c25e81a90dae1a743548705080a13ec16b8b510c0e27a408a85c1022634442228c7909ce0164150924b0356451c8fe4d1193d60a849824c798c0e11142739166972b26f437f89df02fd2d468bb82190b82125c0e58f0b1f560caa59ac211250d27ae019802f0aa127a62e881cb1e160a8c94149bda3a605fa3c0c6ed0df2105a364c7f714d918ce92287bd242d16e637f870b082d13fe11f8740813f1e0427f86450c6205fc2de85b903521494882809f07fa0b5c78581cb0546493a04fc17f0be213fc04f8f1a8bc7448c195409f82fe4414321809f0b7a16e40d486ed260a101462882d72236072c151805889ff178c04f817f0c2206a431983bb0d922dd42f8885d104220fc1a6877709fe156c8e789118e0a37f436b891115fd24de62c84231a2124465978df91a251b2636485e325291b262f1920502fe44140d485bd0b724c1420282d703961b22424cd4914ce1fcc53747bd90ea31e2319c17f0c6617c43c0c5e3244d0f561ed87ff07a918ce31985e3240918ce04f8633227e05fc2de81a9080a441416b81cb1e160a8c4f546338bc605fc2f392948bc705fc04f86ff097a1c2c4ef84168bbf424458f45c59536292456a8a8106822aca2cfc26b04ce1b522adc6490c9644ac006428198fa08ee59e8b1b10b62b0a04fc7bd23e605fc31985eb0502027c5d68b96813f1ef45a4823b050206a40bf85bd0c662dd42e2809f224a156c128822d0bd61ef430885d30dae0ffc3758bad0b3e26ec4f88a19163a2bbc5a28b3115b62b14554856b0f02260c4a085df0bc63e94332459f8dd618cc5d687030b8a0ffc11d81a902fe16f45ba809f224a156c2f587bd0c221b5c2cf8aa912fe1fa46108a4b15962b9455a85732061167e14087bd23a1156e1a68b94813f0a040bf86330bd617dc5ba87bd047617142de84bd0352027c4238b9717c20a341ed836d1d050a060bf86330bd62dd42e286490c96217c5a8800d0f2a0a0204fcb490ab6004430883f90dae0ffc38186eb175a167c78e809f166a257c97992c925c9027e01e8f0b0536027c18390cb01ea2442319c7bd1edd08ee2e283eb002605fc2dd8611097a06a45ac8b6f137a4b6c3bb8633224a0034325814d0f7a24dc8698049047e08ec30789e91692156c36b8bc51092221c1ea82cf248647724f4c9e9104124de10c8b751edd1ef62e2817f080a24da2e2c17f0b7a16e40d482d724361ef45ba85f1260a072c1518fc283970a8410a832e82ff05fc008851107d20fac0e588250b9e3a4c3f1831b0059072e0e5817f0b8a4a5289fd239241d449632186470019446e323910b8afe497a83ec4e50f5518ce319863700191716202920484ff448c13f804e8397) (ReplayFast.packedGroup 6 0x1314030805f05c22d0c598846d013e2ab43808adb0e062964435886d158a009c5808423044e0e9e5ab8a92844f21b4030805f062e141401090fd0be6441411387e3074e346420942278d1a1a7c11583572289009e5628b1d155a2b6c41485a50a7235c41ae90fd073a174c15482271c4228ec0b582ed1cfa00d448089031172250406d80d90cca46f403a862f004e22d449c43178d121e1c3a690ed0d660c5c42142e188da0b840ebc17524361d7c0eb4b4d872e015c307c5130c1d075e42f81d693d31a244f442e182ea0b8442f8d9d21950b860ba85ed08da1c0438186d705c10bbe34487870e9a3f0c806873d258a4b54777831304450b8631a8645169a192c32486110fca2ccc52d8add20422c0c211879505de3e4c54a90c105c22e1c5ea42ef969a296c56382ef0ff6257c48f92be8bdb11b4380809f02ea486c3af85ed10be402c6588cb3171e2dd42fa85f7048a092414c86b30fae1f74345879500423ca665a849d1e5144fe0a3812503b1449625985d0a1db1e1c3a690eca2373a8453c50fd99363d5c0a89230a1db1a2491f873d219f06143594e85892e3a12805c85f2015429e1a08a9294270e6c1cc84891919280e14d90a680cb284c0328a02a14f0e4c8a590f6a123002c006891288c719142319090922316f4488509980221272818cac7163e2a54581903114793fce2f5909888db11b48f88d9d1691118e2858ff308c6122401087951d7d32d60ec800d1969426641e87b11961424628586451fe612240108795204e0012846c399107d40ce1cd9020a04f19140aa8151204e1742236c46d02e940c60b580d4a04f118c59a5025872a358402c500da016192414c4fc3809601347e1500b8f0e20f20dfc695093206fa7f9c64510793f0e7e1804e9f9702d40174fc38922433a7d5d2b91ead24164828bbc9f4b1f244114f658a621f3c74791b89eb729b42bb8a229ea3099c0c581da9e97045402d4f1f89320162767c49122390b9e55f82e714e13a164c98d109a6b34d440f4e7f8fae39fc39f4e7585420cb2739c2690651397e10883269b3b17c464b901f103e311c69a812923723d5a6c5c2070e5128360068a0c8b772dd42dd85bd14130d3410c91770fbe0cb2034c29d2065019603480651412108c2294d4985360df48918bac96cf1a5c4f4800b0f164b125a8c6950932264a46ec82b11ba2d4248cc9191a9105d65b381752525358634b82a11ac1183e151860e9a932d7401b81630ccd34468829140998b002473a4c7d89ea130a5ddc24505212eb61948327021a08640274b6782ea494a5a8c5f11eae2094046900a937b21dc41349738142036248ac0c1085e00ca0bad209243605d44238c7d172e17b44d94227844e48d2455c9510e4a2cda0bac175167a05d48e447cf8a0a14b23e5c955130105d690d85ed0ebe05d45d687010e06027c36b87cb0f9e2cc45568ac514ee2ce458e92f506ca1fdc3bc850b105a2bbc4c285f10a5a160444d8ea314751f3e6e390cb0fd614142f8852d14c2298c856855512f233e23e5c75f0d121acc18b881f1c7609245ba45ed8ebe17ac5dd40b3816600ba231c55308c61532113c5550a16089c742854d200627242e485d10bda42320a1c5c3220a3b3a09ec14302791e060478028827b04f406c416582ca229204fc6a5013d1cce89186308d4f4a14416468192a21c92318c29b22f5171e88289fa882b10545a245c3a20a326a2dcc8ab24c9122632490a4885b2b742118b028827124c2e8417582fe486c0ba86890d66075c18b8d1108262dd4745834f009e1244803931888271a241248f6516a23a2a18bc6890e061ee416bc98f0e79075e6c5881e82eb05d416b8b4082eb0b5c59e82d72436075c0ba91e916ea17c41a68e3b110e1fa4503417582ea0b5c90d817f0bd6207c3ee85b90d01075e16b921b0e36104c6a491e882eb0b5c942921b02fe1b5c3598317166205d4384819d03422b6c5ba881f23d220941a7804f085a250c2898b7f231618443188b6682eb0c5c59c8b31243605fc35982d70c0e1b5c38d898f02ea47a45ba8249033e38ec50b888703ae250a0baca59131e29dc2f5881f104a21ec1a7834d02ea2b14175804f034637f427981831526130c2448e7307220e3c0054317a43605fc35982d7062e06740d08b75103e47a4412834f009e10b47a885130b732dfc8c590ca885b1444662848d0ce61a9a18bd21b02fe1acc16b871b062e067c5ba91e908273b6c86543178d66263c30381a30492209471d8a170bd6221c00a81d7931e068c1248a170a2210b40eb838106fe003216bd2090b861a3434587df0fba486c7f48bad172e1c0438186d7062e43f459c8ac514b22cc453b82eb1bfa2a4c16b8611134e06ac8d3835d07220e3c853864300110b5e08a8b7f05ae2dd4853835d1e150c5e2e1869f0d1a1a2c3ef921b1fd22eb45cb87010e0605fc36b83170c22104c2dc881f104a1f2c1a7834d009e130c2e38f510e661e041c889bc8f030cbc7ad91a68e671fac5388a411cbe1cca2dccb750be216f41a68f0b1b3a1f3c0048f1e8827017c030805b0c864a8408a923516ea3c2c90e835d1f490c5e6e3868d0d161f7c3ee8b97082616e45bf88250b9606a48768931122a00c44b983171bfa0b347a545b9a01a1f742fa8ce70b721e02209c05f00c2016c08a8b7f0ba22dd42f890031e16)) (q (ReplayFast.packedGroup 6 0x2c169038b04a3071a243a6923e9a8f460c5788d4716eb21c437f8b7510094736438870d239947de4a08d80a38b12ec1495183901e47da140c28115a1450e51988591451046e007811a9c8f21cc723427d801e09f2863c399230520760ac881c80df01bc3e24a098e02431a3aec75d141142ee36d8c5899b71a5466d4d9f9146450a60bc29f217526368db8d9e90f721ec4c68c1717c1468615680af015a4712177c9e905dd4506414857095bf157c56f510d9096495208dd10d0235391e2c68e4684fb0a7c8a0406780ce09f26fec2e31bf9460e3d19182a0831a4c820481d80ba4682037c81d00dd4386295930c9da305647684cdb8fba336a86cc81d21b1428e00990e09107220c8514e059b3e3812812c79f204925763ee895c856b0ad47715143849a450a857c503215d42ce34390b2a1eb130487a50b98d1a42e2881c55f2205435e28290d69c0f07447034d8d8d2e36322e0c30b0b8147461d491d0a01b1a3480647cf8be21f3a77bc7f91ded42f62709258a013018485e47618d0e1d8272cc31b201124ae1f4892a91470934451461b8eaa39620b1c61b02c619920d9c1b30d75490e3bd81b70d7548f630c8d78996b0e6c65a522386ba3e724f4c74d13d1484e5688ab314ca3a8c5154e2786ca33e4713928ea3d72b8455a8a2d194e2a0a48ac5850a9a24542a551c78b12202a5bac8711c761d7c8f5881f0d162dd412482451aae471c3ed520b848a48263ed8da50531481e55b885315ed3cde30c8f36a3e729b4531885314f547b67508c230f4d47ae813875f18d135fe6bf8ae0a3cf004c1fa8d0a800b0084434880523ce001249cccd11bd1001641e8939108241c43cf8004a3cf20f442084890f2a00128f1cad90dc6295a8eeca89068229428e9c59b23a53aae77d8eaaa3a70c0c40651d1a2d20b6c51151cfa5b606143a051cd8606201a8decae515c22ad45798a67145a0d947518df5187d45ee68c8844a2f304c40ad4e7d9cfa45ce6118ca69bd722042cd8dea994f0b6c65347af8fb61f643a987aea2d30b4416a8a28966b1fc453840058a161614002815102aa2cd42e8516786ba0c3a8a6c3031015451626084b90fb5429e3718a528043008485391450a0a34c42f887fd0a62326c296812702fe2da4986514b8022144c7e085d0a28b00849118848a28303047cb513f9bea3a8a874caf315ca214c55a446988d22e2475350e785a60ba451250a7804248e478d509184da076a835c05f25ad40ce260877483af25240eb8468a01714142f3858d0a593fce00490909edf21a46384f55929e0b7c0558f549e53308c1a04dd999a20ac265bc7f514c131762cd8dd897b715642b38a2c9693060c0184adf8846317256bc1b90041284e3f68b028e3700440624719a15a29ea38acad70ef22b7a389cbdb165917b6575877915e5173659185c58fda2cca0ebc8e91292075a239caaf15ba296c563841315290a0642c8ab283af31642e2402182ea0084423828103ae402c2e685eb08e61c4c3aa881e8b9b402c59e900b2066284c56141d78502008442385ed21ce3dbc38d81d70e250a06010884702ea486c6978cb70e32173414087148e330084423921b1a5e1c643808b488e3305d4010884724363fcc6978cb70e32027c71d875f204e32c45c785f716ea0a6412282490fae1acc3ca87dd0d163ca47ce4d2f8a0a17c46974cb7996e1c245a4503390b62c6a65bd21b0042211c0ba8cb70b9a0a043894939907a24e442050278ed217d440f4cb78e062d2249cc93920d5008665b8021167940363b5819f0d653f0e3fb8a629f83137c24e4f4d95562cbc71acac315220d0452b4e0d981e20943598d7184920d5265bc0212391173643085eb1e9a25c46b88513196e210401685cd20d535c62f588611a5d173626f85cc9a8335344124d1980be4a225f4c3991089045e02f80110926045c2e844738bd611cc7a6879d0f3e44fc2e6872b1f892f563fb8a5e9427218c70649a995860ccc53a497180be01743d448b5801a459a38dc09f1db622d438d493989c643a245ac505116a44142e18f570b92124430548b5834238d23e6c4971325075e2f38be9251a11cc0a381d68a5f2104138903288db464c1cd916886732a9419c8abc874f052c0aa80f2862f0e2c1c6902085c300348b441d78a0a179c5f4858b246214ba010c46d03ae11b438082e115b62cc40ba80210c8a2c042118d410f2a18d491a86110e06296404f83170f9a2a4c1d390c08f9b284c41f431790da2b1441c87cd0f861c0456d86451602108c6a087950c6a48d43088aad0e06296436b8b5715260c5c0d5862f8d7a0e9e4a688af18890c5e13989a90fbe1a2c34691a680430b84556846d0e022b6c3818a59166205d4010885f1f82118c5c78ac516020c5c21183a6804300847b74227a14e2cc2010c1750042009e42f8d9c80430b84598817508da2ab43808adb0e06296401383171526089c2318b0108462d5c562862f191a0e34010462f8f2a0e2c421422785c205d4013831715262cc42368aad0e022b6c3818a5910da089c5628b010827108c5ab4317862e00841cd8c8c862f0e64010422785c22ab45a1817510da2b1419c87b9004e2cc4236809f062e2ce4282870314b21b5c6b8835d21fa409c2e98c8d07322a4c1a088e711d625c44648b87102a0c3438f8cd2804f05d424481750f26) (q (ReplayFast.packedGroup 6 0x18d41dd8f4f1f410f767ee88690a0a1f8c1ee800f0542124c005864919e720f426f908e892721a47ee83dd092614143f182a11a620a74007896d20720e2c1dd8841107e0a0c308864504ca33cc7e8801c892741b4005864920dd0f7628287e31fba21a41ee8087092636d432489fb107a17bc8a54db58a0a21a47ee83dd0fc6021c24982a31a6201fc754801112da40e40049093071618443228635107e0a0c1328cf397ae20142c8925c97af14145eb809f18231db40bf4bd78a6a14cc7e78cf2892741b4004864918210f767ee850507ba192402d84931e5a423a1eed03907ba261e7ee88691ede0e2417b8645107e278c5eb43dd92da3f7481c898705fe3e848c2828385fe21a41c592d1050621041ee812f1b69261e282896d1fba40e443491850716016442086110c8a497481c83fd0b2246424b6cfdd207221a42448edd249e35ac0058cc5210a0034004892d124e00cc8858987270641a46e58f5512d9372e1c482f71b953d562118f54a7071bcc9c14f55a18206c47aa4fdd90d2192c7ee4fe18f363f829c3c44126b92e365c68e15034601342074d5d83920bec7798d5ca70b21cc40241178ba217240958116a7071e348844daf8026002c22087a31b5d4e061ca912aa16f0e5485b537fa6ca4df49b590b700194df63d0843b0d994dee43f8bd0a6f323a498a5377874a4ad29bacb99200d4dce02e805705464ad2972d2e5100d2e965d2800aa6e329e48238ac6a6df138427286cca56b4ad4197426184ca098436746738cde19cc402536d8dda4922609cc1315c1449633a88048ea708643a9873c99cf04546738b7e9abf012c6af4215842a0cb2673d12519cd4dae9ae8c33173e1b3a9b4c2710f551f2e39287cb10594d9e064817d02b54d9601880330da14d8e2e485cb02264d741f6803296c310ec5b0536180de4d7e43a8c0ca0bf21d482f5323a3a24c8a86ac61921a936a617d8da8a1ab316c86a535d8da2387436653578df611042779356a6b7137c26d86cca6b31b3c27186d09d571d5430d8eab0d594d5e22080310da14d1e83d93468e2b1c5456a5347a10a4d1a9aac87d0e1a474a83dc2fb20f54d4e0a58682a14f4b1497a4c4d85463132639cc7315a6429c591493193fe3314833800d20d228046fe89308497092c0d35351815628a29a7c0131c294b4617f92d09ff30c040b98ff8a69b1a2410c8e4d0e814d2e2cd8f3926931c5c402534785360bec65c8c33058d4d169a186ad096a013a9a1c6b104961ab21d5cb0316662b7451e8a5b07562a52916c3850226183c1ac8056870b017402f9288850f0c0c6d64177850e0e140bb4a0f809601243ba49e59666296c54a81b1245926be4d789e5141e22929a0c4c10ee54bce90387f713fd35ae17f887f1ad535ce2c28d7280df21d4037905e837b02ec17e92f303794cfe1d192faa3bb2a8c8ee8abaa67b1c34912533b8fbe0b3282bc68d20ad39ce739832ca67312e499bc7db0fa2099414847bd962e294437187bca66b030c8424d759a9e03146ba533396662c7c51e8ac7152a2cec0b582db06d6241274ec2a11d394cc64388ff6a65f086c731882ea61b142c2a5854d20064c32996ca230fe228f2995ca950fe2297a994c47d08f612dc14952f1855a37a49784e7b9cf6288a993c711244b0c0c8e3427d84fa4892992cdbd22c54c8e1b583d89ad30bec6b450938ba2424c2e553218e22201298fc6b9165d41ee14d838f20f54a969528caea63b0b4416c8a40a6372094261911ca6332a4453a931585a20ab2455c8ab12f94c4e0d086b4986b19a461a8d78a5ab00d404a8f68a3c34b5473192d51af247828f1d1e3165d4c460d086aea61b3c142e852fd84ca080a97ac24d06b531be05d8c6ea5e730cc1644ce5805e00c416445bb8a160a841518d4f093216ec5b488171e2516ee0df85bb19c905de1ee83d7025e05da614c4030d590f66614882c87070e0c434834b20be17d41ec806ea5d71fdc9035263892e498c2e752e586021682971c3011d814b7e4ad886509124a848b552d7872601a296ad28510614b26590882aa58b012c0248772a5831b8c6f752958d6605fc3574d2d8fee29a2107c20f1c7131e66de800d210a280463c8d2ca343256c4328489252a468483352bd8fe22c7a95acf0b04494ace54a906115b9435630c90d4a53b1bfc7574d47a53a21246a38a7516ea1fbc53c52ad94ea256c432848913fe4a86325839710814a7694e8848a04f217471dce3b204e44724b9c16b12e54a765768b75253d4686325884082cf059c3324cb9853632e2812c36b05a246827bcd025054604547bc5295872a0e5c833528d8b3a4536388914ca51312640e55287872a0e5c17050258f3e087c812869524ff12643a1507785360b1c83b82cc80570b4447489231eea3c5c156802b0a7549e6417882b06ba1ddc6b050158d2a4052406c5970e0a20327fcc59b1ff1497e2cb8996a483497c9208a76a4e30814100826103b53abe3448eaea4df02ac4f0525fa482497c53a526b946a2a2c930ccc1198e329a92fd29f16ea212292cc399249911ce2398b02a483351c9205255998e1e9a57ecafd20da45aa038c7d900e21f4a836c38b20d93d8e180859d1ec5493e1c5924ca40f00240069206a49b21943ca883e9a8f351c10e492d80120034005892ca4970c0c6b45207801625ea6a3c7f71a8d) (ReplayFast.packedGroup 6 0x4c920d2c021034a1924325896d12b64e0a4b6c46d034a045c67a864b0c920084002850512da0a8c08a8009011639cc3d18395013220fc7858f7e92db14140108471106e0e544c3912a906f2f5c00a46c38da61a4485e41a580420694307c78d1739069608b846d004a08ac3618fa10a0a00842388117000a050c4f1885d0ffa25b442e876d009242dc0d2860f072e20dc93d91090d22016a307d0b7108a1e84307918493c7008485b850507064a84420924713bb339c8c246c3804242dc7d080050a0a1bec403885d10ca458c0e1896d00621b0c348937d0be64d8a4b6c50500220a8c08a8b4d01962dfc293808a8d8700c4348937f072e183e089936688db1654115c7cf1e35045e01085051cfa045c347879716f23aa469289ad0932361c4c9907324b2441442e89c31f55045e28280211cfa11b417e82fb022e1a1c3768ea912da4d9208bc46d004214141158ed30c1e045c324864b24ea1b0c02585ef21ae3c940ec880113b91b0e208900517ae1e8c74841179da62c649198691022e464c3f18841056e1ffc368460f9da614140108e7d055234943489005246617bc324864b200e016463c422b85f60bf428280211cfa183c115880107062774361864b17ae00249c180148d8700844ee83830a0a050c420804d009232d2115c505004239f40d287cf0a5a14cc8c885ef1d1e0a7c03d822b0c92192c0048399255508ae00880050a0a424c8a58061173a08ac14b876d252d183e17e82a900420e4c14d860f10020e0c95089dd18f1183e28287cf0a5a4644488860e88db14140108e7d1a1e009423686870dda3aa49b28807080a38544f18c7088db14140108d0f1a5e39f42368ed321c21b0c29291b90b923a4c9328faf1d0a49d4403935d1072377a361ced910163b0c608446d8a0a00846878d2f004a39f4361846d0c92192c7428807107220d497d81d11cd238fa742c64b0c921bcc3fe89dd1b6b2f5c8ce49dd873244aa236c505004239f400289dd08da201c42e88650eda34f414b83571b6a050a687c0210b2a2fec6874e7d853a436a6dac22b24d934f60e4916288db008437987fd070611b442046c380421414405853323220a7c754807b0d860b22697c3931a4a0a6c34982c722ae3ebc95a4d0f804216546ed8ed910ba48122f0c5e1165d33ce43291d698e3050c0d08205048e1ad20a1c5050285308e14e8b9093c71924325883925f6071416582c5053e278a5ebc6490c96003258cc3e724652b5e2ca828693731414324879d092e3a142e886951e95261e432924892ef05e409681310a610086010895390ca20ee42e91d690231a2486147478022004c15289e68c6b4c9470e92fc88e7025c2994469967e2b0c141ca3915222c6c57f8aab22e6421a13acaaf158e2c7c54a8a3d14f247b4581402184ea0084282828325423de474e846913724852234c021050609d42398469107911ce324928688d31e74943428384ea0a0a231c59506090bbe76983390e7d09d601080051b3a122476e82750f0e319441f864b0c6a0d74177870d1fee34a440380710b2a0b3c1428927204245ac8338a0d13fe28040b580ab10b2075a177c0210f0e20fc1ae8c650c9609d476e8489000a0bbc4ad92df234231e44969069198a108c1eec1b10dc627fc78b905111d50bbe0108c650c6a192c76e82ef17ad0ce67698fd70e850a062ca8f38804300843248d2f0912475a010c3dd00421ea441e864b05c100861ee82750042165469486ff05024a8495687f51fe50a0613a80210b2a34a479c8ddb1dba36741ee800515ae11cc3258ffa84eb118c71140219dba36741ee80211fee09d4420883f0c22192c3bb9069124e24b48b58cc50ace4b0213ac39b1fd500866ce83dd00424a8481087f12559075e1568c23230100866ce83dd130e00142828c7100421c3440382cf03ae21043259067124e2834810916b140243441af8e7c83af0e7441d81510ba2424c00891e68043001401086ff1a1d008600283dd18e21ddc6ce8edd130e1414639847319e6192c420802106ba0afc0a8880721fa174416785d30bde120423482990b9a25dc0eb890112a6313419c87450e8e1f6c13a828110220ec2140c281228621647aa8a5086731c9419c8859163133ce8348927125a45ac5008f55198931c65ce883f0c960e72553cb150fea29b21eec98707ba3b743ca924d04c62a9c0384c4d957e28a455b8ab3148e3d5453f4aa78dfe2f5a19cc8150fda0ce24bbc97512ee25240eb889b25de28dc55f8aa7210e2a325ebcd9d1e3511ce2398b3297873f5c0bf49878a0a179c805863524ed0f761ee883f072a0a0a1eec3dd0b2a475c4b1c0030f9d0f76138826b07ba258a4b6c4051c2a200c8c84963a3ae22d628285f11046000c78a853487bb313414143bb8b224c82141cd3123ad0016434800505060e0e3248c3a850721a40028fcd12da3f74170400592da40e443482830c923cb4638800500423e6440282ff0b222bfc5978a5714722b647aa8a9085070e0c1ee87df077625b47ee903910d200241c5906d0506210441f89630c22191470e8493212e4972249c70517850e0e7ee88690a0a0e0c3248f2d19e50e0e24983dd07060eec4b68fdd207221a44c388b507160a0c420883f007618443228265089249742c893291e8a2f5a1c1c869070634f2249c3dd12da27421ddc5e70b1a)))) (q (q (ReplayFast.packedGroup 6 0x4c0d381fb05821f8a7e4cdf51d413a5676185f11d293be62bf85031df10eee2bf85030776388c40482810e0e1bec17d8f331f1e3be677c8bae9f1f15fc2818f8f1f37017c0ab8c5122753e3e87280c50a62004430184109f171c344388e229e67140c299919100f600445d792f90a9d1bf605585631f3507b67998bc919d201ec05f8ec30cae36fc27281ed0df911ce2ca850908e53dfe2c693849ef3498454b4f618306379a7a7c75f19fd00c615180309e97065c1534f45883a10845af4c2b90fe30aa0b3c5db02cd17762ee8b11163e1754578483990724632796c8731e57208440f834d03ed23963d3856311ca035278fc6fb1ab905961d883b304ee059223cc1570ca50e1e3438c4316a60e1c5cf43ff88620ffc23c4d63809e303c6b143f78fbe1f841fb46538ca6000c32c4175800605d2772c1e50da13a165868b1b1f362bfa734c0110199397e34386ef0d59369640f84bb0d09232e26c84e50d05109630b86ad00c2099421287d08c2f1ab46d287db084b119c70841bb8376232c466888d00a2185c212853a9c7f16045aa4db58fc22f726d7c7f114d5274e2a5854f0c9a193c041802f210a1e7c4e94da38f3a1e5c2214d55943e3f140998c0e954721dc7f24aa18be217ec5508615154534ee8d18a6497d31e7c5f44d2f83422dda687c3931081342e3d1883c99eb1e548464ce787da110265acae1153a2a0c6bf8f8f23d531e6464928e98e3044c8494bd78ec61f525a7c6870dd61b3258cd1dd162d290e62886ac93f321b497349e38316074a4eecaed1f3a2e3c1cd9206816f2d4c0e489b9016e2e8a4dcc1c9235926b634981c326b1261e34390b492a72ddc0d0804e85bb0b745a74335866a223a4a5c6ed0d0e4d7241ac68f0df63f82001c003106920de5109261148520d686592408507208c141881e89b7136c2e846c3844a3c1a325c267064d19261e18b4b14ed132e38484ca8c8b01fc00b459f834207f22adc6ef0d0e4d0a26dc4db07da424a244c3951cbd03560b582db01a911a634387e2873b10c41fb43838d221a4c02c425f8d5e1f5412f818486731a249a142b595ee42ec58a42a58dbe316214bc2891b45009e346819f0d5d0016607804f104a09243574003800a000c013921a85073534772402d929600b46a089f884eb3b9c411422b963e2abc88d8ac68223044484941d98d0e4d6c69d86ad258a4d120e5c6910d26015a0d2c7eb1679045e352817e8087278c36940318542005a010c687080a415c3f182a326c900168e5800380060084282859123461be44c388048007000c3228baf2276254c845400380420014282811700061a3c3cb8031034a1924325804320ca49d42cf8c0506721cf20d2c7970d1e46bc58c82b508823f24366904104da3d82021c003006200842828b790f2e1a3c324864b008636bc8328535257201fc78f4031804214145bc87970d1e3a747bc82a3137226b45eb92888007045c01080050a0a069400186870dda1f8c01881cb080a076458c909324ea4e1c04386d100ba4d5c82241d98c92192c9c341cb8a0a4d0c3589105030e14d403f82a48063141401086870fc61bb4238902705464d9420293430d621ab470a910503ce2b5c29a8f81258a0072001c117004200140188297006208ac08b80210a0a000c919801100261a446854003834a08ac00180311da6045c01080050c92192c93a935d050640148dc8f25009620040ec87a3073900c601082751f1608ac76981a5004214140018031216e48cc348937d039500c60d2822b000609d4282802108e23b4c324864b24ea0a0c803803080071ffc0bf80030ed900c6402935d106a1a4401886d2850717bc2f890050eda05fc9ae42758a0a0084238822b1da6069440088030a4a0e0c9509007254609d43d1878d106d08ae08b8021000a08ac141829790ca1bcc3c6839d1a510a0e11581a5022e0084002850508d21f3c29685330eda44141418303012e0d5c24490db0322061c127829700c201746d74489854a1f8c3488f2a850711a43e7822b20160a0a234c22b2016069408b80050b2a20046988468873b0e0c41e883f0c960e7413686c326d508ae010822b10ca1224379878d254209d2115c55b13ba08aa608c1690765277601090b70a0a11c40d2880107064a844ee455b834a08ac32586490a0a00842388801100609d43d18db484eb355488441a5804214140d282750d0e1bb45fd84050fc614948dc808726ca06349ac92750da109d60d280210b723e8408b80050ab6165413a8c71100e34c46084c718b7231e213ac505034a3b4c01085b90ab6149423892a324ca49d413a455b9012202c42e8c1084eb141401084711da6149480388370f460e5402c855b0ffa01aa0d2c0210b7214140d282750d0e1bb49a186ad100e441442e85350ee612d495c446d87da01aa13ac0210b7209d423681a51f42045c0028c7121fa210463cc85d08d131c60d280210b72001408b846d1f4217c42344b4d88821b3258cc7a122f5278e34884408b7321946ee427588da06947d082748507045c002846884eb0084324864b1b5e045c00285050b7200244c38d3122563d241ae8275050625b63f88a6285070a0c59f45b9906e0a9402c86910fc5069601080050a0a11c40d286870dda2fec3f19343100e16541518e15220a050c4328835004a46b42dc864b038e) (q (ReplayFast.packedGroup 6 0x3da654a8d6b059e28f45818f690b1a200458f8f3d00062c4437e892911de30241ae8b7c9ed31bcc7c648e58de63da46b588e5059e15fc5f28d290b7615fc28187e324ae01fc8c8840508b916ee59085ba91cb3da453c8d6b011a1a1c22e88e51f1b34a46178f3d10fa2c7a472cb03158e28f454a858d10022c7c79e8f8d11c93da61678a3d011a2a5452d8fdd00220c1443f8e23100a2c0c2aa859101562b7401a8f690356379c3438f1a9fbb28f454a8fe11fba000c694878d162215542bf858d0d9a1b3c5818b1f083206ac3098d9114f13f86348869312c93f760468a9514b60b3c51e830510fe388c4028b030aaa16442c680ab15ba47bc01a80d71ed222dc0d5891f0da210646dc4f8f8b2a453279ec65d07072c0c59083829af717e46bd4d0d80e234348b84f0f817202d45d2802e9dd315240ab935c9d671a1c6028e95a1be1b42731c03b08fd305e5a9843d03921bc434393591372305c9b2829d175242e499a455d8aba4982341cf0f00be36fc33d86831ca704c40364e3f85f636b227fc8a3026e1a5427f4e0b914604dc34a86b309ff12f41f484ff009d2a5e30c8613152e000c5434dc58a063514299840d0c1936de70589829adb045c8054d0d853201341484c61809218325a6c6fd14690cde105830c866b0cdc19a446d968e18545884383947a2b1c6308a94839711b40e5935b1699072e34981cb0706016c8844c61968e47bc6864b95972a3182509ca1315f1345e51a87ed147934365ca8c5e975b28f452d8b1f158e2a545888add160605ac37e803501563ba25cac97f11d2272a5b2c69107ce3cf2560c32d064e05447bd4abf86ba0c9c2e04a7d8882456c0308a7c8b83394c2e092ca9553275457a4aa1950e0dac55c4a7d8f1e45c24fbca2f15ee335455b49f38b820aaa4f7cb4f0f1e252a4d6cf0b20f20ca213ac5fb04e91a6662f836b26f225fa2ddcb47163e28f454a8a79158e2abc0f68ea288bb3c6c05fcf8b017e49221ddca230fea28d20f6c8fd17b2240447489f708564bc205fc0c3244a0eec42e857f10160bec43980bf03da009443a8f8b0a0616ec343840d080a1a646a2845d175e153c27089ad0342067402780991a9d26b620286870a06186c3578e33181e1dac74a809908d2195c6a78d6d00ba0a5234ccbab102e4c4222ed2dd21ca06744d681c300ba186c3d591ac817f15fc061880b05f60b3c91283bb10e621d442e8f8b08ba16ec20584051df202fc6a282c19f36439205fcf050142211c2818bab1036205c0d080270d5e186c6a787df017e0b0473993768b77030c1dd8fed1756205c989445d8afe030c40582fb244a0eec439887510ba211c7c5850308ba3fb429987cf2322180c5d58e8f001e004403d807f258e2ebc3f190bf0c221a643ae89ee88bb030c912857f10160bec0f783bb10ba21cc43a88471f160ff4203845d176e2ebc21986110b76195c1d0815313de447401883288b7718440f7840710e621d442e88470afe140c7618e950c8e3a3c71985bb13df2d045558a75147227cc4c2889b1fba2b0a2ddc5bb223a307c5d6445d8afe030c40582fb244a117476185f11d66055c872445d818648942bf880b05f607bc1fe82cf077621d47c5850313de44ec22e8a7d009218146a2904b1e2a4b74872805d052a35b455042c196824a141608b65259620b2550c605104a1f8c34b8d4c94fb07bc20389ef227642fc8578f0507fa21d442e804f14fa412c05f808300122a8440d8e73073d29f678280a110ba21d4423857f0a06353c00e85311036205c961821516824a1455488e912fe29f48f04aa1a15e028442e8875108e140c007904b017e020c00488171e161f8c5a086991b8a1ddc55488e912fe15c453ecb65154127be050885d10e621d4423857f0a0618440ab90e5018a195c298806110360e9468b8b4113e60b064bf898511d2226c54c92f114be289453f8ea314f907be2bf8f331f1e3be2061c3bb10e621d442e8f8b0afe140c38387110ffe1bec06182c10176388471f8ef909c226743e78f1d0cae32a41d081ef05950b0636b887510ba211c2bf850305822eac7f68d451df2026c04b80a1009e12fc2008d4f157e27bc5a04abf9d3a4aea4f7caa9250a23ac4748b8712fe4784308913b08321ae4731882c858321744398875108e15fc28182c10a9e152c05080b5017218444f78b4123c225fc4748aa8953329b455d8a9915112aa6966931915852a661b5931493df01245b489ef02fe1f3a4f7c04916d236dc32b84dd0eba2aa2160c04d10ba1b5c43a88470afe140c20c9003116211cc7f6881713de2a641608b4095334b0c8bb83f11a9d0b0694282c117290856150821493df01344588fed102e15fc801841910ba1b5c43a88470a062d0455492851a1a004c22184e1175e02847f08a99158227bc55f4fe19fc225fc47489490d72398c538931515193f864158cf9154134366868d4e9553140c3a392c31a9d030e37d87110afe030c79949ef8b824a92160c97f12924c7a061c7110df63be43838f8f0182030c89d88b10096180c00e8d448187140c2bf87070e223b4c74a86fb1df23e3c06183bb0ffe21cc43a885d108e3e2c30889ef0cae018416085310c06205c208900516b234945a08ac314722aa44c2889b155629d47518b1a9fbb3a8c3fa8b1485830304012801d009601242089005052a) (ReplayFast.packedGroup 6 0x5600485ba801b03f40af83630c4a02a463c814480173e9c3118dfa8013002c004800d00360052019c2f707120b2a00dc00d0016002400d856b1139006e006800b001205e41ee892d0e16006c019859108f6102c472417985c228048b5800b001a0024019801b07ba24b42ac86530db2419c3df8cc505b228340bc897b08fa167449380ab1e6e45d40019383141641a42ea86130dfa06c465f892910b223bc4b29223056111f6005800d001225ec019801b07ba24b42ac8a0d0e161b6483382e1140205e423e84e91a8e34a450591750baa214c7e39022913b0f74496870b0016003400480330036156484285851a8e154469486568f7f002c00680092022002c00680090066006c1ee892d0ab2283438586d920ce0b8450081790b223b742b5847d22ea45ac274836b10a61864946892702d6227480e43dd801a002c00492f320023fcc46a892707ba2b5c48343dda5e60024005800d0ad645ac01990011fe627bc834842305c2280436c90670f7e45d41b583dc91ab002c006800925e615ac8b587bf22ea4bcc36c906705c228040bc800d001600240558ffb12ca21c46ce8a0b0c463e9c930892311f625fc7f4902314191efe979844b0db20b84006800b00121efc4b289ff233e219437f875f1a52201c40f858d0b2a2eac3018305051648223dfc00314160024005800d25e615ac8b586d920ce0b8450081790fda3fcc37f8d290b1a165450689c5124e21643098cbe8db321fc36c88d50f7e45ac7118913808e4a7a3dfc6d913fe002c00680090f7e24b476e91c28f7f1b6446a82e114024e0c8348dbd001a002c004801b0f7e331443f8f55124e0c0440348d59b7a0034005800900361efc66282e114021b649c190690362000c50581790dae1c2c49688d522d6108c35e8f19129a02ac457892722063fe450648d58db2003400580090dfe011c2b5920e8db336f4006800b0012006c3df86d913fd1efe3868be68db345d49758cc505c2280443f800d001600242b58dd722d6249c2b2892d0db228342c68c2f1eaa41a236cc565125a21fc6eb89270012002c006856b22d633141708a0102f200cc30c8f6720d227bc4898c7f1b7515962c88c2a85c30034005800913fe0b84738919e85c327fc005800d00124bcc170887d0b1a201437f919e85c30024005800d25e615ac8b582e1124e27fc50686530aca000c9c188651dba282c8348ff7125a184c66286e31fde1ddc3f88d2b12c91596170892720ce28340b5800900160034979856b22d642146de89ff02f245d442985650c321fc44b28017059a0d741d18c3f1fce47dc4c1456b8afe1b622b2c9ff10e232822acc5970f7d0b86006800b00120bf42b58865100e376c37f8fd482f34214006800b1b7a00242dd855905c2235449381791bb60bf467282cb10ca21fc14d83a282f30b84004800b001a15542dd856502f245d469486ff11cb467c4ff456591aa249c1708009001600342aa85bb0ab21b648b5801b1ec63fe4496855f141905e6004800b001a15542dd85590db245ac1708033003627fc0bc8a0d0abe24b4385847b0816467a0bcc5bb02f2235449389ff06060024005800d0aaa1564170856510fa30bc49887f112ca23662fd901e82f3235449382e10b7615642b28555001a002c004801b210a3b6407980f11ff604b44b2817910ee17ec9aa901f126123561708009001600342aa85bb0ab21b648b580330036159c2b1892d0f7e28322b5c00d00160024672829b267d15662dd8555001600340048033003625ec2b5916b0aae1564506892d002a1efe3858f108ad70034004800b0b760b842b58be50dfe3f4a2b5c00d0aaa002400585bb1a9e142c4f58a0d0cae15ac432845f12591bd604d817101dd1b7650f85fb049a3f1223bc4f308ed1b6e2fd85308db3140c6a745bba01e32322b2c55500160034004803300361b5c2b290690db216ec64646d98016003400480150dae1554005800d001200cc00d90850db224b436d9013176e1b64496855500160034004803300361b5c36d90130aca41a448986dd120e11f427c8a0d22d63e3c2b189268db71b6449685550016003400480330dae006c23e84f9141a11ec842840b1a52351c4bd86570aae15448b546d98aca41a4006800b00121b8c36d89071fe6155471f8fb5050e3dac493887d0aea28322b2c6d70aaa002c00680090066006c8428dbd0da61b648b5856512862014170887d0f7e283423e855f125915960048dbd0016421400680330aaa1b5c36c856500291b6664c86d08b771b6436f82e11fe624b423d847d081613e44bd856d14191596005800d001200cc00d8565138e13e437a847c88671d7c658421b9f1a2022107d28b1e362c7c79e8503158e28f40b58a9505b62d1c1b58b21143a26fc53c85bb1ed60c2c44286ff10160c140ee88e5166610cc4749371262a06d40db80a1175e184450b8b3b24e64ccc10d8bef067a0cfc4c2895111360ed405888d711b22354107888e942f1bfc281929d10223be2219cb3314f228f454a836b120225fc6b29023177a0cc45888b3b142e10ca7c6c80b0e1a221250bc3a10c8e48b2219c5031f1a10cc74e9021043e285c8c88d75018a3be2219c4e108664c327c6c54b0a9e191c3218f05210a13f47394f698a6612f46a248e58de60b3c6b58f690a0615fc5f288e51a5214cc2dd802108b9))) (q (ReplayFast.packedGroup 6 0x2b2c01a858315ca1b8c2aa89d9129a253c44c88d311de438c0f081df16f60abc12a823106ba0504033835f18362a74579895b13d62102320c609159600645258d4715c62ba457084230c822a0c7aa90c1145a25342cd8cce8c830c2c5758d4715c61554570801914962ba43048acb0dc6108c4988af3253e19042d088fb1b9d19067a08cf5002a19044ee46098aaa00646a38ae315d20c2c57585970b3a16143858ae500762b843098c1317a2212494f875f186a2bcc658925913ba32cc50481370d16182464284f51f7d30d65728a2d156a05ac94f88490ebe20a44298c35237a13a454e88c3266d304e5168c13149500664248aed003235a42f6c871253d00665768d6b0bda4a7c5768871191e117c3af8a830e0e351c5718ab50032165c27c880d0fb607e43414019945a2b844388ae523be184c67b926115e62a7400c8cb08bdb17b45764ded90ea302a68ec615186917b65748acb1a3a4a7c5418a67145a0b546f68ae10e0e351c571830b15d6268c50289d910e22f946b580471ed62b948748ab515e617b42aa861502d64c8c1b58699186a06dc48280a709d613b419e833f114937b6565929f0a72108c5ed8aed0ebe21c46b58f6b196a3cb42d04d1da53e4734576430b86164a7a609c63315060b7c5418a2d15c2304c66386fc924f1a243a68dec86170c2c4938849178b1a243aa8bc5103e04dc02782491c163472771c6890e82473c4c7911d01aa3a2a5ccd11d1d15249e94f8849124e0c2c3adc75b103e2e6425e8178924f1c1c18589269d5b190400a4ccf915e440c57248f798b2333c6a948b3916623da73ac2a300ad394e00986931bcd392e2c888109bf71a2435686af239e263c6bfc92b09be1cf2696c6891d3a315c70a82a3080a015a676c0211c29317640588090e1622125ead3590da2379c93a934e96931eec3dc8685029a19ea363c013001e2d2436386ae8f131e243c58014971321cc62e49d58dda4b945e345158dde32042ad868710ea302c91587e30926392c28a81a292df143c234491d90e6207a36cc05f0db1246e3a6874f1e3511be5c48cd288cb0c0c0ff802508ca11bc1fb48c18fba228639e84df0e81227e39e8743096a126a287c50f0a1a015a364c83d107e35640ac80148cc714ec29f861313a916be25e85328a330e3c7be4427813604dc29843c9a23a21c43018fe6877b10fc9b7913a874b017c03083a2808b011425880051da50c2e4388aec81ab351c213801910e2035453a428f865a0c9c0a883a481ab351c213801910e2087200cc0d50d9203546a385d3084e0a3c1de922707921c3499881dd06162f547e18d2d1a8e109c8e891df0ba61fdc5118a6b1e6e02ac37e816b14f6248449489231a5223c445f893f0b420364331844b0a32006453988a1123616b42518485006d14663a7878710421f4427a911c8617351c21391cd244d03566a385d3084e0a3c1de922707921c3499881dd0616299c55a8ae31506473406a410192fe408a06acae105a22b9450289d923be28b46bf8cc102d624844948923100a23c445f88ef127e168406a80d912de3dd478186630896023c00c889f118222a408084c70b5d0f2638693311e76011c402855507922ad45728ae3150628b48748af319da408a1e4c70d100a15540238f3b26621b247e18bd507921fdc8f943c98792317c4c189410cca05ac3fb8a22812b02540b5891d0a3136fe1cb8395002936ee61e88412256193c00a43bd9a8e109c1de8ae515c618543098af315c2011c57643bd8c22351c21383bd107a21041388397002a2e3c90f43bd877a351c6dd86150d9136ee3fb8a6a851f281c6a3842710ea1f14260834b05fe182409883df051e487a6c1c5f31a8d34fe2c68c8d0a622f74672c09900ad01ee03d919099933b8c5bf8056998b088473a4635a2c6017431a4cbf8a12141c02b87dd0997102c2654149829204e2650c54f1dd2152a64ccef7160228ec2b38ada991b43748af41f383e63b9263cc381064d316e1c0801480b3461c36a80591865305e36793590f55016e289851100ad01660ac8d3e80af015c02d805900292f9e29b85350a06168a083c1070b9d0f6e891838107b52dc62cd8bb48f1f1e443c7801483531a340d48c98953721a45e84a818022464250bce530cf528360c181d294173e7c5df8fa6940312f40bdc1370c1900e601c8e1f017633240a6817a93ff26e460b81c916a62e7c0aa82c9087a466a4f5c64f0c9a00524e3c62318b527168828faa92f717ec411425d9056097441749658e0e3e624a1c709189118067958c0f0c020d3c41149318c4647fa496c8671009249e3448755103e1ab425e8c68920f160c9c248d5873600523d7c7f5161117ae439874f203e17fc30085eb104207dc122823f07ea1e243c5878511aa17ec47287af11f71bfc42448e590e61eec89243f58e7e2dc43eb83f509e2126a46ac873203e07dc3a78821047e17ac3c38f411f8a1cf439f85ff0d2a126a44ecaf9157a49ac55247f39a3220fc27288408f7f12fc29646d980c20e92312c563197d17562968531097e182a2ddc5f11a8d15ae2bf84370df233a46df93288abb379c1f786d08ab31fcc516447d95362b345158acb0aba2a021eec86920da41c4170cfdf00110ac602681a282f31d543448eac82bf1bc434386d0828b303c3b58755069e360a00dcb691049) (q (ReplayFast.packedGroup 6 0x1c340f8847d14a62a9457c8a8b157a104c591447d95060f2c37981f1261223ec43881f107961c34379870b007a168423e80190b2a0f242a1842321821ebe3fa8a408deb1ebc5354543970e26044a788ef129a22bc211904f0a862c6405085fb0dea407c6238cb10b8248ec3fa90ad106520de56986db8fea29922d0c8711b3a351a23ec3cb0e1a0c14438847d1011156664b85fb1a6a1b6a23ec3cb0e161bcc38681f10aaa24342d08fe90ab211f45594559913a23ec33a855926123d546268837148924362aa81f10b1a0f2444e88fb113a2bcc3fa8aee879321c41e48c9691f71fd452f48a58b822a7c57b8a2f160a29a455b8a851f92317a373cab1147e3de4564462b96261fd452089fd139a26545358a6914da298453191f31446299497f88fb006a1b9c4bf897d130609dc13c890d124623c44a0841f0c563a6c70c88a48ceb44dc53443cb8796006230bcf4115c633d446a43cb90e2201440386170796311c33a882306a60cc47f381f11b3a15fc2c6859512262bac92889a10fea298a4d0c365196d244e30b88710cea201c1e58c4710460d4c4028595060a0aa42c685910afe36743b381f114a2374c57c8b2d13422b4c67a8291122634343bb878d18e63fbc5914a519b3a2d8c5108a4f14a229745248a4d0c2633d414889131a1a1ddc3c68c731fde29525b1cd9d0fea29ec5348a6d1b92288c5328cf50dce0a444898d0d0eee1e347f78a7095d72bac5b187f516b72c5457c8b5b15792d8e4148a6b14d247cc7cf4b5b90a630fa575c30505520b3c4c2889b15d61fd458a8aa513423a8c55e4aeb94da298473d8a628117022c02b461790e2201450486169093164400c461780320f2c62388710cea208c1a98fe71fee21244028555239a07c46ce8f8b0c2e2c4c3fa889c909321c44028555239a19d47f38ff70796311c411812f06a607c4001804715d6119c4248af3a62e2982424caef0fea2122577ca6914da3724531926114452bae5758fad17392bae3c086731a852b8e8cb87811f392ad641f815910792a7600a86530f2a2e72541c7f514d1244e6d38b8e817b056441f402f817a00ba33ac3cb0ece2eac00c446794be1fd454543cb90e2207c4108137100a0f2c02782450fb619d490485911a8e244a1e5c871100e04dc02691450bfe180c25c83cb266e03541aa41f190e21bfc3af8467100e207c4108137048a0f2c02784bd0972355c0f893369413163400c461794f6288c5318a6b14c229a452f862324c1119e3af86ff10e21f6c402881f104219d48a281372412013c23382491aad109630b84250d5d28162c286f9086e2d8c2728ca093bb21a481749d9a1de012c098909c8b3321041c6801482ef01740bb417382e6166434249bd96822aac5868aff0c463ae24d1c5fb1379255e74a86cc91f70d945f88df51dad21266e9889c901b36dc75c47f794d2372430c800314f51d6e05582df1982331c6f4468390e6474a280c75b1789117e42e8e5483e73fc42d6401980321fdc53a884903e64a7a0fcc0ab13c21bf20f9c0190fd21fdc53b81f30a0221c472a41f380321fa43fb8a7716ea1bfc438875f11f6117c0f9895713461024489880d09f21a0c0fc87da934721c437f875f1aae06844028d6b103e20842cb80d5026e0d524abc75f00321fa43fb8a7710e223ec0f9845f0dfe00ec34189571aae1ab43468e2c8d071bfc4388e4909f2165c341495791f6102400c87f70fd229dc4388b750ebe244e40f8e03104107ce37f86871c5e397c6178fb708ce116430b87d10da207cc12186c7034523ee00c87f70fd229dc280c6ff10e21d7c40f88210a022f841a884bd0972355c3568f2111cb1a340d145018ebe21c4410881f0dfe14047f4834d223a035499c45018ebe21c440f81370dfe2e4c1aa8c6904921a2c2808d56884b1094121829091a71a1c5ad4899841a3d1200cd0cb0031220e30888948e97255c3a5440f9042208c3b581f680334a7c577801915da1bcc4388f87194622646b58bd110921a1c3af86ad0d5e220c30b8425051a0f2c50681a3104e1b4400984bd08b2103a441c6870de61d7c357887117a235ac4418be51f6e1e445068bd491332bbc00c8aed11323e1c2aa8ca30de6234c5f28b7110921a1c3af86af11ca4cc40f38cb50832057a472c6870de61d7c35786ad16e221c47db8be519460c145ea81cf171a068c1f3824904862d3c41388e50fb5234e00c8aed15de328c7c388710de62124343875f0c2e1094357824303e20a4244ccf8710e21bcc7f48fe701aa2124343875f0c2e1f14410842517751e0631f8eac8c831a1c70a8807060a39147598b8d087649d2304c41916a50066577801915d917b6050800a81af0ba406c80d702c21e02210c85d0617210441f89710283139432940198bda00647c488488033351c5718ae90c82160c5728141253e011c579861500322e1c4c088d2803319042c18ae51a8e2b8c0a0929f008e2bcc30a8019149618245658589145a00d457486e30aaa0c2c57589a3140a32bc6558421083a234c4bf8983130a22e44a0889b11322ad487482ed02d6036406d866500ea174c0148fe714ce38f454e48d386162bcc5758d7921d2226673888488283190400c8a4b15d2182456586e306162bac54181411c1e244c57942558c2220f20a0c019149619042c48a2d15060b7c57486330c12) (ReplayFast.packedGroup 6 0x143a02cc2fd0b12387c5aa843f0f4a056402c87df03791e963d289ae80b316245aa843f1c3e05640de8b9f053a0a7c02c49afa30e15245d449a182b24daa45ac0bf116925c640589638dfe005c8eb460b8a0a441429685312372101c305494d8b223172489c70d1765232e0b4866891873e8c61f42659af2099465748b58afe388c40582ff11090a569018017167d099630884192275010e14a806104ca010c13044b58df60bec25a48ab8792289452f82e514fd2276531836b14f51b9e5448a971509196600b8f1a8223141408885d12506464232ac59506063dca003c50b0b1202e40034513940a30e225acf011926090c0d343df8d9e07ac3ec41118a26004402f811087af0f7c1eb814b1f9d0e965a08a910d3229d2151c54d1e3a03ba0e5c0471681026617d8f7280d7011c9244017802e006200ec43d00d5005e02380030a0a17c41518d31108e21cc00b87cf1fda3d642ca87fd0b224ae42408659104a1d1400e8c0f0ed602640a186110caa41f40e58b41250a22ac940401d8be2141415180171eb24ae432c8825096a1f3c2ca80471d1e0e9400e4659802e1f3c2ca82a31eb234c43fe8875008e206401686b50be2141495c8e8f003a2e4c1d2c9fb213100b60998d70802f22741518d3110e621d442385f1008e000c87091b91d86351407b85950ffa20042c88faf004a00b42068659002e20640948a7506aa00141248245004e1f7c1028f970749005e00185f123721964202802501ee14144128fd7181e1aac3f1810b002e29d4611818d04020e965a08a27250a389a016c2a321c23b0c2c885f1237214140238ed31d26172401685f10a0a0a8c8708ec30b223b4c2e48d3110e63514749865310ea000c1d28611237216547d788010ffa03dc4238517008e4dbc3ef8fd7058e209419880030aaa22d43738c74916b45044be88c91ab62aaa44ec2a31d6234c232cc5f10a0a101420686871bce00143f1818d0216005a151c5f1008e417c561804714ea47942f88505054616542968ec301361962151c04714ea16ec4398505000628e445a857f0546227245ac5f10a0a3d9244ecb41108e15fc57f914720ae015c3458d25152202ac34c42a38be2003c151401d803a3c546a04659881a303c88f42a38a0a000c08a82a316fe27ec32a865921624ad22ddc5bb1a8e258c4118595223a4dd445a4871908230ec6858837872e00523d7c32d1ce608923d4d11917561dac461408185360e4c687883f09ca25c43d490f704d63c1c197834f0102046237ac87f16351b6e37f8d288c8b011c58d8b89152118be31d883c87770eec95e462b91022c6a2f5c8cb09b2285a036c06d0b43052c877447d8fc21f7478f406da1de27640364413900a3db440444038c9a42921fdc79d0f3e00521fac503003100c63aa82e9120e186c1fa83fb0afe140c62b81870c8a00c47618dfa87f71a2475543f58d121d54356861b080a100c1f48ee28797143400980111ae6161421782fb0a96153c0ab8d74879347448b48a628777011c58d43af8c2a35e21cdc047166d0ba605f80188573011c5614277890a445a0f8c0470b1a391c4044047808e07be63f801880cb288c53487191fdd011e2f58871008e0194728854307961c2c37981f11b1215fc28188091e663be415c847c80cb17ac0f88af30a8607c40328d8880eb0d9456f40658b4207c437a83cb0de607c498481f107961c3437981ef0cea21c40238ddb0e161b5c21183c919ea325c198841307362a742628793171e20fc308835d0c5631144908925125223c44878b87117e226c03283bb00ea29bc5298abd162a00d4174800d02d63a6c22983af09da09dc13c89ae80eb108c35e87f5148226545318a6d006a0bb40b583fb01b6036403a83f48c57159c1dd439b99ea104c2118ab507361ddc7ce86111a263fbc2af8a3288273d0446a8ae2879307c41e5870d0de607bc33a8871008e376c2d0870b0dae48ec31183c90bf6407c1dd8fef0e261fd438c43c98792157c2b38a328793406c491897f0c5649445ad41f7884618ba0f7c3cb0e1607c441b404787961c2c0f8883703de1ebc1e5870d03e207dc1e486db008e294c5528a8b157a104c57c404783de1ebc0f881f7008e184436d85a10cea227485d87771a5648ec31186f491f7293c3118a5c913b07c42d0894f11de1bd40f787af07961c340f880470c221bcc1e488710c46184c91d8b19173a17ec3d8881e8f5f150c0f88d8883df07bc00c88711bad1b6e1e586f303e24c220fbc1ef0a0607da2f5c3c9003107be2f583cb0de64c1c00c85eb11f60f2c2f5870d0f5e0f2c38585eb0db60f2c38586f303e207bc44e8a23121b3d54534489d8fea17ae2a183cb0e161bcc38681f114a62b4c5918ae7151628d40f78f5515f1150e28b801888fb325c3f18b9320090fd6054802883ef16541e581f110e220240238611175e33ec06f85310a66180c45840478b420f2c379870d0dae07c4438847d008e150c5378a5315162af45848b23165a06c46fe836b1e2e2c94474901f0e9e25fc4109023106604dc58a877703ee17fc11f824507e9150e1e586f3260e11f402385430fea0f2c3868a7b1482297c531836b263a2dea2a1c3cb0de611f402385a10e1a1b5c47588e9170e25fc3fa8a7b14d6297c531930f204642b42f58a6c88fb0f2c38581f1106e00641e483cb0de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15a039c07300ad0046008811881930044064400f801e0462062c00f0189031e00780c6819b003c0664b059c9a2302579c4cd11812bae030805d0ca62fa2564c91f17f12ac65888b1f0c262c0a552c7f114c92a7e3f88a22952f1c1c65f8e4a94bb04bc0928cc494ab011451c4a51913a297a527c0451ed5291e0228304945337042a54a2590d241b441e88410f3a0e3400449db963e2b1c0b58a3c93a321a45e548999ffa03221d5c3ab158d20e604d859501dd17f62fe8d3e8eb3276c5148a4705be29fa354c623150a0dac55b46a58ace4982341cb47155e2a545818a5b0eb628f2322cea91d3e015a2b8c7550e9a475a085c10b00ad117e2b8845f1a8d15c63aa921a8aaf0d6411a8ba688bf3934086875908bd13363aa8e3688bf141488285cf0932107662b83a5854239d2169c8250d6a0cc47a542818a7219743098645228d09f63ef82c9031e3e5a061c605181d01160228018816b02ec17e803d04f901162ab8a7505a602d45868045013e4792022ca7523aa165405a8b0d0a0a26f400182d308be155c76180170be22da404b89d1008902d653a80c31522293c56182d105a6155c2ca845f016a0a0458d892d16820e9457f8623083a15c452b868323a910762ca884710090e96711884707490a0605a8a7501862a445278ac305a2165422f8ad90aae2cbc140910315fe48947118a57144a4752140c92312fe408c5a086a9100902d653a8a51050229545a086d70b4a293c56182d314ea030c548859508be2b642ab8b2f14ae1c5c20684050d4a1a742668b1b083a2cdc41c88ed115e440c57f8503016a353c82989d30322368c39e4839965e06c41688ad9055e028477c8aff0abe184c0fb44cd90ce297220ec7f1167e21745978a9114ae06c456182d115b228544f689b710721ea441088e711d623a4555833111922e1c48092e11c7a2d5c947830d0d76490c20e84cd01fe08345af42818dae293c56182d301862a4453a8557165e165422f8ad9142a27b44db88470502295c38b86a514ba3d2441c87a9131a208447388eb15562cdc19888c9170e4b84947830d2182490c07e80ff1131297653a8a5d23a92a0e33f86850c7e027252ec5fb103d29565278ac305a629d40618a910b2a117c2ab882914aa211c8fc8f390dae2cbc52b87171bfa263459b4a5595862a444148a7505a20e9457f86230ae2295c528c70723c90e964148a750a063be405083a50fe2184430a8b3f0a962c6c62884d510e63bf2527ca7508e647524dec09b0be614c2239c3010b2a2f7a169c595246e2cfc169830117bd0b4e2ca9237167e1f3c5868a7501862a442398a5705a6155c4de8809144b211c439885d16362d0430a8570937b48dc59f847314ae29d40618a910b2a117c56c8557165e20e44758b87218210646fc8aff0a0639dc06f854e90732b0c5488a57165e06c47a68f1721e621743d493488c8b000c5864473860629d42ca8dad23c9030e53a86451bb60bf42ca845f0aae11cc57f85030176387c5aa8a25133a138422180c31a4220e478e803d1951030e322859508e62bfc281899d1bb6289470f82fd1016117c4de8f1d110a32a4061803c937b165417e89bc88e7165417e8473137b2f7c8ea4473937a117c2ab864508e6165417e880b0dae376c5278b8923a9293e5618b41165e14e44238ad9163622148a3855f0f9e2c348818adf2402248c1b289d112fe2aac69292790a0e015a4decddb0d5321748ea464594ea47542ab859505fa202c924809f161a1a7435486a5165e117c5278aff1bb6211c1548ad910ea191442e8ac32206248c4bf89bd053644843f14a4f81763be2512c5032316387a3d2ced30f4902d605a8ef908e51e964e18f5d0e75117e0d483010b3a265c5ef9204835348dc0d442e38e0a49220d4ca75167e117c57f859d0f4a211c42e8b4105c62aac91383770fea2c9c382840b18c611cc0d442e3967e1e944398b1b10ba2d042ab8a25161a1854423845f15fe4c9c52b8ac305c615c483091e48ae32d045978a91259a15c4513ccd116f528962ce8d470f9e2894203911c8f4b3954924445f967e29d429c845f23c9190641186051a65117e561859d0aae2cbc3828e55050e418422f9385108e295c54892cd1682451c0d88e25105d155e3d28aff0c82289c2aa9237167e21cc58d855f0aae2b645768a750fea2c9c522ce790816205c607809b0a6d289e53a8641144e21d48ea4a278fea2c9c00c86ed158619044238a2716821e942ca8bfb05fa2a445228b1b270a4752522cbfb059e2bfc52281ab1f0a306a522c6870dda3414368877708324352512c595002e17c4761809b0035190651287a5148a19049244a459bae0062513ca270f4a20ec9248a3f8dda373c3204a27a0720062320cbc724961bb43438e550b2a19046ff8bd4944b376c00c4a058b2a00623d2d36d07ea28143d2858923ae285e42e8804940b1be47278513016a45723d2c5890f4a0c045ef8bfb1e351e9653a85890f4a2fec8f247a594ea1e9434391e48f4b016453a83f50b121e945e391e48f4b29d43ff87a5161a1fc43fa8b3f164e27660188016935f351c1de9257087a32823d2ca75158647945a085a5108e2a4453a82d1244e0ef43f88b3f10e600c458d861520460e944bf80a111d2153460d86570356017460b41bd802610f4759405985fa02ec02c87e118d6) (ReplayFast.packedGroup 6 0x29bc533921b0a06059490e8d030aaa34ea0b2ce290dc904f647688af1b561f94308862314f242a453d412182fe29dc5118a5f14c64c745208a6b000629ec42881210ad22e54536813d11de25ac3f387e919de29bc5338edb14c904f652f8a23000629ec4e58a62824329a40bf8a771482297c531931d14d6000c53d8bc50eee294451185790aaa04843478d6f027a299472e8a74827b1ddc42889fd132a273401a86e91a06259c4af896b11a2243c5b5889b183636641bd81e303561b5420c843d08a611441d284c9094e29845ae833502c904862aa8a690eee29dc535800314f6214435b8a5f263a29044fe8995139a29cc3bf877d0f06299401a86e91a06259c4af896912d623444878bd9117a226c41781e3027a3d7c449862d121205ac1f180db076613b409047838f0629da2bcca6b14d205fc53b8a4114be298c98e800314f62f143bb8a51144615e453287839d1a494a2bcca6314d629a4285800314f621444fe89cd006a1ba4681857912be25a45ec88bd0f0629cc3bf877d105e184409e854d12e618b23c1cb6b17b2298c0018a7b10a21adc4fe89cd0e3a36641bd878282ff0c140bf87c310ce29ea3e1c5b914e905fe00c830502fe16446ca880a82ff297c5208a63263a0c145ee8a710362288c5328f5514d215fc7998ef91016202405087170f8621f4432817f14da29ec5288a6b1bb2408a5eeca71144626645328f5514d237c45ff4867860a00644338a7114ea011c78d89990dfe2ffc725486780320c145118a5f14c6219c5368b9514d215fc76c8a7490cf00642c68bfb10ce20225e2ca23105229445318a5f10a22824538882d12fe23a461087e914ce43c45be80a114d22f248cc8a64941306c41ec492d834207fa433c8731e351eee1db904d16b517ae872871b082214ca2d0c13306550906120832a80db01b42d08a09176601122d0c06d14122ecc91b8a0900da2ecc5f8406d9c92391c504886700da1e343d187a1178a1e0400a805f0b4101b67238a0910ce24b4707884104e201b43c987bb26a60052036c867141220244968e491c8e2f7438b82ff00da017c2f54e0f9c8e1e0470790949cab17ec1414e51958e2a545998a5b08de0d02727c2711d7d1a9656e86a51479171602385c497e32cfc5f880189c8f39244338a09101224b47128e4705fe34fc38b4e4b94be24365328a23121a2902723ce0f1a7e298c7248a651c8e297c71288671c8a309c504934b1446392c308863b0d4a29a2725c8431a3201b2724ca09125a1c2c9244e4790ce38dc78d4e45907e20f41ca87809c6f462455a908d002938b616788089c4b28245da8e1f94ea383e3fa8d3f164d382e88e853701ce3692703c6870dda1e347c08c0503ce49d46404e03808e2cba700d0e714460b7c52f494b97aa37ec030805d039a4e1c4a58dff87ce38526fdce0117a92f164338bc49bab2c0c6e9c04715fd2f168958bc490e321c49c087809b971bec62141778de621fc17b81771b963dbc7c984e508f120de41b88408c3f3f2c151436f86de187a6e7c4bd200936de2bf8db69b9315fc4058db785fa3cca6d1c17f201536760bf88049b1313a461b42e1a49e100c1704d758b2a30ba6b9c3051bb935c6432887109ae1b226adce23003135564358d590f0220f26a7c1d126763a426a1c78f18661b4a6a0c6470c86005269fc0471e3534d621e843f1e1d34ce21e81089a4f21fc6ee4d218f02210a685c86d0f1a40ba008c011029e003a008d2f7029e004264fc6610cca12ac64f48d990ee236267dcef305892d9e5b38fca99ef1bc40ba46298c520dbc4174ccf85f627fa4eac87f13a9332e2c68bb4996f21cc0f844358dda1644205847b08fe10d41494c018b1a3002522cc8f0b2a291265ac155018d328e70382cc992716541db403180622f52647c5911ba931d60c181a298df1be42858512816b162405a4bb38dfe2eca635cf33080a319e0608ef891cb184461b4293881647141498c490d6a01344724c358b2a40ea613ca611556011c3f88aae8a8335e44bf8923129215046338c26982f176402a4c1390ca3fda5fcd08b22752fc643381f097d33be429940558c260154881421b85f6086a5eec867269522b62ca880a8b0f22b455687eb14c100e617c858700712f163c088408def345437b878d18121fcc55a863b0f0226846198d430d221b4c27c915a915b011c555488d9f6634644d08d2690df29dc549869915890dc6348869325b90cde2be90c282e721bc0b94001800222344568371066d040e017810301152eee7d0857f0ca52eb642e883e974f04643f1416585da0592032c06514e107b615481ec816b016405a48a5905222925cfc75917590206001808093a7000c4e94b8990524b225bfc109234d02562b78094901b214c4064421808e10824e2c505138927ce15489f296cb004c5b24a298a1a28a22fec1190bf92dd614a817496e3214c5f84b63853a31ba5b0c10f26e52d6e28792c696ab016c95149bd8a0a26f2551c5fb15452cb62fd8d548a2314445b049158a1e245228cc29b0a312c663cb8cca8a13141c5ee429fa192005a08cc507053d042614e811880af042402b41038206015a087c10f00ad03060608056812f025c02b4115822a015a043c08700ad01fe03f80568113022402b40838106015a14fc50900ad01f603e805682330a7c02b4085810a)) (q (ReplayFast.packedGroup 6 0x2332136c32715820a3c13686ce919b0c9c1c8838f002922f643e8fb89127018402e865a90e320a41548a6314e229a45358a51148221345138f9e90cf2204605485189262144971888490a3124c4cc888505fe1f9e01d84c88cbf1c142058bff01d239da314c56f2165189e0018017168d175e69589a1175915be2c891a3081604640c18c8088a70bf4456443f8d62060c70a427989c234aa051c301115900de281857f1a8a373c299401d81462cdc00e8b410eee00dc8eb421d97fe00620cdc6130c49060605080f7011500de42e88050aaa2eb41ae8d2b0c22201c55a806d1636000c5868a55142a26dc4f68a75006e2bfc329819909c20e241c982bb05f62b0c61386d314ae0ccc59792270b222b646fc91e3220600d4229403794ea2174711821c803b028c9428a55246e2cfc00b8b0d003a2a4401b818115fe02ac311853d125223bc90f8aed1efe2c6c5ca8ac31f2a0b3c53a8de90f4e2aac1ae93608303489c91b8b3f1052028c483801d008a388c5ff88b501a721d41824037a46e2cfc52a8045250a20a40518555270a2c6c2b785750ac62bb456c8aff116a00ec2b5401da46e2cfc00b8b0d14aa4a1405187770cbe2f4c56192271efe2c6c0b5861514ea1d645558037003a0d741c78391105e00544c188511282202c33282bb0ac61b4c21f8afe803b00dc91b8b3f14aa005c58680a3250a2f4c56192271efe2c6c53a8759155618540b5865f0eee007457f85630cca24fc49e892311e2034a00ec29b003a15fc28190db01822d84651854e81a70a6c57f8e851b2e02842d88419175203dc6a792b4806f295491b8b3f002e2c34051928517a62b0c9138f7f163629d43ac8aab05ca18540b5865f05522cdc3be877f142a26dc4f686b70ba6176c2eb87e70c4e18a44178917111601441ae833d119a36a452b8279033626444808903119e23844918941054e02346a28aff0ac6365c7d3866901a600dc22681808fcf4a140519237167e489c7bf8b1b14aa0114428809900761f9c2ba856315b215ac57f47e7a50a214404c8a57008a00ec4bf89231172028c91b8b3f244e3dfc58d85d314ea29545e98ac302d61f9c57f856b1a8a416456c47e7a46e2cfc00b8b0d250a1ddc3f3485192fe248c53a9237167e005c5869285244e1ddc2aa857f15fe1f9e6cb8419180a47923acd13f16e1197e91b8b3f1052028c4238bd114ea485c7bf821c8c9b29d4174c35d0331028e051936d250909462c68873101217ec13a897b1c1607c2051cb4100da1ddc8eb80a30cbe2eb41ae8836833329545868b1b0fce2bfa051c65f23ae1ddc5a08bad1a56217403686d702fe27ac613825107162b0c42882e90e0a2b6432689ed136e28540228a5514ae2c6c5488759006a15d40b5834116ae06c447588ed11a222f40ef80d9014e028c7a2819914e919363268b2e90a301145a091d70eee2eb469589eb0716217432f88510e221614182880890a3475c32682e90e2d19368eb8777168234ac42889eb1fb6217432686fb0cbe2ad4022921f060a2bb45dd880890a3197c8eb877716822eb41ae806d106f005c3f4ca55161a2c6c57f8a750fcf2a4492a86fc8f8716544bb809701dd0f5e5d588a3048e0f5a32fcb4123ae217432f8d692491197e8eb8777175a0e4c6138d2b10ba42344f5838906ba184403680170dae4c2c3e18ebb14ea27b44db8a1514aa2cdc56c8b2f14ae2c3458d8ac315fe26a46fc80350ace440c229c9251252248c487889b1c12114c32f8ea08f871c14593471b8d3a14ca31ec29b202a14146928e9f1992045428c85cf13f600547688d1a8a1b160c286909b0a9e18f438d41bd8dda06f23c1c6ed1bc11ba63748e730b96173c26e80148dd3044c5c0469f8fc214b2313c62911523d7c313462d8ace406a300ce8f135915e63f8813c8aef298c2b48ac50d1a1a2c34387dd0a66267404b92dd0af215dc35a87070e0a46fc6264577981e15da2bcc569158a1a2c34687dd0a66025c2968a630d3e202c18281a1175615de3f88ac68ad31fac53144ed901e47e403692688993102c382859108fe11ec26a8292894f47646a3437b8846159c6dc43359c2a1ac435681830f66341212ac3a508d1078e067804714a905fe41e883f072a27aa09ec13d14f229040bf8a77024229c43708a6314be006492981e314f60954669894f170e23bc4b3834114c21ea442388611eb6487212aca79148229dc53886e11446298c3bb8a7510be1d7c658912f0ba629b412a889483c700640f18a6b027a29e4090817f14ee288c52f8a63263a29045e2833514ea42b446c8a6c83c704f453c812102fe29dc52f8a63263a2904001817514f62f1453a90ad0eee1d3c929861b0d120b5a09ec17f210104860bf921b027a04840bf8a771446298c52f81e314d215a40558ca714c20dec53d8a5110a2282a1bdc37b14da218443843e38f0220da1bdca6914c6216c3fb86250ba6443c53a41e394ea04f4090817f14ee288c52f8a63263a29040f18a7b178a0cd452f877714da494c43b89870c0206ac4f98a60866b298c4288a410aee1fa48118a6712fe308490e87e702ca29ba0f1cd150f1a217c61e8c090c9e30cc4c39290827b04840bf8a771446298c52f813d14d2078c42b885b14ea29e453691a910a229ea0f1ca5f144605fc53b8121027a29a4477896b14c64c7452087e70fd2) (q (ReplayFast.packedGroup 6 0x38ec338881914ee00640c4814280b7016c08a85ce831330f41a58ac51c76206440d911d032e211c0018b45081a1d847ac86ad1d5e2cc4345818916721de408a8097193628ec30882e511b939763af8b3c8ce338ec40d8819252a1a24343868b0d1a05d408a8b550d69050e00180192436392428285f11c7647a41a7911d069a323420686710b1e050a724c0191776486a723cb1d16024bb43098003161d1ba628286e89c1f2af45ca8b149c0b214400c4cc7a09e2992608c33f1821140670287070a012d7e1ae8b5e965729a45328f5514452926444888a94432c9c0238b2a91f70b645bd47a7a4e6225a1bdca4d11f629045108a490f4e331c1bd4e0b993e296a316ca6914d6288c3168a649c132b4c3f68adc9be30cb46134a5394a61fb452d4c9f96062b747aa8a3c95ab2b5457d8b0b146e02ac2b3800a96bf4adc35d46458c8a2d7a4e6c9cd0c8a327a000c9cd0c8a000213bc645139a09da06bc64501ad37864e686451e8906ee4e68645037500ae322802a9bbb19148124067939a019a48cc9cd0c8a24625b6c9cd0c8a2db26ecc9cd0c8a3d7a09fc9cd0c8a04fa6e6c645139a3822444c9cd11112d764e6864516b922a632289cd115101464e6864500a101063228040911f1914447488b8c8a222a014c645005132764e6864519392e163228b849ab32e545114d5592fe2524491837b217628d265ac97f12462cbc1bd8a549873011c5484b638dc63162586c7f11481225e52d8a9516662b742168896960f0b3c3f8887113492bd653287f115b92aee7fa84b317892ae63eb8ba105210b161648cb505892aa63a184dd113d2a1e348869321412a16008854e851b4824413828d1755109e2c788610dba17ec50f852d084e3b9c1aa49f1907e20f491f89ea93c30be45b149cd93c2273235ed03f0d7927864f087eb13e127d673381a1175527b667f801893c327b402389e113e929fe4d590c293c31fc44e649ab8d1a1a2c5ee44758232006221bc6ef0d0e10dc61c86d108ea32040c184d90a1e3282446c7f714d920d61108219021e0414247804e8dcf017402f88cd051d1b3643c8dcd0031198e5868047161d0b6e85f89aa84f30b541ec41d784f2075c06783030b72295213cc6fb0d1e1e5c13c8dcb1f2201b44238f49111a37746b883de83af1bec347879704f220d46e586cf038635640d586cd083201b40018dd903ae2c0c58f8b11152a175c53c41d79bb201b437d87971f221a3c6e586cd08321b3c0d588350386356400182db15722c1c57a8aa9150e29ac0b58da103ae18441ae91ae85b7376403686fb0f2e3e443478dcb0d9a106436788350386356400182db0dce29fc5448a850bb205ac2b18665127e248c33142db9bb21bec3478797106a3e4436781c31ab206ac366841900da0b6c55d8ab70bae298a16dcdd900da0b6c6f08d550df620d43cb868f0d9e070c6ac806d15ee376405586cd083206ac4f0853e9bc3376437d87970d1e1b3c41a81c31ab217640cd91309bb31bec3cb868f04f24cb22ebc6131b4109e636682790bad36862b18d909ab31a3c3cb86cd13d645b48d783a10031355637d8555142e32a695e8a6c83af0b440eb4b578ebe2f844d14a158afa102c65f899c8abb1f742ae43e390d635546ac879307c527f602b804e8f370a6c7c1464593fa1e6c3228a1492ef140c2ca8e21195205344bb4a2787fa14b250ec43d0a1918a63778c8f0c521ecc73c4a15943a011c50a4a198c521e5c51349179b4200423cdc7eb143119163f889fc88b31a3c3c2873c80631d5430d868f008e245c555898f00622dbc5ab801880631d5430d868f1556263c39e8b6f0f3600c40c18a0d00b61912018c68f0eaa1ab436884590061373e6ff90a29b732c346cb8afe8bd31a5424c81bf22ee17a26d5d105186517f635686af081a06740d085fd009d36762c68bb29a63190469848db91b602c26ccc49907492b262118ac899870fb43d983e719852d7e4f889bb16bd0e2e41f883d07161e026cac6890f0e1cf26bfcce50a6935be9b789a09aa3101428d8b409a0f081c0c58d0706191c6e3ee871a9a9f0bfc6d64d3b88461502322c6890c8934be88289111e163c145d74d1b87fa0edc2994cc98006072a651c1150659313688285f31a5d2d5602d8b551c66173a61ec6eb02e903166748bc902ae0312619ce930ca617225fac6ad26861dca320cbf1222619025f8cfa5103d041e02d81370266041c24c808a8c6f179c089863719352f7604b8532978b004c34b88d8977717c44124b81849204cc0274b6b805a20925abc50500061f8c0c3807f1d8614cc4428d9c968304243f14ac1821633948dc8f589543016c08a85cf1d9e1ba2354c78b0e7a084c6a844f3905620b43548aa0881313cc204847e956b0614030892a95571a2430d8755131e1ab46bf8740951f1c145fa4a6f8e0a21cc00f4a278d121c1442887551891282e1d287e28a271be4281851293e7101420e49cb8a0e14c4296809b16d22a3a4dbc9b7164125ee423897b1c2e26de02392169323037c77c497b908e385c59042ed82d60bb406c497397f6347c182496b8afe347c79945eb8a0615fc89d854f02ae17aa4b4c0970a61233e692829b13ce046411088d91182233a48bc873131a1402484c151001d072e0e58a7a920f0a6c25341cb83963c3246cc73d0e82137c24d48cf9abe) (ReplayFast.packedGroup 6 0x1fc1668972912b1ddc0468b47163e00640c186cb25ba025c2a78a3d13b647bc2ba8c771a4620aa441ce2f0d0e1b3c0c1807f0fc5213e5e3868700321dbc3d9809b19ca1b3c0e78972866b1a1c19a46e58d0e312486e8a1921e9058e3fc816324351a7656e8b1f0ae616945818ab1257e46cc3c68419169d0e661cc88d48b572b74581842d16c6242c74b45a981f609da2b0c40d080a013c039811d1491059634491cf0d65058e3f592531c521fac00c816302ca29b222fc019081a130c33c8019081a01340258c8d074f14dc826811882cb3f6453a4163a4a61fac240865d02c615842b98a650032449c2aa87eb081639942998bab201a3d6c534845f012d058e92987eb0ff2120400c8163224e29a40b283a7081615f476491a30a662eac40b900d08be025c03f92dd14ea21e438089f5027a0c247cb445f885e37921d3c1650fd6117c1d38615215629ea0c8c0190d124b6c39d87411632315c3ce88f903223a2c5d5823d1d12101462885250106153a1d3c7eb0902494c0b18a65074e05944238a690b5229cc344873b0eee29d442f88790d3a1e1453d8a7110561b7c4bc45a98fd6058c1d3816514d20064893865d0b563b343f58a7b14ca211c92987f90032221c34e86e514e21a1c2d486eb0d5a2904677895f17b2008497f45a9a4a600643b08e2f0d0e1c0c35681a1080a2eac2d488248dcb1b7c4bc8d788d3b1fac53187f900320b3c17886491b8e27fc51180bb19c21c0c2c08e21237e138452145ab8fd642ac0b2c7eb24a638a441087eb02c6494c5348019224e19740b2840d17c2298c42d881f0fd600647738a6124a610345f0840508160cc44c68a730ba62eac122869d18d21b5c5a087eb14c6265422f8a5f16960d7c3fd8961184223246e685ab061d1a7634e920914e9059619887eb003205945f0911d14c6298442d881f0ba62eac124900d0d6a1acc36b868b0dca14cc73b857d14462994246889506ba0d94308884114f51b962e9852725ba025c2a68883144507be01686b282cb301c00c41638fd629d400c8c7f0fd6494c22f861302c6248c61083a711ba29ec4278481003214ec20c8de5128620945d581ef14e2413c532870113ea29040b2921c83df1fac00c8e2f03de06843728a4092871fac53d884f08be184c92984810032250c2d4840d09861d8427a8cc714e116a619887eb14c629ec4ca925308be169488e8a6126020d944be88c911e20c3c18685a9040e3274539868911b1250e1988a6314f6265400c85d30c06206c88e898d14c24c04539836512fa23244788911993a0c3246ec7eb003229d46598cb1175609247178a71209e29943b3c7011ccd18de00c8863179e208412ec60317c107be3fc921d0ff62d4c324416382c615a43f581ef14e9058e12e845f02c6174c42d83a912fe184c92987eb090200641d391c919624c0453d911d10561d843bb87190b871a2439d45a388161a244a1817884bb058c2e992530fd638a4412416390b624fc22f861324a61fac24086650cc205ac25184c702c6288a0b4c40d0ed2130a0b1c85b127e184c33084e90cca05a449785b101ee058c3f5825d0b4638a400c8bab075225fc2e18a7b25fe4474206931a8b8700645d58cb114e9168e1988995045a09341a6823f111e29845ae83611b9a29cc344874084bb1fac49f885b0cca05744ca866109d205a40b1897f0032168c116876b111e2d7412e8a7b196629d22d1cbab0b46303c027840d0985168e04d813889b70c342d48c9c891b05ac1788c1d1a05117e3f584810722117c2469253003214142f885cf01ee17243088e93103e136c20684c31eb21f3c8c584d71d1e160432944db800629ec00c85f1103e211c5dd83312442447453192ff14c20d94718448d8fd629aa22fc391074f1fac714925287231fe490d4385822a2d5215fc70913ea090665f905c83270a6c0c98014820f090408380130226141415f85f1002e3a4c64d8b55091a472c1d3911d0ece20921c0c5051a82136c89d42bf82223c6a120c1070a0a0e1424c86951d26441410c9177049a3d0a0c9c3912569038e07180df0a65041e0888113020e277c64d410783260e94282815902ae24440838e92832714141d2805f18e20564089832f16c2064c3f141118a0a0afc08882410701041e08983291e1612441ac8107009d0906120845f16de06fc10c9104848310143458013057e04440898241074e170a120d34319ee09021d3c01300ba141488282251d2614d47a1848d223a04cc891835a857f044c02e850520ae0afc88285c31d26056419c85350702123424c804f044a04cc7a14381a0ae10745b043398a0a101420e91b8857f044c2828339080a0e9420e82bf1e150ce6282905702260ce478587df26861c1c120c2b30d6609341204339822614140ac8c9b067217c491c4111822605642e185050222237419c81750a0a056408985c30222237419c8cf70a660e441c08c9b02aa052c31b83a70ab616fc2d148dd822605642e181550a0a045c15f840508be0e94013808a8b4714942ad85a2874f2fb4234843d0749044608983910702056464d85c30a0a149c295833902ea1bbc0888cf7007a0c1c1d341118a0a044c64d85270be641341db841d02210ce602f934306721a2c63846718d161a34651427985920b1c0d58b5e83132d1453b8a9314764a141ba82788287)))) (q (q (ReplayFast.packedGroup 6 0x146c4c2889b00421d966138ea314710ade023868700323dfc01d84c9060a0ed43b2857f17aa0adc3f147658d0e00644028c63080a469232fc1e3005d189600c8595008e102c26480e90c1314dc2998bab201a04622f0c65f0991133e017880f02c64a4c51080472615131e3018765080e31f2251cc7f1679113658e86110c2a32ec58740998bc22882017cf1b013200bc84043b58232140c0e7855c870f10f46f24181927e24f449188f10a7a06042d8437982c62cf21a2c3db02310cee2818468805f0264017838700322b5c3f886d714c6288c1bc8d9d14da21640b580510aaa16442bf8a6514d21fdc1a18a5f1826072c19d86650cd2174c2ec844d14d614ec491897f13124bfc3bb863d137242b21a1c859172a189453d85d9000629aa19dc93f1276248c5ec904f131229c43bb89b884af1fc43fb8a6900322b5c5118a6302d62164409833b0c4a17b43328a5f14d624ec14d850519922f6462b8d2513121a1c856405180322b5c3f88a2314c63674536816b10b226540ee880b1c7e34a41678a5f14a2072c5ca8a6900a223a487880a1175e184462f8983130a250444d83b50766363c1a18345102605ac65686650946131c2ba888f1231014642c890112fe0ed41d9836f105a133c12b834300a2236a2f6c01915ae288c0b58a690fee066c3328a5f127e44cc4918a65220614ec3048a70870f1fc415ecd6b14e90a26343801905fe2ffc534896503962b5c4cc80251a9e155465e81c913723ef41c382891aa227147dd87770bda29aa017c0990fe21b5c00c82bd0aaa16442c6857f0b2a00bc53a88dda6f629045368a691446297c7008e4b0fee02ac6608a7112521a1c5ea88ef1af900be00c82bd0b1a02643f8802f14c6220e42c8a6c805f0af404c87f1005e072c53a80190afe16443f886d710ca290453286e314e21a1c5ea878d087e2d3c2028a7c80a728dc5858a8d0bb2066a017c2bd01321fc491b8a6300321fc42aa85910b1a15fc2ca8a410dae29b45328a69144604f43fb86e302d644345388c270d0e2f5414d84a7087e073c53584050a52146c01785d9083219940298d968d9f2b343718afa886b03a401d42bd857a2ecc1bcd23701310af604c87f114ea120404c84350fe2006436b8d290396201443f8943080a103440582cf148229b45328a630dc629c434380db0f222d3c36783790356242c02782bd023214140e78a6b109e297a15ec1ab059e006429885f3025629ac4278a5f039e0af2427d02319a2306a06dc80510fe298c5328a6d1482006469481cb080a202c1678847109e148c71788830eee23740468019012e4b74511816b0aea00d406d88b717b220ac308854d0fed250e36b880514ea29045328335125b1b8c53844358dae202c3f88019081624b45388629086a156c01d86e501d214da496c7f10dae29b400c840b10160b3c35b8a75185634a453d83690562140c2148871227a297a1b4c7f11a5229ec6158a631482006420585051cca430c299899d220a1f7c345868d00fa1dbc2e880971cce1844511898f049244346f840998dae058c2408019168602645998f1b06d22014423892d14b61b8c56e8b3f08163b7443e8c2b1d5e2d1c58f92731286141473290c30a66174c345868d00fa174404b86110076276c6c4847e9287006456e840b1d5e2cec0b18b4318562b1c402887d163e3b745a38a79108e2ccc4df8b11090e12141d7897f11d20ac42818429160600ec6ee92b2856300642058e6521862674346876f0c1a0ac4733492d8dae3c6c00c8ad71c7e24b20fac40b098212e40fa8e66841f201443e820e86d3058c5a1809916663c6c4df80190aaa16442c6857f0b2a2b7458f8b03085a28f43718a5b167e35ac5638a7905ca040454a83831592337c0018865116e0d741b48b112062175c047883f0f0e2cec2438485170904066b58b03163e006417d8c13168e2c848f78adf06ba3c9c034829b0232315c2a08b3a81333c6c0b18b430dae00640808ad70d8e0264496cd4f167e2ecc107cd29041d1f06123892c8d8f006456b85910b1a15fc59f8425804a1a1c6b583df070632f46e587c11fed0f7e34385b910ca1e347038b4f09aa0f7a1edc1c31ca5040653c86870dae006408085550b2216342bf859517aa10fc59f840d080a14a428d88c3180a27bc3c691ef005e073c0c186c707061a0c5bb87b30f6e05b41ed402f93de1a1c7598f23021200bc7388103058e1dbc40084249187296c00c859115ba165451e80350afe2c0c2c68b1f0aaa106422080611286074c0848e71158e29f4423880110ca2d1c8f7853b1252248c45f897f11860bb24a1c1ab16062c7c0e78183152a249c6c886190c4e2ac2080ca790d0e1b5c00c8bc717f6211c59f8bb31a3e34a43b08629163e2b1c5a3803d066a101444a8791169e1b3c0d583791216250c02781cf152a0c1482389bd11d204045884943968e2b1c5d98b1f14f2006408c8531034636cc882812b026211b415e8a95060a1a640508838857b042415e808a921701245eb824316ed1e4600c8bc7066a1014314876117661a1c3d987910f1e38bc4858de70306283408c8b40921700642818d4511ba068c8508049175e191c306489580322f1c19a84050c522b746948d1f1766211c52d8a790d0e148c4278e2f11061e3c44a8bd50742235446ec18721b5235600c92dd012e) (q (ReplayFast.packedGroup 6 0x3c42058405010e00c40108c27138a3dfc023881281e3120401889c50d0e00647bf80470d5a4d0c3588c0f0ed21d545d5801d1fda03c40a287e30a6a267422f8b810aaa37944118419108e21740e58b13105625fc4918db8828b1a1c3f081190a0e06740c18de71332291428a830481e300647bf804708a603c41da847d0fcd03c65e9801908a61a1c9a18bab008e3ad48d28c23004a379470a82f508760bec0e486348063058c949921b0d0e00c472e86ac8063058c949868724360064205840d080a021c018852b000a04cc068ce5d1049021e1da91a48063058c94980192436102c04381190a0615740c18030810f058c078929300321a1c90d87e30a62021c0c38030810f058c5498145158a4a4c00c8021155a0d7c53b83330d0e1f8c1e1840d2436001402484051376120404385cf161e034430d86af167206243a2848309b60c3447988f511d225544c58beb0e4d03460b18a93028a2b14556835f14ee0ccc1e1929300321034343921b000a0124202840b137612040cb86ab103e434c4238b390312120c26d830d11e6232447088e911fe0a9c98a898b076603440d58a3b0b02379a078c163252600642058adb080a10341fc8145158a1a1c53b921b005e18145d585fb0a3e14946078b1d0fc600848d286af18d2009c5568a930342211c041835f14b20c1c4ab803d01e2106451d89c91d423cfc74b414582c6051490d445f80321ab49a186b1181e2eac0c38d7e87c3131c59e414589460062018cea5167900be0b1802f099e00c472e814485eb006408c89b9209246920c4cb390c0a0f842438ac1161d060600c87dd0d161a343508d7e828b00c4267802f0dae058c00c8145167a325c40f8fd90c062eac12482451cce48220a2c03102c62cf40b18031099e0bd43448b3903022ab400c802f031217ec58e85f1161e206c0a28a7685eb058c0188181155a006401781890bf62c742f88b0f103629dc26786d709021abc8e78b39167a051663f8cb3158a2d1419981448303006436b84cf005e06245d580270232058c018881b0c0a211c240934d1672286400c85fb163a1b5c5d580270be22c3c2e9868b0d0e2cc40c08e670d6a2b6c2928b3d18fe32cc5a28615075e25fc491904f160246fc05080c110dd06063438b310d161f7c00c8119163a1a8c0d0823d14b20cb4371807d15b62cf4299857d0b2631fc2aa8b011c8e28ec562818119a906264238163006229dc267802f0dae120400c8189104a0cc488e834b028610340b48ac5161e1ab435a84e90fba1a2c34681970a6a14b404680970aaa19e451d8b1d05ca05ac15388e3128219a42d3866a8313133c01786d70902062434491cf0c3506260b18031155a211c53b84cf005e120400c8b39104a15843ee86871662062458780030b9e4ae45a280f71eae1de42068e2717c22b120c4c1630062133c2b0868716621a2c34680730fba00640178b39104a2ab442389bb0dae120424384850cbe14d435a852d012e4b745c0802d0492155451d816908be218c43c83bf034613a458e8b4505ea3474549818902c22e1232fc1630062133c00c802f16722094198840d17c22b1459e8cb110ee2d140a28b1c8ac30064017816300622ce44128331099e1b5c356840d000a2f8409491b9161e158458e8877167915860b18031158a00bc0a290631689136e104820d0ac105160b18031155a26ec1b28b710c2a25f446488f109b64a62018c4cf005e1b5c00c8031028a16442498cbf1cca205c4fa4145805e133c0188ded00322b5c05f86d71efe011c32f8943039626dc0a28c2713121d5400e801719f22c4c4bf898511d2226c90989190aaa38fc452855f12e5246600c802f0dae3dfc4a181cb028a309c26780311bda2b5c4db865f008e26243aa801d19f2261444d921312fe248c05f80171626009448c893f05f62cbc130c687197a098469e4989828a309c00c802f0dae3dfc26780311bda250c4db81cb0cbe2b5c05f8047090227145898eb912fe2614491889b2426246400c8e3f0aaa24fc59786871aa21e0a49fcc4515fd051649f8019005e1b5c7bf84cf006237b44a189b70396197c56b8025017e011c24089c5162627fc00e8989105641ec17d829b1c7e25fc69e916311c2248c53a81c1165e04645d3868b028a236c412911d081a14d404682d305ca28cc5158e6b220628c20a2c29b181e1dac40c814500ae3dda4c4c02f0902133c4e289889433006435687e3080a0e924ffc0190d121d543568ff513bf101408c8a0a938b006428285f1002e3a4c2e78c571cb23a2a4c4c019005e1b5c7bf84cf006237b44a189b703962b5c05f8b13138a25fc4c488e912e5262601784cf0062250c0e58019017e2b5c32f898912f127166f680472281262600c84cf005e011c36b8f7f017e37b40cc497994be3564534497394662bdc54480ab153106669668198927f006401786d71efe133c0188ded017e011c8db893e928700bc26780311bda006405f86d71efe011c001885d127f35a43d489199026309a46dcbab0a4a4c4a447caef14bd204e53a92e10331197e6f682b88063006401786d7008e133c01888750926388c40291e30d0e2f5421f840d0a4a0ade5f088228063006401786d71efe011c267865f007613248f18b1b14ea1a1c018801d002e2b0c15b901717fe202c423885d17aa072c589843f1056) (ReplayFast.packedGroup 6 0x2d140b481fd0662486c0a18b0f1376006458e8615105625f446488f101c2174c301881b17c244744c68ac5155a2ce41b2891081c312040b1803116624a4c5a28169163a07f490d881f02ea00bc0b180311662050c5878615105625fc4a486bb0356006456d88f71602140c949921b01c22b145f083cf07a21034101852d0a6a03ac01241698eee1de42e18b3881c3058c0a18b0f0c2a2b6c53b9293243600c4598802f0902006447b882b160225fc4c185031292250435c86bb083206ac070845f081a05a429684e90aaa1604334816b1475117e00c8503223a013c55681330eb230541edc5811475038600c8249048a167c0ff802501c22fda1c3c6031756206c90541fd82c62d14949921b02862c3c0188b31005e00641c38adb07b618145d585fb181e068458e861506f21c0c1458b7711b6186c59c8779134e23dc0d58b0103fa07fc8df80e100490f6e0b1929301a2486a1c3c1632526486c00c80d105131c243028288852b1c247648a150513303c4fa425d988e2092125c1b1109d06362818ec48313013463041758e062cf20a1d21b02c64a4c24080190a0a17c42e78163006205d459881890a6a10340a18aad1cba00648db884714ee03dc2f88003168a39249108129158a001471386890ef22ce20a1c5f10a0a3c4c0a141898a0a17c42e792b9024e050e0a18c0f177500c60b181890062378c949418980621bb43798e1e81e30064410825d103d020e8fc806d1e9100c607880310032020c65480ef8b1a2ed48eb408381e23c6c34380310902006432e80ef084a000c28287e3049631bc0e5857f17fe0e1c1de82951e4a328416782891c2244149a1852b010634148eb8c4d0f21020e78d8295184e00641c386870356063436580831216264c5d7801d0c2206244bf88e920b62a42125c0f11e361a1c00c80ef084a14143f180310496117c1ed91d688bf00642b78687087e10140f38289208910966d78b1087b73c6c00c856f0cba2b5c6b581c907be10940e582bd8fe20512125c0f11e361a1c01884810032341415e862917aa394c6f3824b174e338c61687b31ad10af60788f1b0d0e1b449ac80ef0cba00c42408019167e1fc453580030a0a30cc428910524ea4d0a144c01904af0ed45a041e780c201749c340ef81e200c424081e71246095c8eb85a50cba3c6c34380190c5200f41448e230a0615fc5ff8469070e0ef414a886510fe32845a08305073e34d45d7865700ba053482280ef107223540c38b7685133c6c00c86290b4a19743438bd5087e0a2456e8b031562157c29d8419180a09bc1478d510a36410a147cf1b112a1e42144c0190c5200f432e87f10bb2117c5328a630fee29a42af88590a7614f420c80a1180a1ddc3c681cb1056260c4a0866502ba05ac511859501b603ba12bc1e7124619740788f1b0062120400c8ad723ae18a46b5828907be109459087f10bb2095c51142899e3600642bf8ccf00a2083a12bca690ac61bf42f68a5f0512298a125c0191e362b5c32e86870c5235ac1ef8425068a072c3f88d250289079e32e80f11e361a1c0188481003225d4125856f057a0a541478ad7068a286401087450d62079c80b8dad108e15548eb8d6b084a095c2ec8814851f120401880f11e360a5400c856f0d0e10fc0108119076a148c28d8183039a062c8eb8f1b003210141d286871a3e1e446948b77180a0a3c93a81290db20cba15ec0f11e3600c400c824b0ade25fc480865d0d0e309c15e843f07b61fc48eb845f14c62dc40e58d2910ca30243078d511a32268222fc019186a21fc68f8e230aaa23721edc0f10062092c48082bd12fe475c53c8f1b00321a1c21f8405184e169432e83db186a39c443f8d1f1c4615544618ab10d061e3460243db9e361a1c00c8ac716e2072c69485b90b2a354418242bd9e36006456b81c9057a2cfc3638d6b041d0af600c8ad70fe20af4844424b81e200c412583db08772c3452d43db92fe3c6c3438d050eee475c32e8d6b1f022c8481481ca852b1a1c00c85030afe0e1c92b424b83ba03c478d80310d0e34143bb897f0032475c314878d17aa072c7118615048f211c41541898396491441540f18062203c02380f1032d010e00c8f7f154e0ecc33a83c3100e323c012843b059e119c023830507b6092c1238823049a010c0d581891a620a52021c04303fd091e23380190be22eac0c48247143510ee16784670032207c41086030be22eac5f081890492091450d8304878719d4553846710ba21d40e581450fea383c51a43b39c4602fc0698bfe85030a0457f4197832e29d2151c2a314e90bd625a913300490a8e4078196831306243fa8a6b03f2288a0c4ca3524de06220cbc7f5144106265848b4d151505164bc8a6281e300c4023848100321a1c4e280f10816101404381450fc20464281851b0aba0d140c58a17100a202c0d581831556072c4238875059e1abc00e8819157e0f64548414580321a1c078840b080a021c20680310fc605142ca81891ea600120c4c01908162b5c01e8595100a028c20286871efe18145d5852b102e009c04189570f860a8c02f9274828b006434380f1081610140438031028a18145d58525181e201440586af10ea06841824145803203c42068687006200140a2887518f5051600c868701e2102c20280870062051405f830517fd051624080190d0e))) (q (ReplayFast.packedGroup 6 0x25fc4a48175102e06640d6c40b13323ad438284290a6e32fc21a417580f203440e581650186211c02380f1006212044e2801901f62c4c0b4928112fe25240bc882502ea202c0d682890992189401d41ad80f2072c0188b13250225fc4a4801d005e06660d6819194aa2b642ba920082eb01e400e80310e0a1c1c52b8aff15b22d8c5974169818621d44e2801901f6011c34487551d16486439d87411756138c10b8de502322d040cc8a7482cb03c4068848100f2271400c80fb1626011c018802f02ca05a40bc875502e905e600c80790b2215545898031005e48020b4c0190b22155402387fd131a48020b2c33101e203442408079138a006407d8b13039605940b4870703221a244c6913925b605e439d8741108e1ffc2068777040e23e4415911d174e25f461388c91a0e1704186419180f205a438280f101a212044e2801901f62c4c0e58047006200bc00e8a750322180c5f0911d242e4b644bf89851292226c56181ad036701143b24191808e1c1400c80fb14ea00740b281cb20aa485c940897f130a252444d8ac3035a011402380190eca44741a7840d074e14b20b4c07902ca03c40688481138a006407d8b130396011c018802f100a211c43a881b02ea00740c8928114ea05a44bf898508a6252444d8ac3035a1d9488e840d0a5a1f7435641ada5de2bda0c8ceb50fba31220b4c079100a21d442380d10396011c0788481138a006407d8b132282078c0b441758d124b6c3a0861b13fe06120b4c03112fe248c97441658032436440c880481f717ec2c688731efe103c86c891c81e301e40238019006203c402280fa82873d0c32b40fb81f215fc2818f3307664c1477c8f9b09f903e605f804714de13242f0803a81e3006405f804701e22664537913d099103c600c8503184615fc5e680bf007a03ac404887312ee31aa068c079008e01b40688b1a81d703c42028db681a301e442e80c3008e00644c6849301a2367c1408079003a00c40178b2f14aa2bfc7f78ad881a301e40238031165e00c403c885d01c2006424980c3103e2eac124804701a215fc0758ef9237e1aca075c01900f203ac5fe857f092600c424085491bca293c078c5031b6e308c63340eb97f22eba068c0d11ba601e2068c03100f212044e2806d10ba038400c8493131a1ea461380c30662174c1cd8bab045a011c00e853908420d740688acf14ca267c55986131b9a252407885b111664a3a068c539005e108c2af82811a2501e60b1921b2526034403c816481c3218c07c407982c62cf40b18143161e03ac59c8483090e486c0689293003218146078637158a2eac11685d300f2251c46489bb10be325c3d4833101c22ab2075c16324360344949801920c6263203cc0d102c64a4c90d8143161e00c459889bb005e120400c80fb155a01e40b486051756303c11680f101d505a60b180d12526486c0b2c433167903ee06881632526486c00c90630f5101e606881632436418c03c40eb96721a240b285a30e76147c56d877703224b4a03cc163155a034453b92932436050c5878031166200644c68b3901f22b1403c80eb0b62174c72e881e81d7486c0b1929301a200640758e5d225d03ae308816314ee2ab490d929301a203e4562833301d600c4598802f00322c7472390fb0a0620f41ae877725321ae4464841911fe152c6b283da8187006441080c3104503e600c80918c6e303c3028c7a80f324cc462892f090a121c0b189bb005e120400c8333251e0c441ae836306be0d8410682090e462a4c13b86450d721aec0488079083206ac0508de502120b32075c0d102c629dc949921b02862c3c0188b311376006442387a9131a2ab459c8487090a03e44108637103e0cc456285d3175608b4075894701e203ec2d88933118a0c44187820d04160d8c1d6864504ee024409140fb81d6251c00c80d1243603e489786370476058c4238031166200bc3088e4721f62e3c281883d1c9e1ddc5dc855281e3120c243802f01fa2db407d82770ef606ca075c0192436211c0b1929301f2207c5d5822d0ba6034431b8ac510420cc40a18b0f131a2ce424184870f522ab44dd88c901c30384186831106c60d842d440e191e223241068c9d16da459c87d40d182c64a4c90d801901a2211c0708c0f0ed21d7c30282b7136503864238019103e03c42fd8b9681a3058c5a292932436050c5878031166200bc240801901c2034456d80f902d223dc580850302ea06b45c38981105603ac22641ad8032140c0b18a59252600c4598802f0902334c35c86bb152610640d58de519c2308c08480c11f2e0b341dc830882eb00640b180311662034456d8b45005e050c58784812526038452c80f902d223dc580850314ee486c41285fb163a0de430a8c7f10562b14175897f0496252454986b90d7610640d58c231bca3384060810922fd03e60b192931cba486a068c16301c229645a292932436050c58780311662120400c840b02f22ce40ba80d10ef2120c242848702c626ec01784810032174c5d585fb045a403458e8615075e269c4bf897d035a252447886b90b6210646f280730052222407c888a82eb03840b192932436006472e83791e9e1c043468e2b1ccd03860b192932436120400c81fd1cba038438482bf1cce0f845c040e182c6486c00c80e101d73f6459e40e18902058c0188b312526) (q (ReplayFast.packedGroup 6 0x11fc14e8c910ee50a76356847f08f61d5c75b428d8d121c1c2b886af0d5a06744ef40b5a0c2162471f803d12ee02d2144d13d050d0a0600c87050b22102c143847f0cee3fb212bc6870dfe18a412b41c7931e314a0e1c6e303ed055e1c9883f09ca4964501815702a641da0b4c6ed0d0e35bc3768a9b178e1a1c6058fcd1b7605a46fd81d3208a10fc28d90da830310943fc8662806701b4023838919d62f2c5d6830b13d6151c137803282d31a1c3768bd50da227ac6444165931a14020b1c3f707490526030805d0ca5035e3438f4f01ad04063438f610d5d03ee478892081af1d7c43c87610dd62f845ab828c81a31bfc46e40c785fe259202ac7ed13ae2af4584885902d60152061c281163502a67388b3e814b011c56c40799b3a2cfa028c2c11df100c61de81c3038e18e400a90a1175d00be05f91d68053030c78d805101864cac07d80c300f200c4240801900521a34611829d0a0600bc2b88ff525861cec96d8741239e062c49386b3081a148c28f804f00f60bdc1ab80a5059a3ebc0a480c6814b03443ce839880f70a74162402f803201e40148c230a06059407d80c3006200bc08091d700f200646ce80291846140c0b280fb018600c4017807300f21bfc00c8d9d1ce200bc01880c301f605940148c230a0a140c03d87f10db6219467a855501ae05e42128ca914ca29a45388a23014a1ddc309893680f728f45998add16762c0c2168b110ace24c40e5806d00f61ddc00e8e7118261bfc43280a88053059407d80c300f200c40178481003204640cc82eb005205a403986db23ad01ee51e8b3315ba2c0c5588fee80e732a40e583110fe228f45998add160649cc8f78fee805301e407d807b05121a2c03984810062059400c811903320bac06182fb08760bdc01785550b1a200c4008ca901ae072c4db802906860fe418887f1147a2ccc93985aa805300c40618079003216340b291d703961a2c03987df023203ec01781630ede060467285f30256022c589802901421fc403282b681af030c03c80190b1a32a421d816501f600c4017800300521fc45328a6914e2288c3fb8fef14ea1ddc054ccf502f100a6061842500f200642c68ca90aaa059407d8031005e26fc51e8b3316762c0c06b82a3090a121c054802886871ad40d1804d048648248eb428985f6006408c8b41080a0a244018e1485d70064344857116821cec6f284e3088d01ee00c803100f203ec0b28199018600bc03d87071c7e040434485711aa21ab2080c0191c7e163465482eb23ae04043f8831194ca1fdc0324101803238fc2c6855516662b74216810085d7006471f858d195215546b488470006304c4348425003a0bac5998add16062ac46f742eb8fe217642f68a6285472ccc56e8b03156207da03dc01900f2030c03d868b080a48e470a407b81f60064018807902ca06640848f97014204645a08689054601ea15bc55500322b3438a800b1a710ac6197826725690a8e03c80190b1a15540b280fb018600c4017843b195248e440380d70fe229943fb8a7510ca019206bc16501f6030c018802f137e28f45998add160610b453c80350a7e3c644928929121e22fc228841f07ca035a03dc0190232202c144810916824c147cb807b0e350a2600c822d880a2a020ccc57f18d5059602880fb018601e40188481003216441448a95226600ec0b28493132e102c382884705ee11fc23d828709d210bc2818fed045a308c2e98677122a2c7c4ed8199056218443139273186d0a2603c8051018600c42408f1b0fe200642c88493132e102c3828a5f1c7e44f423f82870a063fb44ce86770972066465483690c190a1e205847b08fe1354224842921850146061805123ad09de7cd8ef8845b1a242b8841d239e1aba0bac4bd116217aa028c175018601e40288d6b0875014615480fb018601e4018802f0032014478d8d9d0dfe0f2465481fd147a2ccc1078b03070615542c8800310ca10b456e8ab11e5e337a0fec7f114c6288c53487f7068501460618f1b00f200642bf8175055203ec06186ff041e014421d417581f6030c03c803102ea07f411687f114c600642b28217165629c210bc87f0032159410b422d803228f45638b330aca21fc56e8f551606085e4b58e231e36103420292ae83fb030c8eb4175818605d48eb4199899200620bac03100f2030c07d82a903ba0ea40ba417990ca2e7468684d722e105d600c8f1b060a04f437f899917fe1fc41d5416581863c6a07dc0c300f200642ca8f1b01f61b6c02240fb806201e4061802f1e3600642ca828701f60bf4180817502ca10ec0678481039626dc8eb86ff02f21fc45638b33152a37f459d8689124e15c469691ce82f3072c1678a71134a29440d883d90eee1c642b885c282eb00640b4cd9d23ad059600c850300f203ec17e80c30b2a00bc0188f1b050e10ec0678ca902ca06b40ba87f114e226945328a690fee05a20bac0190a06141456e8ab116662c0c54a81698abe06c40fb41658032030c03c802f00623c6c07d859502ca03c44024165803214140c4851f0a061f7418082fd1e36165414380cf108e1ffc3568571268221940e58b13160e279207dc07901863c6c00c88ad01e31bfc02240d1a0d60e8a061c079008e0a8c03c8047006200bc2408019138a03440e580f101f62c4c0b280c3108e05a400e81792502) (ReplayFast.packedGroup 6 0x1bb4600894a822301640f1887303e20062054c57f10fe25ac0ba8804812b1d4410c81150e7e146424b801480f315ac6748cd90df219ca038c18f0c96075202ccf1b00b201e494f405981520164581809515ba01c45a38b1f23de2c842af811107064a2c0fc8505043a2ccc216820f0536315c59d92730a8248f417d897f14b61b8c770420f80b201c40548111147a2c848f78ac7041e2d1a10ec1f9015204440388059070628f459091ef158e2d1c3438907041f309c7938eb9130a226c11541f980e2060494580a9022201641c18a3d012a2c7c6f98ac7168e29e43ac8aaf053607e43438d5d17aa10fc59f840504ad07e60388181168e016458180a9158e2c7c0888a3d14f21d64557928b0706025456e855f164247bc59992bf124625fc91e8b3b0d12133446741119be6044454a8453003106f63438d5d18862d4c23e8cc3021104466f9811114b60adc00c411181522b1c16c81dd055237cc58f8059012a01c45a3811116661a1c51f8bd5110a0cd40d58b65109e079c5888dfb141a16544de8b76822302a456382d903ba01c45a3836b0552016404a86b7167e225c3d387770d12133416b89268153016404a80a9166637cc59f8e711ad621fc54a8a5b100e0c0464f40a980b22c0c04a8add0dda1a1c0548a95041e296c0888c011bd62bc453c8bd51c0228f45ed81bc8223083c52d80a9152a1a1c3768111030201645818095163e2cfc4ea8c3517aa380451e81ab03f1083e6b58b3e82232cfc10e8b330d0e351c1078df3014628f402c8b03012a2c7c03891ef168e39c46b58d27152a29e45ea82cf015606ac6d082af083223a460289ef12fe1ddc08892a7106508766a38df30146016404a8b3f1ce235ac1d5420f9ada30020dec1ab01564b5202ccb3f04ca01641408d1e80b329e48fa8b3f04ca01641fa86ff0d0e31b42bf820f194210f45a04059967e099404a821d0dfe2f9458f8071168e162402c91c71a3e2a541678ac7000e060442781ab051e261a003c059037a162468f86ff0d0e31b401e8be50a16001c6508ba51a6a1f0c5c64265843a296c59f86ff17ca2c7c04a8add00e22d1c59986e304ca16248e3903b14f20b3c17e8ac7152a37f41258b3b16221a243a689e91a8e26f400386a90029099659f86ff04ca21fc711928a84cb28f459f86ff17ca02540388ac716420bb41328d4701d62ffa132cb3f0dfe2f9458f809515ba15d410e8a5b16661b8c0388b4703024a2c2818dc91df229e4050875904b22abc45d88b71a5a2e1c5ec82651675087659f86ff267a35ac17682fb04390bb610782818afe4a2a04acb3f00e20a042c2801f158e2a3c423870517ca2c7c1769061147a29e418b8af1075a0fe46a385dd08da02521d6c071062e0a042c2801f0e0a2f94176906113b6335c89e8b1f151e211c5a38437253a390c6a3927309d217742368c36862f01c41408585003e1c145f282ed20c2276c66b913d163e2a3c4238b470c52140c2058e651022308c72185d324e6245427488e485db0a0438280710b0a007c10780190a06102c53f4281850200643148b3e85030bb405482ed0e0a0c5c92f8597227a0a044024317909201c4176870518ba44f453c828723e90bb65998071168e2a54176859d251a4b8c7608a5b167e2b1c16781b1117a2c7c4278b111a8e26f43b7831085db01c4176801f0b224a2a00fc705003e30ac702401f9102007a176c0710706165c5d98b3e835b16440d640c789361cfa038c0711092031c6948b3e82f3099c4f140c79cb601c603880c71e3501c61768b3f10ca05e4038860f181216e418b83c11b4d01c60388b3f10ca2ccc403937b06020eae7058a9482f3296c176806d163e2b740388b030abe000c5588b3f074e2ccc95f86e3124a2e1c1d683ab24b205e43bb8c58875b2cfc4328a0510090e9e036878d0c1e05240bc42ed875a2cfa12cc03505d901c659f886504b20e9c03887770f261e5400a89eb108214bc1cb8c2707721b5c3868e5087732cfc4328d5a80e32cfc432806d173a100c41f89eb04c601c41d6c6ff1a6d0e9e43286f30f1a30bc1708b9d0806193c2a28d4285c321946044259967e219417040d98f46388c4f586c5227500de06c80370d2a1a5c04b40d981b21e9413b83fa81b301b400182a31fda013425990330e764b6c3ce89eb002a02e45d740c7a5161c1c1d683a7000606041d68b0300da2ac458f8add0e0e0adc51e8575018e276c56392bf166624844948923085a23c445f88ef20fe35a44558a95206248a453c86a50156175c047835d04b2036441f8777126e113c01488a7027d0eb6383907f1c450e9e1ef8b3e80bb01741cb92b487471a2c1f486ac873711c434386ed19d90e26094801086f31fc44464369901e07f4654436380521f2a1b0c6190c26072c0018180856b2b4415a8b1686af14142f8801b021a3c4c6cc86e8868742fc22184e30e7505ce21c8d66829b20642fd8133049a013c6d284bb097e14b42838119209a19ec0a68133009e05cc072835508ee39145d18c84842b1814623411b8c062eac2f8911d02360852188c40b19fe1f744d54303908e325c42a42038ff2080a17ac7dd0a61080e3f589b484030804121820285d73ca484342c585ee30641be89170c6101467f680511a890b0623e8e7d05e90ade18188ac8547140c2bf8fed133a183214ed3430d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x139a044c08905ee40dc23e821d0f3611fc17b8c190f360df400c829b09062e9c34592f70561120e0c58d85065e47041a4800e88ff006414d85710d122e9c110844888f7140c14d89e71d3a0302151c8f10bb2100a044d037101e006404485710d12233a044c80f08f611f400c808910a222146b48b2f166e203c0e5894501ce478c58d8615250225fc4a488851bb632bc20c82a30a0615fc2a780a1090d0a8e40781cb128a039c8f18b1b0c2a4a044bf8949195e19442304089901e11ec23e80190546022496742a38dfe102c4cc8591227a0a1c72184f5054502260e580e70c2a1bfc407847b128a11f400c808905f62ffc23f408980321bfc229847d0906109477c80a10112121e4bf848591721fc45318a411446299412cc57504b102260e580e70c2a203c23d894508fa1fc4044448388fa072c0738615101e11ec4a2847f8fe2006437f845314e202245df862c80e7203c3f88073087624b457a447da06e006406986ed076a1a1c69240ef901e03ba23dc0190b1a1fc481b8bb314e906060c087ac82af0e4c170815688ef1fc402c446f90ba343a0c0c38f030111b64e38f9e88d721745f8808083e321d40f84469901e044442381f1136d0996132832687d7004c2838ba707d6119e2968c930a690206023885d0101118620c8df922762bfa22fd0f30fd111466138aac889f072c5a2424f8516093a21bc74d0d121cf467f873b213e46d221ac697206910c614d8d2516f21a4c3488b610182459416644098afa3af21efc641102e0f7a1ffc82507bf315410c8baa87571e1c42f83df107d0e763c38fb08713218c7ed8c3b0b31024643180908237181408d41539aee0d640a98129001d0dfe272906b0cad01760a9805c86970464513843484df1c241a5426b8232012c2068535076e3a3c03f8328848309c40ac84e5002907a610f8219106a0054245900913f9039e0738a6a834b0dfc62d4181853609ac1378519064e0e2416640e783021fac58740e58fde0162069c6ef0d0e3124072875501a6039c86140e581d210dc20586ef0d0e034c86185910ab6312407290f504820e74377840b01d203946408431034a07a40af439d99ca358c90d429d825e056a149ce8f17020cb20d2c0d32362102c377868718920ffc1ce84d3238903a637786870816320470a81870d0e1f8c069c40b0ab61bbc06980e501d2182429b86e5243503a60728591167a03948e440e78b22486a072c6ef0d0e31243af86292435034e65f840b0ab61bbc6408c752166321c3f086871892147407280d301ce026c9588e4d07324da2073c7e10dde1a1c6248cbf0816156c6408c752166147407280d3089e148464381190076413423f81330526475c65b8f4706110396205876f0f6a026c73140d38a3a32fc20586ef0d0e312407283ab0ed2034c01d8f3110f6069409040e58a3a32fc377840b0d0e039414e803b01d23b0490d40e58a3a1bbc65f86871892486c036801f1332039418280e901ce037c41c8e4c81cb147465f840b0ab61bbc6408c752166321c281850502321a1c62487ab258a2fd4449904d081203946bd444f8dde1a1c67d840b0ab61bbc64081c918e911263a0873d20d6137c70e44378d1a132a21ac1190a5a14c42038ce5009d06fe08381bf074a045419789fb043e00521abc6410be20d5c1d28aa0885b0fd454987eb14bd10a60548050884b15fc799441f9332164400f8304881f23c4201c0290b59034e4cd80d3191d0d5e2f88357103206fa1fcc0210a220e921facc3926550f9628485310a5a025c04d840d0d1a001215bc70d056d0c462c9831087c3211c42a823b172e0064181821508664aa210ac3e1155a000c5878b93163a174c10a8bab048a09241f28c0921f62cc41b683f519ea3e7487c8b01255200a42d6892f1246413c3b38ada87eb2b1460483f487cb2eac1248245042a0f845c983e507320db61b68b8e87cb08545568ac51a320f9400a81591a2a0fd6954876716622a4c90482990dae1c0c3eb8a590eee11bc11343e58f2a2e843e982990e024aa21f0d113221d0f7e1cb8395002a1e4c3a78b8f09ba1cfc18a882086cf1e343758e12836f06dc1b382aa871b0e344fc43db95d21fbc7018b3287932c8c2e28b2e87831fc408843b98f3e27aa1d6c1a31ccd0b4e34687df131e068c3388188811b14d404682d28757303c04d8608807300e44f0850e8707351c81b859505fa25c21a5c1a11ccd0d0e00a86570a9a439478285310a662804739414387960e943888805110a086c54b8e9d0686424436c83a1002a1e24142821f02861c448808d9f03fe1f54230846b16b614ca0a1cca31ce6050c97b854c8687140c30085310a6634bc25e860d02562e0a19cc503081615dc19b40958536041c2828e9d0f1218f44f38d83012a441218bc40d080a102c28180030ae21a243f1834313a50bb61108d771abe2f1216bc58d0bce402c28283390a12415c08a42c58b363742147d35b19cd0a0643e841283c71a1c3768c0303c622045e8426592120cb205ec8650fe602f454e4257a18e27aa115c7a10f4645541cc80151752454c2878fa91a66154a0abc86502ae343a044c29b105e20ac1ae8777215a35843a6929d0d12315c39e8b590112087c0429076843b21fc720420f93ba21a417b8d0f0f363064272907483f304b40be41f18b760d2c16241e390ce) (ReplayFast.packedGroup 6 0x2c8493c897d054632a204ac01b198a1f2497a813314ba357c02e808304421a5c009805500da163436c85370936227c2ab8071123601cc8358a0f013a115c27780e8810708844518aba8037017402a8119012a006c4f38695063e020c2bf83a100e21d0c1f483ed092a3fb44ce85332276153c3dd80cb0cae19b406f8808810701741ae80550106011c12887e88107006c4f3831f0d2a025402e80e700aa01640bf87430e821ddc038891b072e020c0e5814109e625f4478818b0ba636d478d418b80521fc42d6862314d105fe02c801b13ce025402e835d07d2125406581cb02821a7c2e98155109a25b20aac48101ce1fc4534862303e63e7a0a0c05500b20fd42c680d98b2a0da2065c397072a002200dc095023201741d28a0b00361ce419680cb01b205046af849b09ba31948eb40d98232107402a82510c82206c0c083c281970e9408c8a0b00361ce419680cb0c82447440d84b11fd9032e2bf83a50232282c00d8739065a025402e81411abe0e544f590bf0a95006e00d814319e6006c0a18397072a005406c8119141610741d2809500aa05fc41e84d702aa0cb410c872f031e062c0458089019616545ee8f39200a2ae40d4418b812e149c0c5418f82320604065808b19ca013c26185290317104c8eb41558036050c1cb80d9074a025408c8055062a1cfc97a88a319ca0604065808a82872174320401b81b2046450583a5012a015436c81410eba2eac0a1801502aa336c6728b6900360c5439f414384d239cc3e4873e8283025402a86d9023210741d2805d00b204ac0a081430afe0e841a1414383960af45534141874a046402a80970302022c0c481550316307a095c059023216343f88a75050222f40c08edf17b9036608c8a0b0d1e107404a805500e20e5c69f906a812b025489c8059034a279c34a8495063e1d042b89036812b44e408c841d00d1022608c8081019616542d78180810315fc7b440738b1a19f2038c3fb1ef501762828e9d00ba14140d29263092e17bc88285d122460864120832d0fbe1f3202ec5051d3a0d5c02c81070006015436c8f7b00e2326c2e7849914160604347805d0b1a1fc41408a7480bb141474e8357020e000c02a865300a215fc02e40718a0a3a741ab8059220a2d4420e903680bb050c182894c80ab0a6c00c80550006141408381cb00ba279c31e8e9f0be2179c2f79105012a045402c8d49043247ec4428ac316363c2c28c832d1bb60d7400a83311472256453a8df715fd017602a801700b240dc02a8003002e016400c82d7053614143f1868700ba020403882fd01d601ca040c071227a0bf417b8055002e0a6c00c85050fc6164430580491a36020434686871d7a1c1408a8601050e0e3c1c0407180ba015400b829b003214143f18003011226642c8899b1016182c385804d0eda368c4a6837d0f36448c03840898032015414d85050fc6022402e80810d1a1a1c345827d12e24b744b1880701b214941c240d980aa0a6c00c85050fc61a34345811500ba005c00185350bde17cc39988850ede355c20b82d2811316348058bc31015020632c805480d340dc02c405d80aa005c02c800303960064083829b22660bec9a3805d06ba0df4034845310162ffc40380250aaa16341bc8847110a02048a48e83127603642e9910513ee0a2c10287ed0342022456940d980ba006489982fb00aa01a45ff829b020e4d1c2298025010214143f18cb9031e27ec08683eb022902265918d3b164902061618faf0402171a034c7070e1a1bec5ba405da0f60bec02a801700b20a6c00c85050fc6041c03482c7256a04541f8910b07063eba02ac29b01120e4c02e82fb20f64b5c1638055256a004402481290d85015604080590112083c1c9829b00ba0bec163801925ae04646d4913300da279c146847b25ee02cc96e8c4101b2015429840d9826e183425e853300ab15542ef8d171426173402a8e08810302241c9805d1b52006442e864101010176044839300320a6c06c8141025621745d6846f17561904272805d069a1224004412b8032050408c80d90112083c036818903160e4c14d8f07188204ac00882cd04ce07545bc82248283036400c829b023605020c5c13706b5055e6bb835902524bd417640d9811203640a0c08902ae475a06cc39300da006442e8bad08de11ac32080d90f42050423c8ba91039060608c859512d1026632a82c08113022402c806b0112016400c829b01322e9c343818101f226642c88705051106060448059008e0a6c00c80990232315c00e8ba70d0e11a40f881110396062c589865103024a0417d907b15ae1c1c4bf80251292458c0d58b2f08c21b020c5c0b5033106060448019053602645d386870232315c0888b13039d02660448059008e044400c829b0026046c04c818b0d1a2e446278503038206b413c81cf04422bcc0c08c4a839f016408881ce84f30bec56b807a839f011c8f181911635070606986ed010d062e044806b00b10266044805908d2011c08880e70396006414d81ab039e063c0c581c10fc6313c158809908fa49e4224897d0f9223c46bb8cc505860aec07b85b709021d0c3bb8279079111f604c8059008e47f204cc059008e0262158c0890222006414d8059031e1f8c28186510316060c0e7811b0026011c88c847f035a4484303844510321da446684fb093e)) (q (ReplayFast.packedGroup 6 0x13602c83790eee0134404880b01ea1ee401e86fb243101360e5830117122bd44db913512fe002c474855f1531012e008801b00aa140c74e80df009a012c02b80e28097140c2bf899d0092012c34a83fd080a0fa41f385eb25b6153c2a589bd0136456451480b909ca195a026c0df0a063a74008801b009a013c040807100e6038e1d28cdd141501ce2818e9d01be0134027808100e200443bb89e70d2a10042478fed02c605cc5b992db21ae0edc5d590dd083210bc21e801501722ebc30883b9039625ec1bf882b267a25fc63989490d721732038c07d13ce1a542479018809b037c2818e9d0afe006c10c804d0a5a3514039805d8fbe0e941f49176809b006c281857f01be03a41a68219009a015402e8f0b0fbe0e948bb8b6f09fe0fb4306854f0a961434071866d1011017600d85030afe037c0748347069a08640268e9d00aa0c6c4f38c5700e20172074c219064e0cac3ef83a522ee2dbc1f68a8481bf140c2bf801100361cb46cf832b00462da43a8803fa46e0162011c04900c61752008c01b00aa358408c80110432008c3ef83a5007e15fc04a80c7009e26741fe840507ce17ac04d80e90319031e26087be812b1cec5ac848f133a013a01fc01100460c9418c83a50fbe006c6b0805b043e086408c8055007e1cec5ac848f092a013c004899d0b1a165444c83ff012a19440ad8131025a14d201fc01100460c9418c83a50fbe006c6b0805b043e046402a80c70012052c1f3803f04a22eb41ef8b690ca214d4083812d1132056a01fc023074a052c1f38011043e031c004803f064a1f7c00d8d6100b6086408c805501be14d4296858d0b2216542238899076e07e40ad804b0ca20b8441f81d702fa1dd206fc023074a052c1f38011043e031c00483250fbe006c6b0805b0432046402a90dd0982037c02785910b2a04c4223889902b61944170883f03ae40cc0bec7fd1b9d052e008873100460e946f2814a82ab19440ad415191d225046188972829700440118319074a006c02a8f1b04a219041ef83c3020f16544e540c780221cc401183a50036358402d82190232031c0a58de507ee40dc1fe8401020d052e1f385350ae203a2083c0590222011c5d686512535031e02a814b04a219043aa8b6901360f0a01fc01100460c9418c83a50fbe006c6b0805b043e086408c80552272277401f8651018e165444c8107076e04b40ad8015092a052c39d410780aa008c3ef801b1ac20464008821900b60e9418c803f018e165444c89dd0ca20c9410f81070a6a054439d848f092a013c8bc800882a344e40a5c5711e35041e01183a52272101478d40c7a272037c20089c316b2031c027887f0a6204c440287c707a9037e29689cf098212cc39d40c7a27210044e18b59009e21fc7e887c7100900fe89c858d21ba30044408eeb0a5a14c41db89c316b21f1c7e8402380363584008805b043e086408c805513ce2e9c62b868f0e72031c19481070302008c29685310696401425b92dd00a211140a58d5f13ba037c01f8651110246ea0a5c01b1ac22e9c3478055020e279c0c080110432008c1a58051088a046429892dd19ca315c2969005096e031c39c805b043e09445d691390ca205f401fc4e702b60022011c01b1ac2279c0838181018e0ca40088055174e1a3c7a8811918ae087c2bf858d0b2200940a58047175a190489c8023007e20040fd827e8297006c6b0811918ae01a20a0c0ab153d041e00d8d610232315c008821901d32eac78d40df879a0f4c40440c78022006c6b08ba70d1e1ce408c89e700b6087c10c805700fa043c02780150102037c5d590dd097a12e42998591018d037e00d8d61174e1a3c08c89e700fa004410c8057009e020418e821f021e005439c872f00b60bd441285350b1a164425b80c7888a139c328809599e620fa02dc21f0432041c6889105002a13744fd805b064a4052008c01b1ac2004403887df24fe0e92038c9e7022a0cba008c01b1ac201c4008807393ce01f41974011802201c400d8d6102321f7c1d2874307d214b42ca83b71d1e1682008c071003601541fa85d300c602540278073049a2da43a88e4d064e0cac02c860d0fbe0044747806d0e860b6c7758bf7039647e43f8889d02a901ce6b08c550e7a447489187df0d2a01f44d6407180e601c404ac4c109661cfa038c01b00e6018c6b0811900e244e4891860d064e31542c683a50ea2270c29940738036358408c85310a6a16444f982ee80e3006c6b08119009e01c450590eb0ea6270c29a85330b1a1832038c01b009e358408c80550fbe1a543448d9b01be0176095860c8037015400d8321064605444f3805d0232045403e8ba700ae315c039807101be02540a18b690c061b6406340df85ea14d42c882ee812b006c190805d0232315c78d407380360c8402e811918ae44e478d405d80360c844f383231d3a1a5c28289090096236402e91391236037a02ec01b06463a74282832113ce1a5c484804b11b2054402a8071113e2aa436c8c650286037a00dc35d00aa017400d8e9d0d2e08846628503010602545e28ff5086a48fc46084af046a00540d2814b1abe01cc04ec0470fd1025600d8cc504423a743e48095034a0d245828f1a812b006c66287c91d3a140c11086970026017407392f5012a0274923879d1552319406fc571141d027602c83790396) (q (ReplayFast.packedGroup 6 0x1bb400c80d30d0e002c02a839b0232140c2ae81cd087e103428d88051016006c89183c51ffd006e02586ed0032002c1cd868701a6140c2ae843f0a362014206805502f2141c08c81010fc2016c00d80230012017c42e92c5214e099202fc26d223a221202dc00b003214141cd401b8016006402586ed00aa016c0218335080a0e9419d801900961bb4005805500b6010c19a8405008e016400d80d3007a1a1c0118bd503ce05e40e98a0d02022ddc3d98c050882017c36c80cd00c620e4092812f0655018e02a805d86d20fd202dc04700b2012c00c86ed01a6008c00580a310fe347c71180578aaa1fc4068404b9a7e4922021cd751ae5006e685801a8063291c5fe402380aa0064665858d0016389406981e3148e2fea005c6fb00321954004802318024d7c60682ff1ad63e444238bff13363dcc0e58025068a00c434381d9052e002c25383f91b55002e0048059003a039c57f855500aa002c1fa403180464d7c03440238df6006432a800900aa008c0258e23008600c428980c501a633a45e483cb0fbe2a1c32c837125ee02249bb8d451ce619b40bd4031803215fc28186fb0caa002402a802500ae332c9248a1d0d0e00c42fe80c70f821dca02bc0190df6388c2bf8503110a11743438761135e00844e7404380321bec0258e230a06008c02c806d003611c40219036809b15fc28180810a6610441f385ea8097006432a805507ea008c02c86fb009620142c683688097008c00c865500aa22ac37d800907ea211c025806d0b1a332c0e5801d009a13cc4bf88e900ae1a1c06985fd004a0d149628c8d0f8206ac06f4057804601a2026c01900120b5c32c404b80aa0fd400c865500460da402c40438d0e008c37d80190caa0024442825500424df43c18bf501961304853826a8047006432a805511561bec00483f5008e005c12880bf003a008c423885d039613cc4bf88e901be06ac021868701a646b40af9359004a0d1493a86351002318a021c0550785008e00c865500aa1bec3d4804280371bcc3c6860f10ca256c3648d7122e216e43ec84e103d61b4a008c8810589002600c8055003600443bb804b0012141407381191aee0d6409480f700460134320913902862da442381cb189e3fd427984811d3225f2026c0230036002408c83590a0a35dc094800f00be03dc041815301ce012c008877700b20de40ab8a250396015c7fa8481009a16dc82688f11bae25f412340579c9a40da026c1cb06f21ddc240892b0b6e14dc49788f10b2225244be882b23f6212c3c2929d0569008e00d800902320d642828d770252003c0a3808302a61634128867f1102055a004c0110036015474e800900460e9420e8a0b00ae045439a8327009a016c12890dd068e04aa02dc05b0c063c6a02dd11d0c19013674e80230302002403e8a0b05ea1644012804b0022043c1fd858d00360e9439a832700aa1a3c3c4841d22023c6c32088010ffa49c413f40238012006c4f38695064a008c3a083e9009a018c22a404d8012279c192869500461d041f4848f09023a7402d80f7009a119c073804b00221ddc2e9860d0c82050c42381cb162616cc7f8882a809b00244f383250d2a008c3a083e90b1a14cc03883b6804700244f383250036008c0318b691c9a3c6a011c009004614d429681271925008e4f38401080a008c5b48f1a804700443958009064a012c00d805507ea01247898023020a16341fd87890eea44e422f40099d3a004400d805501c6279c004872d0e560cac12688a30f9201342008405009e178c3ba81a7026609ec3c587b30f6e1ec429881db100e1194231404d8a6a14b40998c928013006c00880e313ce3a7402680b900ba14cc29a80730b1a1654004407380e6190202ec40100ba013a004c5910aaa016c073805900960de402a86951132279c00887770036174c292860d03122dcc24792db02c6106427184470f2e1e140e5800923f60574415897f1306248c4a08d970cca2bda05cce9d00360044071805b009a1a541db859500e202e40648219009e10045b98f1a81931a54195874117620fa4296405b80b62dba05cc641139601ce40d8bab04320caa038c04b0bd2165402a83f500e201cc98e82d1017101ce03681cb1dd604442ca805507ea1fc403988710173244c53a407381de0442038ceeb12da0442026c01b0022038c34a8e9d009601540268133026a026c096832b037e209444c821f0e6e016403983fd080a14a403880b9002a032491b40df98360abc9a88ab681932d2460082808173139426c867c80e301c4004c05906f21ddc1fa81cb0ca2056c3c4800923f61e644158ad515fe355456c40738036004407189e70096058c4ce84e30b1a164422380150f2e0552026c01b0022038c02683e90e6e018c29a404d802201340a18070809b012c02a801b0022038c34a804d0b2a22642c685551d3a1d0402d80e713ce0c6496d877707ea072c3288b1300e6209409c805902ba02e40b68b89136e25fc0a88982817301640e585950b1a15543bb878923f62bfc005c141001501ce292813102c6056c2718008809b3a7400d801101c61a543a0805b25b60124025877700aa0fd44ce853107fa2eac86e813100b20de40268071039619440ad8789001247ec3cc882b15fe32d456c404d81ce1a54025801100aa028473480c900be0134038c78723ad) (ReplayFast.packedGroup 6 0x3c6c3f8843b14e202f4308861506f2313c5d780e70afe005c75a83370812102c2f989ab1de102f65318035136e072c0408009184e4c04886897f144623a44568341134901f602381b880cf00640238059006a002461380031dba219405e85550afe16540338ff700fa223a033c0670af102f602380590db640da033c08100b6376c03340b98aea2b32054c00301cd029e2b18a2a8117020460b8ac302d62952044c009184e240447f88e911e2329421585ac81071bcc1d34081806a01ba038c03500ce01be1dd8a6c80cf019c538807d165d019e0338a6900fa2bfa033c03500c6019c52a807d1445019e00180e7220624945c3816b00ce0164023885d23c629d43fa8a2102ca007462c40678abe216460b406395b2011c57a405b8106298a02ac53900aa002c1fa801714ea1fc402c885d17fa388c075871680ab005c5974053801223f40f68bd91a8e408c0734017808e016459a8047006a014c00b8ca880a7011c4b68058802f34fc0238059003215fc36d81cb0dfe388c4238bff059e0024613803506ca014c22983f5002e1fc421d87191411014e0238059161a011c02c80191a7e109477c80a10afe1b6c0e5932d0012309c7408485120100d600c80350222367481b4035a46e044200bc047002e0b3c0dc8bfe802f011c02c81cb0fe2005c78d8a4114c629b43a6929d04963be413b840516ce039a00bc04700b21fc4154813c8017002c01a8016806f15fc5fe8e231e76012438381751e6500d601a8037017e295a024c57f0a0614c47f6899100a100de01f80358afe011c36d8d290e1a294a00bc00b00da2bdc5268aff008e35ac15b81fd00b1002e036800b0c22005c0248869006a06c42bf8baf2276388c71680a108321b5c157803711d600747434049802e002c30881b103ba01b41548009184e00d42bf8baf2276028420c8037003a478c35f894f11de38d201bc1b103ba219436d8e2d18e61af201ac3791ba9005e005861103ba01b41548a2518ca00dc061400b83ba0aa400b800b006a2bfc01bc0090a0615fc01b86890ae20c5c82985330d66061c3a3807e806f15fc01a8717142e2ffc01b8304806b01b40048c6510ca1e1c05e9071086e20fc281857f13d609a413182ef1cfe26743a8400b802e1c740d881dd0012309c00180e700da0aa41d4886920720f745178acd15ee1b3c16f803500162bfc3c3914f107e2bf41ae84c51d4e23ac4688b8703c2077c118806704b61aea00bc01700b2011c57f81dd008e478c00e885d03620aa40048c271c461c5c0488b8b1c69005e036801715ee15fc036880f16361b6c2ef4017a262012400b86e3154901262bf81dd05520124029805510ca018c4b640558e2e40f456140538db62952024c009184e000c07383410546239a00bc009184e033c16f82eb055201442bf8017003a1b6c054902c802f15fc0d886bb129e23bc15780a11df23cca005c161014e0dcc07e82af11d22242004c00900e20162004c0530102016c02a800b00920024023801705d201ba029c00b00a6020a040c00b00a60204041c7f105720162040c05b01020354503905f01c9020600584770102165402d8053008e2b0c17f887520be0f5c3e2408180a601c402c804715860bfc5ef40718fe2002a02dc3c1001729d402380590fde002c02a804907ea016c6b5887f14e2299c52085651bae2caa02dca6300a701c453a807100a6016c023888300b101c6038807d808e11da038c0530752016c4db8003108e0124005800900aa0ba4185405b80da044442681ca80a7016c02380590fda014a02dd30b00a7012400580550ff2016c227800300da01c403e8b2315f62c5c59786db008e1654029805880fb01c43fc805b089e01b400180e7009201f40238edd00b20de40408af9162a2b4c15189212205020603e804700b201241d487f900b6113c036807100aa0fd406c86da80fb012457f87f900b6113c00180e700da01f402c805507ea2c6c2ec819b14a901ce2c88705050d01c63fc805b089e01c403987ef00b201f602a8049000601b4004800b0c9a1082039caed00e3002c3fc805b089e0f6c024800300da039c02a83f5008e219402c85dd06f21fbc5738ae115ca1b6c0cd8555145a492c2ce8a4b0c66070c565405b8092002402d811100aa0fd41b58059008e20da02dc05507ea0dac1d4805b12fe23a400c87f1206e01541fa836b075201240058a7114ea367453688fb028a2b5c520405b8fde20a4005805500920024353882d23b64cbc3898d9d06f101260248d3f00b5018e70b842880632174018405fa406044202dd2490093006402480130d16101402d8ad701e2385202dc57f0092140c116404b881e25f2024c50320ae012c1d2857f0a06002402d92dd0a62017c02481370f5d017e281805b25ba017c2bf85331f960e9402a8063260a15fc5ff83b3060a30046e240638afe02fc38380591b8a1fc45f28a7480bf016c7e5850325ba1024012857f0a6214cc02583a50016002402a809f12e234bc1c08ba71c4642441e282630d4607fc182405b80960e942bf85030016002402a8baf0a9e022c2708ce5012e110c249899908161c1407c918b00b6000c3058851083e1d8c137405b9cca062430681f5018e0eb2025c57f0a06002c025807d25ee10245f4404b8a06415a011c68702022f540f381d2803700f479a400b8096)))) (q (q (ReplayFast.packedGroup 6 0x302c00b844b1c461a1c5ea81ab07ea405c16781e30012309c001829f039601641ba905b06f223a43f8897f245e20ba005c0170896001c005829f1a8e0164008887f1ad6375c01280231b3a1bfc02b88048047001c011800a804b351c003887f1bae005c225857f12d62ff4711927d013e05d40244023853e3c6a008c00b000e0a7c8eb400b8032004432e80070ff2002c011844f10d200940239139084200cc326402580b22cd400580110cba1fe4011844f000e40e402c9237004a0fd46b5801708961fc44864025800e2a6c60981768047002c00880170012309c01183f506ea009402c87f1109629a456f8a70804b0024613802307ea0dd400580110cba0272011c0e700221854414800b002e112c0038023008e44e45e986d70321008e00382f700b248dc10e8f1a8017001c2bf800b179a49f401f400b800e002c2398dd7003f21fc8eb400b8022002c0e583f501ce18542bf80170896001c7998ef90142007c02c8217246d007e0048c2706ea001c023913917be007416789391065002e2bf8539002e112c0038869207227447118f3307ea01440ba800b0db62cba008c543002e112c00387f9002214e400f8ae5162e15fc011844f001627441fa40238afe001c012802324fa2c6a012c0070dea375a011c009184e0fd41ba857f14da005c225800714663ccc02882d51df214ac050804d055a353c47587f1170e016489c87bc803f00640888583000e220400b844b17fa375c7118ef500923ccc2fc8175080a4abc91b40118a86039c00b8007003e01bc03681cb078229a453380110c46300436b8064803f150c07380170896001c0048c27003e01b40e583c114d2299c53880110c463bd42c68a2307ea43142b383750eb60dea00fc543000e2b94536913908ed005e00c801700c6008c01285910056001c00f8f1a805703e40354025800e159457f4023800e21a424985652491005e00b802315a22a940884023800e008c0698c8f10ea3c6a011c591000e159429c802305fe0c0401d8073000e159402f8b1a8047001c3158808802f005c01180070b222f3417b89971e35008e0528e09000e005c7388ad8802f0fd432e8539000e002461387f900c61594011829f227221d4647802506ba0dd400b40258cba14e43f44023800e159401f40178842113a003c05b000e008c0048c27002e00d43fc802b004a113a015c02b004601d2015c081000e48440388009184e0ccc0418a54804f248c01581ba804b000c40940238032001c56180250a72005c1fa8007006a008c35b800b004e02fc4428036804f002400b83f50046009429c86b70016072c01a89b7000e020498e8a7500a606ca011c007165e01c401185030afe009400b8035178e1bb434383bd194210f43f88059017e0ecc63183e5007a14ac5d58605102e009c30f40258012309c012800301ce161400b83f501020064014802f017e4c9c38880591e364cb445585d906720224843402f803200942c28017000e00d40178bff142e0c142f08f1a805f009400c8017000e1c140188f1a804b001c1718017004a00640038a4717fd009600c8007006a1c4445a40178a8600bc00b800701020024613804515862cbc52a8a7515da00942bf803b00f2010c0e591d70eb21fd40738b2713b2045c3e74043802e001c12b822b1a5600fa017c017000e010c0178aec8087005c021844b0d6e00d401e8055039600642bf89771e663be40508007010200246138ac314aa29d452b8ea31ee2096202ac04308961adc00b800700aa2bb2021c04300ba01a400380170afe00d471f80b50076132457a405d802e001c03380f915b1010e0038aec802f005c0039226802f001c53a8017000e010c42384ed1ad20172021c07d002e44cc00380810012309c3fc8045158629544d48ad915fe010c041844f0006039c8eb808b10ba35a40cb408386ca37da03ec017004a001c5974025a266195401282fb000e1bec1308098802f001c02280071586005c038c00714e9005e040807506c2005c0038081006a002461381cb136e4c0c6fa8764802f00ec00b800700e201cc8f24075800e2bfa00bc007002e008c376845315fe072c01a89b7000e2b0c0408361000e00246138eb9130a226c3b28a7480cf203c02ec007032d005e00380171076323a00bc0170dda008a021c043017228ba00bc0071076005a021c55f014d005e1da88051cfa005c011c00714ea001c8f240178d0e354470a4007808e01643f78d93002e001c43286f31dba388c0118c130105008e0238059006a005c379800710ca388c6ba805c800f005c379804700b200246138081006a072c4db80671e36006401487f10876034c531836500ea0fd4090804305b2165419a840501b6008c281800717de063407388f10ba618542d6402381a61a1c5ea802303561dbc42789bd01cd01d60238059006a002461380670fe2298c21d80191e36072c00b86f3010201d42298379221a4cb203ac6f31c46140c3438335080a2d02033c04700b21fbc6c980170de6019c04c81bd1fed019e00b8655006a26dc0e58009008e016403e8080802f00240238059010200d400c8067039626dc00b82b700ea01f61fa88ab00fa07b43f8908880fb0af40404075806a26dc0e5800900b2309c040821b226615fc3f88a6314e2299403a8a68802f01f401a80670396006402380590102) (q (ReplayFast.packedGroup 6 0x8c53980a901c2298c01a8995000629b442d80190052004442f875f19e210cc0048b930ba604dc5d58d4b049203343b38a65070e0a6436f87030fae1fec52087770f2a25844b3801511e22e1c09d85b5035e1ae476a80ff1bc1029e53a8011222a0062004ca6d006a00242b68573014d038600880e10111043616e804305b20152063c58f01be031a06dc0db225d035601280d48217169432d400f8b4a003a083c5a50935039e2e780e6820b172407341038b96039a080c11501cd03f608580e681f717dc07340f98b7a039a07ac10d01cd03ce08980e681e317c407340ef8bea039a076c64701cd03ae32180e681d3126407340e58922039a071c50b01cd037e28280e681b7053450f40d990a637da06ac86b0ded034653e8444819b217c1b640cb85b2092a064c85b0919031e43b8558818b17fc6d240c38e06254a060c109020502fe63c86e6817b214c1b740b990be0d9a05bc503068902d62818408814b180c77f40a38542046a01cc8611c6d009642f861680133d6c01a40038fd6298c1788a23000602945324003804a29a405a888d0406298c1788a2314da371c045801924a600440048a7b0006039c05b82e7209e248447884030ba610cc53a400994c60bc4511885b1b8e022c16780390eee26e41738a75215a2b7c381835d1d5e186c1658405001100e6508882b14e225fc5a989231a01009653182f1144629b46e3808b059e02ec4f0850f0072299405c82e70dbe028c0d580250eee02f40608b870d7e106405f40259b8e022c05181c514c60bc4511802521fe04240618a7b1b822112061c08b1b8e298c1788a2314ca0b3c05d89e10a1e02e417380a3004a03045c390ff053607140d586df195602fc53990031b0d030687f81090536298c42d89810032463c7108611260100966e3808b038a298c1788a23017e00940ac84e11b7902fe060808a81470b3c0458dc714c60bc451180bb10b6028c16580bd017e03066708018817f0d74045810905361f7c53282cf1b8e298c1788a230176278428780b905ce1b7c20c843920060e6489692a514e6420c6c340bd8116298c1788a230482009205cc1c922920b2c3ef8109087a45f41208552816b14e444682031b8e022c0d581c905ce02d453286df03ed02d653182f1144602960528a748167174407340a59b8e02240528018814f299c1888a64814b0c442058593197e26743b740a381760be4164409f8fbe1a4c0e8869101820b32003c0071cdd027600383e08133001c10a4095800e0c0a045c0070c91022600392a88103001c723407d800e113203cc00717cd01d600389b280e7001c64c4071800e08ea037c007044d01b600385be80d7001c20a4069800e2e5a033c00725310196003926680c7001c5bf405f800e48d202ec0072251016e0038e6c80b3001c4e44057800e270202ac00714b1014e0038b1c80a3001c4dd404d800e2b12024c007110d011e0038b38808b001c1834043800e2a4a01fc007168500ee0038ada806f001c5804035800e29da019c007147500c60038b30805f001c594402b94f217645364023800e008c8f887870756217c3a7901f196600bc1a8802b17c100be42f901f0e9e0eac3c38003026e0d54122823f06da43ac34a8c8b220d00ae41f84b32199008e3c3802310d60e2c011886b0d121e1c3a6873b0056000c8da84f1125600bc8c18015072e43b2017c02310d61e1c3a6802b236a13c4344873b000613dc1f9849b108634843378213012a0062011c0230056087c3c3874d086a1a2439d802f072e005424a8475141500be011802b0f0e1d3421a86890e7607a40178eaf0d661c0c159402f8f0e1d34344873b000624ac26e9160804700c43c3802310da20f2011c6890f0e1d3439d8003005600dc0c286b3125600d4380909f0e061b5c0198031004600bc10180e7236a2e3c42382f312be247c3f2869c806f1a243c3874d0e76000c01580350e02427c019802f0e06008c101826915d60c4c1ce87e5173d00d63a68689006900ce34487870e9a1cec015800300661c0401ac6af156a3aba019c6890f0e1d3439d802b213e097c34487870e9a1cec84f8031005e00ac381803d006627e44368f9306260e34777920d0fae061411183c70d6603340798efb0a5203b2019c0070f0e1a243a6873b213e00ac8da885f243500c601786890f0e1d3439d802b000613740a4892b219d00be01186890f0e1d344f8885f0721008e00386890f0e1d34017802313e100be34487870e9a1cec001802f095e134c84f849b0e020e8a017c6890f0e1d3439d803313da001c56d8b1d09022c04723802f1662413c07d8030806700ac3a6878710be1b348da4031800e000c0738e471686370c2d6402f969e1bac147402b8e9a3652012ce210031008e42f925a803f001c184401d800e2cf200bc00721010046003921a8017001c2b48ac48013067405940078032001c69f9249000f001c0048875003d002600b844b0016001c0f186ed0146388c5e38555202e0b3c5e883f518161a1c5ea81ab0022008c004801d0fe21844589838900b1002600b844b0016001c3768e23202e0b3c5e883f50012302c3438bd50356309c3fc905b0556113c1ae809102d201648b79236803b001c0048c2711d21fc44bf8059008e44e4048801d199a072a011ca69111a288c9378cc08023001c00586ed17a2) (ReplayFast.packedGroup 6 0x4402cc85f08660264678404b92161f540f28c74802f005c00c403f81c620a401f80490e060104025861101a235e4142897d12a2016402d80fb01de206c02781a10422093a02dc82501ce447424083a3095e1ca41d287d5040e09c4197405981f20404412868b18524472025c7030082012c07a81010d160e8c35680c3097a0412025c703020602cc07d80ef074612747e0804f09a60a2c5eb402180aa20a4021806b0362008201fd119104203bc88e40218086013404e810d07b1005e0108017007d01063468c82807b1a2c20286ac80430084042802f007a03543d4403d804202140178059008e00f4228880f00420214017805300a21d1402d806d00960102036c05301be0334423882517c2103404f80770076019601b808101d5016e02387790d6e00f4228880f00420214017882900a601443a280330096010406f80cd10f22094303835117c20d4c1df83cf07a200d420685351d1e0edc778904d00fe040c11486111af225fc474805b0086377c3f1405b86ea0b541ec8b7d035600dc13980d0808301044be83ae8097211c40f40418c2a00a43bc88f112a2100c74d8729095a08bc020403d80420214017804710522eac1a8803d0062012c4238c9700c9012e02980f10c2a174c0258d7880b300c401ec0d70039009e34386f1262100860428047002e01640108031000e014c026809d0242261444d8983128225f44a888f1119225fc49188e9006600fc01788290e8a009c154805b007a11443d48049062200ec0368825223a103403b80eb006d01de2818e1a80db00ec07880a32206046401b85811a4a02ec8df403d807e00f42e9840301e100f60268365007e0274017882900a601443a28825103e0cc4024830f061a0c44105822f007600f42aa855f00be14241bb818d02122e4404b403d807a12ac2758041023e273201ec8cb101a12b40204027807e0274026802f1052014c0288745008601ac0138451068200d40458e271e2e4c546088333036e33f471e8077036a0ec41868721007a207c0248311008202c401d84ab11ae3784454861d09a100f62e980f10c2a100a013c82900d6010c01f809d009a00bc02980510e8a1ea401a808b0092304467e8b7b008201542508e39223a081c412810f1755008602c8033002e00fc042802f1052011c3a28687004e1ea402487610dd6447435688250a3e0082013c0d30d0e1d140138bab0c06181400e8ea50dd6030c0cf86ad007a0464202852b0a4a3cd48d28044804f0134228803506660d940698687013a20a402980510e8a207c412804917263a943758b810d5a00140c68405025e00dc040805f010e30fc021808b12fe25f44c28699015e02b447488c91136028478b830d00da094c10681dd004d018e01d805300a200dc02f8ecb1c322db202cc03500c60134029816b019e005c01f809d008e20a4042802f00a21d14172807d08a20164119808f1aca0d7403580790536045c4be8985000e254405c80410126048c07b80291b160cba05cc4a101c238e2047c01700fa11440238085009a014c0b5809d00a2045408d405980fa11440238085005e005c01f801d009a014c0b580cf013a01443a288fd12062f644a08079177a023c018811b01a601648154079813a20a4029804706ba01ac08b8031075e03c403c911e811f0b940b580d9120a00dc01885030d0e1bac50c407d808e02140178017007e007402682e500a605ac04e87451d460d94199808311fe23f4482803711922f640188503061a1a1c3b086eb0e3e1ab46368831080a127403e4063803a01340428047002e00d417284ad00a605ac01f809d0a2e00bc02887450236018c020822f0466044c47f88fd011e23c44a88bd9005202f4394877f0efa376449a85e50c2a2dc409f882e80c7013401a82e50ba6014c0b580cf013a011c414811d023e176c06f88250172447420687610a6a00c474783b71de2413403f890506ba01ac19792b504ce465403140b9806a11447518365017223fa090cbbd1af20dac02d411b867a0cfc020411781a603b208ac745094212ac25684a50e9200fc88e882501e2185433388c70b59044e11b82390466237c153411184660102015c183033a007c01540ed8d0e1ea402486eb076a3492075d23d177e413a070c207223a0c9a020c0410e95035643c801c81a303b40758014819b208440f80ef17c102e64648066813f164c612407981e2037c02380b9014a027c01880791af102e614d8053008e00dc91e80311a4a1a4c3488101014f4ad40a48102813f34942188693013e1a440758101032501e6308807d020612c47478078810b1a6c044407b9a120652015c07b010a0b22011ca75004600ac53680e107c602e4011878d014e1a4400980890dd637fc5a740258046029c3488013005629b40708a63006a215c53a8a790f1a0f8c571802501aa30b48d587e307de1b52053c023014e00ac5368a7510d6008c3c680e1019a02243758b4f0c5e0342066c023005629b453a83e301c202e606a80108057008c0158a65014f00640698088805700ac0088e29011100ae0118a750056184468a8010805729d401580a9014e103c49e40a794ea00ac01a857301c2298c42d866109d200440118a7501720222015c65d0152174c658802a804702245388a75014e0334011410f8342093a066c01900221d7c897402394c2))) (q (ReplayFast.packedGroup 6 0x1a12002c003108e01d40348fe909f2003c2fd858b004601dc0c68685013603740388c471a962edc22d87da8003000c00280250002001e3f5809c8003000c4238089000a00942fd800d0866001c21687eb0001001e0028a1f0006211c04487a90dba0d5409785fb086600345968fc50072004c0054005800601d404c80688007000c0568089000a016400e4005811202b400280070eaa26343448cff0091001e0018089000a034c227804d002e011c003800908a20d941b140098006022400280d30062102c22780ad00a600d402687a900921d7c7a7870106221d9c3ee87df00660024172816b006e020402b923d12fe260c47089411b020232002c003089e02b40298035009a022400a8755131a1a24024801b08a20ccc1b2800516e225f4464830d040e1d0439e88a10f7200f4356840d020d00160018035009a006c2288333015a022400a898d00921a243aa844f01e2037c0028e8b00622e4c0458405003e009c5a08055006201341b2806f0042239c3bb88c92221009e34487550e06030c30d804101fa473c081909f22a2034200fc44f08a20d9401d805315be00da00dc0ad011200544c680490d121d54001844f00a6013400d8031003e009c2818d250086032c02a87030c361ab40d0840d17562e62013c0ad0006014c2278015003e1854044898d0092006c01886890eaa00ec01b805f0846440c236892306ba01ac4bf829b012601cc93c8d9b0eee44741a78db303461c0c64a401f81be00aa00ac003089e013400b8047002a11441b2808500060054228844f009a02240568687003e1a1c1b28047002e01e400e87611d4a1bac636829906c61ddc0258986803f000c227804d002a11441b280350666011c0568053011200dc0408c3f010625fc4be89830066248c464894100ce0c3407b8209041a018c07880df012214d404d8e0c802b000c22780ad01121ea4024801b000e005c023803100a600ec3af801500da0eba00ac0ad0112000c0188007002a140c0238035009a03c401f882500aa44741a786e3081a37f429a807700863bc400f827d1a490056023806500a5000e03f800280171dac5d5802e8007002c3f58002801302d40528295131e0a4a001c08923921d7c00a80ad000629ec5368a710012009c530802916e225fc4be8c2111e21fec02d86df0dc2174c5328a410ece2dac15f4029804e02b404491c90ebe002400a80f101be20941988029081600b43b3402981be29ec530836514e229b40018a650dbe1fec064895f14462f649808611111a040c0828581031a48c40a790030aa1009e056808923921d7c0048a6d14f6265400a80030d36203c0138615008a299467f83110d12288c028871914e620ac4be8983130a25444a0889b02ce12a401481110e49011653d861514e21b7c3fd895f17b2247c811882b2206297c38c91270d123492013c0ad011247243af8009002a29c45368a7b000603c406f802b104a1c645398331004e299467f831100c21f7c028805d06ba2412013ca7b0dbe1fec4b3895f170e2f6415286b9105a20ac534841914a218444ae8d24802b1fac00a401b81121bac3af803d1d4a1d8406980ad01da44741d288251756028c0138243047a25bc0e380bf17c61b646a140158112034c8e486eb0ebe00f446987610d0e02b40018a7b14ca29b4004801b14c20d94002861517e625fc4be88e9184223c4677802900b629042db85d30082030c05b80f719ca00544d880c10f1d005637580d3016e1d7c020803d0d0e1d840618ce50a62298453d839f14be37a482d80a10356379c9ac8fe302be209400a854505390016375875f007a3a943b0868701a603c406f8825000a092404a8129009e11643c28103217a395c369401b8112034c05680ed223a20945d586050a4a14ac013813d008a006a030c02b00c101ce417882b06ba1ddc1ff40618afa03c40308ec7015e14c2030c593013e14c488e809b011d017601580f100ba44741a78407013e14d4747904d014d0176078808f01ea0ca2015c0f10c8201243a7882500564472028ce6114c500ae07280e700fa03cc3c440138232004c3f087dd17262a0c2c7851b00561ac46d8805d00f500be29a84050d422d02011c0c70b1e21dc2fd8aa309f21a140b8816f188e042c4d1806109ca00ba007c8770bf6162c058400d8a0615ec31d80868003013450f833110c217ec7e280010b1e003c6078769025e2a0a000c0a9008e00dc011803b00a2218403980330156022488c8587194e0d7c930800d11ce23b431088c9115e0c3c186841b01fe0834000400f884e04643f0858f10c217ec7e286dd01521dc41418d4d0976031433d816f0c7e1e040078dbf1735026643b85fb013102c627c8f090d0a04bc77640af9d1e0242056c5fb012e21dc04ccbc10111025e8e4801c812b037c0998129012214d2049cd531056185457b409181ce38cc081408f84ba0124411408b83de14d2043c54d2116152a038c087012a01c2043c5fb108e209c50f8c4700e90216003836280ff1fac011404f809e2eac2988133104901f607a807d1b1a040203ec0e90d2a1cea03cc75f003901b64be80290d01016e3f584030c2a29b2017c4f90fae1f44122870f0521005e00c8745002e00747ec8010802f005c00e402d805a14d200bc01900b6021400b844f005e0244008405b802e113c042802f0032) (q (ReplayFast.packedGroup 1 0x6404b8c7f0032000c4238001131a0222000c0030002001401280070002001400188470bf6287c36e858b001a036c29b840b04ea39541aa84f9025e) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h90 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,Z1724,Z2371⟩,⟨⟨(R u65 Z405 65),Z3309,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1193,Z4065,Z1193,Z1193⟩,Z1852,Z2485⟩,⟨⟨(R Z601 u5 5),Z3616,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1420,Z4129,Z1420,Z1420⟩,Z2063,Z2685⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,Z2253,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,Z4015,Z1048,Z1048⟩,Z1752,Z2393⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨(R u121 Z1260 121),Z4081,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1905,Z2573⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1466,Z4146,Z1466,Z1466⟩,Z2150,Z2710⟩,⟨⟨Z884,Z3916,Z884,Z884⟩,Z1583,Z2271,Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),(R Z4032 u90 90),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1794,Z2418⟩,⟨⟨Z516,Z3441,Z516,Z516⟩,⟨Z1362,Z4097,Z1362,Z1362⟩,(R u70 Z1951 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z703 7),Z3762,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1494,(R Z4164 u56 56),Z1494,Z1494⟩,(R Z2195 u59 59),(R Z2751 u125 125)⟩,⟨⟨Z926,Z3936,Z926,Z926⟩,Z1618,Z2311,Z2894⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3293,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),(R Z4049 u90 90),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1832,Z2456⟩,⟨⟨Z561,Z3566,Z561,Z561⟩,⟨Z1384,Z4113,Z1384,Z1384⟩,(R u71 Z2002 71),Z2656⟩,⟨⟨Z746,Z3859,Z746,Z746⟩,Z1536,Z2229,Z2791⟩,⟨⟨Z976,Z3962,Z976,Z976⟩,Z1640,Z2341,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3101 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,Z3995,Z1013,Z1013⟩,Z1731,Z2377⟩,⟨⟨(R u65 Z412 65),Z3317,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1200,Z4069,Z1200,Z1200⟩,Z1880,(R u121 Z2519 121)⟩,⟨⟨Z612,Z3651,Z612,Z612⟩,⟨(R Z1427 u90 90),Z4133,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u121 Z2100 121),Z2689⟩,⟨⟨(R u65 Z828 65),Z3897,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1567,Z2259,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3211,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1055 u69 69),Z4019,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1763,Z2398⟩,⟨⟨Z481,Z3382,Z481,Z481⟩,⟨Z1322,Z4085,Z1322,Z1322⟩,(R u6 Z1920 6),Z2583⟩,⟨⟨(R u70 Z667 70),Z3724,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1477 u125 125),Z4150,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2158,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R Z897 u90 90),Z3920,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1587,Z2285,Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3265,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),Z4036,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,Z2422⟩,⟨⟨Z524,Z3463,Z524,Z524⟩,⟨(R Z1372 u123 123),Z4101,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1968 7),Z2630⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,Z2214,Z2761⟩,⟨⟨Z933,Z3944,Z933,Z933⟩,Z1622,(R Z2323 u125 125),Z2899⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3297,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4053 u90 90),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,Z2460⟩,⟨⟨Z567,Z3575,Z567,Z567⟩,⟨Z1389,Z4117,Z1389,Z1389⟩,Z2011,Z2667⟩,⟨⟨Z755,Z3863,Z755,Z755⟩,Z1540,Z2233,Z2796⟩,⟨⟨Z980,Z3968,Z980,Z980⟩,(R u65 Z1673 65),Z2357,(R u58 (R u57 Z2949 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u58 Z3176 58),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4002,Z1032,Z1032⟩,Z1742,Z2382⟩,⟨⟨Z427,Z3321,Z427,Z427⟩,⟨Z1210,(R Z4073 u56 56),Z1210,Z1210⟩,Z1886,(R u121 Z2528 121)⟩,⟨⟨Z619,Z3658,Z619,Z619⟩,⟨(R (R Z1453 u25 25) u61 61),Z4138,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 Z2107 121),Z2693⟩,⟨⟨(R u65 Z835 65),Z3904,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1572,Z2263,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3236 u59 59),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1775,Z2409⟩,⟨⟨Z500,Z3390,Z500,Z500⟩,⟨(R Z1347 u59 59),Z4089,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1481,Z4155,Z1481,Z1481⟩,(R Z2166 u122 122),Z2736⟩,⟨⟨Z907,Z3926,Z907,Z907⟩,Z1609,(R (R Z2299 u41 41) u61 61),Z2886⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3271,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,Z1823,Z2429⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,⟨Z1376,Z4105,Z1376,Z1376⟩,Z1979,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3803,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,(R Z2221 u123 123),Z2782⟩,⟨⟨Z942,Z3950,Z942,Z942⟩,Z1628,(R Z2328 u125 125),Z2906⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3301,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),(R Z4057 u90 90),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2467⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨Z1394,Z4121,Z1394,Z1394⟩,Z2045,Z2677⟩,⟨⟨Z778,Z3874,Z778,Z778⟩,Z1545,Z2237,Z2802⟩,⟨⟨Z988,Z3973,Z988,Z988⟩,(R u65 Z1682 65),Z2361,(R u58 (R u57 Z2953 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3199,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,Z4009,Z1039,Z1039⟩,Z1746,Z2388⟩,⟨⟨Z454,Z3337,Z454,Z454⟩,⟨Z1215,Z4077,Z1215,Z1215⟩,Z1895,Z2537⟩,⟨⟨(R Z628 u69 69),Z3690,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1459,Z4142,Z1459,Z1459⟩,(R Z2139 u41 41),Z2697⟩,⟨⟨Z847,Z3910,Z847,Z847⟩,Z1578,Z2267,Z2844⟩⟩,⟨⟨⟨Z187,Z3247,Z187,Z187⟩,⟨(R u6 Z1077 6),(R Z4028 u56 56),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2413⟩,⟨⟨Z507,Z3434,Z507,Z507⟩,⟨Z1351,Z4093,Z1351,Z1351⟩,(R u70 Z1946 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z682,Z3757,Z682,Z682⟩,⟨Z1485,Z4159,Z1485,Z1485⟩,Z2170,Z2745⟩,⟨⟨Z919,(R Z3932 u56 56),Z919,Z919⟩,Z1614,Z2303,Z2890⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3280,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1127 7),Z4045,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1827,Z2433⟩,⟨⟨Z552,Z3546,Z552,Z552⟩,⟨Z1380,(R Z4109 u56 56),Z1380,Z1380⟩,(R u71 Z1994 71),Z2649⟩,⟨⟨(R u71 Z732 71),Z3824,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1530 u90 90),Z2225,Z2786⟩,⟨⟨Z949,Z3957,Z949,Z949⟩,Z1636,Z2332,Z2910⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3305,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1174,(R Z4061 u90 90),Z1174,Z1174⟩,Z1848,Z2478⟩,⟨⟨Z584,Z3596,Z584,Z584⟩,⟨Z1409,Z4125,Z1409,Z1409⟩,Z2054,Z2681⟩,⟨⟨Z789,Z3880,Z789,Z789⟩,Z1550,Z2243,Z2817⟩,⟨⟨Z994,Z3978,Z994,Z994⟩,Z1693,Z2366,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z3991,Z1002,Z1002⟩,Z1725,Z2372⟩,⟨⟨(R u65 Z408 65),Z3310,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1194,Z4066,Z1194,Z1194⟩,Z1860,Z2486⟩,⟨⟨Z607,Z3618,Z607,Z607⟩,⟨Z1421,Z4130,Z1421,Z1421⟩,(R u121 Z2093 121),Z2686⟩,⟨⟨(R u65 Z821 65),Z3885,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2255,(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R Z3207 u122 122) u125 125),Z88,Z88⟩,⟨(R Z1051 u69 69),(R Z4016 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2394⟩,⟨⟨Z477,Z3372,Z477,Z477⟩,⟨(R u121 Z1261 121),Z4082,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1909 6),Z2577⟩,⟨⟨Z656,Z3719,Z656,Z656⟩,⟨Z1468,Z4147,Z1468,Z1468⟩,Z2152,Z2716⟩,⟨⟨(R Z892 u90 90),Z3917,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1584,Z2274,Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3262 u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1795,Z2419⟩,⟨⟨Z519,Z3443,Z519,Z519⟩,⟨Z1365,(R Z4098 u56 56),Z1365,Z1365⟩,Z1952,Z2624⟩,⟨⟨(R u7 Z704 7),Z3763,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1496,Z4165,Z1496,Z1496⟩,(R (R Z2196 u41 41) u59 59),(R Z2752 u125 125)⟩,⟨⟨Z928,Z3938,Z928,Z928⟩,Z1619,Z2313,Z2896⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3294,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1144 71),(R Z4050 u90 90),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1833,Z2457⟩,⟨⟨Z563,Z3569,Z563,Z563⟩,⟨Z1386,Z4114,Z1386,Z1386⟩,(R u71 Z2003 71),Z2657⟩,⟨⟨Z749,Z3860,Z749,Z749⟩,Z1537,Z2230,Z2792⟩,⟨⟨Z977,Z3964,Z977,Z977⟩,(R u1 Z1644 1),Z2342,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3102 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z3998,Z1019,Z1019⟩,Z1733,Z2378⟩,⟨⟨Z417,Z3318,Z417,Z417⟩,⟨Z1202,Z4070,Z1202,Z1202⟩,Z1881,(R u121 Z2522 121)⟩,⟨⟨Z613,Z3652,Z613,Z613⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,(R u121 Z2102 121),Z2690⟩,⟨⟨(R u65 Z830 65),Z3898,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,Z2260,Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3232 u59 59) u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1056 u69 69),Z4020,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1772,Z2401⟩,⟨⟨Z484,Z3384,Z484,Z484⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4086 u56 56),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1921 6),Z2586⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1478 u125 125),Z4151,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2161,Z2729⟩,⟨⟨Z898,Z3922,Z898,Z898⟩,Z1595,Z2291,Z2856⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3267,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,Z2424⟩,⟨⟨Z525,Z3500,Z525,Z525⟩,⟨(R Z1373 u123 123),Z4102,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1971 7),Z2639⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1511,(R Z2217 u123 123),(R Z2779 u56 56)⟩,⟨⟨Z935,Z3946,Z935,Z935⟩,Z1624,(R Z2325 u125 125),Z2902⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3298,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),(R Z4054 u90 90),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1838,Z2461⟩,⟨⟨Z568,Z3577,Z568,Z568⟩,⟨Z1390,Z4118,Z1390,Z1390⟩,Z2016,Z2674⟩,⟨⟨Z758,Z3864,Z758,Z758⟩,Z1541,Z2234,Z2797⟩,⟨⟨Z982,Z3970,Z982,Z982⟩,(R u65 Z1676 65),Z2358,(R u58 (R u57 Z2950 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 Z3177 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,Z4003,Z1034,Z1034⟩,Z1743,Z2383⟩,⟨⟨Z433,Z3328,Z433,Z433⟩,⟨Z1212,Z4074,Z1212,Z1212⟩,Z1889,(R u121 Z2529 121)⟩,⟨⟨Z622,Z3683,Z622,Z622⟩,⟨Z1455,Z4139,Z1455,Z1455⟩,(R u121 Z2109 121),Z2694⟩,⟨⟨(R u65 Z837 65),Z3906,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1573,Z2264,Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,Z2410⟩,⟨⟨Z503,Z3405,Z503,Z503⟩,⟨(R (R Z1348 u25 25) u59 59),Z4090,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1940 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3741,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1482,Z4156,Z1482,Z1482⟩,(R Z2167 u122 122),Z2738⟩,⟨⟨Z911,Z3928,Z911,Z911⟩,Z1610,(R Z2300 u61 61),Z2887⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3274,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1824,Z2430⟩,⟨⟨Z529,Z3515,Z529,Z529⟩,⟨Z1377,Z4106,Z1377,Z1377⟩,(R u71 Z1988 71),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3805,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,(R Z2222 u123 123),Z2783⟩,⟨⟨Z945,Z3952,Z945,Z945⟩,Z1629,Z2329,Z2907⟩⟩,⟨⟨⟨Z368,Z3302,Z368,Z368⟩,⟨Z1158,(R Z4058 u90 90),Z1158,Z1158⟩,Z1842,Z2469⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,⟨Z1395,Z4122,Z1395,Z1395⟩,Z2048,Z2678⟩,⟨⟨Z784,Z3875,Z784,Z784⟩,Z1546,Z2240,Z2803⟩,⟨⟨Z990,Z3974,Z990,Z990⟩,(R u65 Z1684 65),Z2362,(R u58 (R u57 Z2954 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,Z4010,Z1041,Z1041⟩,Z1748,Z2389⟩,⟨⟨Z460,Z3339,Z460,Z460⟩,⟨(R u121 Z1255 121),Z4078,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1900 u69 69),Z2541⟩,⟨⟨(R Z631 u69 69),Z3691,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1460,(R Z4143 u56 56),Z1460,Z1460⟩,Z2145,Z2698⟩,⟨⟨Z856,Z3912,Z856,Z856⟩,Z1579,Z2268,Z2845⟩⟩,⟨⟨⟨Z188,Z3257,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2414⟩,⟨⟨Z510,Z3436,Z510,Z510⟩,⟨Z1353,Z4094,Z1353,Z1353⟩,(R u70 Z1947 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z686,Z3758,Z686,Z686⟩,⟨Z1488,Z4160,Z1488,Z1488⟩,(R (R Z2191 u41 41) u59 59),(R Z2747 u125 125)⟩,⟨⟨Z921,Z3933,Z921,Z921⟩,Z1615,Z2304,Z2891⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3283,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),Z4046,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1828,Z2434⟩,⟨⟨Z553,Z3550,Z553,Z553⟩,⟨Z1381,Z4110,Z1381,Z1381⟩,(R u71 Z1997 71),Z2650⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,(R Z1533 u90 90),Z2226,Z2787⟩,⟨⟨Z950,Z3958,Z950,Z950⟩,Z1637,Z2333,Z2911⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3306,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1186 u56 56),(R Z4062 u90 90),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1849,Z2482⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨Z1410,Z4126,Z1410,Z1410⟩,Z2059,Z2682⟩,⟨⟨Z790,Z3881,Z790,Z790⟩,Z1553,Z2250,Z2819⟩,⟨⟨Z998,Z3980,Z998,Z998⟩,Z1696,Z2367,(R Z3077 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3099 u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z3993,Z1003,Z1003⟩,Z1727,Z2374⟩,⟨⟨(R u65 Z409 65),Z3314,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1196,Z4067,Z1196,Z1196⟩,Z1866,Z2487⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨(R Z1422 u90 90),Z4131,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u121 Z2096 121),Z2687⟩,⟨⟨(R u65 Z824 65),Z3886,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2257,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),Z4017,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1757,Z2395⟩,⟨⟨Z478,Z3373,Z478,Z478⟩,⟨(R Z1263 u90 90),Z4083,(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u6 Z1915 6),Z2579⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1471,Z4148,Z1471,Z1471⟩,Z2154,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z895 u90 90),Z3918,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1585,Z2276,Z2853⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3263 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1796,Z2420⟩,⟨⟨Z521,Z3458,Z521,Z521⟩,⟨(R Z1370 u123 123),Z4099,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1958,Z2626⟩,⟨⟨Z709,Z3784,Z709,Z709⟩,⟨Z1497,Z4166,Z1497,Z1497⟩,Z2201,Z2753⟩,⟨⟨Z929,Z3941,Z929,Z929⟩,Z1620,Z2315,Z2897⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3295,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4051 u90 90),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1834,Z2458⟩,⟨⟨Z564,Z3572,Z564,Z564⟩,⟨Z1387,Z4115,Z1387,Z1387⟩,(R u71 Z2004 71),Z2662⟩,⟨⟨Z751,Z3861,Z751,Z751⟩,Z1538,Z2231,Z2793⟩,⟨⟨Z978,Z3965,Z978,Z978⟩,(R u1 Z1647 1),Z2354,(R u58 (R u57 Z2947 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3104 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4000,Z1022,Z1022⟩,Z1736,Z2379⟩,⟨⟨Z421,Z3319,Z421,Z421⟩,⟨Z1204,Z4071,Z1204,Z1204⟩,Z1883,(R u121 Z2523 121)⟩,⟨⟨Z616,Z3654,Z616,Z616⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4136 u56 56),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u121 Z2104 121),Z2691⟩,⟨⟨(R u65 Z832 65),Z3901,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1570,Z2261,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3233 u59 59) u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,Z1773,Z2404⟩,⟨⟨Z490,Z3385,Z490,Z490⟩,⟨(R (R Z1345 u25 25) u59 59),Z4087,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1925 6),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1479 u125 125),Z4152,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2164 u122 122),Z2730⟩,⟨⟨Z902,Z3924,Z902,Z902⟩,Z1597,(R (R Z2297 u41 41) u61 61),Z2857⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3268,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),Z4038,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1805,Z2425⟩,⟨⟨Z526,Z3505,Z526,Z526⟩,⟨(R Z1374 u123 123),Z4103,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1977 7),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3791,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,(R Z2219 u123 123),Z2780⟩,⟨⟨Z937,(R Z3947 u90 90),Z937,Z937⟩,Z1625,(R Z2326 u125 125),Z2903⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3299,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4055 u90 90),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,Z2464⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,⟨Z1392,(R Z4119 u56 56),Z1392,Z1392⟩,Z2022,Z2675⟩,⟨⟨Z768,Z3866,Z768,Z768⟩,Z1543,Z2235,Z2800⟩,⟨⟨Z985,(R Z3971 u56 56),Z985,Z985⟩,(R u65 Z1679 65),Z2359,(R u58 (R u57 Z2951 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3182 u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,(R Z4007 u56 56),Z1035,Z1035⟩,Z1744,Z2385⟩,⟨⟨Z437,Z3333,Z437,Z437⟩,⟨Z1213,Z4075,Z1213,Z1213⟩,Z1890,(R u121 Z2531 121)⟩,⟨⟨Z625,Z3686,Z625,Z625⟩,⟨Z1456,Z4140,Z1456,Z1456⟩,Z2112,Z2695⟩,⟨⟨Z840,(R Z3907 u90 90),Z840,Z840⟩,Z1575,Z2265,Z2841⟩⟩,⟨⟨⟨Z161,Z3245,Z161,Z161⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2411⟩,⟨⟨Z504,Z3430,Z504,Z504⟩,⟨Z1349,Z4091,Z1349,Z1349⟩,(R u70 Z1941 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3742,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1483,Z4157,Z1483,Z1483⟩,(R Z2168 u122 122),Z2739⟩,⟨⟨Z913,Z3930,Z913,Z913⟩,Z1612,(R (R Z2301 u41 41) u61 61),Z2888⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3276,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1825,Z2431⟩,⟨⟨Z550,Z3517,Z550,Z550⟩,⟨Z1378,Z4107,Z1378,Z1378⟩,(R u71 Z1991 71),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3806,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1528 u90 90),Z2223,Z2784⟩,⟨⟨Z947,Z3954,Z947,Z947⟩,Z1634,Z2330,Z2908⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3303,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,(R (R Z4059 u56 56) u90 90),Z1163,Z1163⟩,Z1846,Z2472⟩,⟨⟨Z579,Z3594,Z579,Z579⟩,⟨Z1406,Z4123,Z1406,Z1406⟩,Z2049,Z2679⟩,⟨⟨Z786,Z3876,Z786,Z786⟩,Z1547,Z2241,Z2805⟩,⟨⟨Z991,Z3975,Z991,Z991⟩,(R u65 Z1685 65),Z2363,(R u58 (R u57 Z2955 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3204,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1043,Z4011,Z1043,Z1043⟩,Z1749,Z2390⟩,⟨⟨(R Z468 u90 90),Z3341,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u121 Z1257 121),Z4079,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1901 u69 69),Z2570⟩,⟨⟨Z633,Z3708,Z633,Z633⟩,⟨Z1462,Z4144,Z1462,Z1462⟩,Z2147,Z2700⟩,⟨⟨Z875,Z3914,Z875,Z875⟩,Z1581,Z2269,Z2846⟩⟩,⟨⟨⟨Z189,(R (R Z3258 u123 123) u125 125),Z189,Z189⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,Z2415⟩,⟨⟨Z512,Z3437,Z512,Z512⟩,⟨Z1356,Z4095,Z1356,Z1356⟩,(R u70 Z1949 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1492,(R Z4162 u56 56),Z1492,Z1492⟩,(R (R Z2193 u41 41) u59 59),(R Z2748 u125 125)⟩,⟨⟨Z924,Z3934,Z924,Z924⟩,Z1616,Z2306,Z2892⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3291,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1130 7),Z4047,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1829,Z2435⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,⟨Z1382,Z4111,Z1382,Z1382⟩,(R u71 Z1999 71),Z2651⟩,⟨⟨Z739,Z3854,Z739,Z739⟩,Z1534,Z2227,Z2788⟩,⟨⟨Z951,Z3959,Z951,Z951⟩,Z1638,Z2335,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3307,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1187 u56 56),Z4063,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1850,Z2483⟩,⟨⟨Z596,Z3614,Z596,Z596⟩,⟨Z1411,Z4127,Z1411,Z1411⟩,Z2060,Z2683⟩,⟨⟨Z791,Z3882,Z791,Z791⟩,Z1561,Z2251,Z2820⟩,⟨⟨Z999,(R Z3983 u90 90),Z999,Z999⟩,Z1721,Z2368,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3100 u122 122) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z3994,Z1004,Z1004⟩,Z1730,Z2376⟩,⟨⟨(R u65 Z411 65),Z3315,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1198,Z4068,Z1198,Z1198⟩,Z1869,(R u121 Z2516 121)⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨(R Z1423 u90 90),Z4132,(R Z1423 u90 90),(R Z1423 u90 90)⟩,(R u121 Z2098 121),Z2688⟩,⟨⟨(R u65 Z826 65),Z3896,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1566,Z2258,Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1054 u69 69),Z4018,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1760,Z2396⟩,⟨⟨Z480,Z3380,Z480,Z480⟩,⟨(R Z1290 u25 25),Z4084,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u6 Z1918 6),Z2580⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1476 u125 125),(R Z4149 u56 56),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2156,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z896 u90 90),Z3919,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1586,Z2278,Z2854⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3264,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1797,Z2421⟩,⟨⟨Z522,Z3462,Z522,Z522⟩,⟨(R Z1371 u123 123),Z4100,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1962 7),Z2627⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1509,Z4167,Z1509,Z1509⟩,Z2203,Z2758⟩,⟨⟨Z931,Z3942,Z931,Z931⟩,Z1621,Z2317,Z2898⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3296,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4052 u90 90),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1836,Z2459⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨Z1388,Z4116,Z1388,Z1388⟩,Z2005,Z2663⟩,⟨⟨Z752,Z3862,Z752,Z752⟩,Z1539,Z2232,Z2794⟩,⟨⟨Z979,Z3966,Z979,Z979⟩,(R u65 Z1670 65),Z2356,(R u58 (R u57 Z2948 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3158,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1025 u5 5),Z4001,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1741,Z2381⟩,⟨⟨Z424,Z3320,Z424,Z424⟩,⟨Z1207,Z4072,Z1207,Z1207⟩,Z1884,(R u121 Z2525 121)⟩,⟨⟨Z618,Z3656,Z618,Z618⟩,⟨(R (R Z1451 u25 25) u61 61),Z4137,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u121 Z2106 121),Z2692⟩,⟨⟨(R u65 Z834 65),Z3902,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1571,Z2262,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3234 u59 59) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1067 6),Z4022,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,Z2408⟩,⟨⟨Z493,Z3388,Z493,Z493⟩,⟨(R (R Z1346 u25 25) u59 59),Z4088,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1935 70),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1480 u125 125),(R Z4154 u56 56),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2165,Z2733⟩,⟨⟨Z905,Z3925,Z905,Z905⟩,Z1608,(R Z2298 u41 41),Z2858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3270,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1105,Z4039,Z1105,Z1105⟩,Z1818,Z2427⟩,⟨⟨Z527,Z3510,Z527,Z527⟩,⟨Z1375,Z4104,Z1375,Z1375⟩,(R u7 Z1978 7),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,(R Z2220 u123 123),Z2781⟩,⟨⟨Z939,(R Z3948 u90 90),Z939,Z939⟩,Z1626,(R Z2327 u125 125),Z2904⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3300,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4056 u90 90),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,Z2466⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,⟨Z1393,Z4120,Z1393,Z1393⟩,(R Z2034 u56 56),Z2676⟩,⟨⟨Z772,Z3868,Z772,Z772⟩,Z1544,Z2236,Z2801⟩,⟨⟨Z987,(R Z3972 u56 56),Z987,Z987⟩,(R u65 Z1681 65),Z2360,(R u58 (R u57 Z2952 57) 58)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3198,Z35,Z35⟩,⟨Z1037,(R Z4008 u56 56),Z1037,Z1037⟩,Z1745,Z2387⟩,⟨⟨Z451,Z3335,Z451,Z451⟩,⟨Z1214,Z4076,Z1214,Z1214⟩,Z1892,(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1457,Z4141,Z1457,Z1457⟩,Z2117,Z2696⟩,⟨⟨Z845,(R Z3908 u90 90),Z845,Z845⟩,Z1576,Z2266,Z2843⟩⟩,⟨⟨⟨Z164,Z3246,Z164,Z164⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,Z2412⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨Z1350,Z4092,Z1350,Z1350⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨(R u70 Z679 70),Z3756,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1484,(R Z4158 u56 56),Z1484,Z1484⟩,(R Z2169 u122 122),Z2742⟩,⟨⟨Z916,(R Z3931 u56 56),Z916,Z916⟩,Z1613,(R (R Z2302 u41 41) u61 61),Z2889⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3277,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1120 7),(R Z4044 u56 56),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1826,Z2432⟩,⟨⟨Z551,Z3545,Z551,Z551⟩,⟨Z1379,Z4108,Z1379,Z1379⟩,(R u71 Z1993 71),Z2647⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1529 u90 90),Z2224,Z2785⟩,⟨⟨Z948,Z3956,Z948,Z948⟩,Z1635,Z2331,Z2909⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3304,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1168,(R Z4060 u90 90),Z1168,Z1168⟩,Z1847,Z2475⟩,⟨⟨Z580,Z3595,Z580,Z580⟩,⟨Z1408,Z4124,Z1408,Z1408⟩,Z2051,Z2680⟩,⟨⟨Z787,Z3879,Z787,Z787⟩,Z1549,Z2242,Z2806⟩,⟨⟨Z992,Z3976,Z992,Z992⟩,Z1687,Z2365,(R u58 (R u57 Z2956 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,Z4012,Z1045,Z1045⟩,Z1751,Z2392⟩,⟨⟨(R Z472 u90 90),Z3351,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u121 Z1258 121),Z4080,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1903 u69 69),Z2571⟩,⟨⟨(R u6 Z642 6),Z3716,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1465,Z4145,Z1465,Z1465⟩,Z2148,Z2704⟩,⟨⟨Z878,Z3915,Z878,Z878⟩,Z1582,Z2270,Z2847⟩⟩,⟨⟨⟨Z190,(R (R Z3259 u123 123) u125 125),Z190,Z190⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,Z2416⟩,⟨⟨Z513,Z3439,Z513,Z513⟩,⟨Z1360,Z4096,Z1360,Z1360⟩,(R u70 Z1950 70),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3760,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1493,(R Z4163 u56 56),Z1493,Z1493⟩,(R (R Z2194 u41 41) u59 59),(R Z2750 u125 125)⟩,⟨⟨Z925,Z3935,Z925,Z925⟩,Z1617,Z2307,Z2893⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3292,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1139 71),(R Z4048 u90 90),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1831,Z2449⟩,⟨⟨Z556,Z3564,Z556,Z556⟩,⟨Z1383,Z4112,Z1383,Z1383⟩,(R u71 Z2000 71),Z2655⟩,⟨⟨Z745,Z3858,Z745,Z745⟩,Z1535,Z2228,Z2790⟩,⟨⟨Z975,Z3960,Z975,Z975⟩,Z1639,Z2340,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3308,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1191,Z4064,Z1191,Z1191⟩,Z1851,Z2484⟩,⟨⟨Z599,Z3615,Z599,Z599⟩,⟨Z1419,(R Z4128 u56 56),Z1419,Z1419⟩,Z2061,Z2684⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,Z1562,Z2252,Z2821⟩,⟨⟨Z1000,(R Z3984 u90 90),Z1000,Z1000⟩,Z1722,Z2369,Z3096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
