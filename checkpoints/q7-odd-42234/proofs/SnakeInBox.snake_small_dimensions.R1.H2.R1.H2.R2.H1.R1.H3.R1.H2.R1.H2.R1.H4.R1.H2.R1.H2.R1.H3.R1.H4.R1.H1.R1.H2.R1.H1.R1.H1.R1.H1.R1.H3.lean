import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1217555 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 68726792478765) (lf 548883) (lf 548883)) (node (lf 1035923583082487970) (lf 3473729) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12953559201) (lf 123709622509769)) (node (node (lf 954862087250813074) (lf 62129454063665) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449485359) (lf 3359083) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 139103053766861)) (node (node (lf 2214830107) (lf 16980599003) (lf 2214830107) (lf 2214830107)) (node (lf 103915996995733) (lf 125355600674856) (lf 103915996995733) (lf 103915996995733)) (lf 15906480331) (lf 15101321425)) (node (node (lf 2617548835) (lf 3178765) (lf 2617548835) (lf 2617548835)) (node (lf 7084382990303170461848) (lf 138551887888456) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14698569923) (lf 128108608413863))) (node (node (node (lf 147339658756124) (lf 139104127639725) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168335497) (lf 3457353) (lf 101716168335497) (lf 101716168335497)) (lf 14161633475) (lf 104576584825608357357961290)) (node (node (lf 118207768879251) (lf 1007733) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 3391859) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485861384) (lf 53332690034719)) (node (node (lf 12684861589) (lf 16980598973) (lf 12684861589) (lf 12684861589)) (node (lf 93696104703966975552176150) (lf 128654940913716) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7449731143) (lf 7181459491)) (node (node (lf 8338730055520019054755) (lf 3277079) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472861) (lf 131955757547606) (lf 139101174472861) (lf 139101174472861)) (lf 121510599237829) (lf 62129454227529))) (node (node (node (lf 5570224147) (lf 69826572574823) (lf 5570224147) (lf 5570224147)) (node (lf 1342130966160048171) (lf 3359063) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 117111478853827) (lf 9224371956933029675210)) (node (node (lf 31338296188951) (lf 2056403) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 3359103) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 123710025195679)) (node (node (lf 12819112095) (lf 17114718399) (lf 12819112095) (lf 12819112095)) (node (lf 855784546461073558) (lf 139650191573046) (lf 855784546461073558) (lf 855784546461073558)) (lf 62128917192783) (lf 107598678076773038304280612)) (node (node (lf 125905692565667) (lf 3178789) (lf 125905692565667) (lf 125905692565667)) (node (lf 11732417495893667069982) (lf 126459138850916) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 103367511405016791359471638) (lf 128108474212521))) (node (node (node (lf 29139004497941) (lf 132507192058063) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 3473761) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 68725987057749)) (node (node (lf 7969714099905612644488) (lf 7986798647) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388643) (lf 123155503644696) (lf 12282388643) (lf 12282388643)) (lf 129207314768067) (lf 1843297)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719529) (lf 119859653066816) (lf 106115288719529) (lf 106115288719529)) (lf 5839167571) (lf 1044961022799544484)) (node (node (lf 56628540153895) (lf 3473717) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260897) (lf 999917328870719638) (lf 131407411765419)))) (node (node (node (node (lf 1597587) (lf 68727060930637) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 3391811) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 14564384921)) (node (node (lf 30238247673875) (lf 13577312605488242360368) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 3309933) (lf 7449468967) (lf 7449468967)) (lf 1035945575462789314) (lf 123709890928797)) (node (node (lf 4093911069) (lf 1144052860663447770) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 138549740404776) (lf 101716973625493) (lf 101716973625493)) (lf 14832738501) (lf 15101304993)) (node (node (lf 3422871587) (lf 3293453) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311925) (lf 123159530176596) (lf 68723839311925) (lf 68723839311925)) (lf 51132995624981) (lf 1071984270166999238))) (node (node (node (lf 13691617436) (lf 139104127590605) (lf 13691617436) (lf 13691617436)) (node (lf 101716168319113) (lf 3260747) (lf 101716168319113) (lf 101716168319113)) (lf 46734143692867) (lf 122610379350227)) (node (node (lf 100615985488019) (lf 1007735) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 3539315) (lf 62126769446959) (lf 62126769446959)) (lf 110514274869385) (lf 69825498701903)) (node (node (lf 1302559) (lf 1139548160517701820) (lf 1302559) (lf 1302559)) (node (lf 101717107957911) (lf 1490998) (lf 101717107957911) (lf 101717107957911)) (lf 14966989007) (lf 15369789603)) (node (node (lf 55528894275619) (lf 3424537) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135012671898681516) (lf 125358956118106) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 990910679573217476) (lf 132506789404901))) (node (node (node (lf 12013707411) (lf 69826572574767) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 3490135) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 9224362949183415074970)) (node (node (lf 84628054252196339615170568) (lf 1728691) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1080969475564880044) (lf 3473791) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 58829979623499) (lf 122610245099727)) (node (node (lf 14966579355) (lf 2089213) (lf 14966579355) (lf 14966579355)) (node (lf 31339772813337) (lf 1753174) (lf 31339772813337) (lf 31339772813337)) (lf 62128917192777) (lf 107598678076773038304034852)) (node (node (lf 125906229469349) (lf 3375401) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117047) (lf 139653278580836) (lf 140200686117047) (lf 140200686117047)) (lf 119311441748119) (lf 8855486620552901755048))) (node (node (node (lf 10182981059645553180693) (lf 131407411994799) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 15906218155) (lf 3375461) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 68725718556749)) (node (node (lf 7969822190145161560200) (lf 1777849) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 131951596797976) (lf 33538661834789) (lf 33538661834789)) (lf 5436448843) (lf 53332690018337)) (node (node (lf 106113677910173) (lf 3260675) (lf 106113677910173) (lf 106113677910173)) (node (lf 12416639145) (lf 128655746220096) (lf 12416639145) (lf 12416639145)) (lf 6107619411) (lf 61029942616163)) (node (node (lf 56628540203047) (lf 3408183) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568160) (lf 48934106603545) (lf 8781713157805590528170)))) (node (node (node (node (lf 40134926082057) (lf 110016382146554406048989228) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 3342661) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97322144410151951708749891) (lf 14564368585)) (node (node (lf 47832447000599) (lf 16175194321) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 3375473) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 8265136760400524181660)) (node (node (lf 6241624093) (lf 14020088513050675347548) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 105565196386356) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465227) (lf 6913040483)) (node (node (lf 11476967587) (lf 3244303) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810909) (lf 131955623329876) (lf 68723570810909) (lf 68723570810909)) (lf 102762974726248130400632852) (lf 1071983720075411622))) (node (node (node (lf 1695903) (lf 8855504637150434525356) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 3260753) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 121510733439179)) (node (node (lf 819742003801809042) (lf 1007715) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62126769446953) (lf 3219847) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 52232909938719)) (node (node (lf 6375612447) (lf 14093884496544902529118) (lf 6375612447) (lf 6375612447)) (node (lf 105015642841255) (lf 117659958689846) (lf 105015642841255) (lf 105015642841255)) (lf 16040714443) (lf 15772442819)) (node (node (lf 55528894341157) (lf 3162395) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (lf 990910679573102740) (lf 16175145191))) (node (node (node (lf 14161207443) (lf 69826438291535) (lf 14161207443) (lf 14161207443)) (node (lf 128654538793122) (lf 3440987) (lf 128654538793122) (lf 128654538793122)) (lf 125908377247941) (lf 53332555817037)) (node (node (lf 84122774184073) (lf 8389566517) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691421747) (lf 98966247473176) (lf 3691421747) (lf 3691421747)) (lf 12175328519692063703115) (lf 140202699612319)) (node (node (lf 8191210140627843104918) (lf 2072817) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953542185) (lf 1884262) (lf 35737953542185) (lf 35737953542185)) (lf 132505178595529) (lf 130307497681093)) (node (node (lf 1026919682362613922) (lf 3506473) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 140200551833759) (lf 139653412798566) (lf 140200551833759) (lf 140200551833759)) (lf 122609976631495) (lf 109412288176133265261609002))) (node (node (node (lf 117108525670547) (lf 140203773452463) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 3506533) (lf 12684992677) (lf 12684992677)) (lf 12027736550504854511682) (lf 105181121517887267174711324)) (node (node (lf 1270031589472165906) (lf 8523849851) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 93091568025198314593337380) (lf 100066832859176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6241787981) (lf 53332287299617)) (node (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953526453) (lf 116561655005256) (lf 12953526453) (lf 12953526453)) (lf 6107586579) (lf 108203214782563847118798886)) (node (node (lf 100617059377319) (lf 3522871) (lf 100617059377319) (lf 100617059377319)) (lf 106115691421881) (lf 53332287332425) (lf 1941613)))) (node (node (node (node (lf 110512261243017) (lf 139104127639781) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 3342663) (lf 101716168335525) (lf 101716168335525)) (lf 15235326147) (lf 15101272217)) (node (node (lf 10256632915856673923090) (lf 16175177905) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040452267) (lf 3482023) (lf 16040452267) (lf 16040452267)) (lf 44535120453641) (lf 1826911)) (node (node (lf 14832345243) (lf 114852565098911132447113276) (lf 14832345243) (lf 14832345243)) (node (lf 30239992635415) (lf 119858847760436) (lf 30239992635415) (lf 30239992635415)) (lf 5302214727) (lf 7181492323)) (node (node (lf 12013854883) (lf 3424531) (lf 12013854883) (lf 12013854883)) (node (lf 106115557138605) (lf 123159664394326) (lf 106115557138605) (lf 106115557138605)) (lf 119311307530437) (lf 57731273498665))) (node (node (node (lf 1543675923) (lf 1957999) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 3424597) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 122610245066955)) (node (node (lf 963870386419851410) (lf 811059) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132503030849709) (lf 3441021) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013001) (lf 69825364418591)) (node (node (lf 6375596055) (lf 14093884494345342271550) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552530086) (lf 126456051843126) (lf 855785096552530086) (lf 855785096552530086)) (lf 8781650092566125297862) (lf 57731139264549)) (node (node (lf 95119098552483) (lf 3211553) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956079) (lf 128657893703776) (lf 69823350956079) (lf 69823350956079)) (lf 47834326425623) (lf 128108608430249))) (node (node (node (lf 1220629) (lf 132507192090855) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 3318163) (lf 4094042157) (lf 4094042157)) (lf 1026937276964839618) (lf 51133398294557)) (node (node (lf 119307280507017) (lf 8523800679) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691405331) (lf 109961363914776) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 8265145767599913156766)) (node (node (lf 53330676293663) (lf 1974465) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719541) (lf 2080894) (lf 106115288719541) (lf 106115288719541)) (lf 1080987069898670284) (lf 128108474179749)) (node (node (lf 30239321546787) (lf 3211569) (lf 30239321546787) (lf 30239321546787)) (node (lf 1144019871287591070) (lf 138554572243056) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 999917878962176198) (lf 131407546245291))) (node (node (node (lf 117110136316053) (lf 9372026984762365821102) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 3424615) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 123709890977949)) (node (node (lf 120407194820755) (lf 8523833435) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025198314593222676) (lf 116559507521576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315628109) (lf 12986944728738332016672)) (node (node (lf 1008911880453079196) (lf 3383707) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288604825) (lf 125357748158536) (lf 106115288604825) (lf 106115288604825)) (lf 14295916691) (lf 128108608643271)) (node (node (lf 127005338427555) (lf 3350935) (lf 127005338427555) (lf 127005338427555)) (lf 12953575601) (lf 123709622509781) (lf 62129722712109))))) (node (node (node (node (node (lf 548899) (lf 68727060930661) (lf 548899) (lf 548899)) (node (lf 1035927981128999074) (lf 3506497) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 12953460897) (lf 15101272279)) (node (node (lf 954862087519248530) (lf 13577312605488510992464) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3154468903) (lf 3391851) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 139103053766813)) (node (node (lf 1946378261) (lf 17114816747) (lf 1946378261) (lf 1946378261)) (node (lf 99517816152213) (lf 126455112319016) (lf 99517816152213) (lf 99517816152213)) (lf 14027432133) (lf 15101321377)) (node (node (lf 2885984291) (lf 3195149) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 139651399532616) (lf 1548349) (lf 1548349)) (lf 14698569875) (lf 131407143526567))) (node (node (node (lf 1417373) (lf 139104396091621) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 3490121) (lf 128104447402121) (lf 128104447402121)) (lf 15235375299) (lf 104576584825608357357961242)) (node (node (lf 100615985504407) (lf 958563) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 3424627) (lf 1450033) (lf 1450033)) (lf 114912455614661) (lf 53332690001999)) (node (node (lf 14832345237) (lf 16980484317) (lf 14832345237) (lf 14832345237)) (node (lf 93696104730989123407757334) (lf 131953475846196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449862223) (lf 15504023779)) (node (node (lf 1351717) (lf 3326231) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 138552827412566) (lf 139100905971885) (lf 139100905971885)) (lf 121510599237781) (lf 62129454227497))) (node (node (node (lf 82814444134824463330082835) (lf 62129856897103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 96218878664867) (lf 3408215) (lf 96218878664867) (lf 96218878664867)) (lf 125907571876035) (lf 8191345281055680184474)) (node (node (lf 48930482233365) (lf 2056371) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607913) (lf 3383707) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769480) (lf 123710025162959)) (node (node (lf 14966595743) (lf 17114587327) (lf 14966595743) (lf 14966595743)) (node (lf 1515577) (lf 1572928) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 107598382910851810972958756)) (node (node (lf 125906229436579) (lf 3227941) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732696719620923834398) (lf 128658162139236) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 103367511432038939215052822) (lf 16175145161))) (node (node (node (lf 46731190542357) (lf 132507192058031) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 3490145) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 53332555767837)) (node (node (lf 7969822190145161576596) (lf 7986667575) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12282388627) (lf 125354526933016) (lf 12282388627) (lf 12282388627)) (lf 981897982156300482) (lf 53332690051161)) (node (node (lf 10625612834976808796184) (lf 3195139) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115288719513) (lf 123158187999296) (lf 106115288719513) (lf 106115288719513)) (lf 6107603027) (lf 1062975421309026468)) (node (node (lf 30239724199971) (lf 3506485) (lf 30239724199971) (lf 30239724199971)) (lf 35738356162593) (lf 1777753) (lf 129207851638955)))) (node (node (node (node (lf 1597603) (lf 68727060930605) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 3178821) (lf 26940786663461) (lf 26940786663461)) (lf 5033730115) (lf 123709622493385)) (node (node (lf 47830433718291) (lf 13577312604388730732592) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 3285391) (lf 7449600047) (lf 7449600047)) (lf 1035945575865450695) (lf 139103053717709)) (node (node (lf 6241394717) (lf 2072701) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 139649252048936) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 15101272225)) (node (node (lf 6644097059) (lf 3326221) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311917) (lf 125358553464916) (lf 68723839311917) (lf 68723839311917)) (lf 51132995510293) (lf 1071984270166999206))) (node (node (node (lf 647199) (lf 139104127590573) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 3342667) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 122610379350219)) (node (node (lf 118208171532435) (lf 974947) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 3252619) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906183) (lf 69825498701855)) (node (node (lf 2214846491) (lf 2089087) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091751) (lf 105565330604086) (lf 105015777091751) (lf 105015777091751)) (lf 16040730831) (lf 15772475619)) (node (node (lf 29140078370853) (lf 3473689) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671898681500) (lf 126458467762266) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 990910679573217428) (lf 15638257893))) (node (node (node (lf 14161191059) (lf 69826438324327) (lf 14161191059) (lf 14161191059)) (node (lf 95669055742114) (lf 3539287) (lf 95669055742114) (lf 95669055742114)) (lf 117111747322053) (lf 9224371956382669815962)) (node (node (lf 84628054252200188107210760) (lf 137454121795762) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1080969475564880040) (lf 3506559) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 58829979639883) (lf 140202699612375)) (node (node (lf 12819095703) (lf 2089201) (lf 12819095703) (lf 12819095703)) (node (lf 35737953558569) (lf 1785946) (lf 35737953558569) (lf 35737953558569)) (lf 12396644407632502292552) (lf 130307766132963)) (node (node (lf 125906229502117) (lf 3408169) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117039) (lf 128658296356966) (lf 140200686117039) (lf 140200686117039)) (lf 122610110881991) (lf 1925227))) (node (node (node (lf 99516071190675) (lf 140203773485263) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 3391845) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 68725718556701)) (node (node (lf 17044376608787) (lf 15638143161) (lf 17044376608787) (lf 17044376608787)) (node (lf 29140480991253) (lf 138548666662936) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 53332555800657)) (node (node (lf 123705863954589) (lf 3326211) (lf 123705863954589) (lf 123705863954589)) (node (lf 12416639129) (lf 131954281152576) (lf 12416639129) (lf 12416639129)) (lf 5839151171) (lf 61029808365607)) (node (node (lf 10847144907794660253730) (lf 3424567) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 11806208975238779502624) (lf 53332287348809) (lf 9224444023324234301610)))) (node (node (node (node (lf 145138219417609) (lf 132507057873125) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678582280) (lf 3162439) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13356277955) (lf 119311307448473)) (node (node (lf 47830836371475) (lf 16175194289) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040468655) (lf 3408241) (lf 16040468655) (lf 16040468655)) (lf 48933166964805) (lf 9298167940976811344028)) (node (node (lf 10805813403) (lf 14020088513050675347516) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 109963242962996) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436465223) (lf 7181475939)) (node (node (lf 12013838499) (lf 3260687) (lf 12013838499) (lf 12013838499)) (node (lf 11658630518499183001628) (lf 138552693194836) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 102762974708232082422267924) (lf 1908841))) (node (node (node (lf 1695919) (lf 9298240007368015970476) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 3342673) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 138003542139083)) (node (node (lf 963857191877664914) (lf 1007699) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11215908654132681343016) (lf 3375485) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128107668906181) (lf 69825364451407)) (node (node (lf 2080595991) (lf 14093884496544902529086) (lf 2080595991) (lf 2080595991)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (lf 14966972615) (lf 15772442787)) (node (node (lf 10773132750418941878306) (lf 3195163) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 35738356211759) (lf 139652607492186) (lf 35738356211759) (lf 35738356211759)) (lf 1761367) (lf 132506789404841))) (node (node (node (lf 12013756563) (lf 69826438291503) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 3178845) (lf 1417261) (lf 1417261)) (lf 954875284611965122) (lf 68725987057755)) (node (node (lf 101715094462613) (lf 7852564565) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 100065759117336) (lf 3557187619) (lf 3557187619)) (lf 120410416455883) (lf 140202699579599)) (node (node (lf 1318945) (lf 2072801) (lf 1318945) (lf 1318945)) (node (lf 35737953542169) (lf 1917034) (lf 35737953542169) (lf 35737953542169)) (lf 132505178579145) (lf 125909316706469)) (node (node (lf 1026919682631049378) (lf 3522857) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 864796144030826654) (lf 131957099724906) (lf 864796144030826654) (lf 864796144030826654)) (lf 122609976631447) (lf 109412288176132714901618730))) (node (node (node (lf 117110136283283) (lf 9372026984762366017742) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 3539301) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 123709890978005)) (node (node (lf 87421711769747) (lf 8389615723) (lf 87421711769747) (lf 87421711769747)) (node (lf 93091568025198314593337364) (lf 1376296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315529805) (lf 12986944728738600517712)) (node (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (node (lf 101716973658265) (lf 117661166649416) (lf 101716973658265) (lf 101716973658265)) (lf 14430150867) (lf 108203214755541699262988326)) (node (node (lf 127005338443943) (lf 3178813) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 53332287332377) (lf 62129722712165)))) (node (node (node (node (lf 11275534473) (lf 130307900350669) (lf 11275534473) (lf 11275534473)) (node (lf 92919941079177) (lf 3375433) (lf 92919941079177) (lf 92919941079177)) (lf 13624729795) (lf 14564270233)) (node (node (lf 10256777031044749778962) (lf 16175145169) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226791) (lf 3506545) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877828) (lf 53332690034775)) (node (node (lf 10805813397) (lf 14020088509751603462204) (lf 10805813397) (lf 10805813397)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (lf 6375989323) (lf 6913024067)) (node (node (lf 15235080355) (lf 3227925) (lf 15235080355) (lf 15235080355)) (node (lf 106115557138589) (lf 125358687682646) (lf 106115557138589) (lf 106115557138589)) (lf 121510330785989) (lf 62129454243913))) (node (node (node (lf 1812111379) (lf 62129856929895) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 3473749) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918762827842) (lf 138003676356811)) (node (node (lf 1253401) (lf 679987) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 3473789) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 123710025195735)) (node (node (lf 6375858207) (lf 115457101795695841518534718) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552530070) (lf 128655075131446) (lf 855785096552530070) (lf 855785096552530070)) (lf 1712209) (lf 59930162520133)) (node (node (lf 99517145063587) (lf 3277089) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823350956063) (lf 131956428636256) (lf 69823350956063) (lf 69823350956063)) (lf 52232641372183) (lf 16175145189))) (node (node (node (lf 29138736029715) (lf 132507192090831) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 3375457) (lf 7315267629) (lf 7315267629)) (lf 1026937276964864197) (lf 68725718605901)) (node (node (lf 119307280490633) (lf 8523800663) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282405043) (lf 116558433779736) (lf 12282405043) (lf 12282405043)) (lf 120410416439491) (lf 9371954918371161194654)) (node (node (lf 35736342732825) (lf 1843393) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107974313) (lf 109964048269376) (lf 101717107974313) (lf 101717107974313)) (lf 1080987069898670280) (lf 130307497435301)) (node (node (lf 56627600613411) (lf 3375413) (lf 56627600613411) (lf 56627600613411)) (node (lf 1144019320927797406) (lf 139654083887216) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 999917878962176150) (lf 130307900334283))) (node (node (node (lf 117110136348821) (lf 9372026984762097385646) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 3457383) (lf 3288719403) (lf 3288719403)) (lf 127008023060679) (lf 121510733455565)) (node (node (lf 86871888846994) (lf 8255266907) (lf 86871888846994) (lf 86871888846994)) (node (lf 101716973740197) (lf 117659019165736) (lf 101716973740197) (lf 101716973740197)) (lf 14027432139) (lf 12986944727638820388896)) (node (node (lf 1008911880453079192) (lf 3178761) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953526441) (lf 126457259802696) (lf 12953526441) (lf 12953526441)) (lf 14698602707) (lf 128108608643239)) (node (node (lf 127005875298467) (lf 3375425) (lf 127005875298467) (lf 127005875298467)) (lf 12953575585) (lf 119311441764553) (lf 68726792478821))))) (node (node (node (node (node (lf 141841429446674) (lf 62129722662989) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035927981531660455) (lf 3522881) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7121298999747529801888) (lf 14564384969)) (node (node (lf 954862087519273109) (lf 13577312605488510992432) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243499) (lf 3441003) (lf 4228243499) (lf 4228243499)) (lf 963883583378350274) (lf 123709890928845)) (node (node (lf 4093878299) (lf 17114816731) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 128654135607336) (lf 103916265447589) (lf 103916265447589)) (lf 14832771277) (lf 15101305049)) (node (node (lf 3422855203) (lf 3244301) (lf 3422855203) (lf 3422855203)) (node (lf 35738221977645) (lf 117661971955796) (lf 35738221977645) (lf 35738221977645)) (lf 8043744303020015894674) (lf 127008828350631))) (node (node (node (lf 1679517) (lf 132507057823949) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 3539273) (lf 97318121808009) (lf 97318121808009)) (lf 8338874188302428700867) (lf 104576584816600607743361050)) (node (node (lf 118208171548823) (lf 958547) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 3473779) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125765) (lf 69825498701911)) (node (node (lf 14832607389) (lf 16980484285) (lf 14832607389) (lf 14832607389)) (node (lf 93696104730988573316399126) (lf 138550545711156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14027448523) (lf 15772459235)) (node (node (lf 29139809902627) (lf 3375385) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971869) (lf 139652339056726) (lf 139100905971869) (lf 139100905971869)) (lf 119311307415701) (lf 57731139051561))) (node (node (node (lf 10134659219) (lf 62129856897071) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 3424599) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 9224371956933029675162)) (node (node (lf 84628054144109948558278664) (lf 1859795) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 864788446912544936) (lf 3408255) (lf 864788446912544936) (lf 864788446912544936)) (lf 8560262142083443753096) (lf 140202833862871)) (node (node (lf 10671579287) (lf 140203773386943) (lf 10671579287) (lf 10671579287)) (node (lf 35737953558581) (lf 1638472) (lf 35737953558581) (lf 35737953558581)) (lf 62127843418185) (lf 107598678058756990325784612)) (node (node (lf 99517413531813) (lf 3309861) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691372719) (lf 131956697071716) (lf 106115691372719) (lf 106115691372719)) (lf 103367511432038389123694614) (lf 16175145129))) (node (node (node (lf 46732801155093) (lf 140203773485287) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 3514795) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 68725987057741)) (node (node (lf 7969822186296669536392) (lf 1908953) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 819754100241744018) (lf 126454038577176) (lf 819754100241744018) (lf 819754100241744018)) (lf 1053955576194228418) (lf 53332690051153)) (node (node (lf 10625756950164884652056) (lf 3219847) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953526455) (lf 125357211287616) (lf 12953526455) (lf 12953526455)) (lf 5704933443) (lf 1062977070777794724)) (node (node (lf 56628003266595) (lf 3522869) (lf 56628003266595) (lf 56628003266595)) (lf 35738222010401) (lf 53332287348821) (lf 9224444023324234498250)))) (node (node (node (node (lf 13020446866) (lf 68726792429645) (lf 13020446866) (lf 13020446866)) (node (lf 26940786663433) (lf 3195205) (lf 26940786663433) (lf 26940786663433)) (lf 6644359235) (lf 15101272277)) (node (node (lf 30238650343447) (lf 16175194349) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 3309935) (lf 11879702699) (lf 11879702699)) (lf 1035945575865442498) (lf 139103053717661)) (node (node (lf 4093878293) (lf 68727732019261) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571364) (lf 100067638165556) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906611405) (lf 8302034753247350751392)) (node (node (lf 87650737709102135901454371) (lf 3162383) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311901) (lf 126458065109076) (lf 68723839311901) (lf 68723839311901)) (lf 102762974726248130400632900) (lf 1044962122311188646))) (node (node (node (lf 148439304618014) (lf 9298240007368016167116) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104447385737) (lf 3178833) (lf 128104447385737) (lf 128104447385737)) (lf 46734412128323) (lf 138003676373211)) (node (node (lf 118209782145171) (lf 974931) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 3449251) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125705) (lf 52232909938767)) (node (node (lf 2214846487) (lf 69826975227999) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091735) (lf 109963377180726) (lf 105015777091735) (lf 105015777091735)) (lf 13893198023) (lf 15504007363)) (node (node (lf 55528357437477) (lf 3490073) (lf 55528357437477) (lf 55528357437477)) (node (lf 1135012671898615964) (lf 128657491050586) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 972894631594852500) (lf 128108608659657))) (node (node (node (lf 10403111059) (lf 69826438324303) (lf 10403111059) (lf 10403111059)) (node (lf 128654538801323) (lf 3359067) (lf 128654538801323) (lf 128654538801323)) (lf 125907840344261) (lf 1810525)) (node (node (lf 84628054252200188107194376) (lf 8389566565) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1080969475564863656) (lf 3539327) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 12175256455500821782594) (lf 122610245099679)) (node (node (lf 14966579351) (lf 2089185) (lf 14966579351) (lf 14966579351)) (node (lf 35737953558553) (lf 1835104) (lf 35737953558553) (lf 35737953558553)) (lf 12396716465226540220488) (lf 128108474425541)) (node (node (lf 810742502202319010) (lf 3424553) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 140200686117023) (lf 131956831289446) (lf 140200686117023) (lf 140200686117023)) (lf 122610110881943) (lf 61030211084363))) (node (node (node (lf 117108257235091) (lf 140203773485231) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 3424613) (lf 12685025453) (lf 12685025453)) (lf 12027664488512367419458) (lf 105180088500219139439820828)) (node (node (lf 50029859676187) (lf 15571026104) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661720085) (lf 139648178307096) (lf 33538661720085) (lf 33538661720085)) (lf 7315497035) (lf 53332555800609)) (node (node (lf 106113677910169) (lf 3350935) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288703145) (lf 138551351017536) (lf 106115288703145) (lf 106115288703145)) (lf 5839151123) (lf 61029808136231)) (node (node (lf 100616656707747) (lf 3473719) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238511067168) (lf 53332287348761) (lf 9224435015574619766954)))) (node (node (node (node (lf 145140366901257) (lf 132507057873101) (lf 145140366901257) (lf 145140366901257)) (node (lf 89464347826477860678565896) (lf 3211591) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624713411) (lf 14564368537)) (node (node (lf 47832446984211) (lf 16175177961) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 3441009) (lf 11745452199) (lf 11745452199)) (lf 57729259987013) (lf 9298167940976811278492)) (node (node (lf 10537361557) (lf 14020088513050675216444) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 116560312827956) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 6778806339)) (node (node (lf 15235063971) (lf 3293455) (lf 15235063971) (lf 15235063971)) (node (lf 11658900736126696652828) (lf 139652204838996) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 102762974726246480931749908) (lf 62129454243941))) (node (node (node (lf 13825851550) (lf 9298226494919463764140) (lf 13825851550) (lf 13825851550)) (node (lf 8560081976655523119240) (lf 3375445) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 121510733373595)) (node (node (lf 963870386017198226) (lf 1007667) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 97318524526761) (lf 3391869) (lf 97318524526761) (lf 97318524526761)) (lf 119310502109321) (lf 69825364451359)) (node (node (lf 4228112411) (lf 14093884496544902398014) (lf 4228112411) (lf 4228112411)) (node (lf 100617327796375) (lf 123157516910646) (lf 100617327796375) (lf 100617327796375)) (lf 16040714439) (lf 8634112179769926238370)) (node (node (lf 10773348923201055662114) (lf 3244315) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356211743) (lf 125359358771296) (lf 35738356211743) (lf 35738356211743)) (lf 48934106488855) (lf 15638257865))) (node (node (node (lf 14161240211) (lf 110620845065368920025317422) (lf 14161240211) (lf 14161240211)) (node (lf 3288703019) (lf 3277149) (lf 3288703019) (lf 3288703019)) (lf 1026932878649893058) (lf 53332555816989)) (node (node (lf 119307280507029) (lf 7852564533) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 1245208) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 140202699579551)) (node (node (lf 35736342749209) (lf 2072769) (lf 35736342749209) (lf 35736342749209)) (node (lf 31339638497305) (lf 1966192) (lf 31339638497305) (lf 31339638497305)) (lf 1008921229322191048) (lf 130307766132933)) (node (node (lf 1026919682631073957) (lf 3195179) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1144019871287656622) (lf 138554169589866) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 118211661586583) (lf 138004750246123))) (node (node (node (lf 99516339658901) (lf 9372026984762366017710) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 3359079) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 123709890977997)) (node (node (lf 120407194837147) (lf 8389615707) (lf 120407194837147) (lf 120407194837147)) (node (lf 93091568007182266614972436) (lf 105564391079976) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6241755205) (lf 12986944728738600517664)) (node (node (lf 864779649745649816) (lf 3514795) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12416622761) (lf 119860189937736) (lf 12416622761) (lf 12416622761)) (lf 14698586323) (lf 108203214782563847118569510)) (node (node (lf 127005875314855) (lf 3277117) (lf 127005875314855) (lf 127005875314855)) (lf 12953575613) (lf 48933972287513) (lf 68727060930667)))) (node (node (node (node (lf 13423018121) (lf 130307900350637) (lf 13423018121) (lf 13423018121)) (node (lf 128104447402149) (lf 3408201) (lf 128104447402149) (lf 128104447402149)) (lf 14161600707) (lf 8265118743802991411352)) (node (node (lf 10256777044239291965458) (lf 8892402629997261095088) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040452263) (lf 3539313) (lf 16040452263) (lf 16040452263)) (lf 99135754527523827993837576) (lf 53332690034767)) (node (node (lf 12684894365) (lf 16980599021) (lf 12684894365) (lf 12684894365)) (node (lf 93696104730989123407855654) (lf 125356405981236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7449731147) (lf 6913024035)) (node (node (lf 12013887651) (lf 3211543) (lf 12013887651) (lf 12013887651)) (node (lf 139101174472885) (lf 126458199326806) (lf 139101174472885) (lf 139101174472885)) (lf 121510330785941) (lf 62129454243881))) (node (node (node (lf 1812127763) (lf 69826572574827) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 3490133) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 138003676356763)) (node (node (lf 18143619768341) (lf 111830139851395718072385586) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 3506557) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 123710025195727)) (node (node (lf 10805829787) (lf 17114816703) (lf 10805829787) (lf 10805829787)) (node (lf 828762948696850582) (lf 131953610063926) (lf 828762948696850582) (lf 828762948696850582)) (lf 53331750412361) (lf 59930162274341)) (node (node (lf 125905424130211) (lf 3424547) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823216672815) (lf 138553498501216) (lf 69823216672815) (lf 69823216672815)) (lf 103367511432038939215151174) (lf 15638241481))) (node (node (node (lf 46730922074131) (lf 132507192090799) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 3408225) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 68725718605853)) (node (node (lf 119307817394313) (lf 8523800631) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148170915) (lf 117657945423896) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 9371954918371161129118)) (node (node (lf 53328528777241) (lf 1144052859925168320) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974297) (lf 116561118134336) (lf 101717107974297) (lf 101717107974297)) (lf 1080987069898653896) (lf 1062977070778040516)) (node (node (lf 30239724216359) (lf 3391797) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (lf 972895731106496662) (lf 138004616011979))) (node (node (node (lf 810733705035423890) (lf 1974385) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3288719399) (lf 3506535) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 139103053766869)) (node (node (lf 119857371898002) (lf 17114833147) (lf 119857371898002) (lf 119857371898002)) (node (lf 101716973740181) (lf 119858042454056) (lf 101716973740181) (lf 101716973740181)) (lf 13758980293) (lf 15101321437)) (node (node (lf 1008911880453062808) (lf 3211529) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953526425) (lf 128656283091016) (lf 12953526425) (lf 12953526425)) (lf 14430134467) (lf 131407277777095)) (node (node (lf 127005875364007) (lf 3408193) (lf 127005875364007) (lf 127005875364007)) (lf 12953559225) (lf 14564384981) (lf 59930565189677))))) (node (node (node (node (node (lf 1335443) (lf 62129722662957) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 3547567) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1597507) (lf 119311441666201)) (node (node (lf 1237015) (lf 13577312605488510795824) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 3457387) (lf 4228243495) (lf 4228243495)) (lf 1035941177416278210) (lf 139103322218709)) (node (node (lf 2214830101) (lf 16846250203) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 131952670539816) (lf 103916265447573) (lf 103916265447573)) (lf 15906513101) (lf 15101305041)) (node (node (lf 2886000675) (lf 3260685) (lf 2886000675) (lf 2886000675)) (node (lf 35738221977629) (lf 119860995244116) (lf 35738221977629) (lf 35738221977629)) (lf 1744981) (lf 131407143297191))) (node (node (node (lf 1679533) (lf 132507057823917) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 3162443) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 104576584825607806998102042)) (node (node (lf 118209782161559) (lf 958515) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 3506547) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 53332690001951)) (node (node (lf 8117414157133615939732) (lf 16980353213) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (lf 14027448519) (lf 15369789635)) (node (node (lf 55528088969251) (lf 3408153) (lf 55528088969251) (lf 55528088969251)) (node (lf 864795044384964764) (lf 123159932829786) (lf 864795044384964764) (lf 864795044384964764)) (lf 121510330671253) (lf 62129453998121))) (node (node (node (lf 10403094675) (lf 69826572574799) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 3473751) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 9224371956933029609626)) (node (node (lf 84628054252200188107210772) (lf 1859763) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1080961229026328744) (lf 3441023) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1663051) (lf 123710025162911)) (node (node (lf 12819095707) (lf 1148555359906676926) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813353) (lf 1736788) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192781) (lf 107598678076771388835266596)) (node (node (lf 125905692598437) (lf 3211559) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691372703) (lf 138553766936676) (lf 106115691372703) (lf 106115691372703)) (lf 119311441748167) (lf 15638012073))) (node (node (node (lf 46732801187861) (lf 131407411994831) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 3539297) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 68725987057693)) (node (node (lf 7969822190145161576584) (lf 1908921) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 128653061865496) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 53332690051105)) (node (node (lf 88521357631641) (lf 3227907) (lf 88521357631641) (lf 88521357631641)) (node (lf 101717107875993) (lf 126456722931776) (lf 101717107875993) (lf 101717107875993)) (lf 5704933395) (lf 1892455)) (node (node (lf 56628540137507) (lf 3359031) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779568176) (lf 48934106603593) (lf 9224444023324234498218)))) (node (node (node (node (lf 1122313) (lf 68726792429613) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3227973) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644392003) (lf 123709622493337)) (node (node (lf 47830836387863) (lf 16175194345) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 3342703) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 9298167940976811344076)) (node (node (lf 6241361941) (lf 68726792364093) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571348) (lf 1474612) (lf 846777897163571348) (lf 846777897163571348)) (lf 8707854109071898132676) (lf 1859683)) (node (node (lf 11208532131) (lf 3211535) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 128657088397396) (lf 68723570810925) (lf 68723570810925)) (lf 102762089264516544363790356) (lf 1071984270166769830))) (node (node (node (lf 1433759) (lf 9298240007368016167084) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 3211601) (lf 101716705222793) (lf 101716705222793)) (lf 55530505150531) (lf 122610379350171)) (node (node (lf 118209782210711) (lf 974899) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 3187075) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147913) (lf 69825364451415)) (node (node (lf 4228128799) (lf 69826438225983) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (lf 14966972619) (lf 15504007331)) (node (node (lf 55528894308389) (lf 3522841) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135011022027194524) (lf 131956025983066) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 990909030104334484) (lf 128108608659625))) (node (node (node (lf 12013723795) (lf 69826438324271) (lf 12013723795) (lf 12013723795)) (node (lf 128654404575394) (lf 3391835) (lf 128654404575394) (lf 128654404575394)) (lf 125908377215173) (lf 53332555817045)) (node (node (lf 88520954929301) (lf 8389566549) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 92369177608216) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 140202699612367)) (node (node (lf 14966841503) (lf 2089153) (lf 14966841503) (lf 14966841503)) (node (lf 31339772715033) (lf 1867876) (lf 31339772715033) (lf 31339772715033)) (lf 123709085573321) (lf 128108474425509)) (node (node (lf 1026915284316102818) (lf 3457321) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200551833775) (lf 138553901154406) (lf 140200551833775) (lf 140200551833775)) (lf 119311441649815) (lf 109412288176133265261609034))) (node (node (node (lf 99516339626131) (lf 140203773452495) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 3457381) (lf 15906250925) (lf 15906250925)) (lf 12027736546106405347394) (lf 105181121531399715726917660)) (node (node (lf 50029725442067) (lf 2056315) (lf 50029725442067) (lf 50029725442067)) (node (lf 93089501971846011145191444) (lf 98967321215016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448837) (lf 53332555735073)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288703129) (lf 139650862661696) (lf 106115288703129) (lf 106115288703129)) (lf 6107586627) (lf 108203214782563847118798918)) (node (node (lf 127004935774371) (lf 3506487) (lf 127004935774371) (lf 127004935774371)) (lf 11806208974138999439392) (lf 48934106505241) (lf 9224444022773874507946)))) (node (node (node (node (lf 145140367032329) (lf 132507057873069) (lf 145140367032329) (lf 145140367032329)) (node (lf 97318121824421) (lf 3227975) (lf 97318121824421) (lf 97318121824421)) (lf 14161584323) (lf 15101272265)) (node (node (lf 47832447049751) (lf 16175177937) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 3457393) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 9298167940976408625308)) (node (node (lf 12684861595) (lf 14020088513050138345532) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (lf 7449747535) (lf 6778806307)) (node (node (lf 11476983971) (lf 3326223) (lf 11476983971) (lf 11476983971)) (node (lf 11658900734476825231388) (lf 119861129461846) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 102762974726248130400518164) (lf 57731273498697))) (node (node (node (lf 1204243) (lf 9298240007367613317292) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 3391829) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 138003542139035)) (node (node (lf 963870386419859607) (lf 811091) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 106114751783085) (lf 3416479) (lf 106114751783085) (lf 106114751783085)) (lf 128106595131529) (lf 69825364418639)) (node (node (lf 4228112407) (lf 14093884496544365527102) (lf 4228112407) (lf 4228112407)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (lf 16040845519) (lf 1876069)) (node (node (lf 10773348927599370608674) (lf 3277083) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 69823350956087) (lf 126458870415456) (lf 69823350956087) (lf 69823350956087)) (lf 52232641470535) (lf 15638257833))) (node (node (node (lf 7748434236364146507923) (lf 110621361574202983892762670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 3342685) (lf 3288703013) (lf 3288703013)) (lf 1026937276696404162) (lf 68725718605909)) (node (node (lf 101715094462601) (lf 7852433461) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 105563317338136) (lf 3691405347) (lf 3691405347)) (lf 129206375243971) (lf 9371954918371161194702)) (node (node (lf 53328528793625) (lf 1974497) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953443865) (lf 2064508) (lf 35737953443865) (lf 35737953443865)) (lf 1080978823360118984) (lf 130307766132901)) (node (node (lf 1368103) (lf 3309867) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656606) (lf 139653681234026) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 122609976533143) (lf 131407546245323))) (node (node (node (lf 117108525703317) (lf 8855513644349823500462) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 3408231) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393167559) (lf 139103322218715)) (node (node (lf 120407060603027) (lf 8523833451) (lf 120407060603027) (lf 120407060603027)) (node (lf 93091568025196665124454420) (lf 109962437656616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7315497029) (lf 12986944728738600452128)) (node (node (lf 1008894837821505688) (lf 3547567) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12416622745) (lf 123158724870216) (lf 12416622745) (lf 12416622745)) (lf 14295916739) (lf 108203214782563297027211302)) (node (node (lf 100617059360931) (lf 3277119) (lf 100617059360931) (lf 100617059360931)) (lf 12953575609) (lf 53332287234073) (lf 62129722712141)))) (node (node (node (node (lf 13423149193) (lf 139104127639757) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222823) (lf 3424585) (lf 101716705222823) (lf 101716705222823)) (lf 15235342531) (lf 1794139)) (node (node (lf 100615582834835) (lf 974965) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 3359091) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485877768) (lf 69825498701915)) (node (node (lf 14832378013) (lf 16980599005) (lf 14832378013) (lf 14832378013)) (node (lf 93696104730989123407855638) (lf 126455917625396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6375989319) (lf 7181459523)) (node (node (lf 15235113123) (lf 3227927) (lf 15235113123) (lf 15235113123)) (node (lf 139101174472877) (lf 128657222615126) (lf 139101174472877) (lf 139101174472877)) (lf 117112149942421) (lf 57731273269289))) (node (node (node (lf 3422740499) (lf 62129856929871) (lf 3422740499) (lf 3422740499)) (node (lf 1342097980676988962) (lf 3539285) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 11953940565911115702338) (lf 120410684874907)) (node (node (lf 13745439023113) (lf 2056419) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 3539325) (lf 106114751766697) (lf 106114751766697)) (lf 8560226109437932765320) (lf 140202833862875)) (node (node (lf 10805829783) (lf 17114718431) (lf 10805829783) (lf 10805829783)) (node (lf 855785096552431766) (lf 138550679928886) (lf 855785096552431766) (lf 855785096552431766)) (lf 62127843434569) (lf 107598678076773038304280644)) (node (node (lf 99517413499043) (lf 3522851) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672799) (lf 139653010145376) (lf 69823216672799) (lf 69823216672799)) (lf 103367511432038939215151126) (lf 15638241449))) (node (node (node (lf 46732801122323) (lf 140203907735783) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 3440993) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 53332555767885)) (node (node (lf 6789122479188201341064) (lf 7986798679) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170899) (lf 119856968712216) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 9371954918370892693662)) (node (node (lf 53330676293661) (lf 3162371) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416639157) (lf 117660629778496) (lf 12416639157) (lf 12416639157)) (lf 1728595) (lf 1062977070778040484)) (node (node (lf 56628003282983) (lf 3424565) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260913) (lf 999917878962077846) (lf 131407411962059))) (node (node (node (lf 954848893111279762) (lf 62129722499121) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228259887) (lf 3539303) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 121510733455517)) (node (node (lf 1286173) (lf 16980599019) (lf 1286173) (lf 1286173)) (node (lf 103915996995749) (lf 123156577386536) (lf 103915996995749) (lf 103915996995749)) (lf 14832738507) (lf 15101321433)) (node (node (lf 1335331) (lf 3227913) (lf 1335331) (lf 1335331)) (node (lf 12416524441) (lf 131954818023496) (lf 12416524441) (lf 12416524441)) (lf 14430134419) (lf 131407277777063)) (node (node (lf 819750800968704162) (lf 3440961) (lf 819750800968704162) (lf 819750800968704162)) (lf 12953559217) (lf 119311441764505) (lf 68726792478797))))))
set_option maxRecDepth 524288 in
private def p1217555 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16426e2c8bf1b8707ec3c84dc183f61e32686c1611a1936fe272864a940b0fa44bbc977140936f62338dbb90961dba6dcc6a5126136de2b086610b2233ac48c4db582c200441ab80cc97df2fbc5364db386be0b6c1864db18a92220a6d7c549111536b642587709b5710ac22f849c9b5315ac4b04da78ff6244a6d2c5650ace30326d1c0cb1b43279c56189a49b3f20e43c449639562258a6cec16107dd306e60d802c9b3711742e04d99812217026cbc25d04ae0fba603c4670a92220c5488ac311be301a6cac2d1063d1f4e3e987d109da13326c9c159076a0fb265cc065197136460eb8770930326040104d8f801613926c6c5611b1701942c84d89886e1cfa6c3c2d512c1304e64b873e92c325846094d8588ce16f26c1c06505e5360621b8cb58e7e29bc2c64a8d920e15ec65a4855805a21544ca8a591519289e5578a268757105427e845887530eac01183a89aff063c19783109afb15d43224d7b809e02c26bcc3611aef07d411c439f87420e7a6bac5070a061d726b9c86303f21e2a6b8c361067134fe2418d3e9adf03d43214d6d8a12114a6b5c57d0902359c3c485e110c621846b4c0af0069359e00584811acb1e246b1c78d10c607fa6b0cd6116ee180c5b94d618c0a185c5cc4d5f8a1211626a9cd531abe2bdc3d18b789abf1e9c3d08b009abb2e0c3d28bc89aa7354c5e24d5b8e461d826acc355002203326abcba50bfa2e526aac2d11651354e5bf87a5160d30863418c20873b0e741874d5188f21e226a7c8c50b5935364378034995b17fc6564d4b80ee1a242d84d4983ae08426a3c8f91a45351615f823a9a8707b419e4d4191920cea510ca99144134fe43087889a7b1fc43ae4d3b83f60cf269cc69b0de934de13880289a6b0edc4994d3394d221044bc8ac1127534c60eb833c9a5f2444696cc87156534ae3f888869a531a946914d2799120bba692cac314d1348e46e8d21876e24d268fc6a519c6347663d85bc948b2ab45224d1b985a16f268ccac31481345e61289309a2b0ac410a4d1398da29a21e0c02d078227de4c98a8b13ed3446233876e9a1f1c944654ccf8a2a333a4cbc31b07d925b6016896d132d34362a486f89a1729d45618a1a999b15ec6664d099996128266bccd70b1d28de51b8ab714b9335666a8a1e9a0f22ec2c94d058826121a681c8d910a224c2680c907119533fe1af88ec99fb209401449d392ee274a4e6caad139933ee6438a6899f3053c67bc29b07b133d6676891499e7325c6344cf18d5224e2677c44f0eb933b65f789de99d72fbc51c4ce99082339e388876e8e931c443b947438e86228c3a44ce583ea1e2a671c6a511b624d2670ca6b1395337e23d878899bb24c466dcc8714b5336614d803499af28e437d8cd592e2297a612cc251581334e22e876e99a327744fe4ccf8a2e24c24f9c9f30729277655b89dc999b1aec2ed4ccb943a29ae55b8a6a935b29944d64cc998da296a663c84b0eed33164f38cc3958627ea4d8caaf136133063e38c8a8b2f24d429189328b1f163c452859693672ac44d94cbf8b7a14844984cbd908e24c265dc451005132e62b08592996f0b6c1af833a939f2784108897392e6273a65ac6c91967137c3254cb1905600a2657cab7156932b62b985dc99570c74654cc0913b5329e480864492df25bc53b4ca58d3e24d2651c6990bb5328616d83590675327e36685e0993b15d4339864493cb25dc4f2439f873e00a264dc2db06b60cf264cc9751479325e2c98a6f94de2a6451d4c9585ea324e51e8c9194ca278a647ca1d191b2adc51b4c8b86ea23b2644cc3513c1321e5618ac0990b231c1864c838d96178217cc65312290bbe17788a705f1320623d8c7498ff12744e88a2392ea288a63ec46b0b7a148c3b74c7b948a2ab45634c7988f61e3263bc991142f2aac50b46ad91be15a4356846b0b7931d62b985fb0bb931ce16d835f067931c623d87b50c0a1e3446285dc98df276c636cac314e931ae284802898d3234c21b874498cf1c443a04c65873200a2631c5730bfa176a630c2d115822b1c4bc897113b627ec4f582f307d202f418f4c5f84f608fa62ec40b09d6133421e8c5b944e2abc5054c598ec21d7c28588270051315e3b0875f0a16114a626c5351899315643885350069314e38987f30fa131460f787b70f19313e38987fb0f9d2a065618a80989b0a7c01a4bfd91a22ff2625c1d70341312641d8bb6988f1ca44654c45812e025461d4c4395c231060328b1a987f27b461eca9914f530ee0f381e917e72fcc0024c3980b2164261bc1a30ec530d64b98a6e9867024418f4c319166228421b85e70b1930be0f0831c985b30945204c2b8da230a63678034984f1cac4654c2592f228d2611c7630eba1efc0e64c0b800a06c46054c218d0200a260fc7e70fde09d460ec5010051306e4c78c19804225964b28982982f20ec3b84c1592c2017c609c95f0009304639884e10fd9303e0338c0d800a302e010895f155e2602604cac313cd301e53a876e980b208440f80289807137c36786409803231c5f34bff90062ff61c4891297f711ec2ec4bf9886e2dda5fbc8df0edd2fd626d842497e700b44b18ab1131d2fc64c7802c97df25c455c4bed883210543f24beb8afa15fc0064be9814e17725f3c1f50f192f9600c823697c706ec1884be180f216b25efc1150051) (ReplayFast.packedGroup 6 0x1c7400281b512be2abc4e04f6184c60b227afc16106a60fa27aecac71d093d6e26f86409eb3137c3f64f57958224ca7aac49111053d4e26f872b10ce1f927a8c4df0a712a66209878c950f2a645434f4f83ae3d3622e878c9e97321c6e74f4385e2277e55689de95072adc541498f8d4a3cca4c1c8f11e8a2134016898f1562260c7a188010ffe00827a4c44d0ec93d1e40d87e509fa1d7240bc815102e00a24c6c98d0059385e2338e16887f127c2508409087d3d16333839112293d0e489891107220e3c33280209e830a2c144831c9e7f0efc35589349e7b01841c882f29313008452c89889e7722dc39f4f3991e63cde3fa89129e6b194c5c34e2d8a9238b46dc4a97952e2a645304f3385a2238c0488349064237ac2e14f31995e290a77dcefb11053cbe69e88829e5b021c1904f2b91e2244a4b1c96300092596159802112ca2762507caab141d3ca645d8dd89e4f28bc506cab114193c960c881d29e4714ec22e84c29e4311743c44f1f9582221278ec0190c36039a78dc8f50ca6244278cc09115b53c5e63d8dd89e2b23840f3871d0ee127de46085da8787210c422802d13ee0f0a789c50110653c4642589309e1f11cc2ee4f0d8c0a23b2785c1d704713c2623985d89e0f1b2c4a34f058af6232a781c9a5019505de09e811302ed3bfe77f876e9c57220c53ace2b14e93c062b48b869dff22dc2e04efd910a3bee4898ef9995e2a4a67ec44d0eb920be016898d12f5209e4138cfc905b20b4013882e9c1701547054c5391e6314a509caaf14253bde3a087430e2a10ea77ac9070fcd3bce38888d910821dc2778c1f50671372e6e58dce9ddf1e8c6eb4eed9dda23744718ba49ddb2cc446d8b409dd72ca44718b489dd32f4446d8b9c9dcf07ec1a04cc3804a008c41843d78296053c63143d587ae00bc1ea4a4199862902772cab914be199c48a81090de93b8e1df8ee18d7224d26e0c72f1b813b7e04885ef0b8138de45a88b914f73a1c4994a798eea29e453d8aad15322b1c4f68e3712653b7606480c702c22bfc0088b769db71214293853511393b66346868b005108ae115822909893b5e35186f90a2616f21fec3fd07ea0ce276ac025004e0e9a769c14f07b13b462a4883b0f361fd44414ecf8bca374a766c311061a048403f4ecb878e028c19d4ec9920a2d626c0c7111b0132d62b185f119692a8655088bc9d8f1eec5a74ec58b1a323c24e4ec3886e2d12760c6d50da600d275fc5f10ac6375275ec11700513aee46b88d517153aae2b98eaa9d6306bc7588d249d73052c2f04eb78012002c7394eb58c8a191c21084e49d671c443898bca931b2abc4c64eb199120bc2757c41509c93ab63088b749a271dbc689873e9bcf22f46f385bc9d5717f42d54ea9805a02644c98a8b134129be2c68a6f0e8939e646f8e789d4f1e5421b849b191e1632752c2d118653a8e47987fb122136e64788db89d4323c44884e9f8562222a74ec7950e7d3a6e18487609d33233c40184371d2f2444675858c94732ab451c4ab591a22ad274ac8cd0f422444749cbef0e8129b65568a6c9d232b1c4d4caad13513a1e7438ac89d1f0edc1688e67068a3a2a746c8f1100633a47198910943f2ab450f4e458bf63912745cab913d60c7a744c073061d27c650389f09d0f30f43b74dbf801201346df4e8591ee24ca741c05301f53a063918e7c9cff002424080b10bc139f616d88ca9cf71c444018d8886f30de42024ab5956e2ad273cc5bd0ede39de61e8a469ceb107c739c2e5119537e62f58df89ce337c44984e6f83de1e2a736c8390fc939ae1d883389cd31eac3c54ab5956a2442733c38911a22452732cac91112398e54c8a969cc3119c72fc5490935397616f88ca9cb715cc2ec4c918e4607243d78760947b28f464882f29cb31fcc7284e579082119c72acd1d1261394e048834d1bb20edc6f5831e8b0b001c00585849ca31c4c3a04e4f91720c72726c31f188a0c724c8c9910059392e3d4875c9c93336c37a4e478df6298e5328a629c8b15cc5fd4e4391e61fd4488497192e201644ef82f29c8311243ae877d084938fe0b08dd91c7b38e437a4e3b8706245271ccd1914b538de45a831c9c6b21044984e3398da2aca718c915035e38be55f89e505e138b64418ac1958238ae5618a909c5321ec3f24e2780f203a2712cd2d1229388e69689309c43274c10a4e1f995e297270ec8ed06ca257270dc36b01cd386641d8e178e321dba70ac3b10639384e16882f09c1b0164706497592ea298a708c0730625383e0538cac9c1b109c2d64e0b9bd2232a692c8d5035e319a4f3cd2513cd373e47b8dce9c13082c4424e078fe21cfa63bc46d18ee00b2702c47b0f6a18142614e038be638060b086f49bff019417a4dfd83c21dc26fdc5f11bf31524379496f83c222f43b8896f154137de1db8d231beb0c746f9cac713d72ab44f54df1958e37be5568a789bdb2b2c64c858c92eb36bc4ba8a9a9bd7292453289ee9bd3001c00487349bcf290c55b8aa09bcb297437a4de391be158423384370b7a30b42c64de19a36371a6ecc8e31bb1377e15882129bbb0ddc0744ddb91ae36326ecc0910b7d25e651a88e3012225e452085be9ba337441794dd7856222126eac4370b19374e2b0858c9ba334644ed4dcf907a24c26e6c58301f5372e67d87409b930da419e4dc78ac2)) (q (ReplayFast.packedGroup 6 0x1c745f9506390b21e22830ca39084e164a82fc4130bc14176331865f1831416e0d281ab1b49416664482f4992b019464a8d8aa0af15942b38960a0ab37ec574505396ca1eac5b350518a9217dc3794d8b8be6362a827c27d1319413634c808718c515c62b88966a0971d145f884f71831285e2fb80111322127c2508a172093102423850478fe641162a4883d1105410e3e18bda8927124c24886f2a08315cc2ff903f814e176a81ec1df03b62fca81dc5430de540e621390378ec21d7413981cc8aab35d42aa5035814e0cea819c2b1198d40c60f08daca02740c42a49013167940c65ad8365165940be5e9854916f940b65138980a0371eac3dd901b0a922f32802c5e50ac22b1c5658a39148a40144cc502b946e1632814c84119ba37ea813c4270346356a4d0c969134140968128b890bce2dda812c5e50bd62dc2811cc7b126140864bb8acca03f119c73c501d8f761d7a80dc7ab0f7a2dea80cc347185d405e38c884b14922b1449850158a6a1212809c36516d540466ec8b3ca01f1c8c3d58788a01b0ac46d7500b8aee11242125009918e0cea4cec963133a02627fdca090c463fec31050078e221c4c5a8886516a5401653185bd081a1bca509c43d000a2842206c40d0a2616442c6805f092213bc5094ffb8b7a16fc7fd8133149203c416989671369400e096803d020203c27fdc7110e2e3fea1d0c3a11809284e21e8a0b1426258438e846ea003267c4c84fff85c208027feca4915893fee28c846f1ff3001450c4ff78cbe10e42c64ff596321a6c58b49b393662fc27f9c8f916953fc67f88ff3174e1abc5cc4ff38d3e1a945cb4ff1977e2e9434d8bb29fdf09143f54fed8b5a104c2ee4feb8a5214cc2614fe98a8e150460d4fe7973e2e845ce88f310761f427f2c07b07360c3a7f1c0910b853f8659d87fb166d3f7e5df865317653f7622887629fb70a6414e81a09fb307e43c84fd7902e1f927eac0330a5e3f4e3f7826904953f464798b529f9f2ba45728ed115b13f360a680b69f9714a42ad4fc982c21bda7e3cae91d3e2b3a7e2c53309193f0e47a88f3175936b638c88d91b593f065dc865317593ede7db8fbf97ae1fec5e44fbd97ae2f6c5e88fbb90761f3a7dcc14901f53ede5eb8faf17913ed67598fb38ff61cfa7d8cb431a462ca27d7c7130e7d3e3e7c78bd30ff62f127c5c9070e4a3dc47c54fad8a92004424f46d78dae14dc36e802f029a21ec3be85dc9f5714dc43d8fa9805e1b7a7d3c7330db70b7446546d78db600c436b4fa5911e22543f24fa391e22d627d0c5770e62232a7cfc14d016537ae45988b50b7e37ac1904f9d888212f27cdc14d01713e663968788989331245dc4f9785ba232c0ca830c9f2b0c3c18a82dd039d3e4e7c88af1069a2b3a7c8c35706962b4a7c7c7f510062f0a7c6c5ed0de93e2e2ba8725089213842d787e504d2192440d8bde9f132b7c0488b329f0f002c0ce84e30fdd3e163988f838e6600327c0c5ad024616a27bfc2df0af2232a7b8c67b1ee13df6056833a9ef723d45a54f7980f2038a7bbc415088a3dca7b7c00705be3dba7bac02501f516e62dc83209ee71f941348836958706445614f718c5619fc13480289edf01cc7b6c311061e3dae13881ce9ec315d427084d90c5611542d44eb1956239fe5a588f5122139ee3088de38f6a23b26dbc351035e0bc26d3c2e105c600326c0c7250aea11246b5c4e10849359e3088ce98f7a23b2134c7e504d21fba663c16106ae0fba561c26503992ade66283e695632d34556c65316952aae0d68c6695531bdc54b888a954f1e647584aa591a63602551c72d1ad52a862f28db6953f1cb46b34a8b919e39ea532c57d1cfd29662f38de2949f1e546744a4d91e6369a4fcc8d9198d0a361468f60804327e4010400593f200124d1c9f9134500b652c802c930f2a2c4c3496b951625aa4b4ca8b12d128c65458a3094532a2c51449679556259a4e1caab1385267e555899e93372aac4cd497f955625fa4eacab113a926665568998831b2ab40c64043955a010a524cab71541104655b841094132adc527499595862652503cac31499262e503898a935f281c4d749bf94ca292245ecaa9117926f655388bc93332a8c45e4995953e22f24c9caa5117910465048410831b26f40c6498b937e0632021c999008500b64ca802c930f264c0164021931600824c2c985004125ae4c38020800b25ac002496992d200124b3c96700093da628680289c9b23847264a7991c229e2753c8d31d4d3a363ca8e8c98c30d2463043c390820f0a716c8db1c593bfe46f8efe9ca7238c7294e9590063a526fbc8dd1bed39063968e409d6323547584a6f91a629ba689c7111a2536063cb8d809b6f233c6db4c7d91be31f271bc8af1c6d382e0298e0a9b7f160c6df4e7b8f3639ea6f1c8d31bc52ffe4668bfe9e7b234479e4f3f91ba3cfa771c8dd1dc53d164688f449e8f1c947a34edf91c63b7a6dcc8db1b7133a646c8ce89aff0b846bf4da7919a369a663c719198d3bce3ca8ef29dcf0b847734f1d86fe3c72765c3631d9534963cc8d249ae71cbc6b94c03920e300a628c72f18a13d9e4818c269ecb23c45fe4c4f91e6313a7b1c7bd1e193c961328f2498bf095462f4c11920e3042757c4fd1d5d366e7648b4a955f1efc47649c186460c7c0eb88bb1b361e3a4afc7110e36) (ReplayFast.packedGroup 6 0x2604667898c88db210446c88f1056624cc8dc89310f2a1c4440188cd08da2a545498a6d195e319c39f8911122613d4088825d23591b961af833888db23c442088d9056624c428f8f55126646e409d87950e22200c4668883131a25b45168a1908da1cfc61a8abb122213c4372854a88db147c20484ef08da1a942a542b390821e5438888f1100623345638ac5159229b46f78caf1cc6319c39f8ef31c122444489888504ba060427a827d022230644c489d9138a0acc7b281b29eab210446c87950e2223c440188cd237624c45638ac914da398c7aa873ea37746ec42088d90f2a1c444788803119a2a545498a9114da32bc6438c670e7e2444489893304ba10d408891b9235b30648d651bb908223643ca871111e2200c4668883110a1514248873f14d230d46438abb1266244448991b9235a044412c8c18a37321043ca8803050e09fc77991b794ea22128dac6d310de251a8d9c145016146c639691af8e5e00328d6c51f235704ec5f851a9863e0a1c190445f8ad6117c2e051a783ea0da411b51a580b60b54179442b87120d4c4ef8a6d119a0bbc178806100b622e416987410e8a2034407842b1819468e7f28c64982f1c6460b4fd39186231c7e9417382e603a28d0c6b31a05467e42c878aa33b17742998d04a33714d46824e4b88a2392a8ccc5630c45465e3578afa9cab211c2318e54a32b032c8c9c9af149546465598a070c41463e01880b2937b32644de4d8386a6360a8c6c4a7082611528c5c5750ce616aa72cc7a31cb146263f2841b0a5a12128b6cdef148a17bc8b64e59835e3962649cc930b25461e4988dcf10822f2a8c2c6c723071b0c01a5181986a264a658c829196145fe219849aa2fb15cc2d5517b9526220a8bcc719149145de2a58a33804228ca60acc15130145d621c880520d145ce3f9873ea1ff1c8c87f517180ca164a5fdc60b0ce615d486b46018c022fea8b7c5eb22db119c8b5c76f116e16f28b4c7b111d941262fb9048a2070b84881512b8a9217dc828903b0df2199c8955167855a222a8b2ca5f1dca40ec4c051639016244a05eca45147241d405e8dc69c133bcc4018e0918cd43be5638acb147229145318dc721de41d28b0c35702c20fb20edc71d03b61dc28afc72b11fe20643d6911b0fcd457620a8ef789fa1152506ca0d183206b477b515ba20216ba876c7ad21d9456670f86fa9a9f18443de844f1a9e1d828abc97f130945564bb8a66a27344e424d5091834642428a9c5630b19454622f913ca29f057c08786f4a29b01642d7514b8aea19f42d550fd91fe43f2884d10902c945264ef82f2a28f186c67451458a922bda8a1c75f0ec61ef4229514199da0bca89fc5730aea3fc2743c85108ca3a1c681513d8ad616f289dc2ad10162212892cc631d56011489251399a32286a89bc5610b7944d62a48841110511c60088470a2671ed466f513181520cea6f1c61b1bc5386e05386091c3511c6837849f085211c2897c60517f544b65038a5aa257055c60d51299f721922893c61121ad44962fe85751d5616a4880807d082635f43218025120e14b42725123a21a1902890c8130eb9447e3b1911d95861fb288dcac30ebd44662c1911785c6232a3fbc5450fee220a88ac2e10e66232a889c011093944460a48056a21f4404324510d82921922885c1632213261c4dd51078df213c437a510583fa1e42881c1f70671440608a804700f94126008849f2092128287fc7ad19bd35060538d41207d43f640c8928a1f741745f850f989f2306287bc45d093d43d640c8762a1e7069421650f19352297a555c80f155543be05e86f49e6b198479a50ed8e4633ba875c11f01d143a609b812f0195439e09d86a317e1295638887990e8919b6336896b14a943964f08a210935438e55e8a630de940ee332903a995b17fc65650e197de244a86fc0390ada16fa86ec53d0df132b6053833b195a0b8417185a90826003286dc5fd0c2a2b7286cc8c70f15435e22785a8a1ab069460650d38ada00f42df50d1889216a2867c12f0de943362bd8609207d432e2b3805f0b21432661e8992997f1adc65f50c78a4216f2862c6b71a3a340a847c6a9211d10b64c6842d17e1430e5918841163d4306590883d164542fe22e849a885b26042168962a17b1c5c38a8962a1771a9483a50b9977620f45dc50b7a0ba362c2b2856712c5425e4f189ad193227845108c3500ca17cc0088437212e356437784a0a16b109c3b050b38e4a1d7a858c723201e120462b50af931a2fc44c889671302417421650ad832e092a651c9e9158a0c7c49a8087194542ae36490a9878a00d2853c97f03b6005410850a58ac22e92851ca3d1b8d42862bd90990bc2427e3648034a13b181c23d85dca137137c3f75099890600d284bc4370f4a163445b8c68a12b0a04144820ea12726345f8898120ba10e42c7442d8aca10b42c65001863e3d04800809aa123109c3b1508f999e1bca846ca5d1bf5422e21b8742a11321045b35087978a20f45e1508596d220f45b55083886e163a840c605098941fe4428883054e3fa283ec5650e3e266283dce63147541e60328f5f19a20bca83bc733048e3bd283ac5610b7d41ce03382f2a0e31c9440e8762a0df0044250506d8e461ea43af506b900a151c441504b835e1c446928853209541a60d78742a0cf14bc75750658e36))) (q (q (ReplayFast.packedGroup 6 0x53405852fd85ba4bee16f800c826324cc2cb813105022fc297cc2df0e560b7400682db1fa6140420a841b0f121e440ff8c9125ef1ecc41b52f58f161e2423a81fb001947a62ba91e91af94bce2f288d700ce4bb451b8dc69453133c51489b6a5e301447cf523d85a2238c46a923ca5df0b441a2831ca5db057c33186f4a5d7232419c833d25d3052c05951cf898a473c26052e780960202972c12100f946ee45191baa5c720ec59052e19692238c18e831f03c2024457252df896635b296ec2af183544f6204913ca16f01940b092bb2566033485b897d002d470e1a391c2a5b7142c22a52d991f21abc49852d78c26038296ac4fd09c54b4e133824aa5a3045c07d52cf9006319a966c26504954b2e461830ea35714548d552c98e561e42963c30f06260dd40e752c58d720eec49c52c38d4a1bca960c3891235302e21c843118154afe2e0851f0b7d42560ef90950ee14af60d681a718194aee0d482d305e94ae604880c6992f019464b52b7828a02ca95ac6af1b9d325e46a87a5086e325c90c52b3870a06c417752b18ad21a6c2de52af8d9a176a950c01125414ab60578340a5570e4403082ee9a071adc681526984020a7493452a58ad24a9290cc1af243222e463452a98a7612fa698c0871a614a9e0eb8236a54b1abc2df52a382c2031a950c46109394a7e33092551176362a94ec08707620cea94dc3b925330eec60d529791f21abc49a52958ad21a6c2df52938cc2374a85dc8db2175469e3db91a6a5231904947c5370fc94a3643586cf128d04c6097813112694a2e14882c8911f223c4a3528992ee28fa943c29b04014a1653a8888a50735644d689d0a503234415883891df949fe65789fca4fb06240c082f0a1eb1c9487a527b8072303293cc429181921fe43f83ee9383238c4f58a45138145e64799178a4ef17a46ec5275919e195c47a8914a4e7158c32b8590a4e30ac4937c549111149b61c281ab05e1262e1c282f104af095c1f3424193160e141205157a2ae004a935c9fd195e399a934c2950fcd499e1c483b705a20d145638acd13be27ac4bb82f1063a082e105926587120f9a931c8e305a20d141da8097063d43560d590d4a0e7235c1c39072a4c31adc23185bca4bf054c070525d907a3a1292dc13f017149663db88eca4af10c44b352558712234403286610be60bcc4f189df19322ae42c888b31ccd363635190dc947b01942f48a3d1b19494e401891aa10717d484149798ac6235c2f48d8d0d5e25e284bc06511ae425a928c1af1d2936860648da10641493e2338f32a49b0c846048a5aa43306bc3d29218a49723448a08912a49320f4629524783fe1e42922c84d1319490e46e83bf063e04e449a5163871e458a920c8dd077e023418f523f8aea16ba1cac39513eb25ac4fa523d8e22379a91dc669122148e665482f282e718640b943f186220fc418944cd8816133291bc9f10641433e35390cea46b3024190439392d627d41c9496f90761c644b74cf1908e33c2919c8470d6e24e2918c3ed02120f9a917c4ef09e2374a303c6070bb548b61548f411109395635b8e54a4571a6c6fc52298a921bea913c1f1078a0cfa912c3b70639488e4788e66a443287c250521f814a05e290ec7150e2e258284bc1af212e0bd290dc23704760a3c1645219886e235c63482f5116e324a90bc2b1041d48560f0820ea42735ec0188486a42323c44208efca41f23943864bf788ce1c645fb520d91ae15842f480651ba23762905c5e91ca548260d787a3056246f44ff83e6a40f238c619520581d20394901c13f02f148062b08d851c7237ea8ffc5e502c236348feca370de947ee3da8484a3f337e452f8a5d148a32bc2de88b3122147de3b9808f207947d63e388eca3e710e42188c0ca3e3265455951ef8bca15846ec8c2d1b1547b638c8e78a3d7219c7e951e98a5e19228f3c14707a545568aa83e8a3cb050c0bc4f6984e63da26c2c8df1b092fde41d8bf6a3c7203c1c5891aa2fb17e48be4e51836239428f0c81d103600a28efc37723bb01e418751db804a008c41a51d991be17048ebce770ee54756685849ea3a7078404888df08ce1e7c0088edf148e292c4b989af13e2084c06583e3064547463e184c4a39f1074293848ca39b11a42358bf2a3970e8c1d28028a2e315842f49170a39315842f48065147a164a8e3c413091947160488aeca3870b443ca87111a4a2a9c0f08a69071231b4604877106420a0e18e8137078508fe1418187047d47060e4875ea37f23341c48351035e46f2745c3b705a23a2c7b246278f46200c1588ac5159232bc7318627111545de3d18713107a1cfc517ceef141b29ac549454b8a962834517415b871a056c1f74a0f863e46a41da898c8c4f200c466891307160e34488917709e200ac28885130a2e1454336898513023bbc2b48a0f13622a545498a6d148a282431380f1000200f421d85c511561cfa8bbc91312220e341c584f122ed46f653689df0e8246ee45c82f0a37313ac21d5181a3021cfa831c1c91eab207440d830d062204840144e8d89fe00a2735c71705a62662605c1a9181538261e880b2999f24cc516c1d71cd52766395906288db23341c7880f12250ace4788803119a1c443ca88d910820acc4998931027646e4236876f1a263a3453b8def09ea29ac6578a9518ce244c441811104ba) (ReplayFast.packedGroup 6 0x36ea439c2e31ef91a4e439803310e91a3e34780250d253fee2b48ffa881b228c20644718bea11c299fc711267d4d163d0934492df23844b7520986a24822989c80326253a5e4798e96a6572354995533d919a4cf29b1c8e326c52a3e3d08a8ea4331e9490c50978f4a425a8b7c8df22dd474e1a591d2a3ff235c8ff40bd8bd202f264ac8d71929405e47b9016a6cb20ec9b2516b91be45aa79dc8d31e7532fe46d8cbe9867236c6194a3d91ae28f28dec8d5237945b646f916ca393235c8e44e8b868a3a2a8f7c8d723dd48361a4920ca16343fc8584f7788323dda6f5c8e31bd53e1e4638f869f6b23347da4fed8aee3fb29bcc8db27dd4cd646e9334a64f1c4c99352cf91b64de26ffc8d71bfd489646e92249d4b238c752525586a649526c6c5eb1b1948ce46d9232a2c723448b152c191a24b02929c8cd24a549b646692cea3c70d449364e6b91aa39aa725c8cd23c520964128e4aa2eb1e8c8ba4e5191aa3942656c5731959362e46b8d8a9fab14dc7ea4fe391c63f8a6ddc7191b753dc63168f709c8315dc7204aab8f322aaa751c8cd1d452fde3cd8bf6a6971c4c9a5532190964c82946c90725194a5e46d9296a4e7233c93952a591b64a9295dc8d52575468647c91a0a197235c8654fd98e5e3f627a9c9071ea54b2643292c8a44f0d8491351b9881646e2805c727201542b614a90aca67314b49ca47518ea24ce2969c19d25a54b360c892cca36701348d95417884e12eaa0ac4c10a4e13126a8cd5100694ade02692b6a82701b402b541197262f7485d8ba2a81f0dac8a3540d80b20c3aa05c6611d9d50264808f04a80f001c0e18ecca80b1a7c37a5403935227340658d31042150061c48e13868a384a9ffc1ff0f194ff61db81e125dd4fee20b857308a54fe646c86a508ce126c8b58a1aa4cf234493353f78ae6232a9fac69f0ca61bca9f9c01106ae08529f8c42109c54fbe3528dcea7db0b6c053835d0679273e46b8011139e37fa87dc84521f54fae16d8ecd26c2001c99153e98c1203a2822c7a720894f9e4788d28a7cb01941a482f2a7c7106c32053e186e60c429efc3891c5d4f76755804518c54f6e0cc81fe8b7316e46ec53d980b226b406653d78eea4f561689237a46e29fa9e9c7ab11d94d06388934093eb06440e7439793ea0e5a417c82f0025385645a8e14990715ec6414f3b991a29ac79d53d183da0ce29e7c41d09193cee79d858ca79b0b4419053cb85a22ae44f58320951f233421b86612679215e5478856a793198c4c053c7801201f29e2ce2512654f0e3308ea0a78323a419d53bf8f4a00441ab81610562152437c8a5f14c2273450f8e63042a41bc39e8daea77b02cc99153bb8c2a45a29dcc8db0d4a158433085bd1e623a829dbc9dd05dd4ed612d826107dd4ece27c84f30df5437635490dca763269c06653af8e221dc294fc353253d4eb634f8930a7570b6c37253a98c9e1bd285dc5e521754e9e46687fb0e2629343a093a58706068c18653a3831e073a9d0c80713014e7e1a588dd076e1c443cc81e10ee229fc61e89f11592489445a8932a73b2b1c52290749eaf20f47ab8eeea7370a944c653998ca6351c9cbcd2d1d41351e34f8d46a72b106c2435393948a4e465638d28a71f41744be538d94b61be29c5c5690d5e36129c4c13b18753dde2248f769dff119c77f5387919e0e349c2c66b12294e0e4678669086616329c0c4270b294dfe1b588eca5bb0aa496e4fff86763ffc19f537d8b02232a91cc34d119e01941c482d1247230ca9bdc06505dd4de604786b90b7d431e29190c6997f34646438cbea6ef1e9c68ac01106ae34529bac8cf158e2b1451c8caf0b1a4dce4888d3d884e34f29b8c38b07cd145628a852311054dbe0d18c6698670edc619536d89c219029b5c24b0fdd2f9e3d78be6a6d30ac41f75367882e232a9b2c79b0e324c429b1cc87181224d445a8c3290ff21fc37c536186220114766535f82ae1bd220fc41f090d4d7620f848ca6b7096c1f353598ff61d029abc38905e528ce519854ca67b200c99e873e9d2f1fd44678e96a6ab30f45648db8a03f158480f535387060bba9a8c8b517fd4d3e3308e42a69b106422c534b91a61e846c453498f3636c29a3c8cf1da219845498caf1c854d162a484371106283439f53439be224ca9a0c6610be24cfe21b88cd154a1cfc459933d986a2aec488533b883211528e1c8e123854ce620c92daa66f0c243af5335877a212449c52619a32321c9308847266722cc498533181d2039c02280b8a65f259c09b8990a65b01e42d5532b8e8a22e417a53298986471c26252f78f5e4bda993c7f30f9d16e647188bb0b713bde5f68ef6a64b2ca45ac903116a54c8e19e928706754c8646c8e84a63b0c44186812126394c7e16e872906220c343af87610242142c98ec27500512a3e4b68a8ea6371edc64551f798da34648b585bd0b86214445b856b0ada47da8b5cc6d1a3245aa98cc37506ee006a98bc61d003612fa6edc5e91bb54c5614f83db006221e2989c8cd1df94c462f7901e9b131fcc6c4530f8ae617f42d4530d8b064c2e2c0800c8ae3143409280288adf15bc2b853098c8604f408980fa930f282447c8621233224d428e81350076040c1458987136e03c2983ca6d13be46ec3a2530583e61e2a555c8cd15554c0e393872900194c067228c8125ff)) (q (ReplayFast.packedGroup 6 0x1ee43c7552383fa0f3ca4188bf0f1554860e18310aa3f07f41e78338a89b21bca26551d83964c743b1470b81ca037c089870b02f15236360948caa37217415e889caa33337437b55178332064c11a551585ba00321cad1ef012237fc7da86610cc6197c45e81b1072949162b088db1bcd48be4279244a2ff48bc8bf551380ea0c3a93dc1f50679189632b862498cb0e6c63250f983ae07849f68b368ed723c41db88dd0ed61c6c93d4131871223c44ff8ab9158e49941f48f651cce096c098810b21f1544646088c50fde09a48564cd187ce3344178550f86d60da400d550d8bfa396aa85c7c70c2254261b488eca88f23ec5a5527da5d607b4006502b8c9e10dc8159446a4f70e24468834505a224cc5638ac5159a277c4f58caf12ee0c7418f8e6717fa262c179927d021e13e493d5507879e07f4a4188c3067154166c98fe8aa0723142bb8579089e0034a80c1bd0ec139c64258e711b5953fe1589160a9fb06ec18650158f1640543c654fb83861d8aa7cc249006953de36c8946a9eb23240df83a3062553ce3c8878b0f5a12127eed4f307460e947ee54f39192230418994ef0b3a32c449454f190962e72a77c8c900f60c4aa76c4c918353f76462802919623f729adc26126b5095e12e8256a9d70d2c16b81d9244953a646688d11639539e29b803485f3187c7bd82f8a9cb09841c954e388f21e3aa70c67f0cf600a2a6fc5690d363612a6ec5730bfe16b2a6dc079023a047c8ee88c90b554d6638993589b6f22bc44f8db6a34b0d4c8d254d991a2016c1794dc58a6614dc6e254d7920e1f92a6ac96318320b4c8f1529f8ff64a7aa69c50b0a1a16baa68c1c923821d84a67c50b263953365ed83b716d5532e2eb8fcca9932cd40f08bb694f7228c44f88a110821e6c53d54c78afe02c2a62c1250759530e13a82730629453e379914f146553063308ea2a97f1ed425f84bb0c36006aa5ecc050fcd52ee46793c2a8330cf43c694190f1552e677c8882a96f52d42ed85730afe01faa5ac045016114f6232853d093d27ce1a381e111c21e6438888d5035e1d145348a7318da30244e989e5275e1dcc18e8321212a083c17882f50a4204dc12c83df021a26344f954b3918e1e347cc94b1853a07fa89cd1390b811a163428689005152be171800718e60d7c0228f6ca95b17ac6c254ab91b224e46f893aea9530edc49c54a7a61a5292729c8b511661a9472954a5a9462f7447a8bb2a94723c447c8bb0a9432f644788bdaa93f1fb43f28299049552763f287eb0e66526e14b824aa933048c1874f69889e435c3ae87611f023da2a39c37b24b22c7c4a78b2712b22c8c557895528e54cce61e8ac914fa26fc42088db0bd61a949998d84a92f1a9472b549583c21e7c3b9549388ce17bc46f8bf71cee170aa48c8c7118a0534888548f8a5a106c271548d89b200a433c80f50c89522e3db878a98f31ee463c5489815a0d02a43c1bd1fb5521600480b2a90721c44a35481823605d2a3fc7f5164151f63558bf0a8f71ea43c554798cae3a82a3bc7ad0f1551d623b85d8a8e72c741598b24a8e3053ca28546f8e321f3aa36c38b055e0f9aa35c6610d4a29642f2856111b223c45638ac5159628e45228caf14c6374c6e385bd1d4224549618439021a11ac4078a32845f08bc00d54698ac2179c74c546781f23b9c006546591e23a8446e8e22a8c723c47508d2d1a4551861598b229ae307c46b8545f817a1bd2a2ecf3b14b9516e0ac8fe8a8b3181499c545783de08da62fc0ab01f2015a629c6030bb127560fe878a84f723cc7118ea2830719847518abb150e314c7318ab914da1fec3898741110622140c1854104f62fc44ea8c5ea8ab256c58d545384b2221aa28c6bd00692156425939e8a3b321c503893512621884145851d10a9513e0fe83650671513643880349f671c4c7d9544b9e762872a24c4ff09c9511e2f2869b0de551162b09443a3e224428e1cb55169e2bcc5a891c3165151065a781af15e550fe1a2835115e150f60a583d2a84f192ca138640a877008c34b543996aa50de4018b4e9cbf1e8421b85f11cbd50d63cb879516fd50ce4368034a86350b45c6542b8e2250aaa17c7111d3950b658f8bb716ce42c457252e396464b8c58f542b8ede1e643ca8b069e6b3cd45c48657174d50a63258641028a0134a13c11901f5303e0eb82a3046515962b281a9181d50960a2804d01f5508e27d864b0c820464282869689f7149427d8558a8430eac32586410232142434b52a3a192386291ec5f302c247f46c54e4d83e20ce245ec06506a64a8a120c34505a217942b087950e2248f445e899314923934235846913ca30f452183b3076a41d44c8802d012a31144b389d7275e06a441d824105e139362b085e51bce22f4235846913e23932a0fc5e50ac21e5423384370a9244e46c2541d8982130c2818458a8370a4411c5419829631329f7c1a31ca14d161e883cf00694d0614e8034a67f028c01a4ffb91aa3fea206c8b70819470e40191c2a53f1e5c99f526d91a64d124b7c79d12dd482646a9208a4cf1e5c9a0509786aa425a8e9c5ef23a545de3f99176a02f236480b4c33869a30ca906c8dd24cd42c646b929e9d1723747454fb585a248327c3c7ab21613df64618f869d4b1f2c7da4e5986923a92728c79524d91ff63fe8e509b77235472c487591b2) (q (ReplayFast.packedGroup 6 0x6846e2824d004603ec321852d0a62370ab11c031006658741ed82e107b20ebc2ba800b000e109c3c98455004a009c27e80fb23d2190c45f890712021a6436486bd1b8a09344ac95df0f92572c0f681bb034158865ee8bd51ce22f3ab0ec3af0062001c48291e901f60454b0e561f896616aab0ec5752c3723942d5561997ee585e53a8ed0ac2b2c7c58b8b2117ee2c4aadec7910332232a1d7c00b2b7a1ca43ac83af09a6450ab06c0e501ce046c04156098e321dc2b00cb910ac22e82aeccb8f0e322e329b2d4c915fd0fce2bd85d8875f56f43ac8729006600c40058007084e58041ed83d905c258243dd914306ca009401380fb2c1a1a6436486bd0a6e535c12681a103ae0cdc4aa95c9004a1ef43df801f0f76001c1d887932bbe3e8caea83af061a020c1f980e501be178c0a995d7126a2b2c53195d9168a2d24b078e5687e72d145a48b5116a6583c9b28ad4875f577c7d183b107060ebc1f995210bc60164ae495d52bae24d45638ac5147232bcb0988cf0b263cdc2b08b9eac272e3c7388b8cabaf575c5d2560dac1a191ab08cc6506b20c32b07cb490ac22d1ab06c0310016001c46089070c861a4c07d802508a6129c2588538ac1712cc25385d8ac130b843ac87290066002c7a987ad03f6114c0d0802704990fce1d783f301ce501ab00d5bd0eb21ca4018800b000e5804b03c0fb004a450aadec0330062002c00383b1084e1e4c22c83ab08ae009401380fb2c020f643e187b52c0a191c34c86c90d7a14dcae4949d1d662554ae78fa32b795816b0088ef1182241c48086431d66256c34c86c92b9e5724adecf8f2b7656f4a058935158e2b145368caf2c071cfc48895bfab7e2e2ab00c9050d9e191aafed5fd2bff3acc5368def2bf223343a255fd958e24d2afdca6d1bde57dcafc4dbd97022e8c5ea8dbd179d57de75994e92bed57e65e18b9b17822de42338874abef1d147528b21035e2c12ae4d5c91dd22e92afac8f111ee2f52af9cbc310962f02a7ec37529f9577e5c095df17b1572e7598f8f2b9657b4af78ee9230e2b1c5368def29d21cfc5e18b9b17822fdc5bc55f186ea0c32af7cbc9119a2efc5c18bd717a23edc5068ed0abdb3e3c5ed8bcd17a62f145d095d31dd2212c4668d1293e70b444f954ab97b62f345e98b07178a2cf442581e1295557ae5ee8ba30d4a2ef2af4d5e705665706ae08b9aabcf2edc3528b9cabcb2f6c5d086a51775578e39788caabc32f445b38bb7173a2c0c5e58ae526f24084a7f55df97ba2e8c5ea8bbd179e57769998bf6abb747b45d055d98f562edc80d86f8a3db2f6c5e68bd32ba6212c8f655d7977e2e0c5ca8bd10cc24802aeacbdb179a39c45e94fcf9f9e2b9aae9cbcd08ce2dfaae8cb8317b62f5c5e8936515d93ba646c8ee8ab9f2f645ee8ba317aa2f1c5c98bbd0fe6234c39f8cfb26f13ace7598bc30e322f02ae6cbbf172a17945d2540ba8162e92ae5c8f111e62f5aa05cbbf28162e52ae4c8df1dd1571e67d873eab8b20f471655c3a4aa2b8aae0c6a5176956fe3308bb4ab7b28d451d8c87186a3edc4788934ab7723344678b8aab7356e4add8adb0bda2e22addc5e50bd22b82adccb99170a17cc56e55b797322e145d08b9f0cc23a5aadad5b511c623845ce55b59662237c59c55b397fa24445ae866116c556c612c866ca903520438655af828a013405c55ad8cfe3aaa3f5cbcf0cae2eaa3f4c7eb117e1fa21d7c025004e0ebaad5c0e9155e007a9b6c9070b024db2ad4c1c906da0c52ad3c8c50e4617742ed8533083d055e0ab86f50272032a951c7192545159663490cb0b1e15942c64c1391a6304a821c7f117920eac22c87e50a062f5c26187f3208516e652189e90b7156962ba91e92b473abc32455a19ba616342b18b96aa2700a46329512a8af06eca2b559f8a06155aacec60b2aed56164329584ab374bf4465559980b203a2acbc8c70621565632b8e96ab272a044d255918afe02ac2f0558f8e56219466f558d8e461ebcac5c1bd18ad34f67318a21110634f424d55898bfe560c03c85ab0a123b648e59587838a0c528abc15f02c2455aac2c903128d560e03c94dca8b7516c1f655818e461ebc3c5552588f65492abfd55f0f1155f61d584be9bab22b444f8dd4aaf722ac44f81af0e8155e63fa9280aaef1c8c3d68f68aaeb36ec3f98a2eaae726044d880f0a8eb193c6c54363814e0d8c19f45fb8bf651d2ab8c3d1006955be2d68f8100f955b60f8833eaad31bfcab45553aaa61f3aab5c7b908ea3002ab4c6fd0b51559e3dc94e2aacb23f4465552d8d0a16aca96807ca9c721bca71556387a25586051833eaabf1204006555d815e5132956c3d12559556e1c483e897cf1c8c5f3555986c249eaaabc0ad0bb5555605691b0aaa7109c2638424aaa3095c1558214aa9f02b42bf85e0a1530f1c85449c590d2219c01a41b7938a06daaa6c8612a97218c01a554993862612aa3c82711395516270949eaa870b6c1ad8ef0aa83055460d553f85b60d6c93d497b92f6005a783c9051e0d54f6091807eaa7700d41e780ad268207dc4a3800d11823c22a9cc239046e09ac1645537920621ac4a3553585b60d6c7265533aa66048c342807eaa6754b403f9531805211442d4552d804a046ca96552f875a009408e81252a5b155c386552b8e5a0032a94cecd2a4f01fc01181ceaa4b) (ReplayFast.packedGroup 6 0x3f445ab5673ac1e4602b26c02f0f863dd2b01c04d016658940744d8985360a7c0179669076223bc45f88c1120a24043c896731b120f14b1995bb084e1e4cb3c86992c9a1f1c4ad8eb32b7659c449a8ac7158a29b465791731f1e580ab3cd6332b7659a41d584270f26190c7ba84b30f8e1764b2696352c92256cb1eceb32b9e579415995e69b1324141ea88bf2cd20a6c14f87911d662404add88c3118223bcb3783ab0762109c3c98ec91b1212ccb3c86992cbe1aec774963b126a2b1465791732cc659ecb1e838303460d7c1865173978e2f548b98bd8acf73e3c48956798f26190c2ec96770e1a239c984804d067959de759962f2b9d36263c98427120256ec764890507aa22fcb34829b053e1e4475988ef005e0eac1d88f750c861a64b2f86bb1dd258ec49a8ac71bde57e439f8f8f17aa2e4c5ec8d89170159ce48088bf2cd20a6c14f8791120a230c477802f00660eac1d783b10f861f1422d8f7512b2255c47380272cd6190c1ea833d039e1a6436f830d014e59c4b398935158e2d1c5a18b57169a2c3cb3acad5147242c2b39c8af11b22e345818bc116f62c7c5db909715c959c65e48b9517062f745e88fbf24ce2efa7dbcfb717b93dd622b845b00123dd2b37c4b10a06116ab36d3090e1959ae0128027075959a6253841308ad598e7c794e92cc624d45638ac514da32bc39f89132ccf2d941c48b1cacc753a45e48b2717b62dbc7db8bef17fd58ceb218b4111c22f4287cc8e71f2d36f667d9358875f0ebc87c8dc5006a0a5c14f8cd91b7a1ca43ac8ef511ca58cab2dcb8117aa2f3c5d18bd915d6524c59f565196a620ec3fa8b4325022bcaa49c0912925592e2e584849b8b053c0a38d7d0c86241c7574dbd9b7a1ccc48396389b7b594414b829b005e43e42ba83af000e109c3c98eaf2cb636f425984a71b8a58cc0d187c70f8616acb1295a511de24045ac86991d660ec4b3195c9126a2b1c5648a6d1cc6592c5e395f3178a2c04b248f8f110a0f14b32c2b116c9592e3a28743119a592ab31cb590d3200bc1d886bb18ea597c058964300f25934b178b2511aa5922b2fc3c512b958ce2ba80072c3a58ccad2561d917e58726e2c5752c66190a6ded65b075e3abcb28802f21f2002c003842708aa121c012802701f6569432188bf1b7a3712affc60d0dbd36f60d18699120223bc759802f07621e4c764965f1dd224d45638def2bfe36f2b2fc1a30d3224044778eb30aea001c3c986bb0bfa3aac2ee965f0f8a06ec03e80a712ba51ccb218935158e29b45a7966191aa1d12b2fc1a31202230c3c987c903aa01e4184895901625984b2f8b4eacc32e045ea8bcf16122db45de8aeb264217dc1ab81610022500c563565f9d6623343a2963b2cbb23645a8565b853e596c2538fd8acb71cbc1d78eaf2ca20a6c14f802f21f215d400580070762109c3c98455004a009c6e280fb0346569432188ef12021a647ec84850d76175c2e585ab0f621edc0ea8c7300f2594cb2a96599f1e592c5e35655acaa595e3a18b4eacab29a45358c87152624d446e8b2d16762cd459e904515e1594e5e48bd717062f745df8b0b15da2f6c9ac8549002234262fb8d08a6b323349ac5651920a59443999638aca3241401790f90aea002c00395a501f65894012964fac3e1152b20c6992b765934a55d5f50d325904a55564dabea3accb1a9649126a2b1c536873f1f1e592e5ea87f317b159265808bc117862cdc9908df12061591e5e68bcb22ee2d9ab1acb0b17ba2f445eb8bdb16823edc0f08a6918da305a894cb8f165e2d745c58b91171a2be441e939ea1f3002c00390f9117e23143a68459075600948948640a1f30ebcb1a87bd21f159167d18b56ac7f24d449995e51082579ab1cc29f052e1f9a87cc3af2c6a129c005842708b20eacb1180251b8a068c01380070f2600d407d829f0c86535c34c963921f219242bd8fd92b921b7c4a995bb2c7b57d475983b116b224d45638a6d2c7957d67d195f517b943e634c8035053e064c0d1800707621e4c47789011fb256ec759963f07aa1f1c3e181d506e2256c1fa86df29560c3c03f964121f21d145348c35190e2aec8c38bdd172a2f5ca608bbeac835904b21c8d911ba2ce2b20c8af115a2c2c5e88bd712de2d0287ccbc316022f245e090f91ce158fe14f8fd907620f1475989012b761a640d187930f86257435d95c92c7658f63a28b4eac7723bc5348c87126a3b22b1cc00701f6250c32155bbab762f1c4698b92ac6f25dca7f56358016115c22987290eb2009427e8dc59b8a588e0a781470c87190c46086469b8b00d466c8dc5052e587646181a09b8b001c01a8cd901f60a5c32488c903410ebe1d7961d2c4612cc253844f006200cc1ed8575000e37148f49633ac4a16aa6e2c5750062001c2d596251b8a24043e1963196ae58be5ac8b4f16a258b61598b54ac4f0b84b08807b037e00a26e2c8bf1b8637142988642ac4b045407d5623806200ccb0e83db05c20f641d785752c461ca43ac84512c225894b1386c90a5e1af429b94d72c571e4c3dd962aac4f15d4b1389071eb5589e2ba803100660f6c394962507b21e4cb1387bb12b658ae5a28b5916922d445a98b4d16aa119c9998874ac532c7c58b8b1b164e2c8c58993332c29589e018803307b64104892d1252a19589617080330062001c7a981fb1196))))) (q (q (q (ReplayFast.packedGroup 6 0x5a5cb64960707b200cc1d7930d05220a5c1ea80d10eb21d342da844908a20034b6f85ab05c6232c31e80570b9a57fab6fc07300e20ea413b80288b6b5a5c34c960701a20ec43c987bb0f561ef4b6b95c92cfa2d1cb6f96e32db624d45a48ac70bce16d46f78b7b10ea2df2b71d5c92cfa5b6449a8b49158e158452285bd16a2119c5a256dfadbe5b865a485e716895b7eae4967d2db224d45638a4520ea2d22b6ecba12ba61712b6dcb830bce2e92b6ccbd717062f6c5d28bd108ce158438c883b1cf15b5e35d96a8adab01bc02b56d388ce444ab63c2db26c20cf2b4bd6c92c0e0f640198eaf075e4c3414d83d50c82190c46189012c4a5b1cb4b85aaada337c443a56cf96a61fd45aa56cd97ae1fd45ed560781a21d341d789052c0e11242ba95a51196014c0065607920a5b2406887590e9a0ebcb0386cf128a1b2c7578cd92d421e443df87bd261a232c32480532c4a3ee408b934505ca0c541bb960f16862d245948b4516a22bcc8e98ad4ad972e3c5c28b2f16e22e3456d949317215b260188eaf2c455b1e461960707aa03441d783d900660a6c75786432d8e0134473833cad8f0f640198eaf05360a7c3a6800d2612104c22184470f225b1c3dd962b0aae483a196c0e1065a03a2b63c79107e61eecb56c6032d532d5cb4acb4716a62d145a88b552caf4d1c5a6565596462c7c5898b1b16424d1c58a565397ba23645e75607875e2414b03930d0c8a19040a38eaf2c9f00cc1e95607920a03443ac874d075e0f44afe85810b063624b038642abfb232c322864100a63622a09c1c52be13a462ba88ca9b13105400640d19b12371406889012b4a5894472914a81a336246e283af2c9e3a44b5495fd07b65a544ad8dc52bfa0f6c01985750dbe3aacb1295a5117e230cb5683db00661b7c2fe8eab0d320a4414d93152cb23f441d884270f26504cb1987c91a0a0dec2ee94b501a208c40d195ef126a2b1c5369656abdf2f74af78bdaa8273aacb1285fd0d3259647e887930f6e1e44b5b85d72abe504cb2996c12ca95b1644f88ab11ba1cfc59b565397922c2cb2981af164d5ade99685ab296a01ccb52d55f0bb957f64ad96b70d323f446e283b1084e1e4c85596a5096616941b286152d8a1edcae495df2b9657b4b6195ef034657f2b62d6591fa234247c78935158e2b245368e632d7e068cb6096c385b60c42b52d6b71b8a42ac36f85330a6e1a642ba842706ca16acb1283fb07ea569445f88c32d865a9422087c72d7b5af400656a58f261f24aef95cb2d4a087418656c3acb23f441d887930f6a1edc3c8801f066e039c6848f8f126a2b1c5648a6d1cc65afc0d1830d2d81598ea749662ad83510458756bf8e865aee5bc8bc316022ed48228bc49f1f2f245ee88cd2d75342644f96bb11b62dcc5cd8afb17462e845cf8b9915ba00447c78faf0a923422b5dcba5177e2e0c5768bdb16163edc2a485eb1997332c83756b792b60f147e88dc50aea0ec421387932d763accb5b95c906ca5afc25985a50f92577c8ae8f8f2bda190432195ef118658fcb4b8ac7043a29b46f783112bf253a439f56bf8aea5ae42d5841522ba00343e382e32d7b011499156bb878a37142ba87b522ba190432196b911865894b4b80350f021dfc29c85030ab95ae62ba96b30c855ade2fe963aad6b2f5459f8b2517462f3c575884b1cb237cc49d56b3ac4a16aab58c4671a255abe1ac8f6cad5b129c2208c752d57011400656a992b23a42b53d16d158d598e5e388d5164958ee2ed8e5b006a11f6056847d00193a46b278fd11b1237142ba83b1084e1e4c1ec83d500660a7c14d96950d323a444ae86bb2d4218342d596252b4a22fc3c88eb32b925a94b318bc7164a2354b1d9172ad4b16ac639932d00e602cab51c07300195a862539698ad3f02b4006569d8e262d4ab4dc73f169d3a466c48dc52c9e0f64b4a803307aa0ec44ab86990aea109c3c986df11ca3aac3e187c50f620164b128d052b4a177404380a72d362f545b68bdd179e2c245de8aeb17024c841ab85f71d223b72b4dd65d169e58ec7528b52acbb59747644dc580623712b4acd89006600bc2ba8eaf2d2a190ab4cc41309095a5e755861511d60cf402680b2ad2b5894b0d569397aa212c5e7564f9286593ab48cb79166e2f0c5e08b9b29262b8ab27cd89120a56940a396250aea190427e84152c9d5a3e0e88276ad1b158473c52478f6e491ab44c5f1173159de0f08c16ac0b2f5c5ed8fb7174a2f445c18a6918da2fda6c4c3ab2c460ebc6c496052cee5a24b45c95507b15a261d596232d1159de1d59623084e1e4cb45968d1eea00d498686410d921af43e187b52ced5a361d5930d0c9158164809604ad170eacb44c0352d0f1b3cb42d30d0c8158166c4966f2cd20eac4829605028e18f47ba80350a721f0c3da8692ac0b24146c483ab0762109c3c98643029e0f64b4287c30f6a581401a56859b1224141d58643029e0f64213803512b21e4c48286430d921af4b26d6832c9a2d1ab41cbc717aa1c4cae7564d9fa22d4c5a78b45169a59345aa568197922e545eb8b8317ba2f6c5df964d8e262a3a6c4cd8907560ebc98686492c9a00bc7ba87b51c164b44494567f822e5092b3ecb5911ee2d4ab26c3ab1b120ebc98686492c9a59f2b12c0472c4959f61d5930d0c9219044a1802f1eea59e63da96309fa3) (ReplayFast.packedGroup 6 0xf3c77b886b00693bde7a880349a670eac6af80090b025c3a198c50908b6457422a85750cfe192c0048ef6865b067c48380d1065a053c31586c90c7a00d2196c57b01a214248c6832d09661762196c57b0a12116c2d085d8833f0344284918d0c9a0ec421387931a6615d433985a70cfa067c19686990c5a053c9de86df006614dc1ec83db12b20d941fa833108821ed46d395c9061e0fda198c4272676232c16d83310f22572caef53bd865a053c068862d033e34cca70867d0b4e19cc2ba85090c9a0ec421387930d92336401a829f277a597c1ea94e908821ed4b1983f725fa0dc4af9cc65061d53a68c6933b08aa1e44465800900161f24172837b038a319418a53bd865a0344284918d1a6615d42d085dd0c5a067c3e1895926763a4419983d4865b067c0688d3329c219f42d085a70ce615d4284918d0c9a0ec421387930bb20cb422087c30f8e1ed4ae483f712ba0dc46328f6f062a4c560df800c865b0cb40688509231a34cc2ba85a1033e176433e8fd129c2169c339864d0762109c3c9915d26761154004800b1eb6192c46193bd12ba4c5475995c92bde577cb1f95ed267a2b1c6f795f8a62b09443db94e9262a491aa74d6af07f20fd4b4753bd8f261f143d892872b9225641d883d907aa052c63983f7acc63f445a98b4f16ae1fecaf9432d81a214248c68d330aea19fc2d0819f0bb219f47e894e10b4e19cc32683b1084e1e4c019802f053e0a6c75783f70012002c22084191eb6192c46187912b920cb44ac96590f92577caf994e9038a0fc2196c3d502f225743e2801f11ce0cb49de43f781a234cc3398509231a15d42d0819f0bb2538433e8455096e1f0c3e387b52cbe0f541488297005e0ec41fa83fb07ee09dc99896b5037e5c467b7800cad6b57247e8962f177a2e8c5ee86a52d695c2e01983da833f250c0cf569bacb23f444888ab914da5a6a0cfc9051a6615d4068819f00121054b87419f9a6615d4482970d01a2538433e85a10b4e19fc339850908aa12dc25383f32e161f0c3e387b5129e0f4c0bc82cb065a369c46587351bd2066c0cf8195016609dc63983a8ac775964b1d570f9eb6192ab86c031028e3abc325570b81a234cc482867f0aea00cc0178eaf0c9603ec3da8e0a9a67034428483ab2cd2357c9a6845b001216042598f5b1a66240433b864b029e250cae786df00665a2aae7c5dd11960ccc4aa83d4a957472c7394d3381a2142422d8d5f075619341d884270f2656ec7e8970b2b9e053c69980350d7a1b243e187b52b925a0cb2c95f29a671a647e895bb0c9a0ec43c987c30f8e1ed45ac8eb329565c345ec91731a662f3ab86d6591fa256ecb8654ab876252ac46c83c52c8f2c0cb238bc0ab9f109c0688509075659a46af845b09665c2c7e895bb0b0219343c985d90f861f1c3da8eb32b925c3c5e38bd517ba573c5ec8b0922ee256c5b6570facb25c361d895f39d66244455c8ab314da321c7db873f2be624cab85c0091eb6160448289430c9558ee5358caf122245ca7adc1191def051c07d43af8f861ed443d40d19dee58ec22483af1b8a0344483874d2c725b2448396391eb60032b84c98d10122602b1dc0d1120e3bdc3a69639075e58ecb80c14f2d933f5401a563b81a2241c77b874d075e4db43de90aa9eb7241c2c18f5b0069587e0a3800d0b061912855d6e72156114a77bd701075e0344b648dc50aea241cb82963b001200d48f485372c4a587c77b563b875e0344b648dc50aea58ecb83c441001958ee483915d0c9203ec01280232676527a77bcef72c761152b82c5750c8219148ae96252c3d5c061d780d12d9237142ba890700660a7c14b82910c7a2fb477b84d9001a12cc25385ab2c4a01cc0228d7d18ea250c36f87c703a2256c4a996dead93241c1d596230c7a00d498686411faa14dc9a6963b804e5272855c027293d18f614f8fef293916d66f8932081a316d4068890107ea24a2068c5b52d9203441d7863d215611242ba844f0f5658ec1ed8033001a3abc24397012e06256c36f57039d5617f402285dcae031eacb5c950d2dff1834b15563b8f5615d41e2895b2c5617f484f963aadfb119c70c4e1185be3842b7dc2db06b2468c18656d396fa2c145e58b9f2da62b9ab7ad32116a142ae31e85b501a21d643a683af21561eec3d587bf0f7a3f44b7a96fb2de65aa435d96eeadf75b241ed80331d5e4c341b883f52dd15be65ea8b3f179e40c458456f797ae2f745ca8b8317b62f449a38bbeadeb5b241ed80331a0a3abc98695fd0c86230cb1283f12dda5bcc7e896eeade75bc45c988d716495bc646888cf16295bbe5878d5516a6583c5948b5115e625bc5aa56ed8bc2176430491b2add30c3418a88c32c4a1922a38cb51264a2bca855c5b5078a18f4b6480d1075e1eac3de96e72dd242aca38962aadd31eac3df87bb0d260d943de874d2dd25bae4ad962aadd3190c2bd80352bfa11f44618603264650942e780250aba14e2b6dd6db172943068608b26adcf13f420a845288fb176c23e83f2adcb2d44b71c84116a95a5ea128642ac2358441ac84fd2d86581eb1286428c7b16d406883af0c7957fe6328371062918f61e5874d261a18f288bcbbb176e2ee459a967715fd18f648296c9185257f22dad6c901a21d341d7960707aa0f64019930d1d5e16d448089290c92045c88b80fa8b6b)) (q (ReplayFast.packedGroup 6 0x5e965b3936916055e8e2a484672526323c24d57a1962e2c549498b1aaf3f0e245a1579d965a361459c579b919207dc1a05799971a2e145c494ad16e15e5e5dc8c17176d5526bc28034836755240d957958e865e4e4429665acca2c02bc8c0351fb20032bc7c09523995e363609772af1719845db578986da0c42bc3c90701f653e429b8646af0b1f9414c87ecaf071fa4019824aaf0321b47f7577faebe0032bbecba317262c9465c8aeaaef706e40d05753805e21ecba95755920e190426f85ab2e0a5d54bbcc02f10f55ddea1c891aaeeb56143958f530da224fc9648ef5052a00d2bb9c6470e1a04f407d5771838a0c32bb7c6bb1cb55db659b82b316795dae5b38b4f16da0acc5b5574599f65cf2b97d72f2b4a5d142d557698a623ababb3c00d1fb259b4a28c6c128a15d96482972f2b4a16ac3689624aec72d0c1db8b28aec35aac2ee575f8e6653e477a575d8e66091c3f6575381ea03e4ba98028aeb700a4bacc07100193e0e2ee88cb015a3e0ababc6412e8a1922baac9070c8a2f7c0239753a0ee0032ba8d62506255d3e5d18bcf1b0a2e02ba6cd55161d5d2e464834106720d7497857498d4a39c2ba3c339001a07dc01a574582925892ba1c1fd06815d0636486cd10e600d4b9fd1030019496e0748f6f24b603927dbcbc917ae2f747db8bef1d455cf65a78fb316a55cee101824f05415ce65a78b532d821c4c3a257378c861c3409e96b8ae6b457422a85090c815cce33e8d5eae6319cc6af572f8c825c140188eaeae5b2d3cb95cea316a55ca6b948841107a2f2ab94cbcd10962f4ab93cdfb16b514e635e8538a13f427ca8657238f761f0c22a570f852e0a4413b570d8c96046434b56ad8b025ab42ec57018e7e30d45358abb152622145ec8ea317a55b860a7970cab9f2e8c5928b3f1cb22baa7a8c6cf10d63d4296fc6cb07e50f6e77a87ed09be21ea1e6cb3b0fea2cf21cfc8f30fea067e41d928081a30344284819f0e9a1d641cf89072c720f3496f89450f561efc3de9143003e15d433985a72b9e0f6c0a5814107ae3d64070924f969a2ca45798b59161e2d145a88b4915aa078435285eb249d573e2ba92e1920e0cb296fc90700165c041fd4cb38c56535c29b887a928b168496f43f19b722d221e6c39f120e067c3a696390eb20344284894507e20fec3dd87ab0f7e1ef48a1801f0aea19cc33f85a70b42232c1678da71eb24b841e68cb2a5c30ec41e9943d028203845878b4d16522d545798b4315aa0d1c9708cc529fd2516315894529ad53c6186831505be01fa659c9071d0632cc01a43fb8b020fea7acc8cb1f4e4bea1f8c39f120e067c3a6963901a215ec46583fb07e21684a7085db0296013c7ac800c87f7241c00484e12e1d0fc66b692df094e0fca1cfc19f0eb21d34068850907e20fec2098443089253c41cf86fd0f5658aa1cfc7ab0f7659f40a7862d0c521a6439b864d07621b2435d80352dc23084ae7839f0c1239f41e296cf16b224d45658a632e462dc45c48b9120a22b6ab91cb552e432d346fd8b44ad9f22b4b7a88d9171a2b945db96cf163d5bd65df8b95164e2dbc91e8aecadc31eac3dd96a8ad9f48f482956c999b637eab5ac67900515ab60a786c919b200d414f87909def2dcc5cc8b9f173a4d1c5d043fb87e203443168629033e1d3477b8673089e169c2d094f10f5658ac0a786c91196121c2ee83331af60f541be83fb2b5553c64a183f094f75b3c488439f87aa0f6c1cf83f9052e09da1f8c19f0eb20344284864d0762109c3c996b50012160420a8413088611247ad864b11de230c48289012d921eac3df83f114f65bcc5ab8b472dc253c45a48dd3146a321cb7a8b52a9e32f5c5d28bdb0ac23a5a53dd6ad0bb10fc632683b12e160fc41ea835f2e464facb618383219a0164a789721119e2e045d18bcf17b229ec5ee572196e22e445c28b95171a29ee2338a7aa9e35724a78891517aa2e4c5c08ba3179e2f645ee884b08ce158471b92a2a9e3572455c8ab31472321cb90858f0b2a5b6c2b0893329e22e7ab90cb8f2e422e52b92cb231c862c82b91c313061a0d7403f43f187e2319403f836f06195c869908b8cae17048c0928312ad6b067c06885090c9a3bdc2ba8673089e168433e96b52d921eacb90970b090e1764b1557218f56113c2ba875907625c84b1585d908ba5c6cb918b81179e2f6453d8bdcae472d644688b23163e29ec589571b8f562d4c5ab8b4d16a22d545a2971b1c855c86b7d895cae1700c4b85571f86b65b0ab5ac0d11dee19fc0cf85750e9a2414b8696b511963a0c3258eaf0066253c1e9571d9c862d4ab8dcef91da15c6618f97179692024456a5615ac2a2c8ab8acbd517022e8c5e78bf717b15c4e63295a8ad931eec0cf56b5920a0cb2a73ce830c953bde0cf87590e9a034428491429a670b6c1894c2986ba5b0a196cda71195067e068819f120e34cc0a7862b0c7a0cb4a738bec865b067c48380d11a6618ac31e814f1dee19f4339832d0a1211543e18c290dbe3d4cb184c29829e30a277bc5091abe4d3400596c89a67067c48380d1066234cc33e8ef72cbf1f0cb3c4f59920e091c01a87331eb13bde068819f120e0cc46998441096214248c6894b1dee1f1c3da89412cbd5abe7bf800cacbf538433e907711ce00347b794e996ae470e8e18b0ea77b015c0064ef787a2) (ReplayFast.packedGroup 6 0x37daae8cfa316922d647d88ac7168a2d448b68ad49d23241c7484ecb9a4e11443ac8ecb06e2319497e830c9d97349c2ba87bd0f561eec3ac874d0fc2034476595d11c5257f446197d50aea1ef43d585ab265a01ecb3696112f731b3436494b52f1b121c2ee566d8f761ef422896d70f561efc3c9966d2ee55b5e2ab80310a525ae2b36c5750b5601cc99687ab0f761ef49ce966cabfb15d43ac95a522465d5cb6b97b90b5623ac18a4e29920e5e149488e28aba303443f0874d0eb21eec3d587bd1a4e3b2c2ba87bf0f264ce4ae88eaf006214bc29295fd2a1a5e34beac5a511d60c42bc6c5ab265a01ec0ba870d2ee72d64b94951507e15b5e2ba95db8e9a232aae8c575120e3dfc8c7cfa700193b2e2ba8cb705b60d7cb6188cb0b4a01e4039890712ba3b2cbe197d501653b2e483863b26723abc72d918e9a4f1ef43d587bb0eb21d343f080d1228635b4b7380250a0642ac69388c111863b2cb798fd10f7a1efc3d587bb2ba25bbcb5486030d765842ae8c7bb1fa21ef43d587932bb623ac19c833b03ae509432186990b9a58ac30c95d0abb71eec3de87ab2bb65b5cb0855db8f761eac3498fd10f7a1e4cb1584890a72239c19c833b03ae5f0ca1297470c86027c34c95d1ab922d1c5a485612ba22d4c7388b509d97349c46188c1004a1ef4b738d6d0f7e1eac3dd87590f265dcc1b8830d06223b2c472963312b65bdcaed96110d325a5ea8a97beac235a5c2ed55db803e576c03f80470c864e7634c94929d970dc47e897e327d61b9476596112b924e744ad81d70d324294aef96130ac23bdabb9d66b11ce0c32b0dcfb12a2b2b1c96fcdef28e1349e28180250f7a5b9c6b687590e9a5fcca8a92df0f7a5b9cbf987bf003e1eac3dd87590f260dc469383112eae157c2bd858300fe4e7447295db86e2100499897c301cd4e76ae48fd1084e32dc3728ecb010e075cb08895b0d325bdcaef90252bb6584cadb939d230d545601297f32cd6349c96fc8cb2de65fcc3dd87ab0d263f443de87bf0af6160cb1584890a725bbc47297732f1a5d1cbcd836b25e1349ebf997f50626160cbab47e1920a25243f087ab0f6a457422a84570a1215d4a8a47e1a5be1f84b0d894f1a4d586e2ba890522ba11542849515aeae586a693cb570f8e4b7c3f0894b2a2a349c3268b4f2d822d445aa9439161e2d0c7288bef2581349e3e384b3129654542ba85ab00b22d3c57996c116a22d545878b431ca20e241a88d26afd72fbc39f55158aea2414a8a915d08aa1f2401285092cd60dd4bf99757061d54565ab87c70aea24142139514afcb0b6c1af96c311965c460ca8f6caa2b1e4c5a78af316a22d54a1c8b430e22233439f8a6b15263bbc41d8b5311ce3e9cb8847e1929e1f82a49cb4516a2524c5aa47e1a5be24142ba874d11961ef43df87bb0eb203444a684270f2654541d497f70c9a2514a7097eb0fc22d145ab8b4d16a22d545878b491686119c2a485eb11a2237c1c4849b143a286c6578c6d2fce5f94bc2975d10723f4a3f0c9050c56251cbb4886d0fc20b2c13b57f7920a4b7c2ba874d0f761efc46580d1129a54543de84270f262394bfb549396922b54594949316a55fde16785752fd616ac02c8b4515e62d5c5a68b5116aa2c3c5a48b4308ce15242f5838911a25fda872d43f21c95fde1a890e5a1ca0bcaa8acf7f2a294b7e06884270f265fec6af845908ae0eacb3484b30f861f1c96f894f129a6004bfb9803969e5b045a68b51168e2d2438897ff8ac2600abfbd8012cd6241401297f3004e5ffc4a680272b762414465855f0b065fdc0d181cf0322063c3f68fd11d6658ec53b86e52b6a445cb4d8bc717462e4cc01c5e514dd60064a697caafff2314bab8313032a4b1abfeca9311095fee3c98427129a1eec3de89050e9a35b4b73875922860094bf988cb0af6160cbfb97a3ade65a268128b4516ae2d345a88b4716aa5e8c5a45025a04a2dccb448b84aff32e34bc5d78b179d5fde01297f5129e59aabfac313061a0ddc03f57f3919219248918e82afe33e8c48a57ef96b22c3c9118b42afdb2c3c7338b42afd74b7c7838535090d39865e78ba317b22ef47308b80afd35e7c58757e79fa229ecb8a57e5922a22c45a28b511a222d2291ad23514695f8e16d903527d55f8619c80d306815f7e307932cafbb2f545cf8bb925262e3abedcb5310962d42becc5db2faf14cc24357d58d7617e4b5c8eaf0a5a396abe9c7f511095f46632836d061957f646182dd2bf95efebdf8b52af9f2d4c6d68b50ab6338b45a644f18fea3cdc721883d110a220c08884f12b6151fea3f8b22af9b288c54d574996a62d345a897491691327e2bd8c9eaf972d5c5a697c98cc22d1abe1c14d2f855f1e1db8b42af8b36e45a657c3828a190a852d0a517295f06b728930af7f373c5aa43f196ae0fc45a657bd82263a0a948c90709be4a42947c90709be4a3abddc6a5169142268448b6aaea75d4cb12435b85b60d6c18650ab920e5b9c22990ab0fca1fb4bc28025000e5e1c018887aaf73045c74157b78af6241c01897530d9a1912bdad7b3120e1b04ba98644af67241c26f86bd0c815ec65ae8b6d16c64a4c5af57af920a191432486cf1d5d5eb65ce8dd915c95e6e01a979b00195eae57f8bbb26d22d8a12dc88904b6220abd4cadb15f240cc5ae57a797122e6458d8cb915c1))) (q (q (ReplayFast.packedGroup 6 0x5d5c68496110d9a1b240068699006a07e43728f8ead772b1c5628ac914da32bc73196bf03460c341c18913119a5aeab81d65917922f745ed8b0b177e2e0c5768bd7119a15242fb8ccb1f5d3e3e4838ec9274a3e3c5ab53a591ba2ca27c7cb4f119a5c0a684c5750b565d5c483965911de01cc9968d091f1e5c6c1b88b57274a23345da8bc516f22e6cae28bc2a74b0b1cbdf8ac7158a2b245368caf1cc659ec9d296be858f15d434c96b9261200bc16384050706244cb9ccab914da5cf2b9bd7c301655c6e5ab966d2e0657beaf295ef176a2bfc5b1917717715c0eb2c97bf169e2b1c53696d99f5e2d4aaf7d5e50d4a2e6c57d8b5f22ee2e7aaf4c4a725be090c3f080d1084e1e4cb6c87c30f8a5c8c8ae80250a1257a447295eeac37241c47795c91d92579cb8d8338abdf25642ba85ab2eae241c4778ec92bde58443648699090e1774b81807d014e586aaf7c5752eae241c76488ef2bde4e465ab95fb169a2d0c5949391169157beae485752eae241c47796eb2bde5f84b8dc1d72e9157be03e9101000e0114321834104023ea60198fa8abd31f0cb9187c512b21424013802522ba59acaf485a511d63e52af4d6eb23be15d42d580732eae57a4b0886cd0d92121c2ee80b106be5d02af4c90711de1e4c4738ec9061a4e8c37295e7aa2a0fc45a98fb11096579a067c0cf0809572eaf795df2bda57a4ae556eb91865fcab6cc7e1048658c2b36c8cd169d597e5e78bc717b22c245b68b3f2c0b21049cf452585662d3a253d2df0aea090c06884270f265cc4306918b094e1ed43d887b722ba1154bab85032e6e5fdc34c86bd0d825a8401a852512b657f2affd5d12f7d57f6b318907118623bc3db87931d9253a47d895d1958e29b4b9c54e991ce18ee0fe83388a4b15d4306918b2eae241c45f97370d7a1b0401a86992cb2230c477863b00e6256cbb3800d10723f6c0d18ec91f622b1c5648a6d1cc61d0cbca8bc4894f255c96f860d2316090cb9885750fc2109c3c984a722ba11543e497570a06230cbfb85250a73241cb319605169e2d5c5a882b32bd91496039895b001a59aca7e44a792b61f843e384a72bfa1f8412187c7094e4b7c225860d23165cc42ba80d1120e5ed4bd9803529d2239c1969103118e5af2253c95b25be18348c580730aea090cb98932d0f8e12c425387e101a21e4c473976f2b922d64b2295d10d265f54b9485250a72230cb9b86990d8224c4ba39514aba300344838fa6a5bf090c3f0965f08ad42ae3da87c3120e5e1471487e5293e1fb42c183af00625e1a765cac71f6134d6be589109a4f4b7c55c463b804e0b6c1af86e512b64e8cb35830c84871f843a687bb0f561efc12189010c7615d433e892908a2232c4aa88e5239616acbea812100924a44014800d2ea60b8483b8ca72c662c3c5ac88390d322bcc5a88b4316520784a5483b71be64bba31dc24312021ef43df87ab0f761d643a687e101a2109c3c991431ada5b9c012802712aa42ac49497f311ce254c1d3940911960c44812855f00b218ec5ac8b45169a2d445aa947126662d224a2d5d3174118eeae4967d196e1b94043942503ae190c34c82b72e52584c4988ac7147229146f785930b7e228c3b88b9c856f5b645ca42438f7a1efc00f87ab0f761d643a687e1084e1e4c6938451056e19344a285a729c219cc129863b1a6a3b2cb198b592c8a3e445ab95d106fa03a40728401080605b40508277001a090c123909f2e5211747488b5316aa51c47198e42aba32d145798b4d16a22d545878b2915aa15240f0884111a217dc8378a1d143632bc6438c6d1e8a244449889330eea20241de91ac9f232d64b198b49168a2bcc5a68b5116aa2ca4233933303c221043ba4ecb8f7619cc32685750f7a1efc3d58793065a241c316962b219a543422e971b113e228c5ac97291d222ef45e78b8117b22c24575876f0a9217dc53e8a2320dd3a46451889f11a22c4c5918b1f16362c847688a750edd34d63dd87bf0f563a44b198b0f16b259145798b5716a22d545a18b291082483469a4e918f7615d43df87ab0f260cb447789072ba118eeaff867312b90ade69384510aea1ef43df87ab0f761d643a687e101a23b2c7488f912cda16ac02c97d52f6e5bac31d97b900ee01b40149611001a1a6436486cd006a0adc121827707062d64b949800af734404bdc8642afef1aecb9b56eb8f7a1eacb7557b791861ef43d5895b06ca58ac19d8873206a18ec05791010c861b24ba34f918aea241c19697b70c2a17f47c857b78aea241c19685ab120e15d494897531afa1a6402c84872fee5edc2ee9761213e52d4067975f05260df441c8405070660065ab974d2c663e8c5ac8931158e277c5798b0f165223441a382f2aff72bbc6fe8b0cafef241c2ba92912ea635f400f895b0dbe050c0a6924f06fa039abeac5752eae569475796ff80625892b36c7bd0f5617f4b7f4e918fc21d343dd87ab0f7e349c76587590f7a114474895fd9fa21e4cae8cb5729032bcc5a88b5916aa2c3c5a18b53108255e231dd3390c765432292ceaf0c7600c429294809d2315d494884871d2217f4bb7895c9d2315d4483832d1d2218547c8c60d249d3a462ba8907065a5d3494883a90f2616acba98d7d0d323a4402482e5033a3bd441c887b052609dc01480772ba22f3c5848bdd16da2cfc0f08f912c8a) (ReplayFast.packedGroup 6 0x45ceb2c97b717b13646b5d967b2f7e2ae453696c49ae3110c29cc7ab2d5113c6067964d0d3210542c0800b0012109c35d84f10a721f1c3da86bb2b923accadd8fd10d321e4c6b888c312b63b24b1a96472e52602c56396411bde36443724d718d765724add8fd10d321e4cbab895b2c6a2d64c0597e52c8114e6add9659005e3f44213879308b63dd401286492dd614e43db82b71ae22b1cc054d719d6657e229cc0270f92073c012895b2cd65fd4afe44f1819e593420a85810016002422187bf0d761a643c987ab056e3f44c058ac71bde256c29c88c31ae245cc27886e4a2e71e4ca384d71ae2a3f44a4045398d32602c5638def0d2619247dc8023049e0b3415084f183ae5f3a067d64d005e00cc34c8419082616040058009084e1e4c30f84490882111429c86df2f6217f475588c30bba13c43db895d019e0e0c6329172819f00bc1bd8d710576033c05844f18bfa1774b2c8587005e3f443c987c92d06029c0fe97030f221b9441c966316ae2d4c5a28b552fc230d45358abb1526220c2a484f0ad075adca74d6632e7a2d6229cd64d088211242c38fd10d32160421387930c3e1b8435d860d2e5e230c473895b1d9253a43db980b16ae14e45638ac515925f7ca9a8a6d195e398caf488cd302953a676488c30d761b842c38fd10d32187c3e4968329d22b1c5628ac914da32bc7318b570f2659b4c0acb53274e13c45e256838d3257f2b26d451302a6064b17c793084e605cb41964d0f6a58bab26c4272c99606636486cd0069605e3d584432c556056a28841308921104b2e98138f2660465ab95c5acb22d645a48b5316aa2d14ae28b4cb01f236c5a458098a6e21e2bd8c8e52e5d570e5c08b9316122f1c5de909715d556ceadd95b3157229b451c98092f625e9cae18b8aa087410c8f84e4d86d23932c06cb350cc22cbabdbcbd517022e4c5e397b7177956feadf8bb8abf329b46f7873f2bf153a6c0594e91dda5e1ac05d5c92ea95906b2c8ac7158a29b46579809178e59045e25809b0123ebc590564197862c74b248b64ac6b56ecb1a96472c8257bcb2f82b3299960267d790691609601e5be8b05173e2c845c78ae70ac25fcc64b4cfb92a233eab2ec6cd213d33ee1638415083260047e889570f861f143d887bb0d3216040058009084e1e4c4ac8cfb2b76116c01280272cd65bac7dc81cf2f5e1924b3897f52cba5746ae897dc99f7239467d58059fa22d64af38cb72bf533ee1638581082a1064c0087b10f761a6421387932eca5cbc5a78b57119a2d647e8965d2fba2d4c67d97e0abf72d647e88ee916ae57ec56397dcb003241caa457f7919a2d5abf9c5e70bd22b62bf1c9072f095d469689750afc32d3c7d98b569137226c3864d71918635c2beed7db12615a3623385e72d195ee63f997b78e2620f493657b596422e3c5b48bb9117a2b9abcbc28f04ed5e1e49a97871b9e5332bcac1f105415e2e2b08d84af0f2da46918b3aaa93160489192912a910adeb6d82b6aedf2e6c5bc8bc5179257e49998bb4aecf2f2c5eb8b7d173e2ee45e99729266634428b9d6632bea3accbb3972922e624c4b2988d9179642ac5e05173958e2b145368caf2cf645cab10d5f52c414d96b198bb9177e4d9473843af90f60ebc3d5915caecf2f245eb90ab17b957de5e795f717815d56b948930aea730249e6574996760edc5b44f1f9b9e20f478f55e1abc22f42711d7291c4557865e696912bc15cce5e88b0b17062e945a08b6f23a62bb2b8dc2d112dd525e5be8bd3292e2ee2b88d0252da6323cbee56cd9cc2342cb8a5043abb21c645e69043179d5a5e3d587b508ad5336a668b3cad232d9c1db8b38ab6f56dc5d1566991e62d9c5e6964987123cdaaffd79d16614da65e98b6926d22c12af7cb3716ca0edcb2455e9ad222f12ae6c9af14e556fe3308b8ea5bf3accb2c95bb17822f1c5e28b0116ca2f0cadf88f310760ac4b1d97fca1573a945f78a4c90ab2e7457d8b5f173e21545985077971a2be45ae8b8f10aa2cba821d78b1d2d34265ee88cf172927ceafa8bdd17a22f6c5858b6f17ae5b3441d82b11df9129ea6b978510f50b1e06884270fc2090c163890b12025ccc49488e511ce25444a98955094e3b5422c84550aea452cb9787c70f6a5d5c09097550a5e00a46848b0f169e2bcc5a889f316513426ba08fab0dbe41dc6d3814d2645129e163890104865ccc4728929239613f425385752eae452a253c2c71202090cb998929074a472c27e97f3074625544a9895111ce23943f080d1084e1e4c22b9669096e1f1c3da84a71a12232cbab97112b2d34263da87c716b258cc3c988c50af642ac8948b4f11a657bcb4b44a7afe632dc3728087284a075c9d186430c925f8c18886991f5623142af95c900b25444b3e8eb32baa129cb949613230e2b1c5228def0ee25e5c85d8b9c894f115c2138bc9172a57348218c12858f090c3f080d1084e1e4c96f84a72bd21ed43d887b722ba115401280270a12342447296632dd615d42d5975711de241cb5f971b16b25d4c1be806d058e5d24b0842c796b25964b318eed2bfe0b1c5ab5753acc6440432197498d325cf69d295feae370d9419d833903f65aaab5fc5750b565d5c4838ec91f1f2d4c5aa8b4f15e62c3c5a1883d2ae934263da915d08aa009428480270f621edc213879311ca5bac2ba85ab00e6)) (q (ReplayFast.packedGroup 6 0x58ccbc38ac7159637bc5318b45222e37ec57c8b8d165e0784b095043ac662c1c5e68b3d03c257526c8cd9108820b1a6c8c0cf0cfa12cc3658ddd0c56142432684270f263dd48c6933b2cba5f8c6c897f7169d3f9e5ec88cd178936466c88fb69ef32ef42a48b809b2359645ab97391d4112ce25989491b213bde57c8b8f17162d74aba8b149c9b2d145a68b4724022d426c8c4b30da21b3c4a68ddd019e18ac284864d084e1e4c6c886970046048c0928e4d269a116cadd87c70f6a00d44a797e325be3accb2c873f14e230d464c8abb30063f447ca8a7b06ee2e4c5d195b91ba539360678509096625346c88697024a048c36886cf1bba18ac31686290d32193421387930e9a1d643d587bf0f7a576c8a18009001600d4bf18e4d1cfa5e8a726cfd1204a5b3416795b505ca0c541bb96cb119e3bdc53d97110ac2410a6c8c4b30d9e5a8436880d1129a377406786990a12193421387930b4219fc2d38f751b221ed43db977508aa4cec00f9659001200d4438894f220a47947cd80e11fa22d3c7bc88cd1c9a5b627bccbbd17022c245d18bd916da57dc5754e4d94e230d45318abb1222570a6c8cddd09663dd406794e10b4e19fc2d086d10d9e03444a6862b0c5a18a434c864d084e1e4c3f0800900161064220803511961f24bc082b51c9a0dd40e2971f129e0c547cd91e507063de4b2d95e9119a3642726cfd12cb23acc34c966305ca58ec0f88a5d14ee5c54bf3893f15722aec1508a6d150e08f439f8fe716f22ed46fc8bc49b235964759965b2bd25fac48d44b39bba033c31686290d32142432684270f26393461086830cee19f41638fa9001610646c8845b096612dc3e387b5196659f4128895523ca0b2c84f91cb11ce232c13b830305b6068c07495e126ca2d64afcceb3169e44a4bff8854a13f3e3c5ac4ebb9d762c544698b1c9b23033c726867718420b1c20c800b00123ea433e86831bba1a64284864d084e1e4c3ac87ab0f7e1ef4ae48cb3003e0adcb94967d04a224c45638acb143e29146f78a6312aa479416582772396020ca38909f06d6037c0438d9129d35c845a3509f8f260adcb9490252b925b4c5a88b451c2e2d22726cddd019e1424726909f1f5253a422c934d08b61ed4659962ea9d3427c7268ddd0f260b1c2209811213e033c16384411c9a3774316879317da20e4a7455c5ab8a2f6c5df8ba517922e0c5b78b0b15da57de2f593beab8b0fc45628acb195e298cae2966d2b87570c5de55c5ac8a2d34ad995c397022e8c6fc8bd8ab6750e448854e996b22d545a68b57168a2d24a1c8e2ca613239c202528faede2f0284fce4d1bba033c31586990a12193421387932e6219cc20c945108b656ecbf187b51f6e3accafa980b2c762b12726cddd019e18ac31685090e9a1eac3de8e4d1f561f947ba962f08a53dd622482c69c9b1bf40674ddd819e18ac31686290d32142432684270f261eec3e187c50f625c8c8c6933b08b6007c00485a10cfe169c33e867312963934366909f1fda5f8c7ba97e512b202c48f28ddc9eeb57d4b318b571f6e2564bf795d11572236453695f69c9b033c3dd85090f86116c339867d0b4e5c8c00487c50f6218b4314869901a2109c3c98e4d2bf65f947cd89593009393606787bb0a121f0c22d86730cfa169c2d087c5003e4cecb9187b10c5a1a643c98bed251e20e436f814d028603845ac83f1168a2d245a896a715a935c614c82950f2133ee14a9796993f2fbc9ac44f1a37e2ae2258ca631bf1033e06882c70012002c2c0841508261064c0084f1019e1904321890519f639342588d712cf224144778f752d025f0c8b98c9f26114e46b1e95c0a6131e4cae2520f969a4d1c5a344b18c82230c47786432612483c62984b10a06155cb37803100661d643d587bf2ea20804b7996ef06820ce41b597369c9b33ec20a85810c822414461800b0c86002498484190826109c3c98449088254342228e4d27221edcae5944f01ea00a40e297d112b9513e07d962525a2008c96353918f924e44018802f2f8621e4923833b196e23ac1b296bea7232394b5c4e4d8c1a5b5c3864cfb882a16043208905118623bc00586430012104c21387930f761f0c3e287b119f63dd422d802f01ea5f0c0138201193e073c1a08b5912ae2564b3597f5272134ceae18b2499f71ec43e284150b02190448288c311de002c004930908261e4ca86889b12b23b2467d802f2f8608041a095e699f71ec43e2890511861e4cb5c88eb2c35226e306889a89e32404494864922464b42067ccfb058e105420c98010b02002c00484270f26033c482894d2f5e1b4436597571f724b44011811309e2393425984b708821f1c3da81cf129e513c69997cb3005513eadd8eb32cb24b7c7e895af2b6a0384a278313059e59caa27d5b92b763accb2c92df0e7e29c464c8fd1161e5d34ad9977c9c9b5ebc7dc802508b62394bb244f18da21604bd7800925a2253420a89050d961a6420c800b084e1d6422184490f56576c2788e7d0f261eacbd14d91ac025b72278c2e52dd20ddca4940cf99f61a64163841508326004005800901a2593406784f11ae259e4213879308b60094b758d910f6e39347e8968122e656ecb1997452ea936467e89681004e00943c987c9039e3644b3597f51f1d36467e8968122e656ecb2c944f29d25fd41b883831b21) (q (ReplayFast.packedGroup 6 0x2ae45598def190e333cb045629815a11cc006561b804e5472b09c073247d57f6afe81cb184243f2afec27110321c940e191cb09b2527aafdcbd3177240bc44155f9950e2b22afbc72509c247249b695ed8c9604648f055e98c262f82af3c2db0ec60c4439387292d793d563ab8f54abb701d418a55c38e361dba5f0c57517c149a628a851f152a37bc43a43dba4d2570c0fb83da8957178425585daabab1fc461b515ba72253848ad55d18b063972894c5752251572e98695c59cba0032894c07b2251570e0cb9268a9d30b6c2bd8e7d0e4e1ca43a796bd2b2d19e62bd86791cf952ae3aa8242a87750dca5088f1179e2cfc5b68841295150de49a8931299a2104b485391a9c235f2818cb710cc22dda61fc1e120620b4461f9224a6cb16048e4c4e1084a535c29a84a69a5f34bc4995129a9c216ba855c473084941de0e394e09f6f1934263864086df0dbca8946758cea5ad27bad3390bc127ce26f885b29ad19e6aa793028c53136c01a4539804e50ea259caff177240c459a43df868e0b440f089ce81a304c45ea40cf8f26033c28484b304861eac3da87b11b22463433e86732a1a0f7c068445986e23db21efc905120e6042068c0cf0a12090c3d587b508aa00248c684b31b225434339867d0b4e19fc2d085750f6e007c8ae87b10c9a034421387930c96509407d813d01c21164ac289472cb23f444a7883907be228c7f38539177a2c245e38b8117462bac5b685eb0a923bbcbe6906e8a734cf45a743dfacb214e45ea8b0917b22f1c5b682b107bd14e67e8965914f65a6c55d8e6316a61c4cbc98bc488b3090c3da87b7003e033c2848d910cfe15d43d5915d0966192ca1285a70b42115400480fb027a03848c6950d0ce619f4a7087b10c9a034422c8bed182220e4133826326125714af295eb0a722334ae08bc88a733e8c8948ac5195e50dc48844598f621ed43d5981287bf1c4cb8042c797062efc9378bda84870f7c4a483df12aa12cc16380cf0a12090c22d84590b02582c3e386290756240432586770d0630840058009269a193406884270f26509407d8031005e129c1658251213e472c65b88cb04ee0b3c0d18b4f0a72234c83b8b948a732d3cb3e8eb32b921d145348c6d132a445cafc90a487bf033c28482c7048611642c084b307be24144a6942087bf12cc16380cf0a12090c22d84590b02582c31484270f2614e447789070c9a56ecae483df1d663edcb1d8ac52eaa256c9c843dfacb23acc5ac97292c762b144998b57169e5dac5a9970107be42aa29cc2c7019e1424121845b0f8e18a422c8581001600249a683ab0966193406887932842192c33c942501f600c401784a70402239c19f8b571a4e5cb2121c5391292033c29c8677058e090c22184b30b02104c34184151202192ca1285e10a1218a44aa87bf001203ec01782cb001600c461087590e9a034421384a704a209dc1c191cb2c52576ca558fff059e0d0c1b58b471692472456a4539848610542c082c70966033c2848539120a2534b8645398f7e033c28482c70c52090c2218413082a160400580090eb212cc0688f7529d223bc46189070a721a5c4ad89f28a7319e429c49f38f2619349b295c90052570cbfa83830dca075c4f98e33a51e2d5a4f9c9f32e522d5c5a88b5314f638ccb0455c387525bccb778cfb11ce0ce267dccfb040153a6067850909660b1c3ac82430b02105431487bf001600243a6864d0f26192c08c942501f600a434b8031005e129c100825112b659f41658277075231cc9b2cb571a4e29ec947c8cf168d3dd662986970232192c48385389bbb2bec5ce8b9f16620784b044d0b971215245b8490da14a5cca447caf903c22cba3f0d6090eea119c5be42c78966033c284864d01a2109c3c985750b4219fc2d394e10cfa19cc1638905111e251c473894f10723dd48c6950d0fc2002420a84410c961f24a1280fb006200bc09e887701c6304400e826704c6099418a82312cc6075c4868bbd17462e045e78bc711be17ac96f8d0b1cc124365a78b510e22243445488df267a2e82486c711275e29dc5358caf0e7e5ddc48697ec87ef277ca0042c7819e19cc33e94e10b4e12cc28484270f260fdc7ba918d2a1a37744618907058e11043e495cb06ea3e960e283109bbb12cc06785091eea4634a86867307ee19f433f85750c9a109c3c982c70012105420c84410c9603ec01884a71d6657d4aef95ed267a4a3a1fbc0cf0ce619f42d384b30a12193421387930f761f14b91918d001654347d288ef1186241c4ac8ec907ee3db41af95e687ef5724b318ddd2ba224bc1fb4fa58966033c28487bb231a54343e187c522ba19cc33e867f0aea193406887930c963e94afa942512b22d64af38cb72fb637727d2c7bb0f864574067850926763e9296fc7111a2144a61f88b589bbb2d5c5ac8fa32fda34b41f84d918f561ed422d46298f761f0c22d44b3819e18ac31686990a12109c3c98ddd09661b2c3648d910c521ef43e387b5269a129cb1889552812427c16d8b59169e44a4469967d208658cc7599729169e591cbc38ac714da37bc39f93af0fe62c140f08b3a8c53364425986c90d961aec6ee80cf0c5618b431486990a1219343c9845b0e6e1d343d587bf094e007c29c868312aa4794b3e92df1cfa386cb678b592eaa2b2c53194e916a94b7e5ac967d2086) (ReplayFast.packedGroup 6 0x5252236c7bb1d4a241c4a587c50f861e4c236963511d61824b418b452f962d0c58796c115aa5fbc2158ab8ad0715ec4838fa72786610c99c864b0c82046429c8817075a073c642949eac6b15ecc1c85daa7870d7cc1f446d8f7656ec752894b2c8a1f143e1879307ba61145798b47169a5f2c58796c1168a4f0c388963511b210dc2f8846d2d0631a45378e8714ba29dc5628a6d11761bd4b2089351dca425c097910ab08b15ec48383711f4e60fcc2193390c96190408c8539102e073caa2949f001a011cacb58438af6241c7d394210bc25bb46b594290c8a5aac26c85390d2e04947ca583f9f4e0b6cbf288cb26461cc4b554ea596a22d5c44a80cf12ae23944a587bb0f263a942ba85a90c9a60fc5ac584182c20332c1fd83f2e5a2acc643884b96a6212c1f8583faa1a1174b968ab91bde21d45a9583d9a2258bc53b451991b24e1428c57c591b22d246888c3d15925f126d6c84b05b658bc53b8ac51b5a4c840eb83b10dc95df686693ea9d4b1eec4a587c32ce22d1c3c98b4f168a2d4c21b87fb1d4a30d455d94bb169932763528a588cdf32343378dd2913715d43398c9d0c1a226cbbe85aaa3b347642e081d714860ce41678a488cdf19bc2c9583b8c0615ec66698398bb24ce4a14583796fa212c5c158359bde60d2627cc4f169d60d66888b44a347468cbb8466f821e19bac19cc450e91608ec1185acb06337bc3ba582f984218c4410975c9817019c605582d910a2a0454854458cc25112c15c2a9108a4c4ac14cc211246072c3b1582796a22d545a9883b304b2d545798dd71685608eb12864ab0432be457f8aef15ea22f4567581f969a2d1c5878b43117a2b52c0ec53109c95cee005973b0c51606e65889290ec609c41d358179772058457356fd96a22d545a28b532dfa2d22b8fc1c92e3d39ce00587271ce560565dd8b9116d62c8c45e8ae8ae2b2d345a18b2916925c5456a5813968e583c2c85811998624a2b27c0312c9d136e018800909b603ec3254ebd84e23af290acb5116aa2bcc5a182b1242920562558815015600d240ac8150019601659a8b2f161a362c569563d89ea58f2c01cc21124e07141ad5801acd61392bfbc5350a62109400657eb96a22d545a987f51f755f9e018802f10ed36fe0268dbf0c9613fc32257e38a721912bf0d36d0a7257b290acaf3242a2ca2608c5752bda2074838826584ca3042af6c4e126da57b4aa257df8e361c744b191cd21ce16f2be7c8c70e9e0c32782c725120a00cc26f97cf0fde535c125819d1036002c2ae8f511e0a1222be8c1c300193eee38c8fbaae3b5c745aa57cf89be09a2be6d1e12e8d5ede26f8f72983f307c13383acaf6305040a580e6af471914386942502e246caba8c36d03760c52af9c36d2be50d861b08da706715c16b829750af2f2a0c5a987cf10762d52bc9c0250a1a191abc0cb931746376c592577d827a5892bbac11707595d966be923f028e5892ba8cd7d2c4a48faba3c7252c721f9c9668762ae8b0cc4b8249f3902e27cab9ec8391bf95ce604b91ccae6700242725731a47e3db418881bf29c15cbe5a88b49168a583c6c25723971a2e1496f8b70ae435f2cb96571582c24ae2aa4c73109c25522b88cbc718d22e4a894c023225108b61b980e9045a0c52b86d7cb12355c0e37a8b4c9ad716046b55701920a1b44b0f56ef814200329d7cc3d1cc621149d7827d11091cf6402898125760bd482b873d0b25302e02f8c0a82cb04b40b256e9aeae48fab6ecac713d630cab6cc71118ce302c39f56d7a20216aab69d1012b495b4627d85590a561f929b7c7f311ee5d547388f1f158e075c1518a6d26de08c2b67c3b91fd15b36270800cad9709c41368230a97b01dc8c5428d90420a3415a94bd0fda14c443d56c58af649f2a78c1c529e15afebdd8b4cad7b134c26a848cad7715ec16d903f27da40d436486cd19b1184ea6194e0848715d430980792bd2090ca704a5785662eea337c02114ae19ba93ec5810b0649f2b5bc11b023a0c3a784cf0925f95ad65c882b3172537365d082b31745184e309932c8487530c12146478c82373432356a794fe27c419156a18ac22cbab4dc81710ba3fba9e8c5750b513c4647b8f10a70b2dcc3528b768a332df442589310a325b42407c2e127a115960f8803488db10dc38886a90d5617c4b1a866124ce11b44078ab914da28e42b2446d91e21c44236938513022634429968314ee2b149d7828712655a0e21b8a6b191a15926d2c58f0b1a019c6d25545920e002c3989544acf306e41238276ace71cc42708268a7ab0d1c0f093d4acdf23c455c81312cbb0ee494c485190a211ac3b753c39556203c9e15635901a58d49e1cbef278542ae5558bef2c99205639884e12155154e40a84d90aa6112c33d850e8a27144c3b7565ba39624a2b26c80f07163caa1acc35905b611dc23990a910e65d1a6b5c7311ad5591e47886a90d562fc460c8667071a2452b20c1df10a64ebab1ec4f90e7d58ee26c850ea6e30aac9b8538587224e12703c793084e381c12149f584ca27d294cd387253158d621c880d0e7d40b682e815f0df5146647b8931158a2a0c6578ac714da09ec9ac8ea5149a313c27a825d0222146481684ccac5f4e9c46488c31f6d4e9e5358caf274d412e428904a9f6f2a0c6578ea31f6e313ab04c0870195333e42588c311de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d6c98482a3241e4d948db876ea6cb5ca441d8bd6a41f5794821489588da1f242ba8907112a033c2258441106e09d41398e11231d225623687c90c2257a42ba85ad00e616a4a7094e9120e3e9c00687311f420fec270936505fa0c04325826f02ee10144ae4359830615d41af82db06b252ac3df86e52c3653843a5c8e50b511b963a7874b2bcd0d6616d835f030615d42368359120a47644658895105a37a406791291c2e1cd40cd819518e61b94b6183d100f202ca70bc2db120a232c26d8423268a50a465b4895920a0b6c2ba8fa727863e843e3973511ca5a8c2d6435985b60d7c2ba8e17105a033ca7488950c22542caf485a90b5a3dbc33d895d2c4e4c8c90780b306b25432907c2db005e0f1c10086e4912b385c41680cf29d21e4c3e48895241e577aa74c5750ce618342d44895912a483e987867b29c225740e296fa912b3acc1af95c92ede5d9c44a8bdb17062e9441d983c9c2f0b6c1af8575120e3e9c9e18fa10f8e5cd4006961300e653840e296c28307060c5ab447d82323a0a0c1c47d03061ef470b9325129a483a992c9052971483e3de846d241d385e23e894d03061c9423e89051c2e15ec951d7e11eb1385e23e846d0306385c95188390f7e56d45aa87bd0f26253c5a48b4d15e62ca45a28b4308ce0784942c54905624a143ba52a391ce1c9448287bd2956251c782974709163d546b588c91eb1385e23e890503061efc3de846d06be53a470b894d241f2d545a98b452cae2e24b0c8b849c2f0b6c48294ab0e4a3d5473e95e7121b160c2c097d088fb2d5c70b857b121a060c3df87bd08da1e4c23e9031ac6640c44ad8c5308ba2d545a987f523ab38646f78a95304d40c65a28b55241e2d4a23ece17121a060c3df87bd08da0d7c16d90cd2efa501c0e59323015a11f481896f688fb433416d835f0af6256c301847d2a5e54cc187509b999e390a818d28f0f2611b40c187bf121a0d7c70b94e916aa23645a987f5199e5f2c7504e37a3aa1dba70bcb57121a060c3df87bd08da1e4c70b8e3716b25ca45aa8b5315e64c943fa8def12b639de54a98249c6f3f44b7b90251cee5ca494791ed0e321fd4be290309c2f2d645a28fd12b92385cb94928f16920d7c2338b53168e583c38c85e72546426c1d88e36a92f1fd45a94e17ae520d7c5d08bd3172258045bf95d30bce385c38c88cf213629dc1d88e3714914e167e896f7204a5ca473b91ed0fea4e145bb8b7116e636e469694baa70b1c64b9497c48b6b31cc65b81d7076216d460b51edab925d9c5cf88b7292d39de8128ba12c0257948f6490d830652ac2368e77121a2d5a73bc725120e15ecafb959a921b11b40c198010f7e1ef4a5595cb103a47849c2867526da56c473b890d25fa0dc47aa4e778f7a6004b1994ab2b9647845aa8b4510821ef4ad887bf0f262d24b078af316522b5423381e11dbe39dc3ba584385ba501aad8c3770c3201d40b895aaa70b060c2368b59251e1ef4c008b55108252ac3c995cb0fe240c4ad88b48a0634e1481894651659572e39289070ec64d940e195cab0031c9448394ab06be0b6c73e8f550b061604be887628307060c5ab577d86be5df20c1c1831cc2476648291d92c171f1ca5cc8e52c694766482857b08da1f2430284ab0bb23c24a14847708e6232c4a788e7102a1cccc0090f8902b5aac7b64459886e2e0a101c7c90af618142ec847308ee3c24255960b120e4f0c7d388cb2852205410196ab0fbe1f8c22c83d505420b34135826d0625060e0c18b568cdf158446f84370bce4b7cb588a77100e201433750fb929a226a84dccb7010e47620c1c183129a3982825d4b912213986236889b8a4a2d621edc2db120e0f6c63986e5029658e41ec418383062d5a12fcbbd174617942b088df0e222f645c0843708ce1524a0f8e611d4e1a8c3538a1d143629ac6368c690e7e4b7c12f90fa830756ec236879311363f44b2c8b5516a62d245a3960f169e2d34be5883b0306237c2f289110d4e2ae455e8a4514c616fc09686f49c2b2e845c88aa11775226eadd846d0f26226c3e38b47168a2d3c21b96889be32e845cc8b73170a200c933489b920e226cadd846d0f262d545a48af3168e2d64b078b4f28722d34be588df0e2217946f88b2903c2253c5a182b106963a9453689eb1bde39446fe81a7107231f470a89469d4b0d2c15889ff152a2ae46c98eef1d3e494c7258845071a3fa263ec5e50e22237c488933d288a2ae455d8abf08620b645228def275e25dc4b18c7d1b262fc26f8cb4f15e6241c1af93c3129e23142c18581168600346f88a6d147239446d698129be30b6c4838a9515723bbc92988390706251c18693450322426a6d6c1a300b25b0a44dc46d0a4b14945aa489586be0acc6d68bd288db2d444a58b5916ae3a94483894b0f861eec236889b307225645a785752c8a236448387c50f761f0c3c988cd0e222d245798b45169a2d0cbe284670bd61a948558df127862c3cb6083510712225456a91f7085629a40988ee50776412a44ac5750c2a225406785a90b5a193402c97ef19da0bba6f8c8d9165237c47d8525b80f20ddc30a925ab07f37cc19158398bfa58d2236c95708d95a0e2f385ef15b533ce21b830f061a01640d18cf29d8f063c006446d9d8e1f0c2368c9c9a3f23642338d1e993b2d245a38b45169a5f2c64e4df19be2) (ReplayFast.packedGroup 6 0x97ca558c3708da1464482894f0f7e05dc3c989711fa22c3cb288b5492e315d44b84c378a3225345ab846d04be1ef428c9325186e56d40bb974d204a5bcc48287bf0f262d54587894f168e2d245798b29168a2d34b4497cb168639341a381e1086610a415883892146017c0338ab707620ecc873894712c6535441c8c6f1e292ade55b92ee986f30dc5ab4d2791be2d2261bc46d0a32253c0bb825f0f7a1efc5878b55168e2bcc5a28b4d16864d1c158838916a630dc56a90b12512331a61bc7bf06d630dc436894110d64cfc7ff4c37920a1ef44a38f052689146612f87bf0f7a52ac0bb846d0f2614642bd8c3729d217f4631950d261e60e42d6845d0c9a23bc48380452ade43345ab8b592e523a446938a7a986f2d5c0bb85190af6097c3df87bd08da1e4c7308c373076314c301890708ba176c043963316aa2c3c5a98e1915e64f545944c379cc205dcba68fa32de6146412f87bf0f7a52ac23687932d522d645878b55168e241c392884115e62ca45a28b4d2f9658d41a381e10a9218248258ad50fe230dc4e74e619f4605dc28c857b04be1efc3de846d0f263984c1d890712b65202730d6a9120e304639297e10659146612f87bf0f7a52ac23687930a3215d4a74962b1f22241c4b8c72518220cb228ccb5708da05dc12f87bd066252ac4ad87bd0f7e3e8cb7995c90f262d1c5aa8b490ac22c3c4b88b5929022bcc5a28b4310821c942f38e5506a20e2428c92810fe2202c40487632cde068c4ef91ba92e315847d188b916b22bcc5a28b431082179c72a83512502344440588091bde59ba28cd0c91a210cc68128b5916aa2d245a697cb0d4a393212fc17708da097c28c95332bd1097e5ab8b4f08da05dc12f87c72c622d544018793129e2bcc5878b4306a20e248df8aa715724d4212fcb57169e57dc12f8e6102ee598cb0c95b516925d3440189052b621e4c5948b45161e2d342a4894f16860d1419888392c4d0cc61c489050aea251c472962d0c9a0cc492985ad12e22ae2b16c5752e0a37142d45619abee097c7308b49120a200cad8879311be2d145a685492c32589e71592deac3324142ba88391076251c5a988e5079e0f4401a974509be608aafbc46d16a9398612f81772cc611b47308bd9178e2e045ee8ba30e22119c5278a77266629ac5de8e0729d156c62ba867329d25c148ae912284bf05dc236851904be56c4af4d5e9264956c60bb825f08da56c4af4cb570f8e470aad8cb4f0a3205dcb31846d0f262d1c5a28437129a5a2212fc51902ee11b44a79533129a097aa99c57b264a12ac30280ad015e176423b8473006a003447383cf2205097e12f8b57169e1f1c3c98b5510065f2c5798b43161e46fc55c92c084bf598c3c9825f2a5f2d3c5a38b5510062d349338b44a61315ec322864126725bb28ecd36d0af6190446593390e66553c00651d588ee11cc2729428a36f2f644208bdca347192c134805301f600c4bbc4fa58e222d3a542c7330af650a42f0841f0a6a5e0a3a5d78115d518f6286883684bf2f1c12f8b928a3311b40c1435999f618f41a0418391362d5a0bbc1830aea05dca55874b11ce060ca7081772956072c8388fd10f7a146448298390aea1b6c89487bf06b211b43c98fa500e6003439384db0ec6122c3f8900b098e2d545a995b50e323eec41d8a8521f337bcc1a8ddc8a33060c0bb94ab0aea1d2c3c9835902ee1efc2368183295653a428c8907118622fcb1994e10396586c3b183710fe25dcca868b5508ba47545a94519830605dca5594e922521efc3de835908da1e4cc1c85192ee51b6e39486da9f4b072cacb94c30ec51466a5591e12b9505de0c1857508da05dc3e383750a32241487c874b08da060c1ac81770a321f1c1ba890521f23e94b2c8fd1112a44a48ec85750f2653844728be1003a463c00684db0916468c4638425098e3accada979714ee5bf28d1c575231e232cbb884232d96192c103802f01f5463e16e8f971196066cb6550f98aea43e27d2c575120a3e9c1ba91d90f8e44a444a84bd001914660bb83750f8e0d640c1846d0f2658cc7d28fd1105a033ca74851930724c3c461867b29c2468c4ae45199d66187cbb797672bbe463cb948519307a37328c7cbdb17062e949b2983c9f4b0dd43e3857508da241c7d290f9a2ba5cd40678641088a20dc2d394c29f4b1f1c483983906ea15d489484bd231e2256b0982df00e63e94a7044bd920e35ac26d848a82ef0d640c1857508da1e4c3e4861102ee24148ec95b5112a20b4067912929d257a42d485ad0036193433d8073129e46dc1c184bd21f2003225ec90509b6156425e935d0836232c3258f5b1d06483ebf38946a36f59647e88b57122e39de55d8e63304d225648285750f263e9c44a80cf0896110441b827504e6384400648958aea24147d386110b5216b4039800d07f635ac4a3845d1072253c5aa8b57169e50ac4018def1ced05de0c1846d0f9218441ac85750f26225441680cf29d216a42d68073236e0dc40bb8b570cf646dc63294e11d663f44b198575117e230c319830d034606fc006842508ba11cc90793650ede29dc5358e51169d46de5ac8b4f2c5a597a0bbc1830aea11b43e48611112a20b406785ad00e616a433d95e9003653a489496591d663f441ac96330f2625746328f97001a136c2ac84bd08ba11cc20d864b02ee)) (q (ReplayFast.packedGroup 6 0x19847358b0e84072d444ac8a8502ee080c47685e30c0a597c4838b57169e2d1c3308b45253e2d4a75ed651061e0c44b358ebcacbf05dc47686090c0a15ecb2b930884072d5cbe58959150a21f40bb88ed040632749759657120e5cb45598c8710962d62b2bc2db0c8a232cb289597061e5f940e29774a5d70b6c2c1858125d63b1c7665651808e045403f4a8582ee193429c8959298a2a1445488ad2b92594cb1990cd2c765fb455c8a39286223645ca8bbf15da362c593563b86be23b4302963a950b2d445428b4cac4f23b42f18c38abd30dfc4764a85abd215ec4ac864d02ee2a142ed85d911da021c22e8b59169e2d0cb13962dac5a2c3ab13c34306ea0d7c5798b290f320edc0f096a70e912a16af4853912b2531432685e311d218143048b4716ae2d3c5a2929f24ce2d4c3f88a851eeb589c5874a85aa8a241c2bd8fa7001a0b7c18788cb2d563dd45424c39859e22ec61c830eac770b6c187812300fe0024aa780ad10e6121c639829b00620f62735d5bb168e2d245ac8b572c1e2d3c5a185e50d4a51acb2297ed1262338c55c8853077628e45228e6b219647342de55e990fa2564b1d864d168e05dcb288c9d11da0d7c5ac8b0f2bd22d22b28c87d12b258ecadd8b4702ee2d245ac8b57169e1a94a35964526fe3ec2b1dd5bb0c9a2d1c0bb88e9040618745a48b5916ae2d3c5a18ad50d4a51acb2291ff1f622c3c29c94c505b60c3c186812300fe1a5c0038009008a142428281cf18e632dc10d829b097e0f64018848c8407186c101562d868656ec5a38b5716865914bf68389157228e44ef90b115aa43341bf974d28820bc2b13cb4716ae2d0c56a96452c335fb4b0bcceb216158560329082ac1747fc57555f796b22c3c5a48b47169a57a65a18ad51afb1a948ff4c9dab762d245a38b5916ae2d3c5948b4328d64f9a101cb59193a2d3a0bbc1771202080c2ba867d11ca16ac6be85a9022a033c60297d4840705dc4a48202abcf2d14753c4670a923a9aad8cb1d0fe62c82a78ce0b27f152e658e8aef1dde2c429fcc0090b066074325420382ee254c0bb890104061ef4a5c91eca6a302b499151ed92aa1eec3df87bd0f262d545a890f996b240944208b4915e62d145a68b4308ce1a942a482b122d62a4444450e7ae5259f4ae491ed0e3243e456396bf2f0d33ce40c95ca986f60a449397ce89571efca55890106be30dc2c18581001a0b6c0e194072a42579c03a8cb0840705dc4a98177120233ccb0584ab02ee080c3e18955169e2d645798b2916862d447c8d60516a9080e67984ab040605dc4808793261258d432685e30c122d44a788b4e99e712ac3c98cf30f8e1f145a8935116a933ce255817721ce3e445a844ab82ee254c25587c702ee2404a5c8cf2a64b2c9c5c18b9516de2efc57684370a9201940b08cd699e72d3c25587c72b62080c5a895c902ee242c3c9861f16b219be679902510824c943378b45086e15249fc8b488cdf2ddc3378b98a64b2dc45c28b8926665c8a255d5b110fa0c5c10181770f261f2424784ab12a64a6a255c9010af612ac30280ad2852176420d852d001a0b84a04873326494a6eae48b4f16a2267e43e89010e2233cc5a38955161e2d645a4960f15e65b045a68b4310821a942f282b11cf211a4235899f25360e0c49487f1304a2834692529b85620d4435288412bd2198c32f929aabd30ac41a886a510821c44bff92f308724a6eaf48aa719a2201c94d55e9916a0b54169893112ce2b1c4c288072379267e1a885e50d4a193461097ff23fe4bcc1298439130a25fc4cf8015042a272c4e48c8d190e346486592c5013242eaad8d0e70f8a2d52a78c711161e2d1c5798b452d822d3456a8437212e22ec53750e7a1ce1f0c5aa50e782ee25443e44cf391aa234c58a420382ee1e4c67982030f8e439c9ea8b508407080c5a84cf399e62d429ead0c912a64d465a7963316b221045a48b4527aa2d32873c3750f8e05dc48093092c6a1a043418c210c12472ca784cf384061f1c0bb89510f264d448738cf312a64d9475995c92ede5d9c3f995b117062e549368bbe99e7439c1019351169e05dcc0189532b920dd43e3879319e656c65a48b47168a2d34a99c6a5283d33ce3888953204a0b6c4808ba5170642945ca8bbf086e119c2a488d3227233cc04391cb074a32dc26c933ea9ab2404b1d965aa7ab4ccc96f53518f8e05dc48094b8a67f588c323420382ee25441018b551f2325547c8532589ca00943409425194d146613994c30a320c32101c20302ee254c99f932521cd4cfe16d835f02ee25443e489010af65024bbe84ab285206542118814a64b57244aa879324a54a265c78b9f21762ee2929cb4916b22d3c5798b4d16a62d0c35282b10fe63c7a873c177219325445aa507192a62eea101c17712a2080c4aa88e716aa0f6c7c8cb591e0b2d3c5798b292c0a2d0a637cbb5177e2bfc59a960516c5207ea828e9e87b725544a8890105b64f0c46285830b020f6c006881f180a249498e830f031e01d4975417782ee2d4261bc7bf06be1b9473e4519809201fa12fc1bb1d9905de5ab817704be52ac61b94e908da1ef428c93250f7e1e4c6378fd11cc22d544a796509cc32c8c58d8b132c2a585c5904c6f84be14646378177295630dc2ba89050e4a232c47285750b5216b4a70804920e207041724c6f96ae) (ReplayFast.packedGroup 6 0x19a494c578380ca17a451c89df197242d41774c5d8bd22d545a88b531e6e2ae455d8ab3147237bc5438cbf19722fdc62e97eaaf0318649bf476bae8a57247d196f32e9a2d44b078b4316b22c3c59483b70ed55de60d18e128ed70d1409889eb13321dac9775745929a212ab5fc95710954476483872510261d743af96e722394e266f8834d15a1212e4258b5699db1c94b5f484b96a24e248128ced10962d1c5a697cb16922d645a28b550d4a4802425d74519da4e24812820302ee5dcc5a68b4916b21a94425977598f65cbabb9c9070e4a204c3ae875f2dce072c0e1949eae8b33b49c49689a04a2d34be58b4916b25fbc3528ab9148a5cba953c9070e4a204c3ae875f2dce071c0de949e99db4e241018177120a33b44a5968906be0b6c476861d2e8a231439292a71dae5894614830f03965dd2ba2c9052e895a260bb82032712252c5a388cf204a2d34be58b4916862c3c5a28b5508ce15243cd93472d122d4c21384330e4a1d743f892c115722aec55e8a1f1cc6298c24f8daf2ece1bea4cec4670ac2237c4ef8a4513320bdcbc585c10e361c7402f813913395d9e74f976699db2d1c4679389040605dc6768b4d16862d14594894b16aa4d1c2a4879b16a65a2439284270ec21d740d181c90fe22bcc1a58e9f242a5dbe4e98a9caecf0abc8ab4cedab6a2d1c4679389040605dcba697cb2c1e2d0c5878b4516520e24ba3894b0e4a2d543cd9689084e1d843ae81a30fe2384c676970cae8f3f445a98e670e3247c2ba2ce7d0b061604006973d8386315ab5fc1c929a2470462b88c9103a57b2b2fd6e72caf5e1496687eca713080c0bb848f27123e8cae49657168e2d34be58b492c1e2d642f2967506be0b6ca078ebd25d63b5c45f89072cbd59d65a486a50bca2d0cb0788cf16523ec4a318ac7158a2b2c9ba8a39148a32bc531872530263b3c2de891525862d4c277846b07161fd48a74ed79dae1912b2fd3751095595e9c482032b8b3e8c5a38b4d2f962d245a18b59161e5fbc3528ab323fe321c56a940f1f614e26101894b2cae4e24a03c377228d4e260bb8203271235d448295c51192160c2c0800d2cbe501aae2c90504061b6cb3a87252fc25712b3ac17704064e246ba89051b12597e474931927dd595e5a38b432f962d341018b0f2cae503c56a90b124aa28e445a8ab92fd9595e5a18b0f07122d2446f8b4d168e1794467960f2f96252c5aa8905040605dc5948d752e9a0d1492a90a315aa017c8a3861b06fe4fbc579800f0f3a0ac40f08213156e27241d883b3076a31b468c89472fbe5cf29c4c90506be0b6c8a394071d7a4bac9c495e78e4a39f2a4ccfe90df542d60d190b49aeb2414a1188c51aea15642958e82a7df130c26291c70a6a3a0eb2789469b13241436d8177254e4e2475e88c705be3a0c0128023023220cc6c48640a7131914325853909fe1a5ca62883302460c3c46382df1b1336243ae52a7920a00c4bf38947028e5b84322864b0a7213fc41984e50e4e1d72933c1930ebd43ee1bf91469ce7191432584ff09ca4fe4739420396ae499c10190fb16a1499e4ab8202992f0d5464b4fa59bde10ac3a481a3254d37c61a2834915ad080e101894f16ae2d445a78b4d2d7e3e946f8835f168e0ddc98c8203120a56ec0bb93890af65084a119081168a50e49335389968e56e4ada8ad5002e2ca26f8cb4f169a05dc47685e32d7e4e24304861b168e2d443308df10ac2579c5aa538996a22d1c3308fa5040605dc47685e32d7e2414add9389115222b447095b3157229b451c8dd50b2201649f78f0d2cbe2cb429c82db298a0c3a9f7c8df2b6a2e849f796c2a7132d1c7d2820302ee23b42f196bf120a56eca1c8ad524ce2d14786801716520b6c97596571d7a3b5e325853909fe5314a4c8696802f583c5a48b4302c22d543ca94390cc202441a68017116a3b5cbbb8e4b071a4e2452f86fb0dea15042a386a713023fa450793af13d94e265a480912c1e1c445368a3913d6291439f981306420c7c6ec92bf27113b5e5a480912c1e1c4455c8abd14da28e44f58a4514c61cfcc098321063e3b5c6ec9389886201749c44017869a02440b092670f2a1c4433095b3267a511455c843105b20b5c4d4896318fa032c4be82b1002d3e96b5f8fa52b7659d2b91cb432d97495456a5675969a2d1cb3a837f06d6470ab3acb43161e19841c497772cea2ae2a97d0b115a93e965a88fa502ee5afc786952e9f4b5afc0bb8fa5115222b445788ed0bc6349c5e68b8d17825fe45db8b67163e3a6492a8b7b0c362b927d2cb4d16a25afc0bb8fa5116a2d1c5a7943916862c3c9339255168a58b456a4fa59f4a5b2ab7dc79b16f15b2eadd96bf168e1984bf68ab9147229b4b6588bb16aa2d245a78b0f0bca39441758590ad9756ec33097ed1572583c4cc56bf9296080a52bcbbd176a2edc52b8bbead6b2a3cb53c8b71d31080e1019630ac5b186c4764c9da1de36e2542d6b51715080e5a88b4d16ae32741018959150a5a9c5a386612c595a9e2bd835f06ea0ddc5ac8b4f16862ca4579939f2fb6241c98486452cdf18148d985da993b080c4ac887d2b922d4464e8b4ca53f26640984c9d96ae4a7c1af8c9c8407080c5a6514986a601947bad1490261080e5ab966f040625640bb8b4711da19843048f74acdf2d445ab820312b221f4ae4929f968e))) (q (q (ReplayFast.packedGroup 6 0x80c0bb895712b6253462989cf120e1c94c1d88cb009e0b940c987610ebe128c40e86752f45273e5ab8b5916862c3c5aa8b2916a61fd474545b5866215ec2da8343199e0d941b8837b129e58cc5a889cf0bb617644ac808708ba2c3c5aa8b5910822ca457981e10f3a4f5a4e7c5b5199e0d941018331129e0df41bd8371068615ec0bb8605139e5aa448387252fc24c244658c570a72064c0e649cf90962d5c2f18fd12de658cc5a8974d161e2d645a38b4d2f962b545a98b452fb62ca457980650e3207843cf89cf1bfa29dc6468caf22f2163c7a2843320b5333e2da83310af6080c0bb8ccf06be4c6447485db0bb235844ae89051aea58d4a1490811e1211dc6878eae9ac305dc10183310b6a23a46b0894b0af6176c0438ccf06ea0d7c1a18ed716a135862bd89072fc2358276bd63316862d645a98b2915e60edc0f0983f2641362676b942898bb2d0c62e8b44999f16d41988d89199e23a44ae89052c69333e2da88e9199d3cde6088b569b1316d41a183310af6080c0bb86050bb6176423b84731b12257448294291dae1c944658329009e00340c981990ec21d7c254881d0fae251c1d8928b046a2d5c5878b511e272d0c5aa8b2915e60e2447081e105622ada76bcdbf1d5e13949818ca09b130cc43028ccf9296333c5ab4d618af6176c48387251026232c3af8ced809e064c0064ccf866215ec2ed8087199e43346084ccf9f4658cc5ac8b0f2f962d0c7478b28982330445a347ff969a1dae2f98ad48b6b16d45ab46798eba3c4c21245b596a236247d1820306623d8c0bb87ff12b233b4b7b876b223a23b4304801d0af616cc98f8ed711b22e246b08bbb17720b6c95188cf0f3616d4bbe93510b9e072c9818679199e426c79b864d07060c3cb28807f0c860094b7388330eb94c7e6c48fa30662080c0bb87ff12b21dac88e88ed0c123d8c00e85e30af65bdcb948ed705b64a8cbbe932325324d440e585cf001a4c0c33c8b55263e233c330909b205e412c3f8875d2dce111c6328029061e04540918642a137236484d531f95b62dc45c795d915f2342c3fa8ed1152a2a4c50f8a832aa641ba951c1c906b640c61ff823a9daf256447686091ec6007476b903125334a643cf879b160d4a665bf879d15ed3b5e88e81c9047608dc15d82068fff2d5c5a6817704060cc447686091ec600743b58d8912ba5dcc5a38fd10bc615ec5a88b4316b22b545a98b4502c2236462e82db1d7a3b5c45f94d12efa2bcc0d1879f06ae0044a018ccf14be2b1ca5d90dd26421ffc400965c98bb2d4c5ac8b5118ba2ca457983b70f3e54549904d898ed60cc4101817711da18242bd8905129e252c6c4872525451dae5ab833104061dac4ac8f632d2a33b6198820302ee3d8c2bd89070e4a5f844658c57032600342bd8053009e2a3424385e08ed70cc40bb88ed0c122d1c3b58b5718232d3433097ef157228e4587952f16851dae5ab83310406252c5a38f6316a21dac6088b4d16aa2d4c9a38b449823241410183310af630423b5c331040605dc4a58b4711da18247b1974d0ed65954b918b4c8ed724142bd81770e4a5f844658c5703260b94029804f151a121c64143318ed6256c1984ca18a021d72198c17704060cc43b58371223a253cae48ced25322f3c5c98bbd17462f645ee95eb236e17942b096451262395c5638b81148a5044043931f167e0b6c650531f972615845de85e51bb24c2e8a38aeaa5332d240bb82030ed60cc46768b4706e2253c88e95c925324c7caf3940f2a26505c5db8bbb16ee1e6c9c289070e4a45ac88c930aaa270b6c41c9729120e1c948b58f470b02544c229951cabcf0dc45a3894f2b924bac8b59729169a505e47685e30ac2233c7d186611b724dd45638ac50e1e28e44cc8caf2c4e0e0cbf8531fa532080c3b5833119da2d1c1b8894f1c9e2d545a697cb0bca1a94953d1471c994a663b5928f929e2d62650cca126460fd40e4835a9b5315b46d4516b920e579a88ec1c3263d393e2b08fa32b9256e45a88b4d16aa2ca456a86a510823c5c4984d178d4a517a64ecab9156628e48b5929308ba505a53dc5090eb90cc65ab8b490ed6080c53d895b129e256464e940f066132763b5817714f6253cae4836511da178c4ad89592de6345c58a8b1b164e2b4486186610d4a327268bc76b129e3e8cae4895b12b22d445a38b4d2f96583c5ac8b5515aa1a946c588411a2d29ee3b5895b16ae080c0bb8ced1c9e3e8c53d8725168e2d345a48b590bca158433093752dca36e253dd74d2de629ec5a84e4f929e1daa676c9590ed529ee5a68b492c1e2d644ebcb530d4a405a3b5c76b16ad212e953911c8ed7212c10181770ed6255c4eb835f05b65e0497588ed1d7a185c38286430c8a5b9c45f89072c363c4c3ae49d78406212c3b5894d12ae57247d18177251e2d445a38b492c1e2d0c5ac8b55165221041db8933158e27ac6f7823f19da2bcc3ce81e10696393c6fe423f96860edc5aa884112662b14657938715062b1c6f78a7b16a619a43fa8f3722f21c643e8838b05b20b5c4c4898113ae258411f846913f133b6483837519da185c6604c5d83920dd498f823b046e0af4103476b9096080c39b81770c3e5bccb5f97451f4657243b5978116922b545a88b472c1e2d0c5ac8b0f16aa0d4c1c48c5d0e4a5e0c55c8ac70262488c8b18d030772) (ReplayFast.packedGroup 6 0x321c5a88b0f06a21e744e48214905f1c9440c875d0ebe068c21389552b722d1c5a68b492c1e2d0c56a8b0f0d4a01941a988d7197248f451f864d13ca4d4c87e4287891e4a0c2da820312aa333cae48177050e093c5a78b5516a22d0c57987951f22267a143d2830b6a080c4aa8ccf2b9205dc6b08b51062e2d545a795b9091e240438887951082267c1b4927d168e2d345a4960f16862b5458786a502c201941a9923d1cf21934331845d08d6190427d83ab097e003c06689a71356269464689dd187a321c9598ef3258a24e4143909290530ddcb1642c792021c9440c95fd0ebd093e1bf962c8483333c2da8203120205dc4aa824f048215ec30492530bb61764b1a837f06ee11cc23b8d89213d0ade5e08b8d176e2f345e58d7516f509065a8824f04820dac101817711da186c4a98ccf0b6a255405d85e3056e2d545a68b4916a657745a242b7ab922e945e88bd716de2efc5ed8b8310761c643cd846717ee152415b8e371bde1a8c3538a95058e0ac4154882e84832d441278c8506ee416c8a3905b02ee080c2da8ccf12aa254c1278c8516b20ddc12090251052072494c90e69053240487c86412dce1d843b288c710524c7287cc8c50b02315a82dc1770406333c2da824f190a2d541bb962d20b5321610189530b6a5d345ac8b47161e235c4eb424f8482080c4a989550b6a333c349967d120205dc64290f90af6329c320920b098e4a8c0439425009a02bc0118117260624a4a048e7d0fe20ca41708333066a369c4768f63049e18a42f182a105464aa4b948b5116aa2d4c5a28fbb0f3660b2954cb9517a22bb45eb8b6f177e2f6c5938fbb2b2622f2951c5db28b2178287ccc850482080c4a989550b6a59f466781772b9256e487c928325462d445a38b4d1692583c5a18b5515aa2d4c58786a526f2058446b806506a6395c5638acb168a28e44d48a4514c632e406685bd0df2109c007845d25514a8e480835f05b64bac4768ca70c8239f4b2884fb2d860c3c0e4875323965af498b52838b6a2d627a4c9251e92472a8ead651194d4046adc960117422ba4af29010990b09041018901190a47542bd8ca70c825944905835f05b65f94b6194090376108c39a520b8af659bc98451d5990a0904101890121f20d7c16d92eb194e1904465965108461cd40ca8310a1f3080c4a985b5199e426e5ac95b9169a2d24b078b5515aa2ca45a986a51e2e4de2753d7ad16713216120820312aa333c4808ea70af6329c3208e0b190a008ca1280fb0bb61784018860527293a9e2da820312a6255475d8241199e240484f8b591ac20da493e8ca70c82382c6428023284a03ec0a3833b059e275e5a88b4d1692583c4eb4c85990a24a408b83a6990b140441842418406254c4aa8ccf0b6a05dc610892712460904753837721f2494c84d81cb190a1d7a84dd63306ee2d645a88b47169e2d345a4960f16a6426c46986a5202e0714167830ca1f30ddc4938c2130060b6c476830d061e06fc06a9322a0b74f543ca96fa9d4f09041018923124e30843408953199e24040bb8ea703961d7c3b288c5118e1c9caf8830d0626114c00d88e92ca2192c27d8eaf0a5a130a753c2410406249c4a98955199e16d40bb8eb31d4e58ec5ac972916a22d1c5a78b4d16862d545948b53273e1fcc579926d191618145a24ea7924e3084341895312aa2404ae48ea716a2273c84d82cf28253a9e1af82db25d6232c1878de900fd0906101892318421a044a98955199e16d40bb82411d4e416c866940f25462d545a8929921f1416e75382410406248c610864d12a6255466785b5120205dcafb857b23aa068c0e081c716a22d1c5a68b43161e2d5456a8af30be6058403282b10f3a3c645a2928327e53c6630285db2c521762753c2410c9a080c4a985b5199e242c0bb861f1e3243341b595c911da178c30d8ea716aa2d445a787950cdd3a9e5ca8ea717b53c661018955199e16d484f85b50406254c4aa8b4f1d6609043268ccf02ee0da447685e32bee18149059729168e2d3478c8b54987f2d8c5b48d7516b509061018c2112461a044a98955199e16d40bb905b04824a8c5ac8b5516a62d445a18b0f16522bcca1f879d187d4c7e46b8b0ea5470dfc0e3875f0eca1c9c8a384528483427c1bf824124a7182447642419d7658ccb3e8b5916a22d1c5a78b4d16922d0c5878b5516521a94120505b8b6a080c4918c2112a62554667890102ee416c6b091d5038e0e045ac8f6316a22d0c5878b2915e62d4c94c8f93187d47562bd875f0eca1c9c6b686050bb6176423b8d88a0b7080c340864d12a625542da89011ac215ec82d85db0bb24754b1a505b8b6a333c10189531d6625546b08b4f20b62d52905d32517b545e646b8b469d4f2f245d28bd1177e42947538b82a1372d3c5aa879524a5416e2f18605264a5ca45a38b4d1e332d4c5a28d758fe649b26b0d74d139d333e4a88202939f2d1c5a68b492c1e2d0c5ac8ad516521a9490545b59292080a198cf191709080e0bb8203066215ec2da8c530c0625344ad845d11da255c1a189cf06be0dd466789070e4a60ec78488ca999f2d64b948b5116862d545948af3076e07843ce8a78939f0cc410181770b6a180c47689570af6176c4ad894d139e0da419480ad2606232c477890716ae2d545a88af30f3a52024e7c3310af616d430185db010e)) (q (ReplayFast.packedGroup 6 0x79cbc749d792922d5a4e7cb4d168e1a645a18b4916aa4bcc2f288d71bce2d5c480960f05ce2b5491e864d0cbe25247d58b591082273c18b94df15e61e741588e79262211a494d91ed105e275c5a982d305aa3c7c4b387f91309537e5ac8fa906d25b14a6f803507b214bc4078649256e0cec1678fd313ad537e0a7814d22460cec1678da709c2275a4e7cd55139d485630d80190f8e3fac36f814d02863c7288dc83b1ae943ce1a98ad2a14720ec5c74f478406379c4a88b569bcf1a64173890b11a2379c5a4960f16aa2d1c5a68b432f961794979838923fe393456a94df281e3554ba395c5193b2d1c48597cb169a179434c8b4325e60e24a6f872516aa39348ff8ad5281e2ca43de861b11a20b9c48286cf0da200d413c9147127e0d0c1bf8af31e8e0ac40f08559156e0ed464e94950fe2446c77a4c9d96aa2bcc3ce85e51aaa2d0c1c490a300be234455c8c9d147227344ef8843242a478c87954df96aa2344a1c8b4f2eee1e5455c8a6d1472432ca6f53e58012002c1724e6b8a0e15626f3c90b05ce21f45a697cb12965a24ae28e6a8ad715ac2348de69387235c9f2476991161da444341b591ae26044c289611386017c17982f706a206d2a97c8d700ce198c2c85523900e06c4633473d91a61cf285bc8d7216d261e2b18986847f23c411f499d8bce26721cac5e5072945261c491489d4b200c7524983909e260aa35c8cd28d55486b6d95d6a9b31eaca6c54b3925652caa8ec0af2a7540ae2f2902a9eaf1fcc7ab507991ae41e2a43c797290d4efeba083f2a4c3236c93053b9919e4ee29a8c5f7277d431646f90c4a5d715ec975474d800e4d42372c74d0dc942ae46690aa9ce323dc73852df8f2e4b7a9e8c8d927a14e263ce9388a5271794949536589024d928b8c8d722e1540e4389522a6431f04a81437386e64c82312c5630c4947c643e91f0a9130b8ca44473d900e1cf285bc353216d08fe471823e933b235c4ce439586920e5228ec8f90a39401646b9004a293233c8a44ea58f463a92a89c8f12cb947de46f91f69b4b235c6d2470bac4a1c2a651c8dd194519e63938678a9fb235cbc154df91aa5b62a6cc7bd2c5547e62f591f8a88b233ca2254bd92565e1aa59d5c92c7d40ae2b0902a9caf236c72b4f5791ee3d5a83cc35320f130e64538c389cc31d9c7304ab7868a2adaa4ac90b2e19428e46b90a29a3f17ac68f548d9256602aa43c8df2d613776ada8ddca9032344b34547dab725e9aa3cc57b2c2151deafa9680894f241c2535459ade25e828bfc5e722fd498635b92609cab236c72a52018be24802862c46b21893a1e46c8e86a6a30b8c9a854178f2a60aa372c7230dc94ebe3ca93ae8fc3237c3f0541391e659221d7c531075d05160a29602a81b1cbcade53d7a28e56aa738c8d91ce14bce33192f2a60f2354983523991c648e2950c79f2541360e46b8d8286c30f1c1b0485191b621429eac8cd2c994b7e46f92de9bfb23846fe53d18f3259027fbc8d31fed4e562d397d4a7132384b3b5293919e4a4a9c2c14f2c3d4d9639696ac992f17d464b535380165632992c8df1a214c862b995888c4b23d43125317920e5232984c8e1292922f62f988bca5e3233ca3c52d5801652ca962c2d529b14aa646e94a89ca717b472950a183fa4282784c8c91e11183e30794bca5470d74b5d528380465a6a788c8d91e2149f62f3978aa41723fcc1751f18ece4d928ecc9052d0d0fee1fd936ca3470b74a7e51438ac651d26e1c72f1b85439e2b985faa1671c8ca3b50938e52521a82dc5eb29bd3c5e0fe90989dd30f749c44e378cfa4f426c4c5332c9513ae16e9520899b13ac26648258e462092667c92b2c8932e609e97bc990b24ac77445d38ba64bc24cfc41525a915c613a857083cb30644c08bf103ca2582414c5410de516d640c90b2849f203c0f683cf2a710906353822f82b21bd20f2c84503ca1dc2115d1f12fd9080e0bb8203120216d4667824112aa254c127857b04560b1c7d388292c6a178c30488e9133e4c243268c21124e248c1178c851b122d1c5a18ad5168a2d3c0068161086e152416f8cb89b132edc637800d038a0b7c1864cb9a81a335a642cccf16a9267e2bd890105b64f0cc0191d8905315ec30285db11da50a498c84fb07561312115c1770406333c1208953049e15ec4aa8901045658d414385e30c122d3c9418b5516a22d1c5a68b4315aa2c3c5a288410e2215240b08065086e49b466b87f10c9a190465389292cfe4a8a337d05d28f908be2bd89010e624db4270954528121a0c8d1422b8af6254c4aa89010c0a176c2ec88ed285211cc27d84d90cde0eac840950f01ae0e048d9822f045619146108927124659e413b800d0fc6013ca04466f8e4a20648a19409009e0ca40c982e4849f2d44667820304824a0c1278b5502ee24041438b47169a2d245a29533169d0f6e5a794350cdd0a1e39288190eba597c3af424f82ee093c4148203049e4a0c2da95c912aa333cadc8b55050e2d445a68b492c1e2d0c56a8b2910821a9478b94a8850f05dc1018241058e16d4480835f05b64bac1ed9803194e1904b2884d923960c3a127d2830b6a080c1208955199e57244808177050e1c9440c875d0ebe11340d196d1105e093c30d8b5515863bd43f688390a62471c261800f281e2d345a48b4315e62ca435282b12952) (q (ReplayFast.packedGroup 6 0x579e3b180cf0ebd49be3cd926e9a574094a0795b88ddf19341f383ed07061bbc6958928abbb0e147f451ff91e21a9433085e5244647fc55c8ab3157a28e45228c8714c6432c85d8d2304823aa2aecd5c51fd1575e46b8bdd15da0e243309255116a2452819c389206521fe3f88a5f13fe19343778929070621faae2c3b305520fb2adec5492b79570e59f940f170152a635294a8ab7b4b744444fad97ba57aca54446991be11a4ae14f1588ce3eb24bdcdef13523ba478a809112c225ec065446b8f7611aaad5c2d11331564e5c4902516e2342c6d792dd02b21a9c37c558d86a6058437c888107de0fb41c283872b130eecb67556d8cce199496e5159a2b24b02aa9c5470cca1bcc70f92c0aa77024c4b355358cc654ce0ae86f4a05b297c54a88890552425435586a917e240b496e5095958e2a5452f90950df1537e0ac86f8a327201c7f4509592720f8c4444d258bca22f48c99074887721045178807100a0ac41a887950e2229b44e68def2cc24254527885103b6102421d8a0b142226344b0802107760b541c38cd0945f28bc692541f907615245fb879b1c554df66f49118a16f28e44d489df216d4dce30d93118f8e57a2953c4e10fdd4a7e29c863ca53b23c416883b7068a4a7a94dc73126f949163e1962ca42b57d45ca8bbf214a2f745a08fbf0cc20b44a214dcd9b9a2e6a542d76d167d1afe5428b94847f080c35f95c90d821a645a48b51161e583c5a38b59242a254c5ab8ccf12ae2d544208931158e291493e8b45047e0d7c727423f8d322d245a18b55108224c45638a4524fa2d143de861713d6233c594823f0e4a49dc56a83770e064cc4922801911722bcc0f0834b244949166f78999059e5344579879d1bf9485610186bf23db254c5a8912196ae255c44d4f478f7e4702727c61719d139363308c8d195e4dcc9494c4583924474292c23b046e0a3c103446b8e4a448200bc1e7002e2d441018699161e0dc44aa894f12b22d245a38b4d16aa2d5cbe58f4716b21794726889b1c9e501c3de95e6802f2d4400b88b711561c3c45882030d32079c388871916922c3c5a38b4d169e2d4c2f2846b16aa14945ac88411cae24c45a287bd058e2d5cbe593748a4b2d545a182030d32311494d8b2888d7241c92287bb06be39f42929772802f2d44101869903ce2d24587960f168e2d3446f801708d62d546228fa916b23b4c42093ab196e075c04390bb148e291461e8ac71de61dc449883f1169e1e4c163967c988b2d341af8b470bca080c34c89050d9e1b4401a83cf2a6a440c65b930d010e16fc4a48a4316ae5f2c65788cf23da5c72235c35f16922d1c5a685e52c1e25445ab97cb119e252c7d48b591f463b4c65b80872176290c6468caf14925fc41c18c38802f2d245a38b4d0bca237c5a1960f04061a64594924516aa005c5ac8841076e24e45638a451bde42ec6ec972f0b7a2b542358469242a3114579879d0ee1005e9228b5516522d0cb078b4904061a6436786d1006a09e400b8af3253a2d3c94dd29b12925f2a94dcb4d168e179494d529d92922d1c4698b49169a179446f960f16ae5f2c7528a6d14722914728981320ea16f40d380392e71005e5a18b4d16aa2d245a385e52c1e005c4a497cb2537393471f940715a9005e5aa8b49168e179446f8b4f11a6507c5a28cc11292186c5ab801715a949165948b49168e2d3446f8b432c1e080c34c887d12a22d5cbe5894b16b23e8c7d883b728d6347c5a787bb2ce947be5638a45217547b68b593c29c7732346578a491c7630e2862c7c706d223b44a180350c3607c419f833905c602ca7d5ce1f1bf532760b090e294eb1e547778a751bf914968a392ea88230d9cab641e784061a640f386bf2b92104445888b916a21c4438d871d12b6254c5ab8b59168e2d0c4ab8b55108224c45638ac513be32bc268c3891eca4e1c733916309f206d2208cb510406079c35f95c90d7a1b0434c8b492c1e00d44ad8b59168e187c4a98b4304f2235c5ab8ccf0a4a2d1423385e724fa49148628a43148a0b4c16a8c8d158e4e0c49a8f11077625b45f88a2b12c6134421484108a4b2d0c5ab8389199e235c173861712ae2d5429288410f7a24c45638ac5133232bcba694132f022d4c6748ad50e4a0d0ca7e49958f364c921edcb651b062b8a0f3c20307b62d4445c88ab11621a64388899503ce25545a48b47169a2d64be5900512622104425c95916a920be45b88b117ba2f6472b8b8083cf265438c8711117222dc45588b10d320b9c5a38b49169a2d0c5ac8b4f16a617944258b551082079c72b8931168a40143de940f105e5f2a425c9510f76212cae28b56932b253c4a4894b0e3222ac5a48b53193a2d5a1edcb5104060f6c5a4894f2b92256434c8b47132a0df44aa8f4796aa2d342f28b572f964a9c44d499596b22b544aa8b4d0ac2235cbe58ccf132939e65a98b4d1fa22d5cbe587f521c624426f3cceb122126562f28d8b23de28d45948c871a3226541b28ce320ea0b3c94e4d279bb62bb24e7caed1bb22d021edcd2704061a641738de71e8e2d245ab960f16aa2d1c5a68b43120217944e789d716b2079c18b836b07b647b48a38287168a59f472b43db96b22d345aa8b4716ae2d2434c861f169e0f6ca0f8795242a4a6a0f3c8411aaa2ca41db834525522b1c4f58a4524c60c7418f85bd03d2) (ReplayFast.packedGroup 6 0x15048839535135237bc4f589df2e9a2c3c5a98b29303e37fcac6907d0e320edc920808904ae07928abc7250b6a59040d190fd0706455a88dd6e52235455eba68ac713be2c3c8bc82f0a2375d8c49c4da58f8e12ae1bf9252845b08b44ae42b796ba2b6c1a68b2e84fb1efc1ba8c44845b08b40ca82030d320adc1048b4d16aa58cc5ac8b472f7e2b2c5318ac91cc65ca45a88ad50be654d42118b450f3615243fb926f1ce2593412d827d02c22592211d68716d10ade5a68901056e080c10481950d322d645a38b4f16aa58cc5a8943508462d0a15bc7bf050d08b61018fcb04120654b198699002e18241bf9253155e1e4c116911b1f5a5ca456382b714da2d1c2558c9b976a2eec5bb934b177112aeb948eb32cde2d54b198422845b1e4c05d8901041258cc2bd84ab1f4e326c5e88b95177e2f6c5c18bc90e22234c1168a5f14da287c7038e5f08ba17746b596ee845b15242f88dfb0df219340a98da5180a249403a822c9b4b033ca6a4c9b969a2d0c5a88b4716aa1e4c211c841168a2d3c59485f1086e152438892a9212a49b45658a1f100a201c5318423094112aeb198b59169a2d0c5a38b5108222d52211d1570df110464208b45161e2d3c3888da4832b25741018699002e15ec48084110846326c302981904f23e14b5d82db06be4fac25594090e9a5f940ca9526ad772d645a696bb068633a484f56bb96862d545a397292cfa2d4446c975515922b2c5668e6314c625dca15caf315aa1e741588dd729fe05842f9953511124ed49b7c3bb1fd13e16302857b014e0dac929873d095e177264dc4230822005c10186cd0d921a647c286090b9a326c53eca7d18e53e16211801f0822080c34c80170e7a326c1af84ab0f9223b2255c35f095623b264dd6ad19362f445ca8b6f177e2f6c5858aed17062c9c8f8801102c217cc0329271153a26bc1a880cc99372d0c5a68b552e525ab4b3e8b5111b25d545648e6310ff2d149388af28e7b4a8c053836b0e9a5832211c017084618149df442386d2104400b82030d9a1b2434c84230c12173400e887f0f261efc39e8c3f993629f666c8cb690ff00d40f8941b067d108e1b484112cfa240400b82030d9a1a642bd9819155e23b40f88eb322361e4cb9482b711b25d545638def0ede11742ee80ad014e1cf4c0182db2d8e232c0dd8735289e108c324473d803a446cb3e9729056e2364baa8acb14c63acc75d8b4f16aa30fc9b79687171e2ee42f88b7c88232d64b628b4d11ce2d0c5a380170822181410186cd120260649df873d0af61b24b5e93c316aa5b141a18b4f00361a645a888d910821e54b5f87f115aa05842f98f850012507422e942b14fa37bc531909510fe1bd27c2cf852d765022b62c0170af6104430293bf1202080c36496bd27862d3c3a68f8528120b8400684e1094e1fc45ac8b5516862d44b5fc841161e28bc579473d8c0a15ec053836b0bba1cf43a6847303ee0032b5ec9010e4a2064a0491192d77129c17096cca77f0da48fa441184061a6400b96bb08221f24953836b24a54a9e5a78b55169a2d0c5a28af326a22b52208c901002e080c36686c906d210442b2c5cd0aca1cf619e833f118e0b8417183d9052e0a7c953800c88230da400b96bb1202080c36486990af6606447681f108221cf47d382db19364a6cb4f473d9d762d3c5ac8b5516862d1c5a6879316a2236439e87930af621043888931158e29b46f78e070ede11746b585dd1f060ccc9df473d91622d445a28b0f15aa21042f8835302c2019439e4411814e10442ee8297053e4ce420f87eead77240410186c90af645ac3928819050e502425394ab05c218ac3b18c232d6309c487e56ada5322f3458187a716f55a6e5ad934716d15a565b18bbb177a2ee4a098b1aad1346cca24c64b28921912abacbd5164a2db45ec957516115826b0485e0856f3acc15b56879772605c81786f8a237446c5ca4c3f96ba30fc5b556819772605c81786faacff130420c941cacf32ee45e98b7d15ce4d445825677868a0d2c57756759d0a2f2ab37cb6b187e2d92ad8d5b1164536561a28d94acd32cdc59d87f31679446e7598bd117922efc5ed8b8322362f5ab2ec1c70ec9593637c8cdb1e21592e5868b2b166a22f45694fad9f5a5a447d68f112e91592673189ecac831a0c6108cb12c7f071c3af563b8af617642ed841b2366192aa1dd633121623c4712943aac6b0a4c11c4d43814e350a683c50b08b51cf621b854924da335c40288070cc640b451c89df1a0e1cf29c7ccd90679369621b85f10a9249b44028807205a29b451c8a1f18d212840d48013271e36926facdf5126558b68a08914ac5726f46c5439585a2158493b8a43149627744d78394ac530df48a35627839257c2502c3b711e23cfc6918bf12c8e306455f815f071a281292bca391332163416c82d724ad587e2f28b6517922cdc5e395c12c022b8a9b4cb69302e4da2af7cbc116ca2c045e38bc30f3a0ac4479883b1df938565ec8bd311e63852637cbb718de2eea8e4cbc1178a2f24580879d2bdd3eb6b9489389c5324c44788e289bc315846f04e2996da3eb459f46bf8d7e2e32659c58109c238a48e4978519665082b08c025004620cab01d41f16b558062b086611c7d57f601181cb18b138ee4678e3aabef1efc1ba94d0abd31c941af9119253625743dd911d0019))))) (q (q (q (ReplayFast.packedGroup 6 0x5ca449955998ec209cc3ae558d96822a1459c552785a20d14b16551b97462f3c5c08aeb1612474c59f546186fe2aba00bc01719661b2c10153fdacb257bc5e24cb381062564659963112aa020a659c083002e32cc4ac82030d921a644aa93fc9967020c4ac808312aa5aa400b82030d921a64041895519662564b1893fd8c0a3d8cb1487bd06ca0decb198b5516a22d6400d8841199e5f045798b291b1e2b1c0f0879d08ba60c29f5cb1f164e2c94a308b1ca44f0024027978c9967020c4ac808304061a644aa8cb32c662d645a38b5716aa333c5a697c10cc25b245a24cb38106255400b82030d9a1b241b2922712b2241c01a83c510e6440c006929b0e621384659929f2dd600940118836a44f020c1b28907002e080c36686c90af61c94465911905c2489ca558035001a0f142708d6b0bae4faa913d227120e005c2bd872511960b84041916b06ca080c47690370b9a5b9cc0c83c527d70cfc14a92a3853a1fba913c01701060d941018aaf0b9a489cc0c51f59bde37f2711ce231d4145e628688329f232c9459f82d1164a2cfc5758ed7869237fa62ec60523e93046b2996208ed7321c7d88b588acb029c1b5938f2069065615e81f10471020e10186990106005c2bd819512a2159460892a30f763e442088b512cfa4fac1a18b4718ba181476b80870bba11745ac8fb1158e2b2c6f78a63169a2d4c3b589f922f22cac0f08af498bb006c3dd8c5ca7d7006c3dd8f6318b94a8e95187c3003e2d645a28b4d27fa07949f553fd8c120ddc6678fb11596298c5638a3916ae2d345a386610be22d3cb81843702a656642c752a388222d645a387ff25454fae5a392a3999e3ec45658a63168645e65ab8b4d22af198456a81612e053e46483857b0f761c94409977311961d7c30282fb19d130462b28083032a254400b82030d9a1b2434c857b0f8a322c39e83750bc6181400e8c4516b2333c7d88c111f0b2b1479bccaf187f5c845ab4c11968e00746228ccf1f622d145638a6d120e3e9c29281a318222d4461f8b63166a2ed43889178987f3ec45658a63158a32bc7c84c11979e2f1c38891568acb020c0ca8951002e080c36686c90d320d7c2b28c112cfa30fc7598f3727d6068c53e85cd11da1e4c3e18f8516a259c446c97dc9f0b2b1c5628a6d195e5c84b888b449e6f18249514c3f85b60d7c3dd911d11da17349914c11802e020c10186c90d9a159416d89510af6241caf493c28acb1f1464585cd187d065600b82030d32020c2b28951032a1cf45ab8b591f462c3c5a18af3165248347d8473d8f8a12aa0cad63316b22d5c66781951f622b1465797c92fdd159610186990106005ca8d856518223cdc5ab873d2e423e145ac93fd161d3cde3e28f36982325440414565802e080c04189510aca2d5c39e8f851821159648386cd0d921f141b4856511d9546e00b80830f76254479b8b570e7a503c608473d96ae005c00f873d182150ae0f28b4c8e7b182439e4f3789563cda9fecab9156628e464394311e222e3c5dc8ae721622da29cfcbcf164a2db458493fd167d4c7e5bc8b7b306e2bdc9cf8b2ca12f2cac5ad8ad715ea2d9458882d1212d49b63308cf2a4832e4c5758d33164a2f1c5848b811176325a787c00d01623c3a8bcc8f11a462b1c5628acb14da32bc5318f91176a2ddc8abc79718d13e4633094bb0de61fc429d951b006933ceb0b922294ab2fbc3a3422d8af617642ed963b08ee5a220f2c1e516e217cc56c41e58be217dc56d419597122d8c5de8b3515c22c6c1db82d12291020e5ac81e5032a08b45ac81e501060654b19801704061b34364869922362b245658acd1cc6298c4bb8b5516a229547b1834319e522062f981610df222041f64d8f89861304281855899e721045a38035169a2d0c13c942a94ab0654b1982030d32446c56381e52d5a005c0418ac91cc629546f78b51108233cca5598250fe2572ca384cf3ad5a2574163947098df1fc4c124c3782c22b3a52acb5516862d341c08b511ec64a64420887e81072d640f28195010608b2253cb4315e62d3c9cf8b28845b2d0c5a78b5115e63e44594408384061a640ca963322362b1c6f7808303ca005c3de940716aa25741168b5316a22bcc9c48b28845b1b2439288190b6a50242538193039a18acb58408396b202ec0f2819504061a6400b80830f9208b4208c37724a508b6637963322362b1c5a28a6d2d5a2d545a18b47169e3aec21b8b5108225b0452a4083832a58cc0f282030d32446c5638b451592398c6f796ad003e3f2c00b860907aa1b342bd808306ee2574476890129561b6c6798c3716aa1a4cb9491170a92220c44487f1054624a4b2d83a50746143c0bc973b01d25aac0734083832a58cc0f282030d32446c5638b451596298c6f796ad003e005c3648b55169a2d1c6fd9471010619845ab40838c12240404188e7050d020e48085490af637ec2f8864d0df2054c07480e72eae028498180832812009409082e521fa363a0f2c1952c66080c34c80170af608b430287c7198236945aa8b5922362b1c4d489eb1bde07945a79157068623b20f2c195002e08b43028cc11b4a2d643e382030d323d8c1a181e512b9455eba68b4716a2293c22e85dd010e592c83ed7c7063d07965a6963322362b344bb8acb14c62b1c5aa91572cfa2d1c5a8876b263e2b545a181610df2) (ReplayFast.packedGroup 6 0x184e30a8575265a01e41bb86130c2a0ddc5f080cf11d9374630a95b50aea2ce459e8b2d16621e6c2a484670bd63744c2c872528c2232c7b882cf265a16a42d58b0d084e016446890e4b0b32cb434c85751ec22cdc4668803292747e43268debaeae16aa6e8cb3d079a507c59d456b929e2d0c4a68b4d129a252c3658b550aea24144a789490d3224fc2b58dd10e4a3dc489394929ba32d0c5ab95b50aea2d54a1c8b4d30ba18445a48b5116522b545a785ed069a058438888cd0f2a37acba68b0f0712554cc2c985317fe193445985ab1bb201646e85859919a2ae455f9357309229b4522897700c2016c6cb81a90e7e44f46064deb812218447d38cc115e607846f5986512221934c2c5865957232bc52285b91fc561765a6949396922d445948b4530ba2b524bdc64d1bf115ae36786cb0d32252c4a6856b29261efcc31897aac072dac5b487f52c05618e2ba8611224e113c7b4867b26ba611e2ac84ba92f7252cc23456b929e25344a4894b0d321b2c367986330be611c24786110f8e23b41a18b4330be0824b3196591fa22d345ab8eb32b6a2d545a8974d16922ca45a98ad5161e2d3c2f6883b02c20e2492594130f2a15ac02d897b1571618ec31949330c2007413e54938036524c2ba86110f7a449c994867b0ab1618ec2f949330c31844660585facb22d0c7598b5516a62d445a7883b165229d4579585d8bda058423385491fc638e437c5849ae9a2ae44ef9849161d616e5ab8b4330a64d5eba68ab913be4d5c5874c078e22301ac2cc5a90b563ddcb5156af9b025abac2bcb51169e1c44c2acb4916522bcc5a2984f15a9614e9608b0eb0a345743a887eeac072dacb018b68998b0c7c662955ab09f48dc45d91d2b09b2d9c56b8b5f16b62bd491b8b2ab0973f44abc48eb889240dc475956eb0930e2417858478d321b2ca4958458aea5ebc91f4e619cc22c7ac1ec8d11df6301c809928115ed580e5b38b632c062d7ab16c8d12c594c2641680ce9e2b17b43ce8f14941b2834441523788ce237c0f0834f012248dc984530590d24c12bdbc90710ce5edac1dc4852ddd60de62b9037039a009c22955578c06555ac1ac1f506d250647785239961e2d1c5a18b2924722b52abccb4316aa2bcc5a98b572af22c3ac17cb4516aa1e9c579582bad8a106cb7755298f6e07d41b4948b001a4c343c68c4d08363bc419f88c3305650a26c8c1e71b22033a842d5291ed91f3e5b48b65210a1c4c3e7582d96922d1cb078b2924ee2b52b25d64b16b960ae37f88ecb0531fc43ae9658ae8b21a43f756958c96190408c84da9fb32db45848b81177a4d445754f39801600d424288711fb10f6eb2c95bb07b6599cba28c3515765304b4a43db9e722ae453689df2e8a0f6c58e5745a6965d1457b81af1625609e3f9934b141a3a7ac11c3771bc5604e438800d08ea3e62c05d6b702f135d63898d74b00f3be474f580397125ea45c8563796b62bdcb1b8ad8b00321bc23f8788860f175c2e58057060e23b206bc723118a11ec302967f0bba23b406b801aacdf2b8456c966f15cd5fe64f58d94afd735cc01a57a797b22e8c5c08bbd1b8e28dc6fc4e2591e23894498445b8a12116abc5d7a72f155f865b683b7167d5f7e29985370f115f565ed8bc90f422e0a6c8c50b1b215f4636f955f2ddd5f1e149828f0f150a6614a82990f155f165d28b27168239645765575aaea2f1ab86d70d17215ef62418c52ae8329b43a382eb1331349e5ca8d2717490f6e5c5974107b55d169ac9744a10f421c5e457ad89461c32bd3cb93177a17945d156f796ca5bdc5da52159dda5bcc5938bd717921c4c90a57a386fa378abd0c713107a1f3abcbc5310a5a370aafcd6ef19b231343c5429f853e21e23e7c8f70f9e57e4742578f85361e42bc6cb8517122d746948b2eaf173bb4af58bbd17462db459f93930b795bc605a817d02a12f0e5dc8bd32de22f0abc3c479297d2fd623f8bf4af070dec0f982bb04655df65b98b7716fe4de45be57739b162c5abb6d80d30095d1e77496faac3f2e2cb0f8bb4ae8b422c5be5741963a0b4459b573b972a2e0c5938b0b15da325c5e45739916e4cf2b91c78d0f120a7443c57118f6e07cc3c6570d907a2e3a85cd0b9177d5bee1db8df4ac772da47c9963aa12f425c5b156f79dda2e6c5e48d1d166d3ed65ae8b5f16c62dbc5888b2b15ae1a947da4d1d8d4a3472b37c83d1ae952a65b28b690e2659ba68ecd1d29515bc672f8b7caddf1e349a08788adb31214628800cad9f11d42218d6aad8f1c8c24290f318ad5b16298852d0f115afe3c585350f1943ce763878c9943190c75a84fd1941246e1c4891a9d272a5455c8dd71c862c1248dd6591d66246c74993fc84073ba487941e7802e079c35d8202ad7b2f34b588bd2ad772da4b548b04ad631c643e856a98f3a375ab50c4d50a1d5a265e88bdb16de2d045938b0b07120ac40f08ab6a73f2f3c5ee8bd916da2cfc592939f161246dcb3b82d113da1e740f08c3d0ee222c46fa56878f3a4a02b38cbcf178e2f645b68b25145e2c227fec2d11ff9592e5af8b2b15ae158493b5481963e52045e5563bb00e2f0ab18c8f1126a34b479553c591e24f12b10c3311d1508fe005903683cf005c0f3895b047d585e00e823a983b566460e875cabdf5a8459855e991e234ba6e6cdcd1739270e16889c2ab97)) (q (ReplayFast.packedGroup 6 0x398c4bb9369033e1c3c88c800ca50f0e242ba8aaf11da5ab4a55920f06a6402e1a88ace9c13253c4a6894b2c0639841c488d1120a15d406980fb188e25247e88aa7003a05dc80585e311d24a1c889915b004e566446387272646003495b94290c8a4fe4263864d128e5c741d88abd157e298c4bb96811c122eec7af8ae89c131fd47045287920a253c4a6894b01a603ec55389491fa2402c2f185750b4219042638b551cc2580ca4b8e08a2b7444c0e3823b04de1d92889c57522b538265fe8abb195e2a1c8898e091795444e7dd8b50a01705dcb018e61071223442ba8c47062e23b41a183692d5a402c88c870f241e109c9ca85ab0c9a5c7455c8abb157e287c731897726d2067e88987f52d5a067c5db8b7b0a92499a889d6ad17762e845bf95d315d22c1c2f59112833f0e240cf883b15fe60f457d520f91a216a42d6864d00b25c74b168ab9115e46fe6f796fca01715d4ab78f5b88920032623c2e1188d2a9e06985750c2a0dac47694ab0b5216b403681770d9e1b444a1862b091600d4805973e81f7252c06989490aea20b407d861506d623b43e480cf0b5216b40368aa702ed1f863f08ba117323b445b94aa78d9e1b444a1862b091600d440781f1001a0ce4463842481f7034c4a7894d1292252cb0184191cc22a9c1b48de92cb23f445fe8caf02ee23b42f180fb098e3d6c5e68bb7173a2dec5e08ae50f4205846c04f5b97fa2aec5438caf16aa3eec704cbb9173e2df4c0b879b1b0103ee4a58575120a1904325867f1c163d6c90780fa9bd31b3c3688943006a07c419f833905c63e7a553c3892cb23f3c6f49481149a2ff45738b05116a0d4c5534de9ad5a2ae455d91bf1cc62c1c57f8af716063b44582441981a615d448282db06be232c6f48e090336003494381f1083244a46158e16a50f080414e928726463e7c4a34e0986be0b6c6398e0906714ff659e8bd3164623cc9f7c3892a4d4a162099734a4cf2f34b568e9f1605450630a9460833f23cc0cf5077a2824b027e7d6632cce4ff26f5c1790236047c2d54d818a9229745498d8d0df21bec6d786a72ad9301e71c8fe28ad72cd45968b0d166e2bc42a48803237e2a5474f40d392962524482856b02ee301c30a861311da0dfc5ab8d8118c660e406994dd089e470a6c0c94f1686301c2b581770c2a23b41bf894b1292184c4a68b0f16ae56d48e18deb2d5a24145a6838916922d445aa8b29168a2bcc23382b103c22adc1d8894710724a12603c56b02ee252c4a4894d129e15d44828c070bfa318cc1c91b3285208b4322864d1e2636045ab4f138e4a3da26c0cb43169a17f4476834318c6021c6c098612cc63a9455c935714da01642d6842716a22d54a1c942f169d3a96a1c98529b0313ec476834300360e048408f09084e232c38787df128e0ec45aa8d81115222d45a88b29169e2bcc18f89eb1d4936066c08b0317823a763d1933c9b032d3c3ca933c980f25245ab894f1686301c6f5894d1b022d326f5c6110ad605dc4a5894d129e15d44829127089e618c7b4867b0b5a00c4b278725260658949fc89469b0325344a58b550ad605dc603861111da0d0c4a4890528723604c3096631ba2009c6f583b1128e39ccb1a928d091a15646c784bb001e109c5a48b5116522b545a785ed012205843888e9d2b9a032a739cdd1004e15d4bf394f1284e5da4ab74debab6a5d346f54dd18aea4e44a7096d69b0318442b58177129625244a6894f0aea241400d985f27de13ec320867b0ab2593c9464c07929e2d0c4a68b4d003a15ac0bb894b129e15d44828c071b02374478989471ce65f9c39288cb24ce192c9c887d72c7d39ce2b58905129e05dc00e8c071ba23c4c4a38d81129625244a68e73251a50ca739c01d02ee15d47e88e610712080c73980330a621904a13864d29c2001c73381c7040e2aec55f82351cc625dc1518d9d1f9d39ce0bb857521ca4d0443b8e7311d20a4cb12823520ee16aa789c5752c9e3c4c0a39391038e5abc392881d0ebd5abe0a396e128921c9cacc4f13ac9e15d41e98cd912f60a444748235038e4e44a7096b29ba336042b58177129e15d44828f9316a22c3c6e883810e4a23b44658f1310da21ac01a92670c8a4e442d09598a4cf1c9407a80f923c2499c1724f139296253c482894707623c4a6c0c01d129e15d4482827d0db637443928d81251a122cb574d818e4a3dfc2ba86db2c9e122c6c0800c9ba32d445a9871930a9301e4a58b55003a15ac4a789052872615c6e8894710722d245a88b45169e1e6c60356358012002c1728fa0a92724144a3817721ca4a34298864b1c16509a872c035268258d26e8d4392b6a05dc2ba83b11ba243940a386450c9a614ca0dcabf12ee2c3c1c48f5f15a94396ba683b112f60d0c6f5cb4916522b54587809102c233126e8c1770aea0dd44bd802f028e54e49c8918f040d25eeb2783d319b2506a2b5c94b129225344a789050d961b3c368893f0ad62d5c4bd8b42856b15d46f54245848a0ad4150497b8c2618545a6897b2622470c3de986292f7184c30a857512f6374439288cb1ee216ac036807705ca4784baf4dd18c261854ada86990aea3d84b318b4916a22d545a2943908ce524a5f0c06d0b5925ee309974d0c2a1a642ba8fd11cc223441c48dd116aa0d145a987f52826492c55e805914c616ac5a4897b1689) (ReplayFast.packedGroup 6 0x598c7c98b4f1fb259e49ab9413161d23ce48288eb85ca00343f1c72d11951f7e3db9259127e00d40f9948b0f1e1cb46c44359929a03ec069894f0aea18541ac92591f021b4400f91e526611f6e168838920ed0d664a680fb01a61d9c4a78575120a1854309916924b223b471b85a90b5a596400f96630c9a01641ac97b1128e20e4aba87db27fa2daa3edc7db20a62d6c5b48b1115ea1c4c47992508fb7354c7498a6d0bf62a4c65792c12e490d666f5933081f7034c2ba89050ea603ec3958865223200342708269129653844a48f772dd103ee482857501a61d4c07d836b06d20d7c1ac8723223223ac006435981f6034c2ba890506b245743ed86cf2d321f7c33d87e191d20ad23efd33b185621c488247db920a4a14b9a872d11960c9c473878c86b30d7c1b4836b11d224142ba80d30ea6074471b85a90b5a55bc33d910105c601141ac86cf0da200d41e7974286b300244a78575120a5124019894b04a20b2c41696de81f724142ba80d30ea603ec00e83590e461eac7409119001a112481b8de922b50d66482857501a603ec3a9835922ba4e543ed85a12b4a190489191d9256e2394b4c96ef128640223edd16911da452c984435981a603ec00e83590fb61b3c36888e5128624fc01a81fd21b218ea3edc9050aea034c3a9894f2a0e23944a4894b105a1574165841922523dbc70b800c88330ea4314911286b3034c2ba890511da16b420c83590d9e1b447cf8a7d2add03ee069861527a603ea3a9c2e12bc518a6128968e833f067ca1345fb9aa657ec4418885297259946dd914515fd15760fa95388833034c2ba890511da3e042d683592ade0b6c70b95e300190d661719119008a1dec19e40fb929a034c4a785750c2a184c8b4925911da2524b319659105a033c2d485ad0c9a01b407d869916ae354cb8e8abd14c62d545a184bd16362c5c6fc8b1283e32bfc57d8df915ed03ee482950701f6251c1e89427006a067e3149797001903eea83886f0efe558c01a40d38aea24144a580d301f61b2c86685fd18c6067c2fd8f19268a547462391151e0e4eac739419f81f61b2c482983881f7034c4a58949129a253c2ba890501f61844a8581f1033e4f0cb31835906860dac473950f08321224601928d0c9a0ec45ab8b0f16860e24bbb8abf12ee0fa45a6848b82c22b52244d1c71b1d106606983592a1e239c1b5894d129603ec0f8950b120a15d40cf93c3222a0744308956f091213040048fc486b325244a6894b01a603ec0f889050aea542c0cf93c32cc64454308894f11da05dc3688943127e37ac1ac84190882033c00691190e1e1f6c15a864d16aa2d5c5878b43019e1fc41c492c115722afc53689771c0e2ed4b328ae3198e2c0220cc5ad2ade0b8c022833a86b30d6422084b7001a01b407443598aea16a42d68f7100da1cc400641f18c2233a43de844f2a1e5054c31419f81a603eca858611129625244a78575120a067c1b5835f03e2109c9ca85ab0c9a2d545ab8fd11d663f3c99e879516a1067e4a58949105a596406980fb2a1618444a788ed019e07c4309819f179e2f645ea883b2ce107c648280d326fa03ec3088575083255ba0cfd6590c2223b43c9950b0aea20b406785a90c9a39dcb9640fb92922d5c0cf890501a603ec39291190aea44540f8893f1f1600320f8c9050aea1c9446580d312e211246d3419f920a15d406980fb222a25244a5894d129e067c0f8836911d20d7cb5681d10752122c34c86cf0da224fc7b082b50c9a538433d8f7116aa231c398933b001a16b401a804506b21fc45a184bd16362c745688b1326a22bba25ed2c1169e13c4579448b9292034c1af9663120a15d488a836903a2252c4748343033e253c24497351f424db4167864d161e2d0c1c497771572277cb6082f0891324146e8894f0aea252406983a9129616b4ab791012232192c3ef87db0fc6251c13b83cf059507c607d819f120a15d406991151292252c4a6894f03e223b424486990d9e250c49f8de909164f0c25e915d0b423ddc324800d256e0b8c99144bd875207446b5800d05c64c8c19c8045247e1934a708b5519f61fc425e9853168512f655e8a63169a2d148288ad48913252c069857501f6067c0f888ed120a44544a687e10ea64f0c88980270046157425e84891ea200341719119264650a405487df006a22561e789468ea724144a580d30aea067c0f888ed0fc244543a982db112a2a9e7d0800c8fc315d4b9a85a126d91d4e4a780d3129615d40cf81f1003a093c4a689052226009c011855d097a12247a893452926369c122d131001907c63e48de902ed067e069894b120a18541b588ed0f9205dc36786d1128624fc7b08035056a07c412294e081f7034c4a4894f0aea241407d8c47033e0b6c1af8e7d0e4e003403996c3061e072c3a991290759067e482857501a603ec62389491fa22a9c4a5894d129e38240cf88e511d237a43f091191eb640da3f0c94b01a603ec5538e09120a253c4a689491fa2067c4748de92d5a250c2f186991cc223442ba8c472c061c3c463930326460ce495b804503ae6114326971d15722aec55e8def1cc6298cb4087e1179a2e84ae988df0ee51f863f08bb716f6414457247e190761f820cfd6031cc20e244688575188e0c5c943834306d25ab49078427272a11242d5864d2e3a2ae455d8abf143e))) (q (q (ReplayFast.packedGroup 6 0x33ee39196c51d5e1d74b088c1c9807251c4798c030e5a57e2601c94707a623cc14d84850f1d23ae01885fa8fc3251c3f083cf03ea00d4296878e8fc30f4c479856a8fbf1d54067478397b22f549938bc68c5f32bc2d0d72d16ad15ae438829583e61e2c14a878e86f310d460d43338e5a2fd401a432b96362c8c6d78b1285fb1cb4c00413d82da0de207dc5750cfa16ba069c0d301f604f43658e44827b03ec30880d30f6a25244a685752aee252c4a78905027a1cac4328f670f121e2c23a8479033200340248f7f009e16b42d584a90c9a3dc4ac283b119b205040708b57168607c65a6941b1d4904f606980fb1cf61ed44a78905066604f443788f329c60cac4a3413d866603ec06985750c2255dc3da8949129659644a68e7b0686253c48282fd084e11049ca94490b561934a70813d01f2014c01a88cb2a06520c3878b5503e261847e88b57169e3a7457941f1905a0ea4b318b572e1e5c740d19849168504f630885750f6a39ecabb965905fa4e542d594e10c9a1104a2481d11d5e20b41a181f1284e1cbcaf1819d0326066409e82dd0f1a0ea4b3184a904ee03841518b43169a2d5cb8e8abf12ee2c3c1c4848b07dd0cce07d80d30aea1844abb87b51292252cb2c894d1cf6253c48286cf0da224fc17e84410666003439795e303321e2a199c6110aea1ed473d95772cb20bf49ca85ab0c5e19342138deb06664464a858cff0e1e598cb2c856a866718442d5864d084e55dcb2c87b51cf60ccc38788c700ae3f34c1193112cc615ae5ab971d157229b45a796c10e8d0cce01a88cb2dde1e2c7bf804f095207cc96b838085fb0d0c30885750b5216b4326867b00b2156426293192a1e598cc2d41f1ae0e15d42d4867b001a156423a84ba81f7034c4a78575120a03ec4a686cb0bfa318ca868483090225244a581d10e5621947b3958525fa013c00683d706663364afc975f1bd602c4a4587ab11ce5c143f8801f2cc603a4326805916ae2d543c98b430ad659dc3ed8b0e83a350a42729449004a509207dc0d3129e15d448280fb03a21cac43282fd0d9e1b440f880352d3235c480798510fcd0bf6432872b120a561447983fb090a4b243c4940d0536491a0f8c1d101a615d47b388650e56241436786d11ee23ce42d7975700925b320e8c0fb01a6253c2ba890503a207c439187ab11960bf4224841911e65124b4c983b00a61e3401796d927b5106636786d130750bf62ba95990ec2538417d81930b5e012417241f1929607c40e880fb01a615d448288e705fa4a14b9a800900161cb446592d506ea0b9217ec1d103e2457406989050d9e1b44b4c87e10cf619f499d882d019e5bba0f8c94b03a203ec069894f0aea241420c8e370b5216b441694e103e2184c1bf806d075223acaf1819d032609dc1658033005e3ce20f8c575083216b40e880fb01a6253c48281f111e60bf4ab791010012512217ec57505fa01cc46595e32a5507c62ba84190b52193471b94e903a2034c4a786990d9e1b440f887b706ea55bc49f8009006a1214258c1f30f1d07c65aa96591aa607c220cc8e903a10d6659a87db163507460698575120a07441ac87230f564f4c22488cb0b425694029800d03325afcb4c878c86b30744069894b129a253c2ba890522ba0d6430a85a122461904367894b0fbe1a64953435991da252498441d181a6252c2ba890503a21c8c3d595990eba53844a485af10661404bab41d181a6252c4a680fb129e15d44828359003a074447984190f6e49642f184b1129200bcb2c8b552a7217ec41c878311962d5c601864d0b5e1914880830304760a8c5a78cfb1ad71e845a24cfb910a2a4cb178b5298075cb455d8abd1cc6298c6018b6316ca2d6c3d08db098072d345a2854911061bec3d0816115c517ee4828947028e512432584bd88363e6220cc94b03a2253c2ba841911da38dc2d4965916aa19345a18b572e5a2aec73180d31296354c482894f01f623cc4a68575169a12f45878f6f180617ec615c02f120a251c0a394490c96002c396841b248d300e4828f39006a509c006887129061cb420d978e8833252c6a981d106b2253407d894f0aea24142f184190b5e5d9402c8947129220e4b2c8b5516ae300c5b18b6516b62da42a48fb722f5300e7c98b4f16a63edc4d397148833034c4a581d1096200bc482894f01f623cc1ac894d0c9a19f42d18b4311ca2d5c5aa96591aa65cb45a68abb1cc61064b9888c727b61e2c2fdc8391106375c8a244199576398c55c8a6d105a596416584190bf6002c397883912e312143c444b1920a253c06980fb096223ce4378e828963241401a887129060a6c472878f2bf20a56396848483a3253c06983590d9e1b443ef8699129a15d46a981d11c6e16a4b2c864d16aa07c6479972d03e22af45b18b5f09622d6a0f8d72d169a2aec55e8e6314c607c41588daf1689074606983590d9e1b443ef8f390d3225340e891291ede3ee4615800d1292034c13c85e301f6253c48288e52cb21cb42ba96ef30561174324864d29c2094c14a8b6b16c62d7c5b68b2b16ca2d6c4718943919a47e214acb55052a23ce7ec8bc6852b5cb45a68abd14c61bd4379815902be3fa20e8c0d30d9e1b4479c869901f615d40e888f3001200d424280d310e203ec4a78575129223941d4882d0f1e0a54147827729c216bc02c8b4316aa) (ReplayFast.packedGroup 6 0x9744828629118a157c46485810b0600d400681fb2f2e370cb5f948b08ba2394473801f067a044c29c824d298a06840ea8f9500b2193481295bb168e164451d8a39186a288455c8bc32e5a2d145e3934b17b1044e321933f02260512314c0d3079635344a783d31282252c4a481e704ba2414a1083330fc2193432086292f2e4d123f0c949129659644a780d32b763f443f08b9317222e2c6858b71107e471e3d0904a8fc3034c4a4894b204a3f448e34629905a241432286412c4a00d400684d301ee00a43f097e5075218a23f0c0d303ce1edc3f04629859618a28e3d60f16aa2d3c5ab8e99168920fe81296592b763f445c48b8517262e3c5ae8b9117162dc4b8e8713107e1e8455d8abd195e4cf47318a631b0210d40af95929a9b034c0f383cb04ba24146a689469ddf3bbc57951b980ca58b20cfc0310af6067a3d4c7230f521e228bdcb6716f649c45814607814a181a8adcebb16a945165a68b5316aa2d3c6ba8b44a20f55c4ac250b38eba33ec6ad959922f2070cb425077831e081a79ccc3d1bf939be5c08d75178d23ae4c2898112ce23ac04a91a892f71cbc7b647e1920a251c1e8897b0ad61f848ec4d99a462516a641c1c91e920d6a601c2af0ff222125fcc1f52b0125ee0fa956691d726344b08095257d21c67528b528e171ee447588c51cde4c32367c16115b115ae39781ef2d7d0f6e5c48bf917690f2e12e80d3120a079ca418871052e252c4a483db0af60f2c39590772c721fbc3d588e5253e140441b85db0c8a008ca1243cb84ba0f6c2bd80d303ce44bc482802f10e2520c14d86cf1292252c1e783cb00660744a248c830bb6589422e88e50c1223a4afc801d118e1c8c397897b1eda49045aa97211572287c75d43db920a097401780d303ce21c4a41829b0d9e00cc2b583db20ee47ec964456b81a6079c438802f00662314986878b0f6a3ce21edc03301a6079c438825d120a520c14d802f0d9e0e544a4894b2cb20f3c0e8944907b61ed4afc878f0e1e11742b5469791c651122b5cfd12b762d1cb078b4916ae5f2c5948eeb218a510cb90974d1572608c5228d9915a90f6e0179625006621c4a41829b072a25244a583cf07963ce42b58c030d2e003400f88e700a61c2c7b68b55168e49041ed963a9ee71c8ca3d4ebb968e2d345a78e5f16893a965a2934b169d20a69a78b688da313ecabe46cf80121cb43c886cb8b02106ca1343958e4653ca12ec6cf0da2097401a42798f561c8cb77425d8d9609748ad8395218a09e21cac0d303ce2524482894b0e5621b436886cf0d9607f4882878b0f561ed447384851f6e547c27096731ee65e1431e96ea84f3456c12e80d303ce25244a7894b0e5621b413c86d10d9e1b2c34c89d7119e2d345aa8b4316925f2c7758ea508ba44dc5218a45191a32bc52f882907293a965aa900f2dde2d3ca1c87930f6a2d1421b945d1bf139e639587b726090e565a68b5516ae5f2c976929304821bcc27a8fe9072a202ca4a4e77903216d43ef876288332bccb60921684bb253c4a5825c872b19849768241131a0e2c4c0425d96aa1b2c36780d303ce106412e86970da21a641ca98232b722d1c5a68b43169e2b544698161129239e21cac697168e2d345878b4f072a1e8c57946978ad6354a12ec41904ba2d5220cc0d303ce21c436786cb120a1eac391900f08321e2c0fe81f303f2252481b930d2d3212a425288cb302611349e9804f00a601241c097af01c2047c34b425d96a6456c06981e70da21b3c3658ebb04ba42cc812425d81a6079c36586cf0da2456c75d914505ce1a648bd98231cee583c5a68b4316922d3c5798b29305a2b547c988d30e261fcc1588a43149629140b096011c7e29ac4bb8a5f07de441c331874104ba0e5a73bc6cb01a6079c8a298230f6a21c434c890519820dd475281f3226212b411b89490b060b7c0d196592b7639dc5a7874114d23464c1650c5969a17945a44ebb9d7645ec5a68b0f169e1c4c3f9839528821d0461a8abb2982275a1cacb490d324314594839526e62b528bdc56b168a2d0c5a68b4f15e61524c13515b81a62d1a859d8232b71106606981e710e21b4436786cb120a1eac39190b3201e1064b4c858130561d74acc8949119658448bc96eaa28b0d7c16d951e8ad71edc2b54deb8a92118c6d78deb0df142ce39190b30f5a07e4b77930d08ea566a898c7b90961342e6858b90a1b32edc5c48b7724fa2e6264dcc9b171143365c48dc7173141de01780332b0a1cacafc5009a9c218ac9414fd983ea538a7e7c1471e0f3c1c3254fbb82c245627dccbc5176a2b8c5809665198e2d926cecb4d15aa36745a14ce7978e339c5e74fb7920a44627b9c02500463dcc41b84e12efd1f063e095009f1701240064f7197aa2f647dd8bce9ea31eb439195989e0f14b420d94489dff05841a692b898b71504266d1b918b6133227ac4f509de1bca752c7b903e6604c397878a9d272f543898bc69d0711d42124e778e1e232a739cb3515a661045954e61968a2d3c96f8b489877155444e445f88ce024476f845f1dfe22dc45d856d10861dcc90383b51875385e2a4883b1105126622e84992c11382e16081c50475382600f80de83831ca40e0875e9c0f32c4014892904e21d7a6f5c15925b937a670592d130223ee20cfc6cb120a00cc24188f32a9e067a6e8c0f92891)) (q (ReplayFast.packedGroup 6 0x242c32b97cb1696034c6668b591692179c2f48b4515aa1ef460f4e8d919243426a6c389056249ac1f3420b871223441db922302622afc4ef89eb12ee0bc410592249a670e241ee88d105ce0be4bf78c5581a62d2a51ec3530712195c51e4c3791b60d4c1db8c33185727ac0984c1f92ae2d54476890b12b62d0c1c48ccf118e5e041bf8b2915e623741db920d05622adc49981d703c220e43c58b5094f7066446188c9118e5afc3c588690fae448c01a4905927e25040a848f39206034c3f7819d1fa6526c019802f29ed22562ec85dd0da61b54027800d006a21b47be486f90d62194243483f8e4a47843b181cb03863a34a4f470b92024e52343c67d0d0e18c65a5869f1699099613295448c5f1f7c98781e68c531c8c465447d899a3dc218fc0d30d92172cb91412f81a611f2096c12f025a0c7a23ec6c908f65c8a22ccb9508b22f221fdc7130fe6571c6e740d3929a034a1fbca6d26950f360908c1e8797072c3af42fd90da225212ec7af238107c656a89c3161d0746404923a833f0ac40ee910907d9044e391959a81a7034c482825d0796079c4a481132b0a219439583fb129e074480781f1220e50f40cf857b2b36176c3048b432e9a2d5c5a38b4d2d962c3a0f8c0d303ce11e417e419f929e2d0c0e880d303ce1eac0898865201e0974ac283fb033e1214395878b07960f340ff818f1ab612944768343084e24140cb87e70fe24f6c7b3855f076225240f8940716ae5f2c5a388cf2b72163451a8a3918122ae45a4891115aa2ca445a920683e3074406981e70f56044c432825d2b0a1cac3c583cb079a07fc0c78d5b084e24140cb87e723c24f6c7b395110c62157c4a783d30282479c0eb83b112925bcc1d4812700b207c4be58595168d0f3606981e7022621940e8900f04ba56141fd819f090a0f2c482894f07a61cac3d5878b03ae0ec44a4937303de00349c2930d1cba193429c8b49215a1f9c3f88b43168e15845ab974d03e25db44718ee9063a27a4657985283e328d4604862883a3241412e80d303ce044c432894f0e5656144a58949079607c48f3943d03a215ec32285db079a23943c541d181a60f2c12e81e7022656144828865129e25244a581f107a6479c1fd83b10e5607443da878b03ae0f34b1186452e0213644648583032e063c3f387f1106e008c13a97f516865f2c5ab83f71572614a1fbc9eb0c510f3629c929f215a3bd20f8c72b2b0a241488383d109be3d4cbc997b683a32524069825d03ce044c432894f2b0a0fec1d8872b12960f2c0cf943d07a612140a092c90f121edc47288e7248e4f6c00f80e7000e063c5a38ecd2e9a34cc84b8b4d0cc207c2089c90504ba034c0f3894b1292044c3d5872319f60f342bd88cb0c82192c0e8847c879b034c0f3894902261eac4a58cfb0e463f441e5862f079a253c695940f1f6e4bd4437870b03a20f442af88c9261a60d477381fb2f864eac326853922f22d543ae84272b6e0fdc5ae8b6d1d2e2da21fbd6f316ae5fb455c8abf147225dc6e9947d28b20e24bd443cd81a62524be580d303ce252412e894b02261eac31783cb033e1c2c0e88723261a157c4a7883f0fe260a43af84270346070c1e68b5d16be2d8c5b68b6916d6179474b43cdade63f445ab83cd2fda51fc1fb8ab8907f253c5a180d303ce2524482825d1296044c3d58fd1168e2d5c4678911157228e44ef88cf0e462d345a48b292526109c6ad90b303465004587470b8e461eac6a88c5504f118be089825d129618bc17ec0d303ce1c8c3d582fd2d7e067c62b8fb71d8d18be06981e702261eac1e5803503a216042c196c683a3034c0f3894902261eac67d872304ba2414320864b0a7245e407a8a7b0051067e06981e7120a253c47941139292034cbe580d303ce097408981d10af6067c42f89492cb244bc41c8fd1228a0752126ceef169d0746089894f1292034c0f3894b049a1ed431788391282074446288c9261a1c2cc1a81fb1dce4eac04380a32aea56e4b908ab91352607a385c94901a65f2c06989490226253c4a59659168607442c188c90abe18bc4a0883903ce09343da95bb04ba24145a3870b304656e45aa8b4d0fc23af4474931906ea2d5cb8e8ab915762af451c8e6314c6163421384c50a76221c37d82b1186d1c2e0698949129618bcba6870a8fc300c405a96f102a2009408f8eb483a318bc4a0824d1292252c08980d303ce0974482942128461f84018883f18560744a33944898571ed423a872d306a52fa41fcda72ad611d4a5f47e1929609740698905129218bc089803103ce1f84a2480f92362232c167870bacb22d347e8870b168d1f864a596591fa21cb44658b47059e2d34385cb4916522d3c5ab90070d2d18be06981e7049a1ed44a58113129e00c44a4825d120a251c0cf870b07620f44462855f119216042c1878b03ae3b1cbe58b43168e1ed4add862f304656e400d8ecd16ae23a4b8e8ab9147216342c8842700b21314189966b0ab118be31789e90c532ca477592ef161d17eeb8597f4849b252406997cb0fc10756add8b9317222e2c68591c716e1067e482894707a200c406981e7185617ea089c0d303ce0f2c4a78113033e00d2089cd4d1292034c0f383cb04ba24144a7894b12820f4c08987b51aa200d44628fd92842508cbc3411381a60f2c6a6894f07a625044a5894903ce) (q (ReplayFast.packedGroup 6 0x25244a885fd0ae60074056930f287a38dc3268ed9124e247c491918f038a5dc41ad88c72c66081c63185dd0d3214cc36b845d26721b743f2802f1d660944b3e827705462b540638bdb16de2efc5e48b8317ae05842a487f31551031eb9480c6840f02b49878ed90f6e17f43e3943d11ce249cbb888c7038a0d6c48f8573003a463c7c087bf0f26254c4aa894912a235ec017814d040e5434118845d051a3acc56a967d2c6619345ac97290d0e031e7d88ac7159637bc531876f179a2edc8288b7a815b1edc47387c70f7e4674a2e80c705b602b476c89272ee102b62fe8573129225543e388e70f6e467405680af17da176416d89531d5601eca3f91cb29035dc4014547f8a161114067800d0dba203c0198ed297db104c682800d00660f6440740c78f8e1edc8ce87bf28ba02b4063950d231a0094345807d1d55031e2b985fd0f7e1f1c8ae910f0f6e4674a2e80af084e239c3c9895312aa25244a886990dae1b7401980c70b561934345891f124611545f6967d28fe2f6c5df8bc917062f445768b2717ae414446a87f314be29b4a17547fa8fe2b445728ae315d22b9c46c88d507f551fe5a888d92fba2b2ca3eca6328cd51ee46a82f2a8cf2d345a2905116a9031e0568087003a016403e80250046115499d82c90016074c11881d7066a232c47f80c716a239c45a940c797b62dbc5df8b8315da2c9c2fb854906a60584063510fa29619f4480910ea33b17f42b9919d18c551762fe857328b2516e018814d1a0a5432a2cd4b5016216ac004868b08a950f62b985ad2ade01140048c632fae1772a14c09111c617b494a5427a602320472280450156452c36e8feb0a6e0884a9254239c3e37e25f0c6150af22f82a0dc3450fb5480e30a80e901ca16c408f9202a74320149d0445f91c237bc52289eb0bde117aa0ac0a72c190a0e5e8879d11a22d040f09633068e0b44488904b157227ac1418b4117a258cc0f093cca82704fc0bd540d9436346482d53f9917e002c0c79014a7d307d463c53db8b5a131446285730af2224497a91cea6fb113c30891270b62231402c876126af068c177534f835e1e8c40191bc80c335641558061183147162c38615238a355a282c505118a449a99fc6552a654c2679a8bb1177a193c5c952d783ca2ddc2fa8ae0a5ab2c745d48bb50ac6193c91e44af895e007a964c64f20e13dd61c48f74a54f01647b652a38e564a7e3db9834a51b03549d58d7f1ed9263e5ac8b4916522d34587898f15a94a1eb6284e4a50b42b49515075829a1b62237c96d1432158483a85bd1d520004237526b8a121a42928c239046e0afc0e9524788ea110c25f4cfd805232c467e523b918e232421246d98db2034c36f5235a52a2e1a8e3d227238e1642913c5630ac22e5a90bc61b1981483e0f982bb047147ee10b878ca3b32ae451c95a0a38f3cd43278bb09b9b3194ac380288ffb37345d2456f918622fc77881f528310ba6535935903521ff465787131d462934b1e82e9072229244c2856f0cd91eb639187ad0eb945160e191078aee15e400650f180f60d7c67f96c3061e1d6409285b0a1670dc47f2507399de184422788c51f013f468a0801f1f6f01ec1bb861529b603a27cac209003e3e545c18b950dc20f747db889f114e3f4448080830e461eac3af81c303964c3461088cb05fe24a27e8c6e10f4e15247e88a5f14c228e450f8e630b1e41bc24d927100b22bb422e883906ee403c2758bd108ce47c45d288ff0e4a18245f587e501d217742ec852f027e1b727e8c5490dc237ec37d8ff102a6058457683771c3618245a080e901ce4f4c1a58059010e2f442c781e124693ede3708b9517062c2c3d3801f0a923e547e88dfb0df61a640b08aed06ee3edc7318a2124e2126c41c845d201e2f440f391f11fe223fc39286090fca1764b7394fb17d53f662b18bb29fa31e9c2a48b950dc20f7452f8a611472287c731858d093649c42b1845d10722ecc80780829f6f298451d8b950b1e163437d8059214a054c9f44f9597062e542f88953177d3bbe59382d116de2bb45ca86e102c2495432791430be62f74b7a8c95147e32344a886a113ca25dc52e8bdb20e657146cb949888bf1e6c22f40c7818e43c437c4eb58dc216cc5d98ff10ca638fa1cac7230f565afc1ca4d2d964e5f1457689eb13fe3d7a43dc72511fe20641438d2d0a6a1df443d93392f0934b639287e50fce106c99c96e70f5e1d8c0c88ac32abe15fcacd45ff8bfe2fa260fcfb11a5a5fba0daceef16ae0b7c58785e3036a3ad45a485e70bd22d1456a87bd183e3df64a68b589d6b06d47778b571d6a0b7c58788d7009e0b8c2f188c9129a17742ed86c316b21a647be8b45244e17d43d58c1f15a93df64a68b5916ae255c23d895b16860e24a1d41b59dde2d5c75a82df161e235c1718b29009e012400385870e6e178c16788c9118e2d3486285f10be617742ed8b4515aa11ec34c87bd28c258a45a881e715e640dc5a188e11ef62d2c25483891a66158c070952715722acc55e822b02a6019c4ef8a0714c61c6c38e91e30c421bdc27481b49ddf0b8c594804f0bc60b3c4648eef12a62d3486285f10be617742ed8b4515aa11ec34c8f6328c258a45a8834315e62d0c4a481e116b23fcc6fb4eef8b0e178c46481e712a62d3486285f10bba11ec5a24eb585be2c3c02785870bc6) (ReplayFast.packedGroup 6 0x15fc3d887231a7e0b7cafb95fd12b200bc05582c51c823eb407990ff0aaa551a42fc7b10e4600342bf89590f161e3442f8863213202ac6398fad01e6209c1ea8c3a81e70b7c07996d49f5b1b1c30185da98771c8c3d8875d08f610444ac89511f5a30ec8b44fad81560b7c2fe88e90b96114c012817d1d7a054273ac8dd12662b1c5658a3914c6163c5ae8b8715b60584a024e4181561e1c0ff8fad2b212a8e42c87230f621d74bb4886310c24704afe84130886111c01a878d003e00a40ff8cff06be0b6cb5b8e751c822a8c0578fad829e32da73ac0a31ce9059e05181671ceb01d406f4e419c82110c30e4c6b85b602a407c8cb700ae588c0378c6a9a0b22348e04cad92ae2d3261dd2fd0e4641b469f81c30612003465696ef006a11ec43197c7187532b62bf80ab2222176a654c78b113a5f1c0ff45ff8f8a322a299d19d1a0a00c4a5a43d786d6410465680a70bfe0b8429983d7271d282ea528bdd236e24c2290ca0b14222634010852104b52fb6bcf924a8e670c5c4788fb0820b23c4750891509da0414a7241c79a460edcbfc8ac6818f071c34c8c63010e1cccbf7864d1d5601640634aa9966a1a7c59940c7840e32a406347338e662ae20e3c8f10bfa15cc0e380590b56193460f42318bfa15cc11885ab0b5a142422a800908263fb4506c0b10d1705342ec42318bfa15cc11886992a1a318c022956f00fa104c0128454846302b42fe88ed06860decb31805916b2071e6678fb1158e277c5ab80c7ae9a2c3cbcf82f2815b17f42b98951129225544a980ad11da12ac6458369018e509c0e382310c9a1a2c33e891f141a1cac396872f267616b4b558c630d322d64b3e868d1596298ca338ad4941b17f42b988cb141a5f7c36e814d0bba120422a85ad009255ba506c5fd0ae654346318481009e1154ab7468793f6321c4ff89eb11ba3ec4826907c8463071c05684ab129217f4476836912a6031ca13801d0686322c4aa89510ae64c3c755915d221e08c4343841309061154012802700fa4f7402486990dba00bc164823503ae1e1446588ef11fe2d6439ad74d0d1a2b1c4f58b29244a2d0a399c9eb040f4e94103468da74a52f2343c5730bba17640a6945884630864118845526762a62118c025004e01f400381d2838f02b425589490bfa23b41b48953018e509c00e8c8b12aa25442b982310e461144224868d1d561a1c63185dd0a661ccc0e381bd2eb51cce22487230ae616d43af9067196220ac48e910f00e218a436e800d2a2e00bc164468d9db2248cb1f4687ad5652d40de856b03de00bc2da88792b01031e2fe80ad11da0da41a18c8b095625544a48951018e08c4227919d0d0e3aaca2d94b48d0f021c76c81c70b6a58ccb3e8b5906e75ca43718ac713d6081a118c0ad261e3b64491965c818f17f405688ed06d2322c2558955129225442b980c70b5a55bc0038009008a5d84631845d0d320dca063c0ad095617f464588ed06d22544118894912aa318c34c80c718ea11741b9cb592c66446c5638def067f2d545a78a4f16a1081eba68206846317f405688ed06d2322c2558231229619f4892814d296908c604380ad095617f464588ed06d2031c220834312aa25244a8857306e65434254823100461a3475593dd25ca5aaca5a802f0592545c34388ff2c665d345ac8ff32e520cfc371d76312651a1e346892911961ccc6614231818e112c1b9950d291e117422080290dc6021c4a4963312aa17f42b9800d00fa16ac48f89232eba3accb3e8b592e5208c44f58ac70d0e3eb2371d50d08ba439c04389492c6625542b9800727ba02ac0278035123e248c4658b590e1e1cd47f98fef107208c44f58ac70d0e50da118d74d2c66463c83e8b39166e2cac3ca823086e7021c4a4963312aa1a64ba68b5922360cfe56389eb040f41f459440c78bfa50f4a2e919c815b254c4aa894912a217f42b987bf0f8e239c3db80ad06e6031c05390410bfe46742998f811c6e479436e8e1b07ae088c19f40c78f26254c4aa8949018e3b649878eab084e467403b80870052142c06786e3040e2f6c5df8bc917062f445938bd70a9247c446a87f3141a50ba371c8ff04a33b544944207ac663acc1288207231d0946b9489ed13d630f45638fad0d32543422e876f2d2259d2103d7292c664634a3f8bed0a922a545488a1f190e3eb412886990dc642fca8640c7929258cc3c9895312aa17f42b982070bba176404380a1014a1a640638aa92e523eb45638ac913d6398c8c6918f28fe2fb65f68b65163a39d459b547f96362d8c73a8b34a31f53345b58b231b2a2cf25f6cbed1b6146365898b5b165a39d61db8d9497db56c43f996692e9236545b44aa997b62efc5e48b8317a22c9c46a8aa8818f008c60280c7019e38da063c023180a23fc36e852f018d2aa6388854917ae47c43f98883152a2a6c5368def14c63ebc3b78427092619349874207804e46345f0820684a30944146c8f711f22eb2128c931126609445b1869f16c109461db94cd2e922ccc5969669166a1a7c2a48f1f07c65462103c027231a4c3c491891f0bfa38dc99c845d129258cc3c989550ae62d647f980c72e52081c00584870a66318c0438b431d6608c61188ac713d637bc3b79691163e365459c42318d0e24c2103ce750019031eb1a975d001902b63db88e70f8e1efc3c9895312aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cac57a8b5d16c223742f9869f0ac626b44ec8b690e26530413d884f15722acc4269257190e3cfc4c849ad88ba11ec5ad80110f4a10dc76244998f62104456a87b108223e4c4ab9309009656ec594816100361ec424c8b8b170e1a7c6a3939915961fec5318b8f0dea276423d81e489330edc46e81610be63eb46a38d230b2e24cc5d48afd09321bec52e8a67195e25dc4888e4b07da20341408a0489331a642f981610a7638145ba80110f4a10dc2a18499157a280c7259647054a0fb224ccc99135a288c2c6849d0abe12627d6cac515962b346578a6312ee4e1c48886f50df60fb427993b50d3e1aa4355898127362bf22d0caeb16da2cfc5c98bdd176205842f9869f1c92351a1c6ccad0f6225644ab804b187e104454f857b1ee6159c1c68ab90b410e365ab89eb147257d43d695bb168e5c845a78b2916b22d0c5798ad51f2653ac1c645678e56241c7ac438d82c217cc46e8ab3157e321c4bb8f3f0b2e45841f49371054a0e3450290af0ace3fda7b9c9572f9539065c483db25ae1632399ca45158e1cca690c0bb2b723bb40b086f514b6321c7208ba51a422cc2720c161017656e437a8a5b190e29746578a5f1472587c71f8b2f16822cfc65f8ff71c96544c6714c3f92a22564b078c3f304632b43d68b4916b2333c7204f0193d6400261fc95700961ec44ac895116b22d248128eed169a333c3d686a519c62b1c5628a45195e16f422e89d9187d39063528d6399c634165638ca9948a60b2635c6a519c631ec89b49bd8e2626f2551d0a501a618ea412c6571695208e0ff878e8c7718ec9138b848f5b5d8c5ac47a9969e2d5c5268b528ed73f8459f46cbae2e0c8a2aacfbf17b912965d48bb10ff62eb20b3cf89172d02de5c08437178d015659983b716c1012e02581c320da015444687a880ab11744ab804b038641b440988230fe21ec488e837706be0d0c3918c5905ba5c2c4ac894b11d22234afa80551f0e01ec7554055ae163bb402a807b16b216ac1898575227e0e0c7d88ac7158a27ac6578b4d16ae245c7958653114e2ccc5cb8f8920f901565ac8b4d2b7230ea025c7230f62012c0048957094a015467f835f05b660d405b900f1ee64bd4240841308fe07f430e801f0eba00d40b38826816f255c025888d1545015602580550902012c02a84130e461ec43ae87f112a2252c22e8555094a1b2c8b48377195a2d645ab8b4729762ca405b8ab880ab1c8c3d887a91a0a0152365c9570f62012c2aa84a50c3a23a4812894b12a200243918959192211ac3ae8055003e57d4413888d00ea3dcc0ff802f1f5202e442f80df1186054c36593091fe22d3437a876b14b518ee9138f008aab110c23a8c9100a912964ab894b12a2012c39187b12bfa256441284490aee00a4235875d1f0201ec8948b592bea22342f185fd11d218542d78ff1201e19342b8845d061e0b6c7768fb1158e2b2c5228a6308a616f42e185691f11114e56e8b991c022d7a182cb6d0cae2d7205bca4515aa2d145a4960f1dbd01563918d630f51012e2aa87230f62003416f95f72bfa25644a880b71196012c02a882700521d742268503060a32a44308863090a4ffa182c2df06be0eb4187405592ae25443d88723001a02dc7bf82df1196160c984855512963fc4a5380510abe57dc4ac802500aa1ea43c68b4d1072218c44681ff0eba32dc69584530762501c5ac89371596298c37a8b5726ea2d740b08ada80ab255c4a887b10e46003405b8f7f05be232c2c193090aaa252c7f894a700aa0144025855f2bee256422e84a50c761e1c42f95b9060a0c441af87ac90bf0ddcc11980b1c110c16984868f1fe21c8c0bd95b9024e0c149e9861d1aa207f43d6cb470f5a2f745b78bbf16822e9475a8aec8f5b5e2c9ba8fb0894b11744ab89510f621c8c00680b71efe0b7c4658583261215544a58ff1294e0154028804b0abe57dc018802f090a501cadc885f03fe33fc1af8cb7094a0c3c1d887ad07061fc45ac980f126a2b1c5628a45195e16f448b8ba298772d245a393b916ad217e4ab94072b722544984868f12963fc439187b112b21e2c639888d20da1d7421384a5195a45a4182812702a62d1c59486f514be296c51c8a45190e5684b258d231a1102de4ab894b12a2155439187b1001a0b7cafb88c1016e00c4017885f01e6021c05481ff0f161e3441c8859111a12148398b47121232b476483f1158e291485d8b4890bf02dc01780311182252c4a885550e461ec400682df2bee57f441380290eba113427e848513b21e340ff8c6b121102de2aa87230f62003416f95f72bfa256413c863b016e209c014875d089a5a6476d8033058918ee3c596bf2a9509e63d4886104f102de3d88723001a01bc01288c1129625442aa82df2bee1e1c31d835f06ee07fc05b80330532015c07b84e31212204c3f4463b8f0e01bc460894b12a21c8c16f95f70f6257f44ac93d3061e045ca62805710be501c6a880b7053618ea42fc723090a362401996c50c860b1448488131db515563d88723001a0b7c69f857f1cba217c61d96ef006a4d0423d97c70aaa1fc44118827102601bc4a58e4111d2173c187811700ad39064ab806f1e2e075c16f895922d20d0c7208087121256b45948ec9168623741db832313d232bc5a68b4729762d5a720c57f00ae176c07b86dc8aab22744ab85549877) (ReplayFast.packedGroup 6 0x23343d2856914062ae4563891507c224d2501c8cd0dea29b452285bd08ba124c4ec8fb3302d25c646d82db14be296c4d48a45190e24d41d893ab196e07ec0438f6d254a01647df473385b62c2c6ae8aed170613a61ab816100221bd4080ca5f1352500c6d680cc8087178c0218bbf16de2d045ee8ba515da2ecc2b48eb480872d347f885870bc6280c0218b5f1662114c66d8d4680873bb47f894a50ad21ccc7c982c5102e29142de845d12e22b145658a0914c6188431186f50de613a4080816100862b4a4b8ceed1c5220e48d88788902f297c56386f527ce058456947338ad22db456b8b2b0e66376231ad1690bfa4eec3d885e312a2252c10689570096256431a88171072218443188592bea25c400580351b6a0b3c16d87ad1dda2d644998ac7158a27ac6578b531e523bfc5b18b3518662b82794cb9b1d462e8a77fd72d1dbb2b545b6899b167d36d6afa8f6f0bfa39ec2f18f6d00b2168c4fa87ad169e3bb45ac8933158e2b144d48caf2e5636d24b8cf6f236239ec2fe85751ede003480a82dd2bc607ec9fc8eed16ae0c343d68b4f070623349e28b58902f3dbc2fe8e7b102e46bc3c58789001a3b1c6c4848505ba0c34018831125a2168c32148178aea17f4005872d1f321e2c209847f2252205c36c89711186539a4b8cf6f2e62168ca278642902f3dbc2fe802f03fe0b6c4fa85a32e6118d60258f6f22d217f473d87b10c6a1f8625e91af2d8a25c231ac04b1cf645742638f6f22d217f49dd89511296255c4ac883910c2218c42c881707aa3b7402c923f0c6a18ac31987e100693b767ef8b58902f20e473d915d098e0b6cb9880591fc108364ab804b0f622564326820d19fe0d7c16d894b12a23bfc9dd8e7b0bfa3ca47b78f5d006246c440b85751196241c4fa84c71dba20e47f08eaf22993f862f18fdf177e2dbc5858bc91aba2f745768b8317ae0d5c0b08011274e4ec27efc5fd0bc6313a76ec78b0f1207ec20d800c989f0fc45638ac513522a0c5a98c4f1b6b2bac5848bbd16da36d45c049f5ae6e588c65b4817841a0d7c0258eff1e523dbc8d887b119fe17f473d93bb12a2252c16d895712b252947f88f731f5a3b74a0c81fb001a3db42bb807b119624244ec8859102e106c3f489f5215a099c1864edd91b633fc2f182db06be4eac65b81fb001a021c7b680591dba26946438d191262170c41c845d1f313b767df8fc10ca62bac5848edd16d93f065b18aff1dba2b827dfcadf16c22bf476ec3571db93eb67ef8bdc9ee72e645d18653172d3d76106835f00963bfc7948f6f0f6233fc2fe93bb05b602cc53e833d10c207ec006847f1f313ca6106835f1dfe06569dd8e7b003a1ec44a582db12b2550c93d819502960f6277fc9511ee53ab64628581261a07ec80a4da99eda0114842481585b60d7c7d48ed3275632dc0fd881500123e7a252c56f24f6191432485cd0a5e41d2106c9570f6208346458951094a17f4be54d7393b212042b344a5841a25443d88c8b12ae129430a97ca9a7f23142c08583001a07bc80a4a9fb01a2cfa252c4a5165126b661f93e693372f74af58e53187e348a252c957041a2d343d88c8b0bc625444a5895916862d6456a8ccf16921a9461f8d28841b252c10642c595d62c245de8b6d167e2ec45c08ba302c250a400880912329083632689ad12a2255c02587b112b2266c8b4834306ee32b41628aeb16122db459f8bdd02c2083454f8eab261e0164039807b001a4c043978d731702457469f80350bee00446d480cd176226946438d46841b2f7446e8161076e57ac5d193630bda02447298ce313f6269456383ed019627ac1068322858b266c656916906ee25644ab89510ca6129477682c5294a3fc45d98b33172e2b7c5b08055126a17b461fcac713d629146b242c58c9a26b44cd8cad0cce199432984a5058a45a498c83770f6225644a885750b5616a402c80730882159c006872f187e11743d695f516b22d2467186a5158e29147568b2915ae17b47f14ead96923ab456a8ce3158e26a477f8b289d5b2d242f68ad4987f1e2444884c2858b32b48b4837706861ec44ac858705ce3ab42ba85ab0b520b140398c3f00193c0e45f9394987f1cb461f42c58aea45a41bb834300961ec44ac800b05ba1cbc6b9901503ae232c77688c10b524b6c22a80270a060b1444e88390f5a3b2447786e3158e3b164f586cb16513ab67768bb316662e5c56f8b610bda010a252c64d135a266c656865322d20ddc3d8895912ae25440258a9f1d564c3c039807b084e0034980872f1ae64b6c8ae84551a7e009c28197eb058a227441c88591b522ccc5d48afd16ea12947e088cd0f4a3ebc5368bb300aa23747ae4da98d9a51e24cdc95912ae26b44a88b57169a17f47768b59168618547c98b290cca199c30885fd0c2a178c2c382e700862d22034c01102c226a44f58a1f019653ac24f906f209202242048ff880870edc4788d290d4a2b1c56689eb148a25dc6b28acf15b253ac9b89151130a26044cd89671b5201a416c809521a6010a6b2cf291865280e5d98b3315be2d8402a834d140530fe2098d649407178c7568bb316662e5c56f8b6115fa3e24008936302c23c0a4d6c94b12a20e322d0cb470933193c5a5438d8f6230fc208895712b232b41c69309294a16845ac89572612012cadd87b10822256424c8ad716ca)) (q (ReplayFast.packedGroup 6 0x4c648404a0f8b222e52312c981141e0ecc16882d7064607740d9451b86d22aba000c8f5000200ec31291990a36133a528c6a50d362d040698b32940b15cc7bf86db11960034224883f1d19280e2fe857b261e16ac8ce8533296a1b3472d49d98ca6193c59f80ad165d077e596879b0ece2b4c59a85f70a922bc47c981df0eda41bc326864f084e4c3c59741df95a62cb40088209166a17dc59c879b0a92286c5128a21143e321c4d789d312ee298454a89d9129e2cac1588f9302c2377c8b0927111161db473993b503be43a442193b3021e306a4eccb39168258cc420869f11f224c24d6d40d1e291db6158879b0a9200440b086fb14be29844e68a1f1cc6377c24f876d24dd23c647888410f3617ac39986a5116e395a4cdc5691cad25c63ef94e8902f47dc50d4733a6aa4c9231ac5730c2a3edc3099583265a142434a44f39d422fbc834438da01e120487f87230f563e1c0c78219306d0a06306918a820304040cac94b16b10406485804306ee0dd41af804b12b224ac1c68101195a13cc0ca828117362d945718b370acf17b44d644f38d321a947228b48850332b4021835f11e20ddc1068959032a0a045958ad3166205842f686350de90a06495804306be06547768cad06ea242c1c681010c2223c498c8377068608344ab87b112b20a047518fb1158e2b2c4f58a6309e61cac42c878b03ae1eb436544f3902e2e7c7c68ae685032ae45598abd148a321c5318d2315ae2d7c2f692c31e463f8a0cac04306ea0d7c485892b071a0404478931912ae25642b98e051c8a32042a8814d0dba0654279410180860dd41af890b12560e344788377068608344ab89590f5a04042ba8b4d09e62acc55e8abf190e298c4bb8ad5168a2d0c5948af30bee058446e916126e21bec86e89330502150c50244f3841a012c3d889112e5a1fc44ec872b10b2159c20d94d68203010c1af895906ee08344ab8b4d15aa2d142fb810109e506560ca8ab289e723c47d88acb14c61bd41c9c1611685010e4ab894b07262d340218b5902031a7c5a5404392962d644a88b5712a2333c080899b0f6225641068043009656ec8b484110c0a00745a385e32e5a2ae45598a6d1472321c2798ad716ca2d6c5b484371baa420c38987fb1f5e01643a387a512e2068c57a88392b2e0c44a2b873289e7012c4a880432b761ec44ac820d0202266cb968ab3190e2ae451c8ccf1296255c8b48393169a1044302801d168e178c56a8b45169e05846ea908300b213cc4b8499b8af61ec46b949718dc624cc16d83b1196e3bc49d58d7f1b5113ce41c892f09e60e0c18788c705ba1cce16f957e89e75fc455f897707d60fa4151834d06ae2ca46bb8af28203252c4ab839302022d32245cbdd0d3e2ec21c9c043168e255c5a6894b16b21ec40258957041a45a44a8804309162d5cadd85e305ce23c43998c8d1472297455c8ee50de63a8448a84f304c22d2420891570725205ec0b8b688e67122c5a487b112b2012c106916912a2010c5ab88f12b76178c30288170b1e1ccc02c8ac5195e24541c1830f05ba0b7cb96955f13b1205e7618b4e8e6710442c6858f115a016449a83b11f620b6c65b8ef1275621cc6bf9084891725445ab894b16b225640258957041a45a42f1804312a256ec2458b4d017616cc3b388f111b61ccc55c8ab3157a28e45228c8714c6423c6dc8ce305160ec4249978d05b632dc778928c8927433c37a88db226e4a4c6e38493020e11bc1db910a8e67236c3d8804b12ae08348b485e300862544add848b30462d34b9689d908ba16cc5a78b45168e583c21b8d1b1d9d122e4ab8b4d0f6225640258957041a252c4a891690bc6010c39988172b760b9c2458ad716ca2cac5b78b5d11e2236c4b886f52a6a02f455c8ea1122a2034a72448b8f6225640258957041a252c4a891690bc6010c39988170b66122caf78b4115a623c4690448b8f6225640258957041a252c4a891690bc6010c39988171336122c37a499b8086012c4a895bb129608345ac897194b6321c52e8caf05b623c448a8ce307060ec41868ef1275632dc0c78da8902f16ccadd8aeb177a2db459f8b9317ba058416d88db0dea297c51c8a451b8e504489b8059010e1174b61830f2a7e37047b547338b6656ec18b961f0e662bac5de899b16d91cce18b85b3169a1ccc5b7964b11e2291476547338e662bb4b008b948e67238c18b88f1102e26b4a3193e714722b6c56292930ac21cec71d404392ae2d348b485fd1296010c080cb490d4a2d62021c04322d217f49dd85e312a2252c106895712b2040476e8b5912b208348b485e32776010c39986f509162d0a399c8f112b218d652d8195990e3ec2080cba516be2cc45d1845311e2336c6914043832a255c5a687b105ce25640258957041a45a44a58951277639ec2fe8f6f0c6a010c16d8ff10bc61ccc5cd8b5f15f6436c5b9845306ae00440b087a502011cce3d882e712b2012c4ab820d22d2252c4a893bb1cf617f47b7863500860b6c7f894a50bc61ccc5b68ad716ca2bd45b78b5b16c2233400889710f4a40ec2b486f5267e280c4e68a1f148a36ac95280870116030419e92bd1a91280e5288ab9020b188408286228e671ec417389590096255c1069169129625449dd8e7b0bfa3dbc31a80431fe252942f1873311b625c437a816115c62bac56c8adf159e) (ReplayFast.packedGroup 6 0x219422e8943006a5f0c2e794a51dda05cc44693091fe224c49cb8b5681c75d4407182df258d08763c4821d0f21038e1b684052ea24b2c90b92c7001a0ec439582db2dd648eca4d845d2abe1fbc41c8c4d10ca052c77680e30bc6256ca5295bb111a4c247f889311a5e07545638a39142942a60128023073601d4ad48836a063557c66cc7892fee5c8a1d0d55f0f220e8466c4fe58f165afc43c4eb991920b74b5247b39fe624c21d0c14f1d710b0e3958035305647aa0a3c955028e0e74285850d10b232441b683a103de06ec39781a1058620b43ec948a85871ecc161823290b301cc2bc85ae874321640a3839d0a161404006872d0aee3a0c1d0807906160074792c36d0f6e40c2705c9072ead250e854954290b3051c1b6830f061a01cc0dd800d0f6e0db40a3830d03760c3c039839d0a16324428685010fe21cb42bb8e83084a16a422e955f0bc621644168f6711961834c1a89071fe23bb44468b49169a2d2c2b485bd148a2ae45ab966d0ca63a82446cff117b62e0c5e48bbf17ba3eb44a18ba490b30db4021439d86da3f946329480828f0db416e82df0f6e00340a38955073a112428591db1b9a01e41818858873b25543db814705be0b74463800d11920db4648882d05860e74280850d1d0616bc03c83032c2d0e764aa87b7028e324441691db05be0b74463800d06da373401480791c16007423a888d0f11051e0a3830305ba232403d8c0500f201cc395836d001a21641ce8029057e08ec00e84751d0635163eb878890b3142c2208029003a35121cec72b260a2324013850125f210947418787003a08da0a3c72b0f6e0e74982814729a605a21d0c36d061e57cc2b8850b0b5d0e7646485791e4905a61b694c32e2657cc41b885925f1051e3db836d29861cac47f8819180a0e8476c839d062a5d4446482df001a4b342d78441082661443c68867042e4d040b48127028e1012792c5772f1206ec006445988b2502a644c90701ea1922546cf25046927ce0fa87b3233d09a603285f5035e0d1c1688dff1912486208cca8d09be241c364857b0c820464433872b1ea609a44f98c050c79467e395919ea3cb236c2de96832fe62dc2819cba3172e3dcc56e8b1715f623d4733927f2065438e5d78ba116462ba45dd8bd90bda1a6c0b0865311ea438c73351d391da543c7f551c1920652744a35199920e457432091230db24a4428597b6a32b15d49878eab22ba5d5a8c7c35d2069182e30590d6a31b075c6fa5185801255ba0bac8c32d6e05d28b4c18f03fd31ee63d92a4a2cf034c5b050ada15a1fba8b0cbf90f5e07d45f38c4d02960cf42408da6a2a7240c06991530fce1f94a4d8027291d454e48180d310362074a47949b0fdd453646f92b0a27f190489186ff2fa1447ea7096e8a23724c41458934a2231524329904aa1d32d045988eed25b13a6e3d389731442377c7a7849c9b071abc7d847078f7a359c2279319098a1c1c89385b1118a3a6a4e1cd8313862caa851d0a31721439e07e817b024d434e21b8ad8a14b236449b90a5126942fe63d964aa15f17b471f4331970e2e44597833111f2210479150a591f221045d75093ae5224cc5628ac91506398cb5896bb2d7939d65728bd117562e3459c8bb72e5223e42f9864f1ce934365728bcd176e34345bd5091a6ce1d7249cc549205524de49c88a9126d32166428e35173941268248dfaa10717f423d87b51c8a41de7f58d8ea0e72dac6e7893116d21cac844506d91a6193c8289049946e3afa811ccb11ff31d5caed4fef919a200c78d4fe1a7e6424483744af82c217dc37d4223882218246bf93ed014e088c25785de900320041c78f2a9fbf074460c477191720b4c16a8967207a264442987709f6720ecb544faf90321c9488f4f8d84de0b22131c26304693dd641c87e89edf30144944f6b8c9e158c64a49bf937e16fa7aec1e1126637d4794cac7117247d2791c8db254a1abc8114f158ad223e43578e5699bb1a7c66e93f49e1b297c51c91429dff0244729939321753b76c2788b723a530de1688c368acf1a942b34ded8ac637b46a34ecb91a20edc1a282d11ee93b0e2d4862b08493ad66c995c52bba0fba746c7b51e1919be1ba804284b343741db83e907da0964ae285490df219bc37d4e738f7615cc2358f13233937662339333149d371e47687c512b936d62848eaa9b5b18549884d7ba0ee08ea20bc6e117462bac2f68edc853b11eca0e967f082e3e643c68601053a461260ac2db29a1285605b9153176113262eb814d2ddd07661a882b1035e23741db8d2305a237dc5638cd103b229b44ef8999070a0e1c8ba82f50e2a3052077c64f018b1a7c91e409d91f600442a4864f0ac64144310919914be298426484cb1352287c7318471142a28644d187f918320574077806301da0334062834f01391fe63fc9166930f23e44c38930999710dc3d285f30a92332c9a5468b85b60b746bd955f0d1536ae2fe83771f6e01e431a80e501d2255490f4d7f86ee0b6c70d90350282602a6b9c5490f464d448378a25143e25dc54a94ff125e49c26b4c7b705b654fcaaa98349abb5ce474c4d498e46403c690d4b10f19346e0e4875b1903006c26247af97ce12040fa87af0e465afc5fc9489001a0b8477390931ad11a4628483132e16169c3484c3396922b543658e5313d62b1c6714bef9ec6))) (q (q (ReplayFast.packedGroup 6 0x1e8421b820911a621f439b895b129a254c5b694a517ba594c3fe8aeb179e210438883e5158e29b46f789990e7e1d146738185100e20142308a850cb24e846c381b2950b234c4cc82cf086e1cdc04d82a927d50f9649889330d320ec41db8d4115090aa64698a6d14721d142ca81a300b24f820f4c8e111ea15241d982a903d221149378a9515262a6c4f58caf1c76298c93a88b90df60f9418e4dd591b241224d0cb7f17022de41598b7a881f23646ea8b1f22c22c72175cdfb16264dcc7018ad08317317400e409b91ae29b451c899918d20bac2ca403d8ac6362c47c88d70b66181462e93bf0686601491382d111ba071c5638ac51bee2664504818b0c42188c2078133007a268404d5073946a32346438a5d1bf62d1430293bf244e2cac46e8931286e41cc41c9132a44f348c913527996de2ecc5ed8aed0ac60d4c8a18eef191a2d0452e8369215231745a25049979a2dec8248bc0a4ef2dfc75f8bc4a43f57243e58ff1172e2e645d28b7311f65d5466d921ea4af2d7c5b18b6b16b648045b34a2990824b62120c2410de603c42888a289ff70b4446b88e311f2351c6f692f3038e2b1c56290050862025452284371ff5489e5998b0d15a6158c91e51fd96ca47f45a24b6595c64b545b251fda44e47f4591906d163147f621b922723fa2d848368b6aa44f2ba48248adea3fb01940b091fd0b1d487e6fd8ba0a433362c6468a5d247a5c9a616cb1b17322b846ed8c2d24ed485e58c8b61174e48f456f51fb96e22e1c5c48b850c7640949158e391b092a5e54b86f2a3eb235c5b38b6116562da447091eb8e320b4447d962aa3b72c8c5688b1b162242a458951c7977e2dbc5ed90a98a9212ba831cb1324fa2c5a7bcc69f28c93d6633f81e69daf18341cd85ab21a25d6275cc2d11dad379eafa97549417282c5e74d45948a28e431d902521b2471cbcc47dd972a2e245c38d0b27e919e628588c3263a1d6c84245c98eba0d7c88e81c919520b6c99181cb19fe02cc00685fd0b92173c0f38e7d084a24743ee867912962422684d2f1197733ac9394ca985b60d7c991802f029608049d540d5a23a0b6cb618ca92646035402296ab26c24c0c224876099531c8c6ad94cf0ebd27de46785630bea49cc2c6938300c6017493c49438ca6464478d4263aa7200bc87241b98372098cbbd4939a56e02cc09f8126911b11d422084ba906f00d40fc94f910d20a82345c72f03f23f6c3c545718e5a1204264c5d90d8611662ee84c90bb10e6e342953086db1b1c4fb813f0e190c0e3af875d039632ea161c07b0d1216aa0b6c7230c523dfc0b6425f95da20f4573421bafbe5bba0b6c68b1d7105a6395803310ce4daa071c0e30f6e05b48d181bb02d21cac280948f1a8905a6071816d234606ec1b687b711da178c4ad894f0e5625540a381690a16086c46482df001a109474184810c39086e40d802723461fc49638059168e56eca5293091696158c2c88a3915720b0c7508b5682d3038c0b691a30376256c4a78e7912aa051c1b6816904360c348318273106d086e02c94a526121edc47685e31cf21fc416f8fd30606003403f8839004620dc6488443084e007430e823b0b660a8c10d858f147628e47318ab905862d5412f888716ea15245d342c397ba3424488425f96aa4bc47bc88868437178c5c88b871726355c6858b8927ea2a5c44341bb8f6e39e43958955028e241c9868e5d1196003416184e122461434a9e816882db038c3958955028e0db43f8839b18ca15c48f0850102da241cb7588cb0b06097c986416dab761edc1fa954307060db447685e312b6253c984816d0b66181400e8f25034606ec1138b4b08b2086c6ab877d8d3e2e2222ccb770d3e2e0a113cbc9176a1a7c5d4421b969610dc2b1858d147628e461a8ab9211604f43d08bd883774c24add8ad5037604f4a3e8abc83772f645c08bc717622e4c8368bbc82db3fc45ab813d19522ae2071c72b12aa051c3f8921721524784add80e3070631942b885010f6e12ac4ad894f07ea550c776816d037620e43c4845d16ae04f455c8a1f22b506eea5293091fe256ec0ea81bb04362f645c08bc7176224e45de421b9fe204f47128ab9147211620ddcba51c4a2e8a0b6c7b70e56241cb758d3f119504f67bd891281c7038c035813d2346003209ec16d08ba038c02c8147242e255485491e106da1fc4240841d08fe250c0dd8303044e3d9c776872b119623bc48387b70c7656ec39593050f1600d410d8217027a0ec4bd885e312b63fc4984888d126a2b1c5658a3914c643342c8863d9a161bca113c72b0faa232a0ddc16d01c60db40dd877d0f0e08dc06d8c8a83771caca45816d0836002c0f98fd32be105b6071806b028e485c4aa90a923c2341c395836d02da219c10e879103de003426e923b061905b6395816d0f6e1e220b6c0e3028e485c4aa90a923c2341c3f888390faa1f5c4328869006a1cac1b6816d061a232491d8f5882db05b403580592b76485c395836d03760c0c00688cb2536157ca53857d044a10143db878d04365ec42f1895b1fe24c240ea97a71bce1642112c22723f5038e071816d06da255485491e129865d440b9803310ce4be496341739cf200d2071c36d12aa42a46e68501062a4784a61863d028e56ec90b8d070e561fc407182bb044e085c112878b0f1a5afc06f80e91072) (ReplayFast.packedGroup 6 0x1ac3a78beb188a079c4808d490902044a622c35d12a64e644a48375141b2d343d6939310fa2d1c44f88a11696193c5ac869f297a320cb1b8acc888f4e4c43e8b472d5a2d345ac8499088d077e59c8b3303be2caa3a7c00b0e525cf21aec35d11ce610a372c7ab16a10d76473895300d61ef41ae87270e9e565cb5588e52b4d13ae5a68b4315aa2bcc5a28f930ed9111e49587ad18890d760358beb0f56079c3df87bd0f264e4c43e84eb0dca232c16f800d12aa25244728b590f5a0d742238e570c9a311443d8a0d0bb931169c9887d168e228c44f88a12e52572c5638ac9159637bc7318a63169a2d148bd8dfb188a37f45544447a3960bfc49284469caf0c543ab892886bb2fac9c9887d1146227c450805906024dec87e835d2e52572c0438ac7159217746f78e6308ba2d343b7917a888f111c3b146e592aa1b92641c87d2d925efa622d393168e227c4508b0315fa2bdc42fc69f20511b9647f88fd0f561efc3c9939310fa227c45087ad16b25454ae546cf8c9e2bf2275c06b17d61eac3df82db264639f404388ff11fa1eac0f387bf0f7a1e4c035895511ca2484187805916b20d765a392d7272621f4451889f2e520d7434c85d908ba13ac4d58c3d0ede2d42275cfc10d3e3efa1aed39310fa5ca45a392d7113e2284bee8ac715922b2c4d48e6314c63f047df917b0c9e40a437a86cf16b501ae622835f05b601acc21835d0f561efc3728ca9264602cc028804511962484187435d988a0d7c035984312a6255416d93a7272621f467f861d1906035400d81cb09d633f401283a5061e0d74037875b001a491c2e444eb92564e4c43e8d2b168e229444f88a10e461c940f3972926463fc44988087158e2b2c5228a630b7e114c5cc864f172d0d763ae8cfd08864d9a035c953188a25541af835d223a13ac03a806b1962003439383cb0eba111c01444eb86be4474a0782db2e3e0c3c00f8925124213ac9918cb701be050442f44eb813e4c0c848800c86bb31144a9895505b60d7c3d587bf06ba13ac654980b1ac723949eb435d92a64e9c622835f1a56503c3d587bf03ce0d741d28cb123961b94185806b0ec6111c006892127610d764958ff10dca4e4c43e82db168e229444f88a1061a0d7481181cb0386003499180871ac6232c49492bf0c9a5f745638a450b7e487c9444d63913e228447f97752fb931164aa8c451ac6501c9d3895316be2d8c5ad88a5113e2d1c2f286a5114224ac3d68ce3158e29142de845d06ee4e4c4698e5716ce414c88e93b31a9131169d3892b0f5a254c9c9887d11424f740f394b31fe22b1c5228c450f7a4094b974c4592a64e9c495939310fa22843d694b31592398c5638def148a079c7f88d6306ee4f84a03939921b25ca480f81c928c2311406d9597062a24947a3501fa72621f45a388a32d5a2d148bd901f1bb94f861bb85e311d94f766b18377274e24ac4a993930e461eacc1183cb223a40949cc93b31a9211749ee86991fe22404610930d27c6044a9eec8a5113e22847d88ac71592291473185bd17322dcc5cf8afb107a49c26b1d3a71692254c4aa8b4d0d4a228449587ad1ac54ece39181c904ba32c449295daa763161436d53a792922d629cdc6af16954e4e9c98b54a73323fc1435397968e234c5a7539392a238ca9c7c72903994deea9e8009008a5f64bb0435d80d60d7418746918d2224a29b5c2df00de0c4a9b3c06f00190f2e41583caa4e31e9c938536386ee18649e95045a6f22b048224f4b9e96296a9aac5370db14d2e2f18617129a180c5b88b951e2a2e12988cb890f7e079c5c38b8d1ec612ac6858adb02c24c1634f964ca6035b744995247a48e11d42ac852b201d4076392881320394be63df8c45155e1d8425a801ca5eb2b0c3f352d58e4a23fcb2b52d191fe1eac14352cd8f6e12aa8aad15521514afe0058421293d33f63de8cfc983b1eac60e52bb86fe4eea757c5a91d5e190a1b3c3672ac14ace005872f20293e963cb8fa4a4ff49fc1f751f392ae256c5ed937716dd3c4e3088f12a14f1c943ae875f2cae2b0c4cf85310fcd0a0e2a4828290bb23b43e1895c847f5afc3c690152d3208fa3bfc00b000e3b1c3bf875e90b7216c42e8034a06b234c95982f525760bbc16a838723e533e63cc8985214e47ca111c2db06d640d49f68cf90445481e0038dc125ea14d443c5191a32224423dcc7b906d223b430b895c8a271e54421851311053f7e4ff8ab928da4e1c7ef4625869a200c2f48ac7158a29b44f58a45195e481c95f92cf270e07449ea88b905ae0b6460c91f317e218943a352b196322c445938b0d162e2c54357865728c53e267c48b611d162cca217c963085e306249dcab9156627ac643893b2f894a4646088c50fce14c43f6528d918a15f42bd87e70fde14042714ffd9ffa348a93dce5119c238ea913c38926f547562de85c10d363e2271dc2b10f46083a701c61506ee01e40724dd589065f7ca864d87a9c24c3a258c6c90d9a172c87284b1006935061af92eb1d025f9440a91d498d300c401983d8950b0ac43d38e9f0fe23f8232cc64f176518f6600927a85532f148148b788367227c6ea41858c7a2e2204dc2090e22234c2b18999059e29b43ca8def147210dc634873f100e20140c282a901363afc58d4185830a193c32c8bbf0366261452782d508c2259a1f2d2590ac6)) (q (ReplayFast.packedGroup 6 0x1134a478e5686e7254405689490f5a2d549d3964303ce3fcc62e83430c0a5d34035837313fa572c0438ac715962b342ed85dd1bde298c4bb869908ba2d4480b887520a6158c4408b6083171efc255827d06ea062a5f3c0ad168d00f6056895103ce158c32788fb228623dc5f38ad715d2236434f9029007a2b62777c94912a2158c32788fb17ce1a7c91e907316d52f9e056895114cb252493c49fd96d22ee45738bad1642158c327923d0d3e25245eb48fd95ce2eb48a18b2091ef2b945d58bb728ea2c7a12cd1bd10f200c453241bb8e4625543df84ab12a602b44a882590f1a403cb888be718a2075c5f58537003a4e640dd8b43237a5d342f088f7001a5644027944d28123bba47bd3e514ca232c01888fd2e4509664a98b4d12a202b43df84ab08f61c8c2408c57034607248f784831cd20074131834306d22d1cba6939904b223dc56a49dbae9a23de6ff8b0e84b3276c6438b472e9a20e412c8ad716222da47b5916711ed096623d81e513c627744fe8a63193225445a38b55168a2ca456a91d702c2034c12c8b58a3df11ec05687230f7e120462b81c926a62fac00684830956254c0eb81f50432255455789490b964b4490d89012e9a47ba90dc94911960b3c029944923df2d0c777ceef191a2d348ebcb4b168e2b548a18b0e9ddf27a45948ee9244a38cc5d98eef177d46f6760980891ef2dbc47b8b2b11ba1b8a7e9c69f11b240a2414cb6316ba01ac5b7869f16c250244ba882916d9285e3d38ac5143a15246788a168997132ca764fa1890a106c0058fd31f4145ee56a85f716993e7e23391d71b09080619d83391f3e001c1005155a5be2d42875c7c31689434e2c3806b0c9e3afc51a8d192e5d1df63be8b86a1272eac2b18b8ca1232dd42b18b70a0ef2bf42b18af8a0a72b6c2b18adea04722ec45b856916ea2bf456f8b33246e2eaa80fcba50ad22eca7fccaf715f636145814ded8be237b2134c26916653fd60308bf09bdb193c6f6426997522dd457e8b1915be09a45c349bd965226f45a38fd98ac62d2a7e0cb190ac62c524decb65161e2374ba6806b1f822d8c5b48b5d16c226f48a14fc180d623745a68b4b16a61a7c3898ffc9f7f06bc8de8f9595e61e945a24f4993be3d227b7d4912361020e04186490c8a14bc272872d1d6d3d2659481f1168d3d1e5d58b75154a2e1a5b2c22716ca2e2a73acb51168a2a945a340a98152003271fd44716a538ce7ec8b949c130dd41874d739c121872690cb9d0d5e2eaa680cb1b1c022c4229bc6050f6a11ec897853708b132963db8c00989718143da847b12ba24fc47685df2aba5134052838086570ac443e8b130f4e0caa580cb57150b254c5a64a0d960e2bdc5808acf15f22bf45848b05086e17d4aca49758af634020c4c71d149206243b9491da1a62b6a46bd3ab25d231ca450cb55169e2d145798d7316991dde47f8f6e8d2334843c4467992ea42a226bc161069a455224cc69b1c7d0bf673e82fd17d65d2a23bc1e11be9111e57187b5176a2cdc77f8b9b0c0a11ec660801b1cad01ae035939686bb2c5c7fa86a501a62c9a1add1ef26f101ae5a388d700d62c3a183c01d0c3a256c0dd422d8d3648020ddc72306ea072412e823b04de0c1a0a4c9cd143e398c542411391da180c4ae40f386e2253c3918411003a1d3c5f581c904ba3244afb920f0376315c7c396e711866024b4a887880d701ac71940d59ff24782035d39300d603cc06a87930f561efc1ae81e7003e0ddc304895512a625246bf844711fe044c87e814924d620fa0a4c07521d5044e392881911fe472c5ac811309fa135c87a92fd03862fac6874113913e22843f288390dc62b247318b4d10fe2d0a06ac0f300d64e4c43e8411003a2554089835f01aa07241ad83a3060d03560a481e70226252467f82db06be01ac4aa80f30e9e2fac2088b4712a64b5c9cc80d50e9a4c8c98185c9010e39f4213867912424b2c02c822d158e28e44d4858f1f82193c7df422d969a4e4c5a38b4b0c9e08b45858f9516dd08b644f88a10d3e461a0a4c113129233fc16d835f00d62554079874f17d610445a3895325ae4e649c9889f11421c8c74098352812248448e92cb0eba01642138149045a0ec465b85cf2d563e6441c8b4d16964eb45ac422da72621f444f88a1045a2efc85c8932845b227c4508b4b194a2d620a4cac7159228e42c7849916c62b845bb8aff06ae004474d411380d62554079874f17d6104400e939310fa044c4a481490e460f2c1838d49045a1204480959a860f072490d422da732254c506414980d610440798955129200749cc895303ce09f422340f380d64e4c43e87bd280e3d8c302895306860dc498c835f06ea25241168c451cae117423b847325fa1ddc6878c4b010e176c36e8149028639d445f930329220c1c079830919621a443b24e758f7a0f2cacd8cfd1242247c48e9337024d343e47f8d0e98971eb49c9887d168e229c451889f11422d64b9495cb158e2b2c56689eb1bde298c4bb8b4d20fa2b4c5548b39165622043b747778f5a4e4c43e88a3113e22844628beb038616d47a4875f0ec20c4c5ac87f1084e0164b9495cb1cea2b1c8498def047a312c3bb4e57a0ee363c2ec85df0062531a622c6050f7a381423d90ff0a56363a116cf6306be1814a0387bd03ce24041638723025e08b2089c37506ba) (q (ReplayFast.packedGroup 6 0x23143db935318a207bcc1a81b90b8e1744a4592592906561441c8343059208d40d188fd80d62d1ca5488fd17b22f547378bbc91fb6124b8e482997d623144a088fd1052264e0f7948a91fb4d142418dc290532504414894d0af615cc4a49309129e157c1c093d3248221ee0358f7b2fda2ae451c883fa3ae3902414c8c511ca171c3c447d39dee2e421efcadf17562e1c5ba8b1916660f7c57e465991fa2e3a239c65917290a1e2b9857b0abe0a442398b45050e1f4c5d78b6b17222f6c0628b228fa715cc46488c523e215244418a93153632bc5319051095e20a2239c06b17762b845b18b8918922c6c57f92d700ca5aa483d859088cb164464c89d0851b25440f28b45050e0a345b58b5d16222d845b783af8d3e4862143cadb050e2b9a146c28d12a22ebc5c88bdb16464b24062428d82c247c42a4828d15fa2c2c9828b04851b15241589271152a273450f8fe0850f2ba456f8aed0c9e23ec7e9414d807a254447f8725103208643d5828703ce0a344a4895511ca254c1d7814d0afa1194b7390f515864a44271802509fe606a232c57d11fe3ebc9fd8d6d1daa43f21d7c8190e4a23fc99c8faf23361f920a6c5d90bba053436b86dd0a5e1f92146c28704321c9447f89511292239c472887b30862fac6878e7d0bb2177416f92fe850f08643d5881911fe25442fe85731a1e2524143930f287a3e0441f42878f561c94224919d009e0034170819d01621fb43f3802f075d086640c88ff007a16d410c93990bfa15cc4768d0f05f6064c7c5914b214d086639288190eba23fc2248286807b1efc25582190e4e061c01e88190b6a1d7420a92d4830f15f4005800918ba181423983690bb217740a68f0e807b02b45a38951015a1efc4a984ab12aa06ec0f382190e4e007414682910afa101c4fe92d7007a22ec82985631f8242445d78b61174e01942a4879b107605841a9851f0cbe198c0c389ab13c2298445e8dff0df2021c0d1869920be1d820c3c83b0f36158c45688b30e32398c61e8a871a7a300c60b84651302289c82b81870fa5147e0b085492152335c52f8a61135234f424b80cc807b1efc25580ad12a64b5c4aa89510376079c10c8727003a0a344fe829100d6147c542899313b200f456f49d9a28622bc5b0499396464b8c58c8b130c9e15243cd91db0b1a29842138e631e5d22be0b0914300ca0d4c5d78b750b2620ec2a4879b084e1d843ae81a30fe2220c54a89a913be37bc0668dff092e22bc70c451f92a62d346468a5d147e26bc51d8e630f7e12ac056895325ae25544a881bb03ce0864393801d051a27f41488993175e2d8456f8b75163220ec45e81610a921e6c854926f0df21fdc69e86630a3e04e496e4993991a29740dd82190e4e1efc255801d051a02b44a881e712aa254c32791db13262ba456c8dfb0d3e29924c9c95512a206ec10c87270f7e12ac00e828d191a29744a9864f23b602b40f38eef13f911368548b4485232d9c5728bab179a2e345db909316f623dc3278992851b1efc13e822986ea305210cc0ad0376079c4aa87bf0956254c542828d031608641488ae517562e348498bcb163e3bbc47b421984521efc05685b5043231749cc4291889a0a42440c7292b15113654289550f7e12ac0dd828d031602b4226429183760a340c58a85015a079c3df84ab129201acb198b41172a2ecc5768e3317ae2c9c32791ea851b2a1411480ad12a206ec0f389550f7e12ac4a9806b0b660da428d81ed129231742f18beb001a0b8c4398d0f07620a34456829111b2355c5d98aed1706193c8e38a5f1472450c2c88b2706e70164b8f429196ce2dec5728bab179a2e345e58bd10a92058434f864f107a1bec66d8936851b08a40f68beb001a0b8c687836918ba252454280ad12a206ec0f389550f7e12ac1468b6716f62b945d58bcd171a2f2c5e8854902c21a7c32788fb107a5462146c22903da2fac00682e31a1e0da462e89490a362a140eb80ad12a206ec0f389550f7e12ac4a985b306e60a3414843739aae2ecc5768b8317b62f5c327879b238e332460b429186d208a40f6800d10e60ec45f582e31a1e146c2f18a85015a25440dd81e712aa1efc255972912662b1c5658def1686298c1488baf15d22e4434f816127510a4611481ed17d600341718d0f06d231740eb80ad0376079c1488bad16ea1e6c60b4291845207b45f5800d05c6343c28d85e306d2317454281d7037625543df84ab12a602b44a8869f0846305c988879b0c9e380456c422992aa1efc4a9829104522d32148c4ab12a20da462e801d047254e4148910329120032114c0ad12a206ec0f389550f7e12ac0c58be706e62fac006822911022cf45958b3315a62c3459689d92286264e51b90a886e706ec0c58be72e9a02b44a881e712aa1efc255895300d61ca40de85b518ae38fc4fe93a706e6590cb9486e30abe2b1c51c89990e3223da440c7bf095625540dd818b13b62f9cba680ad12a2079c035857f045200749cc8e3f1102068c62b82350e1e0a8c6f88fc1163e2c8c9718b1311c249bc73189929be301ac56a8b4b1c7e158c327962b11c22d424edcee91be22c42440c88113c632648eb488193b62b52226c95103ce38fcb2197290dc62b1c51c91d6845306ec0c58be7015a25440f389550f7e12ac4a98c5d0c0a0dcc47f8725103216d43ae82292cae) (ReplayFast.packedGroup 6 0xf4077428d972a2ecc57684731e1a471a0c2d309030a23ec5ca4185a61252940f28185051a1a7c2458b6119e62b7a146c9d9051a2b5c90c8b6a851b48f47338fab15d106169848b5d0efa2e4c0c28e1f1ccd0a1e5a281e500d65cec5b2828716ba2b6c3be8af926a22e42143c25f15be325c57e425f8c9e1a7c8fe40ef923a22bc26b80fd0ae615ec2be855f118a05340778c570f261eac14885a1050e1fc414640ef8ae603f4457891d168a15ec2bf857d17d6157c46281a31d8e03bc3c996ad0f1a39a4b5f85c70baa0a7c4768ee7070103be0778b9517662bb45ed8b6f0d9e450a077c1e501de2d7456b8b6116d6193c1d740ef84be2ebc57480ef1721097e12f8adb2e1a250457c425f8a9219640328adf159e097c327869f152e49c232cc65915aa1b3e6468a5d147625cc2a484af1a2a1b3a32cc06b0b221964327883d15be2bf44a0d2712ede345248ec4d71699246e79a8cbb1ccd22be26b80fd0ae62fac0bf857b0abe2544a52930912b221ec4578b6315c22e245d38bbd1cce019496b8cba915f05fc4a8887b261252940f288af16ba2b6c5ca877d1726327473348af82fe254443d930911f622bc5b68aeb091648f247dcaed16de575c6758d8a915f05fc4a8887b115e1a7c5b0926d15bd22be4a88b4503ca05fc43d9309294a01ac90b88af0d8a432c2c6952f1cce10a45598abd12ce281c53189b50c461bd40ac80f0915f25449848a39157205ea43dd309294a01ac5888ad116322c6c58a8b13164e2c942f9869f1a02297c52e8a39195e27dc1c5891490ef07940358d8b0b1a247457144d792b6135a41fcb55157220a65368870904b195c6a645df9192231494f44d792a615ec07e85730abe135a2e8c80b0716484226bc06b16ae2d1c56a88252fde2ae451c8b0f04d301942c885f51689095e12b8ad720162b4212bc25706aa0d4c57a425796220d5c5774197904a2d1a07ec57325ce15ec2bf857d17d623042af894f04d203f40cb41ed9dd2080c58640fd9292252c4a6930901fa297c55c87ed02f73decbf640fd929a252c14889490d1e4c244a083b102fe28e40f6825707a20ea407e817b024e2c3c5a3806b25ae16442c68065084e2474be68ae284af28e4984980513b6095c5888b2315a22c6458d8b1516262c9426b838b13ed095e47089eb13be28e4984806b0d8a0b446ca8c2f0a3e0e2470982f30ba2399c01c8999157e257c4bb82568ba323d45a68adf1b162e1a28fcaeb177a362c5c941ed947225344a5829112924c24035851f0e32177c0f6980511c20b442e8899911f62ec20f6c94b16aa093c0f646c596ba2d8c6c58ad6849f1e4c3cd9299286a22045bc41ed9472253428f894b16aa20ec71f8949003a55e41b4824f11ca07b22efd655164907b651c851f16aa20ec71f930900d655e428d883e832f09a44a785730af615fc460855f118a07b40cb80310da602c44a395371292252c4a685352612177c2f188e5105228e4362980490534c2452f8ab923b61fb47e18e6716ba2d8c8fa8ad68fdb2f645b68aeb177a42a45c046c585222384984806b1472147c38c85d116da2bac5928b93142a22bc5de45d180d659547e195aa8a3f19645dc419783da09a44a785730af615fc2be8beb119223042af88c5090e1b144a38949129a4c240cb85df010e2d5c7bd97ed157226a4a15981e87bf23d48884197907225344a58949003a178c47488e50a3e21dc1ef82631d8e065c11d8f8d05921fb401384e287bf4c241ef8b5d16c62b5c5888af51656425c1aa82d118ae068c64a43dfad5a0a449848f930ba21f4c1ef81a318ae21ea1efc3df11ea174a3e9cb2315de2b4458d876d1625174e03583891cce2ae451c89df1c26601228fc8e511d225344a493091072252c00e802f10da3f6c87281a32d5a147c5b68f930ba1147eb5688e50bc60a44984806b2caa3f0c41482b7168a174c03291f506a64ff428f891a856f2e445ae8af915b62dc415b876c8d8b07b44a586c50ae6253c134857b05221b5434c806b0abe252449f9309073e2764b2a8fc30fa62e445c48b71171e2e1c851879b0fea44423e9cfc30fa62d8c5708b3507120194a9349d997b22bac5928bbd24322e4a414cb3515fe2ee4b8d8bba8fa72d142e9923d23e9174e574934715cd0b3615081a104d60b321cfcbeb118253e494641ed8afe15f40f686d50da6174cbcd41ed84d2253c2b9857b1192230446289471292252c4a68839261207b41a08339255a021c1a188e706d25ab42e8839f10d650ca2e8cbd916da2bac5928bbd172649045c085f300ca147a0f6c8c1129615cc4a782690af6253414889492612251c5f588c903da174443585350fa60cec043839f17b22db45758b25177a2e4c5848b810be60d4c3b6439fad5a0a44b2a8fc310522d745c481e5073d20a696b839f16d65a6c5b1439f9cce2ae44d497b5302a0e7cc1047d391d20cbc2ef45d18afa23242439341015e4f042ef426997d623244608829236a1744a41803504d207ec9564269918220a48da85d113b225344a58949129e15cc2bd857f0afa157c462838104d21eac9e98c570b8e43ca2e8c57f0afa174436a893f2f2109a6134924111ea354c984806b128e561441c8a0d2cb21f4c488909715722aec5368a391cc6326c6eb927693b32304414894d0ae615ec4a493091296253c00e8beb1192))))) (q (q (q (ReplayFast.packedGroup 6 0x7433e8575120203ecbab88e911ca4c3c219895312aa2544069892509a21d9427996132cb60c0426a88cb001a066caf1823711ae2d64af08b4d23922d5498f8dd910a913ce33e857512025d5c880807d1daa135e8f4973289a30484138830b074d11ce4a989550cfa2404069870b2b4a452c755861511ca23a430892b7003a1344228847309ae24948e58117074e381c138826d0382231c11d9323249d135e069867d120256942398449003a1c2c2ba89290ea232c43ad88cb01ee0c540068c47033208dc92744d18e16452c308867d120256942ba895122ba448c3208de90cfa24042ba870b229618448ae864112a63aac89186d912aa034c63486992b4a185495b88e911ca109c4a897df118e1d4499d833b12523b54acb81a316a6034c2148b590d1a2d3c5aa8ac714da1fcc6b5874288e719f42ba89010892114439190151c0e232c0cc847181ee0032219c955168501f603e92e53021071e46e81c6885338fc069967c88132f4c5eb8ae7173e2f2c5be902f2e521a943cd916d2129097e006872d0aea034c07d8cd908365d5a127ca951cc627ac7968a3b14c2164437d805924bd06165ac8b55168e2d1442f8b4a80bb0174077c95b16990176077805d0ae601ac2be8beb0abe093c21488e104be1cf40c28bbb16462dac4a68bc512a62f6c388929d17b1097e12784090852093c2b9857b0866255c5918baf16d62e445ec825f160d10ce58d8b6317764c245de8aff044e252c5df4429849e096c59e89571669096e02e8beb11920dac12d8d43003d10264a89070849f03bc3b3805d10fa093c204801f04b62ca2204c5730afa2fac464818506fe350c59a8953129a5632127ca85049d0f961ed81e115e50f6e47088412df5093e077824f16990a36470876716222bbc59390c307c9093e2af8beb0afa15ec2b9828d11c221f41278767129a52941ed8b1115de2c9c861967707cb0edc7ae43db8af625342af8beb0afa15cc146887d16b221045a183af85a2529447083170ece01aca1f83b7273e37d41c4888f03c24f1432b8afc851b21f43b3806b02fe06144a694a527d61afc5ac82d111c221f43b3976b10820edc4998ac7158a277c4cc8caf0e221c6c2688bc681df017430480bb0ae601ac2bd857d17d623242d980ef0e7a0614966837f17822c7c5db8bab171a2f345bd894d1a86256c4a983e5294a2f44b198b3916ce1fac1c4943b17fe0edc76582d1068a4f1435986b51572017c78040ef969a254c02e801f04b62d3407780bb0ae615ec1468b0d16222c645778b250696255c59182b1129a23d458a865716222c3459397ef05530edc46e8ab3157e321c4bb8d230b2e24cc1f692310d6a2124884428d95e6017400f825b0ae615ec4ab828d05522cbc5958b33167e195c1a888f5129a1eb46a642a980ba007c12d8957051a15cc2bd82a9075e2e345b38bcf0fd6089a1d7cb430af6528c02e80bb0ae62d5c1db82b111ba0d1c168806b0b660e240a4920d24ca06cc2cb893313fe068c41c89df13d63e1c17992432002017c5c542a98ae601ac2bd857d118a0aa44a694a5172a2ecc5b78bdd0cae0e240a48e6717922ae43d58c5713be5de2154c94d17a10a362b9857b175e2dac5c88bd9167a097e4a68657044e2f6a12dc6090ae615fc1b59414844f0b441a888dd041506ce16883b719a105261a88bff07124d3c55c40ef80ba15cc035857b12aa0df44a7895912b64c245de925317762efc58d8bb715fe1e4c3d583db176a200c279405d89ae2d3407e8b590ae62d1c2af8beb0afa15ec2b980fd115e01740f280ef09ae052456f81b312aa4c220d9c57b16ea2ebc2a485730afa2fac2af88c50b66362c51a8a3b191a31b47318a5d0de61bec35586a902ba06cc57e837b030a0a1c1138bab1e8e50d44208ef32742413c44441b38a92362c6468a5d0df6057437986a90d5628ec5108e63146a31b43d38355192e004424f906f1752102421384330366286423888d910821dc444195d5192906ce010896d1092096a0a4c55f17d615f42bd857301fa22bc02e80ef07ba135c46481b30d3e193c47c81e500d605fc12f828d15d22b3c6fd854914be29745308a391412398ca97858d219618842148433000a2584515814913010a3634f864f11f201948a18a35147e32346438a07135e297431086230de61bd46fd851102562c1c1aa80110192021c146911b1366400a146c8dd11b22cf48098d3b1799097e327869f15b2450c6468a5d28cd06ce34f864f11f215cc0f2806b0afa2fac460855f118a0dec0c28877146a321c5038621098e0a1c34f864f11f241240d982a91262097c4208b7e850f2fac62885c724b1097e34f864f11f241240d98aa512625d543f88e6c80bb0794035817f16462b4458c8b1516262c9c2a488f90c9e1a7c828906d14be29745308b1d14722824731858d0b221884214843300c601740028961145626040a48aef030b1efc44041498f4e1fe412d8847099d03be45784d701fa15cc0358beb02fe15ec46280ef16222c8c5688b1916362c545898b2710f615242f9864f04be42a401e8a5f14c2052457740ef915e135c07e857300d615ec5f5855f123a07945a2828d01de0a1c0c28b5d15b6342c5c3877d02c21be452d8c871a8e2cbc2ef83690522203c1d890a4830b097c5a540ef8abe15ec2b980fd09ae22bc48e8b45030a) (ReplayFast.packedGroup 6 0x13cc00492fd08e6160c72e870f003a18745a184b1194e1784023845d0f0a382411c838305462d543d6895116b22d1c1668b4f2cde111c4ff83e707d60d340b08b34888f29b450f8c9b1786397c92e88dd16590eae480807d12a2079c08a895512a613cc0f680d300124bf423985831cba001c1d585e311ca23a47b697572ca2329c34c819900361eb421480d70da23bb45aa8b5908ba2d1ca5e8275217d0eae00d80d300fa1eb44a881e703321ed406b967f2b723bb422e8b4716aa2d0c5ac827588522d34223827518d63d5c57d404d920201f44a881e7022a25544a984f303da002497e84730b0601343248ca7075613ec7e694cb0b9a4c6ca5f819884bf2e545eb825f17b511ce2c18009000e0d7c2398da9009a1edc2528c8a88e7034c65b8c73270a33da0f6c4f312a6255408a858312a201f40f380d3120207b432491230c82014c02680f71196141c239852d2142372484f452d8c3a427c28cc36924b111ce06987b50a3211cc36c8ed32782474a28cd0a118e1141e34c895100fa079c06984290a0e1b245ac85190f6a3a3423d80d718e218141108d8e8a332d545a784290d1a2b1c5648acb14da398c5318c9b03ca2d1421187a1208d141e5ac8d050d1907b64aa895301a601f42798b4f022a160c004895103ce24042638251303a1394297852d194e01342f0909f0f6e1e3c0fa87ad1dda07b45aa8b4d070624a43f88b590f9e5e8413a8b8e83db254403e81e701a610a47da8b49213e2d643db878f03ae2d3435281ed0e690946280825089e7254c4aa81150b0601f40f380d312021c8c88c8e5d1196014c3248ca70106419c0128c1c859b20a4563425f977e2bb45c18bc919962c2a0cccb53168e2b545a68b55169e2bcc6658b44822b255403e81e72362097c48082cd0f56045465896eb1c0e24a43af88cb121a3b5208ac07d03ce0b343d591b104be034c480850709e6002c28c97df2d7e254c320864303ae06640fd8ec70af6045408b8eed0f5a0c4c5ac8257169a2d0c6198b288a33254403e81e704be0b34279800b2362141c00d80250f56254c2ac8519281238140c98c568a33034c03e825f059a079c27989530f5646c448097370a32190465088c901ea00d4afc868b1dce070c6b0451984be254403e81e723620b34279800b12a61eacb6385192b72034c035890108521a6436c8fa92246050c07a9809240e157c09383951dda1eb45ac8b4700b23b1c49a8d5b20c22b1a28cc00b12a201f40f387ab01a6045c49286430ebe3ea40c79809072913ce3d591b11202003498691230c82086cbef848109e5141e4a8807d03ce1eac48080d30376135c98691230c825f7c279c9530db1135e3d5800b110206f42b581ef18a21f04a4584a910f25f1c11a42cd92a201f40f391b104be034c48082cd12a6135c6618929022e190c324857b0b023ea400698091326427a26bc0d300fa2544166895303ce46c412f909f12a201f40f387b701a65bac4809409119611cc986856b03de21e4a4542cd84be254403e81e7120213cc03f96eb059a102426b44f3804a330cb2d42cd84be01f40f389012dd60b3426bc00d0b021f8a166c25f00fa5bac03f801b03ce240439795e3281253d401482cd12520c3c189850b0a0e239c474818f098a4aca166c07d00fe097c4a9807d12a2079c00589012dd6578ca7a8029059a5a5c3da84bd124a143a25ec55b1f9600c432342cd9202254403e81e701a65bac397940912a656e46a087ad168e2d345ac82cd00625f7c323447381a600bc7d48646859b3bb4214972308ba31ac5a44275973e2b9c77f8b3a84bf254403e81e701a6240413a892912aa097c07d802509aa3b5403f800d25fa1cbc20484fd183a0b32204c37517c50b364a880d300fa079c12f80fb09a61354006872f2e461174480827512a624a44aa8ed525fa5024adc95e30c7e18e42af80250706131c2148d411dda0f54b788035053207e41668b5910721b8cb7b8ac7158a2b345228a8312ee40449938b691f264da212fc0d312a2255403e81e70f6e1eac84f825f120209d4473895100fa079c3d587b70f6a24a41c180d312a62554214965b074a1354269807f001a4bf44bd83112bc650240c792eb090a1e447768839168e52a47c98b590dc62b1c5668a4512ee40447dc87f326d1097e480827511ce254403e81e70f561edc3da879312520e0c069895312aa131c214825f2cb60e9426a84d300fe003497e897b0622578ca04818f25d612143c88eed0f5a20e45ac86e3158e2b245668a451cc625dc80895fb2f423ee213ac95100fa079c069850101f61edc3d58831198609d447385190603255412fc95101a6427a07dc0fb097a46bc943419b89023e6207dc53110f2607401791b1305501f6480895101a610a42c385750cfa25544a9843308e638dc98780fb0bc6185447286112eae131c0cd89290fe201f4658882b00f601c488986991f5260243f0825f17ae2f6c5df8d5704df2e0ca0f8bd084bf5ca4a468ac515962a0c531842328de343203ec67d0aea240423980fb2eae066c49485011c6e18544a8825f2202135c03e425f92a211cc71b86110c2a0074472867d1202066c494857501f65d5c280883104e623a4137823b0fe2131c2f1930f0866254c4aa80d32c263e5c6d9825f1dda1eb48e48b59169a2d54bd08408833711cc71b86150c22)) (q (ReplayFast.packedGroup 6 0x79c33787b701a603ec029802500fe048208ac04503ce19bc3db96510242014c06981e7008a59440908581001601f48d8931b0cde1edc02381150c6e508474190310c39048697e840900190456022807d03ce46c43db83750cde034c00585810c82230c2b7944f0062426caaf972280fb0dd40f3931b0f6e19bc02386ff0c2e1c144ad8603003a34fca2b800d00a6190c32088c31d79014e06984d501f501161ba81e726361edc33780d3008e00242c182df008a1bfc30b870512b6180c75e86430c8a22fcb6284852e4501160698b5903ce014c00382df022a4b1c022953f00fa068c1ba866f008e10a409088dd16a62d345aa8b4f16ae5f2c389883d04f63a543528b4518ba2d22090c1e706ea19bc02380d3167e2a7c59e8b3b166a2cdc128883d18ba3bb45988a5104f5045602380d303ce19bc4ae965906ea01ac214838307ea550c84d8c5d28ee45cc489809f957229b45a98b471d4a2d5203ec05303ce4c6c2f187b7008e19bc416965906ea034c03584292be24d8418883832a7e0164b288121075a00a44ad8f252f060fd4200801d0972317425a8eed013e01f434c95eb02a2244c01a8ab909a628e4287864d2f76433203ed6591c2a20b4035807d2f7e131c5638ac51596143c51c8caf14c61934866967b0dea2e4c57580bd1745027e5ca8bbf174a2a845ee407daf7e2b146578a832cf61e0c41e8bd480a70dd40f3931b0f6e19bc0698047004e071402982df2be23194136895d0476185c00e4053838a008c01380d31d9a01fc07d8dcd2dd61c144ae404780fa011c610809f00a6061c1d18115038a0dd4af8831505be54f208ac07d008e30840298187074604bc4aa809f0cee25440f38901022a1ed40a2819903fe23942ed85d923663c1a0a2c35f05b61d4c84288cb0ef652ba08ac09f003601f40238c2100a6061c1d1812f12aa19dc4a881e701a6240408a8145119646c412f97e519fe2054a5796510c3a1e14368864a84bf014c023868100fa25440f38c21030e0e8c097890101a619dc4aa8115028a232c9a695e3013e56e43d68eed16aa2d1c0cc8b5904be1174a5f85590a5600cc411425f84ea2d0a0ccc0d30676097a0a2c0d3118e0b7497e82db0d2211d419d8144822b254403e8115008e014c33b809f033107fe08a807d008e30840298187074604bc4aa809f0cee19344a881e701a6240421486990d9a1b2401a81ff06be07f4a5782db0ea642120ffc25f0d1a2b1c5658a6d14c6326c0f284230dea135c5b5816115d1014e04f80470d0219dc3418c2112a201f40f380d312021eac391882b0eba070419e930d0036232c02997df03fe5c8c62284131ad9014e98680d300a6104c26d972280a74c34943800d00a6192a0ffcfa92fbe6024b91878b0826369c0ff418783da0c0410480470cee027c4a8807d169e2d54340843316a62d1c56a8b4d161e20f414d85f31aea42dc0c38ac726f22d220c3c1e70f6e15ec0c3912f08f618146af86c9308d027e4aa809e87971eac1e5433b81a63bb43d683aa825f23242c08583262a17ea04fc0470cee04bc3418c2112a201f40f380d31202027c27984b10f561c8c415875d1d5a35b420997232fbe136a14dc83d168a35d45a6409f813e011c33b812f12a201f40f380d305364b343db833d16b2034c19d8b52867b1c8cb20433b96aa3bb43d6925d158e29b47528b4685371eb40418eed0c124f4c0a288dd04a3111c59d414597ae135c5ed409f808e19dc09780d312a20df41bf836b0f5a020c9d28b5881070eac5ac404792a6011c03e81e701a62404097808306d609443a98145013e007c88c88cb0f6e07d492c800d194a5afc20d913e84a301f4023812f010613cc1b5895103ce034c46485810b0600340fd833d0672028c128895518d10946242829f2f210516041804700fa079c4808753013e232c16d8144813f0dac48080d3118e1cb48d8809f06760cf49c2829b2d150516041890100fa079c3a9804706d6034c88c814512aa23b412886412fbe44fa128c95104a203ea0a2c083120201f40f38753223200344658047025e13cc1b58d9117ea2394b069075194e32e40a244f386d6079c06989010af6255430492cd014e2fa41119253003e58343bc91188107011c097807d03ce2404041857b259a13cc3d587230c5210449f28c57032660da279c0d300fa011c041895512a2079c966812f16a62d5426bc4d710e22d1a26bcd530f5a29a45358c8715262d3c3f984d7088e237492e44d796de2efc585900d1705020e069895100fa011c097808309632d64239cb53168e2d345aa8b4f2f722d12223cb37165e2cf459a97b91659020e023895100fa079c2238955025e1edc69f837f01a624049d9872309ae232c17280530c920944041444792aa034c7768047025e25443d681ed07572d4c5a68b5516862bcc5a2883d24ba2b0493841ed81a62d62097c95100fa079c069890108525e8cc118de326e60d0c1b587ad2e9a0454776909f168e1cdc5a68b43161e2bcc5a48b5916aa2d4c026883d15922b3415886a5200a398c4bb86ee822b254403e81e70f6a15ec89780d7025d011e03e81e701a6240408a800912aa254c27981ed25fa11cc1d58375008e2d6462e8b43059b2d1c56a8b4d16523bfc5a4404da4ba2d4a023c95100fa079c0f683ab26360dd43db804d12aa034c480811512a6) (ReplayFast.packedGroup 6 0x4c6c0558575008e034c214819916ae25744308057022a02c43c6812f202902c60698eed03ae02c434c80f90f5a5d340908df5165104865b78b270aaa2ff207cceed1566321c7148aed174a2d045df85ed30c902c60eb80d3016219340cd97ee816315d42d591011d5d015e07d87b7008e034c92c837b03322574448805704421e1c26140578f6e011407d804701a649641bd819912ba224444685750a6e224caa6836901562d5c41c83432636598c214878d030e02c446181b9001a05f407c84a9024208d432685a703465fbc02b8ab93092021c4f5820716dd06e62ba80072ade5da422584a9037253846b78028816315d446580b1001a55bc2549516830f1edc02280fb008e034c92c837b12ba224c1b480ab16ae20e41a1931b08521a64090864d1dda1eb449d97ee8243034cb3185750b5216ac2548059046a5d340d1818707e22dbc59385550241061eba68186833303ec02287b724b20da41bd8343008e4c6cb3180ab01a610a414094e90ce6255c02c91012ed2190c34c97df30121b0435d821b2e9a07cc1499699095208d45ac81a30d1a061e56389df05ea2c3a07dc04524b20da41bd8343008e1edc055857501a603ec0c38199006a051405b878b0f12075c0f78475001a03e40ea86730d823aba0eac0d31dda1eb45a68b29168630cc5ac419b8f5a3bb47628ab882fb003407c857501a616a42d68f812d5601240be88cb0c5a0f540a8419988f21e3c11084c30a9e15444ae4145828a00d20c3c0fb008a1edc92c836906f60d0c98d80ab0aea011c0698429006607cc898948b117e06645ab895d057a0f540c382a109522a320ccc575050253a433991012b4503ee3db8045022a03ec0198294822b49641b4931b01561edc069823081f701143db925906d20dec1a18047263602ac2ba80d3085203ec5ab895d022a22fc396818722ba115433d82b4830f16b402c974d169e2d4c58787fb17d905168d888bf008e034c92c837b06d22d5c98d8575085202c434c8f6f272a16a43268c1f16b104561a185750f161e2410f811500621214097d699230904562ba803508fe3b6c3f892db2e9a16b402c8bed161d03ee14094e90ce644048ae94510c8502ae30a809f86fe4962022c1e7008a0dfc6f1809f008a0dfc0f387b701a6045407d80ab025e33941ec88c71de103ee3db803303e6522c3c7872d259a1212055c0d303ce011404f80fb015619bc0238429259a051207dc37f01f5051690a87ad169a3cdc5628ce31691045604f804503ce034c0238429107204544ab866f10c655340978145014b15ec30480a5255d051677692151f0a1b8a097c37f0f6e034c0fa85df0ade028c1b3863d1da63f3a08ac04506fe079c05580fb8c32496205bc53719bd027e0f380452f46011c4ac895b01a6027a055c0d3008e027e2399476808b00244ac8044810b321c371407f8f6e0da42b78c5d0ea6007403ed1a71aee09ac0e94045808e0114004895716ae5c8455c8ad5168e28e45a18b4d21622c3a004c04503ce034c0238085001201fc3dc8b5900fa2d5a03fc009008e59640228b0f169e2d1c56a8b55168a10dc2fa87a1169201942b0969d18250026042807f0b06002400380472cb201140f387b701a610a404f86030d7618046668b592f7a555c00e80ab1b7e5d343d683d5006a22fc0f982992f8e0a8492c823510720d0c0e9802700461394a3c864d01f62f1c5c98aeb17b22cfc5c080b719461e842fa8f3a81f71eb40358d2f2fde2d1c46e8ab9167a2cec59b83f71659027e02380d312b9021603f858303ce1edc1bd809f12b6045407d808504765e0c00e80350d9a44ba042c37b0b060024003804503ce1edc02381d3004e008c29c84e5010a5bac62e801d241e317c01a4115813e0dec03f8583000e01140f387b701a6011c84d81f505c655641199259256e074c29c84a481f7027c1bd807f0b06001c02281e70f6e011c3648483225e5ef4aa796ed003a04bc11d88bf2fc6074a04fc37b00fe160c0f380d300d6011c15d895b08060fe407d88bf118e3bc484d8c5d022a51dc8b9803521321b24b7686450c9a027cb8e40fb80fe160c0f387b701a603ec84d925918ba0c7c0979723006a173c07c8150825f034c023947722e659640f3806b0852120cb6287892dda20e4321864d2e3a20fc0ea41158d9a02c207dc7b705c660d2058c583001200c46e8407f808e2d5c069807f0016079c07d80b1022a2d64022895b00f904865fe8389040638ba08ac1e723621edc069952919ca00c4017887881f7002c8d887b72abe066cb88878d03ea0962058c0d300fe079c8d887b7016211d430e8519213502c63c681f5213501fe0f391b1008e01143db80d3085200342b581ef18a21e2c43c8293053e00bc03f80b108f602cc773909a8163011c06981e70f6e15ac0f7878b10f20a4c41c804528ee00748b99517047208d4c1a834306f6068c5a388fd16aa2d3c14d95be80ff079c00681ef23621edc03f860318f2333400e80b106d208e203fc1e70f6e46c400681ef0f1620e406980b312b63b9c5ac87ad1dda24cc56389eb2b9e01f691c8b48808b079c3db80d30cde4c6c1ba8045236201f403f97df063e5c8c30e84ad08ea515c006407f808a01fc02380d303ce19bc3db807d12ba46c41ba81150c8654f4090800b0b02192c461856f2be61424818909a80ff))) (q (q (ReplayFast.packedGroup 6 0x16dc4d091812a16066a0f7c04500ae011c41694e9019e183464541b9808e20b4022805729d2033c14080590c1a0e0cb2c805301a610a464588ed27d60d0c1b4924b03370b44ac640fb8ce6183435d84ab1916449202bc38301a6014c3498047105a596475980450b0e187c2148a5701f6015cb31891315762acc7318a87190e066c2fe81b92e5207543c987c7019e57eca1e930f0fa20294a70823d12ba0fd415f81770d321b2449880352f2a58ca0eac5fd11da074e1bd895c8373244c55d8a871cc62ae45368eb301a6187c5eb8bdb17a23ef45e4883b0f2a3b44a178c5b1df5066eb2c8eb32b921ff40cd81991791015e07d804701a6014c52b8383105a596475980450b0e187c21480572b921ff40cd8bc517922f04478986116f1066e466891315722aec5598a6d1bde398c5438c8703322f5c5ed8bd11f7a2fdca178513099906663528de681f7011c069805314ae20b4b2c8eb3008a594c5ee8bd5178e2f645e7879501f6068c0a2966306ea015caef95eb0f8e39c46078f1e828b011c0698bdd2ca6161c30f8429028a0664af5414597b22f3c3ca969317aa461c1fd8ac7158a2b246f78a831cc6144c0a24199808e2f645e7879501a62f74b498bd52ca6161c30f84290d3249a4a86845d149e344c53b8def15062a540a2cf711106152426640fb808e2f645e38053179e1e540698bdd2d26594c4169659008a161c30f842901f6015cb318c6714d2321c6368de719ce048634c845d2a1903ee5ec8bc7179e1e545ea8bdd14ae596475995df0ffa123c9bc8ac7158a29b46f78a830e86214423e405786ea034c2fe8c8b1b8e033c1cc8d8680a7011402380d308521edc05580570bfa1844306801d01f619bc1ba94572cb220b44ae920f022a051411d81a3038a53840298383061648fc213812116ae3bb40cc8b4f119a244c5598c872efa5efc3d095e48333066c0c68bc5176a421c0cc418d8e862334870412197ae2f245ee97d5193e2932029c05305be3a22029c121038a53842ba80d3001a014c0c6923f2596104c320980904390636a70857500f616940148bf50ab65a820a2c57501a60afc1ff94e102423f9410b830d1c220c5446192fd00a65d5a090c8c71d1246c208acd7707f2550a07dc0450156015c308801d0bfa1edc068837b01f207d43db804500ae17f430880ab003a03441bd80f903de075c4ac83dd0412011c0698eed022a08ec0d181d304a603ec5eb8aed164e2f245ee97d5168247141a4935913ce4f3207dc5fd01a63bb402396592cc6183430885e30852063407d8121037207543d08ad916e62cb4bbe8349028907567768ae3210e2e6cae08b37069224c40a2c091028906e65e98ae9178a57945d08b7f167a0d243898f330b72125453587468243183430885fd0bc6066c0908bd315d22f14af28ba1167a0d249ac8f3314d616e20cdcb7916fa36f4bbe41218bfa3bb43068429024220f40cd8bb5033338b45cd41218bfa3bb430686110bc610a45dc8ae7173e2cec0cc86a5012238b4c3293cd109224447a281210cca25920cdc83d26b229a461a8a6b190e2a0455d8a931d0a4924b3d89112fa61fdc142811112c90636b2c8bd5178e3a4c5ec95eb17021e846e54115808a015c2fe80d31dda1edc30880ab003a03441bd80f903ae011c4ac96590c1a0a8c08a818d17aa2f1c5ec95eb03722e020c6c0d3008e596408a96630c1a18442fe80fb031a066457083491669066630885fd03360d2457390db15c62b640cc8ae881f72c8c8608b1d16262c5c07d8b1a831b17f40698eed008e596430686110b0e10a40c690b917762ee45bb8bb50f420ba4bfe418d8bfa034c77680472cb218343088429031a066a0dcc7a11e3d066e59d8b37165a2cc459e8199907a03ea0c6c0d30242061eb8b93cc824327a44f689eb195e398c563977d1e7e04842a48daf110e1e84843412197a657944c18930822b17f4776860d0c222f6c5768b2717065f545a08bbf238a36bc1a49649279903e6959925081a3011405580570c22007430685fd008e034c06888e901f103ee3d08e2c81f31edc07d895c80fb1edc1b4807c81a3015c02280ab03ae07d430686110bfa178c02380d3085205f407c8187024203445888115164d034606980470bfa183409084290bc618440be80f9030e3bb4b3180d116de2da456b8b6316be1a940489865279a260c4f58ac71dc5034630685fd008e034c214818d13d227ac65780d08243105c5de40d1958e598c1c481211226348c1db80d10ff657020c6c2d1279a48948e2418782fa3bb4b318b3f16821dac59d8ad3166a2c3459b8b2d16622cac0588713109e21340b08bfd07122ae455e8abf2c62277c5228a6312ee0eec8d2915120761bd41f7922f1322199c4c0896703620954169818c82fb276c5698b0d06a62caa07dc239046e4acc16081d281f3011c069860d0bfa10a407d8b3f0ed62c3459580b101f22ff207dc5fd01a63bb4023860d085203ec097817d17ba04848e293ca82fb0b44ba38b6d15ae2d8c5af80911b7205166f993cc825f2c441db8b2681f73bb407d8df505a22c44592811595a22c5c2b38b1a81f72dbc5938bdd177e0e2469640b1966a29445984057808a02ac02380d3263649641bd80fb00ae22fc058895d050253a433996d28163218c430814480af03ec41c80450f6e49641b4837b0686) (ReplayFast.packedGroup 6 0x52ec3308b1706ba508c58942a190ce363a131d6bf04c50a564098b5523c20a540f385750c2a09ba14ac049103a079c2ba94e1052a178c86b829fa2f62d1214ac8191026012440e94e1052a0a7cc0c9124853f2d440698b590aea449c069829b10822ef4af582a0852b207405a94e10aea034c40c8813009247840199127090e0a5414f8bdd177a57ac5e791b705432e8c5c0882f2666265214fcb510aea2074a70912701a6012414dcb59168a2d344788b48852b15d448385fd2b5a280c88a976083f31b6c006416ba6ce0c3a05ac575120e1384224911e8093207433a890723c2206439280b50b0603dc3228e5d119601244ad87030752049a05ac81d0cea241c39280b5001a16049b684e128a23b5c0f387ab05325d1205ac0d323c2206c14a81f905ba070c98e837706e20d7c1ea80b503ce01ec14040b583860b74483872511961eac34589750aea0a7c87c80b5051205ac0a84295903a19d448391e110361c945ef80f50502079c3d58a7b119618fc14d88672a225afa0fcc81d0cea478439282950aea15ec0f387ab053e190c26f87d70fc239a480781f90c2e063c01a8d5b02d65eb214fc9070d821af431c829b806a53e4ba24295903a19d448391e10c921914bd993170fae1a6435d8035188e07e40f3860f052a0a020fcc00b03f20e5214ac059103a19d4bd980d31032204c3f88081224e53a4b4c900f12b62d645878ccf2b925f046aa87ad02fa2b1c5f689eb2b9d0a2601a88671aa100fe45c85e708ce237c2b18a4314ee49f435685c1264a1dcc358803f06320a247544293869617c447086570ac601ac1c482d11cce246c0f98ab900ce017c51c899927061c6c86a4285814e0dac00f874d1afe583213ac4fd1c0d09be03b867f0b55097e5ec88f52942034c5d7413f80f20ddc30a801f1f6e389c701813f04be07fc05c925b05be11448ee8d37062107fe2b981fe84bf380c1bb86151c4e04fc5f095830171095603c8c2884a3029c8ce42438ae655a481f4237a2ba08da11ec6531ef108de7bb92db0fc9081e1a58206846730ac97742318c461884081840b1819087e12181e6843b43b42278923196201dc2d842178c2a011c33e914b00ee1dda103c38905a238c2101c7b5213a02dc05091b083ff0ddc304932d1b561c2471341f399ea0bc20f6c13107123d0a0eac00b090235220e2d3df1ccd06e63da8cdf129a2524625419b8f6a11ec66f878d107246320a7c36b014e053c4648d3b17d5053e1b58609207e2fa4241819b029e06e44638564833721cc0cd41b98c122fa4241903f029e159462682e105c60e820cdd55f0bae3b9a0ccc903278505ce32784370f4a32d20a2c60928c2079c0528045023205ca090c1a3234d01ce05681d480af079c47687930aea011c069842912e2359c3dd87df00ae16a4326807317ae2f745e88b83177e2f6c59387f50a9247c4090407383ce15d447687df0b52193402380d312e21eec4ae8d67155e007c02b87932e5201cc5a6817729b21a64c0c943d078a2fa470d836308ba054c0eb814518223a44b8e41458f7610a45598abd190e298cbaa86f711b2406a039c1e70aea1f7c2d4864d0f761e4c023842900e62eec5db8bbd177212cc58d87f5156a29da039c0d32c661eecb9481e70aea1f7c2d494e104a616b402c864d07ba1e4c023842900e62f4c5ea8bcb160a40bc59d8b7d164223c41a381e105a223445cf962d1bea412ca1e8391077e0ef440480bb183625ac35489bb02c65462039c7bb2e521934023842900e61eec3c98bcf179a406c58f87f502432344825407381a658cc3dd8793085201cc61e8ac9028a5d52039c71901a658ccb9481e7008e10a4b7c97fb10ea234422e807320861fd471140738d321a94a868ddc80af079c2ba88ed0fbe16a4a7085ad008e034c02b87bb12ba2abc3c981ed00e60e640e597292f9e0c346d9876305ba58cc0bb8b550fe2003434c8ec32f7e11745638ac91bde398c88b88832bf621d480d405783ce25c402b89570f9103ee308885c80af255c022c053008a011c06984292cb220b402b87930f8e033ca748a5701f6227c7f381212e5226846d88a91190e461c0a2c69902ed04865e488cd17b903ee069804729d2295cb2c8429028a03ec3fe930f0c9a244455c8abb156637bc7318c8702422f5c5ed8bd11c2e2e0a090d6592e522684afd8db1179a3c44090887481f7596475981c52e5226843998e2d1799015e02380452cb2014c069842900ae0d0c1ba837b06d2598c9f5958d2c660b440cc828129d203ec02c84270ffa2fb40cd4199808e034c0e98057808e0114b2c805301a606e452b81d52b921ff402b9663028a23b430881c5033226845638def03e62f144788bc083e75ca48aa414581a6011c52b96591d6605145e341ef88c644aa0e2cbd704de2f6a02bc0572346034c023804503720754416805312ba322cc30861303de36cc16d81c5061e0e74a7085a500e6003426a96a113ea3f2cb0341ef803a20b42ba8525038a53840f788590b5e44a4006802909aa5a847e5855b2dfe190a0f7c5750b4a4574965939d0c8106e6022860d11d9066eb2c8eb317ba2f545e38bd92d262f3c3ca83fb1a2616dc8c0405781a6011c029804500ae20b4a7480cf01f61ff4ae484272cb23acc21481b917ba2f545e38bd92d262f3c3ca81ef2cc64fac1fd8d13290e)) (q (ReplayFast.packedGroup 6 0x4c2418f8b470ffe163218fd30900d628e455c8e7f16ad0c76409881b00de0af417e8371061a1c94afb80b90036240c465831d11d23fac18f433b8ec2109c22195a1001a28e49b58ab9070604f45ab431f91d224fc99486d5073d0c7639295f70172006c15e806f1206232ca9b894711d221b43ec93291a36081418cc1a117d50bf639295f70172006c15e806f1206232c40d8813263a23b44a7911d0eb62fac4a682e90c3a0c3425f841d091a3f1417e430d8ab214a417ed64f2a6d0ba67bf8aa681730af4392806f1206232cafb8049103a478440d881910261fc44a6807506de0ddca038f552d6e23b49298fd12d5a35cc035930900a22d5c05c8f9b1ef624440a58abb128e398c41c9824857b1c940378903119657dc40e835f1eaa4474654932300a2003421082bd079e4a1417e42bd9206092c01a886b0fdd0aee474870c83cb2c2457c92f115f9074e0358bcf16722d9c5c687eb1a42518a038c79d1d3d01be40c8049294a478440d88130fe201bc03d8b5900e242cc1b88c652e26232416d8d67062a58cc7e896ad0eb616bc7c0864d0d12178c2fe8ff116ae5f045638ac5148a37bc65789111146229475395ff1ff207846fe877310822512038c06f0092478440c88130e4a01c416d90f10c1a2572038c07112b9065e731982480e31eb45ac807b294a1fc4344860d0e0e074c2d8917d05862d5c3ad94ef070601c44518b510f5a58cc0cb8ac72dc624ca0cbd6ad1bde2d545a48b4510824c92038c13d1566321c5a59297169101be40c8049294a204c3f8806b00de0b6cb1980710f5a065c5ac41d386ea072497c8619155d01c640c8b57103631941b8806f05b60b3c03588190092529440987f10e4a01c43c987bd0f7e1d5c06a831500b2256c9848911157a32640e98e33177e2e540f2859083a75294035930912222ae4b1981d316062bfc5838af915ee0c2c81441d3965237bc51c963300d6529498489111566321cbe0877d25ae164493988b7057501c663283712c6601aca5288ed12b6178c984891115722acc64381d300e25f040c586091ec62aa415e96ad00b20c540d182110616054417494c90d3e2eaa185caff0d3e2bf2174c1e102a10846570869f15bd074e51c85e318ca0dc4b19806b17b638cc5e88b41172a164402c9713062a2c2c0d1879d03c2054457684110c363fc4a90415193d627341a78211017e0c82037c06b10320124a52881d23c2206c40987f10e4a57dc0e98f5511da4c742f1875b02a231941b7895b061e4c2402c806f0b922d5c4888ab914720af47198a0e857b4c24a52806b12222acc6438ab91bde28e4b1980712f823d8c3be8aa92d5a164493988b720ee0aee8498baf108237f20a8c1d311da178c089895d1c9e05445ec8bdd17462f3c5d88f1517010546afb81d312ba393cb5688ed0c32044c31d81a30bc6447403581510b924c8c0378087061e0e0c09e8ab9139a29145a582bb1ff2465c58542bb85762bb48f98b8285774a945ce8ba124224a941588b5e82a3572403594a50f5a05445ac41d380d652941b8835f0f5a2d64b19819796ae05460cb812282871fac5c64123adca34ba071c8411a4101c69848ff10c765294be09375168d012640e80d3009201c407181f91965038e0388049120e034c40e91e110261c940a887ab03f2574418082bb01c60dc49e9911d261a003474084e12d9e074c89f861d003e3e6c36f81430246037a15dc0d31032204c024895c83f3241c3928575016a3dfc0fc41d3920e1604af641518af603de483872501821384af68481303235c4ba240c1920e1c944ba86db25f501c63928295018215d440e80b525c25384024890701a647843d5912711960c0453d82e501ee01c49c885ab2b5a0ba436f40c190322d5c39287f11032034c02482bb052a1eac5a680c101ea01acb2289072f962d1c5878ad5122217cc0328ab91472362c2c7855f0ea640e207acb5716b22ca45a38ad52f962c3ca5d85f300ca2ae451c89df0b1e42d475c40c18fe2206402480d310260a5415d8b4d0e4a20743d583012c8a241c8f08e79006a03d40e985e3057a18749a9857b12ea1b3416795ed0c96191462b800d1b4e1f5c326811f0346013ca45815103ae0ec40608bdd17262c9459f8aeb1f220d2446e8caa818301ac4888ab913be2ca40608b9515da3ae459340c180d6244455e8a63157227ac51c830b063a0c9456a834901822c8c9148b12861722b446e976c857b204c40c80d300920a540e98725103a1eac18087f105762d3473c80352d9e0af4302830b16ad074e0e9925886172d64b2297c92b725eec0358911157a298c55c8eed168e2d24a2f8ad4857b07d41b087b885770a5440c881300920af415d8b4c857b034cbd1895c85770aec14a881910260124483881d0e4a1eac15e83012bf200d414c97c72e8a20dc27098368603241c26f8867215a5afa15ecb5501a602945ac8b57169201acb2286a5168e5f2c5a28e4d21190aee14a8819102601243f882bb057a2d5a174d1e101ea241c64486450fae362480742c1920e137c0b442bd81a62d640248b4d168e19843f8881901a65914024881300d634d455e8a63157228e440d881d25ee241c3928737028a2d549b990251a7e232c16782bd16e64ee446d92c3081a511215ecabd14c615249618b488577034c5918b27164a2c6c58a814526e6) (q (ReplayFast.packedGroup 6 0x47840c58609129e23a43a683a90321062e08f8317009e2534481806f0092206440987f10e4a092c4a78b552d5a01ac0c583151745062e5aa96ad2612065c5a6861d2612062c194892b1546178c035869b1e362ae451c8a452f32568421382e883172f3c5c9833b1761047e18b881900922534027930900de204c3f8894f023e34ac0c58b5506d6503c1868bcf17262ec45de8ba3067708b4ae1430dad5a2d54035830d062b2e645cb8afb16e62d7c78d82b106290c36b5688ed16aa4c240358197169a0c3445488df12222c0c80d9806861b007c984830d06532bf458c8b7505624b0418acef91b5d0c36035869b1e362ae45228d45252a016404380e4832f2d8419d8b5c83172534027811f1a56204c40c894f00924c2403787f10036045c0ce81970522062c17fc2ff16c22b5c5b18af5135a2d6a17fc2570fa64b041c48ab9157a2afc51c8a6312ee600c6ed8ae115be48ac56c41978092240c027811f032e092e2c28c46832f1ef44a6890300de20744098725206e1224019886b1faa092c4a387ef22a613ec261411f929e013c4a6806f0092478440d88191026047c12d940f0f7a15fc040801b1192157c984868f00d61fc41d490e700624ab473593f12a22131441c8427032e0bf47bd97e905ba2ae455f8a3912ee50c4c01858d0b2a030c5688ae9159e5a1c56b42fd977a2db40b08aea832f4c245ab825700d65fa416e8ab915762afc51c8e6312ee50c4c0197ab0b1a17cc5748acf2d522b5a08fc903129e2064024894d009e1a3c03791e10e4a232c88a83a905c6003408f90370f7a239c14281918102439c01783d1015e3ffa08fc755082623b419485dc809f240c8f08725009e047c9fb85730bfa0b840c8411f809e036408f8615032d0ba64729036823f013c48191e10e4a047c465911503233e041718f5a823f204c4a68819009e253c06c806f009247843f88579023e1d542cd859f11da0dac08b818b03220ea449c82e907a2439a174c8c91206251c1a095110a5e267a08fc04f129e036400f894d23c2047c03b836b2405047e027894f1026253406c806f009220643f8811e85bf250ca568b7483235ab40c8419da1c62daa0cbc813129a01bc02488190fe2253c08fc117023e062a0c8c8391ef65fa40c8819716462c6458f8aef15a226b4589419791a2065c09e419197762c6c57f928116c5047e558811e83172f645e78bb116122ef45c089ad15d5047e08f8a5d195e0b7a08fcb4b15aa2d3434d946681b3503c3de8611089e006c8e78f12809f2534481806f0092206c4098725129e013c3de8611089e3c4c81b87610ae615dc0c8830d0976523c24685350fdd013e481804923c2206c39280d927ee15cc2fe8f81233a1124027800d112a0674a47886f0fdd03664a7894d00de012440c88130fe22d5406c8ba317322e7458b8afb1ee62dcc5af854900e23be496040d9902620648f0804900de25344a7818b00ee56d400f87f1023e036404395af07520af40938ab90c9a0b7e5ab82dd9ef65fa448b42bd948a2d145a685eb252a2d2a08fc81310324784024806f129a253c0c5861516aa01dcb5687f102a6047c2d8875511da0d0c5878b572fd2234409e8ab915762afc5228e6312ee2d145a697a520b6152457e8e9f16c1062e3f881172046037c58782e92fd2234455c813c822f2e845cc903316bd037ea8d8b6c81bb2ddc5ba8ad9165a2d6c32980db8bda126206cc0770c2a038205cd5b51d4e5e742df8d8501222b62037c06f129a02e206ac6891dad02e605c82db00de20748f0872501aa0dd413e81c925f22abc87d87bf0316037406c80db062a45043b081172dce23cc436886b120a00d206ac0b905ba0b7c00682db119201bc8f0881301aa01ec22485ad0b5e178c30a86110c9a253c5aa84eb16a1035605c806f0092478440c88130fe21c9415e8b5506ee501c00f82fd01aa253c5a482db26122d1c81296ad003e01d4347806b05fe037c0a98b57063a2d8419dcb630d36495a18ece7f195e2d346c08b4481bf049cad780de85ff0b6c18f95b500ea4c240358383023a0bfc5ab813d01be1d8455c8087084e2914ad09235169903561bb91e100ea035408e8d6285fb0ddc8f080750c12494c074811d01a90af640c804901720b7416f800d05b60b3c037881b10261fc400d82bd129e0c345aa82fd063a077c5a180bf168d0c762219080817f0b1418f930900d62bcc5ab8e7f15722d2c5a88ad5169a27344f585630f3a23840f085f31bbe0c8405f859085fb2d5498487bd168e4b5c27586e4858b3e4c56b8af5069e2caa15bcb8d056e2e2215ec94f2b722d1c5a482bd169a2ca45ab8ad52c022d0a15ecb49169a1a6c5a540b98172239c7aa40b981720af4392806f1206232c2af95f70092478440c88130fe20bf41a18371063a0cec16281c30e9e53bc2b9838316aa2d5c7bd82e9152a2ae409e89171146229cc268b4516a22d34329854900e22bf2174d5b5148a2d345a28b4916a217ac19e42c59196157c5f582e92b6a01ac98495b9058a3dec4888ab9148a2d345a28b4916a20cf623391d4832f065c55d433b929a01ba18ec06f129a0bf41b887252bee02e400d82bd00de240c465855f0092478440d881910261fc4186831d2c9e0cf42f186050c224ec40358b4726120cec3ad93cf097d0cf600d87f1265213149fb842700d6) (ReplayFast.packedGroup 6 0x4152071cab914724c24a5280ff06d6038c4ae816f1c3603a4695805924e5038e5aa8abd14c62acc6438ab9148a178c30495c929663fc486c89310516321407e908f23fe433c8854051809e2d6201cc03900a202843f8806f1032013c01c805112b61ef4392962901e901c631d8bb1167e2e4cae78aeb174627bc04885e90d5e26fa028c03912b601c4027963310320124a52806f102601445ee8b25179e2cfc58491b701c50146027881910265ab40389633009252940378051114623445938b1f21864d0cbfd4051809e206440996ad00e200e41ee96330092529403787f100a2045c49a8ac7158a2b244f58caf1cc604bc58d8bb7166a2bfc1689018825f3c6c5d78bab024744d45ba4117809218c207ecabd14c65c0a028c05117b901c640980fd00e200e4027963300922064a52895b26122d440c28b4c81fb00e4b1480710072013c03787bd10321fc4392895b01eb03d45a64071807201c4050c7bd0c22113c78996290ae6006c8e740718072013cb1988190092529403791e101fe204c3f896ad12b62d645ab807115762acc7318c872f8204ec497830b16aa44ec83f8b4c80e32d345a58f1b11a22c3a028d4a517b62c9c5858b831f5a0a0c5df403990320124027806f10261fc402896ad00721eb4b1994a5273e01c4050908916ce2c4457a8b2b01c70b441a3847681432d54038963301422c345788b3901c3210494040a1acee02141468b1e810b23447b28e8b07122acc0439631190e1a644998c6301c501c6b19968880735ab4b1994a516aa00e49cf8071164e2ecc5858b4116de2e541a3882480e358cc9cf94a500e202145998b0d15e22cbca1f8824810b52940389677010a430c42082d11606050c1054085a94a01c4b3b806b1a5e050c1d7828c80e301ac8448b61060a34ba01cc06b2c6652940508039017e01c4b488055108202145ae8af516562d6c18292f103c2412c55c8491306100e601c80bfafc22f7201cc0a12c66529403880392d2102860978b0c8073210402a806b010a2d7457a8b2b05260c14978879d077a0b440f0834728ca510c8258ab90e3a1c6c8d58a3913d6258c2ca80392799021642083b72d0e2bc2038c06b2c662f445938bb316162d045b78e33172a195c3ce82d127de0ed494083b32886017c421906480a31fc44098819009201bc02791e100e201445aa4071889e359c30883811a962572028cb5916ae5fa43d69633294a01ac5a3891302461fac55988410109013e03780491036206440987f10e4a240c4a6804f00d64c2402880bf2e9a01c44768343129e2d1c18f8b0f16ae2d547bd97e903e6068c3b08b4d084e3b3c5a48b5101be02843ce8af281bf1d8462b93fb1d6d028602880bf00e2253c409806f11da0e044a68819161e2d5cbf487f10092013c98482dd06862d1c035831f169a1c94ba68f7b03e6068c3b084271d9e2d2455e8a631576398c5f6805907521a3c48191e11036110c06f8033005e21b4271839f0fde232c1248297112a0b944a384a901421a6407081530dea31bc41c80490be22d14221890310361c94019802f09c60e7c3f788cb049206d417240df9206081476080df128e0f4c8f38141024d037e43587d9006a181c464831880e302fc028881900922534027890300de478407f88130fe21c944a787bd0f265d349848b0f168e2d5cbf482dd1572277c4e18b4d04be01c406f80fd0b66045c2f88b4480e31584149905320ee4c2403580bb16aa077c2b18b9300e22e220efd30900d62ec45d3807183be01c2149cb610ac62d720efc24b15762afc731897703be59dc19582b11d3e1bc475a4117822e2d320d2ca39034a06ac216411796aa1ef43c9811704bf1ef458f8b6720364b0477c9266822f02ec00f806b00e22d845888b5d15ea2cac5ad8f1b11ea0d1c0f088e10a922ae4a21824f0ed228e438e871b055a4e0c8658c0c80e301ac1258ab915762af455f8a3913be27ac7318a6312ee077cb3b88e100d601c49168b1315ee478c158881e80e323842a48db11b5e01c437986fb10860f8c5778afd15f21a84865900081fb4c2407e82570522232c167942b022e2f645848bbd17022db43b68aea822f0a4412b930900d60adc15e8b45022e097c5918b07167a2dac1498bae857b2c6c5708b6300ca0d6208bc25700d62d142a4811716c22c440c5cf1b19d61b1208bc7d32582495455d8e631f8d037e3de90252612239c08b818b01be0a4417f819c831740949848b55061a06445c94117a04a2e8c1868116823f4094984811f0315065e0cb8b5e84974b0478d8b1883bf2bc48068b2c831701ac5e78b1f171a2d9c8ec92c0823f4094984806b23f60644ad09257146a28e468c8ab92582418a05fc051103201244a6804f2612240c03788130fe21c942f1811f0316182407e88cb059e253c15b8b55168602fc0ef418b823e0144027894d00de012440c88130fe2062a0c8cbcf17622ef45d1822d1701062e5aa96ad0bc64c24035894f063e2d1c5a4819716ae56d416e8ab915762af450f82bd1cc6298c5a28b4d1bf216ec2a4917f1b5e127cbb3831c823f253c495804f0c0a2a8c30d8051103201244a6806f10261fc40ce93092e9a0c7c5a38b43017e6012028c049009e240c0378725023e062c3de8605049640dc221800d05c6232c02888e92645062e08f881900922534027868f00de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c587812f82fa01ac15e87bf04122d5409d824b025e2ae451c942c827701ac5b08293031504be035824b15722aec55f8a391cc625dc8588adf20a62b4c47a85d311c20b443ed81a32886017c3b0895f084e365c157858d0de21da208bc031168d03765b0925515bd036698487bf095601aca52891115722aec55e8a391cc6298c4ae837b1ec650ac3ee80d9164e2ecc5769143177d0366a15806b01ea02142b192732eda0194861823d163502165d78bab174e2dd44209348809f20645ab806f0072180c28d87bf095600c44ad80490fe201acbf4813d1e922ae2018c0390f7e01bc02491e11036204c392804f0062021425585fd287a146c224919d01b201cc344917d0a6652d4363950c81b3240c9fb92131129021601c9141006200e4027806f0092478440c88130fe203744ad86890c1a16ac28d894d00b205f4a5280d92e9a2d645f68b4b010a15a458b40dd8072013c03780491032204c3f881170a36178c06e894f294a0364091c12f17b62f345d78b7f17422eec9c58f31024504be7f895c9027604bc329812315662af46438a630de615245bd8e35170504ee7f88ba7176e2ddc5cc899b177d037601c81170a36178c027806f0092206440987f1033a2d3406e8b4b0ad21a6c09d8141168904ee52f8a5d148a32bcba7865305b9045e01c804f00de01248f080ff1032204c3f895b5022e178c09d817d033a2d3406e80b916322ec45d58b3316ea059c5b08adf05a215241c4816108be456466289ff14be19941da83ef1b1a4b7206ecba3162e3dcc5b98add16be15247dd40b98ad21a6c05c8a4514be050406e8b8082831a6c2a4922b0df2194c17e413b822e178c01c804f0092204c4a7813b17762e9c5db8b7717323c545df413b902620640248039009e253c06c8ff1294a045c2f1806f0fe204bc0918ab915662914643813b174a407c4e7413bab6a204cbe0412f975e2ecc5d58b7511e22e5a091cf1b11a22c8c5938b1f16263c5458b4117ab6a00e4027806f0092206440987f1022e51cc4a794a51fe203644688b592f822b146578eb0822f2d344098819009201bc0ce8039009e1fc4ada8b571692045c0588b28822f2c445b38b5b16c2234423386530d3647e2058cb4b053e2b543298569093100c601c804f0f7e01bc024881d23c2206c40c88130fe21c942af85730af215dc8a0800d037a1d8421385990b3e166c28d8aaf2b6a0d0c1bd8117129a06740188bcf167e2e045de8aeb17461524233879b0bee024489c40318abe00c458c8b0d16262c6c58b8b1115a2194c2fb849880630674ada801d11a20ea4bf490e7027a00c40178ab927e20b244f58a451bde08d40eb9511169a20e40c38b39165a2cc4058879b22dd045e01c87bf0e4a15e42bb800d037a1d842cc8aaf06f6146c8a085730abe013c03780491032204c3f894a501b22d64042d5b501c62c5c5988ba116be0edc04240e381c61abc7c48b1881c756d4a1b8ac7158a291465780b901c617bc5898bfd16b5038e5688bfd15ad03665ec8bdd179e2ec45c08aeb174601462f78f14809f1efc9908f128073478401c80e102461a2402780d90ae6182a027c81916ae204c8f08049009e00e4070812301c6206402894a500de20743f8812f0ae6035409d8116825f2d249cd812e822f001c30686890ae645f408b83d72a1a54b408d8527057504ee01c82e10e4a204c8f08049009e0384091868901c6206402894a500de1fc434c812f022e4c3c36386c30eb64674a7c832f034104bebf496ad2b922d24be08ac7158a37bc657813d1146234458f90c31a222c4a091c0e310262064027895c81c7204c40c91e1009e00e4070836512b6028408b80e316ad045e2b985fd1f021d5447640e396a20a6c5aa40e190322d5c02888190092013ca52806f10261fc40708b2316322c7c8618aef162a4bc446c8abb1566398c64396a912622c4434f945481c301ac0288039009e01bc024881910261fc439280e1281e1ef45a3812301c62c1c5748baf1fb201941aa865725e2342455c85e31472277c674859506ca109c5b581170ec1048e035909317562c0c0a18ae525e201941aa8ab91472277c2ca88f7084e256c3b08b67022f068c91340e38f7a503c035804923c203fc40c87f10e4a23644208fd901c60d0c1b281170f3a2bf40f28acf15ea195c55c8065071228e44ef82ef216a165208bc84111b2503c00d806b294a045c7b2838925022ae45598efd1df62bf45678a39190e195c0328595234224cc27783bb25b9045e42088d90f7a503c03594a501c60d9456b8b6100ca195c9788d0920962ae42f4853b14722d7c9c0908081c71ef4a528f631c9e34ac7f8930926ea24c2070cb4710265ab400f806b00a200e440c8049009e52948f087f101c6038408b865725e22ae455d8ab3148a398c643812f16aa2bcc4208122825f2dec572836b0c3205c470d80e7173a021c2f392a482470c5c9408885054e048c4ad8b66824723648d08d2f126204ec1e04117975e2bf45d588412502256c5b040e18fe2204c40c91e10092013c01c8051003e5ab407194a500ca03846848b4a81c35ab42fa895b16fe2dec57b80e116b5038e03594a52612244455c8abb1472398c07180bb00ca50ac9398117175d038e03594a52612244455e8a631576398c07a8b5501c6045e5d58123174d03d656c8ae10422) (ReplayFast.packedGroup 6 0x17e466686bb0ce65f0cb5c42918aae149c3618e5a851b2a545488def190e38646e7845d0d32396a145c5fd0db10a163bd81fb220e232a0e3c711038d0a0e9bb90a915fd09be4668c7c84d3238c475425f91aa10ea0cfc34b033d07b646881ec84b70a7c275424b862e1a1a124cfa3183d09060a7828484670d14119419b91ba066a11ac8d104d108be46e8c32842305f4c24420b919e3932103c8d12539081646e8ffc83e70d3422f41e591aa5d020efc2b328d5074e46a820683a323440f941b3868a06ca0e3c8df1f3d07163888512837b08247df41b591ba3b2a0d0d6432f81067646e8df4832f1c4453a41919b4e3e0a0b9c8d302e5062e8838ed6830f15d488f417191ba41f20b7c3511a99059e468941a828723449f7413d91a640aa09dc8d91451035688380d482730d4c913413391c230ba097c8db2569048e4688800823f15d488741178af63ab207ec8d31d7d03d62bd8d3e81c7233c0e840dd8f2a548a06cc57504dd02fe2be85708167236c96c40998b020cca042cbeb1e31020616d918e80e315dc868406fa4164c32036d56b1b4d0036036800c806f00dc0064007800e02ca02ac3570ed900fe1a680650fb500e6327822e805f01248f080ff103a206440987f10e4a1f2c03780390062013c01f8085294a57240178b25179e2ec45c98ba317ba46dc35792d9158e291493e8b810c2e256c28d8b6d017e2cfc0e38071010e05c478e402fa94a01ac3df808116aa18641bf895b2f0205c4958802f003202640d18761084e01545d996db172a2dbc32b91d917f90156ae494a503a6210406c8bfd1566321c49983b721d2015206cc06b01b90266a52806b0132074c42080d901bb2cac5b08b5f060a1abca3240d997fa2ae455989df190e50048748b32813301ac5d98b41172a2dbc32b82d1068a0712017d331005e0b246bd953881035724a52806b0102185c4ad851b16aa4ac404c80d917662d045d28aed16de0b4451e40d983a6210406c8b2b15ae2d845af830512f103665fe8ab3190e24cc1db9239166102665ca8b2f2c422d72040d4a50f7e020428d895b0bc602645c88b8d26962e1a04cc09901b22d545768ad915ca3c5456f40d98132572431d806b01ba195c06c8911164e2ae451c8d2681bb2c645b0838917fa0d4ca7e8ab881b3195c3578d0926ea0194861893081332c5c5cb8ba515ba01946844081ab92529431d806b013202044ad8b552562074c0718b5f10822b7459883b7071202f6630893281332e545c68b8515b62dc42f78330810318ec5e88bb3174a195c04040858e4a1fc4409881923c203fc024806f007200c43e5804f129a00fa040cb2716822e0c5768d2708ce28d468c8ede807f4c2431d806b01022d5401f88b5010a026458c8bb117562e9c5b08b9701ba092c2f290fb15722aec5ba8a391cc603d49004099969a23d4592819117462db405e8098810b2e4c47a8b86807f02045aa930900d600fc5c98b8d170e2d745c48b8512221a6c55e91fb14c643ecadc8e0115b500fe0408b55261218ec03587bf010a02f44888ab9157632bc51c89df1cc6036405d90fb032e40942c684270ec2068c07e80f5174e2c6c5db8b7728020e244ce879b007d03d6353869b0d462eac07a8b7481fb2e5c5ce8b9916e61a8434e80f58f364e0c96e8dae81b318ec03595b90b22310c1ae8d8b15ba0d746c5869b15bd02f65d88bbd0d362e8a042c08116aa4c24035808512222c940c88bbd17462db404cd0fb2c1502160408b55261218ec55c8a3901320214592819121f6147a04ccabd14c62ae4522863b2b6a34ac04c940f21b237ec5b988df16f5026655e8a63157228e447b88df08a5021655c8a45147202045aa93090c7601ac0428d2b0b22026458d90d900ca43ec57040998c7601ac55c8a391a5616442c68317157a298c5598a07148a1bcc27a8dfb0a820264a07819716e62dec5ba90df227a0b7c120862281332ae451c858d157a298c27a86f50b222acc5038a45242e114c8c88623252a437c89e80bd099e04cc04c89a31455021655c8a45261218ec06c808516a9036686c8b3521f630b2042cabd14c62ae452293090e6e37ec04290fb2c9604bc1754085948a28e49848197165a40945b9811f16262decaa982d10d2e432c89e871d142502063df837b129e5294984806b11da178c0408b55010a2e4c9858190810b2d54ae481231222451c5598ae515be2b745768c87145102067f895c9294a4c2431d806b017602144888ab3190e2d340408b91172a38d45c64085ab921d2c6128a0a81033fc4ae48ab901fa28e405e9772809f00c403580390f7e01bc02491e101fe207440c88130fe21c94255804f2612045c06c851b06d2178c3028e7f1ef62ae455d8abd1472398c5318081129e1f7407a80850ac649cc47b8c4122862c8c5938b13081e217a042c085176503d607a8aec810301ac98480ff0956045c12d8f7b003a0da4347895d05220ea458797e91206232c16782e3169a0204873813b005e0f4436a82c9128e08ec41c81a303e60d4c5aa8ad915be1e6c1ef4117a6122f645928bb117262ef457585630be6450c51a8a3f191a321c4d7897714ba045c4a78b6d05fa1fb41a988bd247a1bec30293bf02721a742a38b3f25ba3ad208bd6530916282a06cc819009200c4027930900721efc255806f10261fc439280d9129e)) (q (ReplayFast.packedGroup 6 0x2ff455c8abd14c6287c4f583890dc2233439b87b7062a03445aa85490f423bec41c948b0f1233940eb845d16525d348ad8345244a02ac5ac8ad501a62ab425740d1968a2ae44f58a390dc21cdc0688b4b0ca60bfc07e829f25762d1a068c7b707ba2c3c06980d116b227cc8cf8b292e9a075c1a2922485ff2ae455e8a631472194c07e8b4701562b540b082ff0de90c565a28ab9157e25dc55e8a6314722d5c587838907ba1cdc395872f00a62d2c32980fd168e02ac56a801d1ebe42a403e8b550627252c3d64311969a2d142f58b570e462d3c3958b530ff610a4188866f161e2ff455c8abd1472298c0298b4b0d36194c37a80fd02c22d1c0558ad486231c8c5a788cd0e562d4c3fd842915e63e54180830d82022c3a180c4f117f90bde4a982af96ae59140698f7a835f2634529867082d31fc42a4848f10fa079c0b48ad5095e2d0c4aa8b5728721fd439187ab16a6579c3ae89072cbd05a62bd80a50c1200d424185d881eb1aa434e807598aa2d6201bc5f10f4210dc40382af1e762a4c6d7401396962d5c5a28b4f0f4200dc5878075211606c44a98b4d0cbe4f245a78b0f168a1e8403a908b0362193432f905d002501d63268b4f100a201c4a98b4d0cc641749d0801392fa004a01bc64d169621c45ab88ff0b0e21f401b87f12a92115c4a9830c806f21c45ab8b4b0c9a23fc5a28b4f0f4210dc2c3806b10fa50bc8458b510346254c5a6803700161604aa4929b09c24db44108d0702d2448c36c8481247500de97e858708ae034c5ac8b45169e10dc37085f1061a3014492831300ea2b544aa95f111422d0a009c58703ce21c439588ff168a2d3c3d0843700d62c3c00987f1104241a439f8af3243a1edc73c80f5060200d4465912314f6138401b4013961e25545a285f110e223fc5a787a1086e161c03589292a920e0c0099661116e22e490e805f19260bda009c383161e161c0f3872b16862d142f8854901a62d645a787a1086e5b040d787b71cf203d446592e1059e4b4c59487ad1dea237483c883900264884816430d91fe596ca6a802509b212f214ec7a1100e06b4845424d8e562d3c5a3806b0abe22dc2b188cb0e7e2d2c97e87f109c21204aa4845b247506660698b4f16aa1e5410482b103320a74587894916ae50e47bd88cd049a3bf454a838314da3944185c1a31b650a765aa8b4f145e0986a1c89d683332d540cbc83b16a6240c41c820901a62d2c1ee8767169e25344a48b4d16ae3fbc7bd8ab9029229b45878e5103320d7c0d188c51b660f34b6140eb8c0a23b458780eb16862d545a78cc115e61e6459481e1069658145ac894916ae50e493d8197035a211410f894d0c6a12dcac1421f81a62d2c594834b05622b544a68b4d1fde2aec55f8e6312ee3a7c0ad950483071814660801b1c0a1ed423d8cff0982395c14e87010ae6314a09ac9012786011a01dcb551082236457987a305620f7430f87b3158e2b245658acd1bde398c531897727a26094444933f29fe201c9b740058c0a2c3c66083dd16aa608ca038b51000a226c01d812b92a62d5a002cb0f30462d44a038b4f0e2210441bb821f16961e4c5aa860519822bcc158894d12922d345ab94391ef63fbc46686531d3a2ae455d842714da28e473195831ca2222c5a381a30a8e158c2188591000a016434c8f09062104365aa8b0f0dc2161c03585e30be6431456a8da506ee1044c118ce90f262d440f38b4f16961c442b1864f01d62d0c01d894916ae3dec99e843908620012075c955129e060a002cb4b169e10443c98af316aa1b841ee803b12922d5ca1c8f7b1fde250c55c8abb156629b47318a071ca22aacc128fb30c46069c4218845099e28ac010800501d625b201dcb5904463c12015c58700d625445ab810103ce00ac5a540018ac6161c035864f0b2223d448a810d0b1a244427b82611302289c4d886230c4200ec20580f1000204d40958e430f9a1bd45aa8a5b190e24dc0ca41038b0e01ac2b1864f0b1a109c2c8895116ae04045a8802b168a10dc9c18b4f0f7611ac5a981032e5e10444ac8ad51686058437a8a5b190e3c440ca410391ea193c2c3806b0ac6290c5228caf1412297c77289151222188c37a8261007604acab9402b8dc2158c4a88b57119e123c5a6865311ea21f40808b51005628d46468a39140e297455c8ee50c421bcc48a891109da14441308a32805725445ab88cf0ac62d34329858d0f86123c47a887d0056000c5598abd140e298c31086f309ea102c288843d1e4e1532001cb4f16ae233c2b18b4d0ca616342139273091e23d417389151222098408687f109ee0084a72875d14221ca4393843d280e00dc0019157225a08c2015c95116ae233c2b18b4d0ca616349398587091e23d443e89591fee10c45a181031d464e1c72589811362289c0008a0914ba2b148a7894b23422d62000c56311ea188c310800101e200ac2674103968e195c2b1887d00d62ae45598abd1472281c53192730b1a10dc21c83050c46188401d810312ae2d3401c86f301e214442a68a31136d0c1665682ff8d3e065217ed1451fb90bae1728c1b05d30eec77042e590920ee449942e39f4656ca16fc6990d4a41045a442dd8d564d7a164c2d500be0bd215ec8d5217a1d0439f81a9085d0aee3d182b11b2648c46cc898d27423a7a15bc779083d0ace8f083028527) (ReplayFast.packedGroup 6 0x4d4220975905622c3cb60800d0eee097c56a838313fe331a096c03912a62d344aa8b4316a22ca4253823b015a03b656a803b969200867298d290bda1a9461f401996a2226c5ab895516b22d4444d8b570076254c5a6869f11f2187c5aa8841169e1e5401c8b43057a2b1c5628ac91bde2824731833f20d61174096801915e6129cc1282b127a2383c40387f311122d242a086eb0ad211a43108623099e28ac01080ed12d904b65ac8b4d0bc6226c5ab8b5510822d3c3ca8ad5053e17b45a480ad0ae6543463a84a7304a006c05787f30dba2d4c29488ff1f3a064201dcb5111362d5c5428b5111362d5c4aa8b5911f21a7c5a888d916aa21044988ac71bde29144f5889b16ae00e45a78b43025a2b5401d80ad169239846b2950b165104b65a78b5516a2226c5ab8b590d3e23e446c884112622b1c6f78ac91cc62b2c531812d0caa2d0c19f845d0f2a41ac522803900322bcc253982505624f440ed8e0f100e22245a48fe9130a4a54234953a825b2d0c5a88b5910821e5483586f50de605840af81590a822b5496e8019110a2bcc40393d11fd100e65a88b4703ce2d2c2b1817716b223647f9803915aa04b40cb8b4d0c9e1a7c0b18b4302c248f437a8b0f14be296c51c8c8702065f020b1c17702c62d420cbc17723d904b601c8ad502ee2d1c5a885f3169a254c890403983ce05dc5ac8ff3168e2d2c2b1806b16a22d3c3888163168600e40968197169a193c34f8d47062a08145638af3161e28e4b02841101fa43ac5aa419796862d441368af32c0a255c5aa412d807218240bb8b5102c62ca41b5812d16ae226c922873d12ae0902096c6091686254400c895304822d341118017161d00e60bb8b5916a2079c5a3816316863fcc46c8b4b169e2d24357812d168a186c0cb8b2906d64efc476924515e61e4c5aa889b2f8221041588b57158e2b2456589531bde398c5318b4d218a4f44c12888900724bb48c9419796a22d1c0f38b4b02ee2d64357816316863fcc18b8d23032e2d5c4a880191e0a2d520cbcb59169e226c0ef8cac82ef253c0f38b4b168e25245ab8657055e05dc247856300d62d445a78711168625345a6831d12962d54a1c95b30f2a4cf455c8abb157a2afc2188a6d1bde398c531897718ce0ca46608af3304a065c15881a7108a210c59488e1069607846c9826f18ee1d22194c5e30c36181456a8b4902c234e218ecb4303ce2c3c4a581c482ef079c5a58b47129605dc4eb8b470ac62d3ca1c86571ce905de5a285f10631058e4ac8328825b1abc388879714b25a3432b884121922d5a084c95916a22d540848b4703ce4a3c5a5864f06fa1b8446c88411fe61a7c8148931168a2b1c5628f63147232bc50490c512aa00045ab410996aa0df405d8b5107ba253c30a831d1ace2d64579982f168a007c19588d9108215244aa925303fe2d5c1578b0f11a2013c5a5869f0ca60f7c49895191c4a20244058ac702a6042460c89eb1c3626e4594974d02c60d1c096404f80ae05dc3178907009e1c9431596572bcd0cae370829b063d0c765a8894f06390ca644d831f92aa2d5a18ac37f01361f1418a8b470c2a23b218acb4f01362544370823b16960dfc4a58b590d3e371c39e92450bc6434c5a2409b8136252400c409b84da2d345aa823b16962d5c157865301362ae47f78033169e4504035409b84762d2c1368b4d16ae194c5aa8b4316a229b451c8a4501362d3ca1c81c5161e4dcc466942f168a109c82d80fd1692560c5a3409b8f7e43ec2558b4520b62d22019d7ed1cfe5c74ad981c90fe21c943df875e80332d641368b4d04762d2c5a88951057a2b1c5228019007a2d2482d9373168900665a88b5904762d2c1368b4d12a20af45638def16aa21047f988d9169e0cfc779845d03ae00646d280ad168a026c5a3401984da0dfc5a88e610032186c3e384c1091200cca9c426d96a2253409589570c320dfc557889a84770dfc5a880d303ce0c545ac8615161e0c7c5a1823b16ae371c4ab82811136016428d81b5165108ee30a80d906fe240402382170cfa38dc8a582b5180a13441d380cf04da16d411d801922b90c7e069831d92aa25645ab914111350c5630981e6830b079c5a8894916b23fcc46c8b0f168e2d2c2b1895112a62d34327869f247a0614a078ad4852b0a5454282c996962d445aa8af30f3a0ac442082bd1592398c444887f0a761ef4a078611089e320214ac901008e0a5433e85752a92369c68740dd86a20b441db81e1026606744f688b11e71005e5aa86e105ce2d4400b8b4b12922d647f982bd158e03749b98b4f15e6503c1a88b292e9a0f9215ecff30d3e2364be040dd968e02ec24788d516a22d543ca87110e6e29b44e689df01ba4dcc579944106a245d4164874519f2019c81a41c596a22d5439b8b57055e50e444d838917fe0524a0b8ab915762afc5798a6d1472277c6f78e6312ee0c544a68b4d26e6235406e838905ce1e5456a91d706a63d7c962950b16525d3447083b51e7a071415e8bf0862b2d4439b8b57287223545aa82af17fe2ae4536942f084e2af45318abb1cc6291444d8795168a2a2c5a38315063325345a64315855e2d5c5a586e11b623b44329905b10722d4c8548b4912062b5486d8573261e53747c0869500b2009c28684ff02861f948e08b29118e1b4c36a856485ff2d1458782af16ae))) (q (q (ReplayFast.packedGroup 6 0x2d1409f829f0f3e2b54117801102c217f409a94711ce6021c6d1832281d725645a140c792a22d5c5a8800f15e62ca40f088e112b200be5ac8b2916861eb4119400f801e00bc1ba8b0f01d62d240568b5711a204b45aa894b018e2d62096c02f06ea2c3c0758b49015a2d5c468837b2fd20034157800f2e9a0dfc56a8b4306862ca45a880bd01a625345a58b4d0ca60be40e88143157a068c02c8a631a9e113205ecb43165223845ac87ad108202f2075c00f005e0dd4ba68b0f06fe2b541bd8b4316a22ca447080eb16aa04b45a682f7129a2d643d68841260104b60108b5901a62d2c2b4869b215e03ee32989d681d72b545a1895116ae30dc0ca402f801e2ca400687bf16a2359c5a280b9169200bc4a8894b12b2255c5ab82af16b22d0c3d68b4d0ace347c56a856904762d2a017c00d0f7e02e45a48d67168a2d440078b2911c22d540178b4d05ee25344ad826d16b22d0c56a88410dc607cc56340b98bfa23b2017c6e116aa00346b38b45001e2ca42d985eb005e034c4a789491696450405c402f8b662d545a88b5906562d0c04d802115a9003e00687bf16a2146c1b4950b228218342fe8b4515aa00745a68b4908ce003c5ac86a5012e231c6d384490eba1fc40178b531e22507c5638b551bde226478589f8812f18345a685fd16922d643528b51168a119c2f1800d012e2d4c01887250eba166468788cb16ae241c14d8b4b16aa00644ac8392812f237c7888ac7148a37bc2e18d3113f101061a98f652ab64ed41dc8c1a80732d0c37a8a5d14b632bc64392232fba45ac58740198ca60102007cb4d001a146c2f18b5101a6253c4a5894916962d540a08e3920b50036006894b00322d0c007800d01a62d2c01c8b4f16aa026c56a894d12922d345ab81c51fde194c5878abd30c2298c226400f801a003c18c40959692237c0f097170641003e006894b001d010634d8e3d20b5003e00c8b430dc22bcc00680d3169600e45a88b55001e25240cc8b572386194c09f825a801f010456a8b5500322d0c5a88b4f15e61e6400680d3169600e44a4819916ae07145948fef238607841a58ab906ee27340758ddf001e496a020cb5500322d0c5a88b4f15e61e6400680d3169602ec1ab894903322d5c5948fef287223840f0927b157606b49d7821e8033253c006c00d195a010400c8b4f001a2d6401c815f168a058c57980fb16a22ca40f0879916922d643528951055e23644f58def27a225645a1812d29d6025c04a91cd0e91058e5948b4912a22d5c4ac8dad1686159c56a415f80322d245ac86a500822ca40068951055e2d4446c8b4f0e221e5c23385eb1d0e03ec5228def0b864544c1940fb96b200344a8801916920abc3528041158e058a020c00d12b200645a4800d12a20abc5ab8b5116b2236401c8b4f0e222d0c07d85e30c1a18543088b4d15aa2d1400e86a50f2e119c3998e8710a6057c5228def0b7a170c8a887490082021c04781d7207a31cc5798b0f0f8a0da47d2415f919a2ae49ea86a5158e4594174898c81f700344a88957032200645a48b59001a2d4401c8957169a1a944a88b43055e2d5c5a787992156057c5a5856902ee0d7c16d80fb168a17ac68f8a2d038d057e104800d16a200e45ac80191692255c5a68951055e2d5c2ba815f0c260d7c16d8cff08da3ea4769820082bf2d0c5a790ab0f32082458796c12fd20c041a8880d02be277c9838e0d05dd057e35288d915722b1c7a28d0305d2446c60d4019801a25445a8803900322d2c0af895912ae17f40be819195e60da46e3417d96ae2d343298b590d3e2d0c5a78799215605dc1af82db044603ec56a829f09d22d120bbc20916ae2d343298b43169e0abc58796c12fd25fb4180835103a22ae4559880d11760b5416989df260e281c11882ee82bf2d3c006895116ae23345ac803916a2031c579879902bd031e2fe89510e7a031a0afc019169600345ac815f0d3e32b20afcb511652078401c85fd0ae600344a882af16b223645a7815f010e177422e8749187a2b240b1c9591f61057e0068951055e2564096cb51165207845ac88d916861eb47d8834b307d006601c85fd169e00344a88b57119a0abc5ac8b5100322ca40968af30f3207840af87c308da1a6436486cd006a39c45a989071ec20ad494194e082bf17f42b988d911da0d0c4ac87ad026a1d2422e950d0bba1a64043983f1f6104d653f8c3d13e22b24191904d1f6104b62fe895116ae2d6411d80c78bfe25640be80c6803300e42fe800d00321f14a844019807217f45a7800d12a22d5c4668b5116b223643888af30f3200645a997db0ff604b498784270e7e344c5348c8708ba0fcc34c8f10825b1fec46688d90e221934750827b15721a646f78cd32a19006601c85fd001a241c00c873109c20ad47ac94e11fae4a0c42d9819015e318a00cc0390ae6241c9e18b0f222a2d445a78af30f3217f40068951055e2d5c0c88da72d3e318c99186c90d9a60641b2848710b62d0c18085530fe240243e1930f1d56128cbac889d057200a2006cb5900722d445a7871116aa226c3ca884116ae00645a585751202011c33e812d001a2d2405685fd261e04d415a8427161e5b042709661032229a422e8c6d067d00365a88841025a240401c8575008e44544a98b4d12aa2d0c33e88d90b0e2d3c6ec8b450c22542c71b914b15e6) (ReplayFast.packedGroup 6 0x27246468caf18da4e245a9814d16ae195c93a838b13ee1c7416b8a48809f255c5aa8ad505ee003c0358b51161e254c4a680bd2fd22d5a01cc02716862ca456a834d168a003c5a385f5003a2d4447081e71696158c0068b492e2e119c76e85c115e6290c525827d13ba26bc4f88b0f03e2396403283e12571009e013884a80631c640d1901d16a5009e5a280ef16a2003c5a381e716964a3c00cc64f11b23fcc42f400f801a2d440078af3014200644ad836512b22d346b38b5502122d1456a829f0a92009c01885fd129e25545ac8b57055e2364420804f19ba2d2a018c1771689009e00680a1003225645aa83651ace256c5a68b510172253c1954019801a00e4018872500321ef46774019801a028400c895716aa254c5ab82f716862d444a68b591082003c579879d004e2c3c9408809056223442e883512fd200e4392803111b21b845a280571692119c04280972bce2d2c2b486af027601447128ac7159a19745228977183217141f789b902c9025e21381a30eb25e0456a80110bde31fc9bb408580ae2d245a2800f15e62d0c0138b0f06a200644a98b572fd2003401c872500622d444ab8b55129a2d64420879d29d21d8c5a581a302762b1c4ef8def23764c9202bc0190c1a028402b82510485015e5a2800f15e62d0c0138b0f06a200644a98b572fd20ea400680390e4a00c4050860d12ae2d5456a943d08a211248ce829102be02bc02b875f0382068c342937722fa272c02c93b680af15cc39284491b4e232c4ba860d12ae1d6402b8685073645f408d870d0d8600d44cf94f91fb61fa202bc24704ee587414782ca804f003401c8725003225345ac80a10c1a255c5aa800f16a20d7c16d870719fe43c45a2801f12e22d2c02b8b490ae607fc502839b004e072cb0d82911b665b0c224919d04ce169cb5180af2c3a05d40fb91830e19015e46c84670ad21abc09d8051158e2b545228e03010e171201ccb51001a0064306895716aa25345ac884111b2254c5ab8b43001e2bcc158879d16a6612cbe98707152a0a348df401996860284006808500320d7c16d80390f7633fc30a894b012e2b5201ccb4d010a04d45ab80a106be00345a88b550072034c2ba916b053617f402b403996aa2d34042813516ae003c00f8b4501422bcc0068b5116960b243298b5900722d2431a8ad5053e015209ac0a105b6003c006895105fa343c02382c9274d00660078b43010a007c0508af3161e0d4400c8b55056204d40be80d31696275c5878b43169a2344bf482f9157e25dc6ce83ef02a6386a0becb43001e0064050800d16b20a544ae413596aa02145a28b4d0142003c0068b51169200e45ac829b052a2d5a01cc5eb08ce034c5a5914d148a297c4a4922b0ca62d5a00ccb0f168602145a28b4d0142003c579800d16a225445ab82af2fd204d42f186150bfa2b545a48161003200e403a413592a22d5cbf48b0f11a20abc00687bb001e2bcc5a1835116a202145a2879f169a02844a588ed16b20dac46c8ad5053e00440b0813502fa05fc01c8b49287a467421380870196269c4d589a913ba288409891a50a7a4a841dd83b917e500e65a1816116a223641a8879f08ce00643528b4b23ee15d401c8ab314b627ec33386651b1a0fa41dd804082fb2d140078af300222d443cf80a1001a40dc213844902be2d2423386a5102e12720afd69f233904d65a28b510e1e1c9439487272fb61ccc5a4969f2b4d02165a680a1001e00345a8940f0c22113c3de8ad5003633fc26284c102c214ec29380c712a2252c2358897055e2d64bed8cef11b22314394935d224e021432686992a31031e2278e6b0ab233bc3b28027271d0286007800d16a2031c5aa80a1026a057c0be86111ace113c3de9319098a13042938e6b0ab21414677417d96862d345798b2906961e740f08b45027e096c14f8ad50c9a004476e81611bbe2d244e893d91d55057e0638b55001e2bcc09a8b4316520d2c0508b510f3a0784470800d05ee18343838b45027e2b540088edd1bbe2d244e48573190e31b4161938916a61c94502890316b22104371413592b6003405083711ace2d140af8ad5018e2d540078af316a22d3409a85fd02ef2d2419589ad18a904d600680a106e2359c5a280c716aa2d342a4815f053e2d444a78b59065602e44aa804f16ae0abc5a5869f27ea336c0d040a196a2003c57980c716aa1e74594800d161e04d45ac884101ba2d0c0af801b02ee184422787bd014225542628b5328e22d5c29d87f51c5505de0bb8b4d16a2003c5798b29018e2d54587813516b203745a1815f15aa0d1c3ce81e111c22d14195829f0a9217f4a1e8427233a41bc0439753143505de5a8800f15e62ca40638b55161e04d45ac80dd02c7256c5a1415f801a050608480ee81bb21043ce80dc826b003c5798b29161e0d1cba680c716aa2d440f088e1001a034c5a58949129e25345ab82af16862d3446897e90562194c17c81d102862ae455f81a300b227ac4bb8d4f279a36741f7801f010e185492f412d96a22bcc5aa879d16a620ec4a4984a818f252c0078af31652031c587895916860d2c4ab8b4d0f5a2d644a882af001a1eec5a881e111c204b43088d67089e4c641bb846b098208bc5a9845d026a27e2096c00f15e62ca40638b0f12b22d0c1a58957169a1eb45ac8951055e2d440f088e1001a)) (q (ReplayFast.packedGroup 6 0x450c8eb8a6712ee29746578def139a2d44015887d002e2d0c0b0803916b2003400c87bd0e6e23b46608cff06864c644a48af3165213045ab82af00061e740f082b111c2571422e927501ea1a84107802d03120e2c0db404f96a2003c0f38b4b005621f400b8031169a2d1c0028ad50be62d0c0b0803916b2003400c87bd06521bd437d88ed0d420d0c4a48b57055e013c51f8a3912ee2ae40bd938724ea33fc1c595d91651013e00781e7169600c45a680171686001456a8161168e17cc37a869b16921bec29d800d00321ef42b1806b23ae16342138bee80731a7c72482bc8063005c5a1800515aa00ac00680190f7a2d4417b8617129a2d6446c8841006233fc59487ad0dc60d3456389eb1bde00e46458af280731e7409988b91bf900c600b8b43001a00644a68b5916a200ac42088d905ee001456a800f03ce2d2c5a3806b161e01941a9803116923d8c4a9804f16ae0da4bf48e6715e638949e2962d15722afc3ce82b125020ee445c8def12ee056c2e88809235a1dba018cddb184a04ea00bc95b07ba001456a802b10fa003400c87bd001e079c5a88b4d002e0d0c1b2837106f62ca4ba691d715e6006c4708a350f3a07846368c0906420254099808d0c0a395c1e1845d0ee9005e0078b47000a2b545a685f30056003400c81e7169601ac5a8894f1ec62d645a48ff12b9243bc09d4005801a050400c802b10fa00345a1809b000a00c45a68017280e2c3a00bcaf300320034a078b29005621f43de800f168e079c5a5856300d62d4417380171aaa0374157896f16b22d4c0708903214d001601c8019001a503c5948b43005621f404d8af30696003c0f38b4b168e01ac0028b59129a2524a038b4d16ae0abc587974d2fda03d435097e9028605bc0e88ab900be019c1d981a4800b0064006940f165200ac43e800f03ce2d2c5a880dd0d5e00145a44039805621f404d8af316860064006940f16521ef400781e716962d4401c8051129a2d6406e86af161e10445a4405180722d0c015887d01362bcc1588019001a503c594834b0f7a003c0f38b4b168e2d34862869f0dd210445ac894916ae05ecbf4927e80730064006940f16522d0c015887d01362bcc1a58b5111c21ef40078b4703ce2d2c2b1806b00622d348628411021a5d3400b8b57055e5fa411581d112de1c3c0d18b5301c21d7a018c019001a503c5948b43005621f404d8af306962d440f0879d05ee25345ac88411a463ca41ed402b801a006400781e716962d1c5aa8951060a2d5c32b802b281e252c4ac8b59280e0922015c00f03ce2d2c5a3895116ae195c00c83050ac62b544ab8b4d0be625645a1923d00562c3a00cc00f03ce2d2c5a38019004f195c3278b00803300c45aa8019004e2d0c5a2800f03ce2d2c5a3800d16a200e45a680a11692014404d8609048101465a385f11696158c0358ad52152015452f8af31472475c1b985908073003c0f38b4b168e00e40288057070649d40954057803200e416d835f00622d540138b43168a003c5a381e71696158c035800d16a236cc18796270346070c02c8af32646015c56a894d014e2d645a485e71e29015e2fa846526ed01467be8ab3190e2ae44e6801905b60d7c17b803116aa009c5a18b45001e079c5a5800d16a22364420813b12662d241d88603196e020428d936115aa2bcc0d1937680730bdc0188b550032009c5a1800f168e079c5a58563001a2d44587818516ae5fa47338ab915662afc51c8c8712ee08d456a826d15e6007c4a682b106a22d641f7813b02a6386c5a44031995a003c0f38b4b168e25445ab8657055e009c5a18b4516a217c4018894b16b2236434f8103146a323451c8c8714ba2ae449a80bd0de900c65a2800f168e17c437081e7169625445ab8657055e00343dd8019004e2d0c5a88b0f2fda246c55c8065148a2b5482d836b24a62d2200cc0271686003c5a381e71696158c035800d16a22ca44708039169a193c0288b0f2e9a0d1400c8b5512a22d5c15797e9045600c40e84019804e2d0c5948051161e0d14ba68039169a2d140078b470be2079c5a5864f16a223842b1806b001a21f43cd8549003202845ac8b4900ae475c2c6809b0c12109c579801f025a078415880e10e4a240c12788890ec620e497a405796a2003c5a381e716962d1401c8b4d00322d640288b0f004e2d0c3278a39157234cc4eb4051804e2d0c01c8b4d168a003c5a385f103ce2d2c3278b51165223842b1806b001a01445ac805716aa1524042809b06ee2bcc00f81e1069602845a4860912922d5c15781e9000203d43508bf1012e323451c8a5d15723f7c37d80bd87c249d204bc59100b2025a000c5f10c9e37ec52f8a5d147232bc50480008143193c116409786ee4f5c90280e502a6047404386fb18724932042c05716aa009c01c8b4d001e2d1c0f38b4b0c9e00345a8801d04fa096a02bc19500a3009c5a18039169a2d140078b470be22ca40f38b4b16a21a7c00c8d4716aa2b1c51c81028073009c5a1803904da2bcc4ab8b5505622ca41a58b5103c22d143cf80bb05ee1b8400781e716962d1c035894d12a62d643d68b5710820f6c15485d114f20b6416b938701c62604230896080730bdc5a88b2911c2009c5a18b45001e2d1c0f38b4b0ac601ac0068ad5003a0d3401c895716aa1e6c027827d15e600440f08ddf1396) (q (ReplayFast.packedGroup 6 0x1eb409f88dd0696351c58783ab07ce2d2c932838301b21ddc5ab406d891e0f745a6892b000a2d1c001829f0dda17ac0558b4915e6007c0a781ff05622ca43d6967707d9004e247887d169a000c35488470026015cc17887f169e2a4454d8c8714c64aa4594806d0bc60a7c1b593d280db211c3548c8725522ca4001926121ba2d240b0814f15a9015e57988470d52123c00187a110fe4d445488ad5190e4aa4594814f169217ac9304013969a1aa42a4848f125621f400187b7015601cc56a829f16920584930938c800b19340018587000a1b84327865f0cc61984be58b4b12a2034c023895516aa2d645a18051168a17c42a492d1169e004c5348a7114d629b45318a930f42015c5a4805d00aa4374423816110fe051456a405d8d56537a02ac7a10a924b74ade888b1092015202bc7a11a3215242f886a511b6498489b90950df237ac424815900ab26349d0405192aa2d0c00180470e561b844a880d316b22d54480858700d6123c0158b4f009a2d24b0786a5009e02ecc1193731bc62c3cb608af306860dac15887a3165206cc0ec8383070a22c44948c190fe225f43a080151c4229ca027c0d316b2000c023872b009a2d2446d86a50dc243143da8955168625445aa89010b0e2b54166804515e635045878d25010e013c9868dc11dce11741d89137148253fa027c72b25c211d49b684e11f3244349aa404d8f6a15ec05b404580da4a8a015c0030f6a25545a180470e5625440698b5916aa161c87e8e77058e5b3c1c18271005606ec9b982cd1b4e4a8a015cb0f0346000c3da8b430e56034c5ac858700d62bcc0e682b106a2064c0d9897516522d24a078ad51b3a53f44ff40058b0e01ac0018b4d05ee00144ab8b5500561ed4c11861712a633fc4a68ad52636256c5ab8b29058a1eb45ac8b430cae23745a5800d1692583cb8b85e900622b1c31289eb148a2d3c36585c10e463d3a018cb2911ba2d0c2c3806b00060ba417286e324662fc441c89c11fbd00ae5a6895b168a000c5a6800512ae2d542c38b430056180c98d8af300622d3c3d5872326c61d3c4a68953017e33fc56a8beb16b22d5c62b8b290f5a17d40168657039623745648b4b01ee0132018c003000a2d34015860326362bcc5a18b4512ae2d542c3806b086e00c44a98b570cae2d2c2bd86bb2f7a176424082b725fa034c4ba8b5922ee2d4a018c003000a2d34301931b15e6255c5aa858700d625344a980bf16b22d5c97e91770cae2d4c5a5872b12e900ae0018b4d000a255c2c3864d00564c6c1ba87b70c321bfc4a9801d060e2d5ca2b865716960114483930d0e564db4acd402b968a2d242f385872c1e2d0c0018b4d000a255c5aa806b15e660bc158802b0f561c8c9b1874f15aa00441ab802d147600c42c98059009e4ddc10981a303ae315c54c8760809f000c4ab8b5515e61eac9b18ad5005a2aec500835700220ac44e889cd14462a54837849d0a7e151422e900f1a9220e41af82db061e254c4a683831bae2d5c5ac83e70073202ca894031800600145a6895716aa2d0c2f38af30f564d8c56a802d159226ac1ab80110e460bdc2c3806b084e162c6ad875d0192068c3f880870122023c9bb8b29139a32dc54a8953129a0ec4c128b5716b248cc4248fdf17e100b61ab80110e4625cc74d902726ed00ae5798b490bce161cb078b43169a255c5aa82f700d62d3c21b8953129a2d5c5ac866b0cd250e446d8e55004e30d4731829d0e7e609460c898110922fc490e86b905d2024c4df8aca804f236c55d8ac927aa0baa00bc2b1262606344898849035a2ae460c8a45259e2fc2002c003000a1eac5a787b116aa1edc5a6895b15e62c3c17b8b43029204aa002cb0f169a000c00280171692180c4a68953017e01745ac8b570cae2d2c35d8ccd2f7a021c4ad8b4300322ca43d688dd068a5fe409840198006369cb4f80af0e5e07ecbf598350f1660bc41c89c53095005e0b180170c32001417b812b15aa2c3c1a983dd003a2d142f385610b0e000c32b866b0cd22d2c0698b5911b648e408b801915722b1c0988f6505d2009ca89898913021adc65f8e55151224c451a922f22e210dc408402781a62d647b287f104a64f540918b4f16a61c8caa292e080332c3c00189df001e048409c4017800a2d142f385610b662c3c17b858700d6000c4a98b570cae19ac3348b4b01a62d6446d895b1686005cbc08b290f5a5d340178345040e04c40f681d703021c3c4ef89eb148a1e2c80a92631072101c13489332042262a00bc00312a62d0c46d8b570bce158458782f70b0e2b5491c835311da0da44ab800f16aa2ae40988e5522c6544a002c1630006185c4a98b570cae2d2c0698b59001a2d2446d8669161e0bdc002978115aa0d4c9df895716aa003c55c8ac70262458ca8986b71979003e5878a3913be45c409c84270346356cb60400d88f615ec35d85d8800b195c5a580d316b20f74587858700d6000c59487ad2e9a23741a281b5046604c40f691490b12075c4cc81a315aa1c3c3c5883912664834579837f17c9000e0078b4703ce2d2c013802b10fa003400c87bd001e079c5a58b470e6e2d440028ad5002e2d0c0188b4d0be6058401c8b59009e297c52e8a39195e475c016860516921a6c4a48002805b003c5a3800515aa00c45a685f303ce2d2c2b1806b009e297c51c858d084e) (ReplayFast.packedGroup 6 0xec5aa895116ae194c5a580d316b200145a385750006083458788d10c9a1c3c391872b169e014c5a987fb2d823d941888ab90c2229b42d484270e8d008e2ba875312a21ec446580911b4e02340118081010a131c20a841b184648fc2d48c010f12016403b85e30c2220e44ac8c4e811b15d4b758415247e16a430a93c6810b15d44658da70ea6020420a841b0a02300481b8834810315d489181870c82104c10d403b969a00145a3864d000602045ac8085007619943288b57169615d448080470e56023441080931652445419682c126da138415a91230515024e5a6808116b2021401d8651169600145a3866516ae0234492821715aa011c02489551686240443e864d00e600845798b4900da4652046c005168e000c5a6808116b2021401d866516ae19445a589010aea011c39588cb12aa2d0c27c84e710fa1934aa489292cb6369c1c18b0f16521eb446e807315e60ac49048ab7169e075c3d59127043208fa039cb59169a000c3db80ab00e603b2042c005168e193400180ff0cce19540858111021e2d5c5a5857512aa24040238b430e561ddc60288cb2a920b3c6d392fd16521eb458783a7068a09c41f495e713fe2d3c4ef947a81032d3406980fb169501563d38e9e807700ec5a1831f010a00ec5a1887d169a00145a3864d0006242c3298b4b0aea020402a861506fa16ac04a85a88103242c579887d000a2d1c32680030c2239ec89385ab0b520d0c1b28371169e50e402c8427161e5d34b6096630f464164834405595aa00145a38b4d0ca62d2c2ba892b1f460214579803b168621f43268003168a60bc14f8011011a2ca446e834f012e2d24b8b809301022d4c41c872b120e232c1678055247e01647058da109c2137c0eb84850f2101560028b4700062d343298b4b0aea1cac48388cb10720a7c485887d0c9a3ddc8cc92fd0f56015204bc34f11ba00442a4864d1d564c3c02c842720de286c5128a21190e26bc4e98a61019a03243739335126224d4423831b22560ab4109408d968a00145a38b4d0ca62d2c2ba890b10fa19340018365011a17f4755930f012b4f4c476915d019e382c416408d800a2d1c5a68653169615d432680031692024c5a9872b120e4b8488a936d09c23f5404640938fea4112048c90725c24db427097df011b448c36c408580762d0c495887d169a00145a3800306f61edc05580731cf6255400e8b57241e194c5a58085022a35e40fa83f9057e03e419c87231b4e02d47f2408580061edc1bd8e7b015600749078955055e2d5c5a2892b10fa01cc5a4829f15aa2d34594971700ba051c0408839107a2d4c39589071ea63e843c440818a92236c3528db9158e2b145648acb13d629146578e6314c645442e185bf08c6229445d856d010226148958967077a078c19240819016514c795405d96525c5c5a488db169a1a9456a8b0f2e9a0d2402a8db9158e2b1456589eb148a32bc53191a90b86458c0f740559256000c41c883d16a61cac3c4878b08ba075c4c7403b925621f45a68005168e000c1ee8055168a1ed44ae805d15aa01b4579950b00e600ec594406d969a2b540b083dd125621f430880030f6a257473d82090562006c8418b490bda1a9446d802116520d7c587806d010a14ec27d86f90102047c52f8839107a2d2c5228b530ad21cac79085bc810b000c73d835f21062d2446d8b4d0d4a24ac30887b512ba130c44684c508ba113c7c7872b11fe0cb42af8575220e16f40fd8a450f162b1c41c87b280db0ac40b08a9b153a298c4bb86f9198e53fc1c2958880bb000c0028b471cf60d0c1ee892b0156608c1b58af3161e5d3459487ad0562237402e806d0a82211c6788ac91cc6020644488870f461fc48768b4e80db000c0028b4701562bcc158890b00da0fb41f386e707060e1410b8c191fe62fc40ee8df680db27fc4fd89eb190e48946a381dd035d01761ee80031b2627fc4f5922502e2498c0eb808718e22d2202ac3dd169a21f40028b470c9a000c24785490026021404680ab0c2a2bcc00f982f10fe3a7c41c883d0fe22d4c395808100aa0eec02e85eb00da2d244ff930f029e07fc4f58b29161e5d34b3b88dd04964bbc7f981d7019e1e2a02ac003091e21f4c17887f107a2d4c395854915e63a7c3f88849107201545f88b4f18321eac9e98e690ebe094c1bb818f039902062478b4d10fa000c0028b47011a02acc17808510fe20f45a9854915e63a7c3f882b10c2a004c1ee892b0c9a296c5338c8712ee02041b593d312ba2d3c47f805512520eec0ac838307d502360428005168e004c5a68549091e0f74495887d00062b5400e829f02c202343db807316921a9401086f91652296c1b48c870aba4de473c8b52811b1524247887d15e660bc43f8e9f002221240468a67144a017424f80550a4210fa046c35700220ac40b089af13a625dc0669377198e4ed4176890f072d02160028b4700262d342a4848f10fa19340018a9515222a6c54e8a6d139a277c50f8a45190e298c4bb806d00ba4b740428ad502c21be434c869f0d4a2d2c5a485fd261e4494a86842726361174c17849a810b123c5a68005168e000c055861515e6007cc17808106d6053c16f93d316921be45a788db02a6389c07480e7161e5b0402c808706a2085499584970b8502060018005168e02ac579861507ba24ac5a6864d1652))))) (q (q (q (ReplayFast.packedGroup 6 0x414452f8a5d148a32bc2df889f1cfd021600886a511b6414452f8a5b1352321c93080c919c6446c1ab83c08103000c0fa8af303fa0d7c0218b55000a0ec419b808107a20f1c5ac8b4319c6336c854408180060d7c0218b5514fa026423f8b4b084a1a6c60e84dd169e2d4c9a887f3168641141e48b5880a70d7c16d833918e6052ca42402786be0b6c0fd8026802f000c1af8e7b168a010c5aa860d169a15242fe8b490bc60b6c00285a3061e5b0c1c1812504e2538476c8b4b16ae0abc34d86f314ba32bc48b87f528722d4c3d587230565001e56a800306be39ec5a2804316aa0b6c0028767263633fc9e98af3305e2d3c00b80230b5a0104477891f16ae50e4466891115762af46578e6314c6014cb5181fb067231cc1d8893d02962d6400385b301022d3414f94671b5e36c416e892d054e285a040d4e90d0a24240df82472c39014e001835f27a62d3c00b8cff004616b4020891f16ae233400288ef008650e44888ab9139a22fc7c08ad51cf62d1498d8af3002260bc5aa805303ae1e04212863309fe1a544ad8b4306ae377a029c8bf19fe0d7c02182db067231cc49e814b290a12049b2950d0f221bf436b404185b61d4c465872d2d45008e16d88c1220e1674142830f2d860ff449381bf2989005e67f835f05b64c3c2d488c1010a441a002c0030c9a00145a380230c1a01040298cff05b60d7c04080170b5216c4460910700f202161428027867231cc0a58006802f005c0018005168e008c306895716aa0104029895316ae33fc3d58b4f10061ed45a2879305b61464579895b1686109c22a966b1b66477c0d18ad526ee33843a1401781022d240118005168e1834020805312a62d5c0018cff0f562d3c466895716aa200c4a68b590f6a2d143c982db0a322bcc4ad8b4305ee19343968577119616a4996842715aa45dc2f78b53120e2d2c2b4865d0cb639540138017186a0e0c18587428103008c0028b470c1a0104029895316ae000c67f87ab169e23344a68b590a322bcc4ad8b4312ae2d54326930f084e45dc5a9872b00e2104ca8686c30d8e2714882803480e30b6c2b98c270c1a33fc3d587b5261e45748be894d06be256cb51845525b607ec281833906da0f6414b89c50fd1014e0018005168e008c30680410a322bcc4ad8b4312ae2d5417b864d161e02045ab805302922d245a78573261e1eac39180712b3a11446ea84c91b4e0a4400c862906da57e478b83408103254c0114053800a2d1c011804112b62d5cbf480030c1a255c5878b4316aa0bdc326820902922d3c3918071129a2d6446d805305ca0ba40408b4b0aea2fec970982f16a620f4c2540818e46193432e865b016620e44238e6917e207ec60c82530315014e00187ab000a2d1c011895b1686014c56a835312ae2d543268ac71592277c9be8b450bde00b2029c005168e008c020895b1686000c4ab8b5505ee02acbc0895315e61eac5ab8149169d01060118005168e19340018b2912a625344ad8b5716b21eb45a188dd00822c3c0da834500b204c4140917d13d62d2c5a48d95252e5c5c90680ab15e50106011894d12a6000c0028b470c1a255c32680410ae60b0c99680530f561c8c0b682b319f60a4c4844053800600145a380230c1a4c6c4ab80410c9a15cc9968053305e2b54987842705862ca44ad8b4315e60d2c4a68b5911ba1eb44a98b5716aa0bdc5a7943922ba23347ab829316a62d2c32e865b01022b1c53689eb0e7e1d0c45c8715257a02240b840818e564c3c8be85730c1a255c7d886e30d3220e4a5b97bd046e567c1b640538c1a255c38381828083000c0028b470046183498d8af3165225345ac88dd12b62d0c3d6895316ae255c5aa82f70dc219345a48041091e1c1c5a78f570c4e2d4c7d88d830d322d2c9b685752316241c7d396a280832d24594802312b62d0c0018005168e183498d8af30696255c5aa82b1129a1eb45ac895316ae0bdc3708b45027e60bc56a9717002217bc01d8b4b231653a402c8427019226ac4d48a2113fe41bc91893710a8a19b201dcc7b1b05008e0028b4700062d3401d8b5512a208345ab86531696034c01180530bfa0102029c02316522d3401d8b5512a22d5c3298b4b01a62d640028b470aea000c1068b0f0c9a16ac4ac8059036a2d0a020cb4916522d64587895116ae185456a8c3701d5008e5a6803b16aa25445ab86531696000c10687b1000a2d1c32680231d564c3c0a791250d9a6064aa681fd13aa467c7814023800a2d1c01d8b5500061ec44ac8b43169a25445ab86531696034c5ac85750cca199c1068b0f055e19345a488db00a6008c461983515e6020491f85a900b2178c30a861115aa2d140b08d59134e26944d48caf190e27fc52f82e921ba0102040c00300762d543d88005168e25645a18b4900a619341068b4d12a22d5c3298b4b01a62d6401188c3306a15d404883a9084e01dc893823f03f6020422486150b4a0214238812728264ef2042c44908a215d489387b1104e3164014826b11d23b6c13c8dc5048902060018005168e00ec5aa87b112b22d0c5a480530c9a2d344a88b570ca62d2c2ba9127041a034c5ac8023118660d411f81fb168a2c3c57983512fd216ac476805906d62b542f6816100e23564bac89a718b227749ab407796a62d5cbf48b0f11a22d3cb4e87a92d821fec52a4053969a) (ReplayFast.packedGroup 6 0x29b44ef957b0e861d0417a870f00b6054490e81d7130213bc21a904b168a20e43da878a802f004c56a8007161e2bcc1aa96c110fa2d3c1578b57000a000c1b2895b1cf60a7c5a28e951156253c00b4013800e2c3c002800301561854009836b029e4eec73d93d316922d545a28b4f11aa00ec4a7895b12aa2d645a68b5705be508c171403b961e2d3c5a2982f16aa2d24579800500062d0c1a882b10052254c4a48b4d16b215242f586a51f1e1bcc39588ff14be29844e68e63083221fc6d781d710721fc48c4879080532d5c15781488027000c0558af3000e2c3c0028b292e9a0d1c00997a3168600a45ab82af03a6050cbf48b4f00b207440d18d4e8053000c00997a316862ca40558af312a2254c4a48b55169a2d643d682b111ba00a45a7803b0f4615044238e6519e100a630a821c80272d1400180ab15e6001c5878b29068e5d3430a80050026253c1be895b16b225644aa93d3169a2d54c178b57055e2d3cb3196c12872152482582e303a2211c4248ab915660e3c1c88a6d13d6321c834924306f1004e5a2800301562bcc0038b0f16520d1cba68005168600a45a6801316ae0abc0e997e9044e07447338b4f16b2068c55d87ab0e46252c3af8e6316aa60bc3f8900c80274e9c4a88b5500522d345a18b451652185400180ab000e237400983b707561cac47f803b0f5616d440c90a72cae1d7433e80d904e900ee59483b7000602ac579895116aa0ac40038b0f068e5d345a796c111aa06cc1c18385042e2d2c7f98d470d3e2b245668df71cc625dc0ee82ba80532d0c594800301562bcc0038b0f0256002e00282271ef9001e0018007001602acc11813e8017002c4a980408017000c020895716aa1834005837116860dd457993190686001c5948b5700861eac3918707129a60bc5ac87ad11ba01a43f88029103a2d4c41e925d1582375a014c00700160d0c98c837506e20104001895716ae010c39187ab00d201c43b084510c1a25345ac8707168a0bdc56a8b29106607e40148b4b058615cc5a497170bde00ea038c60d0612072c3ad86850b6101a63af83030396070c06a40538562014c4e589c912e632bc6438a011d420b942cb935b02b65c22029c0110e461eac9bb8ddf0346075c3af8e690fe220e4af4404395e62d0c5aa82b105ee1b8456a8b290b0e00145a794390f462334ad98ab915762afc53689cd13d6398c4bb98251d3e056c28b804300a64dc4034854b183200445f881dd1bbd01a629d8005000615142778b451d3a381445588b92e31014e4a687ac80870ed40aa83ec8083002c1b88b4306ea4c641a180071652000c0108b5512a2012c5ab8b4f119a0402010cad5169a05845798005000621f4158801f1692420c5a2982f053e00448548a5f14ce26a44e689770196265c6ef401f8042008c03a400b800639ec5a2804316aa002c5a68549053e2b540038b29000a007c57987b7263617f45a48eeb00822d6403992c30d4a2d0c52f8a5b12aa29146438b571fc65efc6dc845d0e56367a020c00501a6253c5a58b43004715a406d401f800639ec005829f169a2d140218b5515aa001c59480050f4e007c0698949129e2d5c5a180b105622d2433c85fd27a650e200fc00716520d3c10480031cf62d140218b55169a15240028b5911ba007c4aa80170f561c8c05c911d0d222d2422e92c30d4a301a00fcb5916520d3c3d38b4d0a92000c3b38b430f5a0084a7f801300d227fa00bcb4f16b22d140088b550f4e2d342a4800500061d9c5ab82af28722334171904b15722af465788491352298c0ab9467258624bc50b400b800639ec5a2804316aa2b540038b29000a18344a6895b26364f4c5ac87ad16860b14579982f169e254c46e82b100222d5ca1c88cd2bd20b8c423884915722aec55f89cd1cc625dcaa8805507da48c42a29540800f001400182db06be010c73d8b55000e109c00b800b0b4a167c03d804126364f4c4778af3305e2d3c8ae80231b660e0c4908b5728723a7448b871315762d4c7318903120e2d645a5801f12b659ac1d69825263a099c7ba402380060d7c003800b0b4a4f4c5a78e7b00864c6cc178af30b3e010445f8cff002e2b542138b4516aa0b6c00281a3004609cc0678b4b00a62d3414f801f0a9241bc5ac8a1d1ece55945358b5326b22d5a029cb4f000639ec5a28b55000a256c4a6895316862d5c9bb88cd139632bc1714023800e002c2d2800306be39ec021931b305e2bcc9e98cff0b4e167c020807b002e109c5aa82db000a00a49d181cf0a16111419c8027019e24f45a58b59003e254c0388908803f2b545a28b4d053e152434f906f19aa4142005c00306be39ec00b801d15aa001c02182db000a0c3cb6182710016178c30685fd004e007c3db95431aee0454945401f968a2d545a68549034609c42138af3305e073c8378451144a288463289d314c20a0c5a1400b86be5b0c16d830f04e239ec98d93d3039e002c0138db508a9005e1af8e7b05b602ac30a807904aa477c00f80e504e23edc71380a3005210040bc89532cd5001e1af8003000e185403c8cff0b62008c2d6400780060d7c73d8b4500862d5416d8317000a2b5400385e30c1a17f45a68b49002e009c88385af00b201ec02096a311de22fc02981f515e6020465b8087290a04a40428b591d92366c7b395650d3615a45a98b570fea)) (q (ReplayFast.packedGroup 6 0x2bcc0d5822700160ac40b78b59169a364c1d98ecf1fd22d2402a81b91689004e002800312a22d5c00b8959168600640258957161e252c0098b5915aa0084a30822715e500664a88b570006001c035830d12b2000c00c8ad500422d3c5a1801712a20abc5ab800503a6027c5794021802e000c3d8937f165100664ac8b4312ae004a00bc0190c362b5430b80168033178c4a882af16ae000c3d88007168e01ac0028767168a006405d86190c122d345a4960f00462d3c3918959168600844a58ab915662af49ba8b59147229145318ce3197e1a941dc849280472d344a88b57000e2d1c21b929314722ae44ac802192a20abc5ab800700d6001400181012fd900664ab8ad5002f03ac009cb4d12a20abc5ab8007168e01ac002800307ba0404b0c8b0e800f00140038b0f00262b5400b8b4306a6008c579801912a22d5cbf48957169a05846998ab9157a2afc4d48a6312ee36747af82a50042178c30886fb0dea2d142a180612355008600b8b4300462bcc0098ad5000e2c3c1a980030032255c5a6895116ae5fa40028d33157e25dc6ce82a51ebe2af45318ab91352058400d802112962d641dd803d168a0a7c25790dd0a863fd201ec44f21da225c8e84019800600843d5801315aa001c587801716860d4c002803d169a25344a98b5916ae488cbf48ab913be0064227937d1ea21a1200cc02315e6005c5a18b550562000c01087ab007a2d344a9801315aa001c587835316ae5fa4002860d129a2d649118abf12ee0fbc55c89df139a0bdc0b783b1157623449e983810e462d14c178011005a377c06185ef03ae0bcc5a496bf059e02fc00c8340807b2d54009802300362bcc00180210f56005c5a18ad5000e00143708043168a0a7c854802d14c1008e00180210e461eac00b8b4300262b54002802312a200f44a98b49169a007c594950b03ea2fe41b4801d04c5008e00180171686004c56a8007161e00145ab97e900462d340b08d33157a2afc53189771ebe01045aa80590bc617f437a8b490d4a1a6c03a40598a320c4a020cb57000a005c5a18007161e008c5a68d33157a298c00180210e461eac0098ad500d242a45a293211ed1008e0038b0f16ae0abc00180171686004c56a800500b1008600b8b4300262b540038b0f000a000c010804116ae0abc01180598c1a253428c8b591652237461b82491d1e41345a44023802e001c0208b572fd200845878b4f11aa004c56a8b4306a600140018b4d1a662ae455e8abf13be298c4bb8d9d1ebe09fc02c950b16525d3410887ad076a3cf40d880d312962d2c5aa80231fd22d247e486991c8901665ab8b4f05fe0344a1c40418042005c5a1801315aa00140568b4912a62d3400f8b292a160da400e8021015a2d244a88b5500061edc00b8b43000e49644a9894900d22d345ac807314b6236c3528b29190e373c03e85df0ade44545a94021969e004c56a8007161e005c5a183530006006cb60804116520e0473d805912a22d544a9802080b32bcc00b8b4300262b540038b0f16ae017403c8ab880832bcc5a78013000e000c02d8b4b0aea010455f8a6700ba25440238b5500da01a4270811e8083016c5a58575000e5b04009801b15e62d3c56a8b0f002e2d0c1a9800313ca01045ab802900ba5fa45aa8ab905de1ec402c80790c224f6c213844100ee01b639592e080b7001cb60801300362bcc5878b4f11aa2b5400b8b4306a6016c0eb806d13a627944bb80411c762d5c157805d2fd24aac55982f11b6e22ec0384079968a3e542154071940e2d540098ad5000e2c3c00b8b4306a60014001876712ae252c6ce8b4d16b20a941558f5f0d3e0eec31084cb0a3901b600181fb220e075c00396c115e62c3c5a788d500262b5400b8b4306a629cc55f8a6700ba25445aa8dbb00d238ec5a989cb0e5623fc4ee832d11960b3c193833505ea39ec02c8fed0075016e0038b0f0006016c5398abf14ce2b3402e895116aa36ec5a9872b12a625445aa80171686004c56a800500062d348548b450f6a420c3c58949169220e40598b5880d3005c5a1801315aa00143068611089a2d3202ec0171686001c587800516ae00a4911819516a9016e0038b0f11aa004c56a801716860d4c002800313ca01045ab82af00525fa45aa82ef05e246ec6db87b1233e016445d8b530ff6246455c81bd03ca184421393da808325dc4e9801315aa001c587801716860d4c4a88b5505624ddc5a28953129236745ac838700d9005e4aa8013000e00140018b57055e005c3d5895916aa256c5a6804106f62abc4a78e7b0172178c5ac8b45169201742a492c317f2296c41c8c871b7101064ac8b550006005c3d5895b169a1c8c0098ad5000e0014579801b00862d14c178041053e00442a48365129e02e45ac8b49047e4b0c0fd8a5f206e287c21384a080871eac308844f0982131423c80c68083256400b82af16ae4a3c5a28b55169a1524009829f15aa2bcc008982f00061c8c3d58007161e2344002805d0ae617f40ea8dd508b2117424f8a1d144232bc530971d12224fd482887f116961a643af897519da318a00bc84b055e2d5c00980070006005c1bd87b724b2253c73d85e30c1a17f45ac8b45003a03e40fa805c802f2d3c0038af32d82005c594974d0f46004c56a8007161e0d545ab880311a20abc00280031222074455c838f0722) (ReplayFast.packedGroup 6 0xc008860508f6256c72b801b06f64962008c011169e00240058ad5000e2d1c5a285f500262d540038b47000a256c4aa8b4d16ae0abcb5a401180120c7c0018013001600244ad8015169a1c8c003806b0022253c5ac80190f1220e400f80f304ba2d2c3f8823c803f000c39180190f1a075c3c48839001200441bd894f16b2002c009895b002a0074907890b055e2d345aa8b450a922b5418b8007168e0014587974d00ca0d240ce962d07620e0c00f87610ebe315c28582590faa037a00fc5f30346089475c840513c6054c72340198012000c008800b0026256c00a801d06f6483c92c890b055e2d145a6872315aa0c5c5aa8007168e01ac00284810b96315c0d181c9161e5d341a48eb91ed6278c4ef8b4b14c62ae40b48d348023242c157800912b62d340098b550006002c00a8b450a92001c5a38ad50be60f7418b806b000a2bcc0ea982f00220064173874f1a92117424f8a1d144232bc53080e3122a244437d815d29c900660018723000e315c0d1800b15aa2d145798011002660bc5a38b0f306e3ae40c789e10f1a288487b40159ec631141bd801a8013002c18b800700d600140018b4300122d5c157801500322d643d688dd003e1c8c010847b21fe02dc3c6883917d657a43f8877e804300240058b4316ae0abc0098015003e006408980030e462d6446e83170f5a2b541a68b55000e2d1c0358005168a17d4010937524ba348c3718b53107239a47c3838d05f607244ba8af3305e2d2c35a80528043001c5a385f51686004c5aa806b000a000c2af88bb0ac645245a58b0f06ea2bcc0ea802d01822aecb8e401f95aa004c5aa8007168e01ac0028003169e50e401f8b0f03062d142fa84370f42357200cc015002600241578b571686002c56a8b55000e2d1c03580050006034c4a68b4b169a158c2f98019169e50e474c803f168a060c5874019800e2d1c0698b4b0ac600544a68b4d002600245ab800b16aa000c39180192b1e240c4328b45201e39a47c38001031e1a648a989468033001c5a38ad5169a17cc5a1801316aa01ac002800316a65c743fa8e97157a00fc2138a63161e3244854801b188a2d1200acb4300162b540028b49003e2d344a68007168e002c56a8b490bd25c5c18b8eeb2c1e004c00482af16ae2d0c1a68b5500d600140018b590f5a00c43128b4f0e464dd2004cb4300162b5400280091692007c5424009802a002c56a83170026001c00189530032181423d89491cae2d6498c801b044206ec63c872b085200244de40198016254c5a6801512922d0c0098b5515aa00145a290a914ce25dc52d8c8714be28e418b8007168e2d643d688dd24ba53fc5a98af3029a0dd45a79615161d00560058ad516860d3418b801316aa001c002800311da254c4a48b4d16b21eb40b082cd11ba18145a2801d2152297c52d8a6713d6321c4bb925d1a8e53fc1f68b5316962bcc151872b12ea08e416781d72449002e18b801316aa001c5a380050006002c587841106ee608c5a48eeb11da2d142f18619169a152400a8b43002e25245ac86a52586320c52f8a5b273228e46438b4f186234a200bcb4d00262d540038b4716ae25740698b4b0d36000200ac01316aa152400188ed0bc6001c5a3800512aa253c5ab82af16b251a49618b4f14ba1c8c105400b80162d5c4aa801516860d140058b5705a20c5c0038003259a25245ac87ad002e080c06b857b1fe6066a00bc00b16ae000c4a48b5911ba0c5c3d692cd1686254c5a6801316aa001c5a3806b000a2d14c1780830be21cac47f8219169e10dc6f68b4b014a046401a96ef10d20a6422e87e71d761fc4a25401580162d5c4a98b4d00262d540038b4700d600145a490c5002a186c5a280210a922d3c09e84371696374c0698c8d002e2d6200ac007168e000c0058b5712a6431418b8eeb2c1e2d245a18b4d05ce02ec00288ed06fe25245ac86a525e63fec5a580470e56008c00c88b1002a16d48af883910d234748b48f4c802b123c0018b49000e2d1c862800512922d645a686a51ff62d2c023872b1202004c5aa8af305620c5c775834505ce01ac5a796c10f4606ccbff8385084e10e44c2805112fe1a0449180152da20854a5f89c908ba346489b402391da0dfc1738013007600860038b4716922d142f38b4300162d5c0029399008e254c4a48b4b1fe22d347fd8b5880330c5c77580072c1e2d240058b5705a2004c5aa8b4700d600149b9895312922bcc5a68b591a521a940ec900480170b44173831700262d540038b47000a000c3b3890b055e002c5a7943900322d0cbf4834517fe05240b381d115722aec6578af300be302c0d48a3913d6398c0108b492c1e3bac94981e5169a1ce485e894d245a271c0f5802e80430dfc5a18345169e0abc16882e7062e000c304828704060bfc5a6894d16b21eb4651401980162d3c0098b5506fa242c1578007168e001400197a324a62d14a348b488017242c157801316aa001c5a3800500061c8c005895b2f460df45a68b45129e494c2f8854916b22d24105801794ba4b0a005c0030e46242c15782d105ce001c5a3806b000a2d0cbf48345122a074455c81a314721d843af84270fe2002c2f186091ba62d22005c00700d600144858013055e0b9cbf48915157e25dc55d8e63157228e45a38b430286019c168834503a2000c3918b5528c2))) (q (q (ReplayFast.packedGroup 6 0x2d342f8894916ae0abc0008a8f0d362d3c5a487ab029e253c56a8b43215229745308caf005a00cc579401180262d540038b47000a00445ac80d3169600545a7894d169a005c5a280fd14722ae47f789d6802f00240088b59000600545a7871316a6401c3878b2900262d543da804513aa1e2c3c4894f15e60a240fd8475168625241e880a9005200ba00ac01116b21c3c0048b290026000c3d5894f002a005c5a4860527d233fc0dc401780122ca400a940f15aa00445ac80030f56253c5a180d316961c3c4588007168e00142f4894d12922d345ab81610d36082c6f2401580222d644a78b45002a2d244a68949002d00560088b5900122ca400187ab129e2d0c069870f00262d540038005029e253456a917b169a42a452f8a61147200b48eb822915e5004645c870f116200245948007000a000c0088b4f0f5600540118b4d2f0200c45a580351692254c301895b017e2d5c28c8cff04ae5fa462b8b0f03460742018c01500222d3c00187ab0e1e00245948117004200c201ac00300222d3c3d58015168a001c5a380091652008c5a6978115aa17d445b88ab0e1e22c40098b5500d6001401a86af16a64e645ab9375126220e48078ce508ba2bcc8f28de11486291c0328caf141200b408240358d5e1c7c390883d116e22c40978f23158e2b14047808b147228244b485910c4626dc03180f080632d4c00a8b45000e2d1c0088b4f00122ca400187ab00462d34bc08ad50bea22dc455870f1162004c5aa806b000a011c5ab8cfb26ea3a5c7218dcf24ba109c55c869907621d74acc8a3922f258442c8864300ca5094017ccb7161d008e00a8b4500222d3c00187ab116e22ac38788b100122ca40098b55000e2d1c03580050a9217c400f8b5726ea008c34f86a516962d2408b802116a61fd441e925d209600961d887af305d008e0098b5500222d3c45888b7002a2d140038b470be2001400187ab0e1e22ac00f8b5726ea00245948dcf00022d4c5a581170043012403682650ebd007e0098b55168a000c3d58007168e00149cc8b53008e2d2c34f8f4b1bf500560018011169e1eac45b870f00122ca40098007168e00143b3848f281e2b540108b4d0be6005400d8b0f1b16007c5a48c450c0a543c476401ba81e1eac1e582db06be305467e911d003600941d2924702d500560038b4700222d3c0048b29281e2b540108b4d0be6004c00187ab125622dc455870f116200145ab9375002a2c3c1af8f6312ba2d241ee86a519c6082c6dc911b1486431c96783c0802b001c5a38011169e0024594940f15aa00845a685f30026123c45c88b7000a000c3b38d8b24aa007c5a18015169100860088b4f00122ca4a078ad500061eac45c88b1000e2d1c00286171c9e254c67f895b06862d5c58797e92371004638788b100122ca40098b5500061cdc3898b5300222d340108af300461ed430b895319fe2d5c587814902c5008e0088b4d1256001c5a38b45086e1cdc45b88b1002601ac002802315aa17d42c68a3915720b8c095402380122ca40098b55000e2d1c0028003029e254c5a4946916ad00863db9835008a5e0417082db003a01f2008c71316a61cdc38780091652004c5aa8007168e01ac00280030dc2004457987b7306a14640228da7194a178c5a2845d090210dc75d8b49191e374a008c0130dc21c4c5a987150e2e22dc455870f116200245948007168e01ac00280030ece08240058b4500222d2435290c5003e16440108a5f14b629146438cbf2176437c671911b265d00860038b47000a22dc370800300260024594870f0e262d4c104800b168a0044862806b0ece2d2400f859100421cec21c84270d4a22ac96186f50a76041ca5f845d08ea44dc61d8da71486291447f88cb158e261c5a5806f00a1007e35288b7115622c451a8c8d190e346465f8a5d003d008635288b7115622c42c68a35191a321c68c8a5d211e007e85d8ce3026e446c37a846f003305841e040118f6a053c302847b2266006c150400b80262d543d180091652001c5a3806b000a000c21b85490be2163451d8c8d1442297483792c315aa053c5a4400980262d540038b4700d60014001876700121eac3db87b5169e2bcc5a2843700162d0c1a582b100222d342f88037003222ac45b88b90e26163451a8a3b147e323451c8c091cc625dc52e92711b2637ec2918f41003e215a00cc00300121ed45a2801300222d343db8af30f562d3c0038b4700322d640698b4b04c205ca00cc00b1686000c00487b5168a001c5a3801316aa1eac5a7800500222d3401b87b715e6015c00c801f876e0d2c4ff8a9524e2212415d401980162d0c1db88dd0026000c00487b700221ed41d5800700d62d1c5a287ab169e10dc5a68ded1696241c2f88793000a29b451c87451d9e1634b60824d16910046095800b062e25343d68b5905ee1b840098b55000600243db8af316860ac41a58007168e1ed45a287ab169e10dc3c9806b000a56cc99e943915722aec5598abf116e22e4a3189eb1cc6321c4bb8e992486145491292310bea067a005c009000e2d1c00187b5168a1eac5a784370f26004c5aa800512aa256c5ab82af169a4cf42f896a68013002c0089717169200240098b55000e2d1c0358005000625544a7895b16ae0abc5ac8b4d06b642ec5a98a430e5632bc10582e28023002400583170026) (ReplayFast.packedGroup 5 0x28fc3d189e5206a29ba00bcb4d000e2d1c2b1861f00060024594800100322b543da88ed12aa18144a48b431fe2005a00cc36b1bc5005e005800300021ed40048b290026001c5a3806b000a02ec2f98161247a1bd45878a5f05b60d7c0c18027147260d49538590801700040048b290026001c5a3800500061c8ca078ad5001625244a9895516b22d3400d8b43161e005c5a585630189005e005895300061c8c00087b500122ca40038b470056011c03780208017002c5ac894d000600043da80091652002c5ac894f1686034c5a582af16ae503c56a8007168e2d342f9801719fe2c3c032891a802f000c00087b500162d644a78b4301a62d2c1578b570e46001c5a380050c0a0ca45a4820b14b9002e1578b5700020024594940f15aa000c39187b50026001c5a380051256002c5a685f3002a18145a4960f11b6082c35293751486297437a8ce322364b3c8478018802b1ed470e400b855e2d5c00080091652503c56a80030f6a001c5a3806b000a185c7278cff12b60d0c58797e92fde2d0c0328ab92c5a28e44ef88bb0b2a409c09c400180122ca40098b55000e2d1c0028003168a005400b814f15aa17d400086030a322bcc00587ab12b6254c67f8b4316ae00b455d97ee80172d140098b55169e1e840038b47086e000417b8011000a4cf40954001800600245948017029e000400585df1ad201fa005c007168e2d140008b4f086e004c5aa801516b22d3400480031652005c0a78ad50bea004457988a100162d0c4598a8f063d00060098b55002a2d645a68b45000e2d1c00180091652005c0a78ad50bea16cc0028767003e2bccc17800116ae4b445a9804716961a7c04e912d1bf50006009800300122ca400b801f305e007445487230f562d145aa8b4d0a9200545ac800700d600140008b4b022e00845a9883d0fea412a00fc36922c1007600187230f562d140098b55169a152400a8b590012005c594800700d6001400f8b57055e00045a5811700422d4c41e87f520960094af4400180262d5400a8b59168a001c5a3869f0001005e00a8b59168a004c5aa8007168e01ac00280031692236c2f38017169a1a946fd8a5f14b628e45228c871d9e44dc9bc843708ba2d4c5a7900f25a220e46dc8b56802f0bdc0038b47168a2d242f380092c1e2ca40098b55000a000c4ad895316862d5c74c8b4f0f561c8cbc08ad5003a005c1b481f504c6339200bc01516b22d2446d80072c1e2d1c5a285e7000a000c0098b551d322d3c3d5872326ea0ba472a806b15e660bc016835714762aec02993830072244200ac94d01a62d2c5a2801100122ca40098b55000e2d1c03580050006)) (q (ReplayFast.packedGroup 3 0x2ae400180091652000400c8ad50f6a2d1c06980150c2e256c9df8cff001a2d0c0078b48802b2d64003806b002e2d5c00282af0016004ca1c8911157a298c55c800300122ca4000801915aa2d1c5a680150be618145a488db1a2d005e00180091652000400c8ad5000e2d1c0028953169a005c5a580d3008e2554027890716b21cac5a1806f184e013416d8b491afa2c3a00bc00300021ed40098b55000a2d3400888ed12aa005c302894916861cac5a48b5906522d4c52d8c87025d00460038b4700060024594800100322b542f985630c3e002c5a7801100262d54002834306be0d941b48b0f2d82475c5a18af300ca) (q (ReplayFast.packedGroup 2 0x43da8013000e01ac002800b002e2d5c157943912222af4531800d169600245a680150022253c476832916850026003806b002e2d5c00282af0016004ca1c89111572277c00180091652000400c8ad50f6a2d1c30b895b277e33fc5a18b0f2d8204e2006c00700d6005c5ab8005055e002c00994391222) (ReplayFast.packedGroup 0 0x6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1217555 : (runProg 6 (evenMask 217) (s1217555,get4 s1217555 0) p1217555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  intro h29 h60 h93 h122 h123 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3911 u29 29) u93 93)
  have u66 := (R (R Z3912 u29 29) u93 93)
  have u3 := (R (R Z3951 u29 29) u93 93)
  have u67 := (R (R Z3952 u29 29) u93 93)
  have u8 := (R (R Z3987 u29 29) u93 93)
  have u72 := (R (R Z3988 u29 29) u93 93)
  have u124 := (R (R (R Z4087 u29 29) u60 60) u93 93)
  have good : Claims4 f s1217555 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z947 u67 67),Z3617,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u128 Z1629 128),Z2254⟩,⟨⟨(R Z471 u66 66),Z2878,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1120 7),Z3801,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2363⟩,⟨⟨(R u6 Z635 6),(R u121 Z3137 121),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1301,Z4041,Z1301,Z1301⟩,(R u70 Z1941 70),(R u128 Z2469 128)⟩,⟨⟨(R u1 Z795 1),Z3372,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1422,Z4111,Z1422,Z1422⟩,(R u121 Z2107 121),Z2630⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2788,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z985,Z3656,Z985,Z985⟩,(R u65 Z1684 65),Z2297⟩,⟨⟨Z504,(R u57 Z2915 57),Z504,Z504⟩,⟨Z1158,Z3835,Z1158,Z1158⟩,Z1825,Z2386⟩,⟨⟨(R u70 Z676 70),(R u128 Z3188 128),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1346,Z4058,Z1346,Z1346⟩,(R u7 Z1977 7),(R u57 Z2506 57)⟩,⟨⟨Z840,Z3427,Z840,Z840⟩,⟨Z1523,Z4128,Z1523,Z1523⟩,Z2154,Z2659⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2811,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3716,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1721,Z2323⟩,⟨⟨Z533,(R u121 Z2940 121),Z533,Z533⟩,⟨Z1202,Z3880,Z1202,Z1202⟩,Z1849,Z2412⟩,⟨⟨(R u71 Z720 71),(R u128 Z3246 128),(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1374 u123 123),Z4076,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2019,Z2563⟩,⟨⟨Z878,Z3488,Z878,Z878⟩,⟨(R Z1555 u29 29),Z4147,(R Z1555 u29 29),(R Z1555 u29 29)⟩,Z2194,Z2689⟩⟩,⟨⟨⟨Z433,Z2838,Z433,Z433⟩,⟨(R u6 Z1077 6),Z3761,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,Z2341⟩,⟨⟨Z575,(R u57 Z3014 57),Z575,Z575⟩,⟨(R u121 Z1257 121),Z4024,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1895,Z2435⟩,⟨⟨Z758,Z3318,Z758,Z758⟩,⟨Z1406,Z4093,Z1406,Z1406⟩,(R u57 Z2067 57),(R Z2591 u122 122)⟩,⟨⟨Z907,Z3568,Z907,Z907⟩,Z1590,(R Z2222 u123 123),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3623,Z951,Z951⟩,(R u1 Z1644 1),(R u124 Z2259 124)⟩,⟨⟨Z477,(R Z2884 u64 64),Z477,Z477⟩,⟨(R u7 Z1129 7),Z3816,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1796 u67 67),Z2368⟩,⟨⟨(R u6 Z647 6),(R Z3155 u93 93),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4046,Z1309,Z1309⟩,(R u70 Z1949 70),(R u128 Z2477 128)⟩,⟨⟨(R u1 Z806 1),Z3378,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1494,Z4115,Z1494,Z1494⟩,Z2124,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2796,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z991,Z3666,Z991,Z991⟩,Z1695,Z2303⟩,⟨⟨Z512,(R u57 Z2919 57),Z512,Z512⟩,⟨Z1172,Z3841,Z1172,Z1172⟩,Z1829,Z2390⟩,⟨⟨Z686,(R Z3209 u122 122),Z686,Z686⟩,⟨Z1351,(R (R Z4063 u29 29) u93 93),Z1351,Z1351⟩,(R u71 Z1993 71),(R u121 Z2523 121)⟩,⟨⟨Z854,Z3434,Z854,Z854⟩,⟨(R Z1529 u93 93),Z4133,(R Z1529 u93 93),(R Z1529 u93 93)⟩,(R Z2164 u122 122),Z2674⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2815,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z3722,Z1043,Z1043⟩,Z1727,Z2327⟩,⟨⟨Z551,(R u121 Z2944 121),Z551,Z551⟩,⟨(R Z1213 u72 72),Z3884,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1860,Z2419⟩,⟨⟨(R u71 Z727 71),(R u128 (R u124 Z3291 124) 128),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1378,(R (R Z4080 u29 29) u93 93),Z1378,Z1378⟩,Z2028,Z2567⟩,⟨⟨Z886,Z3508,Z886,Z886⟩,⟨Z1567,Z4152,Z1567,Z1567⟩,Z2200,Z2696⟩⟩,⟨⟨⟨(R Z447 u2 2),Z2845,(R Z447 u2 2),(R Z447 u2 2)⟩,⟨(R u70 Z1093 70),Z3775,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2346⟩,⟨⟨Z579,(R u128 (R u124 Z3097 124) 128),Z579,Z579⟩,⟨Z1274,Z4028,Z1274,Z1274⟩,(R u6 Z1909 6),Z2442⟩,⟨⟨Z768,Z3323,Z768,Z768⟩,⟨(R u124 Z1410 124),Z4097,(R u124 Z1410 124),(R u124 Z1410 124)⟩,(R u57 Z2076 57),Z2595⟩,⟨⟨Z916,Z3574,Z916,Z916⟩,(R Z1610 u64 64),Z2227,Z2749⟩⟩⟩,⟨⟨⟨⟨Z161,Z2776,Z161,Z161⟩,⟨Z975,Z3641,Z975,Z975⟩,Z1661,(R u124 Z2263 124)⟩,⟨⟨Z484,(R u128 Z2893 128),Z484,Z484⟩,⟨(R u71 Z1144 71),Z3826,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2377⟩,⟨⟨(R u6 Z653 6),(R Z3179 u64 64),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z4050,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1962 7),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z824 65),Z3385,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1500,Z4119,Z1500,Z1500⟩,Z2140,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2802,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3692,Z998,Z998⟩,Z1701,Z2307⟩,⟨⟨(R Z521 u67 67),(R u57 Z2923 57),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1181,Z3868,Z1181,Z1181⟩,Z1837,Z2395⟩,⟨⟨(R u7 Z695 7),(R Z3232 u64 64),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1359,Z4067,Z1359,Z1359⟩,(R u71 Z2000 71),(R u121 Z2531 121)⟩,⟨⟨Z863,Z3441,Z863,Z863⟩,⟨Z1534,Z4138,Z1534,Z1534⟩,(R Z2169 u122 122),(R u124 Z2678 124)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2823,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R (R Z1056 u69 69) u93 93),Z3737,(R (R Z1056 u69 69) u93 93),(R (R Z1056 u69 69) u93 93)⟩,Z1736,Z2331⟩,⟨⟨Z555,(R u57 Z2953 57),Z555,Z555⟩,⟨(R u57 Z1220 57),Z4016,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1876 u5 5),Z2424⟩,⟨⟨Z735,(R u128 (R u124 Z3301 124) 128),Z735,Z735⟩,⟨Z1386,(R (R Z4084 u29 29) u93 93),Z1386,Z1386⟩,Z2043,Z2573⟩,⟨⟨(R Z895 u66 66),Z3514,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨Z1579,Z4157,Z1579,Z1579⟩,Z2207,Z2722⟩⟩,⟨⟨⟨Z454,Z2850,Z454,Z454⟩,⟨(R u70 Z1100 70),Z3782,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1772 u3 3),Z2354⟩,⟨⟨(R (R Z601 u5 5) u29 29),(R u57 Z3106 57),(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨Z1291,Z4033,Z1291,Z1291⟩,(R u6 Z1920 6),Z2453⟩,⟨⟨Z778,Z3333,Z778,Z778⟩,⟨(R u124 Z1414 124),Z4102,(R u124 Z1414 124),(R u124 Z1414 124)⟩,(R u57 Z2083 57),Z2616⟩,⟨⟨Z929,Z3579,Z929,Z929⟩,Z1614,Z2234,Z2753⟩⟩⟩,⟨⟨⟨⟨Z187,Z2784,Z187,Z187⟩,⟨Z979,Z3651,Z979,Z979⟩,(R u65 Z1676 65),(R u124 Z2268 124)⟩,⟨⟨(R Z495 u3 3),(R u128 Z2900 128),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1152 71),Z3830,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1806,Z2382⟩,⟨⟨(R u70 Z668 70),Z3183,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1336,Z4054,Z1336,Z1336⟩,(R u7 Z1971 7),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z832 65),Z3405,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1518,Z4124,Z1518,Z1518⟩,Z2145,Z2651⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2806,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z3710,Z1002,Z1002⟩,Z1710,Z2313⟩,⟨⟨(R Z526 u67 67),(R u57 Z2927 57),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1193,Z3876,Z1193,Z1193⟩,Z1843,Z2401⟩,⟨⟨(R u7 Z704 7),(R Z3236 u64 64),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1370 u123 123),Z4071,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2005,Z2545⟩,⟨⟨Z872,Z3470,Z872,Z872⟩,⟨Z1543,Z4142,Z1543,Z1543⟩,Z2185,Z2683⟩⟩,⟨⟨⟨Z421,Z2833,Z421,Z421⟩,⟨(R u6 Z1071 6),Z3756,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u66 66),Z2336⟩,⟨⟨Z562,(R u57 Z3010 57),Z562,Z562⟩,⟨(R u57 Z1232 57),Z4020,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,Z2430⟩,⟨⟨Z749,(R u128 (R u124 Z3308 124) 128),Z749,Z749⟩,⟨Z1402,(R (R Z4089 u29 29) u93 93),Z1402,Z1402⟩,(R Z2061 u72 72),Z2583⟩,⟨⟨Z900,Z3546,Z900,Z900⟩,⟨(R Z1584 u93 93),Z4163,(R Z1584 u93 93),(R Z1584 u93 93)⟩,(R Z2217 u123 123),Z2730⟩⟩,⟨⟨⟨Z463,Z2856,Z463,Z463⟩,⟨Z1110,Z3787,Z1110,Z1110⟩,Z1778,Z2359⟩,⟨⟨Z619,(R u57 Z3117 57),Z619,Z619⟩,⟨Z1295,Z4037,Z1295,Z1295⟩,(R u6 Z1925 6),(R Z2460 u64 64)⟩,⟨⟨(R Z789 u72 72),Z3341,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1418,Z4106,Z1418,Z1418⟩,(R u121 Z2100 121),Z2623⟩,⟨⟨Z937,Z3613,Z937,Z937⟩,(R u128 Z1622 128),Z2250,Z2757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2764,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z948 u67 67),Z3618,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u128 Z1633 128),(R u124 Z2255 124)⟩,⟨⟨(R Z472 u66 66),(R Z2880 u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1122 7),Z3803,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2365⟩,⟨⟨(R u6 Z638 6),(R u121 Z3142 121),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1303,Z4042,Z1303,Z1303⟩,(R u70 Z1944 70),(R u128 Z2471 128)⟩,⟨⟨(R u1 Z798 1),Z3373,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4112,Z1481,Z1481⟩,(R u121 Z2109 121),Z2633⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2790,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z3658,Z987,Z987⟩,(R u65 Z1685 65),Z2299⟩,⟨⟨Z506,(R u57 Z2916 57),Z506,Z506⟩,⟨Z1163,Z3837,Z1163,Z1163⟩,Z1826,Z2387⟩,⟨⟨(R u70 Z677 70),(R u128 Z3198 128),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1347,Z4059,Z1347,Z1347⟩,(R u7 Z1978 7),(R u121 Z2516 121)⟩,⟨⟨Z845,Z3430,Z845,Z845⟩,⟨Z1525,Z4130,Z1525,Z1525⟩,Z2156,Z2660⟩⟩,⟨⟨⟨Z391,Z2812,Z391,Z391⟩,⟨Z1031,Z3718,Z1031,Z1031⟩,Z1722,Z2324⟩,⟨⟨Z540,(R u121 Z2941 121),Z540,Z540⟩,⟨Z1207,Z3881,Z1207,Z1207⟩,Z1850,Z2413⟩,⟨⟨(R u71 Z721 71),(R u128 Z3247 128),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1375,(R (R Z4077 u29 29) u93 93),Z1375,Z1375⟩,Z2022,Z2564⟩,⟨⟨Z880,Z3491,Z880,Z880⟩,⟨(R Z1558 u29 29),Z4148,(R Z1558 u29 29),(R Z1558 u29 29)⟩,Z2195,(R u124 Z2690 124)⟩⟩,⟨⟨⟨Z434,Z2839,Z434,Z434⟩,⟨(R u70 Z1086 70),Z3762,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2342⟩,⟨⟨Z576,(R u57 Z3015 57),Z576,Z576⟩,⟨(R u121 Z1258 121),Z4025,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1900 u69 69),Z2436⟩,⟨⟨(R Z760 u8 8),Z3319,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1407,Z4094,Z1407,Z1407⟩,(R u57 Z2070 57),(R Z2592 u122 122)⟩,⟨⟨Z909,Z3569,Z909,Z909⟩,Z1595,Z2223,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2768,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3632,Z952,Z952⟩,(R u1 Z1647 1),Z2260⟩,⟨⟨Z478,(R Z2885 u64 64),Z478,Z478⟩,⟨(R u7 Z1130 7),Z3823,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1797 u67 67),Z2372⟩,⟨⟨(R u6 Z648 6),Z3158,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4047,Z1312,Z1312⟩,(R u70 Z1950 70),(R u128 Z2480 128)⟩,⟨⟨(R u1 Z808 1),Z3380,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1496,Z4116,Z1496,Z1496⟩,Z2135,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2797,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3670,Z992,Z992⟩,Z1696,Z2304⟩,⟨⟨Z513,(R u57 Z2920 57),Z513,Z513⟩,⟨Z1174,Z3854,Z1174,Z1174⟩,Z1833,Z2392⟩,⟨⟨(R u7 Z688 7),Z3211,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1353,Z4064,Z1353,Z1353⟩,(R u71 Z1994 71),(R u121 Z2525 121)⟩,⟨⟨Z856,Z3436,Z856,Z856⟩,⟨(R Z1530 u93 93),Z4134,(R Z1530 u93 93),(R Z1530 u93 93)⟩,(R Z2166 u122 122),(R u124 Z2675 124)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2817,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R (R Z1051 u69 69) u93 93),Z3724,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1730,Z2328⟩,⟨⟨Z552,(R (R (R u121 Z2945 121) u122 122) u123 123),Z552,Z552⟩,⟨(R Z1214 u72 72),Z3885,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1866,Z2420⟩,⟨⟨(R u71 Z729 71),(R u128 (R u124 Z3295 124) 128),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1380,(R (R Z4081 u29 29) u93 93),Z1380,Z1380⟩,(R Z2033 u8 8),Z2568⟩,⟨⟨Z889,Z3509,Z889,Z889⟩,⟨Z1569,Z4153,Z1569,Z1569⟩,Z2201,Z2700⟩⟩,⟨⟨⟨Z450,Z2846,Z450,Z450⟩,⟨(R u70 Z1095 70),Z3776,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2348⟩,⟨⟨Z581,(R u124 Z3098 124),Z581,Z581⟩,⟨Z1277,Z4030,Z1277,Z1277⟩,(R u6 Z1912 6),Z2446⟩,⟨⟨Z769,Z3327,Z769,Z769⟩,⟨(R u124 Z1411 124),Z4098,(R u124 Z1411 124),(R u124 Z1411 124)⟩,(R u57 Z2078 57),Z2607⟩,⟨⟨(R Z921 u3 3),Z3575,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1611 u64 64),Z2228,Z2750⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2780,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z976,Z3642,Z976,Z976⟩,(R u65 Z1670 65),Z2264⟩,⟨⟨Z487,(R u128 Z2894 128),Z487,Z487⟩,⟨(R u71 Z1146 71),Z3827,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1801,Z2378⟩,⟨⟨(R u70 Z661 70),(R Z3180 u64 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4051,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1965 7),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z826 65),Z3386,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1502 u29 29),Z4121,(R Z1502 u29 29),(R Z1502 u29 29)⟩,Z2141,Z2647⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2803,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3696,Z999,Z999⟩,Z1704,Z2310⟩,⟨⟨(R Z522 u67 67),(R u57 Z2924 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R Z1184 u8 8),Z3873,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1839,Z2396⟩,⟨⟨(R u7 Z697 7),(R Z3233 u64 64),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1360,Z4068,Z1360,Z1360⟩,(R u71 Z2002 71),(R u121 Z2532 121)⟩,⟨⟨(R Z866 u2 2),Z3443,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1539,Z4139,Z1539,Z1539⟩,Z2170,Z2680⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2824,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z3742,Z1057,Z1057⟩,(R Z1741 u66 66),Z2332⟩,⟨⟨Z556,(R u57 Z2954 57),Z556,Z556⟩,⟨(R u57 Z1225 57),Z4017,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1880,Z2425⟩,⟨⟨Z739,(R u128 (R u124 Z3302 124) 128),Z739,Z739⟩,⟨Z1387,(R (R Z4085 u29 29) u93 93),Z1387,Z1387⟩,Z2049,Z2577⟩,⟨⟨(R Z896 u66 66),Z3515,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨(R Z1581 u93 93),Z4158,(R Z1581 u93 93),(R Z1581 u93 93)⟩,Z2209,Z2726⟩⟩,⟨⟨⟨Z457,Z2853,Z457,Z457⟩,⟨(R u70 Z1102 70),Z3783,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,Z2356⟩,⟨⟨Z607,(R u57 Z3110 57),Z607,Z607⟩,⟨Z1292,(R (R Z4034 u29 29) u93 93),Z1292,Z1292⟩,(R u6 Z1921 6),(R Z2456 u64 64)⟩,⟨⟨Z784,Z3335,Z784,Z784⟩,⟨Z1415,Z4103,Z1415,Z1415⟩,(R u121 Z2093 121),Z2618⟩,⟨⟨Z931,Z3598,Z931,Z931⟩,Z1616,Z2236,Z2754⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2785,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z980,Z3652,Z980,Z980⟩,(R u65 Z1679 65),(R u124 Z2269 124)⟩,⟨⟨(R Z496 u3 3),(R u128 Z2902 128),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1153 71),Z3831,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1820,Z2383⟩,⟨⟨(R u70 Z670 70),(R Z3184 u64 64),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1339,Z4055,Z1339,Z1339⟩,(R u7 Z1973 7),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z834 65),Z3415,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1519,Z4125,Z1519,Z1519⟩,Z2148,Z2653⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2807,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z3712,Z1003,Z1003⟩,(R Z1715 u2 2),Z2316⟩,⟨⟨Z527,(R u57 Z2928 57),Z527,Z527⟩,⟨Z1194,Z3877,Z1194,Z1194⟩,Z1846,Z2409⟩,⟨⟨(R u7 Z706 7),Z3237,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1371 u123 123),Z4072,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2011,Z2547⟩,⟨⟨Z873,Z3472,Z873,Z873⟩,⟨Z1544,Z4143,Z1544,Z1544⟩,Z2188,(R u124 Z2684 124)⟩⟩,⟨⟨⟨Z424,Z2835,Z424,Z424⟩,⟨(R u6 Z1073 6),Z3758,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1745 u66 66),Z2337⟩,⟨⟨Z568,(R u57 Z3011 57),Z568,Z568⟩,⟨(R u121 Z1246 121),Z4021,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1889,Z2431⟩,⟨⟨Z751,(R u128 (R u124 Z3309 124) 128),Z751,Z751⟩,⟨Z1403,Z4090,Z1403,Z1403⟩,(R Z2062 u72 72),Z2586⟩,⟨⟨Z902,Z3563,Z902,Z902⟩,⟨(R Z1586 u93 93),Z4164,(R Z1586 u93 93),(R Z1586 u93 93)⟩,(R Z2219 u123 123),Z2732⟩⟩,⟨⟨⟨Z466,Z2857,Z466,Z466⟩,⟨(R u7 Z1113 7),Z3789,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1780,Z2360⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R u57 Z3122 57),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,⟨Z1297,Z4038,Z1297,Z1297⟩,(R u70 Z1935 70),(R Z2461 u64 64)⟩,⟨⟨(R Z790 u72 72),Z3351,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨(R u124 Z1419 124),Z4107,(R u124 Z1419 124),(R u124 Z1419 124)⟩,(R u121 Z2102 121),Z2624⟩,⟨⟨Z939,Z3614,Z939,Z939⟩,(R u128 Z1623 128),Z2251,Z2758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2765,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z949 u67 67),Z3619,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1634,(R u124 Z2257 124)⟩,⟨⟨(R Z473 u66 66),(R Z2881 u64 64),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1124 7),Z3805,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u67 67),Z2366⟩,⟨⟨(R u6 Z641 6),(R u121 Z3143 121),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1306,Z4043,Z1306,Z1306⟩,(R u70 Z1946 70),(R u128 Z2473 128)⟩,⟨⟨(R u1 Z800 1),Z3375,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1492,Z4113,Z1492,Z1492⟩,Z2112,Z2636⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2791,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3660,Z989,Z989⟩,Z1687,Z2301⟩,⟨⟨Z507,(R u57 Z2917 57),Z507,Z507⟩,⟨Z1168,Z3839,Z1168,Z1168⟩,Z1827,Z2388⟩,⟨⟨(R u70 Z679 70),(R u128 Z3199 128),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1348,Z4061,Z1348,Z1348⟩,(R u71 Z1988 71),(R u121 Z2519 121)⟩,⟨⟨Z847,Z3432,Z847,Z847⟩,⟨Z1526,Z4131,Z1526,Z1526⟩,Z2158,Z2663⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2813,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z3719,Z1034,Z1034⟩,Z1724,Z2325⟩,⟨⟨Z549,(R u121 Z2942 121),Z549,Z549⟩,⟨(R Z1210 u72 72),Z3882,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1851,Z2414⟩,⟨⟨(R u71 Z723 71),Z3257,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1376,(R (R Z4078 u29 29) u93 93),Z1376,Z1376⟩,Z2023,Z2565⟩,⟨⟨Z882,Z3495,Z882,Z882⟩,⟨Z1565,Z4149,Z1565,Z1565⟩,Z2196,(R u124 Z2691 124)⟩⟩,⟨⟨⟨Z437,Z2843,Z437,Z437⟩,⟨(R u70 Z1089 70),Z3763,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2343⟩,⟨⟨Z577,(R u128 (R u124 Z3095 124) 128),Z577,Z577⟩,⟨(R Z1263 u93 93),Z4026,(R Z1263 u93 93),(R Z1263 u93 93)⟩,(R Z1901 u69 69),Z2437⟩,⟨⟨(R Z761 u8 8),Z3320,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨(R u124 Z1408 124),Z4095,(R u124 Z1408 124),(R u124 Z1408 124)⟩,(R u57 Z2072 57),(R Z2593 u122 122)⟩,⟨⟨Z911,Z3570,Z911,Z911⟩,Z1599,Z2224,Z2747⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2770,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z957,Z3633,Z957,Z957⟩,(R u1 Z1656 1),(R u124 Z2261 124)⟩,⟨⟨Z480,(R u128 Z2887 128),Z480,Z480⟩,⟨(R u71 Z1139 71),Z3824,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1798 u67 67),Z2374⟩,⟨⟨(R u6 Z650 6),Z3167,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1317 u122 122),Z4048,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1951 70),Z2483⟩,⟨⟨Z814,Z3382,Z814,Z814⟩,⟨Z1497,Z4117,Z1497,Z1497⟩,Z2138,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2800,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z993,Z3689,Z993,Z993⟩,Z1698,Z2305⟩,⟨⟨Z516,(R u57 Z2921 57),Z516,Z516⟩,⟨Z1176,Z3861,Z1176,Z1176⟩,Z1834,Z2393⟩,⟨⟨(R u7 Z691 7),Z3228,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1354,Z4065,Z1354,Z1354⟩,(R u71 Z1997 71),(R u121 Z2528 121)⟩,⟨⟨Z858,Z3437,Z858,Z858⟩,⟨(R Z1531 u93 93),Z4135,(R Z1531 u93 93),(R Z1531 u93 93)⟩,(R Z2167 u122 122),Z2676⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2820,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1054 u69 69) u93 93),Z3733,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,Z1731,Z2329⟩,⟨⟨Z553,(R u57 Z2951 57),Z553,Z553⟩,⟨(R Z1215 u72 72),Z3886,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1874 u5 5),Z2421⟩,⟨⟨(R u71 Z730 71),(R u128 (R u124 Z3296 124) 128),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1381,(R (R Z4082 u29 29) u93 93),Z1381,Z1381⟩,(R Z2034 u8 8),Z2570⟩,⟨⟨(R Z892 u66 66),Z3510,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1570,Z4154,Z1570,Z1570⟩,Z2203,Z2703⟩⟩,⟨⟨⟨Z451,Z2847,Z451,Z451⟩,⟨(R u70 Z1097 70),Z3778,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1768 u3 3),Z2351⟩,⟨⟨Z584,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z584,Z584⟩,⟨Z1286,Z4031,Z1286,Z1286⟩,(R u6 Z1915 6),Z2448⟩,⟨⟨Z771,Z3328,Z771,Z771⟩,⟨Z1412,Z4100,Z1412,Z1412⟩,(R u57 Z2080 57),Z2613⟩,⟨⟨Z926,Z3577,Z926,Z926⟩,(R Z1612 u64 64),Z2230,Z2751⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2782,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z977,Z3644,Z977,Z977⟩,(R u65 Z1673 65),(R u124 Z2265 124)⟩,⟨⟨Z490,(R u128 Z2896 128),Z490,Z490⟩,⟨(R u71 Z1148 71),Z3828,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1802,Z2379⟩,⟨⟨(R u70 Z664 70),(R Z3181 u64 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4052,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1967 7),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z828 65),Z3388,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1505 u29 29),Z4122,(R Z1505 u29 29),(R Z1505 u29 29)⟩,Z2142,Z2648⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2804,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1000,Z3707,Z1000,Z1000⟩,Z1705,Z2311⟩,⟨⟨(R Z524 u67 67),(R u57 Z2925 57),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1190,Z3874,Z1190,Z1190⟩,Z1840,Z2398⟩,⟨⟨(R u7 Z700 7),(R Z3234 u64 64),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1362,Z4069,Z1362,Z1362⟩,(R u71 Z2003 71),Z2537⟩,⟨⟨(R Z868 u2 2),Z3445,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1540,Z4140,Z1540,Z1540⟩,Z2179,(R u124 Z2681 124)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2829,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1060 6),Z3746,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u66 66),Z2333⟩,⟨⟨Z557,(R u57 Z2955 57),Z557,Z557⟩,⟨(R u57 Z1226 57),(R (R Z4018 u29 29) u93 93),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2427⟩,⟨⟨Z745,(R u128 (R u124 Z3303 124) 128),Z745,Z745⟩,⟨Z1389,(R (R Z4086 u29 29) u93 93),Z1389,Z1389⟩,(R Z2059 u72 72),Z2579⟩,⟨⟨(R Z897 u66 66),Z3519,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨(R Z1582 u93 93),Z4160,(R Z1582 u93 93),(R Z1582 u93 93)⟩,Z2211,Z2728⟩⟩,⟨⟨⟨Z459,Z2854,Z459,Z459⟩,⟨(R u70 Z1103 70),Z3784,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,Z2357⟩,⟨⟨Z610,(R u57 Z3111 57),Z610,Z610⟩,⟨Z1293,Z4035,Z1293,Z1293⟩,(R u6 Z1923 6),(R Z2458 u64 64)⟩,⟨⟨(R Z786 u72 72),Z3337,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R u124 Z1416 124),Z4104,(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R u121 Z2096 121),Z2619⟩,⟨⟨Z933,Z3602,Z933,Z933⟩,(R u128 Z1617 128),Z2238,Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2786,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z981,Z3653,Z981,Z981⟩,(R u65 Z1681 65),Z2271⟩,⟨⟨(R Z500 u3 3),Z2908,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1155 71),Z3832,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1823,Z2384⟩,⟨⟨(R u70 Z673 70),(R u128 Z3186 128),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1344,Z4056,Z1344,Z1344⟩,(R u7 Z1974 7),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z835 65),Z3424,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1520,Z4126,Z1520,Z1520⟩,Z2150,Z2654⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2808,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z3713,Z1004,Z1004⟩,(R Z1716 u2 2),Z2318⟩,⟨⟨Z528,(R u57 Z2929 57),Z528,Z528⟩,⟨Z1196,Z3878,Z1196,Z1196⟩,Z1847,Z2410⟩,⟨⟨(R u71 Z714 71),(R u128 Z3241 128),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1372 u123 123),Z4073,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2016,Z2560⟩,⟨⟨Z875,Z3481,Z875,Z875⟩,⟨Z1552,Z4145,Z1552,Z1552⟩,Z2191,(R u124 Z2687 124)⟩⟩,⟨⟨⟨Z425,Z2836,Z425,Z425⟩,⟨(R u6 Z1074 6),Z3759,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2339⟩,⟨⟨Z571,(R u57 Z3012 57),Z571,Z571⟩,⟨(R u121 Z1251 121),Z4022,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,Z2432⟩,⟨⟨Z752,(R u128 Z3314 128),Z752,Z752⟩,⟨Z1404,Z4091,Z1404,Z1404⟩,(R Z2063 u72 72),(R Z2588 u122 122)⟩,⟨⟨Z903,Z3564,Z903,Z903⟩,⟨Z1587,Z4167,Z1587,Z1587⟩,(R Z2220 u123 123),Z2734⟩⟩,⟨⟨⟨(R Z468 u66 66),Z2859,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1116 7),Z3791,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,Z2361⟩,⟨⟨(R (R Z632 u69 69) u93 93),(R u121 Z3132 121),(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,⟨Z1298,Z4039,Z1298,Z1298⟩,(R u70 Z1938 70),(R u128 Z2464 128)⟩,⟨⟨(R Z791 u72 72),Z3352,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨(R u124 Z1420 124),Z4108,(R u124 Z1420 124),(R u124 Z1420 124)⟩,(R u121 Z2104 121),Z2626⟩,⟨⟨Z942,Z3615,Z942,Z942⟩,(R u128 Z1626 128),(R u124 Z2252 124),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2766,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u67 67),Z3620,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1640,Z2258⟩,⟨⟨Z474,(R Z2883 u64 64),Z474,Z474⟩,⟨(R u7 Z1127 7),Z3806,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1795 u67 67),Z2367⟩,⟨⟨(R u6 Z644 6),(R u121 Z3148 121),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z4044,Z1307,Z1307⟩,(R u70 Z1947 70),(R u128 Z2475 128)⟩,⟨⟨(R u1 Z804 1),Z3376,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1493,Z4114,Z1493,Z1493⟩,Z2117,Z2639⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2792,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3661,Z990,Z990⟩,Z1693,Z2302⟩,⟨⟨Z510,(R u57 Z2918 57),Z510,Z510⟩,⟨Z1170,Z3840,Z1170,Z1170⟩,Z1828,Z2389⟩,⟨⟨Z682,(R u128 Z3200 128),Z682,Z682⟩,⟨Z1350,Z4062,Z1350,Z1350⟩,(R u71 Z1991 71),(R u121 Z2522 121)⟩,⟨⟨Z849,Z3433,Z849,Z849⟩,⟨(R Z1528 u93 93),Z4132,(R Z1528 u93 93),(R Z1528 u93 93)⟩,Z2161,Z2666⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2814,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1037,Z3721,Z1037,Z1037⟩,Z1725,Z2326⟩,⟨⟨Z550,(R u121 Z2943 121),Z550,Z550⟩,⟨(R Z1212 u72 72),Z3883,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1852,Z2415⟩,⟨⟨(R u71 Z726 71),(R Z3263 u123 123),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1377,(R (R Z4079 u29 29) u93 93),Z1377,Z1377⟩,Z2025,Z2566⟩,⟨⟨Z884,Z3500,Z884,Z884⟩,⟨Z1566,Z4151,Z1566,Z1566⟩,Z2198,(R u124 Z2693 124)⟩⟩,⟨⟨⟨Z440,Z2844,Z440,Z440⟩,⟨(R u70 Z1091 70),Z3764,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,Z2345⟩,⟨⟨Z578,(R u128 (R u124 Z3096 124) 128),Z578,Z578⟩,⟨Z1269,Z4027,Z1269,Z1269⟩,Z1905,Z2439⟩,⟨⟨Z766,Z3321,Z766,Z766⟩,⟨Z1409,Z4096,Z1409,Z1409⟩,(R u57 Z2074 57),Z2594⟩,⟨⟨Z913,Z3572,Z913,Z913⟩,(R Z1609 u64 64),Z2225,Z2748⟩⟩⟩,⟨⟨⟨⟨Z141,Z2771,Z141,Z141⟩,⟨Z973,Z3635,Z973,Z973⟩,(R u1 Z1659 1),Z2262⟩,⟨⟨Z481,(R u128 Z2890 128),Z481,Z481⟩,⟨(R u71 Z1142 71),Z3825,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2376⟩,⟨⟨(R u6 Z651 6),Z3178,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1318 u122 122),(R (R Z4049 u29 29) u93 93),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1952,Z2488⟩,⟨⟨(R u65 Z821 65),Z3384,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1499,Z4118,Z1499,Z1499⟩,Z2139,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2801,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3690,Z994,Z994⟩,Z1699,Z2306⟩,⟨⟨Z519,(R u57 Z2922 57),Z519,Z519⟩,⟨Z1178,Z3866,Z1178,Z1178⟩,Z1835,Z2394⟩,⟨⟨(R u7 Z694 7),Z3231,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,Z4066,Z1356,Z1356⟩,(R u71 Z1999 71),(R u121 Z2529 121)⟩,⟨⟨Z860,Z3439,Z860,Z860⟩,⟨(R Z1532 u93 93),Z4136,(R Z1532 u93 93),(R Z1532 u93 93)⟩,(R Z2168 u122 122),Z2677⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2821,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R (R Z1055 u69 69) u93 93),Z3735,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,Z1733,Z2330⟩,⟨⟨Z554,(R u57 Z2952 57),Z554,Z554⟩,⟨Z1216,Z4015,Z1216,Z1216⟩,(R Z1875 u5 5),Z2422⟩,⟨⟨(R u71 Z732 71),(R u128 (R u124 Z3297 124) 128),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1383,(R (R Z4083 u29 29) u93 93),Z1383,Z1383⟩,Z2042,Z2571⟩,⟨⟨(R Z894 u66 66),Z3512,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1578,Z4156,Z1578,Z1578⟩,Z2205,Z2721⟩⟩,⟨⟨⟨Z453,Z2849,Z453,Z453⟩,⟨(R u70 Z1099 70),Z3780,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u3 3),Z2353⟩,⟨⟨Z587,Z3105,Z587,Z587⟩,⟨Z1290,Z4032,Z1290,Z1290⟩,(R u6 Z1918 6),Z2450⟩,⟨⟨Z777,Z3331,Z777,Z777⟩,⟨Z1413,Z4101,Z1413,Z1413⟩,(R u57 Z2081 57),Z2615⟩,⟨⟨Z928,Z3578,Z928,Z928⟩,(R Z1613 u64 64),Z2232,Z2752⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2783,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z978,Z3645,Z978,Z978⟩,(R u65 Z1675 65),(R u124 Z2266 124)⟩,⟨⟨Z493,(R u128 Z2899 128),Z493,Z493⟩,⟨(R u71 Z1150 71),Z3829,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,Z2381⟩,⟨⟨(R u70 Z667 70),(R Z3182 u64 64),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,Z4053,Z1322,Z1322⟩,(R u7 Z1968 7),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z830 65),Z3390,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1506 u29 29),Z4123,(R Z1506 u29 29),(R Z1506 u29 29)⟩,Z2143,Z2650⟩⟩,⟨⟨⟨Z368,Z2805,Z368,Z368⟩,⟨Z1001,Z3708,Z1001,Z1001⟩,Z1707,Z2312⟩,⟨⟨(R Z525 u67 67),(R u57 Z2926 57),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1191,Z3875,Z1191,Z1191⟩,Z1841,Z2399⟩,⟨⟨(R u7 Z703 7),(R Z3235 u64 64),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1365,Z4070,Z1365,Z1365⟩,(R u71 Z2004 71),Z2541⟩,⟨⟨(R Z870 u2 2),Z3446,(R Z870 u2 2),(R Z870 u2 2)⟩,⟨Z1541,Z4141,Z1541,Z1541⟩,Z2181,(R u124 Z2682 124)⟩⟩,⟨⟨⟨Z417,Z2832,Z417,Z417⟩,⟨(R u6 Z1069 6),Z3749,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1743 u66 66),Z2335⟩,⟨⟨Z561,(R u57 Z2956 57),Z561,Z561⟩,⟨(R u57 Z1231 57),Z4019,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1884,Z2429⟩,⟨⟨Z746,(R u128 (R u124 Z3307 124) 128),Z746,Z746⟩,⟨Z1392,(R (R Z4088 u29 29) u93 93),Z1392,Z1392⟩,(R Z2060 u72 72),Z2580⟩,⟨⟨Z898,Z3524,Z898,Z898⟩,⟨(R Z1583 u93 93),Z4161,(R Z1583 u93 93),(R Z1583 u93 93)⟩,Z2214,Z2729⟩⟩,⟨⟨⟨Z460,Z2855,Z460,Z460⟩,⟨Z1105,Z3786,Z1105,Z1105⟩,Z1777,Z2358⟩,⟨⟨Z613,(R u57 Z3116 57),Z613,Z613⟩,⟨Z1294,Z4036,Z1294,Z1294⟩,(R u6 Z1924 6),(R Z2459 u64 64)⟩,⟨⟨(R Z787 u72 72),Z3339,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨(R u124 Z1417 124),Z4105,(R u124 Z1417 124),(R u124 Z1417 124)⟩,(R u121 Z2098 121),Z2620⟩,⟨⟨Z935,Z3610,Z935,Z935⟩,(R u128 Z1620 128),Z2241,Z2756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2787,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z982,Z3654,Z982,Z982⟩,(R u65 Z1682 65),Z2276⟩,⟨⟨Z503,(R u57 Z2914 57),Z503,Z503⟩,⟨(R u71 Z1156 71),Z3833,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1824,Z2385⟩,⟨⟨(R u70 Z674 70),(R u128 Z3187 128),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1345,Z4057,Z1345,Z1345⟩,(R u7 Z1976 7),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z837 65),Z3425,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1522,Z4127,Z1522,Z1522⟩,Z2152,Z2657⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2809,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3715,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R Z1718 u2 2),Z2320⟩,⟨⟨Z529,(R u121 Z2939 121),Z529,Z529⟩,⟨Z1200,Z3879,Z1200,Z1200⟩,Z1848,Z2411⟩,⟨⟨(R u71 Z717 71),(R u128 Z3245 128),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1373 u123 123),Z4075,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2017,Z2562⟩,⟨⟨Z876,Z3486,Z876,Z876⟩,⟨Z1553,Z4146,Z1553,Z1553⟩,Z2193,(R u124 Z2688 124)⟩⟩,⟨⟨⟨Z431,Z2837,Z431,Z431⟩,⟨(R u6 Z1076 6),Z3760,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,Z2340⟩,⟨⟨Z574,(R u57 Z3013 57),Z574,Z574⟩,⟨(R u121 Z1252 121),Z4023,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,Z2433⟩,⟨⟨Z755,Z3317,Z755,Z755⟩,⟨(R u124 Z1405 124),Z4092,(R u124 Z1405 124),(R u124 Z1405 124)⟩,Z2064,(R Z2589 u122 122)⟩,⟨⟨Z905,Z3566,Z905,Z905⟩,Z1589,(R Z2221 u123 123),Z2738⟩⟩,⟨⟨⟨(R Z469 u66 66),Z2875,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1118 7),Z3792,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2362⟩,⟨⟨Z633,(R u121 Z3136 121),Z633,Z633⟩,⟨Z1300,Z4040,Z1300,Z1300⟩,(R u70 Z1940 70),(R u128 Z2467 128)⟩,⟨⟨Z792,Z3353,Z792,Z792⟩,⟨(R u124 Z1421 124),Z4109,(R u124 Z1421 124),(R u124 Z1421 124)⟩,(R u121 Z2106 121),Z2627⟩,⟨⟨(R Z945 u67 67),Z3616,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u128 Z1628 128),Z2253,Z2761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1217555 ok1217555)
