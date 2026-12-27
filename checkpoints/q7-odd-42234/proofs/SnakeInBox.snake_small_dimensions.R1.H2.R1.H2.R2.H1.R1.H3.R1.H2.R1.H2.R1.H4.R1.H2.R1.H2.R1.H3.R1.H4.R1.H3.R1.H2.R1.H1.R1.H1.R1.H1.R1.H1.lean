import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2314743 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 3391869) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728417) (lf 122060489179290)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (lf 4228259887) (lf 57730333745223) (lf 53332555800609)) (node (node (lf 6241361947) (lf 3178801) (lf 6241361947) (lf 6241361947)) (lf 1387141674337337364) (lf 15906513101) (lf 57731273269289)) (node (node (lf 1008911880453079192) (lf 3539285) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 499741) (lf 6241853509) (lf 61030076833839))) (node (node (node (lf 13423149193) (lf 8255266907) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123400) (lf 119858042454056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97322144410151951708749891) (lf 761885)) (node (node (lf 963857191877664914) (lf 3260687) (lf 963857191877664914) (lf 963857191877664914)) (lf 16040452263) (lf 119310502125705) (lf 123709890961569)) (node (node (lf 14832345237) (lf 3211577) (lf 14832345237) (lf 14832345237)) (lf 855785096552431766) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 2751766563) (lf 3318163) (lf 2751766563) (lf 2751766563)) (lf 69823350956063) (lf 103367511432038939215151126) (lf 131407411994831))) (node (node (node (lf 13825851550) (lf 14093884496544902398014) (lf 13825851550) (lf 13825851550)) (node (lf 129204227498147) (lf 139650862661696) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 69825498701855)) (node (node (lf 119309428007063) (lf 3162395) (lf 119309428007063) (lf 119309428007063)) (lf 106114751783085) (lf 12175328513094859710530) (lf 13060772241828601151522)) (node (node (lf 12819112095) (lf 3440961) (lf 12819112095) (lf 12819112095)) (lf 101717107875993) (lf 62128917192783) (lf 131407411765419)) (node (node (lf 56628003266595) (lf 3457383) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117047) (lf 53332287348761) (lf 62129722695729))) (node (node (node (lf 1677893651) (lf 141303419248833) (lf 1677893651) (lf 1677893651)) (node (lf 7315365933) (lf 139653681234026) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 87421711769747) (lf 3227941) (lf 87421711769747) (lf 87421711769747)) (lf 417811) (lf 5167996997) (lf 108203214782563847118798918)) (node (node (lf 53330676293661) (lf 3424585) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 819750800968704162) (lf 3441009) (lf 819750800968704162) (lf 819750800968704162)) (lf 35738356162593) (lf 52233044189211) (lf 141303419314385)))) (node (node (node (node (lf 1335443) (lf 8523800663) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 3506557) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 53332555816989)) (node (node (lf 10256777044239291965458) (lf 3178761) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 7449468971) (lf 48933166948361) (lf 12986944728738600452128)) (node (node (lf 4093878293) (lf 3375413) (lf 4093878293) (lf 4093878293)) (lf 31339772698647) (lf 8707854109071898132676) (lf 1621357445551554600)) (node (node (lf 6644080675) (lf 3473751) (lf 6644080675) (lf 6644080675)) (lf 105565801365660) (lf 1531274456747098180) (lf 69826438291503))) (node (node (node (lf 147339658756124) (lf 208915397443676) (lf 147339658756124) (lf 147339658756124)) (node (lf 32438747504683) (lf 105565330604086) (lf 32438747504683) (lf 32438747504683)) (lf 111063963566275) (lf 123160135155868)) (node (node (lf 31337759301653) (lf 3490067) (lf 31337759301653) (lf 31337759301653)) (lf 62125695688749) (lf 8560226109437932765320) (lf 141302345441441)) (node (node (lf 2214846491) (lf 3359035) (lf 2214846491) (lf 2214846491)) (lf 3825655849) (lf 16040730831) (lf 59930565173323)) (node (node (lf 95119098552483) (lf 3440993) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 122610110881943) (lf 140203773452495))) (node (node (node (lf 3422724115) (lf 141304358887647) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 119861129461846) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 69825364451407)) (node (node (lf 7969822190145161576596) (lf 3391773) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132504104607919) (lf 120410282221763) (lf 1941701)) (node (node (lf 14966579355) (lf 3457347) (lf 14966579355) (lf 14966579355)) (lf 105565532782744) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 10847144907794660253730) (lf 3228009) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 105015911309471) (lf 5973286937) (lf 13577312605488242360368))) (node (node (node (lf 1946361877) (lf 141303352131776) (lf 1946361877) (lf 1946361877)) (lf 12684992683) (lf 963883583378350274) (lf 140202699612375)) (node (node (lf 120407060603027) (lf 3227943) (lf 120407060603027) (lf 120407060603027)) (lf 3959840803) (lf 6241787981) (lf 108203214782563297027211302)) (node (node (lf 10625756967207516225564) (lf 3195211) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 4362575931) (lf 1080987069898670284) (lf 16175177901)) (node (node (lf 1035927981531652258) (lf 3539313) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11806208975238511067168) (lf 104576584825608357357961242) (lf 8892402629997261095088)))) (node (node (node (node (lf 1122313) (lf 7986667575) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 3408255) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 6241869901)) (node (node (lf 100615985504407) (lf 3195149) (lf 100615985504407) (lf 100615985504407)) (lf 11879702699) (lf 99135754527523827993837576) (lf 123710025212113)) (node (node (lf 10805813403) (lf 3506485) (lf 10805813403) (lf 10805813403)) (lf 93696104703966975552176150) (lf 6376005711) (lf 132506789404873)) (node (node (lf 3422904355) (lf 3277145) (lf 3422904355) (lf 3422904355)) (lf 35738356244535) (lf 1531274456746983444) (lf 132507192090831))) (node (node (node (lf 13691617436) (lf 208914457788476) (lf 13691617436) (lf 13691617436)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (lf 5167947843) (lf 53332690034775)) (node (node (lf 84628054252196339615170568) (lf 3227927) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737416605737) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 2080595991) (lf 3522875) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 14966972615) (lf 61030076801067)) (node (node (lf 94569275629730) (lf 3162467) (lf 94569275629730) (lf 94569275629730)) (lf 96111964126363120197550110) (lf 118761685827734) (lf 8855513644349823500462))) (node (node (node (lf 3422773267) (lf 140754603065534) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 1785946) (lf 1417261) (lf 1417261)) (lf 12027664488512367419458) (lf 105784551419033653416149022)) (node (node (lf 1269787) (lf 3244321) (lf 1269787) (lf 1269787)) (lf 132504104607913) (lf 129206509461699) (lf 61029942616163)) (node (node (lf 8191210140627843104918) (lf 3227973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124558541550665754) (lf 114912858317001) (lf 62129722712109)) (node (node (lf 127004935774371) (lf 3441003) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 123709622509721) (lf 132507192107217))) (node (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 15906250925) (lf 1035945575865442498) (lf 140202699579599)) (node (node (lf 120409073901723) (lf 3424553) (lf 120409073901723) (lf 120409073901723)) (lf 4094058517) (lf 7315628109) (lf 130857454854342)) (node (node (lf 123708011454623) (lf 3178833) (lf 123708011454623) (lf 123708011454623)) (lf 4094124077) (lf 680003) (lf 69826572574827)) (node (node (lf 57727112241189) (lf 3473779) (lf 57727112241189) (lf 57727112241189)) (lf 141300197744829) (lf 122610379350219) (lf 1007735)))) (node (node (node (node (lf 145140367032329) (lf 1007675) (lf 145140367032329) (lf 145140367032329)) (node (lf 6789194545579406164104) (lf 3539327) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 6510321693)) (node (node (lf 118208171532435) (lf 3326221) (lf 118208171532435) (lf 118208171532435)) (lf 11745452199) (lf 119310502125765) (lf 141302345490641)) (node (node (lf 10805813397) (lf 3424567) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 7449731147) (lf 16175145129)) (node (node (lf 11476967587) (lf 3490139) (lf 11476967587) (lf 11476967587)) (lf 35738356211759) (lf 52232641470487) (lf 132507192058031))) (node (node (node (lf 148439304618014) (lf 69826975096895) (lf 148439304618014) (lf 148439304618014)) (node (lf 10994736881380318609451) (lf 139650460008506) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13490495683) (lf 53332690001999)) (node (node (lf 101715631349911) (lf 3424537) (lf 101715631349911) (lf 101715631349911)) (lf 11215908654132681343016) (lf 58829174300739) (lf 6913024067)) (node (node (lf 6375596055) (lf 3309887) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 1712209) (lf 109412288176133265261412394)) (node (node (lf 56627600613411) (lf 3342691) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 6510288983) (lf 1974385))) (node (node (node (lf 10403094675) (lf 140203706269886) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 127007083520195) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3424547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1080969475564880040) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 53328528793625) (lf 3227975) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 132505178595529) (lf 7584194605)) (node (node (lf 100617059360931) (lf 3285391) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 119311374549144) (lf 141303419363537))) (node (node (node (lf 47830433718291) (lf 3326211) (lf 47830433718291) (lf 47830433718291)) (lf 8707709976289488486564) (lf 57729259987013) (lf 9371950412022486253726)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (lf 1387141674337452068) (lf 14832738507) (lf 130857387475110)) (node (node (lf 123708011454617) (lf 3391829) (lf 123708011454617) (lf 123708011454617)) (lf 532541) (lf 5839151123) (lf 69826572574799)) (node (node (lf 31339370061861) (lf 3449251) (lf 31339370061861) (lf 31339370061861)) (lf 106115557171377) (lf 122060556427466) (lf 1007715))))) (node (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 89464347826474012186542088) (lf 3416479) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115288670369) (lf 1810525)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (lf 7449485359) (lf 48933703852101) (lf 12986944728738600517712)) (node (node (lf 2214830101) (lf 3211569) (lf 2214830101) (lf 2214830101)) (lf 1499191) (lf 14832738501) (lf 62129453998121)) (node (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 6241853461) (lf 69826438324303))) (node (node (node (lf 368669) (lf 8255266875) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 123156577386536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 963870386419851410) (lf 3293455) (lf 963870386419851410) (lf 963870386419851410)) (lf 16040583343) (lf 119311039013061) (lf 141302345474257)) (node (node (lf 14832607389) (lf 3227961) (lf 14832607389) (lf 14832607389)) (lf 104465886920854) (lf 14027448523) (lf 61030211084387)) (node (node (lf 3020202019) (lf 3342687) (lf 3020202019) (lf 3020202019)) (lf 34638576148527) (lf 103367511405016791359471638) (lf 131407411994799))) (node (node (node (lf 1204243) (lf 14093884496544365527102) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 52232909938767)) (node (node (lf 119309428007061) (lf 3195163) (lf 119309428007061) (lf 119309428007061)) (lf 132503030849709) (lf 113813212455107) (lf 1941737)) (node (node (lf 14966595743) (lf 3522881) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 53331750395977) (lf 130857723322570)) (node (node (lf 56628540137507) (lf 3506535) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 48934106505241) (lf 13577312605488510992464))) (node (node (node (lf 1677893651) (lf 141304291786976) (lf 1677893651) (lf 1677893651)) (node (lf 90673421238059478307651620) (lf 1966192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 102815008792731) (lf 3309861) (lf 102815008792731) (lf 102815008792731)) (lf 3959873587) (lf 6241755211) (lf 108203214782563847118798886)) (node (node (lf 53330676293657) (lf 3457353) (lf 53330676293657) (lf 53330676293657)) (lf 104466155389082) (lf 132506252353737) (lf 15906726093)) (node (node (lf 1035923583082487970) (lf 3457393) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 11806208975238779568176) (lf 52232909905995) (lf 132506789224625)))) (node (node (node (node (lf 1597587) (lf 8523800631) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 3539325) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 6241869901)) (node (node (lf 87421443301523) (lf 3211529) (lf 87421443301523) (lf 87421443301523)) (lf 4228243495) (lf 57730333810761) (lf 12986944728738332016672)) (node (node (lf 6241361941) (lf 3391797) (lf 6241361941) (lf 6241361941)) (lf 93694038668630720082395158) (lf 1695823) (lf 16175145191)) (node (node (lf 2886000675) (lf 3490135) (lf 2886000675) (lf 2886000675)) (lf 103916332482716) (lf 1531274456747098132) (lf 110620845065368920025317422))) (node (node (node (lf 1417373) (lf 208915397443644) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 1490998) (lf 32438613270563) (lf 32438613270563)) (lf 1613893) (lf 121510666272924)) (node (node (lf 31338296188951) (lf 3522835) (lf 31338296188951) (lf 31338296188951)) (lf 35737416622121) (lf 8560262138234951729288) (lf 9445746397716005191888)) (node (node (lf 2214846487) (lf 3391803) (lf 2214846487) (lf 2214846487)) (lf 3825655833) (lf 13893198023) (lf 59930565173291)) (node (node (lf 11342749859) (lf 3473761) (lf 11342749859) (lf 11342749859)) (lf 69823216705567) (lf 122609976533143) (lf 140203773452463))) (node (node (node (lf 1812127763) (lf 141304358887615) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 1753174) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 69825364451359)) (node (node (lf 7969822186296669536392) (lf 3490077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106114751766697) (lf 129206375243971) (lf 15906414757)) (node (node (lf 12819095703) (lf 3490115) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 12396644407632502292552) (lf 1941613)) (node (node (lf 10847144912193109418018) (lf 3260777) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 140200551866551) (lf 53332287234073) (lf 13577312604388730732592))) (node (node (node (lf 1946361877) (lf 3162371) (lf 1946361877) (lf 1946361877)) (lf 15906218155) (lf 1035941177416278210) (lf 122610245099679)) (node (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (lf 3959840787) (lf 7315529805) (lf 131407277777095)) (node (node (lf 123705863954589) (lf 3342667) (lf 123705863954589) (lf 123705863954589)) (lf 4094124077) (lf 1080987069898670280) (lf 1080994218401956012)) (node (node (lf 1384489) (lf 3359091) (lf 1384489) (lf 1384489)) (lf 11806208974138999439392) (lf 104576584825608357357895706) (lf 9445818464107209818288)))) (node (node (node (node (lf 40134926082057) (lf 1040507) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 3441023) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 6241869853)) (node (node (lf 118208171548823) (lf 3244301) (lf 118208171548823) (lf 118208171548823)) (lf 11879702695) (lf 99135754527527676485877768) (lf 141302345490653)) (node (node (lf 10537361557) (lf 3522869) (lf 10537361557) (lf 10537361557)) (lf 93696104730988573316399126) (lf 7449747535) (lf 132506789404841)) (node (node (lf 6644129827) (lf 3359067) (lf 6644129827) (lf 6644129827)) (lf 35738356244527) (lf 1761367) (lf 132507192090799))) (node (node (node (lf 385055) (lf 2089087) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 123157785346106) (lf 58827831861283) (lf 58827831861283)) (lf 5167980613) (lf 53332690034767)) (node (node (lf 84628054252200188107210760) (lf 3277079) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 62125695672361) (lf 50032947060803) (lf 9445746397715736690848)) (node (node (lf 4228112411) (lf 3162431) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 16040714439) (lf 109412288176133265261609034)) (node (node (lf 1368103) (lf 3195235) (lf 1368103) (lf 1368103)) (lf 96114251522628260181950494) (lf 999917878962077846) (lf 9372026984762365821102))) (node (node (node (lf 5570256915) (lf 140754602934462) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 128657893703776) (lf 3288703019) (lf 3288703019)) (lf 12027736546106405347394) (lf 105785658228184424664121374)) (node (node (lf 50031738724379) (lf 3277089) (lf 50031738724379) (lf 50031738724379)) (lf 864788446912544936) (lf 129207314800843) (lf 57731273482311)) (node (node (lf 1318945) (lf 3342661) (lf 1318945) (lf 1318945)) (lf 94905178115550791936065562) (lf 123709085573325) (lf 7315742797)) (node (node (lf 100617059377319) (lf 3457387) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 119311441666201) (lf 141303419363561))) (node (node (node (lf 10470203538) (lf 3227907) (lf 10470203538) (lf 10470203538)) (lf 12684992677) (lf 1646665) (lf 140202699579551)) (node (node (lf 120409073868947) (lf 3457321) (lf 120409073868947) (lf 120409073868947)) (lf 4094107685) (lf 100344827939109294114947140) (lf 130857454854310)) (node (node (lf 106113677893785) (lf 3211601) (lf 106113677893785) (lf 106113677893785)) (lf 4094124061) (lf 679955) (lf 69826572574823)) (node (node (lf 31339370061863) (lf 3506547) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744825) (lf 122610379350171) (lf 974947)))) (node (node (node (node (lf 110512261243017) (lf 8523833451) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 128653061865496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 6510321741)) (node (node (lf 118209782145171) (lf 3162383) (lf 118209782145171) (lf 118209782145171)) (lf 12819226795) (lf 119311039013063) (lf 123710025113761)) (node (node (lf 12684894365) (lf 3473719) (lf 12684894365) (lf 12684894365)) (lf 104465954168998) (lf 6375989319) (lf 15638012073)) (node (node (lf 11476983971) (lf 3211615) (lf 11476983971) (lf 11476983971)) (lf 35738356211743) (lf 47834326425623) (lf 140203907735759))) (node (node (node (lf 1433759) (lf 69826438225983) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (lf 13758931139) (lf 69825498701911)) (node (node (lf 119307817394327) (lf 3473689) (lf 119307817394327) (lf 119307817394327)) (lf 11216124826914795126824) (lf 58829979639883) (lf 6913024035)) (node (node (lf 6375858207) (lf 3350935) (lf 6375858207) (lf 6375858207)) (lf 11511056563710617518104) (lf 62127843434573) (lf 109412288176132714901618730)) (node (node (lf 30239724216359) (lf 3359079) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 5973401673) (lf 62129856946281))) (node (node (node (lf 10403111059) (lf 141304358904033) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 1884262) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3457315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 450611) (lf 1053962173398221003) (lf 56631493189671)) (node (node (lf 53330676293663) (lf 3342663) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637226) (lf 132506252353743) (lf 13429734148749316948012)) (node (node (lf 127005338427555) (lf 3309935) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 123159866572952) (lf 132507191877809))) (node (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (lf 1433647) (lf 48933703852103) (lf 1843297)) (node (node (lf 2214830107) (lf 3244331) (lf 2214830107) (lf 2214830107)) (lf 1387141674337452052) (lf 15906480331) (lf 1908841)) (node (node (lf 864779649745649816) (lf 3424597) (lf 864779649745649816) (lf 864779649745649816)) (lf 4362575917) (lf 6107586627) (lf 69826572574767)) (node (node (lf 57728185999397) (lf 3187075) (lf 57728185999397) (lf 57728185999397)) (lf 106115557171361) (lf 999920078253801626) (lf 1007699))))) (node (node (node (node (node (lf 548899) (lf 13651140118577370775602) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582280) (lf 3441021) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197630113) (lf 6510321755)) (node (node (lf 10256632915856673923090) (lf 3547567) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3154468903) (lf 57729796874309) (lf 106389051217826615441096736)) (node (node (lf 4093911069) (lf 3244337) (lf 4093911069) (lf 4093911069)) (lf 34638441930791) (lf 15906480325) (lf 1621357445551800392)) (node (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 5973254165) (lf 69826438324271))) (node (node (node (lf 630813) (lf 8255135803) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 1376296) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 123709890977949)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (lf 8781505959783715651750) (lf 128107668906181) (lf 123709890896033)) (node (node (lf 8117414157133615939732) (lf 3277113) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515577) (lf 14027448519) (lf 61030211084363)) (node (node (lf 3020234789) (lf 3375457) (lf 3020234789) (lf 3020234789)) (lf 34638576148511) (lf 103367511432038939215052822) (lf 140203773485263))) (node (node (node (lf 1543675923) (lf 14093884494345342271550) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 128656283091016) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 69825364451415)) (node (node (lf 6789122479188201341064) (lf 3244315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106114751783081) (lf 120410416455883) (lf 1908933)) (node (node (lf 10671579287) (lf 3547567) (lf 10671579287) (lf 10671579287)) (lf 105565532897448) (lf 62127843418185) (lf 130857723322538)) (node (node (lf 56628540203047) (lf 3539303) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 6510288969) (lf 13577312605488510992432))) (node (node (node (lf 1946329107) (lf 141304291786944) (lf 1946329107) (lf 1946329107)) (node (lf 11879686315) (lf 2080894) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 120407194837147) (lf 3162407) (lf 120407194837147) (lf 120407194837147)) (lf 3691405347) (lf 7315497035) (lf 108203214755541699262988326)) (node (node (lf 10625612834976808796184) (lf 3490121) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1548349) (lf 1008921229322191048) (lf 15906726061)) (node (node (lf 1035927981128999074) (lf 3482023) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 11806208975238779568160) (lf 52232909840411) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597603) (lf 7986798679) (lf 1597603) (lf 1597603)) (node (lf 97318121824393) (lf 3359103) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595480224) (lf 761947)) (node (node (lf 100615582834835) (lf 3227913) (lf 100615582834835) (lf 100615582834835)) (lf 7449468967) (lf 99135754527527676485877828) (lf 12986944727638820388896)) (node (node (lf 6241624093) (lf 3424565) (lf 6241624093) (lf 6241624093)) (lf 93696104730989123407855654) (lf 5436465227) (lf 15638257865)) (node (node (lf 3422871587) (lf 3539287) (lf 3422871587) (lf 3422871587)) (lf 105565801250972) (lf 1531272257321074708) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 208915397312572) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 139650191573046) (lf 58827831877675) (lf 58827831877675)) (lf 42336097181763) (lf 123160135041180)) (node (node (lf 84626873552489231146975240) (lf 3162391) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 62125695688745) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3440955) (lf 4228128799) (lf 4228128799)) (lf 35737953558569) (lf 14966972619) (lf 59930564976683)) (node (node (lf 11611185315) (lf 3490145) (lf 11611185315) (lf 11611185315)) (lf 69823216672815) (lf 122060287959238) (lf 9372026984762366017742))) (node (node (node (lf 3422740499) (lf 141304358756543) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 139652339056726) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 69825364418639)) (node (node (lf 7969822190145161576584) (lf 3178785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030833321) (lf 129207314784459) (lf 129757942939812)) (node (node (lf 14966579351) (lf 3178821) (lf 14966579351) (lf 14966579351)) (lf 33539064487979) (lf 12396716465226540220488) (lf 7584194667)) (node (node (lf 96218610196643) (lf 3359083) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 12691792317210438467608) (lf 132507192107241))) (node (node (node (lf 204821) (lf 3187075) (lf 204821) (lf 204821)) (lf 11879686309) (lf 1035945575462789314) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3375401) (lf 102815008776339) (lf 102815008776339)) (lf 4094107699) (lf 6241755205) (lf 131407277777063)) (node (node (lf 106113677910169) (lf 3457357) (lf 106113677910169) (lf 106113677910169)) (lf 4094124061) (lf 712787) (lf 1957999)) (node (node (lf 26940786663461) (lf 3391859) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421873) (lf 104576584816600607743361050) (lf 9445818464106941382832)))) (node (node (node (node (lf 145138219417609) (lf 1007723) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160357) (lf 3473791) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 6510321741)) (node (node (lf 118209782161559) (lf 3260685) (lf 118209782161559) (lf 118209782161559)) (lf 12819243183) (lf 99135754527527676485861384) (lf 123710025212065)) (node (node (lf 12684861595) (lf 3359031) (lf 12684861595) (lf 12684861595)) (lf 105015777091751) (lf 5302214727) (lf 128108608430249)) (node (node (lf 87650737709102135901454371) (lf 3391835) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244511) (lf 52232775720983) (lf 140203907735783))) (node (node (node (lf 647199) (lf 69827243532351) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1459208065542299714) (lf 69825498701915)) (node (node (lf 84628054252200188107194376) (lf 3375385) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 62126769446957) (lf 58829979623499) (lf 9445746396616225063072)) (node (node (lf 6375596059) (lf 3211583) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 16040845519) (lf 109412288176133265261609002)) (node (node (lf 25841275035683) (lf 3228003) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405495) (lf 122060220711062) (lf 9372026984762097385646))) (node (node (node (lf 82814444134824463330082835) (lf 1153061708313116862) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 1835104) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3359011) (lf 50031738740763) (lf 50031738740763)) (lf 1080961229026328744) (lf 129207314768067) (lf 57731273482279)) (node (node (lf 53328528793629) (lf 3162439) (lf 53328528793629) (lf 53328528793629)) (lf 94905178124557991190806554) (lf 132505178595533) (lf 7315742765)) (node (node (lf 127005338443943) (lf 3309933) (lf 127005338443943) (lf 127005338443943)) (lf 7084410014100092207262) (lf 123709622395033) (lf 132507192074449))) (node (node (node (lf 1237015) (lf 3260675) (lf 1237015) (lf 1237015)) (lf 15906218149) (lf 44535120453701) (lf 8265145767599913156766)) (node (node (lf 837756402579759250) (lf 3522857) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094107669) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 123705863938201) (lf 3342673) (lf 123705863938201) (lf 123705863938201)) (lf 4362575917) (lf 6107619411) (lf 62129856897103)) (node (node (lf 57727649128487) (lf 3539315) (lf 57727649128487) (lf 57727649128487)) (lf 106115691323553) (lf 121510733373595) (lf 974931)))) (node (node (node (node (lf 11275534473) (lf 8523833435) (lf 11275534473) (lf 11275534473)) (node (lf 8560081976655523119240) (lf 1245208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 6510321693)) (node (node (lf 118209782210711) (lf 3211535) (lf 118209782210711) (lf 118209782210711)) (lf 16040452267) (lf 114912455614601) (lf 123709890961617)) (node (node (lf 14832378013) (lf 3522871) (lf 14832378013) (lf 14832378013)) (lf 104465954168982) (lf 7449731143) (lf 132506789159081)) (node (node (lf 93469629776035) (lf 3244383) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956087) (lf 103367511432038939215151174) (lf 140203907735727))) (node (node (node (lf 1695903) (lf 14093884496544902529118) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 128655746220096) (lf 129204361732267) (lf 129204361732267)) (lf 13758963909) (lf 53332690001951)) (node (node (lf 101715094462601) (lf 3490073) (lf 101715094462601) (lf 101715094462601)) (lf 11216124835161333678124) (lf 58829979607107) (lf 7181459523)) (node (node (lf 10805829787) (lf 3375425) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 56628003282983) (lf 3408231) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372719) (lf 5973401625) (lf 62129856946257))) (node (node (node (lf 84672462880915) (lf 141304358904001) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 131957099724906) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 10404369013426501156891) (lf 3178789) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 483379) (lf 1679437) (lf 65428391780423)) (node (node (lf 35736342732825) (lf 3375433) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637210) (lf 123709085556937) (lf 16175177963)) (node (node (lf 127005875298467) (lf 3375473) (lf 127005875298467) (lf 127005875298467)) (lf 35738356228145) (lf 1794139) (lf 141303419347177))) (node (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 3288719403) (lf 57729796874311) (lf 53332690051105)) (node (node (lf 1946378261) (lf 3309867) (lf 1946378261) (lf 1946378261)) (lf 1387139474911428628) (lf 14027432133) (lf 62129454243913)) (node (node (lf 1008894837821505688) (lf 3473749) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4362575901) (lf 6107586579) (lf 69826438324327)) (node (node (lf 57728186064937) (lf 3219847) (lf 57728186064937) (lf 57728186064937)) (lf 141300197728441) (lf 122060556427418) (lf 1007667))))) (node (node (node (node (node (lf 141841429446674) (lf 8523800679) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678565896) (lf 3473789) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 6510321755)) (node (node (lf 10256777031044749778962) (lf 3383707) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4228243499) (lf 44535120437257) (lf 12986944728738600517664)) (node (node (lf 6241394717) (lf 3309873) (lf 6241394717) (lf 6241394717)) (lf 34638441930775) (lf 15906611405) (lf 1621353597059530792)) (node (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (lf 105565801365676) (lf 6241689621) (lf 69826438291535))) (node (node (node (lf 630829) (lf 7315628093) (lf 630829) (lf 630829)) (node (lf 25841543503907) (lf 102266795671606) (lf 25841543503907) (lf 25841543503907)) (lf 13624729795) (lf 123160135155916)) (node (node (lf 18143619768341) (lf 3391763) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 8560262142083443769540) (lf 141302345474209)) (node (node (lf 1302559) (lf 3309881) (lf 1302559) (lf 1302559)) (lf 4362543159) (lf 14966989007) (lf 61030211084331)) (node (node (lf 1315075283132653602) (lf 3408225) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 69823216705591) (lf 103367511432038389123694614) (lf 140203773485231))) (node (node (node (lf 1812111379) (lf 115457101795695841518534718) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 1638472) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 52232909938719)) (node (node (lf 7969714099905612644488) (lf 3277083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030849705) (lf 129206509478091) (lf 1908901)) (node (node (lf 12819095707) (lf 3391811) (lf 12819095707) (lf 12819095707)) (lf 101717040758936) (lf 62128917192781) (lf 129758144315562)) (node (node (lf 10846928735012546469922) (lf 3178857) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105015911309487) (lf 6510288921) (lf 13577312605488510795824))) (node (node (node (lf 172051) (lf 141304291655872) (lf 172051) (lf 172051)) (lf 11611234469) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 3211559) (lf 102814874558611) (lf 102814874558611)) (lf 3691405331) (lf 5436448837) (lf 108203214782563847118569510)) (node (node (lf 10625756950164884652056) (lf 3162443) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 4362575931) (lf 1080978823360118984) (lf 16175177933)) (node (node (lf 1035927981531660455) (lf 3506545) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 11806208975238779502624) (lf 104576584825608357357961290) (lf 9445818464107210014896)))) (node (node (node (node (lf 13020446866) (lf 7986798647) (lf 13020446866) (lf 13020446866)) (node (lf 128104984289447) (lf 3383707) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 6241869853)) (node (node (lf 118207768879251) (lf 3178765) (lf 118207768879251) (lf 118207768879251)) (lf 7449600047) (lf 99135754491495030974873608) (lf 123710025212121)) (node (node (lf 85837127663781805736280084) (lf 3473717) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93696104730989123407855638) (lf 5436465223) (lf 15638257833)) (node (node (lf 6644097059) (lf 3227993) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 1531274456344330260) (lf 140203907735787))) (node (node (node (lf 1679533) (lf 1711434935858593852) (lf 1679533) (lf 1679533)) (node (lf 32438747488291) (lf 105565599039546) (lf 32438747488291) (lf 32438747488291)) (lf 4899512387) (lf 1826911)) (node (node (lf 84628054252200188107210772) (lf 3211543) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 62126769446959) (lf 8560262142083443753096) (lf 9445746397716005191840)) (node (node (lf 6375612447) (lf 3506491) (lf 6375612447) (lf 6375612447)) (lf 35737953558553) (lf 16040714443) (lf 61030076801099)) (node (node (lf 11611218085) (lf 3514795) (lf 11611218085) (lf 11611218085)) (lf 69823216672799) (lf 122060287959190) (lf 9372026984762366017710))) (node (node (node (lf 5570224147) (lf 140754603065566) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 128657491050586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 69825364418591)) (node (node (lf 7969822190145161560200) (lf 3211553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607917) (lf 120410416439491) (lf 1892455)) (node (node (lf 14966841503) (lf 3195205) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665770) (lf 12396716473473078771788) (lf 62129722712141)) (node (node (lf 100616656707747) (lf 3391851) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 123709622509769) (lf 141303419363565))) (node (node (node (lf 237589) (lf 3195139) (lf 237589) (lf 237589)) (lf 12685025453) (lf 1035945575865450695) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3408169) (lf 120407194820755) (lf 120407194820755)) (lf 4094058533) (lf 7315497029) (lf 131407143297191)) (node (node (lf 123705863954585) (lf 3490127) (lf 123705863954585) (lf 123705863954585)) (lf 499771) (lf 745555) (lf 62129856929895)) (node (node (lf 31338833174565) (lf 3424627) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421857) (lf 104576584825607806998102042) (lf 9445818463007429755056)))) (node (node (node (node (lf 145140366901257) (lf 1007707) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289417) (lf 3506559) (lf 128104984289417) (lf 128104984289417)) (lf 5033730115) (lf 794717)) (node (node (lf 100615985488019) (lf 3293453) (lf 100615985488019) (lf 100615985488019)) (lf 16040468655) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 14832345243) (lf 3408183) (lf 14832345243) (lf 14832345243)) (lf 101717107859607) (lf 6375989323) (lf 16175145161)) (node (node (lf 11208532131) (lf 3440987) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 52232641470535) (lf 132507192058063))) (node (node (node (lf 647215) (lf 69826975227967) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 1523770) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 53332690034719)) (node (node (lf 88520954929289) (lf 3408153) (lf 88520954929289) (lf 88520954929289)) (lf 62126769446953) (lf 50033081278531) (lf 7181492323)) (node (node (lf 4228112407) (lf 3277119) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 8781650092566125297862) (lf 109411845445267746617638954)) (node (node (lf 30239321546787) (lf 3309923) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405487) (lf 1777753) (lf 9372022478413690945710))) (node (node (node (lf 10134659219) (lf 1153061708313116862) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 128658296356966) (lf 7315234859) (lf 7315234859)) (lf 118210990497987) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3391779) (lf 50031738707987) (lf 50031738707987)) (lf 1080969475564880044) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 35736342749209) (lf 3211591) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 123709085573321) (lf 7584194637)) (node (node (lf 127005875314855) (lf 3342701) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 123159866687688) (lf 132507192074417))) (node (node (node (lf 30238247673875) (lf 3293443) (lf 30238247673875) (lf 30238247673875)) (lf 15906349229) (lf 48933166964805) (lf 9371954918370892693662)) (node (node (lf 981871590655615122) (lf 3162411) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825508373) (lf 13758980293) (lf 127558852591782)) (node (node (lf 123708011454621) (lf 3375445) (lf 123708011454621) (lf 123708011454621)) (lf 4362575901) (lf 5839151171) (lf 62129856897071)) (node (node (lf 57728185999399) (lf 3252619) (lf 57728185999399) (lf 57728185999399)) (lf 141300197744801) (lf 122610245001371) (lf 974899)))) (node (node (node (node (lf 13423018121) (lf 8523833403) (lf 13423018121) (lf 13423018121)) (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 761933)) (node (node (lf 819742003801809042) (lf 3244303) (lf 819742003801809042) (lf 819742003801809042)) (lf 12819226791) (lf 128107668906183) (lf 141302345474265)) (node (node (lf 12684861589) (lf 3178809) (lf 12684861589) (lf 12684861589)) (lf 101167352037526) (lf 7449862223) (lf 1080992019110232232)) (node (node (lf 1351717) (lf 3277151) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 103366625961301253300994070) (lf 140203773485287))) (node (node (node (lf 1695919) (lf 14093884496544902529086) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 1572928) (lf 102815948431523) (lf 102815948431523)) (lf 112163609419970) (lf 69825498701903)) (node (node (lf 119307280507017) (lf 3522841) (lf 119307280507017) (lf 119307280507017)) (lf 11216124835161333661736) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 10805829783) (lf 3408193) (lf 10805829783) (lf 10805829783)) (lf 106115288719513) (lf 62127843434569) (lf 130307900137643)) (node (node (lf 56628540153895) (lf 3424615) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372703) (lf 53332287348809) (lf 62129722695761))) (node (node (node (lf 1220629) (lf 141304358772929) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 1917034) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 140202833862871)) (node (node (lf 10404369013426501148690) (lf 3195173) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 417827) (lf 5436448843) (lf 65428391780391)) (node (node (lf 53328528777241) (lf 3408201) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 127005875364007) (lf 3408241) (lf 127005875364007) (lf 127005875364007)) (lf 35738356228129) (lf 52233044189259) (lf 141303419347121))) (node (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (lf 3288719399) (lf 44535120453641) (lf 53332690018337)) (node (node (lf 4093878299) (lf 3457325) (lf 4093878299) (lf 4093878299)) (lf 1387141673934684180) (lf 14832771277) (lf 62129454243881)) (node (node (lf 1008911880453079196) (lf 3490133) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 499757) (lf 6241804309) (lf 61030076833871)) (node (node (lf 89462576903014139050622984) (lf 3375485) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557105825) (lf 120960977551514) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2314743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743f64c3787a6214a61ac2dd05b6289a619c3d30ce6214a618c14b0b69226e4fd889a985f109426c4bcb900a2f2c2ce4c2d90b2213c1dd8868985700e404288a113b222ca614c2dd05f130464068c10984f0b6c5524bb390262eca612c8131051308e4148c21966a16224bdc9f912f522e64fc88b8983b307450a4c1f85b62e441938c1e92c327e44b04c1f940a2464187491d928a247260ec9c10dc1306e40d883e9833002c232809f0b69305e3cf884e982b1db43a24c138686101a608c59d0dc227044c44bd58b7e2f52607cbd1107930360e886f29817280c3a58a011051302650a87c915c727944f1497f92fe2b8c17d4c0788561622602c397107d300e3b9844b18032d5441e4bff8e2e1fba44fc89f007126b64d789ac97fb20543a68828976f002c0798bb697f72ad439a4bf990320dbc4164afb90322bea5fbc3cb10a12fd65a789a497e72b0c4ff4a0d941a2fc650789dc97df1ed43a14bed96b620b25f5cb5b10792fa63438be7905a2f9657889a697c71dbc5f0c6b70dc12f7e16d82f8977f206c5df4bdd8eda20f2565cacb00712f6e03682fc97b306fc3714bd78b8a2f562a4868290fb06fc40286e310fa27b25e9c30d142624664fc891897a3284c4dfc9f9137d2f3e04a833f01992f3604a80cc9797261450189ec979316ec5de4b5196a22ef24c1c81100fe1682443c977102201fc44389830b412f065e082fa978f0adc3e24bc58eda1fa25e1c56d0b112f065a78908977f1dc441e4bbd8ada162a5ddc1dd0df12ee60ee86f6976f1364300494394320f94442c88512852ed63be86e0976718ec41e4bb1966a20ba5d7c5490f952eb63be86e297570e441874ba98ae215cc543486f93fa21ba549ca930071097612e825907d52e9e39d873509ca12fa5d2c06905f52e8e1b383e497431c54378488f911e00a25cfc3c1173b075c5c04b9b8ada2e66036858a972f1c5c3664a8b871e0d6a436c86d15152e56225859c97272824441858a97230de44164b8f80da0bea5c6c0390f16228c4d089da971708b411985e90bce2e2606980d712cf12f425a8a86871327ec4b34387871200ac1c34b87902620b44ff8887141a29fa59bc561166d2e1619e81d704412e0e3cc81db0de52e0619e831a96cf119c5b34b7f8a0610fa5bdc46516f61bc42da87990f2e2df604e804096f7003423286f10dee1e640f04b798f321fb25bbc337002602d25bac63514a1126e2d7849b0b69273609f814b0819178e41789ff110e27344f587330bc6201242bc3c30f3a215a5b9c79b0ab21fb25b8c34302f203325b7c5d50d652d6622e86f092172d644854b6d8e221bca5b5c1cf063d2da60eb831e92c727944b14b678f2e1bc25b2c45f0b612d8e22086f896c306cc1864b5f873a20fa5aec82916b72b744ff4b138ee62c4a5acca0311dd2d5e405839d10812d56567859c96a727e44c34b51953e16725a7ca0f13052d3601c83b11142276449b4b4b8a721ac25a4c44b0dc12d1e45689fb11992c6e2888b1a914b268c43dc03910f622925a2c36f06a125764dd8a0f12b92d0e2ba86310bd125e64bc8a03134d2d06211846a967f201c3c3883c967b03cc1b14b3b8ece00c247ac88511e923c64fc88f0967321fc4164b378ece1fba43fc87f12192cd643f897a96670ed418e4b3183ae1bca597c3cb06b92cb631d880910812cae3388b298f52213a593c32506392c9622f86f0964720f456e89a496432c6445b4b1f853e010254cca9914192c7658c893e9637144c41e4b199406242a58bc5cf0b5d2c5632a85ae96272b7441f48bd935e22f2588c65f10a52c3e22f85b2961b1df43744915922a283c49e48c193f62302585c8410a3e20fa584c03901b62274461c9fd11852c1e18e8b0587fa0d72581c59d0a3a20f2580c77910792bfe168840e95fb1e6c2ad87ea95f70da441648f3921e080c440c88111e52be64028909141e27aa57bc66709a6180257ac33d06412bce3ca885095e3280c5004aef95ba2422576ca85121121f643e89bc95d71db43794ae989aa1802489c8851225220e441897e95cf0bf4572c97f15c726bc4884ae1940625e256fc4410b692b765078a0c95b719a42da4ad98c0e20b256bc4490dc12b562ad86b091d327dc4744ad3869e24a6443892892cb220c4b24ad1889e167428f86e0959f261c4fc8a12959b117c37b4acb913e25664fb8958959320342ba8643089e1672563c85f0b9e197c3594ac585ba0dbc17c4ac3941e26ea560c27d04692afe20b84e1097e10d44b389fb12992ac62998ab0957b1eac55dc53300812ae61258748956f1e343a44ab593fe2ace50789cc95630a8c0204aaf861a1b8c48dc91b138327944e04aad83860714538ca71000d2aae071835c95530f3c3398858954f03cc2fe4aa580fe0c3a551c5bb0b112a860df830c953f2a644c14a9d8a0e1d0a54dc5b70b5a299a438c87100ce21bc0034a99910e25da54bc3cd06c52a563a2874904ee13ec0184a93913a2a460148a8f90e22242546c76f0dc52a2e4358006951301bc543c007005221ac4fd888e950b283c48a4a8389a62a0633685f894ff202c1d3883e94fb0de44154a7b88be16b253cc80d0dc129de22a8a75899e10a2539c3590bf929c601c886f13fa2272537c89d007121fe43f8a0494db10943a14a6b812a16c2534c1d70ded299e52585b914a9) (ReplayFast.packedGroup 6 0x15ec4c94d35837a06e45384d338a861a0a698ca251a22298a697c2b707c534b619f8d2b812a0c72694c36b1a4f069417c41cb840e08140c281ca9a4b25544a649b3856e26ca691c1bf13e933f62dc856d1426285c4bd8b5319fa2522690c92d132e2e2c1a74d1f8ee62c8c5eb4d1d959e20f268dc6050b1534664428a189a2f0b8c196830c9a2b1adc689c44b1821344615b833307c5343e1d3830e9a1b1adc3be89931a17284441e4d098a6611a2683c5250ac9341615687c89a070eac1d48a929a03035c5434cff90de22bc042451d875220f428e8acb08a533f64d6859d19e61a0a48ac2b7122933ee21a800712a533ce20e850f0b161624033847509ce33ca67cc2dd132533de4a28ab317161cd267ac873118933ce21a894d12aa21b435d845299e30ea46154cef9162227a676c99314212d1e09580d301ae05945a3808499d70594674c87911a5339e466816499cb25ec4cb4ce392d21302670c5750b413366171830c975b29543038a50961b19c43398040946b149c29884ac9463092c54a44a58a8e150454944a3894612943f44a29853a0a840ce4a0f83b61be2501c24b196a1d124feccb50e8527ee01f852d0e9226d412649f98e221bc24fbc819102a28d24fac6b7100e2eb24f9c397074e28a24f8c76f0e6527be40583a7108127b63e987dd0e8527ae40c8813147127960a680a08b97295450e85cb148d278e0a680a293b3026c18e49cb902e206451849c984ca1d122e0ca551496170450e459b8b360c424dcca2b001e066c18d49b1833226c24dbc391065a0f8a4dac74304d61d2248ac80f122926ce0b1833907d526c613381b0922b0b8c1c8832d037e0c3448a83e2935f1a244f187ca9343201c586493b85223362014c93b0051001e49d80068073268401c4877934221da44ac9d9112921e64ec887890eb276443a499993b2272a46bc9f711ad21ce4fb8872932b27dc4e4498f93ee263a491c9f7124523864fb88e0916327dc458488d93ee2232360c9fd0d8125a64fe896891f327f447c48df93fa237a46dc9fb11b524ce4fd893291ef27ec47b48e593f62392456c9fb115925264fc8948915327e44544993940627b2465ca03119522ae50188aa821f280c0874055940601524c5ca03132924ae501892a928f283c4a348a7941e229a4a2ca0f132522864a288a09263251449848bf928a22fa290c9af0a4123264d788c8914726bc4514899935e22624b7c9af133125b64d7898a89e72794279442193ca1082131c9e504c506564f28194900b27d4402494b93e620124a4c9ef1009251e4f5880491ff27c440246c193661b0246dc9b10d8123664dc86c091af26d436048d5936e1b02290c96f0a4113ce4b684f28843252421048cb928e1082464c94b0841098e47f8262832b236c0ca48ab91ae0652454c8d90329229e46a8194821f232408748a39196043a02ac8a700a922864558054913322a402a4039914600e244ac8a1007100a644c80289127224c0144879912a00a2003c879000d21de43b800690eb21d4003487390e6001a2f1c8150bc52e2e4118b8a97e320345f84ad1901a2b42650c80b1941314e4058c52989f20446274bb390122eca583c3cb160d2c3635b8b0c99bf0cfc6214cdd90ba215a53fc81f14fd336e4098a7c9583094c5604c2f89ee30ba435c6b90d76001c0d3886b13f6237266cc26505ad335e0b1833507c93356091862d19a700bc1c64cd180360332667c4670df1333635886ab02f21762665c4d30e85332629a85270fd9331e3f385290fdd331626987a10e85274e4f289d29987117c2da4cc1853a0d6a65fc01b019d32f60d7822299771d8c3664ca585f224364fc890c939f280c4e7489d8222102a448c81319521e0c01c889d13fa224465287550ea600a265cc439085132de0a4835c996b1d7c3b080309137226c01c4cb3898e1d0a658c26b049d32be317885297c3112c5f04cad8f1e2142655c1530d1932a630e8ca7870220b2652c82b10520e041bf861b0051328e147828d061932861d78c9f8c82210264ec3ad1525326e08582fa912f00a44d088969933191464bc5750b39325609086ac99272054648c74d1055278e4f189e51355323e5788984991b11042d64c5f98be1f0a645cbbf16b62ff2644c61b1051321e409882a990b117c5d0486f90de001a641c6e700ea11042d94a8f857200a4547890292a327dc4a84c81850209fc1864c7f84920d6a63ec36506b525ce4b9894f93fa253a4c3c9f9130e168202cc059022601ca63dc01b018931e60cd835a98ef28343e24c75902e181c4144a01940628044154c738f3e2162638c76d10b131be40781c30d761b8a636c77d107931ae125835a98d319a442c417d827a04440be4bf198d21b824ddc7c317e226ea634c7ff0b45319e43085630fd9319621c84a898c710e42554c618f8a317e4158c5d95e2277a54ac36306b6045454a4b3b8ed22cea4aac9fb12a9316e0eb831a98b30b8c1d3835098af29fc41f8397145131560ee8322820b28144d4861d105a04143434c53875e31463278840989f01fc2e185a2989b11a429285330fd1312e1e48ab09893143c2ce43f187fa0fc418d4c478a921dbc37e874d0f8531162dc8bc298870efc048831c988314042b24c3f865a0b8c61ec391061927b64f68804955f1adc5574c3b8f3a0f344284c39858e)) (q (ReplayFast.packedGroup 6 0x36c45fc4e078d0604bc3464e058a8e13bc3e14e03888637aa700c045010d37fe14082049bb7376c0b34dab832636aa6fec90d05f537ee03784331a0537e61d583a9113625c430f86211a0637a43ac82b30e06152c3e34df785ba0dbc6f783a70c3e18846818d6b0b06019c6788d629b5b225c47e836f05ba36b26fac36f103e24244898add141620f45fc882b0ef2187c31087591a0537ce3ab87c28e9f0ea41d5881f1b86340c3a78d589b9f29bc3b88dce9b430b744ff8929069e0a241a88a05121a00e444a8a6f11fa231c6d085731afe036c0d08d989be321fc5fc4def866e2e3a6f6c87f05f536ce22486e69b5b2b146d98dac983b1e1c2248c1d167d37ae2bb859c83f307e43e44de985661d643e24ddf96a6169a28ec81f10820eac4f7851d19e2169a6e0cbf917ca1a0a6d6c353034208da58ec335163936562b6859c9b23025c18e4d8d928a26925d2c337174a34a45484d8b872e34461b38d109b130e5c4204d6b85ba0dac6d64ce78a5613625bacddf0bf1144e40f851310ce0f6c5128a5516ea0c9419b83291456339c5288dc11b7d339e52a861717f228244d689ff15ba24a4502890d12f60dbc40f82dd19ce210441f8351069e2c2c3178641051235aa673ca1d14aa207c16e838f07560ea46c68d8b19ce35a417f858b1b22370a5baca55144a0dbc40f82dd1b1236545ba4d89903e36226f3c06f1779378e3048de299d31a1c341812b02ca151c6744cd786ce335a6f2c5bf0a922f54083868a8e9f15143a787c29bc7034c2f44de1810a169a5b1c1b316c5377e0a485fe9bbb05946edc89511a537660ef86f89baf01d40584dd5925624fa044c8ad0111326e16e8c9a9ba71c345924b0985ba0bec1a8834f00ce04d45844c9b86da326a6e8c4f11521373e47c8236974b0b741b68ba4963b0b7458e4dcd86a6372e11287449b9316dc6e38a669b1728fc6c58a1c9b8f16bc04a8a1c9b8b0dc44158257069d34163bd8d049b870eac1d48a6e9a1f0b8c6874db789ea1592511c42f0b1128861b4816307c9144e5328513069627ac6db8dc3144628843038dbf17f20eac1d383a9072e28144ff897b128a2b7431a883d0ade2e642f385191136247c19d4dc38a26370c52a834b13d62dd26e1ca551b6e0cdc1998513069627ac6e0c3a907560b745288bad0ade18d45fc8a0513fe28244a4894515ba26b42f385e9107a1464397841f01a621ec44a896b11a613040b284df0d1136de5128a550a260d2c4f58db699cf35a4343889b0206339a6dbc2dd06de36dc6df861717f227fc4948add069e20fc4208b0b051219045694dbf8c0e18d45fc8dbd96b621025bac61717f227fc56e8b75108136ee2608db9805225aa6dbc3a907560b741b7861717f228144ff8a51121a251456e86350ade30a417d883d0bce25240d080670a32107c53841318262012c06d4db5837e1b9a6d9c1331b45242e0d28d2904b6242c1034db1941226b43434579808a15e42d04daf8efa296a6d6c1a505fd36ae39582369b5330a46948da783422a1a6d2c579009616826d1c2dd1a520bec43c8047118e036a289c51314c9366e09686868a270d2c4f585131b3629526d0c2dd140a27fc486894912520d441a781930e6208dc01181a51b3f036c6cec06705fd365e16e836f15a62c2c5098a11121a2bc44958d5d1a522fe41a8861f1b2e23044474ad385ba0dbc44a889b118e36745fc882b0c3e18844478d2904ae2b4c4844d9d85ba28144ff890d1252365c1a84d9b85ba0dbc6cac61717f227fc4948add06a20d3c41f8841051236526ccc06f05fd365631f86410c5e28946b5c61717f2281448685dd06de36542db8a670b8e287453788c31b2e0ca46b54d9785ba35746aa82fa9b2b185c5fc8a05121a25ec16e836f14de230c6c780db00de364e17f858b1b2306846bf4d8f8ae6019c2c54513869627ac2894d73938223fa581c64d16052d563268b55167d144e5128a55072e0ea41d383ab071e0d2c30b8bf913fe282456e89ad1b120c9419b8a3f145628746b98d8d0d0e20f434181530a26102c207889b04de23341c580f902c936361c7863b1a56292a6c4c61717f228244d689ff15ba2814486897b072e0ea41d383ab071e0b741b78c291aba34a417d81a100ce01b45158a1d1b1228fc6c5c33f1ae536266b68d698c7e35a26b6c89b1ada29ba6c3c06b016936163888b249adb223c6b6886e9b07095c1a94d818c76358a6bfc5710ae621ba6bec89b14de227c439888f1a9635b26bdc19b049933c61d58cf0963b0d9c58e4a4d8ada2932516ca41072228b26bcc97f177935de04a8b658ba62d926bac467008135ce6958a669ae30c3c5154d6f81a217f26b6c57108621622677c30f194633bc0434d6b9a7228aa6b4cb1b0d05359e2b886bd12912c760368cd7163a0bea6b2c2410e89358e2b685a09ac30d9c0ad83e49abf15b44a44d5d85ba0db46adc06f05f5356646188f9046e355e1a98d55808e036a24ac01309292c261448b089a9b35341a84d538d721aec5384d518f1a1bc26a7c77114fd35364988a189a97186430a8a909a530b746944d498ee629fa6a3c0b1117e27125d4c1a1034a2ea26a2c96311752b9e0368ae71731350e2b8857310d934ce30a8d329a8302540644b998b8e2e6269fc57d10e534f62a487710f8534ee23b84750d0534e604a85ae9a6f) (q (ReplayFast.packedGroup 6 0x243428ecdef143907f60fd88db03f60dbc16e8bf90c42187c0fe89091bde147450e864f092b174452541fb8b6e19ec41d849503f60cdc50e85d50ba2291c52587030c9a35ac5028a0712f62b8c6f48df9178637ec5de4495872e0ea41d585b70cf619243228dc31136292c46685cf0ba2291c50e849510fe35aa0fdc83b06de0b740fd8a05140e27fc4868ae312522b1417d8d29034237bc6ae8a1d0baa17445238a4b0e0619343a741fb872e0eac2db836f103e0b7433d8bf910560dc43ab8d6b0c42193443c8a4b11a6173c2e88169148e28740368def16422dda0fcc62f03f221c419b8329143a28ac0fd86450d8107ee531832914560cdc50e862f06de207c69c8a4b0c9e19340fd898793fe2b746d0883e83f7389419b8a1d02f20dbc40f82dd17f220ac1b886030eae1ab429c862110f22a444638a6f174a38dc0fd8a131422243449582ff1aaa0d42438c1f914c60dbc40f82dd10e2192432585e1140a27fc486892915ba2b14694834f1c6e20fc0d08dce8bc3192c324836f103e0b745fc83710bc218443098351152224c45378a191c6d21c6531887111b707f44ff487194c60dbc40f82dd17f220ac3ab862103fa24f44848d3105f637bc02f8a1d02f2147409a864f02720d44525892d1a8224646b8451d86de207c16e8d971b46353471b41fd86de207c16e892915ba0d4471b8b0b026a2b4a0fcca630c5e0e9c515851d066e287446d8a051a722434525864514c60cdc50e88db13fe24a45038ae3140a0e5c51f8179074e28ac41d862f06de207c16e8d39149619344c3856d128e21c40fe87570eb2340c1b681fb03f121c62b68dc314a225ec1d483ab103e0b7433d85390d5a1894311803104a235642738cf10b1e359c35f88709ab30ea41d5889b12e2370c16e8d030a9601bc2dd8d9299e3230c16e802509ce163c0338d5901b6064c1a941fd8f8607f43e349878cf637e246dc81f17f20dc41d38a2b0c5e391c32686c19a72292a28eca6306de207c16e851d1212244c4948a0b17f220ac1b887570e9a1b0452886491c811b0630183a714560ea4317881f0c42391c447864d11ee292c58a85ad0bf217f404d842701a2003c1a98183046d14761cb8a3f074e28ac1b782dd158a0bec0d0805f0a3a27fc36086451c9d1b0649482dd05f6017c6948397147e0e9c51583a90756207c6f78d5d00ce28740bc8d41149619342b68dc3128e356435e886e8a3b34a41d38a2b0c5e0dbc40f82dd17f220ac64d87571a0619345258def1b8d10761b7881f05ba383446d841d0b6e298c3608841142628444868b5315e224ac5fc882b06e20d3c1a887570e9a0404548888f115e230428e8337065228742e88a4b1c9204c46b146c18b6e36b419b8a1d0baa17445238a4b0ada1b045098a1116a62bc42ce84471ad51b066fa856d074e207c41e8bbf0ee61de43608d6b00ce281467889869b5b37341b782dd1b5a37bc5258d2f8ba2287246dca631a5e28fa20ec36f103e0b747068a63083a21045098a1116a62bc44958bf910560dc41a783510c061d2c3ab874d044a03440808a5f111e1d143a388c111ee14bc3068a51026217f432a8a4b0ada252472585a68a3b04041b78ac50342223c47b82370c1a00cc6d1441d86de207c16e838f074e394419283371456287418e817900ea02545258df50ada14745098a1116a625245788d630b4e2fe441583711ad6107422786210c3e160c3a6888f05fe068446d4e51874e0dbc16e8dcd05f6017c5158dad1c9f37bc5258a1d1c9b05e46a04e4b883a064c46d82370d9e09ec3da4e4996a615d406a80d7129202140c985a7083a21b270ac56d00ce160c70a451d8ada207c16e883d177e1dcc3bc86c100be019c0678cf1004211cc6b58a0516a625242d3841d0a3935ae40f8bf906e2391a360cdc306de207c16e8d6b05fe06847238bf9140a25ec4a4858f08321b02723c6210c3e340a720c6110c26340a6d6cdad0aea39045088e4595e218345fc4e41903e20f43bc8ac5034234a416e836f05f6370c6ae80670c1a340c4378bf9096637de4ff89450bcd36b61d48d2906de207c6fb8a1115e224ac5fc882b0c42187c3a68dac9bef207c41e8779177e0ea41d58ac5034234a416e836f05f6370c72089851aba37dc6ac8bf91c8724c45054e4185ba0dbc17d8af112562fe464d8d589b9b0dbc40f82dd1212244c4948add1416210441e8bbf17f220ac1b8876d0ef2297c3a587571a0604046e64d41867e350271fc8831295351615783e298130cd45c74ba5903e29bc6e18c08892b1c0c03683371aba2e940b4854508662ddc6a28494914b22943284e3d884e14ac2344d2f866634ba71dc8cf02d138e6330865d008138de40f83a91c6b1dec41f4e3382f20cfc2054e319c5228aa717c0b1119e38b609581689c5710cc2464e2982f217445e74d998d6e264a2f7c5ef0bce035c069860b150d0db616e836d1b3134be40f83971a5e34644204e278a36124a712c333147d34be1b38d2e9c4701b42c64e218f920d9415384069c3f173c53d4d31947e0d9c6984e1d8dc21ffc2ce4c098ef60ab4604437186e2386e3ac882a9c332d4c4bd8d63014e2ef270bc283051a0812101c2050406096415e4c09981220fa70ac0850b41384e2e98d389c2306fc66c4e0f8d7606e43714e0d8a262992705cbe50d1138265f2868c9b63) (ReplayFast.packedGroup 6 0x2cc277bc1b31deb01d41914ef38d3e17f2773c0131dcd3bc604e83229ddf193459f4e9383c60a847494eeb8aea3baa776c45b09513bae32285a09dd3156c3f240af82c602ba773c44509213b9612d82069dc7185c441880317313b861d08a929dbf207432288409dbb15d431885a09b0320246c04edb8bf23b6629a87429daf1e9433688589dab04b409788409da71bbc2da4ed188ce19c437c83190b693b3e42c87d310a53b360368eaa9d970cfc04a8b329d9302542e88b149d8f0f2c42c4af390ba2bca762c2b706f23182761caf1127d3b0619f8179080d3afe40a882c9d7b0c6c191809506913aee3b787c49d6f0a2c75b4eb9831a061417c4eb784fe0f8a75ac2e70ae6264a759c045150d3ac62178a869d5f20546cc4ead8c1a205c4164eab8ade18342c54d278a921f221bac3751a4d3aa61e6835a9d4f0dd417c825907c5228603388a09d4b185c5fc4ea38e261bca750c24906c53a7e28d86e09d3b06140d34e9b8cbe3a662e885ae9d2f24fc74acaf117213a4e14c87449d2309243a44a9784922a5a747c379073a0b6c1938a131432243448c888505f20c34746c1ed1d1536f6409860d0c8a36f47284e8b86f20f8a744c81105b60c9c1cd8083061d369e0d28da69ab70ddc6ad44478c9a111c2ce4ba3864e0e445d14e878ee2306a742c84116162292441c37900da185c2e382fb122224344418a050b161fec5c8497f80da16f44bf8b9a910f15bc2de8b9b0c8a221a741c52b0b693a066f6882a8b0f161c2464e7f8c0620b273ec783113539ee40583af061e04e44204e79808e036270dc37f1c3501ee40583af00f60c3a73bc7190d9939d6068835c9ce7187c4144e71861e2bb657682fa9cdf105c25f4d6b8ade35aa6cdc63d1b3539b604185a09cd703c4300874106c535ae0368d6a9cd30eec4294e678ede1adc43e4d61872a3582732c81f0756327a640cc810f91398e3188bd489d3139c2748bc2821b04341f2810702062ef2086c10d02122ef2730c5d30b5d1b0632686c09cbf360c2d14e5d83aa396e16282a49cb3074c1de83209caf09243a24e55873a0c32602c81f1809394e3c68d849ca3204c5c84af387822bca727c8130ee631824dbc2b7136d29e622586b714f12f062b685bd00da2f044c14e4b90222a92724c94713fd2a7e2dc856d13062a7c5cc4e47828e0f525cac80d172929e63b78a789c831d943b1803092bb2034225870100261b944ae84929c671134711c44f14e137ee2b685bd1c4537e63ae87e49beb25fc2c64dcf884611c26e6c11706c1371e1ae826906c524561b489149b5b0a140c582349b470df40ae83ea9b430f2c1ad4d978bfa364e300812309f200c26c1ca9119e135c64078a85128e0c3c18686b900ee01ec5564d6b86de1834572c2fb15ca162a6acc6710f5221626abc85f162135360a2809e99e3146c590c13b14dd2a36187828b0621110e2bb84430b451f8e38d801b0955022635b8a8c809f21c4706804f011216dc1a5838710c20e9c1c78a2b164228742ea85d102f20cfc010840f04de0b241c58123023e031403a80910fc627fc5fc860d14a201042ad865719991f8e525856d148e21845a785a10b4618bc220844b199a296c3f187db0de12c862db836f072e0eac40f82dd0cf60cdc0368def121224444898929110622f45058bf91056183430f86210e96355c523801316ee02c40b488cd119e230454881311b0502264388e0d0696013c1c38861074e0e3c0448a2b16422872044c8711c1a0d2c027838710c20dbc1cb83a907560b7433d80a5003a01b46f789091222244c5a788bd14162fe404486030c1a18845238a510b922ddc0a981690d5e233431786551136292c2238d949217192459f408990e233c4706404f90e238346a6804f072e0e9c1c7890a809f16dc1b78397074e0eac1c7881f05ba19ec052806d1bde28fc48489111226218444188bd14162fe441586030c1a187c3a58a511aae176452385930caa2ddc044804f02a6163420686b108561f8c3664d5795ba0e5c51f88610b6e207c23985630b9e1c5c52587e50ada1db42c68947107a106421a864d129e370a6a6c397074e0e3c4388e0d1a9a242e51f8861121535361b78397071e21c416e8e0d014a01b46f78a3f1222244c00e8861117a282c5fc86030c1a29446788a470b922ddc0a9840d0d6a1abc164855b0cb601026a0c43f0d9934c63c686f299e3218440f85630e2e12bc364843d0fca1fbc3b682cf006205dc35a86b30c0618bc5f58bf8921728ac7198a1c81130cdc48888bd002613c45bb8089020e05a452d88cf0e02242c54840898026244445e833716ee02c4515815300ea103462a82cf0361013e009833716ee02c40838169009e02244664c018b86292a5d2c3f9166d2c860bc833f081e09bc1c58123023e1ad4067856300412b4e2b086b4930f108c21f48db859e103246bc56f0bd121fe16787ea90e307e4512474f830e095411b46c18ef2111c60045e19aae0bfa20ec189034d08be45f898c83fb1ae44a441fb84de0b520fcc36f103e383420e8a6303f216dc0fd85e103fa0cdc50e85d50ba2291c525864f0c9a261c2b6836f103e0b745fc882b06e2188430f874d10f2224c54888c714de38dc5098a1116a62524495834f06a208bc06d81310006168c22588d68bc307ec1b782dd0c8a17845258a050ba2)))) (q (q (ReplayFast.packedGroup 6 0x41a61c283830061419e16d8eaea0cb1c345ac5063896a2a4a830c3b506353d5e2258bca95b309847ab49cb8bba272c56c4aad8ae215cc556505f86b60d7412180eb00614176388879708ba1bd25e6c3411799416e2ba8631172941661a08d2aa0af19b482ac66f0081414e35786b309fe159a828c5ad0b6a174c04f4efb8f9e3bea7dec31f0dee3ef4379504f90a23d0c191504d98ba1f0a825c52f2093180456d85f9208f045c8155045879a0d6c14e8858996f053c65b504385420782820c5bf172940fe3a38743053a093281ec29b049940ee0df87010dc940e6295842709ad40de31285fca06b0034268824ea0671334018862501ca17f2566c715159940c604d8322a05f06ac514502d8f562162815c1451fb940a638586f2a04f183461250258e1a1bca811c2430e893ee638e8fb8a04321847a0501f91ca237280ec70f0de1406e1bd82b507c540660bc86b29cf317b42f381351cf1405e3cd884ea02b1c743f750138132003a808c5bb140a25ec5e1500f8296017215dc253057536de2918db6a01b0e9c171831297d7204c612880b17d5402e0a6814f0639402613282d29703074c5c0500780a20362802c2250e69400e6028b5b1ec540060e8821e9fff0e3c2074ffd83be1bca7fdc9931422211a7fcc14f0de61bc42988b1e9fef09cc1ad4ff58c9e210409b85a69fe73d8c7f8cb5b1b113fbe56e8945108220f42f3828f0a322e327f6c4f909b13fae2dc86310d053fa61938baa9fcf15b47f2ce4910513f8e0a583d49fc318042fc811701e93f7e015862c9fbb016c07a4fdb90a63ef44274fd9865e0e445104fd7811e01cc0674fd58a0618b27e9c0930b5d3f466b98be28303074c18d40af80da0cd4057417f82fe060408c801b01953f3e1248a949f9b047c1c64fcb87a23f127e4c6711f8f1e944274fc58f4e21427e1c2a30f613f0622d85ac95db2bb47254fbf852a08827dec14b15613eee00d82229f73006c1104f4385420102747c09d0b5d17be41285ee99e71ffc679493386f224ca733c6ff1ccd07e60f581f890e320cc4384d0d900e3432552c32f1549309e4058e8e97830b6c5e04bb58656309a3d7c80717691eb608980308c531eb401f87ae8c4f189c01686288bdf15bc2f74933870224ca70ac06d1c29013e0f5804e9ccf203c73341f9906607e2611c815184538662de8e189b8b20646e24dbf903236fa289c8330a2537262e38dc89a1b206c6864e1d901a3872261c4c31e852c0e4048b02954b20245524d6b85ba35aa6dec8091b7925762e1895c97830cac5e04c57903e315a7d1c8091f453d9e4048f669b13207c6c44e5590163952613c811184d220e19a8882888f2024223437586660dd21b8c81906e1378e4128de29f6f171469949fb8a6a27ea5dac6b717693e5e40c8f9694f31bf453c4f3f8efa3cfa795c7991e553b7e4048ede9dd72024775490b903a242a4f7c81f13dd316640f8c589f6b1e7c37c4e59867a39626d5c2571b5535ee14c8d7a9f0714ac7c14f1583323c526a6c05b1a9912ae2558525095d2d665ac80409dff016c77f4fb3944a075c52d4fb1917e26027d7c19f08561b327d6c6bd1b5133661d38cd89f57185c6224ef59dea168a7d4c37917bf0c9c5ef4fa7884a10fa7d2c7550ea62a4a7d1c63b177d3e861e5831a91e7004c4798bda9f3f174c2574d3d8e0634f27cec81906de3a027cdc06d06560bea4dbc369136d3e6631f8b3e9f2f0dbc415459b8b36260a575c1b315d53e5612587449f27073c18d4f91801201ca7c7c3bb10a13e3616d831096db1e545b64f8b8ef21f227c4cbed107d3e1e30b8c249f0b202431d856d0c2e16746478c249dc70cd47714d818b7236027c1c42708d53e062ba864517293dfe2258bf09efb210409b85a09ef70df47bcc62110593dde30f84330b113dd6215858e9ee71c3c37b4f718eb20ad43e24f6f8bce20a4258874b0e853db61e088529ed721ec4d186529ed301b41804f6780fa193c2d04b03969e2b745814f65966a3aaa7b1c81906d220aa7b0c37b07c53d7e288851f0f852a961ce8aa49ebb13542fc4f5b803202d2534c70f14d13d66466816682b305643434f5784b60f8a108c32304220c72611c74d18453d564e08a1517653d4e76183e49ea3185c5fe4f4f81e617fa7a6cc470c2e277c5788bfc9e970de47404f49969e2b7422387790ff620f27a3c0cf019a015c0514f458a9a1a2a6e7c4ad1b9e12ba7a1c76308761d0c29984289e830b443f3459b9022200c2cd4f3f900e306a6eacdd5069d3cf612587469e770f3479cc7a710b13cde1408e349e6b20a4416875706e6223a70ecac3169e38725cdc5bd17353cce2e18d129e6319ac07785fc9e5f141c09180309a7f15ec69f4f2d84621cea795c7131e530754379493386de0dfc1d88933111d3c9e1e2885299ef208467b4f25907e2c2c76a828314dd1ad62b188610d693c8e37986f108b207740074f218052275c3ad4f1f85b60c9c1864f1d8a8e18547864f1b82c218643434deb882a37aa78cc81d0c8a20f278bc4f709ad3c56133824c9e2704642064b218a222c82788c18b03913c3e32783a110893c3631d868290630de44184f0b8b46146c2d04f09867a0ed462d4f07813a0c72782c3c11aad37c66f88ac49e071e8c72b4f018f3e214277fc14501413bf63228bbe9df71f443584ef98e26) (q (ReplayFast.packedGroup 6 0xdbc5c88a2ea35745ac634853308d546a60488040a34f19542fc4a1f8efa1adc3d789f5107a0a2c28d813b112a267c49b865107622d240278a1ea2af1d343e25119864a0c8202dc05b001d28e688c9157146d28b65168a38a21b443453251a5a1e61d1276dc4d31db5468e16082789db3134c76c51a184de0e2a8c3c03d230e19ac2fe50cd867a01040e98e59058a0234866519f89a6195c2fc519d869e04cc06d519b8d7236a212dc7c904b61f0a8ccca4b0b7a28728cbc35306a20a1c11b5179903245e28cac04101d208f4018489d822a22728c9c345018946461718bca9e27047c789518f81d2003a48aca37144a296c5318a3f122a28aa8c6c2e31455015e02b800ea3172f0450e51898e860a743a3518780761ed46b2518580761ed211ec7a7047a1d128c1c0ef001d4606020917f83a60c6c1918341226d45f63d581d50df145ee42c85f90a5e30ba513ca2f073a289a8bcc36f06a5091e12387449acb039407780311aca003a8bbc31b001e076402051758f320b2488f4bdd95ba2f728b9c1df0645297652a85c71439296616487ea94af29643b9877114ad296652c877d14b945c61218746a2df2fcc53c516d8cd245ac558884ea2d719a42d65169a242090c3a2874709a61ed28b3c14b008145961a38410a29f44bc5328a5f144a296c531914f1455458e52f8a2514b6298c51f88150e9a1dbc762515390320dbc8a98bf8a2c32fe451b40f58016135407a515f8c4a00c28aec69d0a6d456e4ff8add107e29928a8c03d22a1456652f8a55148e296c531912b18ba311a8abc369147d406642f9018a2ab0b8c73350e1944a298c8708a3ea2a7390c1a74bb595e22ed2708c919146e289452d8e111455427e151909ea2a300fc1ec40f58c02045c0a380f4a29f44cc5e8cbd11e7d4536020852d1e9d452e75c81eca25728dc52f912b14c5437e16e90dea283450452f5149a25229928a3ca3710e229927d3c4f71f4d451651b8a5f14c60b743a690dea28728dc16e8350a283291c52a8a5b1e9a298a89fca6514be291c5258a5b1e7e112c5e887aea27b0b741b3835099db28dc52f8a4b14b60b742b686b719da3cfa89dc03f07a944e62118468a26f016c05051358ada3042899c1bf011144c65158327147d44b68968a64a25f296c4038a64a25b2024525510b94ce292c2b6910a8227016c6a68113019d44ae3a68f96a253202c5155127848a0672892c3cd22470f3c020512185460a6c3a2511f90c21faa089c11301e944765238a4b0b7e295288dcadd1e7d2d1616e8b44a233296c5128a37147e297c41182b70ede1d3463051178d6e1b8a88ad115149541ee1e0907aa22b203452d4daf9b5e297a889c85b0d554446409881514c1442e5318a5f22162952887cf3d0c5214da886ca4b0c762952885c61718452ed648b8a2b143a2ed4525510994562044525510789fa10fa6b8c0eb023e0d826a9cd71128e0eb46a95105806213344fe5103829605141b1500d90164032880c02d005e0e2a87fc861203143f61d183a514dd43ee0de87810dc52b4e4308ad29fa31adc7e850f9858a43de1de840ea1eb0b4438982208b37261448b859aa1e71fac3f2829104ca1c6416950f1978616242b78a4896df158c5b750ef83a23dca876c6f90de21c3c0f050eb83aa42fa49cc939076534060698d00a1d30a7c0f050e78e161bc2872c85d10a1438e1e9866510b143863a68ec4a16f05241b18cb704d2093a507c1df064642dc2d58a0ea1bf0dbc7cb90dd9c860d4286dc0950ba216cc588884f07a62ac286cc3c110ba214a86bc79d10b143560688b2ea1a718145cc50d1812a433e19f8320a19b007c10c50cb83a60c8285ec341217943261e09058a18f0f44862c1d30645430e020846120f13d2e3fb87f10e9a3d2a860c1d7159942fe38786f2a17b0f4c85dc09106413a8e3ca8ea2a173119400750b79de240c483e90a5001d3bc61e98ef0a16b0de41f250b388ce42c61e383c9008142be7a186f6a15b02741df8322a1570efc1de8d74a153075c19e8b9d0e1e3ef2853c09516d1429623286f8a143025485050a3876a0d72850cd77067e38a45b480209c5b38b40584dd7917e375c191509f852a1faa6c3c15d1b0d427604d85b4a1371e8c3d08040a1331e5c3cc8040a12f1fb43f2827105a542564708892a12719cc04e8ed2a1231e5442e8854a07f135481f5005a00a0d6a847c2b718c1423608d817aa117077c6ba85b49adf2bec1a886031add0b5e110821f04da0b5a844c7a510b104660168119210f159c356508595e231d2841c6f303be2d62840c52508d131361698c4ca0ff077c1e8831aa0fb1ea43d58040a0f721a44275079961a16d283bc45b0b651aa601080cb018a1aa42eb50338cb640ca6e8c185050a09546e84b2396461a2283ac29305a939f63c28e7c9c5713a4715501f867e2cca792c60d0bd93ace2fe85f901d6133401841ed86f23adc1f182f91d4e07b46e8c1c9203e069a36cc813073a202c36c86b91d6525061bc8813128228145098e8b07ca336c5c8825b1e4a041c6e84eb386f20c9c16d883f1426284450c890d12322bc4442830d061e2e4453e8ea705f63ae408584f11d6541ce0b783d301220542607c77d181e27d2684c6f31a121bda123c247008141c637c86f320df1c34234506d8f562142835c1dd039e1c7a3f0c7e10d5d) (ReplayFast.packedGroup 6 0x3cc075800f006213242fc84291dce110422b8d7194ce29547c28a4a993b00bc0158dc7234603cc479804098630e3c1da914e88031aac20086ac94ef365c1ae48f394ee003a3f0ca650fc22d7c53a871711e6296c52380411026196c3358a55149618bc65b83650c2e15b44168c8f208123ce3f087170e321bec40988f29477052c7fb48f394ea2d7c0208a5b225e30c452588f30ada29d45af804101e2180426685fd0c0628ec6cb903320be0e3c8d84a3b94ea2d7c02080f1048647d46e38745147e0e3c3b68a3a91e703c40cf89b10e8e40dc26681b10062470c6b8910307920ee40a0919311e530c653a8b5f008203c43008f831d7a30c464e503784e60d827fbc12100b93f7e7598ee78c46457a760c5d121fd3af653a8b5f008203c43008f830b5a39ae2da80930bb52d7e8908b5e9a8f3fdc0d84d139f0616d264ecb5f008203c473590371b8e44125afc7931f9d29d626987910e851f863f08a64943f0ed486748b5876e47aa3f0c8b50fc218bc38b86fb23cd25962dd8d12916b1f8431791110e2e1c6489786fb0caa296c5128a4714be295430b877d181e171441e81b91426284450b897b137e2bc44d68d8f24123e1c6548fb7088a1d5454347e18e2e1bec3f088b5143d24ce3be8c10916b22d453248a783420b7c0dc88a6916b22d43f091110e2e1c6489786fb0bba296c5128a4714be295435b877d0b8a185c53a8a2b076a2d7c4de89c313822bc44e78965135a28546548f87105a3cfc41e8d690ea61d5409d893300520a1c4b58d2d0e7639bc50e8ee7097d2d7e52f8a5b241227d422081b30b5a43442ed4a7586520b6c0df8d23181e26f44e2863f0c822bc448e8ca91f0e0c343a98755193929862678040947b00bc7ef48b58fc21c5c37d88b5143f2994888912f14b6297c886877d23b122d63f087170e3222d42fc8f83222244bc2da85ad0bb602545328a5b144a297c51f8a2b0efa2d7a45ac7e10e321bec532860310ce444489788b5143e0e3c52d8a5f147e1df451dd15b1721287e66a835d06b6045c316802f09fe43cc14e824f18f23af245ac60314b6289452f8a2b23f6348a3f0ca3b0e2e1c6437d8a3d0fc247242b085fd01d6298401847e1947a28ec38b87190df61f848d38f830bfa0f6c33d85dd0b6a16b403a8d4d0b6e29941819111225e296c5128a4714be287419b801300da02c445d88b513822b7450f8f3e91e7296c5128a471456287419482db037e23ca3f0c5d102f21f8251ec71714ea444489786fb14ca296c5238a5f147e44fc525856d0b760e841cf8a3d089628145aa8f7b1f4a29f253aca3b0bfa03c438b91a71f062a9c38c86fb0b6a16b403a85b70ba20d2404f86c714ea06cc18d8359078e06740208c7d899e003a53aca5b144a291c5328a5f143a38944fa801300da351a520c273071928ee311862500621c5c38c86fb14762904530ca61071e44fa530c2cf10c241a48fc840d1d8205c46e3835b226e08fc13391e306452906311862500621c5c38c8a410b5a3e0c90586c723e92906311862500620b3c430906924061a842e883b522c928ee37d87170c0628ec5258a3d140a298251ed1b314b6112c5234a3b8df61c5c31186250062180c888912f14ea11047c191b3140a284c4168a3d18fa0e3c51d8b91148131f69059111088246cc5028c7d1059482e30080f3047e08ec0078461240d46ce4df920914c929d6311862500621c6436286fb0b5a16d434f869d0ba246cc0a5909f07ae010404d83190d8e472c53a800ea3670d243018dc701e617d46a6831b036610a40078c7906ca20b450289bf2366296a51dca3b1835482652d87af14bd481e02080f10c0130662d685d1183148161bc8a3ea3c7478c0f149f393e628b28c9c0212325480e31286a10d3e236c0185011948e28dc51f8a4b20222bea900ca5b101e28aa8ffcb110d3e45aa8fec6a5081947ee4de8af114c329947288a3e947b29847288a3ca3f32184167906923ef10342048179068d291688b86e7089629128d9d1b314c947d6167906904f147ce834835ea3c70a648f151f18cce19ac02051ef8a6a1eca8f6c35b052210228d1d069234600c28f5c2c9081947a6168833d080d1f863f086aca3cf297c52d8a4714961adc3be9134a3cb15b45255135889616ec89a51e3852609e28d1c23b23454786515839d147d28ee3be83791475477e2b68b94a3bb149c29a87eaa3b320f452f8a4714b6292c50986b7137e2d228eac2c523a9475e8ec85f723860d8c12182490062047c00791d72299476e8dc85f706b947662ff83570e8d475e0a6805ca3ab073415251d38ada343210ac1cf063608540ce51d194ae20f252cc79d10ba29628c5d18b149546de37d823f23960d6c0d9836514be46dc53151cf81e20d8a63bcbbf0ee231da8e6d12703b601028e5c23f03392fee40a874d17f632428e4c8611999471e1bc8c90a38b08fc01851c384960d8a8e0c041237f073489351bd8082449c51482930fd5076602081d9224d2fce5f98c90a24f449c02051138cb2444a8ddc78f220946e63a191890f6946de40a8c91140a26fc0448a5a984f077c18d4b5f984e2d7a5f7d1891db62fba8dac7a700810b6616c8278a36727d452f51b194aa291c532911d149644345968acf17293fc67f88afaa35f16b422087aea35b2bec5ad8c04987f06fc61f4a2f905a))) (q (ReplayFast.packedGroup 6 0xcf44eccf9313b2003a82aca75201f403c020503f801a40fa807c793048d09060d4824104f13fde1a1817908213de626a89b49ec3133409080309e9f35c480780409dc3135453a8b5f240d3b6e75789bc97df0e7c5f74e2b8f0e113c3704bf389aa2fca64ec9710a990ac61588f6097e30e047bc4bef9ef63b822cbc96912ad106e28d859708361142562c86114e705e45b749eb86ee0f922f8c13d022205ea190c5630b9e1aaa11bc075016508564e98a14815302a453241ef8c42187c44740a99c561c6c5238f4f14b607bc53187730be228dc4f5912f0df62fbc10a8a4b089602a45098a1116a626fc578892b16921b9c35d81b3046e0e3c19080750b763dfa054ce2b0e36291c52d912f0d8a07bc2f88a3714c61dcc7a78ff717de0854525844b03d60c0c4f586fb107e301441e8e371dde0e3c1d58a3f0c5e443444a80390b76249448380a90e963274363831b042241ac539800f09a6025c86640a986de0b743b98c871c9e281415c890d16a626fc12c8ac505fe2fc4054833a97df0dbc16e8325067a0d0451f8a1d072e26e64a0890d171d08567a78ff70be228dc0f786c5042a28445788f9722c21d2c3018c9d17de3b6c2669187008244844ec9176842b3d3c7158ff70606296c0f78a630ee617c44f586c5225e20fc41e838f0c5e276482a89b9042a003a82ac4d5193a3d7481bc601022e39027fbc1ef0be227ac89786fb0bba38ac38d8a4714be296c5318773146e44ac8ac8a0513fe19ec4df8add241229e48e8883f1c6e11241d588a49fbb0da48474f4f94b607bc53187730be228dc4f586fb14560e9c53f8a13142226fc578892b18de08de51b8a63225645841b887211f2e2d146cb84f10e96040411287450e8e225c26988fd0f6a09ec11b4e2b83de17c451b912f10e10236046800e9c231ae43704dff9ebe146c4f089bf0f5d29ce8dc8bef0c0200f43128fdc893f16d424f85ae933f045c30041ef94ca17c44f58a730eba29d438b87190f7244bc37d8a47146e07bc706454f90f625d42a7451d90ea267a0f7ca3705ba0dbc5128a5b0e4244bc0278e93121a26fc708851d1496112c7158325066e389450e81ef0eda1d146ff831b19be448402041ef946e0b741b7883f0dce28440f78af112560bfc8b08dc5190e042c2788f209c57112c4b0890d12f60b741b782fb1aba16ec2b68e2b00ce466c4a4451d9d921472708ca2514560ca47084e93925a284c1a7883f182b089460a412f827204ba6ffc19b1d25365e1b782dd069d311e0de8dfe825f04bc059454f8922124c273854e9503193c4234a738df617c438c871714ca29cc4fb912f14b6297c5128a37009e38341b7913f1e7e195450885fd125603448a14a7394ca180c8978a5b14be45845128a3713fe013c88d49e386de2e1a2f8c6c30be11aa683490a284d70e0c135835a8bef478453245f389b23d3a237c7170e3217c42f986c708de0f341e583cf03ce311c0208a810cda29cc0ce446f8d8a3b3c336866f0d5211bc02091271876091463c885d06c603ac1c6446f8cda19a4237866f0bee278c42e8c3b0081278e1b286590cd2447488a866d0c5e0e3401680eb023e046c1b185ff049e136414c800b13c60c8c03a8a4b14be295451f88150c2e358c63ecc8f1721278e31789e3232631f22fbc35d01e617dc214800e8d531964334866d08de19bc317802f1b8e159407980590bee10a4007823f1b2e07648de835b068a278c354836518fb462c5154c47a29a2a9a540c04118fa2a022f9c7190be2180c6238ee71fee217466a85f3071e0f2c9008a5b14be289451f8a2b102a2e440df8a0512323c7a7fbcee718763b647fb8cd5077641547674ff79db244942f94ed98cda405a2f9c35d0be63b3a623ca3d0cb2216c767884f18760f3c3cd804094af1e6c3f54a3b8f3621523f0c4b10e7517c636287e114ae311c51d8ed90be244840a78040988f3cf41258c47099a134c3a281ad00621ed40759121238528ee64e8a3b001d17c676c91b909aa17c426691d723b528ee0798d71154e18048b49121099a134c0188a3b0081327626a84290e8614cc8dc4c479e7a092c0ce84d30e8a0a843da4a5794ae29925aecb5d107d2fce22b842894af2fcc38d87e114ae44448978c47193a0e3c41f8a1115e2273c52d8a6314be1adc3a68bfd1d7b364c3994c47a22244bc31791d1142628544df8ae314b6291c5318a5f14f2311c525865514a932765f9871b0fc2327475e81ab1fee2a9c802c00f0bfa17e407584c900613fde77391409d7b29dc6b8914101d603c477380310bf2132426291c1001d327652d8a5f0d6e1f84531874d17e6295c888912f06961bec12881af236e371c07980f1001e3af41ad8365070632446308bfb147e28144ff82af137e2b743718be323a220fc64e8dac9d7b089411d87350082274c2678a070bf2180c4144d938c0612c42fc4d7181e62a9c6e38d9306b930c627c862c97e71bec3f08bf30c5e44bc88891d11422273c5788c3114ae296c5318a5f0d6e32443a6836520092fce37d87e118622fcc678c0f114ef371c53b4c319862458a5f9c6c717e5327647c8cf097e71f8438f9111225e1b1437d8a5b14c6297c8b1874d186232746cb8a7701d600c46b89127036631e4044836517e535c62a884c50bf2443c773844108b635c26cbc38318f2472a64ecc9d14ee) (q (ReplayFast.packedGroup 6 0x2bc44e78735104615b4648834d1fa109e61268a630132297c3a68a371046296c05486fb0e3e09e424f851d096227c44e98a07225514762fc90470c0109e65318a4b144a297c52d876f146e208c51c856d04f21b1a16cc07f06620c4213cd16b22aa28aa0d4c1af04f102661268a6301521bec0d4851d15061cf438f8a2505b21db43d380990082412c363ca5514ce185c363473d815214742fc85fd15063d740d4824d14c6296c37d871b148e1cfc3b687a700820f1439e91151496412c52a86170a92245239fc4cd187e390439f80e501d2010400783c323a914760d4824d01521bec16c87a50f4e010428e871f0132412c512876d0c06298c52a8a670d8f292c88a8a371032296c8b082dd140a281c4bd89bf1abe2b8c6228d8f177a383c35c8de91c0a2a2204cc7a70f4a1b1436380988a3b06a405482d90f4a1e9c02083c5024e1db43018a37103209345318a5b10661bec2ee871b148e1cf488a8a4b0ada112c2dd9161122a0b7450289ff0a7e15244bd89491c3a194c6c786bb0d72147248ac5bb0ada28dc40c916105ba2814503897b12922b8c5de8f771b1e1aec35c825b15111cf6054871b1aae39aa16cc1a90152302c16c8041078a216216cc0a9078621620d4c24d015240dc3d287a7008224547ae85fd0bf203bc07284cd0e7a1d040078031035a0e1c0d482d8922b02a412690370f4a1e9c020876d146e28fc1b4881914c6296c37d8603105a281450389ff121a26fc5718f71122a4454525856d202228947ee8e0f0eae0ccc16e8d5d05f6251c449806723271ae44394915849a02a48c9885310d247fc34f8b15013a051448a86010e363e0a81bca3f146e093405490371eba2a0c2fe85f9236603442668a2b21ba1d2c61f5037a06e09345318a5b235644548085037849a02a448a8a45206e46ca808ca4b0ada180c51b8a3f06d220644168a0516a625ec2ee871b148e404422585bb085e10cc2d1859d177a474609c80450ada0da440c882d140a25ec4ff82dd173601bc4a386bb10e621bc4628893115e036c3ac90dd010946ae054884f235621a47738765153a08f40204e718102019c7384c3f9aca30fa8c6d1b3231a25228e5c3c3237b0f140204fe78c2e3f9a86ec2e310320da47b1839121b946ce52290e3236621626afd1151abe292a8d8c52f09b144ee01e913aa357464c63451a3822a00c20d4c0e501de00c40d4800ea32b0e44725518b807a00ec3d8516b90be3db28b2c1ab0339437e2e8809ea097217c79350378f4a134c54e8ee70bf140ce34f8b1499971e946654fdb9dce40cc2fc4f3b8a66412a5f9c6b9086902665f9849f0082051404c809d001e18040f3874103393b8651e8ee09cd739ac0208a3d0bf217f40a2918a9cd702a402091931dc211ac73591aa9dc313547ae9037207d3b6e25889f09d7b116c8b54c3f848e46540074c0b89a61b0c3a149f18d6e27c254ec4d31369291683d885892373af441447d38282052c0664415882a1b82120c4cd153906a60d4819d041e09023e6c2cb080d11be40c90de849b02a438b8a5b148e09343e6862f0cd2196482b8a4b14aa44748de91df0c2e297c2378985102a302a3e6c0a9049a1f4c48d87cd0f1e1d74522491b8152093476c87d381521f743e9891b22ca291679d8ee10e8a0104125916292371f7453a9164849b1c5c5238a5b015229143348a4b0896415c3ce827b0cb24454337866d0c5e28dc38c8a25103230fc1268a5f0d6e3b6c51582e312363f6a76dd1b710a130fe38b86690cb2447452a8a4b0c5e28dc523885d147e477c30b898515e22bea522ca370e2e291c38c8a2514b602a437d91b123464454525844b0ada3b6461f8a2b05c606fc8e58a3f10ae01048ac876d0f1e291476d8a5ea39728ac1718a5b123646ec1c886b7122e297c3c78dcaa36328dc38c8a250152216c42e8a55147e185c57d8a05123246ec8d88c3ea377296c90091baa3631f7453a8a5f0a1602a442e8a3f146e216c52a8717148e171438c8a251d9e0e3c30b8afb141622144ff8929140a24344bd8d9705ba363c1998d5b1ac23a9c11882331ad930fe61f8ecf234b0f4c0204c3f87a23b3a48dcc3f123640ea3e6c46f0f9a213a8b2c7dd08dd458e1e78d71001d09363c7875d22c645943a28247234a21fc52c824c95fb2bf466685f90ac2156c8d84afd9dce1da41678afd0081470627c86009b2f20646cb51bd96be32d40758a96933f134c8de899f15053f6e2b68993130a25244d48a551fb6185c5e58105089e1a1c6b18983025637728deccb514e946ee61f8a2aa36f0f4c1e88ed90081372e1b4881915e224ac7b1834f0e96372a8d9c3d10081423e411908ea363298426c51a38cd2456c76c8ecf0f3a464c020519b87a221427edc5b714ce45ac3348fdb0b5d464e334814b028e18048c5c49f1a25461e0bb86b0a2ef0d0c2075169879a28c40075165a2be19b42b25163805a00bc8dd515f8f1e213a8adc669109d45661e2866f10a9453e047800e99d333a46b14e078eee1ef47038a6ea29b04ac0b3494392863cfa89fc299033607a289bc81f19f2342a893c0f3001d33e640f8cf8a237207c1cb836705ba3a4a888c603142a1ab457185390f85443e125819ca1a300041748187069e0d4c1ca80daa19f0eac42350cd85360d72847c2dd128d41ae83483b7081931b640d8c6ca0bf) (ReplayFast.packedGroup 6 0xc482a918e97bf223c449886d11c22e8e03382fb05fe0ccc0d34ad190b6457a146ca37103228fc1b382dd149615b488a85dd128e20144ff8909126220ac57d8f7b051a13c42c182fb05fe0ccc12f88791126231c47090d1034d16368db8852851b445451b881905ba292c2b68993130a23fc4e088051262251c4ff894906ce3c6c33d8a5b0bba20ac57d8f7b0e9613c414687b9238e386c8958a9110f2223c44988af118e23dc4a8911b0b1a239c227851f1e161ba409891790316465a2c6c2dd0ada264c4c28b950b19239e1b3881910562bec27882dd15a204d41cac3952279163616e856d132626144028931128e25dc5e58d63089a04c421a913d0b1a0e541c88e14851b28dc1b38819222a292c2b682dd128e27fc415874b12923c6c52d828d14ca0e5c7498cec851b298c1b388190ada0b744a389ff10562bec27886031ef624246048a1d1326261447f89c1100a24c449e867b0bba20cc81b8a470896477c2d1813900ea0a343808ad1006e147c37481b311ce097c6e28bdf18520e3c88c8a2a91cf2a4443c8029119e239c46389d702ce04c43ad8ba322f208cc0e34ad18ca6266c4d18a9110f60e4c6e2428d9326261422585a3027223fc4e08ad118161b941468f6aa06f158c2ea91129e3728dc52d9115149602642ee8a6724063c6c1ed904d14c61adc52f86bb0d721fe452a836f0c2e20b481b8a05141239044bd89ad01f23eac6c7886d119a25348f384e70a9210d2826c3db0d6e297c3ae8a550bba40de30b836f0d761ae43fc82dd0ada20b48aa8a0513fe28244bd8b53125226b47d592091b1e10ac436887310de1b34466894d118a067c8f384e719e610d42d18cff0a7a04c487e8b449e37296c90186b714be299c52a8a371496177481b8a3f1e36291c419861723a24134531520980de18642c551378ee644da901ca55149615b451b911523f133fe2dd8cfe93730de44dc48918f0a224279ac3711e693d264048f4896ab20345aa4aed85b62bb2507c3d1141d42de0a790b6981f206c60751338dfe44ca792c56f1e49228617088a0a2b71e7c8ad8f011656213c339804105361d2489084fb163e40e437c4d53901e354a584c51f161133a62dc8ce89fdf20747f74bef90262fba690c8211a413a4e40f8e929e6b206479a4c0b901a302a738c8111ce13d3e0798f4ea28b27dc8a24c039012300a806c80720193f7640c8fdca2a70b748a94ff590123fd27a4c64d1e911b0640486c0809f20cc0274b55889e2d5260ec807183930662328c18a38f20548e351ed876e47b2089c145022545fe01d917e941f1eac50750b7807642da08cc1210231303e4038c0e9e3b16e478e41c18d7607028eac80923a9267e336899e9c5720247154bd9901e2f628fac02f23e944ce4079132a1f71adc87d4b49901a2d22792c8171e4940ee407903a815f171c0574feb8c0a3faa824c66920913e7616e8f9c9fd30b6c7f44f0f90123c3a450c5731141372633d8dc898db201c63651df8b76477a8b4c7a722d1412e332904a914f1aec453517985ba45e207ac0f51eb92d1640c8b44a0e7199483950d38ade434a87cc33d21f139362e88e4ca1b7197c86d505b8b7e416a687c80b1a1d47ee0ef8d7493e70d2c4f95035807e40d2737c4e11cdd3c5e2128f169e5f09dc79751f985ba185c40c8e4917f13eee1a18fbaa3cf15b45cc86830d1a18f40b2503788e640da16bcf93039e0f4416b51e18c7a476e0ad868683831ddc0e086e2a3b31ddc75b86e2a08f1dd45375037946e1774823872114ce296c52a8a4b240a15b416e8ea50c2e206450289ff141240dc4bd8d5f125226b420c8d8f0b161aec43b8875000e01bc47e88c712a610d401384e7232e1a3409480da9e37299c88a8a5b14aa292c51f8a65221a15b416e8367103e0e5c6c48a131422285c5a98949125626b46c086b90d76450c78d81311b4a33d28ebc781038a445a8eac63b18d9474653391d114a929d63ae8a74a3a302645258a650ada185c40c878f206e10ac3ae86cd0e8a3c5414d8858a08f29544fb82dd222a296c5258a5f0ada411c75251ab8fde331c2b2519585f6423c484518584662e9a8acc5491b8145565fc8b3517352bb6036832b15d940363be8eaf1422306a5c3c773074e20fc508892b15e2284c1b78b870c42187c70d8f97111e230447b900ca0230e5c8084587921a25842c382fe99ff112c2b6880d121a2d4c4a482ff23be168c35c86bb00ce04e467f504d889615b44068819145e40dc5028433085e25ec5a98bbd23be47442d149e991ea27a2823c6b71c9140de6108a2ea06744ec42c500d92320b8c62c8949069e04c46d581c5201940461b482dd13713f0e171832f232939ae4848bda9c3b282c4428fd89c0b25244a049b9866a26e26fecdfd128135ce14b87b6999b2cd47714c918a0e13fc3f74c3f9c7e1622605cd7316912f8601e918495fb133431185f894734134414491592da252a42bc197001d1cfe39f85ae813f002c04f473f8b5a3e0c28e473d84da09cc20646c7909e1cf4429434d90ae456457e42798ac2188c666409981521bec126809914c628dc52f82790e36291c1a68a6314be1d3452d876f0d6e4504363884f16221cf679d8fc28d8f28dc411885f147e3d8c50389d30e6612c424fd1a70a3a40ca1a6c74d14b61dbc41186b7222a292c5f0844b137a))))) (q (q (q (ReplayFast.packedGroup 6 0x472a2b4c97b0b1502a64de903a80231774008862f1496445452d8a370ada0b742b4865b0cae19640208a650152207c36c87b50d6e297c1b7899d14c61dcc5c38871107a28ac1628e59067a284c50881d300ea086c4868b5315e216840cf91610b060bfa4cec86105921d743c987e68f6b1964532881f01520b745258a5b222a357c4e88a050cb2299432d8657008215b431787b5226e298a3dac36f0ada33e44c291df148e0b7440f8947121228444de827b10c20b242b18c670fde1db43c9874b108e297c4178735074e0eac30f8621045a08cc44b88931a0623ac458844f1c56385437482ff03e2071a36cc0110ad2196451b8a4b0ada296c88a862f0db21ae435d8a65147e0e5c1b382dd1fe63fc46c484f10c42284c508890d15e224ac6e28bde8db3299451f8cf9142236222b4d11514960044533920314aa15b451b862f0c2e15a48b0457794aa15dc51b46538682432a2c3c6d91ca915de3ff87f30ff216e430b8a2f0ad33704502897b16a633cc2ce44918fda0d3662087e6851b0f0c7e242798f3a2142123c75d224108f62808568827315dc2268bca8023026488a8a5b1e360a341a6827914c628dc2ee86b706de297c35d86b90ff20f6c16e8a4b0ada04e453291470ee607e45c38a2b047a0294008874b1f2e28144ff890d15ba3bbc71b883f0756370c44f886f1246019c19d82fa80230dbc2c380a50bba15b45c38a2b067a1dcc16e8247148e16ec37e86c100222814749882b17e2386c3ab8d02802316ec2258961137e33fc373819f03661b3410f842b00221242123cf5d02f20cf42ea801b0d5a32fc5b885570122015c020902f048d161e2b686030c4a3b9c4168e41059606bc50286cd1f7625ec2158aa3148d08f688a9147146e292c50e915515fa180c7ae919f0bfa3bfc72c87b5008235940728e408273298c51b836f0cf6292c2b685dd1066217c8b58a2b0b0e02940bc8b93140a25845a989bf047a1abc35885b70baa14e4523844b0dfa477c2d1849302720204439886d133a222432980150a3e36d211ec6251dce390411e8ccb0b1b412c020458786de0b74525856d143a46640368f9b22aa01fc1958bc115da242430f86211d020e8c5a787591cbd09e635b8a5f15a229943ae8861146e0dbc3fc82dd149609e4484890d15ba28147498eef22c22fc41c783a7009e370c30f8a2b144a2a4419e82d104a2102459b840f023600c213cc6b714be2b44532875d10c228dc1b786bb0d721fe416e8a4b0ada16345898a1d02f229cc5238279089616ec7bb8b55182a3d7435885fd087e14e406886cd033e33b417f916100ce21bc6e18b451d2624ac67f858714221b4453f4ced85ba28144ff892918b233fa60ac6031dce162c6c78251151116364bb897b125228142c6434d851a3c6c51b82dd149615b452d911510320dbc4a38805129227fc4848931069a44ac60a8a6510561d2c2c64c15946e0b742b68819128e27fc1b78b9297470b2c0d78fba9727217c51b881910561d2c66591cb10a50d3688a8a3705ba292c2b68819100a24c44a3890913fe252478d8a5b069a1d74568858d14c92c4e0368dfb0bc33ebc17f458d942628dc1b7881905ba1774415916117e23bbc749861f1a06370c1d5825f04ae230c2f0434da22a28dc16e8a4b0ada20644a48a13128e27fc52d8a5f069a163453248e784e61b322c6c36f103220ac5f88f3f1dde1d543a98d02869b3c6c1468861222a28dc16e8a4b0ada206447f89c1128e24244ff836f14b616345158f9b143a39fc0bc88610b1a28ac52590370d62291c1a685290fb6112c8e5840f20760d0c51246d793a623fa369c5d502de1aba146ca5b051a1adc52f86bb0d7228dc40c8a3f1e36292c2b6911501321b4c2db85bb2332291c36b8a631626239c07c806f0c423dec7208a0512f624342c78faf06d92c4e16e82510eb20ad41b88ee7140a281c4868ae306ea289400d87cb0a721ab42578175134710f401847cb8f961b443e348e794c60d9c16e88e714ca1dcc8018c050eae284c4868bde91cf297c40c836705ba1774473861f172228144ff890d123224a458988fb1346465c7f480d1145641cc5c984d3199617ec3128e40972746d48d94b1391c22e8c43949a3918a23ec098919691cf297c40c836705ba17745ef8879111e242448688c711ee2a144948a05232e20ac06881310e963fa46658a2b236641cc8da46d794b60a3435b8a5f0d761ae451b8a3f06ce3c6c16e91150eba2b446768a652236243436b861f0c422f7a36bc397235a30548a946d394b61adc52f86bb0d7228dc40c8f1b0cf6292c2b691150bba3dac53186d300de18845c98f7a8da71aec35c86b7103215b44738759056a0dc45028a0713fe2d4c57189290da6168c2ce85110dae1dcc80145118a3e14443e346d78272194c4cd89a3118621ec098839322791b4e36986d71ee1239e40c836705ba3f6c30f8bdf11ce24241cb8b129fb720641b382dd0ada2e4450289ff12f62d4c4948d8f10e6231447d91970262036c09a85a091cf20641b382dd0ada2f7c43c888f1212243446388f710da24a45a78a05232e04c46d28f0b11cd3dae51b88191e36292c2b68a5b222a1d745688a6516aa446c4bd890d19da3dac03786210b153dae1b382dd17be187c8d68d8f1fe21e243278d6c99db1d7478d82511dce40fc57e85fd1fb6) (ReplayFast.packedGroup 6 0x76c57680110cd2299c0ed87a715da19bc336862f053629545258a3f146e15b430b8afb13fe08bc5b681df24261bca14dc1db0cd21e9c337866d10d23c0414f829b22363ed43a484d520dd08be5a78a8514964424515859d072211047da917d0366345c51241db845e19a431785dd03b6445452d86d90be7297c40a8a4b14aa299c531910b0e9a3d447a68a05140e2d4c4e98d9513e2113c55f45778812103c834827702360e2a0edc669149608bc3d592290cd2299c337866d0c5e076c4fb8a5f14c629543a68617105228145048b53135a2f545238577204a444c0ef8441221236522bbc70d148d076e117921b245219a453383c30cde19b43178a5f14c629543a688150c2e20a45028a0912f62d4c4d68bbd17aa017c523870d03b6483459e80f305320d7402e83f100ea44246b1422f8be611cc3348577045e299c3dc827b0c5e297c52a8a3f14b61adc40a861714b6292c88a8b91140a28245a98d5f135a3654226844f05c20b7c719886d23c2056c4b886151e8917ce2bb86690c5e297c52a8a4b14b6291c90291df0c2e323c75f45778cd2299c117879d0cda18bc3858b830de6077c704920d0be627dc51b8c35149628fc2bb8b609c1319b4334866f045e1c2c889879d0de6077c88d844114ce18bc70489f7146e292c2bb856d1e512d862b68b61145517ce00580f30be63a425b1c81112322d4c1868b631b29167e2b6859e96c30e44193881117962014220891d16c21bd2794ca4b2212464451549bb8e1e3ca2117c66914ce18bc4dd8473226e445452f8a6314aa292c51f8a5b0ada1adc3a68617238e20547f3822f1846281417082df16a645166f58cfaa26f1eac4dd866f0cda409458f886920d93b0e38a9136937719a44dd8011137619a4533862f1d86180c8ac4ec38cda19a43d589bb10d221441c7829f0df211a421385ff01a245124ddc6691d861eac4dd4ec3879a21a442847df8fbe0a443a24cd794aa28dc51f8a1d22c23b0c66b5245a31618025b6c1df16d9490e1a0801b1d25490601e84d31fc148ae9158858a47f06bc10d4905946e298c52f914522f243741c783a3074a08cc42c88730eda241444f82b90a821f1a8c5c52b084e397a7f9d18b028e2162668c34319a13aa67f98ea8a47b08d439b47398e9a281c4e989f08e6f1cdc39c523b89da139c341523988b210a291bc01d095148d61e187a710a948ce5b88040a4633d742fe846b028a2b6a09cc6b9027111fe14887e8846f110423f8236997b0b2c65e522f98d21f3c4294bc58a722f128d0c3f11b4109d6166822304ea1fa284ec40b2342103a819c3d10ca526ee52f8a630e9a291c5258a5f14aa298c4dd8a5a94c319a401f84672066427453047378ff21cda916cd4d0b69484e3cf921309aa11a47da8b1f05323c043ee8744a427484c4f6829b1e0148ae42783c310d148a642e921a9e531eac7945159948e29545319159146d304e0b68c129c13467c8db836306b603ac7048cd3244f15943f4522588b2129a911c51d09b2397c016902aa26f075437a50338f5240ca530cfe114c244dc00752219dfe0c8a90fc3d110b136466c8800e9f8b0de47e24e1180823d0c7084fbfa2760f5458f8fbea43b19b4594521b878641b290cd1c121a2180290bc7a31e51485686884272225484e3d18748a42303c4907c3cf2405076e02091250f56076a906c7ab001e1164378520b879a40b2903c7a908c61bc22f9ccd319aa17ca901c03b188147465c1804097db204c5f6883ca39f099412751c18a6214d43784c4198820d8a8dbc29705261bca8cfc299053a1bca8b4c2430ec21d125dbc0f3176e2a9a8b1c6ef0fd1457e66a85fc99a700b466951378a5e14ac5dd4bb7a3822eda88dd113163e2ac4379421590361ccc10a8c1aa2331bdc37882a10f65076e37981db0336473c02051138dee3d0c37850d18a5e14ac37850cd8de614cc37b50cb8d6e1cd25e3c6ff178d41ce37f8ec49a4f349c70448f391e610e40075057902621045ad8c86a0ab0c8c826ceff06c53e264098f88a07f0b4c132903b84de0d6a81bc75d16bd40161668cc69fe72a9c122823b20090b06160906a9fdb090c72087469fd31adc6054b5d90262d727cdc2db1f353f6e76a83e49f8b0b6c1938dec95fb2bf40788d712386003a57ec03b007a2bf27d7c06d05fd3dae283876a9e370cac5ed4ee7807a00ec0789207049e13e48f94e93858e074c1104e91a19a0d8273fc4d523e21e4c7484ccd8c2e33347284e5f8c023fb42fe4237846e16d20c0c3c703012f465e887ae9c7f06bc3664e159a9a1802708c2970441382613b838c96d702545b54bd397a620fa6f6cded1059381671f8b989b6b204c30b863b10822a645de4b518ada2d426b2c2410061349e016802b0ed533fe37e8d2699db0b7c67d4c419b8e093a4d9c37913653056406844d1c21161e16d83270b0e28ba5e0c66f17270f3c429483185b6252230cce09106108be2a3861b0d062f94418415f8c32057c34340af8b7202bc1178d6293771dbc2a48a790dfa26ea157c2af0f892dc61e78b7095db2bb40798a9696e303c48e1803b0cde458c57ec4d5240d2bb63d3824922d213543a44ad1957e27c2551c3cd0f4e3f3a539c841107a0e3c3b68a30945f204c16d839d064e38123dac4d50496003a36cc85d0db23b6482b91cb04f11b6642e88531db2)) (q (ReplayFast.packedGroup 6 0x2643d8922f0bae28f42f984570932397c36680ef07ed147605180a7045e01041f98c690eda295430b80f5146e206428e8adb2092024c50e86390f621b6451f8e1d15f518e62588a5f14aa185c5948c8f14c63d443a68a05140e25ec4e987330ffe2e6228ec0f5146e0b8c05180a7045e01041f98c6914aa185c40c829b0f621b6451f8afb06d20e444ff892906a20344922429b8146029c117804107e631a43b68a5f14aa185c07a8a3710322ca464786ef0dd6117c2328a63148e488c72f8f510e9a15242d780ef140e28e42ed90b915c61c0c3e38a25054e0d0c0d5821a81eb2954051822f014e177407a8ec71b92267c30b8a5f0536142c3cd87a90a66298c52d8adb1ea202545028a07143a25ec4e9806d15a2164214dc0a7045e03d44cf829a849b424c77840f5845e029c31c8a550c2e28ac051822f014e297c40a80f50db228fc14d879b18d20e3c90291311722282c44283e3054e093456d90e700ea480460f424d8a3a14ac292824d0c021fa40758b3a81eb028c0538c2d01ea00f43d4852f0a66450430080f320a103d60538c2d045e03d43d8451d88ce119402080f11cbd084e3b487e881d3029c79d8c6907822a0c04c803d045e116c29584610a4a3f842fc86010a3a28f45bf80e916761fa436682d30426082418f4a83807a2982120caf7150649040748240953b3cec89d8c68948b2dc404987dd15b648c4770846a93db074475147dd812639822f9cb4108d6176c366800d20b206c22ebc09d15b60fcc798917b16ea1b3421383f790ae3bc21f9c14b028e491456d429b845e029c02080f12422003472f40f5814e08bc8918b29008203c472f85fd001a28f477340a3814e17cc5228a55002228dc639879f109e0e3c07a803d09a6331454e89ed0e921d2c6bd903d0de61be4004845d0bae21a483d870f0c2e20641f983f70146008441480cd176903d62f98a45014e004463980f5071e1e7c4278a3714962954533822f008233c46ea814b028244245158a3f05c621a46e586170fba245c57d86f30de23f0c50281b308d228744bd8c3d177a0c94196805f053527b62698ab7153a27b46bd86f286e3017c63d41ef86e207bc79a4dd5a37a31ca3eec79f0e221c4c3ee84690e8a3ed40f0c19b03c133c68d28c72948b17cc11780a70c7318e4919499f87963b5c57e80408c731e944cf8c2c8483090431645f394ce08bc053863907b6295452586170be6004451b8c8f19e229143d4804122aa337c50e4cf18c2e292c52f8a631ea2281450489ad13fe24a45a9874d102a15b42ee910914560b8c3348fe712f615b49048dd48be718e42ee8cf1222a296c36c8a5f14962954531910b0be63d4401b8a0713a62b42678c0a70c720eec11788590f5233c40204df99f76065c0f44dd592f6363c6b386bf1ade21b42a388cd23cd2db6449888f10e62db40408a8c9adf21b4439888f118a08b41b58d1781b60d4a647c79510ba213a31cc22f014e18e40088d1714563b1c1e5885310d21e6c02080f122be323a68bc63914aa28fc52d8a5f0d6e205430b8d1695a320547a6874d15a1345e5c88b6385b6357c5024639814e2ca41c786cf14ce292c52a8a3f0c2e08bc68b89a723c224fc48b8a5f102a15b45c88a0513fe25ec48689292412363c31c8a3703da0f4c6cb8041046208cc116850b1af92ca642c88530f2a21a20f6c2dd147e44245159131211e30f41c886bf03d918e65338a550c2e28fc52f8815172228144bd8d8f149615b4904890d240a029c68b89a723c224fc48b8b290f2a3b1c42c9109145644c41c782db1e3e2d8c7538eb91d6e18e46be4d1794be205430b8e94991f03c41e7835c965321a40538b29045e2f04020426784ce093a482c44f12091d4615a87510f892ede1b382dd10460e4c1188dd51a212af653481d7170642f455e4b8383ae42fa5b6c89b10da020478549058c7236522cfc1d1219908be01d803f014e167c52a8a4b045e0f0c36c902d10a621645318a5b0f4e3d0c14e8a5f228220547a8874d140e274c4f884b1120a46848188fe0920b1b6453183c310b21e9c52f874d102a40b452d8f51140e274c4f884b10c0203443b690cb13fe24a45718a05137e00ec5159201226628945b08a371fc20b8c11680431ace24125b0c03b0c7a00fc5db902f001d08be0538b6107a228fc52a8617014e167c5b083cd146e2bec505888513fe24a4502891906d22064151922b14960e3c51582e306a23f640688a1d048e18041e68a37053e0a8c51f803b007e397c8c5822f15b616b404c91bb017e03047df8a2496c3214c42c879d10d118f6005863c967b2bc449583691add18f622b90508b3f09ec05385dd0b26167c88a8a5b00222bb41e690d70be7297c40a8a550b26298c2f9910b1ea21d3431c863d140e21ec4e9896b1cde27c2336c1af006119a631e8e6c8b3f164c01d803f014e15a6816920b0f560a7c1179070853731ec512422f80161be42138fe0814f19bc33680a70081076e3c78df8814f076c57686690022076c11783db0cd2299c3d38aed04f618bc9148a551496298c30b829b060637642209161140a28244bd8b53135a2ef42cf86830d0e011409580a70a8230aa14dcaed146e206430b8669149615b413d862f221228ac14d8985134e358c4c186830d0e020c2a08ddd020a040c2b4429b95da2bc48b0422f8cd2) (q (ReplayFast.packedGroup 6 0x2c4436c80410296051c58a8adb0c02173c7c1449f8146196424f43f787ee3d8a26fc81915a10fde3a58cca87e7134c3d280a30cb22ae47ef86011ef2449a1f4c0a30cb20c2c07a8b7d01e50c2e3d3921e81eb31cc1e88cf081e7028c32c8b1515b6173c34f8f5d08d503be07980ef01ea3b6453140f581de03cc90e803d014619643dc80f51622213c363916d0a5e14cc5308ab681eb03bc079921d0146196407a8a61002103d607a8a2a821b2ad486540f594be03bc079921d222a292c1858a5a81e703bc52f80a310b6217c5318a3f0e9a205407a80f30ad228dc5418f6314b62914503869f13a63b6c8d340f381ea175c52f80a3102a216c531885f01de00f432c8a9d01e60fdc4cf844108b6296c9008a470cde1bf44de8be281eb297c051881510b6298c3a6885f147e043452d876f07d228ac07a8a250dfe0adc5e38fdd18c2277c51b8365139e368411290ca81eb04340088a5f01de028c42d8a631496043452d88150e9a1dbc1f48a2b01ea281c4e990cb044a28144df8a79148e19641e58d7111e6073c8b243e994be028c42d8a631496043452d911506170b6c185432d91fa08d2185c76f0d6e15b440a874d12922744502891a821b297c051885b14c61d3442f8a3f01de19643d48859071e04341e58a371ec6282c44282790f522e0a13ccd11144907b609480fb1bb5043607787a91456442408681ed0b3e1bcc0d982db0146217c51f8a2b144a0cb432c80ef0f5221641c7830d122e2bc407a41ed81de481c051885f0cb21ea442c913b001e03cc90c410da21228ac525870f05b6028c42f8a3f14562894196865901de1ea442c838f10b6298c285867b0e1a291c2dd80f5140a282c4bd8919110a0c3c1868e4b021a020c18540f58146217c51f8a5f10b6471c53140ef84f2028c32c804101de03d41f98b1081eb09e402080ef17820044525856d04f2010407780f5178228dc4fb8a5f01461964367884f20961e5451f8a6306d21d344158a0513fe282c4868919110a07b2077c2790082297c051865910b6217c5318a3f0e9a0fa42eb83f301a23fcc0a280ef01e22b6c51b90b921ba315451543e994be028c40a885b14c61d3442f8a3f04f21964525856d07d228dc7b18a0509be296c3d891150d6e463226fc0a310be28fc52f885b14c61d341f48a371ec6282c4428a0713a62b8c502890d13fe0da4525856d102a09e402081270cb219ec59391b30eda2cf451282b70f8e0b747128d5b18120dd41f5876902ce1fcc467873309be2a423b4c2dd121a423c6b386bf1c4a356c3b482fb176e14ec5b0c06714e12cf60eb90bd143a2ca616e8c08964f1b3c051885f147e297c42d8a630e9a3d8c505888513fe281448c890d149615b40f643e984f201041e783e895a3028c32c8b3c956f2b6c2e88e1494ef1d4c3aa8892923720540518659123529861e58852948b028c32c8ebd0e7d15a605186590ad1267e2338d5907960fda3d5c2ad11351da616e908f05f6019c7d647399ebe31243e146eb8eae39ca2b4c3cb1d8e14bc29991ff234d0fa607880a30cb229da185c2b70376376c1f442798146196413c85690db20c2c00846d996220a8c427466f8e9a028c32c8af1139e2ff46c989f08ad31eac427430b84f2028c32c83cd10a509e601d80a30cb2216c42f827914be298c51f88150e9a175c068830b146e3d8c86e8a071456274c1e8921f205a0a8452d903113e212c47f0430b84f2175c051885b14c6297c3a6881510be28fc32c83cd24160c2c2b480eb18d2296c5028a071d921db415086b712f624344df89d3143a411418d873306ca0c9425891a71a4e290430191ff181201b47a584411006163c5f18639885617ce37d86cc8baf028c32c85fd248a1a7c2d645699456028c42d8a6314be09e401d8659079a482c6b88c692402296c1fb8441061628144df913317c6289437e8b61148d147616f81a706010fde051865915b6437c2d6427984f20044051865907ee487c14e876d07a209e442f885b06c645fc52f8a5b14c628fc51288150e9a41ca1fbc279222a028c42f885b14be292c5158a5b14c628fc2b688150d6e1d341fb8a3705c639247b143f784f2296c52f80a310b6298c35b881514562d8c185c0a30cb22ff4649860306ca3aa213cc0a3007600fc32c8568848305b48bb422f878609e207ac66f186d03a63ce919a814f109c23440a3845e029c0518a5501ea28dc40c861701d20904020830b15b602740498a2b143a0b8c1fb42418f4a0902185c30b01d2295430b80f5146e2064051822f014e010428e809d07a60dbc16e8a45143a01b45938dec8a3b28ac07a8a3705c608bc020830b01d2295430b88190146029c5228a1d07ef0dbc195806d1bd90c2e0748a550c2e03d451b8819014608bc0538c730f3e456c233838f239633c451f886914562bec1b482e313fe24a41a7822505371d743a240e994aa185c07a8a371032028c0538a5f05363cec634838f01d22b6c82484b10616296c1fb8a630db22a7404a8cd687ef1ce47a8430b8536028c07a80e915b601d40538f3b18d20e3c01e8a5f146e29541178a61191e0f045318a2b1ea20b8c502891921da1be487781b3144a0ca418540e98146029c07a829b1e7631a4117845b0a56119c8a086010db203a4723429b81ea028c11780a700820fcc634851d1456027456d85af0536) (ReplayFast.packedGroup 6 0x3eb61e2840c9f47045c1ae4097812e003a54cca9917313db615082930fcd2b6e29a8ada9ed305e4430841081d303a47944f5d85920f0c2074f55902e2bc44c5882d0bd20d94068835e84d7141c797826a9e9f3c2c4284f4b880e3d14132835a9e8b41d418d4f3b8eda3e2279ac2c921ed3ca67b6904b1e511b9635d8993031a1b9255acab50de13cc61aa892f0bd93ca6331804098673f247e58c3300813c8e13682d29e3724648dd4ef3892e441a69ec6631de528367d18a0d1a793c2e29a86589de71994020492f92de24ba773c531029a0102770c34121753b6e3c8879300813b660048bb91e4614cc3d94df79bee20a276bc7450a5e1d1a667c7a1199d3af61bc8f689d630cf45994ea1878e3a821ebc36106b6051c1eb4ea98ee63c62753c63517d509ae1ae826b022e00c2751d06906b93a5e16d8f1a954f3d74553800e91e701644794e8d9eca409a031c56f0b923aac2c48f7700d6018c7584a7584960d823daca750eba40dc8b487430e8a44143da8aa702423d3a739c6071bee31d2737c861230d34de35c8d3687df0fbc8464e6d94ca28fc8d68a369cc3119472fc5ad0cba2b6e2d88adb0b5939565258a1d0b86291a09fc13f0d59391e84d87431e06131c0204e1d8e1a38568e091129c1328742e48a46966b15bc59a858e97633aac3068bb09bfb05347a34df983a206726eac3b906b5372e1dc80409b931bcc86687b29b3316d42d7845f0bb5364e3b88a629b0b1c4c168821a8ebf1e343af87e909ea1d0a6b8d0690772103268ec1790baa334268cc1d70e2634c2678c60d14a1335e35886af0ac61762540ce390b6927e66e18a8114dd117622e89f899972fb453242d584ca0b52662c7951b09323e42d865f10a92dc62ea801b16e131a62b78fe4979b3b7c5678eea82ff25144ff4143803634e404a8bcd028605fa633cb8313ae075c5348ab102960c7a632c6070ffe1fe4578898b184a315e39485e69893026462487450e8640f40179038989302643b18765207240f43a4428f907a0a3c4204aff86862bfa61ec5490c0e28e261bc5751815259602086631f8d24ce2b7864512c921163228932908744ec428853510a51fc642287f1108530b631a8d88983f1d541bf8c8697c71d4c6124bc7a47616225e0c0130a9d2ede1da8322976b1dbc5e34bab904236625c2c5ed09ca20a25bccd6916eb37743434ae78c0a15bc5734b718ac61c742564b6385a21c746334b3d907e34647454b2d90123bac3228d1c964f15d440e864518052c564bd90d281eb0b6c07a46d9873a0c9c16d86d896231d948114b0f8b9e2c3a576c1230c55291627e85030d6112462488a45212d023e049808f23a2003a1a6c9b7236e1e641a64adb8b5605348894ad1a382444c0a685b0956f0d947564ab5a0861bda552c9c1235d2a765b28d85012642624ebca6908ca075c38790cd170640c40078c55205e2df20bdc6ab0d6604740bd47698a6612b23b0c4bb0efe1cca084caf115c2205c2b78ead10521624130810909de223c01489d705e21d843b489928ec32b842c484ef1b1e1d844364a83902e000c0238f2511ae145c2604a4d90261dcc37e85bf149218ec3ff8c0294933d545a44a458aca00bc1694a2d8a5a19d2513c63b165a2b3c6ca4569949a02642b449c988d2420401f89c893e728b44f98a2693931e5c84b49b7a36e2de24cfcfb10169246e0df84490eea1b9a479cdc71f9a0d7242bcc57144e20fa425c19f06012126222844914e11ec632e90768ed31af43ad476185be1d6c39fc6bf13251b661bc8dfc8d8f109c33bd0d109b119d60a686588aa32e8c4d144df966229a41df8ab088ab1164632408b80360d0c2a882d11f7601040d7801b05a20d0c87a8fbb03a211540b68b850aa200c4045885708b210e425484df048210440a5811f0189137e3ec90ec81170d0c038808a88ab00b42af843d1676458c2544437886e010422a84de8cdf0d0c00d8df90441196633a80990ced02265318a5b0112297a2b4c56f0ada29222a8c1d5058a088226fc5510951127e01f803b058a088458f84068117022c0b68c7a87ef14a429a86b287e72fd42d043e98b5e024c02043d586f20adc74b83e2865f0de41ce8e511282282c4868919110a0be47468e5484f30cd41bc860d12fd03d64048335073a2a94079c919128103be7ce8a36817f21244258150814704b4095830e8133028c32c80ef01321e9426983f3109e127c00880ef01320fcc51b80a30f4a196401f884f10be28fc1fb8a0b110a216401e83d510b6298c1c78b8304f1026604c80a30cb203bc60b8569109e214c3d38041079e004204cc0a30cde03bc32c809901ea0fa40084099814619bc51b881910be28fc0778a2b07220b8c04c8041017e480426f80f315a201d4049891717560cbc50e44df8cde004405fc099014619bc42f80ef0cb231cc7238fe3017e3bcc58a40bf814619bc51b885f147e216c5318a2b01de0b8c1c8879f09be24fc4db8a25122e442438786f303663c7a04cc0a30cde28dc51582e310be28fc1c8885b14c603bc32c803b0f4e216426f8917127e26dc51286c70132480400880f300ea2eac192832f1f7e287400d80bf0e7d1b1e051866f146e217c51f885b14c603bc17183910f4e137c49f89b7144a196442c803b163e42fa337c0ef15da48ca2ebc76113921f9a2b4c0a30cb2)))) (q (q (ReplayFast.packedGroup 6 0xa3642f828d1f91163632f885f246a163259ec85f167a490c3d491caa097217c3cf92429f93217c921904b0f4a01022c6c85f1f921632922caf110320dbc922882ca48f10248808576a48b0264678524390a2213c1e18d3c98fb31f477452418f1e1d12919c7191e8148c65d6882ca12b097c84a841ca02f470480b522f8066036a915c233114d3496164886102f23da42078f2f213d114e20c85e71b2a138428a84351a4a114a914c3411dfd489639e86cca4473c0c02046338a8218cc341521f95c22bc45f887fb2411301e60386cca0eb18dc83a521d83ae086a73cc8791126231c43984171cf146a661391a90639486e5ad9026a433157421e84ae9e3b285c4d68a1316a625ec62285b91e3a37ac6c78ced19f9484e0b88d70a4231834906c64517d901f6858835a80f301f403c8a70a40700fc01d8659241547fe6ca898515c22f0a7fcc8511c333fe4427442d885a13ca3dec63b10123c3434387bd1c3228147c34b6988822da28f3c36f1f3546fe01f91be9e8b0f0419f81792276102c1378f44967b217c90d90dc85570ccc155839f0f0a2cf2323c6430c8e227a857c4c10bcd40268cf90090fd12d965b285d308be374c38680930b5a14d48574491869a12421e6c84f10a20f345864b939a7a2e4c02050478eee411a7e6c03d1f99459e1519166a3c3213c8cd8d3ca09b413482751db9ffa45da031c60d00c5475e5028a13194222428e3c6070aea39cc3978fe48a9f004c4de854e8ed31da43db51bd8aea191c03e85a08213183408451b58fba010264fc3a1193d46ce16f81a69d1f19847474fdb87423f6a7a9cf531059165e5d3859708a12f3e2e9801b24862f3c0b68d39146a010280ac86105a2158c80a4ca78c26329a52bc55b14ad2be640782db15f23e6a8d0c85b18763b0e69e884e993305c443087db0ac235c263ec66523412da64048c988deb2eec7f180730dea077c540459d8aea181c63e859c852b075c82e871118b62da40a5804121320a547498ec3093a1fa252bc85d14ad46be3f38cc70f6d469e009899ea31b1c942f34ee990c24264774918ca3430f14848519190c21974330918da132010416487e68e7f0b9439f50a78682429a70ac5b10b5a024c70a408f88ca119c047518ba1321fa28c3c5d50d693df63278f7ca2fb0ef41df8040a2f70b3c01851779a7a21527c7c85d0f2a3e3a8b6d16d028a00228b6c05b028a03da7d6c1711f593a7e87f8a591a792cfe16690148f0f2cfc3c38e9e9f7b3ef418d51659daa05a28b1c78715ad175e3c68d310bae35ea8afc71305a23d043f488611b6d2c9632583a110812bfe0bc886115fd2b6e1bc8eac94f72c9422f8adb14f542f622f90bca2b301b47f04bf582960282506c74d14192c060cb81b095931934580454fa1f6153a2e1cbf520b5153e2e1844b0aea20344af89850b462b2403e854e9fbb01b47ee46db901e200436d8310a27705e419f840e92e725b46b14669969e2b7433487fb19410a0e28f82831135153621a89730a992a0e2b788170bd2179c54180d9006a130289bc33d0811448e3308093161d441e66f8cd698a30e8462851058ef60e7c41f50f780e616d287aced502c943be76a868682b319040ac50ed89be2e72084cae102123aaa0a1c3410ba6050a86fc2e100ce0bf286ecd3d10a537e60d58df8a1af04d409d91429c873e5c7218d96a17b173c72f4d6f8ba234e25b6c47508f616224cfc99f0b1520464088b6c9047208c6b74b099aba2c222c3c80f0b0d03ce19380f293f320244fc4a278b72289a36cc80b0db1211635b884497a7202c5e9491b901e246a1eac33307a93fce0a48ff28273203409c4e7185b639c2754c8071d513f664058fd89c970b8c7254ebd866a3af23b0c6b70ec12a864078aa09dfb202477e49058b72241285dc79f16b119a640886688fbf0a5c3ef50b98136480a0afc5c702bd3e162dc8f849e33202478c40ed901e475a073c79f0e85003e073800e81c30384007409b81da003a039c09b001d01c6038800e8087010c007400b801601ca07bc00b01ed002600480f6814300240504f659eca3ab2855c1ab0432086c38d801ea127054c356507b8aae116c25350778cbe21a283ac60523b541ce01f803b0cb20c2a794c85f1f963ca2838c06d1d1941be19a8df0a0c7170c593411b8236044453a50538c1a221a828c249054941260a983ea92cb3f2c1e98964a0871c3c26f89d6a07b185c5cc47b1a42e1ec281bc5af0b6a173c235503188724892817c1790baa1ab23d8c0410f422d62283c5cf0f6109c6283840b0812047413880308153112c2ba880f0d6e2eac0544ddf9bbe284a753c6071d4d314e7aa8a1081e703cc78f4b758c7625dc570897b15ba2c0c4d3810518a60a3c5ba4b3996720be2652c94106f23292811d0ab077e1bdc70a83192115405e0a7911a9fc71194378429f853e079a197c2db0666202c1974fe1975a3d945c84fdd92f63aaa7ecc3a71b7d05fe0bf85e89f9b05048294d8b927e362a7e3c75906f6393a7e1c671202d294e5f28eac9437286c5294c3d902e30f27dfc7a523693ed6071836295cf0b6c5734a4f8c6a31b250dca1b21a6293a60bc1d1159927ee25d906290873c043cf8c17029e196442189fb0a622eea4f2c31d0636279400481e29887310c0204e4b874e392a7d8c03d00761eda02ec05d001d) (q (ReplayFast.packedGroup 6 0x290e50b89ad17ae3c745214d1f900e347a940c04701fa036293fc87311f549f632e8fc0a4f7026c1ae52798ef606ec5e94c9d9636226c64e52778a9600a44ba52758a620c7c0a78b1e83c30a640f05273832e078a0fdc1fb08152fee52f8a6314b61adc3b78bfa98bb3174416527191f229ba937c74d102e274450289f10bbe20a2936c11522d92a260338a88a4d7214c427879b239549a61e28240a4cf151454741118e3a157c25740c7818e044402e526583d244fc3c98744a12f0d0465f4c3b8e221e5461d9096a4c70e9c5505213a23e156c2b09213008149863bc8a6e9c6b0eb471a525b884e496a079c80b01e5497e5488b209a8f26c46a3525d834a223a92dc4612371496601f803b0cb1495e44f88e9038d49564c58984a4a7112c4225251846208b44fd524f8052254a2e1c5c31cc548861e59221165d493603a8312a4970c5c02e51a587a24692924c0751a1d37fe5b390991ffa010228ac6b710361dcc4038dff107a284c50889bf139e1b8428a89f0a48f01041e48c409b27364c52f5033812a40cc58642af8eee0aba922ccfd108148de42e83c110a948d63aa8753111d443652a8a4b221a18c4917c09914a10ca65128329145548a68a785ae96f326a45bc4587954221aa193c327128224642c3521d937a27045788a151ef62c9454951e5a0d210225a8c44b0b762d428cec7011691461e3ce8c8ea2431fac84f82d2a1ff175491b4bf5863e2fd418d509d8e3a129a3d8c7150f6134960bc85d31a4a1ad27aec85d1eb93f260b6809301913f0e1db835e99bb21747e18cdc85ab0a4416a4b79851e04145bc4131869e0d5407f81309f73217c32f86ae9a4b158c87f8d251c713ebe77583071dbd3eb60bc918699bb33740204efb99be3b2684c90829c9b1c5422f85d31c2937164d386829b57214442791211619345e19f83c11a5528ee3388a3a9a1319746b74b6b86822daa272c8170c0e31d441685e70bd2098427280ff1e41326e6ef8ea894f71c3453d4c3b8e2226da61cc5d12031132e12582430136038c265803097f300ec01e807d07ad2e4e5fc836f140a24347d74b298f2a3fe24eac71d0ac630e469e8b63202a0b443cd804102e23eb479786b09247216c8d08c3b0f362e4a40cc2d106863ee23d5c00f00611d6e18d922906451cf60bc833d0baa1c6c68e801b197e2e8c04892190062047c090849f0082155c51a902e8e731c6459b45c980da17245bb41b18e7a06c2080c09d2135036e79b82b880a71f1439c87aa802349145328af100223e5c40c836f105a13c406d825f00a624ac16e8a3f072e365c5a281870202225c44789d50eb634245788923248a45248968af1002220641b7882d147e2ca450e8ec919e12ca658c836f16511d6e12f872b0eb523162e891e48023014c531801101b649144958af110320dbc7cb882d04be13c464d88c51b2e061c790872b1a2e44b48a4912f0e16408c6964d1781b62bc47cb881906de20b4278825f111e0b74684cd431325231606d8af11f2e20641b7882d09e2097c0088c9b10f224940298a63014a0f6c0cf924516320b741d38a2b067e342451290950676231417d857f132534261d38a2b071e013c695912c9937014c531892b163220641b782dd069603e430e8101193629541a8832510c205e41c7909c8023014c5318af10022248a5c7c33d243923168a4912f067a075c6c2401196320dbc16e8a1d1bde28746848011069628944628a2b06562e3a462c861067a23125c7ca1d16320dbc16e8b8e80230044684ca1d16320dbc16e83198e3237bc51240118ab6218406d819f16322bc440c836f05ba0d2c50e806d1bde479c17d8a2514560c94168822304361fbc00f81d70e96491c417831919e2141c008429b8f1a0a6a664c0c5019217540104c6782f20a547b448c585a245f4207924702e24054020801f1d250d4e8be8719052b156c66387ed19923cbc77d40db80a62bc440c836f105a3e5c2788b1905ba0bfc08580db1e4236ac922892b14ca0a548948a2b13260e9c1a9429585ba0dbc58c82ff052a2314614c06d14390a569228a6500a62bc440c836f105a3e5c2788b1905ba0bfc08580db1e42223c6d5874b1a2e30a4192892b072e0ccc6cb8b45201a2894119804714b63ecc38c886d052a319c2098d08918b0294181924514ca2bc440c836f105a3e5c2788b1905ba0bfc08580db152224840298f211b56017c6148a3f067623148968e4d12473a9452a48c595e23e5c495881905ba264c02783538e56365a06dcb1905ba0dbc17f8af1103220b40858f971852491449582571b8a0d4c09980470c1a185c7d780db118a248c5328cf114aa28741d3839714560cec764912d009d3916430913a9b572c6416e836f05fe2bc440c857f1059345e531805395e220641b79245105a180c649892b16320b747228a6514a23a940f78a5511ee014c89691290caa3b242fe8a1d01a23f247d7405395e249143dc81ef11ee230440c8bf114ca39141b7882d1f2e24ac58c82dd03f2014c17f857f00ce36ac4c98d1706a1014e5788f9710320dbc41684f11c36324c49582dd10f2225c84a88c711c623f44c981a71f92014c0c3919c9b572bc440c8bf106de20b47cb892b05ba15fc033899301b604cc9174d1787520eac6d58d16a45f365c5a2922f1b553f2640c836f05ba0d448bc82870e9d) (ReplayFast.packedGroup 6 0x323c59d810d033209140bf8b0d001a31540cb92bb1d9e1b3401e85b50b5e1264235424580a2248c068836507960c8c1508ec70c5e02645288c8f175a20b494389fe847f1fa436684fd047e159424b85b0847f13f425185648333248c1e58323033205fc15092591d8d066649183cb06c60c8c04c800d18aa065c95d803d029211c476786cd08562a6c060417f83c61e548738ec70a6242dc020410d822a2cec491836507960c741918c8f218e075c108834104161b3421580b90b82030604c8833175a15a4610882c81732c342d78ec70b6a12643cd8b4080a30f2c04c80511ffe0d6a028c0510796026405c803f053a0a641488ec717ee3e84086835d07e203048d0925900e616ac04a8cd30692136c38c842908721b2491340c181320f2c02880b9053a2fdc14c810d06ba0fc41b28ec70c5e08941a588690cbe03048758bfa818309ec181809914a220cc647856914be2fec5318a25147e33c406086f30e9a0f5437d8df7251204cc49c410d81320f2c02880b9053a3b1c148803f00b645b401684db021a496450785ab085210e436486c50aca1fa48a0410d80a2026406883cb01720a745fb8ec70c5e20cc64789230cbe217c082c569018302645288a5f14c64814678817f192502f68708a5e81733104127802b22d901461e580990172091402840b9a2064aea028c22500a234f48b58ec7047e02641e591fb1f4202f404880b90182492c02040bd844a01444918d3d22d624ec7638199047e4aac04c83cb23f63e841a4800d20fa1ea41268f730e1e4884234821d248e1274250813e80a302641e591fb1f42323c05e8ec714c21db40828051013a01043cd8a5f175a296c5318bfd0e9a0432028c3cb013247ec7d080bd1d8e29840828a67222a0142082c79520fa21a40a28b0480a3060c03a8c8f0132294452f8a4b175a443452a857519c226145a9898b210a17a42f387550e52264c082805112cd02f604c83cb23f63e8403a8a51191e18bc0a68b0d1dce010478580a117760cfc05e80c1222a21445258bad147e2e445028b5319c2447438b8a34a5770d6c9688362a497492c9238fa300122cba7bcc2e112cd351e6a386cc991f323c40b8a50898f1d142638742960f01c402e4a2d9d8e2fdc7948b07161a28b27b0cfcf10a3214495d88589e9f3c0495d8c729acb3de46b2414b829e052c3008f6100b9323e04c881314c928ee6478a3b18031e740204b89946e2e2452f4983949630044c141fb83f6103a427cf4f10a6213c18d82a11619466e0088a111765213e427919b16194ba622585751795494639a92510e654b9e0088a109087456c42152e595e2321a557c80f155d49c650991d71765099e0cc8266a4bb49c411a4ac191fa2b02685c635210a342a874c9490bda062420f887283c30784874835ea49714d429486ac922b15d448a85a0a48f048c1c651fb83363ffc63c50b3807a00ec9234cb3996600c21f0c39f193e1a1c6b483e111364974100508ba1160c8a061c0951a7216d423290b31a560c8c62a80c32496026c8fd52e388b6010236dc6db0b454b861708872a5bf315485c52dd877631ca96dcceb0d1504c67888130a5b31b8c37386b908a12b2e565841aa5af0a2c5a652d59bba1a32969c7431b6e1fa2793c37f19d5381e3ba8e069be7151c6f94cdd9cfa29fa117c85d19ba08bc5864cdd90ba3c9c66e52d1822a0022907c149241d4b3e3ca9028a59b14fc3ba87c292cb2594429526d8ac6173c0bd4c3b8ac6216c61d52579d72495a8a5c7e70d321fa27ffd26d06c503ce1bc80f305b6452a6dcc33f23511eae1538ffe8e730b4439c44cb8ac61c5c3f244c78492090c2658041098e40d43d544e38e6a1cdc35e84e30a2e36e425f52cb84860d6a6e5c3b71b954b263ab8a92a58f028c0b441ef9c6e226c0f752c582fa47a2961c28b24ad4b0671c8d6e9ed30b447b452bf810238ca95ec39b14dd4aee69e8868a573216c86d52b78f921f1412f84eb152121d643a88d2a56b1aec43952b3868601c406252b18d7e21ba957d09920514ab61de840ca55748145fd500183561c3c80052a98f1a1fa209fc14d027d24e601c8938a0db41b469e4b858c222e12524c6b714914a9e16a835e808f17a42f38047097a12d46d352a390424a8a952cb3b10fd4a8e4a48d20a543230c94052078ade2eaa83fd07f240e0102130c829105a3dec13084ef1e412e1640b8997140a2e1294fc3e3025a0faa94ec12b0161490e2e79242a0130a6c3c69008a537059c1f54fb98ba205e47dc524388be1c445dc8e6100e616c21e2c7a716190f0e1e183c50082216c3cd9242a533405457f85d8a52f0b3c6b84a8d85b62a3294ac039120d182e25a860b0bcd4a4e1688ff697c7186c5f14943851e2d320abc1570742250a947c379102628145098e5110564a3c3099234a5230e74079528f900e2c94485889a814f43440534fc7856a3f1a946d21b1dbd4a2e0b7809101990a7e020855b0cba3b020f3c00b229d07960f281e7053e0a8451852898a1a146451c5287928a235a674ca05020a386c6744a0f941e2c32529c61714a62f5a942c5b91b2a33cc7f54f4f90a6402c7a74fe18c6a15bc30b8e5106f228144ff8bed12f62b744a2828f164a179c2f48519113629bc4a688c325023f842c785c5082e138421a52838c6a2b744a28841051e3e642f481331699))) (q (ReplayFast.packedGroup 6 0x97e12f841c87df108c779414182820fba257c4390fc5128e38d822089430264028449d8bf6294224dd099170511c63008a5088d33f7c52843e79ade38e40e983e687e316d4292849b08d50f9e04a8341063d0f7e5318a5514b633fc5234361903e210215dc0950ca50ac68a78b06842308741a1801e82973964706402787b6026464787b914aa299430b82b1004e16dc52e85c5148e394c8978a5b029628dc7368ff1072e0da457d851f0f1218bc33f8641140a27fc505889b1a7224644948885120230d48dd83e705760d3a0a5c2b114aa009c2e28a471ca602648978a5d0b6e29941ed8c8f02962954528834b1fc1052e52a8617013229946479205105a27fc56e82111a72052c2fb8f3a842318bc8f88e7f14e621041249127071e0d8a013c2b114aa185c04c8a6507b6219c64780270c5e18d4528821106c21db476d8e6d15fa0ece1c7837ba40a3e221b0cc8f01320f6c4338a550562009c1088a650c6a2944317861706f628144ff897b121a24a40a58e6d146e0da404c8a65072e295431a8a510c5e0f6c6478e0d22863b8c58480d1143a44c43008ae916d6346403981431a25052e1b08aa70766052c51e924706b90d867ca8a03049645a407583611e5e3aca0a5caa7076628f4923814a876703ac6b2912682972bdc7488ae9029601021bdca550c2e09866478b9084230264532863514a218bc04c912f0f1a0a6c38587b50bad009e30b83db0132009c897878d06f220b450489ad0d0614e43ae90f30535009e30b809914ca0f6c39087b91fe20ecc5ab8c9f107a21041478a2b071e0fc401c826114de23f44ed878b0422009c11c92050c2e20b45f48a0513fe28240b1897b135a287491d90590b1228944538d7e84232d5c5158841071e0a3c64f8211111e0dec4168be9140a28240b183df11e226b450e8683012a416464e8323144a1c040d983e087e335a474a89a68767185c74a8a108563295404c8a65191e44b45338a4b221a0de41234261993e0a3c44d42478ada185c4168be9140a27fc0b1815b12f62d4c56e8b030b1616842bc8b57051e30aa122c5e70bda04d4803421186fa05845f4420b99c215d40268da5129625bc2f441db88b6174c2d640a7814e1bc20ccc45b234a0c8a09ecf6318ea28ca086cb0d109a31fa082c71d003617546e740998132216c3c78105048e3b0a082c09910b632b2060caa91f2a09240208b0d027902660608105045e28fc6478a1d0132294452e9158820b030450e8a550f1e1d743a184b1013229445258575175a05fc6728b9881831e3c3ae87430962041404c87210f72030438b8bad021a299c0cc81db191e05fc42e899712de28fc4bd8a0904c243c20ccc78f0eba04143a180c1021a292c52a84b10132294429c817f1316269c7f5410d8e2e026411785d3021a13d429190391e2e1f8c4d886cc821b174c3f4829104ca0b4c00d84ad095e116c78b40c194aa1e3c3ae8743148e04342e280c0821b291c52a84b101322944525910d0aea043452d904124aa05fe04c8a51149615d48868c8f175a179a086d0e70e16029a060c78f0eba1d0c6db8105044a0264060822f1b5628ac51f8c8f175a043458682490fbe0a6451b8c350fd240a41c88369069e1c644968f1b144904363c7875d0e8621640868247146e0f3c7ca8041027b1344295914f0b6904363c78859045e28fc1b48a2b05c60e3c647882d13fe24a41a78225020b1d7492040c18f1e02645238a55012a2eb40608859234a1d7474187428183323c181822f147e20cc3178b0d206609ec5129205105a2fa419980c1140a05840ad893f134e243469986830a7a226c44a888f126e34a41d982b0818302646478af1002228dc4919230817315742544051820a36841e5805106460a641338c7919620c74647810d124605fc0eb821106823ac43668a5d085602e490280c0821b04146d083cb00a20c8c63c8299049e099c6588225021a478c75892aa821b041459780d1079601441918da1053202645288833191e04340208d590f5215a476388510c5e34f480f8bad0bd2265c4b7897b1412286c5fe8a62821b0f2c0288323020a368463c8299049e00bc04c802b0c562cbc419803d24f6483c09e824509b63b1c2b486ef085210ac21c856708d2442a082c3cb00a20c8c082819b05320d5c62041058796014418e8323021a04140cc8c5503ae077c23883f10082483c69383fd14c10666082810d07960d8c028831d06463fcc3618d271d620ff480f819907e24132082c10d00a2082c082847187960c7419186ed03be2fdc1fe8850820b014408683cb041608440cc836301a20c7419180991066323c7f992bb03c600fc150904f1d8e0ff43178104841704341e5836300a20c741918471218e075c1a08eb104163fcc42886cd008214d4299842b0b6a026441985692332297c5318cf1184511c608683cb06c60344028831d064606641f884711fe63d0c8278ec707fa18bc4198c8f020911c61e5805106460fc4086819906c60c7404c883318aa077c6a380410856483c09e809b0ad2298421c843b07fa159c576886908d31ab452f8a6319e216dc61143f18796026401e803f2576078c3d491c11d8d06661e583630646026412292bb033200fc6ac81e2848b3fcc1268aa883330f2c18e83231e86413c76383fd20ed04361e58363022a0d9402883230132) (q (ReplayFast.packedGroup 6 0x289452f8a5b0d6e36bc419912f1036037c52a8a2b037e33641d783ad03fe203c60789f50ade15cc2b8856d0c7e26f44e28a6f113e29c458c89cf123a25a44588ba7030e0ca47c68e97010d07fe51580df19b20eb41d78a2514b606fc1ed8833225e297c40d8a550e021bfc194861715de07fc03783811bd907fe3a98755103648d453b889711362234483863f1f32005c15e8d0d14262ea447881fe95df01b435b881b0ea6185c6f68e05070215cc2b892351b4e226c5ed8aef1f3133665128a5b145606fc6d78a5f10360ca45e94cad906644bc70642d9837e0b6264fc28724b9080651f8163240a0cd45f48f531bda190431f839f00d22a4a06fccad14ca037c50e8201147e333452a494397de3cfa06fccad01be299c52a85c5148e2d9410087f714ca36bc30b920505b62fb4515862f18ed1ff6582836281bf32b45328201147e1fdc40187fd14aa297c3aa87530c2e250c1a582df05c2098450289ff141225ec56e89ad2412327c06f8d69073e35b2656ca550fee200c40091f919530b6c51b8051145513c627584f109de3c344bc8c44840308044a1c2dd146d08064a18201014a0f6c3fb87fd14aa3b2c19f83b5221a299c654922f14ca185c18e892f16a626a450990ef16f132a652a860504023b2c533910d14960c0c05287f7100620043fe8a5f00a21d345328109130a269c508820b1ac60a3c6b48ac918550806100894385b628aa448c6fb0e1632a2100ca5514ba185c10082dd146e014453283b5060628741ed880314aa297c4a18b9905ba28dc3fb88010ffa29544bb8ae112f62b7455989a7140a056475f889106ca20f41ad862f18ff0894628c73b050312c42fc420185ba28dc0288a65076a2e4c50e87f710061ff452a8a5f0e96180c52e903d12ee25f4570897b15ba22044d38a051ad2056475f8bf111220d9417682ef246a306c851835b1136045c0be827b05160a0431691e904ce140c51286cd0df608024a1ca6505c20b7c16e87550fee200c3fe863518a2259c2f3898b134e28440ac8d6912862102628c7f710061ff4653838113fe332c4f5c9452319043e1da835b20c247b42048c79239d037e51f881b1e7e306c64f8b0b1082314463f8a5b0f0a056c31a888f1186352c4f5806f06ee037c087893e98ff206c60d878518fd32a66918a5a98ff327c5858a6e98ef16dc69c8a6698cf00ec13387de98cb030c04a917317ed27ae51f881b107e2c2c628876d0f0a056c447892b13d5314640d8c9f1cfa20fa621c0f106b930b60618c2197ee1e647fe4a9d94aa29742e28a9d148d2fe62ed85ac97ef19ac3338040979f0c9419b8d2b14392eee19b8a1c925f01d404a8d811495056e0b0815b152524ae8988e25170628922bdc2dd072e206c2bd8a11185a1fc43fa87270e4a0d3c49785e68af70b74495898b069e44f45c582330af634025d6c82113162eb425e85e6975b262c4c988d705d234025d1c85b22ed283e8d287a91da109365078d5910b240b412680409727297c3a68a6297231e543858ff8970f485c7a74ad7a0da214a173c6b70efe2b5a122c98b10421cfc5d582e712ce09124b2c9651f9634f25c0c60d0ade2bc44c58f6e96a3155c2ea9018965f05240204b2d8f3648da592c56f1c923ab2064c3430822047c0644b1f963e4aba584c2dd23292a0e0ee8fbc90271f1427587c8901b05d431286ac8c6318c454142bf90262e1a023c821008d036e06d82be88f7203423d459d902e1672122c80304892ba63858ae8954f119492d4a51876a2a9a405c8091015131e7ca84c68c172084305467980563fb22eec5dd0cf118ae2ee862a8013177400440f78bba03da313c5dd0c4d135e2ee84d68bff17fc52845f98bf229422fec5fd14a12c1e8c18a50960b449c5284afda31e2942267c4cf14a117d62fa8a5081cb039452840eb81d62942078c0f114a113262648a508cd719ac528465b8cb6294232bc65714a1195632a8a508c4b189452846238c462942269c4d314a1199e3338a50898b131452844d589aa2942266c4cd14a12bde6478ca895db323c41643fd801a119455a42999666428c1fe83bb1d620c8c1b1819b0532078c78080509507181494248238c1a2a0a3dec5c70f79153e16e882288f71c042a7423788f608da43ec82124a1203e407887c864f0e74193459d8c621672122c7fd0489205640a927095d31d748044807875a49e22c3c8010b0d1e1e4038786959320247be4aa99026475a553c33f1e952a6e40b8df69393205c739446d939211b21a6c03f069929ce40b8d0a9467020c95f4a2f8aea494a513c2dd1725286e4308c6693f320345a847118e223bea4edc809144d275619f8c429273048c7d14937903e27e2422c5751089215e894885692371d3463b480b8b7236d22a6c80b145d139e273854c8c1715bc30549058dfa4b32426c80915911f8e42e926a8fbf37545fc47b5a1fe129a3c7c14f1f991e2e40391628ec3207459246ed90be3d12364c71d179d1b164048c508ce318d463245518e361542045c7150115194e37f891a8c03207459645fb877a2e020edc67103b516ae8be8db88af3202c66c456990ba275229ec03b237d09c679782708a571c34818451f8b9e41ea22ec79708b903a642e80e889fb20843b044f58e362e8a22ac70d08a9137e38784de89b7203448242c1805e0b0220ec5cf24f9) (ReplayFast.packedGroup 6 0x1f9429391ca83331b34215922f0ade29543038a3f240a09844418b25140a287488a920112f602542c485b70b8a31dc2d88a47161a14c40cc8293047d07fe52f800714ca48bc41080df14aa1d2c0968b930c0e15bc38587951652217451f92051256098459c8a05033e25ec603415f941e0932096ca5514ba17145338b65148d001e5c98833097628dc0038a5f01be1c2c2788b67025a45246ff90b1013a00ec62a850e825b001c3858a5f01be07fc51284bb146e13c45b3881b14aa04b42b783e102be372c1fe80f10cd6121623885fd09f219da1fec04123a2467c3fe43e187fa30845bd412d8e1628942788b670e96206c52a812d0c5e18d45bd8a9d02be1d543a986171b960f844bd8a051d7e0d941ae835b160a03c44d891cc87c3185c81e85890b1628742158b651a8e291c0c1842f151104b6278881b14aa15944bb89a511da04b45098a111ace25244c586bf0e52185c3858a2514aa2e642f38a1d185a2d9454e8329148e1d4c90485891b1e162c34184871b4e2a242428ee4825b159447689a512ee1c2c512881b107a2104147876d0e461c943c18dd30de6252c5238753036625bc2e292090c2e30fc5cc86870d06179c50e812d090a30b46ee832907c113c63dc883310362954525910d225a299c2b684f10aca25dc4d28617188a0aec67e86831b3620f41478c9d08ea1c8c5e5456590362b744a38723107912ee52a8617000e12ec3858b92897707fc25d800701be297c5c988330a2644b48a487f50fe6289440d8dff153a027433585af0b6a36642e9844119be291c51f8e25072e0d9c572806f00ce1d4c1308b3922a628246d3872d085e232225dca5f000e07fc4198513225a45243aa8a550c6a12ec3058997131625ec4d390d31f6e28746bb8a468977295431a81ff0a261fd40038a5f10361594385870d14c6364c52385c517ae26a44d389a512f6262c56e92090bce1fc425d8d028acb297c52a86350aca28fc41981ff0a2645248968a25000e408c5c98d2d179e2a742bdcd6b143907fe0ff8b928acb0d9c2bd44df82e64aca100c1d71b9107fe419800703fe0b1c38780df14aa297c10084df149644348768a2b0ada206c30b881519fa25243918bb289bf0e3c795870f16ce275c0208a2b074e28dc26f81d10a1f42e46208465028a05242da44df8e1e2b3437b8465042206ac85c421185a208446c242c78e1e44b48a484df03ae0b1c6ff42019e561c3c40d8a550c2e0aec5b38201008228ac26f81d7058f027457a42bb94aa292c88692448403295430b82d10e961c3c40d8b67008208043b6872315521fa46e98fe30de625242b281d10ade13fc5838bf70bf908063aa81eb1036306c7c48a1306ca0dbc1c0890d146e29dc1dc88e1182628741958e971d3a2f4a0ffc0070e1e297c51f81ff1df228ac37981b3252107fe51f86cf103620cc3b690990f2e02bc8a48a2b0bee44c460d8a131432243444280f2815f28fc4198a5503ae29a422081ff146e42c44eb8ee10646292c886912d143a01d405741ff872e2c744ed8a1d214e292a003c83301be295452f874b14b644bc6d780070a1e07fc51f82bd10ce2e4c3aa87530c2e1c64100827b058e1fbc3f385970a720a8c1b28bed1f123afc31f85f71412056c15d89ad14ba1a32100ca55106644bc6d78a5f14b60af447887190c2e219c40d91af059a093c45383651f120e3c2fb9059143a297410048f18c2e28fc4199205199a3e2450e8b6b0bed229e9028a8b1f11165e38c91af0fce0a8c66041ff81be001c0ff8a5f14b620cc15e850f07b607ac6d7912f14aa165c51583b5067a0c740c08f93013a01cc5fb8c410082133c07584610bf23f5421445978d6e206c2cb8a111e7e3e6465083ad10f6226c537896b246a2fc41c0806f140a281c4868d671292274c17f8d7f030e2e9a2cbc6170ea61d543a6881b15c22bc47578bf1246a29dc5488d43132a165c79f8f9919420eb453745978386284c50b89bf135a31bc4d08709090211f423c85910d061a34036864119d5143e51b80df03fe297c52d86b71b5e20cc897881b14aa185c8b091f906de281c2b9857117da3e244e986410c7e0ea412bc87b14e225ac8c241ff94be296c52a856f0c6a3432003c833225e297c40d80df14aa2894003815fa40a1d543a986171d7e389459c8a051bda06846b38a88800f0f6c6568a37144a297c52d86b71b5e20cc897881b01be29540ff8303076a0af42c98ecb143a2974478856f0ae2001c6368a131422285c4df89cf135a057c2878c0f13421c0412b8037114e165a287c1b91a8648d212bca5f14b631b450b89ad1422273c50989bf0d6e36bc4d082570a1e23d630b868284af206c228895712b625a443d8ba702b2095c6a540078ae215cc18183db146e2954320863f1a6a001c5a6889f1e7e256450989bf13ea2684380841a800f15cc52a863f0ae2190469a862f057a3b2c50e83b504f6229c00384730e02004c2ed89f50b5a271422088f517a22f3c62348a7844a0a1c1ad83650c2e3e22003ca470c5e15bc2b885730d6e206c45389a1137a273c39d8ba7096225ac238800701e2060c0208b0508b632e2453c5710ae6106c4ab886f114e2f3c0d08e6a91e31adc40d8d0d1292264c31786350c8218fc4e88a13137a3cfc5a690fb050e1c0439d84b1157e17e43018c3e857b292c88691d283ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c52f87530eaa2a444678b931456027c1a5856f0c1a07fc532914906e6289491a88c106621d2c1bd82e51dd2049c0b48821116e23bc4c28a110376291c2788a4b232215342e48a1c8b37026c0a8454d8772218476085d10ac21abc49c862a89e315bc32285bb108e111c1d6889a83770cbc0038b9314be28ac04f834b0ade1d5430681ff14ca45241b98a25017248d446083310e960dec1728ee9024e1b3c53b8995111a21843a6882108e6158c19487050fde0a9c2438a1d002e448c5628205149618bc0dd89fb09e2179a243c60d145642f44438a4a85cb297c515834b0ade18345329149144a0cc44308a5b05ca06fc1229069137a22d44fa89a10e02291c19484cb0f6e14d41fb8ac50b6e173c50e8a4b0c8a166a198c70b1122296c12289bc817307fc532832f06f62e4c0038373144a183452f87550ade208404f8a2b0e9603e42438a5b0d6e153401880b905ca1bec16d880e85cb158452f8a5b0d6e21845128a650ade20843f787e505923ec402085350a6629143da8a470e0224cc4078d2314960b944de8ec115c2018c50e40b98ac22184512815302e205e450e801d066201ac37b8717087a132c3f780b905922aea2a6c0f910c215bc01782cf0c5615340a98179143a0cc403586f70e4b158c5ff46f7943a291c70491a68a9b21848358d71235e484c02087d523ba1ac2243c0f91726001c1978861013e1d2c3858ee902e2121c94b8030890f0cbc0038b930e161d2c774817110c20dcc0ff91490c1a297c2b788211456158419482db070201bc57282fb0b6e24243598945128e18bc62b437b9726001c4308a5f0e961db46d7870b1dd21f9c3f28127059e158473e803101f248d2197c373144a07fc532860d14560cbc51f437383fe29945c9856f013e28ac0038a5f0e320dcc525837b1b5e1c8c7958b67008215342b28a3e86f70dcc5258b930e3207fc8a48a650c1a027c00384871e562d9c02085650bee0dea2b2c71910c20b440b88b371ae1121e5c9871903fe18342b7809f0696001c52f874b14b6159443082d1202a2cdc8d79069116a121c0bb866c8acb45245328755145628fc2fb8f8918360df45089235118209121b9cb9303fe299452f80070c8a0dcc5328645229218342b7882114560b6c4438a1d09e2179c3948ffb071e2bfc2fb44f19316284478c437383fe4524306856f14be208451587230e4a179c418899683ff2e4c04f8923000d03fe2dd8a46813f28ac0038a5f0e9627dc51b8c3509e22e4c04f922f07a218342b78a5b24021adc9038947129626f4484896f01fe07fc1688a572396479c57f8a1c83ff48bc2b78861144a06fc40786e90df61c042208a470ac6132c3da8a590f3610ac69e8041187e2b140b88ac7233103fe3bf87810e4a07fc792409f94be1d4c3aa8c35146e27dc5158a6522920e9c04f860d0dee284c2b2837314fe27bc58592350f0a192c44d409fa29229945c984f1186a28dc4fb8a2b000e297c3a5809f0e5a1c2c77480ff0e4617869738a7e86ab1c2c2f0858e81ff049c40289491262284c39383a706aa0d3c07f8cdd24691c9e4a48a130e4e29fa3f1c5b71fa63822396c09f146e28ac53283a714be30d48068a5a813f001c5158a6522922e4c2788c350e961cb42b68a4b0caa21843f184710bfa188c3128031084e0b3c2da85ad139a174434e809f236221fa3f1c56d149619544308a2b0fc600b40bb86250d5e17e42e8842724591f8e51b83a70fc51cb651b83a70e5923264488a24914f0cac50e472d8ada292c32a8a372202004448b872d02461f8c23884270ffb16b42da85d100ea2874195830e884f109c67347e3946e03448158b450b5e24b42e8890d23ce2872396c6550bf217f408a902b162e16d42138f8308ce1362395c6bf15111bde2b78d6712921afc39587291a023cc22b2c92d14261592278cb93226228ac51b8a3f0722001c52f8011127e284433b885b09e22e4490044f1a45e15bc00889170eaa0d9c51583911e3e06cc9678a5b23761adc0e1908f1612242403784f11f5119de51f8a2b14ca45244a08f3f121a03ca2b2c351069e035406987270462223c42384f98c92226a278c1a711c229da273ca5b0896313c833898489770e3c8fb448790c24a4c38c82d12466007c8d782a104390f463858c7c800f001c5c9423f904217947969280841315bc41085e711ae12f41e8413994aa18142b78a5b149644346af911514ce08fc09c8997128e082446b897708e6162c1e8c43501fa493a104d10d148e292c88e92e883ff034c06a8fa48333179c6c6868681bf2954302856f14b6292c8868d5f222a299c11f813913522f2c7f5844b089e139a003c0df000e29940ff8a5f14b61adc917882114aa1d2c3a98607090e06640cf84bb147e48144418b251672287488a9201064a389404a831d063e28948d283d307a20824819879b21860fc43f444bba45e15bc52a86070ea6296c35b88210fc608bc3178a4b222a299c11f8bcb0272251c2258977086a48244a88a76890f48bc2b78a550c0e296c38c8717144a291c2e2824d0fc608bc3178a4b222a3d5a126ca550b8a28fc9028e2504c22b9459c8a0500de019c4bd8a231b4d0666917856f14aa181c366842b03321e7411f822f161a28fc902826111062c945028a1d240225ec63b8588847f44545338c3e8333066442e87e321ca) (ReplayFast.packedGroup 6 0xfc404f800714be1d2c18c8a3720d2043c1bd8a25080628748cc80b300da0cdc30186230a062e6c32289810336244c42586cc8807158443085ab02f22dbc52d86b1148e1c0449986228633292c1b2809f22fa0fc4003886114be1d2c1a582dd211e25dc4848319143a05e419f913b1e6a0b3c020838b012222740a8431986322c4a1f8c00710c21ee404f867b14be100c37d870b0e321c5c52d8a25148e12ec01d83bd0592391450e83f1245e128451d8a371496004423d43f1800e027c20186fb0e2e1c2c52d84bb077a0b247228e09000e100c37d87170e16296c38c8a25097614d432a809f077a0b247228a1d10c21d2c34d83f10d220cdc2d4469b813e100c37d87170e16296c38c8a25097614d40038655148e0ef41648e45143a004c19b85a90c0601b42b7858b1bae26022d4ca1d016615f66b58a368a6b29941bd8a4714be1adc3179135149512ee52f86b7148e18bc0038d3d1c722994525837b2269100e0038861013e297c3a5840314b613148be84bb0eda1df48a58a6505922e8a25dc09f0e96001c43084c522fa297c2018a5b0d6e1d4c3aa8c8f0c5e12ec02082c91c8a1fbc3f38a1d0ac61a4434d879d148e02cc87c8f35081a29948978a37144a0c941b280110e0226f45089117233a1ebc1738847149611141d58d030caa34d4034857d161113162ad85350fc912ee52f8a5b0d6e18bc43086650cc23ec4525923309962894243ca470e0244d2201cee9202e464401d865b0292053462a900b04ca310466f8325062f15ec51b426599be46620cdc6fb0e161c5c52d8d15148d02ce0038861013e1d2c1da80b30336310c851835b01d6099401882cf0476484c02085350a5e17e2132c3b503360d6c62188610ac20c5c0208657098a17e20cdc051076a2184834856103360d8c07882651dfe195417285f907e2131402042658ac2218418e832307f20fec1f882650d61043e430873881671d2c04f805114ca0dec003810f00a2218405990a90e320b442fd91ae816741a42b08861143a289419b80b305ca0fc471c86b10d56054c2db85cf148e004c036856f0c1a267a1f8c2c905421faa172d0690ac20ed4430906106460fec56985a90d6102ce834856100a229944308a1d14be292c2ba864501660b248ba8b3714b61bec38b86b705c902ce50e8a25066e41a42b0805110c20fc4358815302e20fec1ff80b301422cca1f8d069076a218413283f9166627940a6832f8e163ba2132c561166e1fac8ee870b0f6d066e834856107060ed44308317049e09940cd8bf506460fec050814d0d610c5e164829d0fd509961c1824f1c72066c35883fb20c1043e003809f0e960ed44308a1d14be428c1ad8265059e0b241278c79021e0c8c20181451dfe010471c8ad484cb0ed4430840d02ee05c4004826485cb3ccc5234265876a2184204833d144a0c94206817102ee054c0598265223e1584018823b06be0a9407b81b3062e1a6c3f385390e161c5c52d8a470d6e25741f88a4a84cb00fc7a1829d06460d7c07b805a816728941da8861242601043cb85290a6a331c0f186ab0e2e0c8c2db8a4700ea004c05988b715c23b32122c6230c4a45ec17240b99b96102a04fc245000e027c05c8b9310c248bc532837b1456297c3a582db06e60994311862520d200c416782e50df61c2c38c8a5b144a06fc25d8aae85cb218466387ef1b9647f2132ca2b05b602e49178a65048a001c04f837b14be1d545c9881b06961d2c172838f065e121c50e8f9b121e27044e9854d0dee3ba452d86b715f215b452586550bfa09946a6870595be268237bc71911911536078865b0bf9121e430922f14ca206c0bc83d7090e010432d8c430d62158483444879f5a291c0bc8861059241ac2b08ad3166e45d446285d10df6296c7f48a4a87af156c32b86b0865f02e49178a6514560b941d783ad071e0914003809f1726218452f874b06ca0e0491a889b0a160cbc0bc88b50663310c020432f90c20cbc020856502e20d1c205432fa45e0b2420483471e56165a172c74b000e027c12280b917260dcc51582db245e29941bd8a5f0eaa206c8a4832f06620d941c08c1b17a648d45098919137e359c187807505ca287474b8077030a21b2172c861245e29945158a5f02f24a4c5128cd911223ba4078865b05c90dce4308a2b06520cac38c82d1143a331c6e58afe86630b6c43087530eaa48bc532881b0e960cbc7cd82fb143a05e419883730ada231452586550d5d0dce16d8949142620fa198c6bd0e550cbe9178a6510360d2c487890913a62b745428847061a0c3c317807504ca251c35b8a5b0e163ba4078817105cb0ee40a842658ffe15cc2b885f909621cec6d6818b24fd09165159131017248bc2fb8a5f14ca452416d8a3f10361d543a9920512824a4436c890d1ace3ae40378bde83ff099416183d6837722d402040b98ade027c1a58a2b000e297c3a58b930eaa18340ff8a6522920dcc512832f10c202e491a88c1066206ec0bb81711dd2296c0df8245137a27d44d087010882291c2b187ef0f6a0b3c4d141bb94be28ac04f834b0ade2e4c3aa860d03fe29948a48373144a02e491a88c106620cbc1bd8821000e1d2c1728ee9024e06ec570898b0e7e121c50e854d149619142f485e701b21ca475a454d9dd246442a64487890e13c60318a468377001c33d80b9065e)) (q (ReplayFast.packedGroup 6 0x481475f8a05137e1c120b5c09f013a049c01d80070e96048c10383ff0ade323c3018a3f14be082c07c816b022e48d40a888c1071e42c45078a3714ca0da457d8e7d1f12281450389ff0fe61fdc4bd890d13a62b7449483550fe20d4411f84f884171c2c10383ff0c0628fc31585030d9a067c1338a411ade01f450e906f146d081e301867b005e00ac3158d6f143a081c04e8e8f0b6a1a7c34e85cf04161c2c23287ef04cb2dfc13686cc841748bc5328fb11b5e44bc87987eb1cda09bc3ef4207a45e29942c98a3f14be010413d819b14b636bc89786b71cda42c411d835b06ca09cc5f68f891d7e0e84502806d066a22944bd890d137e0bec401851b0dc218e42c7419b8e1637fa0a0d1a5230d04ae404920c82470fc40038861013e048c09581410d621abc2b0855b0b6e45f4206840b059e0b24192833f0062010450e80b319ae28dc04e8d6b01ca05420a0c1230e96001c430812b07e2027c0b88179143a02cc51b832f02820f041de917d07ea44bc8d7855b0df61c6438b86ab1c120b9c2ec414194be296c35b8179143a05dc0a9886100220dbc45b819b0d5616dc1038a25066e17246b58a47245e05048978a4b0ada0992103c3ed2531066e0bc8a1d02ee054c43085630ac2291c01885c9059e44dc512412b8c06048c1f8800710c2027c3a58c8f02560c6438583d11dd245f4532817123d2103420582cf064a0cfc1ff8a1d0336292c8cc8645173635ac4bb8a37128a39d446b419b82e21c2c4309243013a2dec62a8b7f03621b32095c12307e2001c430809f0e96066c523820b01d2081c09587ef235e1a94956412ba25e29945238a5b0c06218415382d1059e289401083ff0e0238a450e8e090255081e8978a650c06218437d8719004238a450e8e0906f60a9c16783ff025715bc5128a470026297c52d86b7191e01b419b82e7146e0ed4755899f12ee25f40a989471102102c10382ef02550dee38c8a25148e00847148a1d0026382437d8a5b10c2297c036833705ce28dc1da840d02a61a8405a8aa511750b9e512833700da291c0098c8f00220dbc45b8b77253a0b9a105ca5f14b61adc3018a4b0b760dec10586fb0e322894201876d0fae46744de8ae1090e0ed40088a36890f391423dcb9b1439100e430923710fe299451783ff8c461894018437b90c215842ad86a522fa47a42068a25059e1f6c3808031246e18945178a648417296c525844b0b7615b488a8a5f0d6e180c43087ef0fca0b44164876d144a1c048ce89bd13862b844b68bc30b4610ac03a86cd24e6082c5968a6508f628bc312420ba2fa0c8a0cdca5b02460fc40038861013e297c3a585630e2e40542658ac50fde287400e82c90282292c88a919903361a84105917d0f6e102c9178a61064a15f2105cac5143a1db43a590150ac61adc3a98755191e180c2858b2d0a6629943da847b085603e43128bc3246a2a44322897711822b745a78945108e46f410588d71b8603620cdc4ad0a66373a0a0c71710c2158c3f782c9202a2b1400e84cb01d2173c3b4412387e2001c430809f0e96066c0a0837b0246158c38b85cf0fde0ffc359412382460fb451280e914ca36bc8978a5b191e0d9452380210e0238a450e8e090026100c1c18a3700220b9c19b88b714220eac09788468807048c1f680211c52382450e8a5b144a291c38080e914ca36bc897860306ca297c018862302560e2c03690611d5606cc4bb8ac3222d04ae2b780130e020c940368eab15ca267c4bb898105c20b7c56188bf21f61ebc058812b10910fb66b7833d0e324054087801f197a00c21bdc00707e2027c3a59243063245f44eb870b16f62dfc3668dff04e62c048564141813e066c1f8800710c21d2c1bd8141248637fc1df8171013a275c3588c5516f615840d88d4082830dec0cd83f1000e218404f874b01d20fb40a08d6f067a0b441fdd015003e3a4c8d743ed877a0fb48d7414186f6027c0cd800710c21d2c0a087e50fce156c16483f905cb3c1c02041418e96001c04f819b144a03a45328daf14be206c8978a5b06f60d944308fb102820b241508e450fde0b9450e8563146e01b419b8a4705ba0bec380801112120b9c508892921ae433a0a0c19b07e2027c003874b008234b4059814086f7066c1b283f1000e218404f86fb0e161c6438b8a250042291c7148a1d0166382400989f7146e0b7403683371bde244445e85c90162054c09586b105ce1f5491b912e85cf289416e8def121e274c4e08a5f14b61adc52382650ade15cc2b8822f05ce43ec5328daf04ad050651b8a1d14be296c35b8a2506ca2184596855b225e39bc358814107f60ffc18e911f205614bc24e856f04cb01b419b8b0883370fc4003874b0336156c1bd874b000e0fc40cd803d04ca027c596912d14ca292c091831914b636bc201847b8ab6218466387e505a20b3c2998a250062188c28186450f6a121a201c56d0df61c6438b8a25148e467449989bd0c4641a467c8a368633001c2ad88610e961e5c38587e484cb297c35b832f14b5066e1b283f1013e001c52f874b0336200435b86bd0d7e296c18c86030e1643b45128a4b0e961d543a98ee904ca337c5448a1d066e35e218cc70b10c23ba40b891068337292c2b6809f22fa0fc40038861033629848488a37222a0c621bdc8610d6247241ff8bfe833744b45328a4b06ca) (q (ReplayFast.packedGroup 6 0x1adc3708bd1108a26f41c789cf18fe0d6a133ca651b5e158c38b84cb0d621aac3f78fb10baa0a5c2f880410a5e127490282a4840f44545258a5b040e28dc0288a651b5e099c2258a470ac6132c35886ab1f621754846426786ca292c6478a3f14be099c37d82a50bf217f408a82ab071a00bc1378cc709b10aae264842511ce00c2152c60d025509b658285fc84cf1adc370820b938226fc50a8eef0521081e1a58386828b214c8f0879b234904fe0918145054a06bc512870b1c4a09b4017874b000e027c103803b04ce00f40cf813f02820aac213820b00fa17e451b860d1be1082e3858a3f0416452a155c1450e161d2c003809f0246081c01d8267027e28fc10590e6854b05143a58007013e048c38582070076099c09f8a3f0556082e3ca8a650eda00f4385807d146e0e5c0088a11180a1fc4896862f248602746b785b50fc628743778465066a35ac19181470909081e84c8ef91ffa01042ad8f230fd105163858123013e1d2c366814503360b4c017820a828b1d2c09192050e161b3404f8a3f000e00f4617814521c640a4873892b14ca07741f782070fd228dc1538397002224fc1f141458e961c2c366803d185e04fc04f8141024628fc003876d0f2a0a9437782e7146e0f241ae814506450b9e53283970022284460287f1225a18bc921809d1ade1f8c2fc831f143a0c946b542a582461e54532876d0e961c2c366803d185e00ec04f8a3f000e2ee41038a3700222844602912d013a2a02103c03b027e050404f8cb70792143c2fc8207149504fe38581410246027c003874b054a1b341c38cd300a22994169803b07920b9c09f8bb90a1e3104525820701e104fe21183ef0dde10fc1918499027d0b9e3858ef921ce40fc1f787e885a71c2c84c90e71ffa2d644c342a5813e09cc152909905573be45809028854b027c09182730076099c15242078c1a081a152c03d070e0e348588fb484171c2c84c8ef921ce3ff45ac913908c631320a0c20b14ca001c0a0855b0246027c52f874b04ca296c6d782a50d6e18bc34986950d1e197426282ab14961bec89a8a4684cb00fc01e87970e1641948738b830fd2118c13282d2854b001c52f809f024605041058a5b225e29946d782a50d3e1a9c1558a470d6e1d4c3aa881b0a16180c51f829105ce0c621aac18d191a2682197c64523bd0c6652f8123147e0504285820b14ca1d543a98a5b052225ec301912f1b5e001c33d8a65147e48146658f89073e0e84452889b0b76379c91a42ab94be296c35b820b14ca36bc89787530eaa048c00381410ab6142c3018a3f013e19ec38b8e6d052225ec18c920519963e241c783a111e60aac1cf88a5212e11ea155c81b0a1600fc51f874b144a0aac81f88a511361fa42b692350a6601bc7ba84a68633180c532881b0a160b9e2b7894914ca28fc8d6881b240a394417082df19963e24503864b073e274c64f8a71097a1cea152c6b70ea61d54532855b0a1600fc3018a3f0e9639b41488b53137e0a9452582e7148e1c5c6638319240a04aa18cc60307fe2cfc1d9903e85cf16ec8ce8b491f02289437d900507fd0a963018a650a1619ec1738a47054a342450e82ef8b26299451f9205066a332c7c48157073e2292173c03d0a0e025493642a5947e142c30182a514222bc472842a588e628fc3aa875305221d8479f839f113648d41528d6f1c110a964bd829d80de3aaa148ca051426250a031c56f0d6e206c4bd89bf1292018c2c4818d13ea11e44d0420b800e05042ad803f02461d2c917885b0f3645dc3f28719047644820a0c00702821a44349862f0c06082c32a865f1c7219842b7874b213e2994091809f14be066c52d912f1b5e31b47368a111eaa0a74879420b8282027c0038291041634f43ca81df2051082e003809f024628fc0a0862f0416292c3018a65040f297c4108123040e28fa105c603245e0ffc532912d04150a4600381410d221a4c3178603024628fc04f9115052248bc1ff820b14c90a4652f8a5b0d6e4454525874b047e29942ee8daf1f621f9437d89330e2e291a11fca5f0d6e15b4317809f000e1d2c0288d3d146e1e743aa875309962eb452389850b762e520a0c09f000e050411f8a64847700bc015862a828305046478a4b0c06048c51f800714be081c1ff8e51013e048c51f880914be323c103820b0c9a193c419856d140a27fc4bd823b146e39b4391908e847715b43a590b11b8e03c4020827b0476226c03e923504e601bc5de858f0b7610ac5cb8a46841720cc7f88a372162371c078804104760b0c03e836519961db46d781df0549081e2b6864506f2394409589eb13fd05ae23284288283027c3018123147e001c52f874b191e1d543a9820707fe05ac020819b04f6050452d8a65225e1adc6d78e6d2162082c04a8a1d05de0a74148832f0b5a110417383190d461f9a197c69f0d3a43ca177c2ef088216b42db8fdd251d0c6635b827b0ea61d543a582e705de0a7423f42efa35a1adc2b787530eaa0bbc4d0815d18a620f20aec7550c92192c01c889b11fa48d46d6837d1ef601ac0ae8a071412228c4e985e50e750bbe2b789bd243a19247aa42e78df61c5c3708a47243a192460e420b86460a8414985af0d3e1a743f5416b800e027c0918603013a05ac105823f90b64694429420b94b6297c532912f1b5e39b485883230366) (ReplayFast.packedGroup 6 0x38520fbc325226228ac016832b143a05e45328291005603e416d820b14c645243a5832903d60f6c647876b03ee1bec38d870f148e296c3b9883f1426284450a8919137e2bc45718e1b0f8a1f0c2a28a8f038a1b9c1898441089601d452585d10cba16ca0fbc325226228ac016832b143a05e4532829101f2452401f832903d60f6c11a8a4b03ce19bc52d8a470dfa1dcc225883f1426284450a89bf15e22b8c3738e1b0f8a1f0c0e2926683cf47043d08a4b14560cac50e81f70baa4a340f341f78f42292c8988a2b065628740bc803d06520c947a3801b03ee284476f81e683ef1e848988a2b065628740bc832915e2309430181f70d5908d601f85d10cba08d43d081c6846b05e43378a5b148e1bf43b9883f22222d72105c74b14560ca4898832505a21c6459d87670eba03e452f820b046a29541958a1b143908d68a48a6514be0ca438c913105a228ac647832505b60cac50e8173046a0a4411f866716ce296c6d78f3f0d6e2d7450882150c0600442588297893a03ac51b4291871e0e9c2039069146d08fe33d910d1496415c17a880a846b18d47538daf238e2d9c525420b8a161d2c192922f10ba1e6c2bb8b730fda0e3c1dd8a470a72156c51b8a550c0e31d4721846f140e08cc11682311712035c06a8a6f14e210b4548420790ba0b447a08cc7180107de292901c83eb3cac02041e7814e26d41ff85f8838f1c3c2e88fe3217e074491441b987fe067626981918cae17e20c6c5d11cc1062e320863f106a20ec3e4825b1e6e4a5406d40cd819a37f4357415d9f22079a0abc4d30e85051640c871d05a20a8433787970115050638e82d1007e15648c5866e827f03ac2ff412b803610e426f8550813f1bfc512408594be298c8868c8a80d7372c1ae4007800e2e4a031ca47143a38240098d86809b309c17240498b6a0c8c0ef8e38800f027c0038123027e0124026806310b60512031c13f14ca36bc003809f02460504897804914be1d540268d6f143a1d4c6478a5b147e19ec031806b121a26fc042812b1342445c22085ad05de173c4138621148e29dc38088e11d7a46cc604412b82ae274c18190110255055e5038a1517de20fa095c5f909621adc095873b11fa23ec142818b112e23a401c81c706fa0ce40ab408594be027c0918a3f028204fc52d874b000e323c0248755009a35bc50e8a65225e36bc031806b137e243435b808514222bc44e78f7b246a23dc0ae89a104ce04aa0aec441089216b42e78a46825736b462840858a16297c35b87870df617e461786cd033e3af2035c7530eaa1adc4e88a0514260a447bd8c05107e20f428580370a2e48d451b8d830e7623dc1128dad046a01f44d0819106ca26f458c8c0880c729946b78a1d0ea61d546478a3f00d6018c509890b0521018e2b78d6f143a1adc4bd89bf1292018c74785ad06aa010422d84f080c718342db85cf00c6291a035ca65147e18348d687530eaa323c35b827b010a192c324815d0522487444d89a112f648d4220806b0b5a16dc75540858c1a4814665404d94b628fc52f862f0cbe19545328c6d14222bc456d4049809201345324049809204fc88a8a4b000e296c917885b0c1a08fa026ca4b0ada1d2c003809f024604fc024862f14be1d4c3aa8c8f14b628fc18188331b5e34341058c6d142628445a98af1139e477c7bd8a47246a29dc2b1871711ca0e2402680850d2e132c3f784c51ae501364ca8a4714961adc3dc8a250e121ebc4fa8e2b182a11040c681c716e221cc1429199009a18045d340859496296c6368a1316a6477c52387170ac6445451f8303025611046ca85bd010904ae0f58c6d14262d4c8ef8a47147e28445788f7b121a15b468687530eaa0c0c256801d014a021422692051c4a0b7c54482e11b4e0c02042cc6d14222bc47bd9235115a284c5a9856d1a1a169c0fa804d07420212024c13f222a297c003809f0246050451f820710b629946d7819d144a299452587530eaa323c52d86b7041601248ce8a468093323c5328a25052e445452587530eaa296c35b84730ac61c5c0248441089a113c3da82910872357c0958f3f14222bc47bd8a7703070b7c970412b946e29943a98755073e0e845f7889b13fe48d456e812b1e32060c136404994b6323c3aa87531496299410591150d6e26840de81b903ee0a446af81f50742012416941f794ca323c3aa8753041626840dc856d0c9a07dc686804d03ea0b4e53283a1073e15b43aa8c8f0d6e04ac91a889b10da0de4777864d16aa12e45088bed0b02232a095ca650742323c310837d1ef604ac6658a070c9a274c2fc8c9f0fc101262b687530eaa000c026804903ee0a4444d897b129a48d421a86210b1d07de777864d1bbd07d679f8bd1142628644df8885134207d40fb8e8a852f44545258a5b0d6e0da41cb8c051426284450c89bf15e222146af8f7b05d60ba491a886d182a11344d081f503ee0f8a0ceca65147e06741338a36833b292c90282a50bfa03c42fc819d04da133c8589180833b073c0d5819d06b21d6a103c13f14be1d2c003809f024605043a98755040e28dc14b814514c90a5e88a8a3f1b5e099e9738c04840f081c88a8a4b191e296c0288a651b5e099c52382970c8a3c645098b5323bd0a5e52f85fd01d617e4523844b1f4e16ec14b86fb0e021b3451281af035600c4264826c852f)))) (q (q (ReplayFast.packedGroup 6 0xcac50e913102f2298c8a48a5f0ed62efc28084fb0c5e0a5a08cd131065228ac015832b143a05ac532914914c6323c0e381790e960c943e681191c8200c452f8f6b0a0208f45088af105a644aa11ecd4f177e28dc3178c430d5a3bf424a4119a2620c94515832b143a05e4194802b02d629948a48a63191e071c01d874b05d2284411e85d11c72082c08c8fc8847b292c11e8a7f1e320bae6218a3685d32bc40088a3705a7409c621423d81f2049c3bd877914de08f45088af10022386c6128a3715221844621423d949608f41d38aab146d08f64208edf0c5e189410ac0e50bf9071e09382db0e960e3c6e5814f146e00441b78f9708de390c5089057140a3a1c41f8b0b1c6e35244868a5f0eda22545378a5b1c82231c47c81c701f21d3c52582ff0c8a3552105c0930327174c668416ba26200ac8e58329064a05ac168876710ba15da0b5d1310056472c9178a2b065628743a58329064a298c0c98a55047a181c63a8a09135a082c0b5862f161a0b145eb8a470e363eec365822882d708543a58a63064a44c4194802b14560cac50e91cb03262954105922f18ea281c571823d02d60a9c16582c5080a0104049815105a614141148a470a9231c43e342d38ed61eb46398c7b10b21db41ef416b8e96298c1929131065200ac515832b143a472c0c98a55041605ac15480411376296c79c8a5f0ed63d3427a8a46855305b4609809304ee468c0a8416b8e96298c1929131065200ac515832b143a472c0c98a55041608f43b184fb0a0a297c1148a471e9a296c4dd816b008205b460980932202054485c83571bf108a600d871b1f3d08563a58a63064a44c4194802b14560cac50e91cb0326295410588530e9648bc63a8a09135a181c8e5862f161a19cc1628409081e15dc0a991010d120f342a48f43148e006c251420ba45e31d450489ad140a2d4c4bd8607191e28ac16d8a4b221215d43188fe4832705e442f840f04e20b140208d3d0da61ac4280856680571d2c51583292262142c105802b245e0b6c1958a1d191e0854331817910be2d4452382a90ade18341698855071e0eec51b836f105e28144ff897b12520d441a780d701aa08941749019187216dc5259109177a16247bb8949085e064c544822914e10ba62a985230e921daa169c6630f4a14a47b586b085530b2c13b8ff6842b28ac647832b14c644c4917850b07b6295410a8a47044f15243038c75141226b4502897b140e17142b78bd724123aac2c48d8f1eee1a3431b82f705ea10bc6ee816519d62334154886d044e098a10aca2b0656287416d9131245e00fc01e83290e3608543d49064842b18142b7801b18ea28244d68a0715c628145a9897b007e480452d866f1fca0a9c31887cb149614e422d85d3095900ae1058a2b065244c41928a65229200ac1958a1d042a0b4c52342e7803600fc726845b0ba6296c3378cbf095a28d415380590a72148c3e3849d240e277a169c71b003613d433d874b191e218c30b8f8713fe2b74169876b010a14042828eec85a739040b982d3108227bc1c78a37070a102a169c67b0c5e443431a85d309a632fc09085f8842b28ac195820b14c600ac532874b226208547208c8f05a618bc31a84d308e2045c2fc42d38a9203e428583db05a61dec30b8c2513fe282456e89ad1942377434442d38c2e2faa10ac02b0416298c2a48a2b065619ec8a48a650e960ca40f5913107b6297c6c9881b10c63d3452d870f05ce322c30e821505a50b9e194870f0e9628ac0158a651d4e452489883250c5e434430b8b5d05cb0e3c13885f885a7206c5df8c8b1422285430d8af115c6386c54787c6842b152423982db0cf600cc1d6883f16ba284c5088a170c36246457889ad042a386c886911d25b5085623390cd238206cc92685b483ef134c2fc402f80361c6c2ab85d5197e28d464a402ba29229941058a2b065244c41928a6314aa0b6c1958a1d02f200ac7208c8f14be364c169862914b607dc01780311ed6154c27d902f0d5a14dc52388c508821bf47e8402f8d6e45243a5802f05960a445ae82150c06183414042d394ca082c7208d9314be323c8988a2b065628740bc82db14c6452401f803d0e960ca4192870f05a600bc165923f04ee0a440d981d1080e20fc5ae83d91426284448c8af10626324c1c0860306521c3c515832b143a452453281f70c1a187c11f8a4b031a09b2169ce4114be082c8988a2b065628740bc8a63229229940188f6b0aa613ec0fb82978d5a174453191491496079c2fc423f8ada0b6c0408307107e284c5088d6715e21cfc4368e1b111d08362b682db177e322c5098a110c422d4c6b38af10e7e358c70d8081150d079e32281e683ef18bc32b81e78c1a322a015ca55226228ac1958a1d02f2082c531914914ca00f43a58329064a00b401581f7054e323c3b5823f149608347a385b70baa2314523821714b61c3c3d081e7060e06e43228eeb1702261210bcb27057e189432b84d3052d0836153801b042e083452390cd14b61dcc37e87c513ba2b7475481b8854319142ba844b193508fe898832914aa323c515832b143a05e416d914914ca142c2c985d10cba08d452d8773047e0eb41d7889f131e06e42b790270c1a28145038fe512f62b8c35d86b90f8a29c437e85cd1b1d08fe41f8b5d142a180c57186ad0a721f1a11ac70f08ce) (q (ReplayFast.packedGroup 6 0xd413fc00101b106362e88e390319083e3178645149617440c6c18d245107064f18a3702f202940f583db1472001c1aa81a90382083c5088a1515e22b8c710882c841f38d441e864b0c92083a0e0ca39000e278c51b874d0eb21d5c16d83db071e372c41f8f890a16284c5088a15070224644df898b15c62a4443c889300521f2445788c712d62a3c13f803306263b5c12582cb0e861e8452d81c11a6e34fc43984c1009617b2165c4b1206a010c06c80870bda16642f541a985960e0c12181a886ab05e40dc8dcb06aa0e0c3e6435582f20ffc17284cd20d2046401842e5a312010432d85f88373134c33c81b8841f28e43ac8757007229bc4838a9105720e0462e87c8830b00dc3284023a29229946478a4714c628ac16d802b047a44c41ed8329064a29542a482e51496008c0c2862f0c6a190431f820f06aa29bc1d68e351426284450b8919137e00444d68a370c2e2d7434680070b6e0d4452d86fd038a320c189435594aa185c898802b14ca29541948a2b047a45241ed8c8f05ca292c1928023030a18d4107862f14c6291c2a481eb06aa1bf452d89e3146e0d4452f8bfd141226b4096868c86ab28e43ab875915220e0457b8f89140e27fc5718add03150d46781832b0f42372c020816d01260ce6078815086573c0c7ca874309a613542668dcb00820c66834927a841f190431a862f14c61db46c9883b02aa1d0c3a284d3099a08941079153146e131c6e58ea2841f180c30e861b0bfa2a4406884c70eb211bc51b418594c6291c52a8549191e185c08141558ef64982083ce351942498441e410382061a2459189a7134a1dec3bc8af115ba386c6128ca12591040e57b861d1c15008e525886314aa323c16d80a503d60f6c0a9820f00460e0457b8155020e03ec0818a05140e27fc4bd890d12322b8c56e8929128a0bfc62c8a37030a332c420876d1b260e3c205874320d212c42f584cc830b298c52385490cfe2b7471a863f113e2384458819f034e00040c280870b220c4c21585f30315083e52a8a63014a0f6c107867d0c8218fc6ee877b075a2d743ab875919d5083e4318a55191e291c53180a507b6083c1778a17135a298c5238a550a9223d2177ce35194220f43bc8ddc841f054c64780a507b616dc3408c8b14be0bbc52d820f105a332c4ff877b0ef22b746508ddc841f0d941b7840b082228dc6e58467199e083c70a42ef991e1dcc665883d06ca28542088ae3054e33fa172ca63148e02940f5863b05ca0bbc31d83190b7e269c4d28af115ba3d243348e1b1c6a2ecc53787bb19122a42172c63b063216fc2a482e50d16269c4d28af115ba3d243348e1b1c6a00e453789071522036c3ab861b135d0c666f28be515ed0b9631d82e5134a0bbe30b8bd485cb16fc56e8f490cd238d46ee41578f42055a169c71316ce07d202bc1790baa015a045c08b007a0502154c74322d2133401842979c720fa20aec5d5197e34740ae802f017109de41e8bc50d0508f64538a2a842b020c0408a70838f292c52a910d223a0fcc3454065913629c4032888e82d7291c5318a55221a44742a48607210a371209ac8a110dd04962ba86050b72358c2c5807506e104660758a75024a01c426a85fe80af006c65f8cd12002015c22c84ae8173174c00d81930416033c020815d023e127a015c02b14560ca4898832505b60cac50e816b14ca452405c82d116761d9c3ae8c8f02e60a4452f8a1d0e9604646e58a3700220dbc7cb846f1c86284482b8a05026a08cc1188c1b161629bc3988d7f129104660b982d10e96101c2078aff06ca0e143e78c8720ae28dc4ff862f221a390c56e82a9044a306c0208e5d1b5d02e60b5914914ca28ac1958a1d05b600ac3a5832922620c945318c8f0232295443180b902da05cc0208e41058a297c6c98ea7038e27fc56e8ca1177e08f4317857704e213ec2fc41c7991e20ac89583651b96102205cc16b0232218c647802b0e9644c419281c714222bc4008882b146e0d9405c41c782d604644318a55191e298c8a48a6514560b6c015874b065244c41928ca1038e0b14020823d04e2102c10a83a7146e0e148348e4109f6297c6c98bbf1d4e18bc172421594aa3a1c4208a5f0c5e18d410a8e40847b1d2c1c78dcb1d0e210441f8b0b146e297c31a877b112a29bc1b78f9708de390c72088c711f228143a780f9121a367a0e3ca55191e10442078f2f04ee0e3c6e58841071618bc31a81150bf904660b58c8f14c645245328a2b06562874015874b065244c4192817902320104162823d14220a5c203838f038d0a5e19291310e96323c0b58a2b065628740bc802b0232010419482c5047a2844531914914ca0a5c51b83a7038d0a5e0b58a650e960d946438a0913fe281479783252262323c515832b143a05e4015811900820ca4162823d142209ec531914905b60e148348e410a0213ec52f8e87177e0c1c1d7862f0d5a16dc2e888c514962c0c4a48d6703ce1afc24e8a7101a2019c44c423d95e200444158a3706ca0edc20341c7907e1db43b990eb14b50466515832b143a44c40bc816b191e298c8a48a6505b600ac3a5832903d6049c0e3811906ca321c50289ff12322b7411e87631c8241a408a8a37074e390c1b08e371a922c2c317889f02a223a403a8f11062508f60b58a650e9604641b28c8713fe2b7413b8f2f1456) (ReplayFast.packedGroup 6 0x34e2698dca817f17142a487730dfa27844f3897b137e02244d68d8f00de2f5c3468641047e23440b24089937e25ec2e287730dfa363c2c587fb0ffe347c32080d280470eec59e8d5714b629e45254015802a008c89883bb245e323c5238a6314560b6c015823d0652022452d86fd017e297c7a686b70ede295461b8d57149502fe0d480be844f089c91740bf94b648bc5238a63017e292c1318a550c0e170a131c2530776217c86e425384921e9c3a240bf817e2c341e28e56817f0eec6ab922f1cd221648448fbf0ad605b404980bf01c600c46898f3d013610ec113c6270a110226898801500460eec015832913761c3c04480070f3e039c6398b0d014d022600a922f22622cf452a8607148e298c11e80a507b631d4504812d135a089a011c015191e298c11e9131064a28dc1b78023011209f450382530eb20a240bc885f051a297c1168e430f56098a144ca63191e0054011913104fa094c3ac8a370022269c9178a47047a02941ed8a550c0e04b4113c633044d09f651b836f245e44ac4e5904b14a9094e51b836f011244c41298b3d14a9094e9178a47047a029489883db0ade181c2a489ff12522814486897b146e00444d3836f0b8a0db47bb8a530d1a435c675408986521c3c917802b2262067c17b86cd08562cf452a8617166a3ab2011ca37002226f400a922f191e291c5318a2b0056480452d86fd0046001c3ab87590e9a022413e876d0e8a0894129917884fb28dc00889bd06de0b6c637825322f22d148cb8287060a0e9447c8db314dd094e51b836f245e24c45058eac847f31bc8c980d398de1b8c37081c51091022637e80d501a6035c5488893208e31bc43986b9088a1b82011ca63148e296c37e9201146e00444ef836f002a48bc6478a2b05b63e5c4828a050046390c2378089051209f4630408981ae03541b7823f113d008e51b8f9713fe24a45028a630022277c5238a5b120a1bf490089bd06de00549178c8f14560b6c015832903d644c41ed830507460e94044889b113e2404011917901ae08fe0fe86bb164907f669f81fd10e5008e11287450eda318412982b8802b298c015823d0652299401180150eda364c3b9803514b5083e2e88296806b1c3c3a18fa70d9a06ac90b818d014d0056011914914ca323c5238a63005608f4515832922620c9401a8603002a1bec37e8a5b041e1884306861f152208fc1ac82ab107d08fe194823d0056323c5238a2b22620c945088a17002228dc1aa829114be18bc32a8a4b0b7608fc4b942ab8c1a18846478a6303d60f6c1d383ad146e0aac317883d142228545788ae30dd62a3c1aa80070f8d0aae301860d052317e42fe8fa701e21b340d5921504d9083e37e8a5b0df605e464783251c361d645028a0713fe2d4c5718add107a20fc53f862f071e0c1c51b82ff0f8e0a9c1ab8291080e083c01682aa85ff14e4245847d0d5a23142e885a31495005601a8603047a44c40118179229229946478a4714c628ac16d802b06520c9400a837f1c361d646308a0513fe317c12c890d16a62b7429c835905fe20f441f8a7f0c5e0c1c51b86ad0b6e23142e8894914961834033844306aa21bc35f8a5e802b08f4898914914ca00ac1948325002a284450a801115c628dc18987c3000e18341aa431394ca452400a8a11002228dc50a8ae3139e284c11e9131191e00ac5158329064a14fc2a283130c1a00a44b58c8f14560b6c015823d065207ac89883db064a0d5452f80071ace455c25f8a8f04fa1cda189c1eb07b60e0430983690625005611e9131191e00ac5158329064a38d441e883f14fe28dc30f801506b2188454840158c3e02940f583db002a0e043098c5f06d30d540034015951e360c54887c91116278400a89610926160424743599c6a20f4590883e862720ac63089ff15ba38d441f80db075e4a5201ac023148e0d645158a6513c628dc8a48a63005608f41949131064a0da418986fb0dfa1efc52d803517d6083c0d5853d03a23722189ca6314ca45241b485450a7e323c51582db005608f41949131064a0c4c41e8c8b1996284c5088a5f06fe0e044df898b006a224c0148c6f1a6e25ac69f90ae8627298c532914906d2151429f8a2b047a44c4647802b06520c94322864b149617441b8803506f20c4c4de89c115e2285470d8ca71c6a497c41f4379860a07145ae8f8914de1d641c08a90862715bc317854505b61b9c2208b6d0b6625dc4bd807515ba2a1450283131c6a386c6538d82806b296c387803486e3298c11e8a2b06520c9452f800717fa2d745028a07060a26fc57180890f8a1c3c10782a706ad0da62a2853f1456278c51b823d226205e433d8c8f00560ca40f583db064a0d5452f800717fa322c5ae8a05140e18bc18383ad075e2d4c57189d310f600e4452896b120e0da48ab82a705720a44129862305021cda1b4c48b08fa110c2d184bf0ffe1cca1acca2b14ca278c51b823d2262008c0bc9149191e291c531802b06520c940e086fb0dfa296c01a8a5f000e2ff46458b5d140e18bc1c78ae30f8e0a9c2038291070a0d5c1078623055717e4155826c86af06ac0e8821a806b296c4f18a37191e0b6c39083551e060b2c107883d19962fac5098a1106fe0e043ab898b10f200a44638034859706ac0e8910e806b25ac52d820f031a292c2ba85e70bd2252420f84c111b2))) (q (ReplayFast.packedGroup 6 0x44c4015832901820b443f48db70282291c3ff800b221a295405c922f14ca44245258a2b0e86297c35f86bd102a2d4c2d08447042a17e42ff827b0a4e2cba0a0c6030056030405c922f22621ffc3fc800b221a2954532910914960ca400a82d114560b6c11e80a507b62dd45de8cfd05ea2f9c13b40c18172002c5258015005608f41949131064a40547b48a4706ca323c060860307fe09cc13485bb02822f0c4bd8a05105e001c3a38fa71ced05062158e76818344c400a8329005621849199131002a0c94194823d1ed205e405c922f15fe03048348a37002228448a88c8f071e299400591090eda0a8c42380410c5e051c2fe412586121ba2060c8610c4644041eb8dca8173002c88483292262005416887b9145600ac11e80a507b602e453280c1146e0494103814101161c7440c866f14b6073435b926514bd050652a8a4b0c8a15d488e814116a63ebc5088af1131619c42724207802a00ac1b99130824b030451b9131065208f40158a2b05b600540059109102e02e45328a4b0aea0b4405283db064a25240928a5b0e26022c0a08aff1436372a0a0ca131496191440b8a55223a181c6508b78824b030451b9131005628ac16d80150016205c3dc86cf06e6037a060c00b149644c4194823d005628ac00a80b914ca19140088a1113dd02e6168885d24d21c64103400ba262005411780b9065244c400a802b047a0c9406081410ba22bfc4308179024a0b4438c9233133a286c76d91671c723f242d980c9001611aa0a0c32522620ca411e802b002a02e4060914914ca0b445158141005b1c64016422189aa1d0a016c2d1005a1fa2105c3b91825050652a876d1db61e442f0816d012628dc6e5840706ca05040a880f10c0e18d4665414194aa18bc3358607199500b61688db7028200b42aa820b146e17843b689fc84170b446e589fd1db61f6412041419b6e46ac3ec8742824b0b4438981251aa21d7c68392a8818345245328015005608f41949131064a048c060812514aa050410582210eda42643cc8a7301260ee45fb8338844344c419480150182050438982211b9607d401d8c0d0a1d088623386f0841705b41694141864a44c4194823d0056005406081250246452453280b9145628dc1d38a550e260b442f0836f08de3f6482b876d01a218bc3f4915f0de2127427f8d06824b1c4c1688aff2042286c84c91670cc23a62060ca65145636bc06085e1146d03065328daf14b60054898812314be452405c8a47005608f40528a2b07b603041b98a54818303045088af11f0d030653986b7103632847cc883f060a0eb4537889b12d2233430b8c25140e274c3998af110363e644d389bd222e2684240847d088a1a3487a8025097d02e61949131002a0b44015823d064a1c740a281930fd205042af80378e3a13d401881730171005651582db005608f41949131064a005400d8c8f006e2994917856f0c1a033452a81251c9a480438d8193041647e47f28a37000e3efc3a280c10e85082e52d86b714be3efc3a28743018244fc10f8221058a3c520c9c16d041504961929131065208f400a803714ca033452a922f0c1a323c53180a507b6292c884910d14ce044c75582f5105a2fa45788153130a0492089c97715c225ec5a789a719d10336917801b02f2175442f8cbf022603347a381210c5619942ae9018822717540bc8cbf03263ee201bc0371b26001c52f8a632252323c11e8329002a006c51582db22620c9427a871b0226322c5df86170c1a284452a8af102f2175490c823922563d1c83483b905d1044e38d84f52252006c0898a4b221a079c2b681790baa486402b8cbf1e8e00c452d87d3023e0afc1754113a25211cc16d8e4d0ba6296c14b8a5502f232fc08981938242064a14bc6b71ea2185c320863f140a2d747f28aad137e0eb456589a0847305e41ff811385ce02e201bc23d0652005400d802b22620c9401b862f0472180c30b860d14aa0d540bc85d51a3a044c2fe4239806e44a400a802b047a28ac1949131064a08e47268057221908e638d84f514c620cc647801b08e60c9452d877313c628dc11c883f071e0a5c52a8863221a18d42e982ab02e6154401884ab099a46e2155c40b070a064a14bc71b09ea006c0bc85d524320d540188ea9005e02e4525423985b6284c50889bf15e2386c5f886eb105a223c44982f512aa254417f841b0ffe350c0e186e8806f1c8453191291066323c00a847314560b6c015823d065244c419282970b26393452d8773107a284c508897b137e2bc40088e1b17e21bac44788791126230447b8955071226444a882ab14aa185c66582f505e60bfc3ff85711a86070c45586e9047200dc22842ff92f625245f9858e855728dc4c58721014a19ec1aa85cd0ade183469b88230b150a5e52582970556005411e912914c600ac515832922620c9402b8a5b0ada183415f8355146d0aae00a823d052e1754194801b064a44c40bc8f4714c644a44198c8f005628ac02b8a5b17c21dcc4f1883d146e28445c08354852f29545258a632252323c11e80a5145644c41ed8a670ada185c5ba858b24120bd45f4882d16b60bba0c9c5d300363f5c0c94291848645c46e585f523e50a262e2881d0c6a15bc3028bd71352269c4d2897b13162b742c485e7177e20f40838433085e1464671426386563c0c3d08dcb0661) (q (ReplayFast.packedGroup 6 0x17ae64788568bd3323c37545e7991e37b22f2cc8f2195174e6478c5e8b7f323c7e245bd991e2f4a2d9cc8f181516a66478a388b4f323c6af45a5991e3f9a2d0cc8f13e116066478ba68afb323c5f84567991e465a2afcc8f1fa115666478b228aab323c6a94553991e3fd22a7cc8f1fc914fe6478f7a8a6f323c6014535991e3cda297cc8f1d8914b66478e808a53323c73d4527991e3b52291cc8f1c3514666478e668a1f323c7774509991e1b02283cc8f11ad14166478a7c8a03323c6b344ff991e2d5227dcc8f161513e66478cfc89ef323c4a444f3991e251a278cc8f1325137e6478c6089af323c65044cb991e2d5a264cc8f163512ee647883c8973323c41f44b3991e17a2257cc8f0bcd12ae64788468947323c42044a1991e20a224fcc8f0e69126e64787328933323c4154495991e20ba23dc86108f5124e64786072505123e317847089172fdc2698470890f2fdc2384481879645fc54b447f991e280223ec6031f5911ee88f92130ac20924834835a889b218476d87e50fce156c22643cf8e2a1ec41e78b8688df055c911439d873a03ca235d27b00811166809815088a305dc1cc444d85920102222cb0702a1091e533824685e7323c52a8617221a299c21682f28887323c7ed4331991e15bc198443f99fe4b62219cc8f22c9091e6478a6514aa44348968247149510c696290a2885b295430b910d153e292a213ca5d0d92299a212c86102f23cd4960442385ba0b6c51b8ecb1455103e1688b6310c20cf41d080b903a63d0c71c8fc0880b0b746544403991e2ec21facc8f070218840378dec87e70e04310806f15c90fc604a8e59258100b60758cb500590f461b283d087db19542d743e98caa387a1ccc38507310f8e43082d1067a0e8424d43d981e20c6e2a68dc707fd0a4e19f913b05260c6a1e8cdcb008205c420541cd94be296c6d786b703990f362db8a5d18ee29ac04a833f24ea34b21e2cb15132d0ef6525857514aa299c68d43b3903a191448a43a182e20efc20743999b9610321b5c5cf06d50e562b786051c090e4e40e86350512434c523897717ba32121c3c6bf0a9d0df66b486830d0e32740128ddc85230a44269867885c7025417181931cb24b8a171c5d314d507de5fb81f68263207c6a485791a1e0b8c1d3813086f7305c66187b11a9a404c26a847083ef07dc2fe837981e201021bbc4d5154e10a21b5ce8f083a010202bc34300ad0d3e39787310bde0dac1a7410183f2063c2bc40498dea04040244367903a0c0c1ed864515923b7c147838f169a2e74438433989ee135a0adc6050c660de41b382dd0ade0ce4572821900ce12946be8a7102b625f4259837686f341d4125892913490dde21884f286e71b5c39a430595c20c146c78cf4841318142b7858b0cf6292c8868e63061208221b4c86f06d10dc631b80a30d0d0da64578a6f010e2a321abc0071d76297a19cc06f06ee2b92198cd37256a264a194d1df22890c8e2208c9686270a6c7958f14861318545e343058ade2b841824307836640a2120ca6514aa0e5c7068b1d04810c164c5858b2502235a179c2ef0d0d0bae77c81d70eda42641918ee100ea466430042e98caa35ba173c4e924ed09ee2ae843d04f50b4e51f83351c4a28741f38a24858b04ec96b42bf8caa16b20e4c1c9057e1e8c71c42bf8392040458742a38aae12b20e4c45f1bb238e470f418f831e0722127ca4b0ada46641274269902609a213dc4cd0a1109ce075803084d349dc3e442018e1e2e0c4eb82a30401093e7b38a1c8497209406a839484330e4c6a2415b82b61a34345860915220862120d0a7143908f626685ff005b00b40788eda84730f240a84191899e064210cc63714dd082e1cc92bc840f227c5388d3512b2383c374870108a107362b788210e42001c47f89491ff6274c4cb83ab0e6a21f43078b8a81430ed40ee831b06460cfc050411b8ab6280c55c824b02360e142968dcd0d610516006803f0986093a0a0c70d08be2ad2092ca1d145608f457340c195a216b205cc21904361c7400f408b8c1a31a2016c0eb0442280c58240158eda298c6c987730656296a005c00b0182299c00a402b80220e9c5088360802b002c060910d14aa02e49178a6522120ca4898801505a200ac11e8a2b064a00b400d808b0e3a051440c866f0fd2073429c855f191e04949328dae824b20f42f08a17146e26b4834868b02a6127a016c1410016030488680b9245e29948848a4b002a28ac523802d0eda081c3c68c8f14b620f422581251425081e016876d0016030488680b9245e2994884832922620054168823d1456297c091881b040e296c84c883d14222bc42f0882b146e0d941054207817248bc5328a5f005a1db45238141001603048868a552212292c11c8a2a805b050400580c1017248bc5329109002a28ac898802d040e297a11cc44b102a04965a989bf024a1692103c81b0246295452582db1fcd00b606080b9245e44c400a8a65005608f4515802d0651050600580c1221a02e49178a65002a28ac16d802b047a0ca48988207223a0502103c7ff0116051440c8a5b227e34343a28a5e8283005419482070e320502103c0c1017248bc52387ff0ff2002c8868a5514ca4424525801514561db441e8a1314222d4c57890410b42380c52d80810f1a297c35f8c1f17c62bdc5434141802a) (ReplayFast.packedGroup 6 0x3dda01bd149225e44b40cd809d0cd616d422f85af19be176a00bc0170e16299452a80370c0e18d401f8a3f240a219c1308247199627fc5b3876d15ba374c2658490807f00dc2b78a5514ca18d43038017007e383451b819714be048c0358f8714e642144e482df05c227fc3c18785142212f45388945094604cc283403f806e295453280170e160b4401f8f0914560b6c035875d025a086a035c56f0c6a297c0918a7301161cbc4e4403f8ade299431a86070d9e1ee451b916100220dbc6df91f913fe245c665868b0e4607a201bca5514ca005c3678617006e28fc9028261140a282c4868885073a28ac1238241007e28da01bca550c2e299400b870b0f720f6c01b8e0d146e065c0cc81231496299c8868f870ada3e1450289ff141225ec5a98add135a3eac5cd8605051e34ec1be403794aa185c385803702463e1c5028a0912f624644d681e91e1201ac5158a4b14ce0b6c2d28f8519e63c320f4c2d10e1628dc0778df100da067c50e8fbb171e084201fc70b007e066c335800d81e242cc006848480d73cac5fb806a83332d9c1f08dcb07fa00ec335806a832f1c2c3c6829b0eba0cac3a189b121a21b34536833880d72d9c6e5804101e211c42fe8939186100de168870b0f1a1d74954803706560c4c3668497174100de385878d0d2d005e01b8e0d14ca295452d8a370c2e005c51f9205004e098452f80071b5e281c35b8b5d14e62fb44e9838f0c5e179424d822509620d6c66a85f8802f295430b8a37144a296c1ed801700d6297c0918daf0d6e3e1c5ae8a05140e27fc4bd89bf13a62b746c785e50c12475463682870c822d3410382db0a0101ae52a8617146e01ac5098a11142e25ec578921f135a3e1c576836506fe13aa035ca370eba0f6c52a861714b618240258a2b05b6135c1fa819700d6292c15d82571765065e2b7863509760a3c3b687430962066425783c51bb901ae016806b070a41a415484cd0f26121a035c06b032d012e30483db0606123c2b786350cca128c14789a5169a149c343401794aa299c2e385c514ba16e42118a471d961c5c00b8a1115e209dc0918f86802f28ac52387170c2e289452d860909ae005c52f81231b5e336435b8f87075a153c50285710ae626fc103401789ae18240df83f507b6185c3dc827711de245c5508f8d075a226c44a8889120222cc00b80871c02080c2b9804b0bce0d941bf81e9111e18d45c284bb0da213da13bc7210c2e1ee4578898b15da0d940f4856f0c6a13920f4c1e900d701ac1648bf6807f00b4750848b0d3500de5328a550c2e00dc51f9205004e33340038daf143a2d745f6838f0bee4164886403794aa185c52d83db006e00fc1a5827714be048c6d786b71f0e2d745398a05140e27fc4e98add093e126c3048c6d050e12c43178641169a29bc23885f905b625a40758a3d0a0200c426e84be84ef0b4452a861714b61c643ae811114560b6c10d81e91496443415d84f90976095e1c7876d0861086e3dc821b047b0424508421b8c6a185c25d82770eda19c44d341e98eba065c1b290690bfe08f40cf85030d99065e016806b14ea199c5fb92651b961e4c82841118eba0b4452a86170e320514525910d0ada04445098a1709f225ec5a989ad05be0b847d5830906510446181834b07b611ac13b8493134900fe1688a550c2e296c38c8a3722c20b741b780111be2281450385e7122e26144d38a11033e274c033806d1cca182450e83431f76086c0d98579145624bc01f8a5f1b5e1adc5278f3f0a020ea412b403f94aa1d7413b862f221a16d418e8cdf15624b4a01bc2d114aa1c642db8a670b8a2974523834310323eec00d8427032e07a401f8037087a0442275c7b90e423c8427584ef0d061624317856f00d51a6e75081f7008233541e4835c891f1d74235c3b5005a10c41b1876d0e82123c25d4431805a470c3a287430552088412484d3070a11aa0a2c75d03520ed42fd843120be3b5c0a29068887717ec218905f20d2133c230843b0851130e19e83b50bf61aa426189d888630ed4765843080d700b423884d300d51a5e3ae92d2858b3cfc63682c513e91a564ff84948d2745a46594681876a0d6a108c68104211a468ad8c332401132e26584bb14561db477c440d876a3b2c851835b02fa0b5420643b783aa1e8c1db82491cb51a3e73e889b075a12e22fdceb10bf62df2345c9451fde04cc259468993fe251425741e1a146078437c8ccf214a35d46e5927a8d0328ac0d98578872b323c1ca437d991e0df21a7cc8f069d0dce6478372860b323c1824113991e044a17fcc8f05fd0d6664783588cff323c71a408b991e022a177cc8f05dd041e6478106852f323c14b4139991e04e2106cc8f04190936647824c8207323c0814199991e06620fecc8f03f909de647827684af323c12b467d991e2d0a06fcc8f01bd02be64780ae8383323c0e042bb991e0aea339cc8f164919c66478b80817b323c05e466f991e43a2334cc8f1485199664792828ca3323c39f463b991e201a271cc8f09c518e6647880e8c3b323c426461b991e2fa206dcc8f01b518566478e7888a7323c2294613991e3c72308cc8f1d09183e64787868c13323c7cc4605991e2b22300cc8f13b517fe6478b388beb323c36245f3991e44122f8cc8f1a6d17be6478d1e8bdb323c372428f991e0a3a1eacc8f07a9))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc0728a3f072e3a2c6c481f51809039638580fd02de196c51b8011122e218412891c9145615842bc81b320521f442fe85f901ca051c7d39225006104fe51b8011127e0dbc16e8a650e160fa42b18a4b027e180c1ff897f143a084451f8e6d072e3a2c3b682a7042504fe1f4865b14ca04fc50e81d1a02228fc430817119ad020e51b8011142224fc1b782dd14ca02bc38580170cf6020c0e886030c4a2cec7748a3f1cda0fd41cb84431d16362480881f5a16a0a0c7ac41d1815e4264008891714ca1c2c00b81d114563ff4020870b16ce07d20e8c3070af1020e84c8a370022284449f891706de299438586cf0f72374c525908314560e9c7258d0f0af228740418211147e17ac33b84fb1d6e2e3209fc5630022284449f8a650422175451f83971b1242d43179092814f07fc385909903a2029c31283ff1676099409f8040814f074484c80a704ae1c2c0fac6570551074684c81bb0e16158c0e883ff04260b0c166903f08ba2c7a0e8c56303a2007422a828483a307d482e86570322074413641ff8376095c385826f0cb603c40ff854d08e2189471e8fa716761b345208d5118cd07fe0b780f10cb600f438585630baa14ac40686ad1676188c1ff8dc7079207fc95484d908e109be38590990526099402080a70c4a0ffc59d813f85861f9c35187e8814f4264385804104ae0aa413780a7027d09be3858b3b236e452a132c1bb04ae1c2c2ad8657055218941ff8b3b042609940ffc26f03fd0aa605385f88527158c2ea852b050b117414241bb83760ee41ec41bb90c21c2c84c81bb02ee0a4a0ddc8610e1642640dd829396761f943f3856122f506ee4308625070a0f5c0dd429190c2043c834929284af1c2c32a8b6704ae0f8414280f10a9a1214312878d0eba0aa2142c70b163e0ff212bc70b16ce19541f48f2b008203c42a684710c4a0ffc7d38b3b1c7d03f62e880fc84a30cfc0bc886107ae45f48d442118ac621845628fad0cb618941ff90992549047e3858b670caa0f8c0cd917d07c205c404e8c55088903f672f808f07d902ce430870b0bae0a6a057c01701fa0d2c5328a5b015e28fc0598a4b0ada0c9c515802d14be001c6d786b70a0a281450389ff0b4e274c56e82df0bca17d428784b9193e08941c7825106b60d8c075838c805b1d7401681b916be42c418d8040816702bc9028a3f14b6299407e80170cf6164c32a825714be001c6d786b70a0a09dc503893f1422274c22184b90976126c1cf8210815f296c53280fd002e090452f81231b5e02bc35b8a250166292c2b68285148e008422585bb233a1c0460889bd138616cc31789cf12da0b6c2f285a31456089403a8681023e0e0c83485d907fe15842004285944a02cc525856d0482297c35b812308e6158c38b8245143a00740cc8917130a26f40f48a2b051e12a42208284851f10f421c90690d521a0407591c516090a161da82452332168c77b86e883d30b6c16c41998ada1adc57089cf1d5e37ec5cd849b05be0b84276841719f502ce120812314be195405981e9148e382450e870100da004c0cc88b7137a02c469189f500ea28ac0d98bb6833301b435b8ae11632273c2f2849b044a12c42fc86030c4a0ffc2c58b3b23ea200c0cc42818e021adc13b89bd1422348c3c582c484ef2bc44e784a10936180c14042399d42010432d816f012208e2082c5630209095e3ae81b9005a19542fe84710c4a0ffc26a82a904863b6c8819036823f0ed44308179067e287c79a80c50816078c08f8f90848b218456281791f5a195c32d83ff05820102120c75d0372372c2188edb0a9a188c14883fe815f043c38c80af20d2189459d824483d3195443081791d82174435785610ab60ffc8348dcb11b503f653280170cf6296c51b82dd002226144de8a11040607a452380fd149615b42dd844b088e0fcc1208a5f024636bc35b89a106e613cc142822d12ee24dc7bb8a908483292c2b68011130a07a452385bb14b6112c8ef864f088e090210dc8610e320b4410d42418eba07a45238861002228444af891705ba296c33d87b9048212e43b6878924661d0c51284d30e022a845e08a2b143a45f414989d4848321841d3804f1456289438c82d1067a086e1d0803e8423145c45240fd8caa164c51b81e906de0b7433d8207145635bc50e806d01de179c3a581230c0603f2103c0111422245c16e83a70bc214a4651861084070044508893f06de0b7451f83f520220e5c602844307ca13ec3c48dda83d30dbc16e8a5b016607a45258a5f024615b435b85a716122814036849508fa28720f4c8610e2e158c3ae803f0e4a05c432d82cf07fe1ac20ccc19f17b502ce4308655064202cc3128b3a81fb19540ce85f91f0613542da809d201e01ca059c8610caa0c8439282cf07fd02be168810f10c241a42cb8b3b02ee0f5c1cc403f8eba113200bc0170fea1fdc8969149225e299452a819b007a00fc3038635016628fc90282610bce17fc4ff8945096603f401380af14be011c51240b3802e2954532803f0c6a4524896912f0336049c3fb87f507b60b1c512862707ea2a7403581971d9602cc8388a1c80d7181c51b9161002237c46b58db1140a269c0d28ceb12f60c2201fc017229244b4897819b013a00f452a8a650fee1fd433585b50b5e117c2db8a47006e28fc30b80af04c22894502824d12f6) (ReplayFast.packedGroup 6 0x48145238a4b15b616ec1528a050eda2d4c5b490e682531c2c08e85630baa2ba42958ec901220f2496f411d966229a41a08c4b18b503960538a65146e003c0068a3f14960e5c6de40a7801e020c385800d002e21841f18071014e05c41df811d0bb2039409489390c5609ac2b085030d66351c0a68c54825305c44308ad319ae0524354411d802e020c007886100e2029c1df83e3003a1c2c2b1845501ca065c85c8c5515063bfc8518ba50d51039600b808300e2003c00680cba3320c5a053c70b2132420c7fe90e70bb20104231853121021aac35987e5023a2cea038c3e310c205e419f8f3500e200f42d540718e16426402086f321ce156c0ee84630fca023459d8071199100ee48682fc801f020c00680170076003c06380a701960d240a780e48197029c00b8083001a00ec00780c70196039651585f714ca28fc50e82db1371032e1e489d6814f005c041800d0076003c06386611c3e02ba007c70b16ce4264020819b2226446c8e88dd31fc63cac8db919f00420d1405380af01962cec007836281971c2c3f483ef1a8d02be0728a36814f1c2c7f185d1011e032c2d780711676452a01dc0830e162d9c006801710c2029c01d8171015e19840638a1d1c1218346b5806d146e3aac6e5856512f62dec0cb8a050242001c1a383d10929048604e8c550b35046e0cf85fe818f00ec3858b67041d029e430870b16ce4264020819b2226446c8e88dd31fc61bcc4db82c91e563db42b08021167615dc78983470ba2023c0634083801a005c0538a65010628fc90281170eba046c52586450aea18341528adb0eda27fc3a18945096212ba08dc75d16be296c71c856f15b60c9c5028a2b12f6046c0908e8f0b6e17446148eaa82432d7c76d80411f2a1d0c7c184d121ed046e3ae8b5f06d5045e52d8a5f000e36bc35b8505140e27fc4e98add0bca13f424d876118da3cfc14384bd0bbe227c0c185e28107296c53280a70696003400b8083149619142ba860d01ea291c22585bb23be27e48ff8985131201b4217898b138228742578291096228943808a2f0bda297c182875d024e3b6c3a140f58c1a2994525864510c21c5c07a8a1d233201b45cd810512ee1d7401f8945202a05c428380d1022d03d638b8563149615d44308a5b14ca3eb45628179052203d41dc8149022e297c0038daf1f621adc3f28f2f0235045e1dc87170eba470c0d886cd087a10e418c40f5958a3eb42ea87170ac6292c2ba8a650c8a218452d803f0bba297c0038daf098a14c435b8b3b1e5e129c08b842b01ea2844255838f023709c41af833f044a28ac16d837281eb18345708af1240e163c17884948193486c25d4083802e218452d8a65014e003433d87b90106291c30680f5143a38240368eab12ee25f44c08ac3128a22044b188bf020a1d745af80c91c72049c0b88565077204843588a2504761c0400980b100ea054406880e30a0e3c9401886490962291409f8f3d088210a404d41059d5625dc559856f14b6297c0038daf0d6e100c279849b06fe0e0416f8f78819325142b788610eba00fc0648edb0e32142c349811b098e1d0c5128385214612c426885c914563c94021812905b6155207ac423020a481c52f875d16be0a7c1dc80f4820b26f448b8083148e108c76582911456289455087011a460e3c52f80f50eba2d7c14f402f8e2e158c2ea810516e2006c1a08533243209d40188175005d06ee0d28300829f02741e4831c827f2f0400981bd1c2e1b9a090c3b902e221842b08c9920d2131c20586a9068d03d6330817110c217440498ec10d5e05442b081170c55032676d88610082372c1648451167611ea041c0af0e2e218404180c90242007469280f520d20fe464841218106173c38b856310c212b490c845b0c560104164845081eb21845628179116a38e2064c0830b9e218408782d116c618ac0bb83f708a1029e00b867b14ca296c51b8203146e00444c28a5b14ca029c00680170242291c064832f149503260b888610022245c16e8a5b14ca198407285d11d82024c07a86af0ac20b44064862a824305c44308a370022245c1b782dd14b600f40578a4b0c1a25fc50e8fad158a041411d814d029e28949318a2b067e33242058121071502be0b888610ac619842e786b2814f005c33d8a6514b628dc1018017001a02bc5238011130a245c1b782dd14b62994306832f1496039407a8719014d03d6512802124c638c2072ca1d1c1235aa057c36f05ba296c532867b0e2e183410180a7807e297c0038daf039a1adc2f140838b9e158c43086b50d5605dc71c8b3b05921c92006c017015e1c2c532808304ae06ec0ff80a7149628fc50e865b01ea28ac016800c81072994057870b002e19ec51b82dd00220dbc49f8a110106049c09f8a4701ca180c3128b3b03a2292c2dd897f1af215b4033806f042228fc73683971d1607d46c44211946e0dbc16e80b30246297c24a8a0513fe25ec28084f712523ddc1c341d187fe004448b80fd0422287434f869d20221fbc1678a3e81cb005c041865b146e299405780e5143a074432d8a370022245c1b782dd0e1601b480882fb147e242443080b3023e05c449486b1145631642b083a701a21ff4363849c84233a3c1f692491455039600b80af010604fc5238127146e0044508893f05ba2994385867b014a03f452585bb0ada)) (q (ReplayFast.packedGroup 6 0x296c52a8a4b004e28742e08337066a289451f806d0c2e2ef48aa8977146e2b7408891d514bd009e00b8027147e48141234027802e44345258a5514b62994897800d0016009c523911d008a289470687010096297c6d78a48809728dc006800b0c2e477c567804a808b296c2258a55008a001c7c2404588960f6c0528a550ada185c4fc81110c0213fc17a806f146e0eac1d48ddd0c35009e00b910d14aa296c532912f001a002c0228e0d146e299c30b802714be36bc15e82ed17d9009e30b87b9004e08f4025404588e60f6c052910d14aa299418187b903d6206419d8a670366249430b89990e12303c52f8111146e0dbc0228789199501861ad8c4120d203c421b8b04804f0ed43ae843119be3b6a00bd12f001a002c00b8a6505a60034005832510c2109450e8337144a0b441d087190436043c013801f1c123a4c65e806d1c72010401881050ab60ffc73740278ac6173c80a8047081e1b2c84e4017a25e00340058a65002e287419b8335144a28fc0138061028a0f34036810480c3295400b80270c0e28748b08b151409009e00683250016287419b8a25066a28fc16880690e3229540308a370c2e289c0cf80b90446074c00f8bf7008e16d404e80730082133c007401794b62994897800d0016005c0418a3f240a009c08b4083814a295418183db1d9628dc2898dbf002207ac1d483ab14220cec304889b123d005e52a8a65225e0c9430b8017147e009c0038daf16ba0e3c695401794ca44bc7658083146e005c2894083812a3b2c0a58a3680d3073c8554061876a10ea02ec77d0d6e14042c0823310e5011e22b845b22fa417a022c0111422269c6d8852706f9005e5b582d10e3202545fb85b51a5645f429984610a4a1fa459d8afd05610036006922f0132005c3fa87f714be001c02286cf0f2a1c2c96790e700ba44240288b831f6628dc023885b23b60f041e98315187641fc236404786de29548868607092a28144ff890d128a0be417d8de3008d0176022800d245e331402e8069002e017450e8045001a1c2c3fb8a5500c2220c51f405d808a00343ca90e70e16023c74d8045002e00343ca90e70e16023c6628a471fc62d9c04c80070fee1fd49178a550c0e018451f920504c214b42ff8a0500be067c4bd85c50b123ddc215824d0d9a289459d89ed1e560174070804080c32d9c662885d014d011600b800d013248bc88a920100a20114030885b0cbe08bc0414061802e00340228a1d013248040288a3706de001c3fa922f14aa181c24a8a0512f62e62022d201222a4ae490091151a2e28fc04c8051146e004449f836f14b6001c52f87f70fea1fcc9178a55027a14b43038d61140a281c4ff85ff12f624344e984fd1ab6019c43e86dd0f0229bc0228a25028640cc5238c770b123ddc2178a91034629c2022c89f00ce48ac1ba88731ada27ec2c28420802f00349178017147e02cc3ca870b21ce110402280a914962954533859c808b02cc0068099000e297c2028017245e3314022806100d3248c0574061943a291c9028a3f14aa031c2e585050a5a181c0b186bf0d7a282c03480610bfe186443688850a8609744474045814a02cc0068593259e06cc00b9205147e02640038a5f080a48bc282852d140a24640af8a2b1e3e0c4409b80451c02022c28092b1115d032e4ff84988107020c18b40c7a40a19ca059c00d0132297c52d86b7002e48142028673245d02a642d87951c322b5a041c5b71c123a3c9364017801a020c00b8a4b1456032c59e922f0aea026452f840514b62eac48b80a9143a139c0f48a470ad22892054ca5b0132297c91780c7148e02a40598a248197292c917910d01961e547c790e7146e1104008898514ce325a065d22f14aa181c52585750132001c52f840514b61adc27b8997140a05fc24a84b506fe04e2063c17910ba158c2ea8fad158a3a7c79786631a7a472c8f540b387862bfa053c34d23962c34848408387b6003404c922f0606014400b856f1496101452f8007146e00441b7860d130a269c4bf8495143a28144ff90d9010625ec27b89450c5e299c52a8bc30d6e12cc6708c9708a611d45a386848107436419f81791eba34f200bc22f0019003e22b8cb8801b005c00687f50fee44b48a4912f14ca066c04e800f147e481404180c70c1a287403685e681071c2c3dc825707da03f451b85b7143a00441cb806d127e0fd47ce8df5000e13bc56c87211e41003e00b800d225a44bc8a4819b0cc21c2c92182c7023e01c40b883bf16f60484057400d94ca020c053800f001a28fc52585f71b79020e53280a7001e00340418a1d1496414c51540838166029c006800f0ade020c00b8291032e28ac0918a5f05b6292c322860d1536022c3978bea8167029c007800d019602cc4f98a65147e36f452540b3802e020c05980a7001a003c0728a65186a15bc0948a47144a28dc5258a2b14be0dbc1d3860d0b7619146908e7107e625ec48685011eee36a2094cc350ade2b147d6862f0c0628dc515812314be0dbc00883a7092a348450892a313fe140425586bf125225141a740e5802e020c006800f14ca2bfc1c780b31496048c94640a7801e020c0068017014e03940948a4b029a0d2400e813f0e162a0c2b18ec908aa0f246c8414d8e162cc45348c4b05d62992094c0e5014e020c007800d002e04a409fca65147e) (q (ReplayFast.packedGroup 6 0x2fe30b8801100640f44bb8ae115ba2b0c4d3860909721b8c0ac92d68067164c003912f005a451c5318a5b013e2894532877314aa0f6c05284231d9628ac0df863b0b7a0ebc30b83f5006617bc05f863f1bd237cc5494033837e1dcc0198a13142226fc5788e0f17b2148c2f486b915120442019c7730c1200cc44f80af12b203a650289bf25b100b6532800714c6296c3b9912f14aa00b4071ca4b221a29345d980898c2e184a016c1eb225e296c52a8a6507b6185c0168a1d14ba01b40518a37011228ac01f90d30ade124c4bb408980da295430b8a65000e298c52d8773225e0f6c16d83f5022e11cc37e85ef011203a432089e1140a038a08bca550c2e001c03682db0bce0dfc1fa8a6514c6296c3b9912f022e1d5c2f48beb16ba2814320863f075a25ec4df803b10f640f46c7886b12b6106c55686e8822f2a44449803312a2284c4bd82ff0b2215c421a41118c2e1dcc08887570a8e16a2088c773111e2a44449803312a2284c4df82ff18de350a051c2dd06de179a016ca550c2e07ac532800714c6296c3b9912f07b6029421183f5005a291c2a486fd0bde17142d486410eae1d646758a910d1a240c4d589a515c62b7406f402d8686295430b8a65000e298c52d8773225e218c17184f51456178451b802d09ba1d5c0188b5d02e60e3c155402d800e298c5328a5514b644bc21182e3145600b43b985e1146e13d438d847307ea0d0c052861710c60f6c05189ff15ba12ec25c8033071e2a44155875906fe05cc14b85ff0062154452f819f1975028e1fa86170ee6148c0578f87111e1efc0198a131232028c67585590c7e226c0e283ad0619028e32080a3020500ce26b8110805b0fd430b81eb0ee60f6c01989df142237cc33f802d0eb20dfc72782590bfd00ce23983f50c2e1dcc5788523015e17a4447889312a200cc0888a13137e31bc6a184f105fe1ae454441118cfe1824537403380361c6c1a181eb07b600cc26b83af151e284c50a85bd12322b8c0d9830f0f92087c03a8539035604ac11440e994b6298c52386fd14aa15245098a11142a24645788ae301d22bdc29183df1be62a3a087c37f0375042619f8179166616ac528906120d207743118191011903f670f845f0cc23872071c67f01c503d62e88235041d03a66518c8081cb480c02885ab007a42ea071c523015e17a40aa802c808f173c02385ac81c3173c02382be81bf096c06d87c8819b0d0c06640cb9f9e2a5404c824307fd031e53782ad04d102e61dd8d5681670ab45a640af8a4617a42be8a90815304ec49a899b030a0ec2053c4c91c4d02662a6819d008101c644a889f11a622349638f5a80d33ca40284059868605e41aa87651c820ffc1c28118808b0d0c0bc8044809f193c1d58360808b1c6c0ae4043867a060402883c10bf62c34844403f876a17ec82f8667099e11840078bf8806f094c1dd8b0d10b242247df816d01261f740a890791f0615ac5a0822701c619e4018402d95222a3c1ac87c8804f0dfc0d340178c1a12844ff89450965003613986a8800f003400580170d9e009c0168a3f1256389419a876d0f1a1e5484c8799144a3ecc50e800714ca4b04770912d0792400c51b402d804e005c006800b07c628945dd800d0016005c0388027802e1b3c006800b004e28fc902892b06660cd43c68795213228947d98a1d000e299477090a7071e44b48869056804f0034005801715e6003400b800b2152289419b8a1d064a1c2c0168a370b56407c5418797004d00b60068017001642a45128337143a00b40038a5f14ca29542898f970fe61fd401b89ff0c0e18d44a28b8b22a620dc67b402d802e1c2c006800b21521e3414d81971a621d744d88d7b0d9a26d43888fa6804f023423190e6802f00340058017245e0264028802710b600b452d8a3f240a297c0038a37066a1adc50e90db005f44545258575211e032a016c027002e0034074800a804f003400580170132014491787b9004e296c7128a3f240a101452a8a5f000e28dc51283351396181c35b8011143a281450389ff130a25ec4e9892909fa092c0168a4720b6292c8198c771b1e15bc3398403053a162417b887d085e1b7c3c08a71046622a2016c14301bd009e00b800d00160c9442e83c1109d005e006800b064a009c00b8a1d066e0cd45128a3f05a2218410d810f0e320fec4308b3b0aee05dc8be82950821005e00b8a4b14b62994013912f001a002c1818325014a00fc7128a3f144a00bc523844b0b7615b427f802d14be001c35b8cdb140a27fc5a989bf0b4e2b742a989a105be4b0c79f402d8ada291c2dd84ff08960c0c3ae8045130a28442a9832f0b4600b403a8a37180a1db43c4831f044230ac0e78042808b1ee40088109005a28da01fc017149600340138045007e15b452d8a25148e1c042258a65225e013c52f80071b5e1adc3d785b3137a0bb423f404f8ada16ec225800d00160c94022886102f23cd4512875d00d226145088d950b460cbc31780750482332451b8059009e12e43b6874309a601048be815080d31ee40088109048228da01fc00d00160c9401380171496296c8978fad0c0615b40348a3706de00fc52f80070d6e023e8478694807f1c5c562900b007d01a60138017225e03d4122404b876a4792022c86105a200340058aff252605e41a94027802e44bc006800b14ca) (ReplayFast.packedGroup 6 0x214512809f00f602b451582db037e18ec1fa86390b7a1aec1d780d313c228145098de9015e187406340d3923226fc7c68a330dcd02b6834800d04861a0203dc62300f502660038a6314b6027c5128a650012006451b8a4b0ee600545098a1112f624344df8af11c1e3054291857d0bd22a244498951030610d417d8dfb06ca28740bc8a50810b00b41ff807b20d200c403ec0eb1d22026203dc76304f500665258a5b05ba00441b78a11009e38dc30e81ef140a24342d382fb0d721aec5b0400994ca001c5318a5b0ee600540428019144a027c0048a4700f601f4306856f14ca1dcc16d81bf0c760fd431c85bd0d721aec1d780ad0c9229bc53880af00ce28144bd89bf1d56163c23b86e6815b183453287730976332c0648a1306fe1d5c4df888f0ca6226a03eca47069629941ed8a2b1d96022450e8e090c92192c03680131d5625dc4be8add110212e46238b4c80f70d2c0038a630ee60f6c32a804517260a0452f4009800e298c52d8019013e2894042834b0b2629943b9801507b611cc03d860d00fa28ac0048b9314be03245ae851524de192c5a689bf21f501f62b78a650ee60b6c0df863b07ea18e42de86b90d760ebc03e864910f629bc4ad80e9015d01f6306856f14ca1dcc25d8ccb0192284c1bf87571512224c4a882fe8013001c5328a6314b61dcc044862f0b9e3a3c2d785ad083a0dac22b82491d4201cc03e8115001102263068a650976332c50883651316428c068850680f70d2c0038a630ee60f6c32a80451726297c35b851504ee26f450891330589011604a804501a619e2022c09507064b2a00cc0850696164c532800714c6296c3b980150cf60f6c0228a1d00da02245c98a5f0d6e00645238e090dfa3a3428a865504ee26f450884bb09720b1433f83af1149006635b806d03d6164c53287730cf60f6c06080191456195416d827707ea038c2968917137a277c508837f00f612ec45285110a36036c54789a11202187c0e18d430a9d022650e806d03d629943b9867b07b600b404a856f0c1a00645238e090dfa162c4bb897d130225ec56e8ac315c622fc50284bb0972242c2be80af0c5e192c467890314de05a406f828b046e1b9a00cc56f00da07ac53287730cf60f6c23980c114560b6c1fa80890c92192c0718895113e29bc469888d015e05a400c8a0513fe22e42aa80770159038e0e283ad0b79031601c8a6f120e02bc15c8a0715c609a2060c71b0bf60ed428f843920bd025632a8468808b07ac042859314ca001c5318a5b0ee6005433d83db014a0fc402284231456291c37e80950caa01645c98a5f0d6e145413b8917137a28440768529114a12ea04ac6fd07ea29943b9856f0c1a0224324864b012a284c508890d123226fc27b8af10be231bc2f4902706d2425486f40958dfa1dcc33f8039113e29bc48380af140a281c4bd89bf15c608fc06f80671b1e120c2c740898c1a15bc1fa8a650ee612ec66580c9142628441bf8757121a13dc449909521be0cc2042ca65000e298c52d8773002a451c51b80110bc2284451584bb09720fc419e862f071e28744ec806d014603bc301860d1726016e26a85f880773aa450989bf0ee6112c15086e700ea06cc0df8a1f145500b63b281a8802b001c5318a5510c600b400a912d2292410c01d80c1146d00ee896914920862954008836f134e185c05f80a3143a017c19f80951aee291c01085490b8a32ac0624015805a001c4318a5514ca298c1ed861700b6451c00a8a4b221a02140258bb3007628ac16d810707ea02bc5f282f28097292c30b800714ca298c04484730cd100ee1da8617000e298c3b68a9505aa00ec50e8b9b12f21ef201dc33f19be012c3b18e46802b001c02d9147144a295430b802d14ca298c0718a2b05b618ec1fa80150222287452e806d017e0d941bf811717263e1c5f58a050c8218fc4bd803b1b1e06846be41179456289452a8617022e291c2a482890e0616a43a58262822f374c0a0909b077231aa088c617000e29945318b65148e152414487030b521d2c5c98f0317ee0d4200ac00714c61db46c98dd3148e0a2400a8e41070a03ac53a810383c209247e140e3800e016c8a3886314aa03067658a1d017e0d9420640bf80da185c57685e7140a200c4bd903c80b7295430b802d000e299453183db00b6292c8868a67006628ac16d842d05760fd427c83ad075e0bbc081861b06fe129202dc02d0e1e295430b800710c62994531904314560b6c1fa80bf0bc228dc0718a1d00da179c1b2805b148e176c14480c108ce372c1ad835d233e0de202dc00714ca1c3c52a8a631ba6305c56681d502222e4c3d991ef14e600f48688d990c7a016c2384111943a28ac3d883930cd60dea071c00714ca178451b861714c60f6c0528e4d148e152414485c501c62e4c7c38beb16ba2824320863f075a26b496a40e386860edc0fb8bf706a21d2c138838f16b902fe3878a55000e298c3b68d931ba63034875901d1fc6291c6ba8289202619ac5838d990bfa11c415884cd0c5900ce7848b83146e1db48cd402d94aa001c5328a6314b644bc3b980e3000e44bc01691471c1a28945328a6314b61dcc4318a550066287452e861700da02fc18182db037e0d1c2f385bd06ca0e3c205840902fa4a9a05fc06d14aa185c531809f14ca1dcc43183db145602fc20683650bcd)))) (q (q (ReplayFast.packedGroup 6 0xb6c31d83f5007a19243258a6f015e2a445038ae31bd1013e3ab85450b5100f6390860d0ade1b3c06484bb0eae1d645098a11112e21e427b898b0ce2231c28384af2136107c093827f11a900d653280fd004e022484d862f013a00ae76990ac8007299400380150012006400e80fd148e164c00b8a2506961b3c33d8a6307b61db46c987710ef61de42b7802714560b6c1fa80011076192c0aa889b007202bc4668a0513fe22e448c84f715ba0c340db88d50866000c2e48cee80030b6c1fa860d0ade1de43bd87710eda19c448b8a110a52055401c88c3015e28144ff84f7128a141c25780d9083e000446a40278c1a15bc85083b5143a3824518806d1d1a162c3a5897b098e281455b8102802f007400c8009002a001c5328a631e1228ac0138a4b0aea19140158a47002e3c645098b53130628741a1857505b63c6450984f716a625ec322860d0b7603246ca8bc30e9633cc23c81c0802f291c52586450aea07ac1a586cf000e298c3b68d930ef61de401e80350e9616ec00b928d1d1a04cc9508154807b291c52586450aea0b6c50e8e5500fe260c5e683b3131a0ebc48e80391f1a23ac0c7402b80ae414c50e4027801200747848a2b05b607ac00c8015000e2994531802b007a2e4c52f804f0c92192c306902701162d7450286bd0d7e0eb44868a7114de019c86f88df004e179a027c02b019100f607e8f0914560b6c38781eb076e0b2c0c68a1d1c1215bc1fa806d1d563a344bb89810eae13cc489909505f900ae387876d1fc61bc460690eb08ce35d471c8dcb02e2026c22c401d803200240038a65228e28dc0088a11003a292c3228f1900561db45c18a2a803b004448b870f208628ac2f08aeb0af10066004800714ca298c00c8a5f1b26013c1a5803d149601c4512856d003a291c2dd850900a60b6c31d807d07ea193c04c405394ca0074523803d1496001c2b68a630b7614240388a250e06005400480191b26013c1a58a5f172619ec1ed8a2b02122874036801300b2193c02a8a13142228544bd890d16a62bc45718f77021e014c2be888e80ab3a1c5a6853505161f144f48204803b01c4512803d14960054004800714ca00646c9804f0696297c53180550c9e193400e8a2b05b618ec1fa8098803b1c341da8109003a01840ef919f20a9018614783b50e1a3b640308cb11a8d015601e8a4b0ada01c4004800714ca00646c9804f0696297c5318bbf1916284c50886210c3e246457885231926223c44983651182028451582db00fa1944280858310e6020402a830f02660372050c70d076a0a3c3408c431362467c0508cb10d9901c601e8a4b002a00240038a650032364c027834b14be2e4c5318f0914560b6c2b683f500e2291c2dd850900fa193c04c867f075a284c5088b5d12322d4c2808af10ca2187c2918810813315b416d8a6f118602bc06e8a051416140427b86bf042a04d2038c2db07ea07ac52586cf0cf60f6c2398057143a4664036807f0a5a0dfc03e864f0c9a026450988b912322a3403840998cfe1a3c06289c70e0d01f6645861f041900f600a8009000e299400c8d93009e0d2c52f8b930cf6298c2c983e90caa291c01e8a250e0601f416d863b07ea02640538a11142a2bc44e7827715c6148c2f48bfd09c61afc3e288971581029e74383af114a13247af85d30b52277c1bf861f139e09dc44b84e30d7e0cb204ccbbf1916246c50886030c3e0acc4e782770bf2225c35f84b111fa48f203ec3e9148e1c0c2c9834b0cf60f6c51590a1143a3824036801300b201f45098a1111722bc405a812f0afa02bc71d407d8e063a1c09d80a9015e2814503896115c6029c05987c480b32efc645891b1426188430f82b311722a4471780b4807b19543878f0900b200f42cf90d118322c1423840598e1e4464232848501e22c1402081ab0a79013e0038a65228e28dc2f090a9145500660048015003200b4834804f037211bc6e58c42809f00b483487651c820ffc03e40198032292c00486cf000e29945319147146e07ac16e8011122e28440278e370c3a00e444a88eb118e42a4515802b1a1e0404098859909ee24b200cc009002a19ec0038a650b2601148a38a372086081c5154009800e29945318a5b0ee60024525856d003228dc02c8ea903ce19143068a1114be0324665898b0e961d5c3ac8381095e022444784b114560e248dc82db0a1617c42604059800e298c5328009003228dc525856d14b61dcc00a83db0132291c37e85bb0896142429b864f00b22e4c52f8a7901be2f444de8b4d139e0a1c2f240599496291c531856d0b7614dc327850908961bf43b9800d144a00b40568a2b05b606fc31d86e714de26f457880ae805b188c063400d948e298c525856d0b7614dc3178059005a17641ff80c7001a00c45158177042e421a063c763099a06e41724099800e298c53280090032292c52d8773002a0f6c23980c71726297c06f8a2b01b60264512809f0c3a12ec25c82c50c9e2d344df82ad13c20d5a06fca5b0d6e292c2b682db07ea3abc2d3854f1a1a2844502861f0c9e19343478523111d036e52f8007172611cc525856d14c6296c3b9867b07b628ac39e8a1d2332066427f898513be284412784b9169a14d414387c717f617941c0837f13a225ec17340c788e6001c5318a650012006451b8a4b0ada296c3b980150cf6) (q (ReplayFast.packedGroup 6 0x1c0c0088ea50fea185c4d389df140a37043468d0512f6190431f92091bb9004e000815f0015003e765914680132eec512400394aa001c0008a6307b6296c001922f0c0e002488a8a4b221a170c533800512ee2b840898b4f134e3b740558686800b292c2ba8a55000a00448fc8985134e18c2004c0010016000c68b8a55245e181c000800b143a2eec8698a2512f6010c50291608007296c52a800714c6299489787730006292c886804b1765000e52a8617000e298c53287730002002c1ed800f0006002451b8a4700220dbc0fc85490dfa17bc4ef8a1103163e22007ca550c2e020c31a856f143a2a6425d400994aa185c0038a6314ca1dcc000800b064a000c51b914722c20b74008836f05c6281450389a714223e2450e8a5d12f6274c0ac8e370c120e3c6e18d8f113e27644b4800f00ba135452f40038002002c7658bbb007e2892000c00100062cf40018001245e001c53183db14aa181c0048b9314be101463a8a0513fe28244bd890d128a26b4096856f1732308c6c78a1d0026291c5b2910d02fe082430584bd06fe33ec0d185fe8027181c6c7856f17320fd42a48bd71eee004c34686371e4e0be2004c003000248bc52a8607000e298c3cf8009002a4b743178671134e2f5c523870d1ba6470488486750cb2052414c4015800e00243fb83f50fea000c000879f245e295430386cf14c60f6c51b827d00220dbc6f880a3140a269c05f806712f6004c523870d1ba64094884910d14ce420c7d9812700d5004e30385490b8a2f5c7bb868d0b1218dc6758165085e068c43a40098002000c3cf922f14aa181c0038a6300124b743178671130a269c5eb8a470e1a374c3788a4b14ce0c8a004c001245e15bc001879f14aa181c0038a63146e09f416e801106de47e46f880a3140a245c4c289a7017e0624033897b0c62292c6e9815f148e28ac2e2863306e21624217836880070004001911524023c1400192010fea1fcc52d8001245e001c5318a550c0e00245c98a5f00a231d4077876f146e281c4ff836f13a633dc5fd85a109fa18dc118822d046612d425e806480132954000800324020f0488a922f0d22345c50e8a5d017e0c5c1b2804318d60434822908903c642b4020400394b60004917800714c6000c0098a4b0aea00240348a2b05b6006452f8eaf0a3226f45128023148e033430680148033000c1468000802b0b6c5258a1d23322e6c03f8977150a2d3c36d84f2801300049178a5b0006004c5258575000e28dc1b780151726297c35b8008802b28dc0008a5b00063ca416e836f0002004c525922f0c1a25fc50e8a2b0022245c0038a630ce63ab46f880a30d721aec50289ff00ce21bc4948015144a027c0df8aa107460e9482380d2802b1aec35c886d11ba21bc515801113be001c53181eb019a21ac12f8a4704aa241487e8d96802748bc00380b90b1a28dc5c98a5f06de1adc2b780098c1a023a001ca5b000248bc0038a6307b62954303856f00260d2c00480031496443453385c3000a25dc0898945153e02fc33e8a2b06ca4352002ca67221a292c2b78a550c0e3eac1de92091b1e00148428a9b130a269c2709285082e33b42d240058eae1d640148953086a00146f592550c2900260038008800700042c98013077648bc2b78a550c0e001c52d8a63002a289404f8003143a29745cc897712fa2b844bd8ac315c6269c502863318ea02bc3a589571c0e094c58688591f7e049c53782ad037a10fa001c00714c6296c04f8001077648bc52a860708463b2c0f280030032291c38f8aa3161a2164844876d1f7e30f4049874b0b6a2d046a3401983b62a8c58691b4802b004c000922f0ade2954303800714b6298c0f5804314560b6c00a8a1d14ba04941ca80bf17321aec1bf897715c221ac0d38a85134e01dc46e83710c662a3444d4015800e004c00083bb245e295452d8a630686005452386fd006e1d2c3b18e4118ea41a40b98a07080e2b8c1538bae802b0eec0c98fbf10b22a8c5864013800248bc2b78a550c0e001c52d8a63146e458416e801106de37c405191f9140a27fc1fa8985134e277c05f80670d721adc35d897b125218c450e81fd10de292c47d8013144a027c0d28da70ace37cc06a90468027296c35d86b910ee238c437801113be29540038a6303d6432412f886b1456096412a87cb1b2e150487e40099726297c20286b70a9d000e635910f06ca046a000c00714ca005400087f30fee44b48a4912f208642845128a1d000601b40048b9314be364c296836500263a342db8a7b1c11004e1da8a1d07d219545238e0904ee428c00988b701e202c403a908a8013410c02281c9004e426c04e86610055000e000912f002a44b48a490a1143a410c51287f70cf6001c53183db146e004445b83f500da028c077860d0c3e1d641f48a91148e382446780131c5a1722000c00714ca298c00486cf003200741a58003149619140f38a5f002e28ac16d800107ea00f200bca65000e298c0f38a5f0c8a15d41a583db06060ed4044876d0ef61de47e78671130a284476f8367169a16ec0939065148d000e00b8a25003a0d2c00c8009002a001c5328a6307b603f452387030006183402780351726297c06490270b522d74324864b140e2b8c6f49157055a2c845a68a9105b60fd201aca6501fa291c51287030c1a013c1a580351456) (ReplayFast.packedGroup 6 0x3efc778809d03661b8c37388010882302469785b08013003c33d80070002000c51f922f15b6282c44289ff12522814486860d14b6298c90282dd1aba028c12586731812019c35d8a1d03fa0f9c46880091449003e0038001000628fc9178adb140e2b8c502897b14b6298c4348a551866434c5c98a5f228228745da81431449002615b929a8007001c000912f147e48145318a5b14ca1dcc0048a65000e298c52d8773000228fc001912f001e0c947128335144a287400b8a4b002a1bec37e8a470036175490c928b003227fc56e8c05097228dc1c788f3019e05d401881af044624ec81d4019800228fc90282a5000e298c24c80af0e962e4c0098a11002228dc0dc82391c22131a00ac0171496003c532800714c6296c3b98001147e000c33d912f1f8e00545028a0713fe25ec5718add0be63c3c25c861d07ba226c40987c912e2223c2a5862100de2f2200bc001001e0b4c001400f94ca001c5318a5b0ee600049028a3f000619ec432912f040628dc0078a4b002e1bec37e86ff013e291c00c8a05140e27fc505897b121a2b8c56e88850be63c3c25c861d00260e3c44d88f3119a25c400e84dd004a187c5cd8a1d02ce006c1a085d507d6033c15381750cda088a00ec54b003a1d6415a87c6803b237c5488d5b00de147200cca65000619ec8978a5b0002080c51b800714c61dcc51f9205054a126429185e9015e1d2c5c987c10f7e004c0dc91b9142e286425888851d162fbc227864d0a41005e5258a65000e298c52d87730002481451f912f002a28144ff890d137e2b7460a85f31e1e187444f81830b4e0bec35d806710e500560008a3f14b6001c5318a651f8e292c3b99205225e14fc2f480af1126004c509890d137e30540c185a70d762f7a009c5f31e1e1874537400f800e298c3b98001240a28fc0068a0513fe282c4bd890d137e2b7444284bb0972110c317838f001e1bf404f8a4720b2173c50e8e8f1d7a05ec0cf8557008243142d6845703b201ca007c0070002298c3b984bb147e17cc2c98303240a3f1c007860d0ade242c537889f00262a446ad806f1002060c20a858e8027227c4ac8757009e14bc92b92d8801f164c33d82e9114a28743078801181100360009205147e001c24c826115b62e4c301865500b6195404a81f704da2c440d68a28800744bc003800114ca28fc9028a6314b61dcc0018009945617dc19386d90afe3e22001c00714ca298c52d877314aa00049028a3f225e091c6668617143a09847c48ccb140e0e3c3178ae320b2384c1ef82b71449000600380010016000c0068009173e28943768bba80130034000800b00122eec8548a2480130024525912d000e00340018001001642a48a380170211002600680030002002c85090430011003600180010016001c52d800d245e3ca40348b9314be28dc35b836f005e000400580031e0a003652d80030002001c5318a65225e003c50e8bbb144a004c52591990ada005452386fd20c6112c00c8a37001a2e4c52f8a790abe26f417692e480331bf427f877305ba00442d98985137a284435c86bb1efe38dc03c4015801e2874001912f00022eec51280132332292c52d800714c629943b9800b060611cc00a8a3701b602143228088802b296c525856d09fe1dcc16e801122aa2614508861f0c0a12e40f78dc3140a253c4bd85a717e637ea009c001001e2eec5128a1d14b6001c5318a650ee644bc001800b064a004c52386fd002a0ed40a785fb13b2142c32e84611c12104c2d6806d003218340828eab1d1a013c39084c312ee1d6406880f7128a3c9407c8dba8033118432e80450322133c314915c802b44bc52d800714c629943b98001001e2eec5128013148e2874001867b00160c9451b801106de38244af89df142201b425c8e37071e0eac4ec8f6514c629943b984bb0dfa164c45284c908922414246874b172610ac1bb40138002002c00180c101c228dc306836f199618bc023400fa25e001c5328a5b000600040058a6302f2004c52386fd001e292c00a8a25228e00ec528836520d200b45c98a5f22de321a00aca5b0026291c897800f1496112c0038a630dfa029453287730002002c18183db03d60cec49089270ada16ec05784ff0a6e28144ff864f137e2b7401c86e7051612e2007c0070006000400583f1001d004e001817914b6001c5318a650ee644bc000800b0baa1cf4512809f228e3b2c5288a4b06ca41a490880030aba296c0038a6314ca1dcc000862300f61ab45c98a5f0c5e137c0f98c0e80070004005800700060054009801d21520064004401da21a2954917860714c6291c88e816b0a921d2c5c98dc101ce1e7c8398a37098e28b200cc003002a004c000800b0e1a03941ed800714c6005491780030026029423980190fee1fcc533800100162af45128a4b0aea443452a8607146e09f46e08db1140a281c4ff85470a8225ec4a28fab24123aac6c78507095e105c17b80d519f6377467581b50456065200cca67221a292c52a86070226001200ac0010016000c52a8007064a298c5328863002a44b45258033144a451c5dd83b520c22ccc2d58c2703ba01d404681fb08c6054c0b980bb016e00645238549141a071c52f85751c82055a00cc70d18c50056532800314aa001c000800b14c60f6c8218a2517760cdc6bb8ecb148e28dc8a385490b8a))) (q (ReplayFast.packedGroup 6 0x20cc002912d002600240068a25228e0adc3818a47048e00545088a1915e222142828adb1d160fac3a58b93071e054c237865b002d00560008a3f240a001441980070026003400482470cf6298c5128703056e44b48a38a4b0bea18742f98a6f015e28144ff8a0b12f625144428e8b07d60e3c0a980150c8a18345cd81ed0a0d0056003800114c628fc2f985f50c3a29bc0578a0715c628144bd887b12ea19ec523883310ca000c00a84bb0c5e005c5c987c70a72152c35985b709d1005e065909b01e205448e18363012e1d0421c9238802b001c3b680cb1b25004e0028a4b106644b40038a63000228fc00186cf145617dc36c8941121a24640798e89127e24f45788add0a0a0984291861d0be6005a006c833000a44b4003800110ca298c9028a3f000600245128019228e0adc123800d1422285450c8af115c62214282826115b602bc94f83eb0e96180c0aa815308de1f2432d8b4a801b000451f9205000a20cc0048019000e44b48a3824714c6289415b8871149617d430e85f310f6226c5378975015e281450389ff141622e45718945110a3a2c1f5838f001a1914306801b01f6141a006c67b000228fc0038a63056e000c065876d0f42426c6f488130f9203c4447854b047211cc03140098006292c419912d000e298c0008a3f0e1e2cc43b68009146e04748cc856d002a26145a98af1142602bc00940098002099c51f40059066000451f80030d9e00140049129145617dc16d9291128232940d9890d03e2289485f839d0eda24f456e84b88013001c00080050df6298c51f800300122894381801d148e28dc6bb800d143a24fc4d990bd14a90016419800714c6000451f80030d9e00148948a2b0bee0b6c36c8941121a24641ce893f127a2bc456e850504c2148c2f984fb0a52005e3ab810b152500160038a630002481451f80170fea1fdc0048a2500320adc00e8a37001a24fc4ef8e8b253e0fac1fa838f106e20e41cf80050f923ab4306801b0a1a1a2200ec00714c6000451f80111b1500260018007000220cc4328a3f03ae429c5c1870f13ae080400490c1143a426c1c79017146e007c0a38011127e28847458a55054e1e3c10e85b7035e15ec1ff85fc802f0c0c2c98833000e298c0009205147e000c3678017144a451c43882b7001a23bc49f89df14223a2c94f83eb0be60e3c00c80050ade3ab43068a0512f6007444f801b11d2263c0b0829d00de368c0e585cd0912163a00ec00714c613247c5401b800e00049028ead13fe2514502890d0c1a15bc5318a3f112a29bc46388d3003612cc31a883b02ce4adc75e401b8002481494080d905c2179a002c0010006003449f8a25000e298c51f8005143a0d244d9804d14aa119c0ab86c30091006600080071b2602f2006c001147e2bc4130800d0c2e295200bc0031706275c004876d071e28dc97384b8802b2e0c0eb8a691896110477a400f879601443cf801880132e0c5348c4b13ad00160618c65078e2fda001c0070002000c91780052262480451f920514c6296c51582db15b6183433983f5140a281c50585bf0bfe1ae435d891916a62b8c442806700da07f4436886f11a223744578009001e1bfc36a886b061a3e3412e839b0416021c26d914c801f1aec00a81a70b0e003c2974015a0363dc4007c775041500263ab875915110016001922f000e000451f8a6314b6002488a800f002e0c947128335144a287400e80150df61bf4523801b05ae2b6c502897b000a25942ea928b0046198c34c8dce80473efc1858859008231241514015800600240078017064a00047128a25147e0cd450e801d146e0b743908a4b222a296c0038a63240a48bc3398adb0c1a1ae435d8a0513fe282c4bd890d1252251412580150046035c6c788a10b2a141a011c001147e001c531801113be3dc435d86b910da21ac1b6888f0eae0abc2d4853b14e1005616e87770eea00546ce8a70803b000400383cb09020c7442880911f7d005e001800f0012292c88a8a5b000e298c0008a3f245e007437e809f148e2b6c3068017140a28dc4bd83cb173600144798019143a3efc1a0809102de31ea00ec00f0012292c88a8a5b000e298c0009205147e000c9178adb0c1a28145038a0b12f626fc57188851736287400b8a37079600643b68fbf182a3dc40938091003a0c7433985e706821aec5448a25056e204a00ecc1510020b7c17091d91c461b8200cc001000e3d8200bc003245e18340048a4b000e000451f8adb140a25ec5cd8a0b110a27fc4948b530aea445452d8a63240a0c0c16e80a30496086433980670d721aec0fe8e3310de191c4578de0801f000c9178009149615d488a8a5b000e297c202805122561adc00740158eea411c53888f901ae1d3c8bc400f89e627fa004ca5b000e298c0009205147e000c9178adb140a2434007865f002a002419a8d6f1439005632f86fd148e35bc50e8c09080a0c2c1b54009800e00040018a3f245e2b6c50389d315c6296c531920500122e4c52f840500a22fec077876f0b421d441fa8a370466019c4b340098006003c32f867b000e000451f922f15b6282c4428a0715c62814486860d14c6481400487f707ea30242ff8a1d07ce289415b83d507d64a7c1c7816710b2233c3b692b68013000c007865f000228fc9178adb140a26fc4868a5b240a002451b8ec70eda) (q (ReplayFast.packedGroup 4 0x2304940866e802b0014532922f000248140078a2b05b6001c00991090ce6292c7568a0512f61834006800303d60054280841914be2f0c1e780fe802b003c51582db000248140028a65245e18342ff8013221219cc0c48a3f1d5a281448c8a4b1d12004433d85bf00ce01b4505888507ea21bc43688cf11ba059c12e81a6802700440038001001e28ac51f800514ca48bc30685bf00da287402f92051d5a282c442800d14c6000c32f8b650ba2482c07a8a25068a008415b9049019d00460009205000a29949178ead141226b45028b5312f6003c51582db14aa004452591090c6219ca008ca550002001c434800f145628fc0028a65245e18342df806d143a0034531920500062d945958a47224a32bc529400d801e28ac001800514ca48bc0038a63000228fc3678a3700220e4448b893f2036344451289bb0c1a16fc6f8915300da37440c38a1d1e3e003407a9108801f0014532922f000e298c0009205147e000c0078a3705ba004449f815f0432292c2ba8ead0c1a0fd413c8a0513fe028c6f88a1d121a24a44a28067157a092c51282b71a5206841f5800d0cf6059c466889b10da190c25b84ae801f003c001400d946e00444d3893f000a2994917800714c6000451f800310d2210c52a8b93025a056a002c00714c600049028a3f0006) (ReplayFast.packedGroup 2 0x80051c4a28940058003147e0cd450e8abd000200147128a250016000c51f8335143a429c0048a64800b001c5318001240a28fc0028a65245e003c51582db001a0d2c2b78ead0c1a0fd450289ff141616fc2ff8919128a22140368067002219ec0098a4b22123a2400a8a25056e0fac0b388cd11a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314743 : (runProg 6 (evenMask 217) (s2314743,get4 s2314743 0) p2314743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h64 h114 h122 h188
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u26 := (R (R (R Z4060 u60 60) u90 90) u124 124)
  have u42 := (R (R (R Z4120 u60 60) u106 106) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2314743 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z3874,Z973,Z973⟩,Z1629,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z490,Z3335,Z490,Z490⟩,(R u7 Z1118 7),Z1807,Z2448⟩,⟨⟨(R u6 Z642 6),Z3545,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u26 Z1295 26) u58 58),(R u70 Z1947 70),Z2657⟩,⟨⟨(R Z790 u72 72),Z3715,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u62 (R u26 Z1500 26) 62),(R u42 Z2128 42),Z2819⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z3122 57),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4039,Z1002,Z1002⟩,Z1661,(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨(R Z522 u67 67),Z3386,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u71 Z1155 71),Z1834,Z2474⟩,⟨⟨(R u70 Z677 70),Z3582,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1373 u123 123),Z1979,Z2700⟩,⟨⟨(R u26 Z847 26),Z3756,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1544,Z2193,Z2844⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3234 u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1037,Z4101,Z1037,Z1037⟩,Z1746,Z2392⟩,⟨⟨Z563,Z3441,Z563,Z563⟩,Z1191,(R Z1875 u5 5),(R Z2511 u50 50)⟩,⟨⟨(R u71 Z720 71),Z3616,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1409,Z2019,Z2742⟩,⟨⟨Z911,Z3789,Z911,Z911⟩,Z1567,Z2230,Z2872⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3310,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1077 6),Z4161,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2415⟩,⟨⟨Z607,Z3491,Z607,Z607⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1912 6),Z2615⟩,⟨⟨Z755,Z3654,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),Z2051,Z2783⟩,⟨⟨(R Z945 u67 67),Z3828,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1595,Z2280,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3011 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z3878,Z978,Z978⟩,Z1635,Z2333⟩,⟨⟨(R Z500 u3 3),Z3351,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u7 Z1126 7),Z1814,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3563,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1330,Z1952,(R (R Z2673 u50 50) u60 60)⟩,⟨⟨(R u1 Z802 1),Z3721,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1530 u90 90) u126 126),(R (R u42 Z2138 42) u58 58),Z2824⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1006,Z4064,Z1006,Z1006⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨Z530,Z3408,Z530,Z530⟩,Z1167,Z1848,Z2480⟩,⟨⟨(R u7 Z688 7),Z3589,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1377 26),(R u71 Z1994 71),Z2706⟩,⟨⟨Z872,Z3760,Z872,Z872⟩,Z1549,Z2203,Z2849⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3245,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z4123,Z1045,Z1045⟩,Z1752,Z2396⟩,⟨⟨Z576,Z3452,Z576,Z576⟩,Z1198,Z1883,(R u122 (R u114 Z2584 114) 122)⟩,⟨⟨(R u71 Z727 71),Z3627,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1427 u90 90) u124 124),Z2028,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z921 u3 3),Z3795,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1572,(R u42 Z2238 42),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u26 Z433 26),(R (R Z3316 u124 124) u126 126),(R u26 Z433 26),(R u26 Z433 26)⟩,(R u70 Z1091 70),(R Z1794 u67 67),Z2420⟩,⟨⟨Z613,Z3501,Z613,Z613⟩,(R u57 Z1234 57),(R u6 Z1920 6),Z2620⟩,⟨⟨(R Z763 u8 8),Z3663,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u62 Z1485 62),(R Z2061 u72 72),(R u114 Z2792 114)⟩,⟨⟨(R Z950 u67 67),Z3832,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1612 u64 64),Z2299,Z2908⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z3015 57),Z141,Z141⟩,⟨Z986,Z3882,Z986,Z986⟩,Z1639,(R u62 Z2337 62)⟩,⟨⟨Z506,Z3373,Z506,Z506⟩,(R u71 Z1139 71),Z1823,Z2463⟩,⟨⟨(R u70 Z661 70),Z3569,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1346,(R u7 Z1967 7),Z2679⟩,⟨⟨(R u1 Z809 1),Z3729,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1535,(R (R u42 Z2143 42) u58 58),Z2835⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1019,Z4081,Z1019,Z1019⟩,(R u42 Z1698 42),Z2383⟩,⟨⟨Z551,Z3425,Z551,Z551⟩,Z1174,Z1852,Z2485⟩,⟨⟨(R u7 Z697 7),Z3596,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1383,(R u71 Z2002 71),Z2713⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z3765,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1555,(R (R Z2220 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z3259 u123 123) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,(R (R Z4137 u60 60) u124 124),Z1057,Z1057⟩,(R Z1768 u3 3),Z2404⟩,⟨⟨Z580,Z3471,Z580,Z580⟩,Z1207,Z1890,Z2595⟩,⟨⟨Z735,Z3635,Z735,Z735⟩,Z1451,Z2038,Z2757⟩,⟨⟨Z928,Z3805,Z928,Z928⟩,Z1578,Z2256,Z2888⟩⟩,⟨⟨⟨Z448,Z3320,Z448,Z448⟩,(R u70 Z1099 70),(R Z1798 u67 67),Z2425⟩,⟨⟨Z622,Z3510,Z622,Z622⟩,(R u26 Z1275 26),(R u6 Z1925 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z775,Z3689,Z775,Z775⟩,(R u62 Z1490 62),(R u57 (R u42 Z2072 42) 57),Z2808⟩,⟨⟨Z955,Z3839,Z955,Z955⟩,Z1617,Z2304,(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u62 (R u57 Z3112 57) 62),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z998,Z3886,Z998,Z998⟩,(R u1 Z1650 1),(R u42 Z2342 42)⟩,⟨⟨Z513,Z3380,Z513,Z513⟩,(R u71 Z1148 71),Z1827,Z2469⟩,⟨⟨(R u70 Z670 70),Z3575,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,(R u7 Z1974 7),(R u114 Z2686 114)⟩,⟨⟨(R u65 Z824 65),Z3739,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1539,Z2183,Z2839⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3230,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1028 u5 5),Z4089,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u114 Z1722 114),Z2387⟩,⟨⟨Z559,Z3434,Z559,Z559⟩,(R Z1184 u8 8),Z1864,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z704 7),Z3611,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,Z2011,Z2724⟩,⟨⟨Z902,Z3774,Z902,Z902⟩,Z1563,(R u42 Z2224 42),Z2859⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3263 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4154,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1775,Z2411⟩,⟨⟨(R Z601 u5 5),Z3481,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1214 u72 72),(R Z1901 u69 69),Z2607⟩,⟨⟨Z746,Z3645,Z746,Z746⟩,Z1468,Z2043,(R u62 Z2768 62)⟩,⟨⟨Z935,Z3823,Z935,Z935⟩,Z1586,(R (R Z2273 u106 106) u124 124),Z2893⟩⟩,⟨⟨⟨Z478,Z3327,Z478,Z478⟩,Z1105,Z1802,Z2434⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,(R (R u26 Z1291 26) u58 58),(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z784,Z3708,Z784,Z784⟩,(R u62 (R u26 Z1494 26) 62),(R u57 Z2080 57),Z2814⟩,⟨⟨Z962,Z3861,Z962,Z962⟩,Z1624,(R (R Z2323 u105 105) u125 125),(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z975,Z3875,Z975,Z975⟩,Z1630,Z2329⟩,⟨⟨Z493,Z3337,Z493,Z493⟩,(R u7 Z1120 7),Z1810,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z644 6),Z3546,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1322,(R u70 Z1949 70),Z2666⟩,⟨⟨Z792,Z3716,Z792,Z792⟩,Z1509,(R u42 Z2130 42),Z2820⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3123 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4040,Z1003,Z1003⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨(R Z526 u67 67),Z3388,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u71 Z1156 71),Z1836,Z2475⟩,⟨⟨(R u70 Z679 70),Z3583,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1988 71),Z2701⟩,⟨⟨(R u26 Z850 26),Z3757,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1545,Z2194,Z2845⟩⟩,⟨⟨⟨Z368,(R Z3235 u64 64),Z368,Z368⟩,⟨Z1039,Z4103,Z1039,Z1039⟩,Z1748,Z2393⟩,⟨⟨Z569,Z3443,Z569,Z569⟩,Z1193,Z1879,(R u122 (R u114 Z2578 114) 122)⟩,⟨⟨(R u71 Z721 71),Z3619,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,Z2022,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z913,Z3791,Z913,Z913⟩,Z1569,Z2232,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u42 Z425 42),(R (R Z3311 u124 124) u126 126),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1079,(R (R Z4162 u60 60) u124 124),Z1079,Z1079⟩,Z1784,Z2416⟩,⟨⟨Z609,Z3495,Z609,Z609⟩,(R u57 Z1229 57),(R u6 Z1914 6),Z2616⟩,⟨⟨Z758,Z3656,Z758,Z758⟩,(R (R Z1480 u89 89) u125 125),Z2054,(R u114 Z2785 114)⟩,⟨⟨(R Z947 u67 67),Z3829,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1609 u64 64),Z2287,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3012 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z3879,Z979,Z979⟩,Z1636,(R u42 Z2334 42)⟩,⟨⟨Z501,Z3352,Z501,Z501⟩,(R u7 Z1127 7),Z1816,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3564,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1343,Z1958,(R u114 Z2674 114)⟩,⟨⟨(R u1 Z804 1),Z3722,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1532 u90 90) u126 126),(R (R u42 Z2140 42) u58 58),Z2829⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,(R (R Z4074 u60 60) u124 124),Z1009,Z1009⟩,Z1693,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z533,Z3410,Z533,Z533⟩,Z1168,Z1849,Z2482⟩,⟨⟨(R u7 Z691 7),Z3591,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1378 26),(R u71 Z1997 71),Z2707⟩,⟨⟨(R u114 Z875 114),Z3761,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1550,Z2214,Z2850⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3246,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,(R (R Z4129 u60 60) u124 124),Z1048,Z1048⟩,Z1754,Z2398⟩,⟨⟨Z577,Z3456,Z577,Z577⟩,Z1200,Z1884,(R u114 Z2586 114)⟩,⟨⟨(R u71 Z729 71),Z3629,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R Z2033 u8 8),Z2753⟩,⟨⟨(R Z924 u3 3),Z3797,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1573,Z2241,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u42 Z434 42),Z3317,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1093 70),(R Z1795 u67 67),Z2421⟩,⟨⟨Z616,Z3505,Z616,Z616⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2626⟩,⟨⟨Z769,Z3670,Z769,Z769⟩,(R u26 Z1486 26),(R Z2062 u72 72),(R Z2803 u126 126)⟩,⟨⟨Z951,Z3833,Z951,Z951⟩,(R Z1613 u64 64),Z2300,Z2909⟩⟩⟩,⟨⟨⟨⟨Z161,(R u62 (R u57 Z3106 57) 62),Z161,Z161⟩,⟨Z988,Z3883,Z988,Z988⟩,Z1640,(R u62 Z2339 62)⟩,⟨⟨Z507,Z3375,Z507,Z507⟩,(R u71 Z1142 71),Z1824,Z2464⟩,⟨⟨(R u70 Z664 70),Z3570,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1348,(R u7 Z1968 7),Z2680⟩,⟨⟨(R u1 Z811 1),Z3733,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1536,Z2170,Z2836⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3211,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4082,Z1022,Z1022⟩,(R u42 Z1704 42),Z2384⟩,⟨⟨Z552,Z3427,Z552,Z552⟩,Z1176,Z1857,Z2486⟩,⟨⟨(R u7 Z700 7),Z3606,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1386 26),(R u71 Z2003 71),Z2721⟩,⟨⟨Z898,Z3767,Z898,Z898⟩,Z1560,(R Z2221 u123 123),Z2856⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3260 u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4142,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1769 u3 3),Z2406⟩,⟨⟨Z590,Z3472,Z590,Z590⟩,(R Z1210 u72 72),Z1892,Z2597⟩,⟨⟨Z739,Z3641,Z739,Z739⟩,Z1453,Z2039,(R u62 Z2761 62)⟩,⟨⟨Z929,Z3806,Z929,Z929⟩,Z1579,Z2258,Z2890⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z3321,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R u70 Z1100 70),Z1799,Z2427⟩,⟨⟨Z625,Z3512,Z625,Z625⟩,(R u26 Z1280 26),Z1926,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z777,Z3690,Z777,Z777⟩,(R u62 Z1491 62),(R u57 (R u42 Z2074 42) 57),Z2811⟩,⟨⟨Z956,Z3840,Z956,Z956⟩,Z1620,Z2306,(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z3116 57),Z187,Z187⟩,⟨Z999,Z4027,Z999,Z999⟩,(R u1 Z1655 1),(R u62 Z2343 62)⟩,⟨⟨Z516,Z3382,Z516,Z516⟩,(R u71 Z1150 71),Z1830,Z2470⟩,⟨⟨(R u70 Z673 70),Z3577,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1976 7),(R u114 Z2689 114)⟩,⟨⟨(R u65 Z830 65),Z3752,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1540,Z2185,Z2840⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3231,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4096,Z1032,Z1032⟩,(R u114 Z1725 114),Z2388⟩,⟨⟨Z560,Z3436,Z560,Z560⟩,(R Z1186 u8 8),Z1866,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z706 7),Z3613,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1400 u60 60),Z2014,Z2726⟩,⟨⟨Z903,Z3784,Z903,Z903⟩,Z1564,(R u42 Z2225 42),Z2860⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3298,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),(R (R Z4155 u60 60) u124 124),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,Z2412⟩,⟨⟨(R Z602 u5 5),Z3483,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 (R u26 Z1220 26) 57),(R Z1902 u69 69),Z2610⟩,⟨⟨Z749,Z3651,Z749,Z749⟩,(R (R Z1476 u89 89) u125 125),Z2045,(R Z2776 u50 50)⟩,⟨⟨Z937,Z3824,Z937,Z937⟩,Z1587,(R (R Z2275 u106 106) u124 124),Z2895⟩⟩,⟨⟨⟨Z480,Z3328,Z480,Z480⟩,Z1110,Z1804,Z2435⟩,⟨⟨(R u6 Z635 6),Z3521,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u26 Z1292 26) u58 58),(R u70 Z1941 70),Z2647⟩,⟨⟨(R Z786 u72 72),Z3710,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u62 Z1496 62),(R u57 Z2081 57),Z2815⟩,⟨⟨Z966,Z3866,Z966,Z966⟩,Z1625,(R Z2324 u105 105),(R u57 Z2924 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R u57 Z2929 57) u58 58),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z3876,Z976,Z976⟩,Z1633,(R u42 Z2330 42)⟩,⟨⟨(R Z495 u3 3),Z3339,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u7 Z1122 7),Z1811,Z2457⟩,⟨⟨(R u6 Z647 6),Z3547,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1327,(R u70 Z1950 70),(R (R Z2668 u50 50) u60 60)⟩,⟨⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R u42 Z2132 42),Z2821⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3124 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,(R (R Z4045 u60 60) u124 124),Z1004,Z1004⟩,(R u65 Z1673 65),Z2359⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,Z1158,Z1839,Z2476⟩,⟨⟨Z682,Z3585,Z682,Z682⟩,Z1375,(R u71 Z1991 71),Z2703⟩,⟨⟨(R u26 Z856 26),Z3758,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1546,Z2195,Z2846⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3236 u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,Z1749,Z2394⟩,⟨⟨Z574,Z3445,Z574,Z574⟩,Z1194,Z1880,(R u122 (R u114 Z2581 114) 122)⟩,⟨⟨(R u71 Z723 71),Z3620,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1423 u90 90) u124 124),Z2023,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z916,Z3792,Z916,Z916⟩,Z1570,(R u42 Z2234 42),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u26 Z427 26),(R (R Z3312 u124 124) u126 126),(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u70 Z1086 70),(R (R Z4166 u60 60) u124 124),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2418⟩,⟨⟨Z610,Z3498,Z610,Z610⟩,(R u57 Z1231 57),(R u6 Z1915 6),Z2618⟩,⟨⟨(R Z760 u8 8),Z3658,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1481,(R Z2059 u72 72),(R u114 Z2786 114)⟩,⟨⟨(R Z948 u67 67),Z3830,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1610 u64 64),Z2291,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3013 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,Z3880,Z983,Z983⟩,Z1637,(R u62 (R u42 Z2335 42) 62)⟩,⟨⟨Z503,Z3353,Z503,Z503⟩,(R u7 Z1129 7),Z1820,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3566,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1344,(R u7 Z1962 7),(R u114 Z2676 114)⟩,⟨⟨(R u1 Z806 1),Z3724,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1533 u90 90) u126 126),(R (R u42 Z2141 42) u58 58),Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4076,Z1013,Z1013⟩,Z1694,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z548,Z3422,Z548,Z548⟩,Z1170,Z1850,Z2483⟩,⟨⟨(R u7 Z694 7),Z3593,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1380,(R u71 Z1999 71),Z2710⟩,⟨⟨(R u114 Z878 114),Z3762,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1552,(R (R Z2217 u105 105) u123 123),Z2853⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3247,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z4131,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,Z2399⟩,⟨⟨Z578,Z3469,Z578,Z578⟩,Z1202,Z1886,(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨(R u71 Z730 71),Z3632,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1433,(R Z2034 u8 8),(R u62 Z2755 62)⟩,⟨⟨Z925,Z3801,Z925,Z925⟩,Z1575,(R Z2248 u60 60),Z2886⟩⟩,⟨⟨⟨(R u42 (R u26 Z437 26) 42),Z3318,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u70 Z1095 70),(R Z1796 u67 67),Z2422⟩,⟨⟨Z618,Z3508,Z618,Z618⟩,(R u26 Z1270 26),(R u6 Z1923 6),Z2627⟩,⟨⟨Z771,Z3675,Z771,Z771⟩,(R u26 Z1487 26),(R u57 (R u42 Z2067 42) 57),Z2806⟩,⟨⟨Z952,Z3835,Z952,Z952⟩,Z1615,Z2301,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u62 (R u57 Z3110 57) 62),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z992,Z3884,Z992,Z992⟩,(R u1 Z1644 1),(R u42 Z2340 42)⟩,⟨⟨Z510,Z3376,Z510,Z510⟩,(R u71 Z1144 71),Z1825,Z2465⟩,⟨⟨(R u70 Z667 70),Z3572,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1353,(R u7 Z1971 7),Z2683⟩,⟨⟨Z814,Z3735,Z814,Z814⟩,Z1537,Z2177,Z2837⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3227,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1716 u2 2) u50 50),Z2385⟩,⟨⟨Z553,Z3432,Z553,Z553⟩,Z1178,Z1860,Z2487⟩,⟨⟨(R u7 Z701 7),Z3608,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1387 26),(R u71 Z2004 71),Z2722⟩,⟨⟨Z899,Z3769,Z899,Z899⟩,Z1561,(R (R Z2222 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨Z391,(R Z3261 u125 125),Z391,Z391⟩,⟨(R u6 Z1063 6),(R (R Z4144 u60 60) u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,Z2409⟩,⟨⟨Z596,Z3477,Z596,Z596⟩,(R Z1212 u72 72),Z1895,Z2598⟩,⟨⟨Z743,Z3642,Z743,Z743⟩,Z1454,Z2040,(R u62 Z2762 62)⟩,⟨⟨Z931,Z3816,Z931,Z931⟩,Z1581,Z2267,Z2891⟩⟩,⟨⟨⟨Z474,Z3323,Z474,Z474⟩,(R u70 Z1102 70),Z1800,Z2430⟩,⟨⟨(R Z627 u69 69),Z3515,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1281 26),(R u70 Z1935 70),(R Z2643 u113 113)⟩,⟨⟨Z778,Z3696,Z778,Z778⟩,(R u26 Z1492 26),(R u57 Z2076 57),Z2812⟩,⟨⟨Z958,Z3841,Z958,Z958⟩,Z1621,Z2311,(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z3117 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1000,(R (R Z4029 u60 60) u124 124),Z1000,Z1000⟩,(R u1 Z1656 1),(R u62 Z2345 62)⟩,⟨⟨Z519,Z3384,Z519,Z519⟩,(R u71 Z1152 71),Z1832,Z2472⟩,⟨⟨(R u70 Z674 70),Z3579,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1977 7),Z2692⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3753,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1541,Z2191,Z2841⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3232 u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4097,Z1034,Z1034⟩,(R u114 Z1731 114),Z2389⟩,⟨⟨Z561,Z3437,Z561,Z561⟩,(R Z1187 u8 8),Z1869,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z714 71),Z3614,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1406,Z2016,Z2729⟩,⟨⟨Z905,Z3786,Z905,Z905⟩,Z1565,(R u42 Z2227 42),Z2862⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3299,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4158,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2413⟩,⟨⟨(R Z604 u5 5),Z3488,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 (R u26 Z1223 26) 57),Z1905,Z2611⟩,⟨⟨Z751,Z3652,Z751,Z751⟩,(R (R Z1477 u89 89) u125 125),Z2048,(R u114 Z2780 114)⟩,⟨⟨Z939,Z3826,Z939,Z939⟩,Z1592,Z2276,Z2896⟩⟩,⟨⟨⟨Z481,Z3331,Z481,Z481⟩,(R u7 Z1113 7),Z1805,Z2439⟩,⟨⟨(R u6 Z638 6),Z3524,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u26 Z1293 26) u58 58),(R u70 Z1944 70),Z2653⟩,⟨⟨(R Z787 u72 72),Z3712,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u62 Z1497 62),(R u57 Z2083 57),Z2817⟩,⟨⟨Z969,Z3868,Z969,Z969⟩,Z1626,(R (R Z2325 u105 105) u125 125),(R u57 Z2925 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3010 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z977,Z3877,Z977,Z977⟩,Z1634,(R u62 Z2332 62)⟩,⟨⟨(R Z496 u3 3),Z3341,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u7 Z1124 7),Z1812,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3550,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1328,(R u70 Z1951 70),(R (R Z2671 u50 50) u60 60)⟩,⟨⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1529 u90 90) u126 126),(R u42 Z2135 42),Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u62 Z3178 62),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1005,Z4063,Z1005,Z1005⟩,(R u65 Z1679 65),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z528,Z3403,Z528,Z528⟩,Z1163,Z1846,Z2477⟩,⟨⟨Z686,Z3586,Z686,Z686⟩,(R u26 Z1376 26),(R u71 Z1993 71),Z2704⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z3759,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1547,Z2196,Z2847⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3237,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,(R (R Z4110 u60 60) u124 124),Z1043,Z1043⟩,Z1751,Z2395⟩,⟨⟨Z575,Z3446,Z575,Z575⟩,Z1196,Z1881,(R u122 (R u114 Z2582 114) 122)⟩,⟨⟨(R u71 Z726 71),Z3623,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1425 u90 90) u124 124),Z2025,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z919 u3 3),Z3793,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1571,(R u42 Z2236 42),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),(R (R Z3313 u124 124) u126 126),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u70 Z1089 70),Z1789,Z2419⟩,⟨⟨Z612,Z3500,Z612,Z612⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2619⟩,⟨⟨(R Z761 u8 8),Z3661,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u26 Z1482 26),(R Z2060 u72 72),(R u114 Z2791 114)⟩,⟨⟨(R Z949 u67 67),Z3831,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1611 u64 64),Z2297,Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z3014 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z984,Z3881,Z984,Z984⟩,Z1638,(R u42 Z2336 42)⟩,⟨⟨Z504,Z3372,Z504,Z504⟩,(R u7 Z1130 7),Z1822,Z2462⟩,⟨⟨Z656,Z3568,Z656,Z656⟩,Z1345,(R u7 Z1965 7),(R u114 Z2677 114)⟩,⟨⟨(R u1 Z808 1),Z3727,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,(R (R u42 Z2142 42) u58 58),Z2834⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u62 (R Z3183 u58 58) 62),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1015,Z4077,Z1015,Z1015⟩,(R u42 Z1695 42),Z2382⟩,⟨⟨Z550,Z3424,Z550,Z550⟩,Z1172,Z1851,Z2484⟩,⟨⟨(R u7 Z695 7),Z3595,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1381,(R u71 Z2000 71),Z2712⟩,⟨⟨(R u114 Z884 114),Z3763,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1553,(R (R Z2219 u105 105) u123 123),Z2854⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3258 u123 123) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z4135,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,Z2401⟩,⟨⟨Z579,Z3470,Z579,Z579⟩,Z1204,Z1889,Z2594⟩,⟨⟨(R u71 Z732 71),Z3633,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1450,(R Z2035 u8 8),Z2756⟩,⟨⟨Z926,Z3803,Z926,Z926⟩,Z1576,Z2254,Z2887⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),Z3319,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u70 Z1097 70),(R Z1797 u67 67),Z2424⟩,⟨⟨Z619,Z3509,Z619,Z619⟩,(R u26 Z1274 26),(R u6 Z1924 6),Z2639⟩,⟨⟨Z772,Z3686,Z772,Z772⟩,(R u62 (R u26 Z1488 26) 62),(R u57 (R u42 Z2070 42) 57),Z2807⟩,⟨⟨Z953,Z3837,Z953,Z953⟩,Z1616,Z2302,Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u62 (R u57 Z3111 57) 62),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z996,Z3885,Z996,Z996⟩,(R u1 Z1647 1),(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨Z512,Z3378,Z512,Z512⟩,(R u71 Z1146 71),Z1826,Z2467⟩,⟨⟨(R u70 Z668 70),Z3574,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1356,(R u7 Z1973 7),(R u114 Z2685 114)⟩,⟨⟨(R u65 Z821 65),Z3737,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,Z2181,Z2838⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3229,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),(R (R Z4087 u60 60) u124 124),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2386⟩,⟨⟨Z558,Z3433,Z558,Z558⟩,Z1181,Z1863,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z703 7),Z3610,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1389 26),Z2005,Z2723⟩,⟨⟨Z900,Z3773,Z900,Z900⟩,Z1562,Z2223,Z2858⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3262 u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4153,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1774,Z2410⟩,⟨⟨Z599,Z3479,Z599,Z599⟩,(R Z1213 u72 72),(R Z1900 u69 69),Z2606⟩,⟨⟨Z745,Z3644,Z745,Z745⟩,Z1462,Z2042,(R u62 Z2767 62)⟩,⟨⟨Z933,Z3817,Z933,Z933⟩,Z1585,(R (R Z2270 u106 106) u124 124),Z2892⟩⟩,⟨⟨⟨Z477,Z3325,Z477,Z477⟩,(R u70 Z1103 70),Z1801,Z2433⟩,⟨⟨(R Z628 u69 69),Z3517,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1283 26),(R u70 Z1938 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z781,Z3707,Z781,Z781⟩,(R u26 Z1493 26),(R u57 Z2078 57),Z2813⟩,⟨⟨Z960,Z3854,Z960,Z960⟩,Z1623,Z2317,(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z3118 57),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z4036,Z1001,Z1001⟩,(R u1 Z1659 1),(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨(R Z521 u67 67),Z3385,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u71 Z1153 71),Z1833,Z2473⟩,⟨⟨(R u70 Z676 70),Z3581,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1978 7),(R Z2698 u124 124)⟩,⟨⟨Z845,Z3754,Z845,Z845⟩,Z1543,Z2192,Z2843⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3233 u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,(R (R Z4099 u60 60) u124 124),Z1035,Z1035⟩,(R (R Z1741 u66 66) u106 106),Z2390⟩,⟨⟨Z562,Z3439,Z562,Z562⟩,(R Z1189 u8 8),(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z717 71),Z3615,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1407,Z2017,Z2736⟩,⟨⟨Z907,Z3787,Z907,Z907⟩,Z1566,Z2228,Z2871⟩⟩,⟨⟨⟨Z421,Z3300,Z421,Z421⟩,⟨(R u6 Z1076 6),(R (R Z4159 u60 60) u124 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,Z2414⟩,⟨⟨(R Z606 u5 5),Z3489,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1909 6),Z2612⟩,⟨⟨Z752,Z3653,Z752,Z752⟩,(R Z1478 u125 125),Z2049,Z2782⟩,⟨⟨Z942,Z3827,Z942,Z942⟩,Z1593,Z2278,Z2900⟩⟩,⟨⟨⟨Z484,Z3333,Z484,Z484⟩,(R u7 Z1116 7),Z1806,Z2442⟩,⟨⟨(R u6 Z641 6),Z3531,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u26 Z1294 26) u58 58),(R u70 Z1946 70),Z2654⟩,⟨⟨(R Z789 u72 72),Z3713,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u62 (R u26 Z1499 26) 62),(R u42 Z2124 42),Z2818⟩,⟨⟨Z972,Z3873,Z972,Z972⟩,Z1627,(R (R Z2327 u105 105) u125 125),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314743 ok2314743)
