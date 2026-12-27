import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2368195 : Store4 := (node (node (node (node (node (lf 286739) (lf 16711622839) (lf 8265136760400524181660) (lf 3342667)) (node (lf 46731190509587) (lf 1153025970829394080) (lf 131407546245323) (lf 16912539772)) (node (lf 6375596059) (lf 15906611405) (lf 16779215058) (lf 131953878499386)) (node (lf 837765199746654370) (lf 136903762043081) (lf 141304358969569) (lf 837765199746654370))) (node (node (lf 1220741) (lf 103916399583387) (lf 123710025195735) (lf 3391851)) (node (lf 118208171548823) (lf 13490495683) (lf 15906726061) (lf 15033171985)) (node (lf 123705863954585) (lf 62128917192777) (lf 2039929) (lf 139652204838996)) (node (lf 11879702699) (lf 9150593986187708924056) (lf 3219847) (lf 11879702699))) (node (node (lf 1417373) (lf 16980091067) (lf 8265145767599913156766) (lf 3416479)) (node (lf 7969822190145161560200) (lf 12101532530700077023300) (lf 132507192090831) (lf 123155503644696)) (node (lf 12148056227) (lf 1744981) (lf 16846250171) (lf 138553498501216)) (node (lf 1974449) (lf 9224362949183415074970) (lf 3244303) (lf 1974449))) (node (node (lf 401425) (lf 12819325087) (lf 9445746397715736690848) (lf 14630821978)) (node (lf 981871590655615122) (lf 981897982156300482) (lf 62129856946281) (lf 139650057355316)) (node (lf 101166882275492) (lf 122610110881991) (lf 141304358985951) (lf 101166882275492)) (node (lf 104465954168982) (lf 105180088500219139439820828) (lf 3457325) (lf 104465954168982)))) (node (node (node (lf 1597573) (lf 12416622745) (lf 1826911) (lf 3424597)) (node (lf 46732801155093) (lf 13356277955) (lf 1126029664986939562) (lf 12080021521)) (node (lf 10671579287) (lf 7449862223) (lf 16712114357) (lf 119860189937736)) (node (lf 7315234859) (lf 136904298930389) (lf 17249067233) (lf 7315234859))) (node (node (lf 1237127) (lf 1126004373065261210) (lf 123710025162959) (lf 3441009)) (node (lf 118209782145171) (lf 14295834821) (lf 139104396091597) (lf 16107044881)) (node (lf 1335331) (lf 8265082710607389065360) (lf 140754200461496) (lf 131955757547606)) (node (lf 12819226795) (lf 1558297154291458122) (lf 3350935) (lf 12819226795))) (node (node (lf 9961593105864873607174) (lf 12685058205) (lf 1843297) (lf 3539325)) (node (lf 50031738707987) (lf 936859236700815496) (lf 16175194287) (lf 138548666662936)) (node (lf 1368103) (lf 121510599237843) (lf 208915598770268) (lf 139653681234026)) (node (lf 1387141674337476644) (lf 68725987057755) (lf 3178773) (lf 1387141674337476644))) (node (node (lf 1450129) (lf 17114325175) (lf 15839297700) (lf 16912523388)) (node (lf 6241361941) (lf 5436448837) (lf 13577312605488510795824) (lf 117659958689846)) (node (lf 101166882259080) (lf 999917878962176198) (lf 140204578824383) (lf 101166882259080)) (node (lf 1515577) (lf 123709890977949) (lf 3506485) (lf 1515577)))) (node (node (node (lf 1335443) (lf 2039993) (lf 53332690034719) (lf 3277149)) (node (lf 117108525703317) (lf 14161633475) (lf 68726792478765) (lf 12483436602)) (node (lf 14966579351) (lf 16040730831) (lf 2007221) (lf 139651399532616)) (node (lf 15906218155) (lf 136903762026649) (lf 17249050865) (lf 15906218155))) (node (node (lf 13490135177) (lf 33539064504349) (lf 140202833862815) (lf 3408249)) (node (lf 7896026202252887867526) (lf 13490512067) (lf 9298240007368015970476) (lf 16912449553)) (node (lf 11476967587) (lf 14698586323) (lf 17114833147) (lf 128657491050586)) (node (lf 16040583343) (lf 138003676373211) (lf 3383707) (lf 16040583343))) (node (node (lf 1302663) (lf 9298010295745849426076) (lf 1585320401323032608) (lf 10201636888)) (node (lf 102814874558611) (lf 58829979623499) (lf 16040943823) (lf 116560312827956)) (node (lf 1499303) (lf 119311307415701) (lf 141304224768221) (lf 138555109113976)) (node (lf 1098981675520925860) (lf 68725718605853) (lf 3244315) (lf 1098981675520925860))) (node (node (lf 10134659219) (lf 140200551866551) (lf 1949862) (lf 12214255623)) (node (lf 12684894365) (lf 13758980293) (lf 1153054011731837136) (lf 131953610063926)) (node (lf 58827831877675) (lf 999917328870719638) (lf 1153061709118423230) (lf 58827831877675)) (node (lf 66524279119897) (lf 139103053766861) (lf 3391803) (lf 66524279119897)))) (node (node (node (lf 172037) (lf 1414164371881812010) (lf 69825498701903) (lf 3440993)) (node (lf 7822230220957683957892) (lf 46734143692867) (lf 132507057873101) (lf 14362001425)) (node (lf 53328528793625) (lf 16040714439) (lf 991287) (lf 128657088397396)) (node (lf 3288719403) (lf 136903761928345) (lf 17248952545) (lf 3288719403))) (node (node (lf 1417361) (lf 68723570810925) (lf 140202699612367) (lf 3187075)) (node (lf 119309428007063) (lf 14430036163) (lf 62129856929839) (lf 98966247473176)) (node (lf 29140078338083) (lf 14430134467) (lf 17114816747) (lf 139652607492186)) (node (lf 11879702701) (lf 9224371956933029675210) (lf 3293453) (lf 11879702701))) (node (node (lf 1695903) (lf 69823216705583) (lf 141302345474265) (lf 12483338298)) (node (lf 120407194820755) (lf 129207314784459) (lf 17114718415) (lf 128654940913716)) (node (lf 11879637157) (lf 9002984002601856041108) (lf 9445872513900345131196) (lf 11879637157)) (node (lf 1499191) (lf 68725987057741) (lf 3457315) (lf 1499191))) (node (node (lf 14161207443) (lf 12685090977) (lf 1630363545496281162) (lf 14630838362)) (node (lf 14832607389) (lf 14832771277) (lf 1153054011597390000) (lf 116560715481146)) (node (lf 129205167038635) (lf 119311441764505) (lf 141304359002353) (lf 129205167038635)) (node (lf 1515703) (lf 139103322218701) (lf 3547567) (lf 1515703))))) (node (node (node (node (lf 9518817198302440767492) (lf 136901614297241) (lf 9298167940976811278492) (lf 3457357)) (node (lf 46732801122323) (lf 1153025970560958624) (lf 1126030764565946570) (lf 17046683655)) (node (lf 6375858207) (lf 1695823) (lf 16980582645) (lf 136351925076026)) (node (lf 1053937981860438178) (lf 119311441666201) (lf 17249067257) (lf 1053937981860438178))) (node (node (lf 1351813) (lf 105015911211163) (lf 123710025195727) (lf 3457387)) (node (lf 118209782161559) (lf 13758931139) (lf 16980517101) (lf 15033573472)) (node (lf 15100813471) (lf 123709085573325) (lf 206716307046456) (lf 119861129461846)) (node (lf 11879702695) (lf 1794139) (lf 3227907) (lf 11879702695))) (node (node (lf 1679517) (lf 139100906021037) (lf 9371954918371161129118) (lf 3441021)) (node (lf 1269787) (lf 12101532530700077023240) (lf 132507192090799) (lf 128653061865496)) (node (lf 12148121765) (lf 186923151433796) (lf 16846119099) (lf 139653010145376)) (node (lf 1482805) (lf 9224371956382669815962) (lf 3260687) (lf 1482805))) (node (node (lf 663569) (lf 17114325179) (lf 9445746396616225063072) (lf 15704342533)) (node (lf 981886983818403986) (lf 1053955576194228418) (lf 62129856946257) (lf 102266795671606)) (node (lf 96768164659336) (lf 119311441649815) (lf 141304358887647) (lf 96768164659336)) (node (lf 101167352037526) (lf 123709890978005) (lf 3309873) (lf 101167352037526)))) (node (node (node (lf 1204359) (lf 16711622837) (lf 53332690034775) (lf 3490133)) (node (lf 46732801187861) (lf 13624713411) (lf 1126030764498567338) (lf 12080783412)) (node (lf 12819095707) (lf 14027448523) (lf 2072821) (lf 128656283091016)) (node (lf 90673421238059478307651620) (lf 123709622493337) (lf 141304224751857) (lf 90673421238059478307651620))) (node (node (lf 1368199) (lf 9224227824150619963546) (lf 140202833862871) (lf 3457393)) (node (lf 118209782210711) (lf 14295867589) (lf 139104396091565) (lf 16107315312)) (node (lf 2885984291) (lf 8855378520966094717072) (lf 1153058410180837560) (lf 136353804124246)) (node (lf 16040452267) (lf 1558297154291458074) (lf 3416479) (lf 16040452267))) (node (node (lf 1302673) (lf 16980091061) (lf 1585320401457348688) (lf 3383707)) (node (lf 10404368998033204142098) (lf 972891882211819656) (lf 140203907735759) (lf 139648178307096)) (node (lf 12282290339) (lf 121510330785989) (lf 208915598770236) (lf 136355548954736)) (node (lf 1387141674337476628) (lf 51133398294605) (lf 3195157) (lf 1387141674337476628))) (node (node (lf 1712273) (lf 17114325167) (lf 16376168612) (lf 17046741118)) (node (lf 10537361557) (lf 6241755205) (lf 13577312604388730732592) (lf 119858981978166)) (node (lf 1400875) (lf 999917878962176150) (lf 140204578693311) (lf 1400875)) (node (lf 31339772813337) (lf 121510733455565) (lf 3211577) (lf 31339772813337)))) (node (node (node (lf 1597587) (lf 16711622809) (lf 53332690001999) (lf 3277151)) (node (lf 117110136348821) (lf 945866985711370435) (lf 68727060930637) (lf 13422960712)) (node (lf 14966841503) (lf 13893198023) (lf 16443416757) (lf 117661971955796)) (node (lf 15906250925) (lf 136904298930377) (lf 17249050849) (lf 15906250925))) (node (node (lf 7379382255801213173892) (lf 68723570860085) (lf 122610245099727) (lf 3424633)) (node (lf 7896026205551489900678) (lf 13893181639) (lf 1957999) (lf 16912621692)) (node (lf 11476983971) (lf 14295916739) (lf 16980599019) (lf 131956025983066)) (node (lf 1450033) (lf 122610245066955) (lf 3178765) (lf 1450033))) (node (node (lf 1433735) (lf 1564735) (lf 123710025212121) (lf 12080685108)) (node (lf 120407060603027) (lf 58829979639883) (lf 16040943791) (lf 117659824472116)) (node (lf 11745419427) (lf 121510330671253) (lf 139105067180221) (lf 139654620758136)) (node (lf 1098981675520925844) (lf 53332555767885) (lf 3178785) (lf 1098981675520925844))) (node (node (lf 10403094675) (lf 140200551866527) (lf 1622182) (lf 12214919222)) (node (lf 14832378013) (lf 14832738507) (lf 1153054011731837104) (lf 136351656640566)) (node (lf 58827831894059) (lf 123709622509781) (lf 1153061708313116862) (lf 58827831894059)) (node (lf 1405189058262908952) (lf 139103053766813) (lf 3522875) (lf 1405189058262908952)))) (node (node (node (lf 303109) (lf 1414164371881811994) (lf 69825498701855) (lf 3490145)) (node (lf 100615582834835) (lf 46734412128323) (lf 132507057873069) (lf 14362484822)) (node (lf 10625473221738958618640) (lf 16040845519) (lf 1040471) (lf 131955623329876)) (node (lf 4228259887) (lf 8265118743802991411352) (lf 3162371) (lf 4228259887))) (node (node (lf 1679505) (lf 68723570810909) (lf 140202699612319) (lf 3219847)) (node (lf 6789122479188201341064) (lf 14430101703) (lf 69826572574799) (lf 100065759117336)) (node (lf 1315075282931302404) (lf 14430134419) (lf 17114816731) (lf 128657893703776)) (node (lf 1450159) (lf 8191345281055680184474) (lf 3326221) (lf 1450159))) (node (node (lf 1695919) (lf 11732696719070564040734) (lf 8302034753247350751392) (lf 14227767301)) (node (lf 120409073901723) (lf 120410416439491) (lf 17114718383) (lf 131953475846196)) (node (lf 12416508069) (lf 9003002017000365523092) (lf 9445872513900345000124) (lf 12416508069)) (node (lf 4228325431) (lf 68725987057693) (lf 3195173) (lf 4228325431))) (node (node (lf 945840594210685075) (lf 855787295642878112) (lf 1630363545496281130) (lf 15704342535)) (node (lf 1302559) (lf 15906513101) (lf 2056437) (lf 119859250413626)) (node (lf 129204361715875) (lf 123709622509769) (lf 141304359002337) (lf 129204361715875)) (node (lf 12416639129) (lf 139103322218653) (lf 3342661) (lf 12416639129))))) (node (node (node (node (lf 1204357) (lf 1515701) (lf 9298154428528259072156) (lf 3375445)) (node (lf 29139004497941) (lf 1153024871049330848) (lf 1126030764565946538) (lf 10200743953)) (node (lf 10805829783) (lf 6376005711) (lf 2040053) (lf 138550948364346)) (node (lf 1417261) (lf 136903762043033) (lf 141304358904033) (lf 1417261))) (node (node (lf 1613957) (lf 855787295844155546) (lf 140202833862875) (lf 3285391)) (node (lf 100615985488019) (lf 14295802051) (lf 16175177933) (lf 15704342545)) (node (lf 15100813469) (lf 132505178595529) (lf 141303956283609) (lf 123159664394326)) (node (lf 16040468655) (lf 52233044189211) (lf 3260675) (lf 16040468655))) (node (node (lf 1679533) (lf 139100906021021) (lf 9371954918370892693662) (lf 3473789)) (node (lf 50031738724379) (lf 114912455614661) (lf 17114734831) (lf 131951596797976)) (node (lf 1417381) (lf 186923151433748) (lf 9372081034554964132026) (lf 136355146301546)) (node (lf 33538930286613) (lf 1810525) (lf 3293455) (lf 33538930286613))) (node (node (lf 1187977) (lf 12819292335) (lf 16376496324) (lf 16643981317)) (node (lf 1286173) (lf 1053962173398221003) (lf 13577312605488510992464) (lf 109963377180726)) (node (lf 101166211170440) (lf 118211661586583) (lf 141304358756543) (lf 101166211170440)) (node (lf 855785096552431766) (lf 123709890977997) (lf 3391797) (lf 855785096552431766)))) (node (node (node (lf 1335431) (lf 136901614280857) (lf 53332690034767) (lf 3359067)) (node (lf 83418980732527781374738436) (lf 14161584323) (lf 1941613) (lf 12214255633)) (node (lf 14966579355) (lf 14027448519) (lf 16980549845) (lf 131954818023496)) (node (lf 11611234469) (lf 136903762026697) (lf 141304224751841) (lf 11611234469))) (node (node (lf 1630343) (lf 1126004372998013082) (lf 123710025162911) (lf 3482023)) (node (lf 6715326495144419672198) (lf 7822338331541218279556) (lf 16980484301) (lf 16643981329)) (node (lf 1306066984232058915) (lf 8855446076609906966672) (lf 136905573990584) (lf 139652339056726)) (node (lf 12819226791) (lf 1558296054712582170) (lf 3449251) (lf 12819226791))) (node (node (lf 1433745) (lf 16980091053) (lf 1585320401457348640) (lf 1106053)) (node (lf 87421711769747) (lf 972891882211803272) (lf 140203907735727) (lf 100067638165556)) (node (lf 1368227) (lf 121510599237829) (lf 208915598639164) (lf 138554572243056)) (node (lf 1387139475112755220) (lf 68725718605909) (lf 3277077) (lf 1387139475112755220))) (node (node (lf 1204243) (lf 17114325151) (lf 16040648871) (lf 1187975)) (node (lf 12684861595) (lf 7315628109) (lf 132507192107217) (lf 123157516910646)) (node (lf 25841543503907) (lf 972895731106496662) (lf 1153061709118554334) (lf 25841543503907)) (node (lf 66524279136309) (lf 139103053766869) (lf 3227961) (lf 66524279136309)))) (node (node (node (lf 1597603) (lf 16711622809) (lf 69825498701911) (lf 3318163)) (node (lf 6641530511650192507012) (lf 1613893) (lf 68727060930605) (lf 14227767313)) (node (lf 8191210140627843104918) (lf 16040714443) (lf 1040505) (lf 119860995244116)) (node (lf 15906218149) (lf 123709622395033) (lf 17249018097) (lf 15906218149))) (node (node (lf 9887797121271134814212) (lf 68723570860077) (lf 140202699612375) (lf 3449251)) (node (lf 7896026205551422750854) (lf 14430052551) (lf 69826572574827) (lf 17046683665)) (node (lf 93469629776035) (lf 14295916691) (lf 16980599003) (lf 136354072559706)) (node (lf 62125695688749) (lf 122610245066907) (lf 3195149) (lf 62125695688749))) (node (node (lf 1695879) (lf 34638576148527) (lf 141302345490653) (lf 12214255621)) (node (lf 120409073885339) (lf 58829979607107) (lf 140203773485263) (lf 119858847760436)) (node (lf 12282290339) (lf 9003002018649834406084) (lf 141304224653533) (lf 139654889193596)) (node (lf 1098979476296204436) (lf 68725987057749) (lf 3244321) (lf 1098979476296204436))) (node (node (lf 14161191059) (lf 140200551833759) (lf 15973531814) (lf 14362001415)) (node (lf 12684861589) (lf 15906480331) (lf 1085498367919390896) (lf 138550679928886)) (node (lf 58827831861283) (lf 119311441764553) (lf 1148555359906676926) (lf 58827831861283)) (node (lf 12416639157) (lf 123709890928845) (lf 3309887) (lf 12416639157)))) (node (node (node (lf 565253) (lf 1414163272302936090) (lf 69825364451415) (lf 3514795)) (node (lf 118207768879251) (lf 46734412161093) (lf 16980484331) (lf 14630469649)) (node (lf 123705863954589) (lf 1712209) (lf 1040439) (lf 136353669906516)) (node (lf 7449485359) (lf 9150593986187843240088) (lf 3187075) (lf 7449485359))) (node (node (lf 1286277) (lf 12685107373) (lf 140202699579599) (lf 3375485)) (node (lf 7969714099905612644488) (lf 7896134315035445444742) (lf 69826572574767) (lf 116558433779736)) (node (lf 12148056227) (lf 14698569923) (lf 17114816699) (lf 131956428636256)) (node (lf 16174686383) (lf 9224371956933029675162) (lf 3162383) (lf 16174686383))) (node (node (lf 927837191354318982) (lf 12819325111) (lf 9445746397716005191840) (lf 14228168788)) (node (lf 120409073868947) (lf 129207314800843) (lf 9372026984762365821102) (lf 136351522422836)) (node (lf 11208532105) (lf 1761367) (lf 2089087) (lf 11208532105)) (node (lf 105015777091751) (lf 68725718556749) (lf 3162411) (lf 105015777091751))) (node (node (lf 1220629) (lf 1153025970829459632) (lf 1630362445917274154) (lf 16643981319)) (node (lf 6375612447) (lf 14832738501) (lf 2007251) (lf 123157785346106)) (node (lf 129205167055019) (lf 136904298930391) (lf 17249067261) (lf 129205167055019)) (node (lf 16711622839) (lf 139103053717709) (lf 3424585) (lf 16711622839))))) (node (node (node (node (lf 1335429) (lf 16711622837) (lf 9298167940976408625308) (lf 3391829)) (node (lf 46731190542357) (lf 5033730115) (lf 1071986469458493610) (lf 10201735192)) (node (lf 14966595743) (lf 6375989323) (lf 16712114389) (lf 139650460008506)) (node (lf 3020251173) (lf 123709622493385) (lf 17249067249) (lf 3020251173))) (node (node (lf 1122439) (lf 1126004373065261226) (lf 123710025195679) (lf 3408241)) (node (lf 118208171532435) (lf 13758963909) (lf 16175177901) (lf 15704662122)) (node (lf 15100813465) (lf 132506252353743) (lf 140754200461528) (lf 128657222615126)) (node (lf 11745452199) (lf 52232909840411) (lf 3326211) (lf 11745452199))) (node (node (lf 918828892453732484) (lf 12685058221) (lf 9371950412022486253726) (lf 3506557)) (node (lf 50031738740763) (lf 119310502125765) (lf 16175194319) (lf 136349643374616)) (node (lf 1482917) (lf 1531274456545656852) (lf 2072701) (lf 138554169589866)) (node (lf 31339638464533) (lf 53332555817045) (lf 3326223) (lf 31339638464533))) (node (node (lf 1319057) (lf 12819292319) (lf 16376496292) (lf 16644087928)) (node (lf 1946378261) (lf 5167996997) (lf 13577312605488510992432) (lf 116560447045686)) (node (lf 101166882275464) (lf 122609976533143) (lf 140204578824415) (lf 101166882275464)) (node (lf 104465886920854) (lf 139103322218715) (lf 3424565) (lf 104465886920854)))) (node (node (node (lf 1597575) (lf 1515673) (lf 69825498701915) (lf 3391835)) (node (lf 117108525670547) (lf 13624729795) (lf 68727060930667) (lf 12215001142)) (node (lf 12819095703) (lf 14966989007) (lf 2007253) (lf 136352864600136)) (node (lf 12684992683) (lf 119311307448473) (lf 17249050873) (lf 12684992683))) (node (node (lf 1122313) (lf 1548349) (lf 140202833862863) (lf 3252619)) (node (lf 7895918115861830975622) (lf 1630279) (lf 16980484269) (lf 16644186232)) (node (lf 11208532131) (lf 14430150867) (lf 140754200232120) (lf 123159932829786)) (node (lf 16040452263) (lf 122610379350227) (lf 3514795) (lf 16040452263))) (node (node (lf 1695889) (lf 16980091037) (lf 1585320401457250336) (lf 1187973)) (node (lf 120407194837147) (lf 1663051) (lf 17114718443) (lf 109963242962996)) (node (lf 1433767) (lf 134705007239381) (lf 1711436585126035516) (lf 139654083887216)) (node (lf 1387141674136010772) (lf 68725718605901) (lf 3162395) (lf 1387141674136010772))) (node (node (lf 1812111379) (lf 105015911309487) (lf 1949894) (lf 12080701492)) (node (lf 14832345243) (lf 100344827939109294114947140) (lf 132507191877809) (lf 128655075131446)) (node (lf 58827026571307) (lf 999917878962077846) (lf 1153061709118554302) (lf 58827026571307)) (node (lf 66524279136281) (lf 121510733455517) (lf 3359035) (lf 66524279136281)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 53332690001951) (lf 3408225)) (node (lf 7822122132367603810436) (lf 42336097181763) (lf 16175177963) (lf 14228267092)) (node (lf 1318945) (lf 14966972615) (lf 991319) (lf 123159530176596)) (node (lf 15906349229) (lf 136904298930329) (lf 17249018081) (lf 15906349229))) (node (node (lf 1286289) (lf 68723570860061) (lf 122610245099679) (lf 3473785)) (node (lf 1253401) (lf 13893165251) (lf 62129856929871) (lf 17046839422)) (node (lf 1351717) (lf 14698602707) (lf 16980598971) (lf 138553095848026)) (node (lf 1369121227842879504) (lf 120410684874907) (lf 3260685) (lf 1369121227842879504))) (node (node (lf 1433759) (lf 69823216705591) (lf 123710025113761) (lf 12214902838)) (node (lf 102815008776339) (lf 12175256455500821782594) (lf 140203773485231) (lf 123157382692916)) (node (lf 12282355879) (lf 9003002018649834406036) (lf 9445872513900345131228) (lf 12282355879)) (node (lf 1098981675319459988) (lf 53332555767837) (lf 3277089) (lf 1098981675319459988))) (node (node (lf 10403111059) (lf 12819341497) (lf 66528037642313) (lf 14362402902)) (node (lf 14832345237) (lf 14027432133) (lf 1153054011731607728) (lf 139650191573046)) (node (lf 10994736874783114616866) (lf 136903762043093) (lf 141304359002361) (lf 10994736874783114616866)) (node (lf 136901614297269) (lf 123709890928797) (lf 3350935) (lf 136901614297269)))) (node (node (node (lf 1122437) (lf 1414164371814563866) (lf 105785658223678075989245982) (lf 3359083)) (node (lf 100615985504407) (lf 11953832472922519257092) (lf 15906726093) (lf 14630920282)) (node (lf 10805829785) (lf 62128917192783) (lf 712759) (lf 138552693194836)) (node (lf 4228243499) (lf 9150593986187843141784) (lf 3195139) (lf 4228243499))) (node (node (lf 1679493) (lf 12685107357) (lf 140202699579551) (lf 3391869)) (node (lf 7969822190145161576584) (lf 1646665) (lf 16175194347) (lf 119856968712216)) (node (lf 1351843) (lf 14698569875) (lf 16846250203) (lf 136354475212896)) (node (lf 1450157) (lf 9224371956933029609626) (lf 3211535) (lf 1450157))) (node (node (lf 270353) (lf 12819325103) (lf 9445746397716005126304) (lf 14362386518)) (node (lf 837756402579759250) (lf 129207314768067) (lf 1974385) (lf 138550545711156)) (node (lf 828759099600830600) (lf 119311441748119) (lf 141304358985967) (lf 828759099600830600)) (node (lf 104465954168998) (lf 68725718556701) (lf 3309867) (lf 104465954168998))) (node (node (lf 46730922074131) (lf 1153025970829459616) (lf 138004750246123) (lf 16644104312)) (node (lf 4228112411) (lf 15906480325) (lf 2056403) (lf 128655343566906)) (node (lf 129205167022243) (lf 123709622509721) (lf 141304358969585) (lf 129205167022243)) (node (lf 12416639129) (lf 139103053717661) (lf 3457353) (lf 12416639129))))))
set_option maxRecDepth 524288 in
private def p2368195 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc215843508061434229c5310a0101e6197850080eb00ec01b807500f210ac21a840087631e3434741f780d601a4251859109f101e601d803703ee10041d88075066e1ddc03c43af81120732165c321089507de03c845308aa209c0fb86ae84ef1a4c0358065056a0b2a106c06700ca07a40f8820c849701a403381e90f15083634380a3017d01e603a803b006e101c210840480eb013c025807500f2111203ac03b006e01d42038425080901d6285820d00ea140203cc45300f10836027804b007600dc1d884050a62111a03cc079016b20943574079809e012c01d803700f211542228577080d01e634d807900ce02d40348039006e14ac28485030a3e1a3c14287dd04a102d634d851f0b5501e6027804b0cda00ec01b820d088a101c41286af0aee140c03c852b016a07f4059420d8d3620b422a869b007600dc28d86b7084a10140fbc5030a4d02d60338065006e193c05a809b0406026406040b580ce0194025866d016a01c410a80c080f301e40338065009619b40fb80b3041203020fbc1f50a221ffa03cc69b009619b403880b50fa620b203ac69b009e012c01d8037075e101422384010af601d403c85170a3e16ac357407980d2019c1424075875e00ec01b840108a61014025804f088e15ec34b83c500d2019c13b80750d0e0a0c117807904961a2a05ec5170a3e1abc0fb868e80f302241a2879f03d2072a03ac06700ca012c336820d00ea02f4060807903fe02d2106c69b041a20b213bc69b04ee20b203ac0370c9e01d404c42778a0609dc295478d80d201942dac201103116ce19f80de8b5707f434744eb864213aa2cfc06900ce147c28d868f0d6e09a42c1828282bf01a4032815102bd167631d859e8af316d4024452580d2019c0f68822873b01ac03485790f190046285801081c316cc01a40118b3a141435788270d4e1acc29283410d460f542d586930a0a1abc288868b104213f427d804f009a012c01d8039006e20cc343839d03e2022441a822f04661a4413182270452060c008801501c20b8c21a83b8906b15342d6c6430b5a179c0e54833870620922d5c5050d5e1444345806900ce20cc31885ab0c7e15242a6848f045e08cc35586910a2a1adc2c38263050120ce288868b0a0a1abc41984770d56209c0358069098a161c27b48338a4607b428a868f0d6e09a4418c151101d20be1cc8687103f02241a24525903e149441586ae905b145c357482b8b12209a40fc81f0a0a1aba40fc81f0b3b143c34b459b8b3a166a40fc82100d6019c22f86a70d66207c1e6869f0842209628b869a903f01ac034881f10492086359803b006e0f141a78697080e116441048298a221a2a411c8230d1d16be04486470b5e0d12413c5150d6d208641088258a0a1444357868b0a92190c2d686090a2e0d1434d808906fe1a1a411c26905052086353806b00d2207e246848f09f21aaa219c53f066e10ca40ec17102ea0eac1d480c501920b54168876a903707e440cc15102cd1e9612787a4902f0bec17b8464902b054c2394813899220460a98470901f07e40ef480d901a0fe61fc84ad0aad20363b485570ab20fec3d247fb85761fea405c38107261c92404c4c909ed201e033806b0d361a8c1be8460849b093425684af0eda011c127855a849b155c2ac824d0ed9201639683770e411db61f9876c900709ac2668572864b132c19284f6900309a4298857085670acc23747ff828e07523fec14702d11d5e28887568bff18b42ff47fb898e11ba3fcc48d08c91fde19885008feb1314238420d8a12083429547f3870a1fc6282852c8fdf0e1429645c7828e119a2d4c0490b52171a3f6c23304351fae0fe852c8fa30cdc3e847e98c0e190430b47e78a7e14023f2c0dd04591f8e252804689571d7c2a644a9895212aa3afc75f0bcd1f863af86088fbf141c1c6852c8fbb09740f047db82a211c23ecc43d0faf13642b647d5856a11ba0d6c1ad00b91f4e0fb85090a55179632085e48fa310841b544ab8956011a3e7c2b506d91f362d686328b9f18e42e747cb886a0ef23e4c5030b1e14a23e3c1c1050510ce21982dd07851f161bb85268f87084429447ad82a21eb23e0c6410c7d1efe1be87bd8b2e149a3ddc50706ee14b23dcc15103c51ede2838377042214b23dac2070a511ece284820b0f63160c29441e584d207923d7c32f06e610ac1b547ad83f207923d5c2df07851ea60e081668f4f128c27c47a5849a011a2d7c5af0c151e8e28285288f4307343cfc60b0c3a17a23cec6410c0d1e6e284820b0a5918a631986350c511e6621a83708f2f0f242a647958bfe18b431b45ef83fa14a22d8c5b10bdd1e4e2be85568f230aa4166478f8b2a14a23c6c4c509ed1e2e12582848f130ad42394787846607223c2c32f06ee0daa3c1c46b08ce0bfc156477d86321df23c0c4db063201723bfc17f0915187e325861e8efb06c402e457f8afe15b23bdc57d0ad91de62be85708eef142c28047758d82022436b47638ec6000a3b9c2630ae91dc606e83bc8edf0cfc19e80168edb0fc402345bf890a122c0cb82f5008d16d62df85a1806a16842da459b8b36000a3b5c003006a166c31c85b28ed312bc023476785ba10e41dc4765856a0da23b1c0490b3e18ec2df47618b7e01223afc5ad0c851d7614584828eb70534239475982a211ca3abc14708d5) (ReplayFast.packedGroup 6 0x5a015c02b002d015602a8016805300a400b40358bee00d2001c5f70005012630a80488b6f18942db45a78c4a169a2d2c6250b49168e31785a28bc318bc2f645db8c76176a2e5c63b0b95177631c85dc8bb3190430745c58c8217c22e1c64b0c1916ee2fc85f285df18b4177418b8c5a062a096c62d02590bbe30182ee831717840c5412d8bb204b2024c5c5009116de2e18048806b16ec01a45a78b6e00d2001c5a7000516962d280028b47168c00147678a821dfa2dfc5410b7d027e0fd809e8c1714243da41b78b0e200a09dc02d0f01046e02f811a811b0064046406180c206da00dc01b02750a7e00e829e8b1b14fc3b3453380d61632196c5070a650af601682bc865301ac194432b80d60cb204cc06b065502560108094812f008404b403380420262013c02700650ab6016877c815b00a405640af805202ba059c029016502c601480b0804b009415643ed85e20fb2304c60b0c1120e615d8474861f0c6c18784f689cf06cc27347138a361c4a311c62d0c4505760ae82c88c6b13ec3e145e78c6a179a310c6410c41126e186846e8933126424d804688b311640244837885615c2417c3db04761532416c131044d16e601a86150b71208e247854a90430f2438a481b84221e8a406c4f305f613da083c107050516762ce8002900f142c40647ff8266089a3f1c2af08dd1e9e1e485488f2b12cc2ba479189fe0daa3c1c2f509611dde1c087f08edf10d42ba46fb8f82189a374c2a708c916fe116822701da16fa253c4a70fc51a460a881de8c7f18fc28e851f0e5918fe374851b0ded187628b85190dd10ffe0aa81e687fb0ffc1fe8046813f099c04f81e08c1714ec2a187068c131ce429e86fa8bd31e0c2dec02508d5163617d83288b0304fc23341ad805606b22aac021004a0d62299c32f06ee0d5a148c3bd077e0a4417144598c7216f21f6c28b05c5092e010802506b507de2be824a839b09c40f340bd8aee14ca008c0110a0a07dc2bd864f0cda02f4359849d08ce0734267882c839b14fc23881cd0a0102f60088505017a07dc29f80370076151c3fb840687cf0e342aa40bd8af601d400881f70a7e02f4416434d8a921f841a1434b8c6a18220eec5050a0102f62c0834a8023004405e81dd00ea01ac0338037007611842938507080d07762bd858310590736097876e817b15ec28181cd0a4d00460ee8595006e00ec05e81dd08b2101c1a68011007212c423241dd817a004401c803b0a52077425880370c9e00ec1f384070726119423382ad0512056c23943e7869a11920eec06b00d213dc26286b70a3615ea05ec7a70af602f40e6c577105902f62bd80110a5202f41e280750af607dc29a83e707da1a5c008852903d20d74026804f0d16084c343839b011220bc305861d0bd2073423582c708e611bc26e857103ba208a0e6c137039915ee31986af0af6140c0fb8535041a1a6a2bdc57b0c661abc34d803700760ddc1be84068af707dc31986af0af61a3c34d83370b1a141c280851d0a761ada2c6c0750c661abc0358067006e00ec2c684068af718cc35780750af611242cb88068af71a6c31986af006e00ec2bd84068bfb18d42fe463380d2019440d87fe88ab0dd422a46318a1e140209ec13d0d56131403a81f7027a1aac29d834f8b0e15b20afc2690ae904f60fb8337078a04f40af83ed06f20dd435986870d2611dc1a786a707c6190c28a86350d6e18cc29d852303e220821a7c1f702be04f41a78607866e1f9a13bc7950581083619b850082bf07dc19b87770d2e04f40fb8337006e00ec1e2840706f60dfc349868702be14ec413415f904211dc0f880890a4618c43208607068904f63ff807503ee0cdc1b580a906d21e4435982770c9e19b41e282b9002e055409e85230c62190431f83e30d4e14fc414868b088e1a440bf813f026904f60f4820d0d1604f40af48298a221402410c8290a011ff6107827a8f2307dc19b87778a6a1dda1a5c4cf0ad909de23b82768693053423841f7869207dc01b803b0696100a315c06900ca08143fe458d8b2e11822a8c25303bd0d2e03a806b00ce11842a886b70a2a0d2a2a8c07500d6019c2c484608697165c35741f783ee15f41a5845283ef0d2c35781f700ea15422aac06b00ca1e422a8c5150d6e14ce298856c880318b4315434b8a160d2401b803b0a4e15442aa858d08020d2c285846483ef142c1a48037007607dc41086af106e20e429984650a4e1634200834b8696140241cc50b009a013c26e85770a4d20de28585550a4d20ce09b8466904b0cbc1b4434980ea00dc01d8349089211641d8869b100e0dcc357882108090ec628b86af0a3e0ec22e0c517104a1aba292c5c10091092e0f4852504961a2a1a4c037007610041a484028f4f162c03580690f4d20b628d86b6904b1f4c411c51f0d1d208628a86b700ea1d943ffc5190d1d0d261a486b70ffe200628d869a8fff0ddc229c6b70a2a1aba1a4c349069e114a1cec477073a1aaa3b2c57d1001186e30e861a88ab0cbc3b243e3891e152203ac07507c61abc3e9868f08aa1fae28f869a8fa7160c034806704d207f41414447846615321f1c455104901d622a8075009e012c22283e3088d1e2e28387c48b57094c14145918a82140222ac4550d6e01d428a851d0d5e1a3c2bdc50706ee1faa286c7c10c2d115603a832f0076)) (q (ReplayFast.packedGroup 6 0x1adc28a86af0f1a216a433c2330a951e6e287804f00221e6c1ad82a510cb17b415e875a8f37143c01b879b07220d443ab80948f3700dc296879b10c7085404a4785865a01c43c24861842a14b2164c3e705920ad405a485d8a7a14023ccc3370f311f2e0a581de8a6f098c2b7448586760ce42f642e1809a00e4027803b0a72133c242848308e211bc147814d0cf20af42f682e1066e03743e5429d87aa1522060c5370a0102fe29f863080cf0f7414e83428067019c0328037018202fc03880328b830ea42a482cf091a120a03ac07510ba170435b485f84d215c242ec51b00e91b5619f80dd0a860ef203ac69b0daa1abc2cb8074905715243fcc2950ff11b5641586d5104d216e28e868e860b0c1418484e4889b0b7c1dc411982321132164c06b00ca0aa4164434d891e0d3242cc3d507c501d61be80748dab1a6c21586d483ff01a4032815103fe059a42bc2bd08dd058e0a6816283ab14440ea81d108ce11ac07a82ff032e011a42ac5490a9a124c11b80e090a70cbc283837706a9214621a82e0909f0c0407c8046848b14dc2ad8557048a12a2425c14f08e1211e298857d0fb2210c3e8843f108b09b42b848438afa14c4420c4db100f09ac2b747d18d1e0034005800f0c051e96238846f0562055401640af83be078c08780ae800b0014421479f800a2102231c00508c51db600288468ed70014422464f800a193a257c005095d19be002866e8ce7001433945bf800a16fa029c00500a5078600281e080a300140284029800a00a202ac00500a900ae002802a8c2b001430a402d800a00b21fec00507f9129e00284a68933001424c44a9800a12a2126c00504991836002860c8ebf00143d2466b800a1db2023c005008d199e07c80ef0455197e17882e08c1f0014307418d831a060232ec415089514ae2cb852a8cb31d7c3c346578a82134c4254651821202ba2fcc0ab03cd17ce19384f082cb0f541a1402384d21a4200fc3b90636120a002c023000a007c0fc815102c917c6051837f0fa116b602b80ae8aab0a643b5452f879a1532202c3cd06890d6629b855a85af165c40d40b98b2a14ba02ec5ad0a9500fe11c88068043140c004c58f0f85001e108852e800b0014335851d0cad001632b8405000a09ac136805d087a00fa002c005000e0024010865706b213ec05c856e850f0a1c16b44058042101432b44ef8a760ef2202c359000e001400484fb0ada02e62c184048043195c0048007000a214401080b9080b14642fb424b88760ee205cc26d0b0615c421f803e807b160c3e140218cae0024003800509f613fc298853d0abe14ec2fc86590be200f4125865d01720d7428c86670ca200842f981eb01c702243cf40218042008c42740b98cae00fe28f865e807b14ec01e80050a7a038c2b3855f0a6213fc27d885104da016401f8123022a214c05880b9080a0e2c2aa40b988be11741ca80b9013213bc14148538a7614c42b3855f007a00fc429840508be11741bd84c50131214e27f84fb06e61552428c4db09b20172427c20703a9213620582ca909705f4242484984c6160c2b8482186e62082423c4a1093e011a0c7c229031e08b22e3c5110b8d21160a384a1093e07440ea80f5008d210e27e84fb077a0f0c07c82f3008d1e7e11983cd03961e7c1a248378b1220da3bfc5950efd2106006800f005120fe25f84708a570e24295483d85561192324c071012904ae095818702ed16ee2dd864890770324062808c8ed3049c22e43fb87f6156a36ac06700d615ec22f4463895a1da203ac6d500ce01ac03a846290430cbc1ab46d580ce01ac230423184621b5240bc235100f12542a548038552143c23247e987321fc23afc75f088d1f3e223850d0895043608683b88f6b0cfc280410d821a0f02075c11b0b6e175a039c0eb00e602523d0c2350a96062410c468b8d16002c007800d0be518461ea882087c30f842d386108f0300342fb477f8a0a17ba295c1fd0a0e14aa3bec71d0662143c1ab47138a1e0aa41aa46d58116073a22cc08306890a6e22c829b0ec11a7e36c84b50db512be29a855b0ab212bc3b6429b81c20a6c2ce46818e7a12d439d467f8a0a11bc15c85e88cf304cc0c0467787061f3a337c155057619ca14dc29b0685194632f8651042619ba339c00f001600aa337c3850a5519b604487a1103d0ca640b83288cd31fa41a1466186320af2329c0c90ed5113e031805f089d193e3d285588c9b1a7c007800b001a17c2001c29f000617ea325c5c30c3e207423d46418e261c8231dc11b0b4e175a31cc6d508161b4a20ec6390c761cbc20e87248c77103c20a87228c731d0c396840b0e7118be39f83c90e6918b621e843f001d16fe0bf85be83a7144c049824903a518963a183c90e71100e0a98474849700fc01e840304951856016802906d902ce08880b28b7b1cec1e4873086b3008c2de41e180aa014422240f786b203dc1aa40a981520782307c02d005611d20c8c4830322122a306c593100d005e32f80168c07195c30145f98cd217e22fbc6670bed17ce32985f28be319842f8405d8c9e01722f6c64f0bd9009e00f802680bb193402e400f801e0172006c00d00b9002e005805c802f19dc00b46038ce6005a2fcc681002d17de33f80168be719bc00b45f18cf2005a2f6c66d002d014e029801680a3014400b402d805a) (q (ReplayFast.packedGroup 6 0xb02329c36906d60aec05082408beb146433985150dee0c1626d884a84b7040c18280490bea096a13ac5390ae9079e0628652836f1464339861d0a2a1bdc0f3866b036e09b43fd87d083cf1464339861d0a2a1bdc21f843d00ea1f420abc5730cfe079c13a81568d2308cc43385bb04351a3e1e3881e8d1705443c44687857200b233fc0ab0ca119e60b3847284bb097411440a3814607ec3dc467383f219be0a8818d831a20c213ac43f015609d402b83ff08da158c1b8833b00a119ae26285870ae519a60fa86908b3f0ae415d800b0059005e007800b001a005a0abc1570b3e0dc2330c53b0edd194626c84db0481158e2b1833906e1193e3ab86e0875b1bb41b9861c85b3109c16c40f78a1e03da124c3cd0759091e1248247008d193627f848b032201aa057c0af029600aa060c503018118de1c487bc8c6b11c433084728c6705ec006462d829a04d211fc4db0add08f611f823d008d18ae16885788c53053423a4223865e088c239833308e20c6415e8335002e184627e860d855204fc2354223865e0cd4199814d002d0606111818080230044427424580220912002c0110009118e00884628bef00443b645ed80221daa2dfc0110c9d12be00884ae8b3f0044337457b802216fa006c0110019002e008800a801f00440074563802218b2253c011094d1266008849889530044254424d802209322b0c0110c19155e008875e89f30044335413b802204ea013c011004d0ab600882ac808f004402344858a1614143a843eb80220fbc1f5804688c306540eb44538022003c3c044438a7e120a1fec01107fa10fc21e800a87fb004421f843d001a18b42fb43f580220ff425841d58022051c0ea42f988ba118417c8098831b00440f18473031a11c21f3c48f07c61bec27243b1862a03be19b83c30f320ee404bc0ef00ed01c6038836b065e0cec04b407180e202b20d4c01107ea0fdc02340b1816204520c0c1a9030103de00882a90e26119423580f70602065402340b9842202e216cc01105b2011c1f480cf07790e7626d857480ef042403b4359879a15220f7c1ef0d990d560938460865b029c02842e182ae11c2166c11308e211bc18b803a85930bcc17142bf8816112a06fc3c3077203bc06f42b38082101a03bc07701bd0a360088571031a15b2120c01100161e7a0ffc6110e2e0f3439741f7887a13542b641ad89ae15ba0c6c10f0559059e0d78037802200da0a0c02b0052079a098c50f026103ae02f80ea827b1f5433f4131894a20f203ac4c9109501ae0d3867880d304c40c6406585660132027c0770ca10136008800b001e0034307404b8dea140c379403b802206b201bc00d0ce5004631986af009e0134025862b0d1600dc01d868703d61a3c3e986b700221a4c0f48777100100ee01b81e900221a4c31987e90d5d00e61208358806f004434986330d5e0f9c34b821100d201940b48137009e0134025862b0d16141403a86a30f86163c3f486b30d0e0f5433640138a1e0aa41ad4011859a0afc0268039009e00ec09e850505c207dc012801103fe059c25884dd0b1e1f1442b4011827a01ac03480110b2a13e2008c13d00221aac01b86a700261acc2c786350281004e2478012806f0b3401d82bf03ee009409e850508ce0a3401b41418b1e058a01bc011006e17b40a082c906ee0cb443187f0851b01d417082cd00760afc0fb80250d6e04f428280110096013c19a85010a7e110c3c2880083ef01d435182cd054a1a5c14682e10d6e04f42828295009a012c02783550b2a163c35586b30642004c1ea848f0d4e140429f864d0cd207da1aac81b02790b8609e82778b06206a0fbc40f0792112a09ec6af04ee1acc413850b00ea1a8c1668295073a07dc1aa813d03fe0b8435584b30642148c31b85ff0fc60b021aac5170af50b8603a86a3091a07fc355832109ca18a429142778d5e01ac0348013091a114c13b82cd0026123424786a70a72013c01d85190a2e1a3c34d8269099e15d4241875d10a10b36166850b0d66004c24685050d5e01ac03482e10d5613e42c3882685c30b3428286af0a161acc009848f0d4e12341d8857b057e0b8441342cd87621a6c23281ff0d560b34357847700ea1a8c19080390076059c25886a7091a11ac1aa86370802139425984b508e21adc0978531090a14021aac4770a4614540fb86b6859b1e34347803d0a3a1ada164c04f002a04bc15e847284ef1aac26284f482cf123424e816683ff1234251816780261aca0b1c50b0aad04f62988792816b0e0c1664033825e11aa009c62b009e0134025868b00261a5c03a86a307aa02d4357813d103e1a1c10980330b3e0e1434d413d80261a5c03a86a307aa0d2c3218548816b004c34b80750d46013c026804b0d160f542a4864306961464347881f03fe1a1a02ec23300b9025604481eb0395004e164885b02c6004c15283330eae059c35780b50a1e00dc09e835506b60de404a41678022214c3cd416390b60b240b381510d1e1fac164885b02ce054434781630bda2194287835d0af609dc28c86ae84ef1e143e285610a01059e0b185ed0d26143c2a380750d4601a40328039009e00ec0b3847108e607a426784c5055e0af435584b106ba0c84232857b052a158c357847704ee148a2b1c7850ac61f120b1c06900ca04fc0b14865809e0cd4197886490b7) (ReplayFast.packedGroup 6 0x14442f641918a7e06421fac43107f5001627d80048067142c01943f186020fd20fbc53903ed0b9e29a83f082ff15040bf424d8a160932143c2e7050d12be28584ae85170a2c32f4011832e004230ec81f0896114420b811a87af022c1eb834485b7125c16d417780de05da272c46509ca119a30ac33d0bd1180e17a84648bff0bf423245f586421f3a2d7c5af088d1396012848989ca01a424445b3842a1fa2256c12f00550fc625683f102c5025e1dc80970785159629d877a89df09ac136845281db03b4023444d8dce1b3440f86ba87f7162442243e98bee12041f480cf02dd0ec629d83190761053e22683fb029d064616e81908283010c180814089d709ac2b943bf8a7609cc0288049867e0122140c4ef0e8d0496092845e84bf083c141409d813a00a20c0c53b0aca06041e140af866e0cf419f80ae82830ee42d983be815308f412f828080c707e43e580a90281017e031805f08a105e611e8178850b152443384ea844f083c093828482f314fc114822701aa05e402343dd87be0f74070409b813600a22f1c6d103da1b9a1f5c2330431090e11e825c81f3090c0b1404981ba01240c7822907860fac1f280f905e6101a002c18f000a08a2229c00b08a5115619e833f00a1110e333840687cb0f9422a42db85ba130422142b385b6003a022c0450565158e19e800f01b60f0a115c23d045515862118427001d148e37683d50dcd13be277873a8a331ca428bc51f0de1007e29f833d021a007c272800e8a2b036c116405380a60154028835e82ff05fc11644ef87aa1c621dac3b5045913ae38286fd07aa1be208bc1170ea5007e29f82dd003d139e29f82dd08460ee20bbc21d0436067c0bb444f889e1a82201c04d0806183a272c4830356122223ac1ed03e21aea0a7c701088e1b6a0a5c4db029e11d20a1c143029511de119821c848713e412184ae88ab0fa4023444d888e1b6c1f186d887f70f8c37f424d8a7615f412643558b120d521f3c543041906de38187450ea21d2c0db86dc877715341ea871910461c6a1d6c7070eaa1b8413d886686cb00bc1b1c19d0ea50d7e26e804c85871a7c370402585e20a2c01242a18e061d143a586dd091e1a42146c21b0e0509ee3a4848f0e9d09d614482bc84b70cf419f8054849700bc3a982238a361caa07dc0fb0ea1074619e833f00a506de2478866833b00bc28e86f282df0eec27f83be8297144c0e840fb81f61d2a09ac74302ca1c8207dc7450e3a03ec39f41178e56105439f4109829604d207dc3d5069902ee01786f3015b147c39540a78086011412840618a7e0cf42264049867e1dc2019c59307f61582017c6730a3219c434685f5036e145430e86f10dee00cc01786e708aa1b9423b80a701f602b437a816f064209b409486ef091e02ec29e853b0dc61bac3d383c90c86191431e86470f9a10042d8861b0a4613ac272844b08a207a40d9819d096e096c08b827b009208bc2f1821902e2018205dc1b70de202b437a85150dee17d430e8033014e05bc13681290dde123c01786e708aa1b9428b8223021202ec2ba87a707c6189c25986eb078a188423c82cf049505be2fa861d0a2a1bdc019802f0dce06dc053805908aa1bb41d687af020a162417c4129899e09d2084c0a7036e1bc430e85f50a2a1bdc019802f0dce11543728645080202ec37686970f5e162414640bb88ee0c84136879509c9029e30e85f50a2a1bdc019802f0dce145c11187d10576158c1b84033887a10fc3e8402f8a2a1bdc30e85f500660aec3e8826d014e187401982b50dca06dc37884770bea0aec3e882af0682145437b8521015a1bd4084836b025214e429d86ef0dd6123c1e685490c8619141a585fd0f9a1004202852300fa07a40178589024615cc14184b309cd00be37286ed07420c8408f80bb005e0b0a094c575106e12cc26786ed0dde0f5419083e682130ad437282af068213f427f83370aea20dc0ff84b3099e1bb4377832107c617fc32240ad8a2a1bdc423861c814f187428a86f7014e211c37a40a78bea187401982bb0fa2028405382b906c60d9430a8109056a06dc37885150dee0a8405683450c0a0d2c0a6861f0c860d7c23840ad8d760d0404486cd0a2219fa019c5150dee1874019836906de0ce419d8029015a02843288628815b187428a86f7108e1bd40198369066e1bac1e6833b06de0ce4014812909fe06dc37886710d1a195435d80ad01f609b42ba84b3099e1bbc24783e30c8619141a58623068a11ec23c807f010e0b4c16882d50b3a166c3b0816f01c10a861e283cd09de1baa019c61d0a2a1bdc01985630d261d6c150435f8966133c377848f07c611e41e283cd059e0eec37542a18a2a1bdc30e88470dea180c2b1826d06be06dc37883410a4200a423784b3099e1bbc247869b106e1bb41d083d505420f8c1498645059e1a8e31184788d371bbc37a86f109f614ec37583cd069a0a542358465052605143c146038a2a1bdc30e80a10ac719442374033836e1bc430e85150dee0d042fa852106e2158c27e833b0c0600cc1c1867e8067211c37a87990dd60f341b8833b0ac6180c27f84fd068200cc13687d109b21f643ea8589074100ce42386f50aea133c377834d08e60a5401946978ce6187428a85190dee1bb421583ad10491a4e19d80a706e119fe09f85e88bff10042ff84e50ff2)))) (q (q (ReplayFast.packedGroup 6 0x1de02682bb00a701340aa81a5005e114c04f86610966063438e800b000a14ec02980ef059e1d1439f8751031e1d2c42c848f0d461912029c04d02aa06940178453013e198425987450e7e063438e800b0ea2001419b853b031e11b415a82b90e961c3c03b824110b2123c190836b01b219141d08687080213a40d9820f027e0582005c15500a603ec0058053800a01340aa853b00a60ec43bd4053805e0554026853b034a114c04f8778800b00bc0d2815500a6001406d81dc82bf0ec4237400b82aa06940268337001609b4094409f866e14ec087810b04121e62005c00b06e1013604f804d02be0b7426a853b032206ae245806b08e1057e04f81a502aa057a0c0c81707ba0fe20afc129099e06aa07dc4d50ac9036e26a85ec809b055404f81a50099014e0aa822c809b14ec09484cf04e615b402682dd00a606440c0409f831a06940aa853b049a00bc39f871d0ea20f5400287030176057c26c8453047a1b742d7809f0d8d001629d824d02aa098c017818d034a063c2ba80fb09b20a5422980db000908f613486688457003c1154005800a08f42328195075d08f60028290845b15f429d8510834b055429d81a482ab0c1421c843b02aa08ae005851481e309f4141823d048e065c0788250841308241e142298022118206fc05905ba037a0f7c47503de1ae2104c313051e0902101c2eb05d2112a0d0c2b1052501a60d0806883c309ac26b857283bb0efc22941d18a1e119a0d8c38b0ed106be10481d4835709b402641a7862a0fb423280410aad0696135839c834717d436e418f898a0d3a0c6c53b066218c204bc11f0ff901de04b82e30482010c03b417f851e11ba0bcc4c50afd055621c843b001d054e1c8858a820f14ec21c87d68153160c29d843b108900e6269884a806f0af40b3402d82a208040c6401789a6122a003c543000e005c21d8848802f001c2a1858304c6212411f84350872005c28f8036800f00e40038427005a10dc083405780ae05e2003c02d0b2a00e40be8167015211141b08006815305f4054800d02a902a626481bd1012203422b80a8805b00e401680db0226054c0bf845502a614142c84153807200b408980db00ae150c0bc805700b213740a9402d8072063c0ee833d067e0cdc01681e100a61112016c4230076059c2018423005a05520c7c0390a8605f41af803b01ba0ed40ee417d862e0c6c2374179831e08b2016c54309a605f4245860105be00b20aac4270ac2002c01540f9834a068c23840dd834e06ac23840c184061c6a058c45d0e4100e601c81dd09fa165c3e140558e1a12d43854051858a116a01cc03900a20534301405385ba13443b3405180720c5401c825b00a2150c1dc83c3008a035406e804700aa0a8c15b829280a3096c06040398072098401dc16700760ab423840498362137201cc5430072012419b87fb00a2204c280800d01b60012024c03900a6012405884c70c0611bc15b814d00a902c602980490a8616540288813001a036c00282290bde14a41098279016101462ca805300920144015833d01f201141158167001e0ac40de84c90a6503e62a183b9077a036c0b3828f00590146024854300a216b425f8499009a183c06a81d10f55014e28180f8807300e419b81dc8073150c01080490072014c02d80450a0a180c0aa83af08ce119409782fd0306110a0aac4d10af611bc15b860e80a700e401080450092150c02983af0a0a119c23281af05120bf4016823d1059014e01085ad093e05e201cc5430daa00e430f82b300a6150c15986d50a0a180c18a84ad0ffe185423582a7047900e60ee833d0daa00e402984fd05e2055431f43ff812a1b0201cc1dd00721b540288403067a0ffa0eec54303b9188628d8726805700ac01684728073140c2c7803886e3003c00683708567016c02c833d05660ee230fc6d509a201842bd80548b5b01240288657001e145600683ff805a0ffa0d7c47308de06bc26e44038af6134c00643ff8cf2100a101c4b50e31077e340874282a7150c23881530266145402641558f4a05541ff81df09ba080c2d6416788e6059c23742f1857a0bc42f44315862a0c4c23746158a861b541dc833d095a1852301c471063211ca178c4ad08e50a460b7829105e2180a300c5430fc916a601381688aaf065423282f5008d0656235819508c901462ab80db009205fc028455780ae01642ab458b842a1fc2288c2630ae112a604481ce87e7198c33d86a50af10ebe18084b086e300b4014837085e707ac1d742c984221e3a115c54300b2015c06d80510a22060c179822a848b0e0429640f98b1603e412283f309510a1e10a87ee84830f0c16483bc828b0514233404180860104258420b841607520e6c413082e16a4300828708f100de01b8241039a1f420c0c48b04b606020c7c18f030503e62a180f8877f09cc06d817f00ae10ec2ab83be8b270e64430455785be14420b2c3d50f3a1f044158164861f16640de8497098613ca083c5950422070418784450226041a299c4f70a6613ca0d6c26b0359117640f86ca872b147c37b432b85f60caa090c395024211721fcc81710a901262a1804881df14ec077401f85be007a019c50b0b2600cc1fc85568bdb14f43b945bf8a1616fa1f4c42707d1158e133880e8a23150c2b142d98a7e0b6215fc3c7057d03be21a80ee87f7) (q (ReplayFast.packedGroup 6 0x1d4429c8745091e001410785490c7a16c4321834b0e6a1c740aa80df042e199433e86ad0202040c20882a10e7e050c10f870f02e205d403f804482ab19cc05d414389fe0ad41bd825e80c71574339836280931f6c3ac806306320122097c4fb028e1d5c2e383510556075c2a981970961047627f805902aa0cb2086c029019a01ea06fc70301be1cac29e851b0ea5037e38180df0a8214f40a8806304de074a07dc37501ed03ce1ba84ff01ed037e381853d06c503562bb85310add015e06a805681af0ce413040d3899e050a068c33301a500ae068802a819b033401540d581ae00aa069c335005501b6036802a819f07f40ee40bf8d7a1afc29786c880d70be4362400f8a72160c0d6800f03ee09e2007c539001d0036102800c80a3056c3a1403986621f9a006c00d066202fa006c49d001a0354017805100721d44381873f0dba1c7436383d50b5d0186055806280730034028850500a600e4303839a8073014c1c08005094203540308039045618fc0a8856280c314fc16e84d100d6180a028c02f093a125c006853f091a01840288751090a033a028c49d016e001424b800d01aa0e8c2fb80e5091a0a1432186470696179c30d80510d061d3c3a987070e86056c3908505057a164c39681350e22116414a8321059611ac30e8451082e104c09b85d30baa03ac3c385cf0bc207cc06582550d210146006853f00a2034c39f4051800a014438e82bd0c810146246849d01aa003424b82850c8e186c31e85b10c8a100405b85f701ca037c3a5867d0e0603cc387851d0de6054402840f387aa0c8416584510836106407584bd04b213a40cc83ea81bf14fc069c505019f0af42c980fb0a01018636d86df0dba1b5c28286d1057a164c14e83d5056e037c36740518072158c079401787ca14fc086400d801a12041a48050801b014425080d50a7e005c0d5805109a20fa4006401782f6005a028c05109420f94067802b00c21084002824a819f001402884a107ca14fc2fb833f01a60ef4210824a80a314fc28287b509420f9429f80510056018416f856101ba005a028c0510a0a035429f85f7019e14041db824309a2193430140518a0a12841f285f703260cdc13e816f05ba1204085847108de20441c9812f001a11ac08e805084fb14fc21384230766090e1158633002d064e25083e50a7e0f0427382d90902204411540d581aa064c00340d58bee035429f849f048600141b24209805e1d420c9c50f06621642079c2090455011e180827f04fa03cc0c98046862719cc37840ef81de171a17ec0c70af10be6178822d8b0608b217bc4ab0391055615c81548227044c01d42f18e9e0bae017874b0a3a00b437842e9857211ba173c22b01420dba0bcc7430e421ce40bc86ca85c70164091842d05f10b3e286852e831b1cec38c86c30e621a3c36c40a585a618aa03dc07b005500a6052802882c706340b142c78a7a160c29b409f813e15ba15ec3850b150ade3698639082a001437042ad885e0ab2019c5310065027e18d809e8567165c30542ad886208aa153c0150c690a2e3aa87430e72041c3d3850d109901a627884f3064e0a2c034848685471304261822a821b0b64086429189a220e2147c33b067200aa13cc43f0455023e047802a810f0d643f0840480ff10141a18067010e01fc2aa41258b320492139c3350666184401542618572097e1b4842902ab0db40aa8368820b10b43c8810508b508a6289835704520fc2049c51301260fdc1ab425b8d9612d4361424d86760ce43ad802a82cf05f40b34205840a0fea123c5490ea909063f0834683a711c430184dc81df03bc17f875681df08140e9824701dd08fe0178752847b054441f422d84261e8a107c71d079a1cd2106c4c9098e08aa104c4d100c9080e2c185ee83c713143ea406b80d6122a0eec7db00c605443ac82ad021e078a0d3c20f0f8d069628287b08323058c232818d85fa16fa0bfc203068505e61e3866c82bf0bdc17e845e82b71c841ea875482ab0d9c088816680c71d6415c8062827b056c09e41438a72120a0a0c707000e1ce2085c17f062a215a083c6250ea903ee19e833f0056053431a40ef8286011a06fc50d0595036e0ff87370e820f1c38f40d98222027a055c7db0eb2099c15640a98a16011c23186e8813f1104002844480ef141c31b405384221fc2026c70300ba1b72022c1af0d8d00de10281d4800b00dc083853b000a109401b857107ea00ea01bc5890009002e08f825e800b14ec0aa80050016003e26785830ad9002e29d80050a0a08340058005034a00dc05480650276059a005c53b02aa00140bc8037031a001428281a5001e002c19e833f05e1002e0c68005001614140d381550a760ee41e18045075e033c2ff8046806f160c083400f801e00da005c00502aa14ec2bb80bd0ae21f5c267800b0216140c25782e7052200442df400b801600140aa853b0aee1f5c0b3400b800a055405e84cf0a7615dc3eb85710a0604ec04f810b0a4e082419e82bd058e065427c8290800b06940aa818d0a76013419b802f0e7e1c74002870300161d441ea805301b6114c03b87990156028437986c71052036206dc337031a14ec02c84d505ba10cc2c680df01a6101c0a0848281b31b7411981eb011220d203bc053005e01340aa8129057613ba029c053009a001403b815502bd) (ReplayFast.packedGroup 6 0xe607e869501de1ab42f28039026a1e1c09b80b9042207041c8838d0b5100e607786ad01fa1a543e086a900721a3407e869501de1ab428385e50f82219c246810503d6054c34240398a0e08cc29586a10f2e208c34e80390d4904d60f485070f1d041e287807d1066073a077c7c110ce123407780fd0d2a143c2f2810590661e1a07ec7c1088e0f54350802f05ae1ab2077c1ed0ce61a3203bc0050eaa08fc003807681c7171c102804e81ab0c7c206844a818305440b040bd820e15343aa409587c61cea03fc7210e221d0c3a7804f00421d54028850502ca185c165841d000e14fc00684e480ef01c4035c2331069013e01082d70e921d3c3aa848f04161b8403586470c36191431184010c860d2c027874300ee1c4419084e900a601fc3908051059602f41c280cf0d9602543478140817b1c843a186b50d061cb409a841d057e001c0e680710332066c0a1407f80ee013c035864508021d243a78755091e1c443a1832109d206cc3db8153004e16d431f4077810e082c370806b0c860d2c02885b3016101ae035872100ee01ac39080ef00d61c8403f87490e9e1d5424787430a0e1b8443385490f4e18243fb8106810f08443ef407f8e42141c004406b8e9201ac01087430e9e21643aa406b80d61d243a7848f0a8e0d042a483cd0e72001c15983ac80d700843aa405589f615bc166856c809f084402784b30fb6069431f404f8a0a0a1c3db84b300d611c428287bf0faa0d7402a804f027a1ec43a486830d6a1c440ef875500a21b2c39084b9096e0c841f186430c8e0d2c30d82cb08a203f42db8613083e1a3c1a682950c9d01ae238858f0f921e2c09e405d852e0bba02ac04f09661d3c03f804f0e9e017404384b300aa1d3436d806b0de207ac002873300d60b1c2c180710f16038c38d408789661ca428b807f8b0609a410184fb0add017602787b30e9d015606a805504d2146202ac0d5017a09ac0d1404f85d6013c02a81530181015602782150fe6013c25a87270b160d0402784b500421d1c2ae8399072e01540ef8281064219740828616809f12d402782d70e75013e2ae84b500421d1c22481a90586017430c8617069617f43e0807f0a0e021c2a488670a9616f4038822f0a86147437781fd07ce1f74027825c810f141c259848d09c61384232846f10060a5415782c100a901fe3a38281031a001c0a7405d896a00843a3855d03520b0c12d8449097612f40d580c10502022428d807f0e4e033c37781eb106a017411d823909260fca02ec08700ba069c39841ab896a1edc393802d0a3e1bba0d4c4b30a1206a43ab846f028e0a2407785e883531424103852d096a0e04310409582ee0ddc1c287210d9609ec37b85490c86179c108809503aa1b8204ac233012905de1bb837d0a8e0144067851d0a45018e2c4884100c50006046800102ed055633b838302a9069e0038070834710f413c4167835206c20adc43102cd04b62c3812d02b5064e01387a882f7166410685f302b5059e136866a82b7083411581bd09e5055e126836d02ab0da4050816682930994133822a825f0ab42b9412d8b0e131424d84f0823b0dcc15d83688233049c2cc81a6820708340324071820601c2082c50502c9040e10881a50a3a1c1a079c1650c2d037e09b82f28127049c0fd828280ff106c08c40718ce61b8a031c2ad0ae1006e031875302aa01c40b5801b00fe0114049879107fa159c4254093823a1944237884b0b3d011609f862c8037037c03187530a721d14038817302ea05c410b8531008a05543a580f301de06dc31e85b10c86179c32287510dba08cc24780050e6a006c31783a50f5e0dcc097828c8037085c36e82330b6204041a080930035040608081030519006e2d886dd0466085c33e86ad0ec2172c2ed801b0cb2073c0f4866f0de607ac41d81db0519024e3118309060e11e2038c0df00c61d4c2988539008a03bc002873500e21d2c3a88745091e085c36e81b70c8a18f431185b108ee0e9c23e407180c61d4c2988751000a01fc038873f0c5e04b2038c74b02aa011407980630ea614c43a885390e8a123c06f84ff08561ebc12f82bb025e050c36e809303aa171c0d78757045207d4155807106a60264082414390ce16ec1f5412f8856094c2c482e30ca215ca096c74b02aa0114079870f00c61d4c298875101be0c843e780ef0db901fe3a58155008a03cc38780630ea614c43a88539000a037c1b9812f0e7e18bc0d1404582aa1d2c03187530a621d4429c8745091e001439a80df041e1524322863d008a1d142e183a905a60b4416a83ab0192031c356867d0cca20743a58751091e13ec03f85a303ce14940c28235036a062c09b846b08ce020617f84b080ff1ab433e86650b86207427d864b096611c43ea82e9029217a409b812c808b1d2c03187530a621d4429c8745091e001410785490c7a170c2d886450c46190c1a5871d02aa1cd406f86650cfa1ab4022807f02ea11ec23e84b9074e020203fc6230ea6001439a874b0a621d4429c8745091e199433e86ad00fe092406480c508fa05c40b9829b061211e203fc4090ea614c43a885390e8a001439a86650cfa1ab41d3807f043e094c0a186f304aa020610e82350101050e27f87db0abe055a040c0a5046e087203fc2d305aa05c40b98761014a16740408404808b1d2c03187530a62))) (q (ReplayFast.packedGroup 6 0xcbc04e402386f2008a04ec0d1029a0a9a04dc7fb041a0b84115401384e6004a049c7450db207b437740918e7e1cac08b840b000a1cd2046c09d06d5018e0378062802f005c0994087802e18ea01fc017007e0292001c03f000501fe01f80ea80ef00fc2d2406f807e166a036c03f002e1d8201ac017006901a600b85a080c7005c070405f885210b41154019865e006202ac3050045014615a838302ad00fe01f802f0cf900fe01f86750a3e00b4338404f8c2e112a01fc0cf0ce209dc28e868280770dfc1aa40398a660c3427b40238346194a00bc0170d32146c0114017805e1ab4282802f0d5a005c3df86a0802f008c01c86b10aba00bc35684490422033c3dd868d0d2a00ec00b83850c32185c34285e70f820a74246803f0b8e119c06f8688807f00bc28286ac807700bc02986ac807300bc35687c9005e08443564029898a0152011c6b5005e09dc3564021851e0ad40aa401f8a16064200cc4290239005e35086b5089e017c20a81770d31003616b80530032005c28382c9009e1d3c10887c9071a1c441a0880506ee00342328467054a056431a400d891a00341454019802e08441c68391004e0ddc40c863e802f00843aa8505002e0b2407186e0802f005c2828019003e0b2403f401f8dee151c02887210a0a0a1c365808903d601dc39c8179080a04dc1a584670c8612341234019802e08040ee877f00fd005e2a3838d07020e6439080510e5a1b2c2d780b10e0e18141a580070b86190c39c841d0756091c05e8395018608bc3bf825d0a8209ea000c00100460bc400f8017026e008c1b281c103f2030200bc02f0046007c3a9819d003e1f0411988670bca073c246803f039207a400b86c701121c740a888030325005e05b81d90f8208cc2a6886705da17940e7801901d200e400b85a10bd607cc0e440178bca08cc0e787c10a9a03a443381c90046007c2e281890f42087407f806f00520f3425480cb0ba2178400b875304ae07ca00bc5e504661f042a685c510ce1e8401484a907aa0d041298491030a00fc0e481e90a8e018c01d86c10d8602fc16d80af061e005c115403b84a600ec1ea823d0e75018e0f680688053179411981cf0b8a1f044338189043a01bc06187a101fe094c248854d01d2123401f807d039207a42a3806303da07c404685c90b9e032c1d18797005201a6376811908e900a601486bd01b600ee0e08599012500a610b850f0076119c232813f054a01ec04d80290d821b0c151859900d1018e01f87c110ce007c24887450b8a1e84011875304ae08f4379403f800208cc2f281c9003e1d2c0f683128077034409f808702110006011801f007217142f287c10466219c2a68823007e0bb401d834100c60e8c1e8806d0392073c00c807d0b4e16e42e685df000207c43a9862f0a1e048c111406d80761f04433848d026e0742031c02f042e070c2a387c1003e137c433848d046615341e2803b06820bb401f8823007217142f286650e6a06dc287880308ce041c09b877d039e03a42d385b907c217342ef8449000202dc303839e80771f04119801f0046151c26f854d078a208c01c85c50bca070c10b8063005e19943a98735036e1c74077853f03021cfc2ee824b033a0cdc21085f1077a1b1c061803b0951018e3e08233003e15341d1802f041d00ee119821b08ee067c095402380da007c017802309f6018a011c01f007600bc3a5806d0466085c05c814103d2162400287c10a8e070c247854f00c60f1410784ff00461b1c09381b107160ab42b58357050609fc04881b904a1008e0f481eb00461bca05cc01f007600bc3a5806d0b1200142f287c10466072c03e80b90856048c2a7848f0e8a07840924123878a208410740b98bca08cc0e5807d0f0e007c01d802f0e96001439a806d0b1217143e0814f091e153c1e283cf041e018c27f835706b60e1c091814b00b60c0c097825307d6061c05c414b8b1213bc13a814b025d048e2c484db0ace1364115812308be057c04c40638b12018c08984d909dd053e017806d003e05063a2813d8a7216242678112824b14e42c481f701f30fd4115403b81f201b43e08233091a153c26283c502b6129c01d8075055900ee2c285730076049209ac075045500ee193803a81f3131407c41338cfa19943b140f980da161427884f3064e03e40ad822a822715bc2b6826b055903f60ad817a8173007c332867d007217141f587ed02e6031417e406d800a007c3e082330a9a00bc317401f8172001400f806d01fa14142f287c10a8e070c10b811307221b2c01686f703d61e1c1648137075a0034233411385ae014205cc233003e01b413b80b8820b05f408940fd8f82111a05cc7c10f3a151c39c80bd07120e5c39083cd0161021e0b581330aa20862036c5050bca1f0429681e910ce1e1c2468832803f007c11985e50a0e1f04433848d08ce04dc0e481e90f76021c2838465054a18d42ae81510c7d009601686ec803f17943e082330386085c05c82d7003e03bc03685050e7a208c433873b091a14fc2328467026e12240e780250b661dd2077c3d5088d01b62ca877f0f461bb410983fe803f0b5c05c87170f8208cc2a683c510ce123441783d90cb600e42f2850508ce04dc0e481cf03d21e8c2ca871b077600fc00f85a7027e1734016806d011a07ac37340b98f820b5c2a380db088d) (q (ReplayFast.packedGroup 6 0xf2442680a90046003c0494023813a008a007c3c9064218f42d886430bce0d2c03b80710002185c11980b90462019c00784510196021a018c095005e01dc0088137038e119c23484fb0a1e0a5401e8093017a0f54120852e803b0dfc02f828f0066023200bc7fb0269002600481ef010201da00ac0af015a02c405e809106420f24047804e802300bc061804d002e03140f48011038212942c380f0802302ec03d848d016207a400b800900ee07ac02180c5002202f405d80af012a1e9c3228401065600540d981bf00620bfc00e80ad064213a400d8794806304a42584015802e002403b81eb0086031405d801500620c141154031823e025c050819701da045200ac017001201dc0f58043018a02ec24f82f505fe0c1400a822b023e025c05080a7022a14f402b82210089007601880b48023049c2c48283002206ec11582ad0242117c17d8098802f123400480170186025400e81ed03d6010c02680af00b210bc093858900b6059c04983cd00ca15cc129826300e208cc2a7863d0b6208640b58069007602ea034c323061612c429c848a80cb10bc26a8311075e117a02dc1bf032e089a02cc009003a07b405781eb008602c405c80950606016c05e87a70c8e186c02c83c9015a2134054805d013e0cbc011405d86420f243d386470c36190c1a5864505960f5c202834308b2019c2288411038e071414c807f0236021c2e981b500de05b40c5405980b6016426c8064809b142c231824f0149005e00481c10946129c252849701ca001c0618303091a07a404a801d0b0e132c0f680f1064a13dc05c80af04a6098c056831d064e01c405e83c90f4e050c348864502ea05c40b9804d0192031c036801700ba01a2019c37f01ad005600a82b9051e0a4a014c6730052123401980fd018502060f5804280a7030c05d853100a500ce01480cd015e00cc061403587520eac16a829f01ce00d2014c0ab0102033c24280cd0b0e00a2067c0ab0102123406d84670fea1314232846f01ba0c3406740dd82b213d206dc0ab010203340578531091a11942be8162819f0b1419440ab8aba018606080610185026e06080c3015605442fc809a819b02cc24780b0808f0f343e085d90b8100e60f18038803b00bc03b4003803a000a008c011008d024e2f1809e800f001c0494091800e0242052c0070149005e00380168197001c080401b800e006a062c00709dd030e00383648183001c12540bf800e06da05dc007017502f6003873e8173001c33240b3800e1d12058c0070e9502be0038750815b001c38740a9800e1caa04fc0070e3901de00386dc8087001c3634005800e001402180910ea218bc1d4406384e21eb2026c0070cca1c0c3a280c9018a018a006c0770099001e13b800d0ce614740034095800a010a01fc47b007e11e2047c7c10f4d01c60388702810300343a9406385aa0b44031407d84c604a203dc305034501de42181a2809b14c42be8843009901d60a88291029220c2039c239010d014e2c3818f03461334403404d8ae209b43eb822a8097143c42e402d82a214c4134857d03ca04440164043815e00bc39a4041836616aa015c0770bad004e13980fb01ee0e3405d801304e6200c28787db08fe1402009c27301ee0e3407d850f0026217412540139006143c154819500560fc4009804b04e6014c020804300a6041413980f7071e0aa43ab88030a1e065401583f1002601cc2ab80a902de15142b4884b04da0192021c0531006143c154819500560fc4009804b04e60134020c0430082023c29a80950341013613980f7071e0aa43ab88030a1e065401583f1002601f41c680fb091a02a432487ad0012082402681ef01590136017804c805700ac029c2730c6100ae40184a7010209cc07b82a9094604c4025838f01f6143c0ca805300ea040c015809f0562023c066810d002601ec1f780b3021e19ac2a2409f8a1e0aa4235880308de11cc276815c8057150c04a81a1011e00ac03d810f0449025618a82e4810303d4008801280a703740c1404b8a1e183201ec03d0b12044a01ec4d909b603e201cc587098a00e2004c007005e1bca003c0070c7e012c01e400780961edc373800700121bd2025c5210a0e012c00386e6805b027c42f402585a20f2c1d4400785ae09dc003400f87aa0b3c1654007805a18fc006851d0682003c01280af000e01c428283d504161b34077864306960202012c00f004a014c007800d0a0a0f541a0851d0c7e082c040c2870899014e006840f0a0a0f543ce86170a3a1b9416582c90de1009602983810c7d003e00786730dda014c28f880a801f0094392800f045a146c0064025857a003e1a0800f0dae081c040400f8162070c39e800f001a147401240818f461fc4040839a801f0d04282800f0736160c293400f800a0d040ff8775068a0d2c0078643012902c62ca881a8073070401c846e801709b400540af8a0a206c2c1800d042202c412280ae816302c440d8583001a033c28e86ea8103081c3bb85950b1e14140a38287004e05a40df87570b8e081404040b19036160c2cb841d0b1e02c406d87150e5e165439987370a0a1c2407982ca8163206c2c1805306ee0034057c51b0e450296298857d0ab2156c42180a50e5602bc28f86f2815f09a40fc8046814b1f641fe84ef0ae100fe0b98171007d00d601a85fa813b) (ReplayFast.packedGroup 5 0xdc003802f00ee004400a8061012a000409e8589007a033427d853d00e208cc001809f079a153c32185e70f0e072c09b8089008600a4233846b05fe007a001c0610002005400980190ce602ea000c061012a005401780b100ee02e400880bd0792000406680b30f4e190c31e86470696179c2e1861b0016027c40f834d08b2010c00680ad004202440028009004a0b5411c800302720bda006c3c908b2207c00683210596019c0158451082201cc0e4400b802a00bc0088061012a000406680b3016201dc009800b002e01c400d8011012a02f41e48013015a1e9c323861b0c8a188c05c80270086003c1658409082200fc259884b069215d4237826d0b3d005e0178061012a00540088001019a004c011800a8003018404a802f002202f41e480150162133c29c8031013e000403e8409008e185c16580ad0faa05f405d80d900c500060178011002a01dc018809f001a01842678095017a0f2405880b900e2007400082330cb201ac3218617005a020c1a5802b015a1f5400b402b87920c84165806708a20d0c208808702360a6409c802a80630184267850f0062098c2bd80d110b900c601780bd002a02c400980ad00c2025400883c900ee01c40008617109a02a4287853900f100b604483d5106900a602d8144803300f427f858908560dcc00c836905c608ac09d84ea804f0cbc1bc805480470cbc025402180421f5415a8383102a13640d182e6802b026c2628015002f1f6c05d4015802a026c0ad8016802b00e404d400b8016005200ec00b003900160058004803f002c2584011801602ba007c23307b6021441a400d84760f7c04588348017003405d80c10a6200f4005400d801e003406180750091003e0e080530d1607e405180271031002e0fc8765001a00b2003c673000d00261e38345089202e40548091109a00d41e9817e800f001c0e080110012030c2c3800b0259001e004800700a202ea003c0c3000e00442be8531003d001e061800704c600bc0088305001e00a426780d30252068c085400f8186025401780af000e14f401e80bd07920c1405680b100ee02e400480b7002a1e9c01186470126186c0194007818600bc05780b100ee00240f48071046600c400e8645001e125401d81270b1204f40038171028601040c5403b805e02c405780c3003a003c24a830500ee01c40008617012a02b405c8009016e02f400a83c90046024c019c0d500b90076057807700e208cc04a80bf0f2e04f405e400f805e01dc038823300620c140088009001e02f401e84fb0b02007405d400f805e01dc03880010c2e02540568009016e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368195 : (runProg 6 (evenMask 217) (s2368195,get4 s2368195 0) p2368195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h84 h89 h96 h114 h115 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2368195 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1410 84),Z2377,Z3670⟩,⟨Z428,(R u96 Z1637 96),Z2729,Z3976⟩,⟨(R u7 Z701 7),(R u70 Z1951 70),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),Z4086⟩,⟨(R Z1051 u69 69),Z2257,Z3296,(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1462,Z2409,Z3803⟩,⟨Z507,(R u114 Z1722 114),(R u114 Z2786 114),Z3999⟩,⟨Z772,Z2028,Z3052,Z4122⟩,⟨(R u71 Z1139 71),Z2275,Z3320,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1511 96),Z2430,Z3875⟩,⟨Z579,(R Z1820 u44 44),Z2835,Z4024⟩,⟨(R u114 Z880 114),Z2117,(R u121 Z3149 121),Z4145⟩,⟨(R u96 (R u84 Z1207 84) 96),Z2327,Z3385,(R u96 (R u84 Z1207 84) 96)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1563 96),Z2486,Z3922⟩,⟨(R Z628 u69 69),(R Z1900 u69 69),Z2860,Z4062⟩,⟨(R (R u84 Z999 84) u116 116),Z2201,Z3240,(R (R u84 Z999 84) u116 116)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2351,Z3531,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z1415 84),Z2382,Z3710⟩,⟨Z437,(R u65 Z1670 65),(R Z2751 u113 113),Z3983⟩,⟨(R u71 Z723 71),(R u7 Z1978 7),(R u121 Z2976 121),Z4104⟩,⟨(R u6 Z1067 6),Z2261,(R u96 Z3300 96),(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1477 u89 89),Z2413,Z3828⟩,⟨Z516,(R u114 Z1733 114),Z2793,Z4007⟩,⟨Z792,Z2059,(R (R Z3100 u116 116) u123 123),Z4128⟩,⟨(R u71 Z1150 71),(R (R Z2297 u41 41) u61 61),Z3328,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1519 96),Z2435,Z3879⟩,⟨Z599,(R Z1848 u116 116),(R u115 Z2839 115),Z4030⟩,⟨Z898,Z2144,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4161⟩,⟨(R (R Z1291 u25 25) u58 58),Z2332,Z3412,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1567 96),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3936⟩,⟨(R u6 Z651 6),(R u6 Z1918 6),(R Z2883 u64 64),Z4067⟩,⟨(R (R u84 Z1003 84) u116 116),(R Z2217 u123 123),Z3252,(R (R u84 Z1003 84) u116 116)⟩,⟨Z1375,Z2359,Z3569,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u84 Z1419 84) 96),Z2386,Z3746⟩,⟨Z460,(R u65 Z1684 65),Z2762,Z3988⟩,⟨(R u71 Z730 71),(R u71 Z1994 71),(R u121 (R u114 Z2981 114) 121),Z4112⟩,⟨(R u70 Z1093 70),Z2265,(R u96 Z3305 96),(R u70 Z1093 70)⟩⟩,⟨⟨(R u84 Z187 84),Z1487,Z2418,Z3859⟩,⟨Z524,(R u115 Z1775 115),Z2803,Z4011⟩,⟨(R u65 Z824 65),(R u121 Z2096 121),(R u121 Z3132 121),Z4135⟩,⟨(R u71 Z1156 71),Z2305,Z3341,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1532,(R (R Z2461 u44 44) u64 64),Z3904⟩,⟨Z612,Z1860,(R u115 Z2844 115),Z4052⟩,⟨(R u115 (R u84 Z933 84) 115),Z2158,Z3187,Z4165⟩,⟨(R Z1317 u89 89),Z2339,Z3445,(R Z1317 u89 89)⟩⟩,⟨⟨(R u65 Z396 65),Z1573,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3949⟩,⟨(R u70 Z673 70),(R u70 Z1938 70),(R Z2906 u116 116),Z4073⟩,⟨Z1013,(R Z2222 u123 123),(R Z3260 u123 123),Z1013⟩,⟨Z1391,Z2363,Z3591,Z1391⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1450 u25 25) u61 61),Z2390,Z3760⟩,⟨Z472,Z1695,Z2782,Z3995⟩,⟨Z746,(R u71 Z2003 71),(R u59 (R u57 Z3003 57) 59),Z4118⟩,⟨(R u7 Z1113 7),Z2269,(R u96 Z3310 96),(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 Z272 70),Z1499,Z2422,Z3866⟩,⟨Z563,(R u115 Z1786 115),Z2810,Z4016⟩,⟨Z850,(R u121 Z2104 121),(R u121 Z3142 121),Z4139⟩,⟨(R u96 Z1191 96),Z2323,Z3378,(R u96 Z1191 96)⟩⟩,⟨⟨(R u71 Z312 71),Z1549,Z2473,Z3912⟩,⟨Z619,Z1886,(R u115 Z2849 115),Z4058⟩,⟨(R u84 Z978 84),Z2167,Z3206,(R u84 Z978 84)⟩,⟨Z1322,Z2343,Z3483,Z1322⟩⟩,⟨⟨(R u65 Z409 65),(R u96 Z1625 96),(R (R Z2721 u49 49) u61 61),Z3962⟩,⟨(R u70 Z679 70),(R u70 Z1946 70),(R Z2911 u116 116),Z4079⟩,⟨Z1039,Z2253,Z3292,Z1039⟩,⟨(R u96 (R u84 Z1406 84) 96),Z2369,Z3620,(R u96 (R u84 Z1406 84) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1411,Z2379,Z3675⟩,⟨Z431,(R u96 Z1638 96),(R Z2747 u113 113),Z3977⟩,⟨(R u7 Z706 7),Z1958,(R u121 Z2973 121),Z4087⟩,⟨(R Z1053 u69 69),Z2258,(R u96 Z3297 96),(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1468,Z2410,Z3806⟩,⟨Z510,(R u114 Z1725 114),(R u114 Z2790 114),Z4000⟩,⟨(R u96 Z775 96),Z2039,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4123⟩,⟨(R u71 Z1142 71),Z2276,Z3321,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1516,Z2432,Z3876⟩,⟨Z580,(R Z1824 u44 44),Z2836,Z4027⟩,⟨(R u84 Z882 84),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3150 121),Z4146⟩,⟨Z1269,Z2328,Z3386,Z1269⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z1564 96),Z2487,Z3929⟩,⟨(R Z631 u69 69),(R Z1901 u69 69),Z2862,Z4063⟩,⟨(R (R u84 Z1000 84) u116 116),Z2205,Z3245,(R (R u84 Z1000 84) u116 116)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2356,Z3550,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1416 84),Z2383,Z3713⟩,⟨Z440,(R u65 Z1673 65),(R Z2752 u113 113),Z3984⟩,⟨(R u71 Z726 71),(R u71 Z1988 71),(R u121 (R u114 Z2977 114) 121),Z4108⟩,⟨Z1079,Z2262,Z3301,Z1079⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1478,Z2414,Z3829⟩,⟨Z519,(R u114 Z1736 114),Z2794,Z4008⟩,⟨(R u1 Z798 1),Z2060,(R Z3101 u123 123),Z4129⟩,⟨(R u71 Z1152 71),(R (R Z2299 u41 41) u61 61),Z3331,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1520 96),(R (R Z2456 u44 44) u64 64),Z3881⟩,⟨(R Z602 u5 5),(R Z1850 u116 116),Z2840,Z4031⟩,⟨(R u84 Z926 84),Z2148,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4162⟩,⟨(R (R Z1292 u25 25) u58 58),Z2334,Z3413,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1569 96),(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3938⟩,⟨(R u70 Z664 70),(R u6 Z1923 6),(R Z2885 u64 64),Z4068⟩,⟨Z1004,(R Z2219 u123 123),Z3253,Z1004⟩,⟨Z1378,Z2360,Z3582,Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1420 96),Z2387,Z3754⟩,⟨Z466,(R Z1687 u113 113),Z2767,Z3992⟩,⟨(R u71 Z732 71),(R u71 Z1997 71),(R u121 Z2982 121),Z4113⟩,⟨(R u70 Z1099 70),Z2266,(R u96 Z3306 96),(R u70 Z1099 70)⟩⟩,⟨⟨Z189,Z1488,Z2419,Z3860⟩,⟨Z525,(R u115 Z1778 115),Z2806,Z4012⟩,⟨(R u65 Z830 65),(R u121 Z2098 121),(R u121 Z3136 121),Z4136⟩,⟨Z1163,Z2313,Z3372,Z1163⟩⟩,⟨⟨(R u71 Z309 71),Z1534,Z2462,Z3908⟩,⟨Z613,Z1866,(R u115 Z2845 115),Z4053⟩,⟨(R u115 Z937 115),Z2161,Z3193,Z4166⟩,⟨(R Z1318 u89 89),Z2340,Z3469,(R Z1318 u89 89)⟩⟩,⟨⟨(R u65 Z399 65),Z1576,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3950⟩,⟨(R u70 Z674 70),(R u70 Z1940 70),(R Z2907 u116 116),Z4074⟩,⟨Z1019,Z2250,(R Z3262 u123 123),Z1019⟩,⟨(R (R Z1400 u20 20) u32 32),Z2365,Z3596,(R (R Z1400 u20 20) u32 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1451 u25 25) u61 61),Z2392,Z3762⟩,⟨Z503,Z1698,Z2783,Z3996⟩,⟨(R Z760 u32 32),(R u71 Z2004 71),(R u59 (R u57 Z3011 57) 59),Z4119⟩,⟨(R u7 Z1118 7),Z2271,Z3317,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z273 70),Z1500,Z2424,Z3868⟩,⟨Z574,(R u115 Z1789 115),Z2814,Z4017⟩,⟨(R (R Z868 u20 20) u50 50),(R u121 Z2106 121),(R u121 Z3143 121),Z4142⟩,⟨(R u96 (R u84 Z1194 84) 96),Z2324,Z3380,(R u96 (R u84 Z1194 84) 96)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1559 u32 32),Z2483,Z3917⟩,⟨Z622,Z1889,(R u115 Z2850 115),Z4059⟩,⟨(R u84 Z979 84),Z2168,Z3207,(R u84 Z979 84)⟩,⟨(R u59 Z1329 59),Z2345,Z3489,(R u59 Z1329 59)⟩⟩,⟨⟨(R Z417 u89 89),(R u96 Z1634 96),(R (R Z2722 u49 49) u61 61),Z3969⟩,⟨Z686,(R u70 Z1947 70),(R u121 Z2931 121),Z4081⟩,⟨Z1043,Z2254,Z3293,Z1043⟩,⟨(R u96 Z1407 96),Z2371,Z3641,(R u96 Z1407 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 (R u84 Z1412 84) 96),Z2380,Z3707⟩,⟨Z433,(R u96 Z1639 96),(R Z2748 u113 113),Z3979⟩,⟨(R u71 Z717 71),(R u7 Z1967 7),(R u121 (R u114 Z2974 114) 121),Z4088⟩,⟨Z1057,Z2259,Z3298,Z1057⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1475 u89 89),Z2411,Z3823⟩,⟨Z512,(R u114 Z1727 114),(R u114 Z2791 114),Z4005⟩,⟨(R u96 Z781 96),Z2043,Z3090,Z4124⟩,⟨(R u71 Z1146 71),Z2280,Z3323,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1517,Z2433,Z3877⟩,⟨Z590,Z1826,(R u115 Z2837 115),Z4028⟩,⟨(R u114 (R u84 Z884 84) 114),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3155,Z4159⟩,⟨Z1281,Z2329,Z3388,Z1281⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z1565 96),(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3933⟩,⟨Z633,(R Z1902 u69 69),(R Z2880 u64 64),Z4065⟩,⟨(R (R u84 Z1001 84) u116 116),Z2211,Z3247,(R (R u84 Z1001 84) u116 116)⟩,⟨(R Z1373 u123 123),Z2357,Z3564,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1417,Z2384,Z3733⟩,⟨Z443,(R u65 Z1675 65),Z2753,Z3985⟩,⟨(R u71 Z727 71),(R u71 Z1991 71),(R u121 Z2978 121),Z4109⟩,⟨(R u70 Z1089 70),Z2263,Z3302,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1480 u89 89),Z2415,Z3830⟩,⟨Z521,Z1741,(R u114 Z2796 114),Z4009⟩,⟨(R (R Z814 u25 25) u49 49),Z2061,(R (R Z3102 u116 116) u123 123),Z4131⟩,⟨(R u71 Z1153 71),(R (R Z2301 u41 41) u61 61),Z3333,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z302 71),(R u96 Z1522 96),(R (R Z2458 u44 44) u64 64),Z3898⟩,⟨Z607,(R Z1851 u116 116),Z2841,Z4048⟩,⟨(R u115 (R u84 Z928 84) 115),Z2154,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4163⟩,⟨(R (R Z1293 u25 25) u58 58),Z2335,Z3417,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨Z368,(R u96 Z1570 96),(R u115 Z2639 115),Z3942⟩,⟨(R u70 Z667 70),(R u6 Z1925 6),Z2888,Z4069⟩,⟨Z1005,(R Z2220 u123 123),(R Z3258 u123 123),Z1005⟩,⟨Z1379,Z2361,Z3583,Z1379⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1421 84),Z2388,Z3756⟩,⟨Z468,Z1693,Z2768,Z3993⟩,⟨Z735,(R u71 Z2000 71),(R u59 (R u57 Z3000 57) 59),Z4114⟩,⟨(R u70 Z1102 70),Z2267,(R u96 Z3308 96),(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1490,Z2420,Z3861⟩,⟨Z526,(R u115 Z1780 115),Z2808,Z4013⟩,⟨(R (R Z840 u89 89) u113 113),(R u121 Z2100 121),(R u121 Z3137 121),Z4137⟩,⟨Z1167,Z2315,Z3373,Z1167⟩⟩,⟨⟨(R u71 Z310 71),Z1545,Z2464,Z3909⟩,⟨Z616,Z1869,Z2846,Z4054⟩,⟨(R u115 Z939 115),Z2164,Z3198,Z4167⟩,⟨(R Z1319 u89 89),Z2341,Z3471,(R Z1319 u89 89)⟩⟩,⟨⟨(R u65 Z403 65),Z1579,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3959⟩,⟨(R u70 Z676 70),(R u70 Z1941 70),(R Z2908 u116 116),Z4075⟩,⟨Z1022,Z2251,(R Z3263 u123 123),Z1022⟩,⟨(R u84 Z1403 84),Z2366,Z3611,(R u84 Z1403 84)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1453 u25 25) u61 61),Z2394,Z3763⟩,⟨Z504,Z1704,(R u114 Z2784 114),Z3997⟩,⟨Z769,Z2011,(R u59 (R u57 Z3012 57) 59),Z4120⟩,⟨(R u7 Z1120 7),Z2272,Z3318,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z274 70),(R u96 Z1509 96),Z2425,Z3873⟩,⟨Z575,Z1794,Z2815,Z4021⟩,⟨(R u84 Z873 84),(R u121 Z2107 121),(R u121 Z3144 121),Z4143⟩,⟨(R u96 Z1198 96),Z2325,Z3382,(R u96 Z1198 96)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1561 96),Z2484,Z3918⟩,⟨Z625,Z1892,Z2856,Z4060⟩,⟨(R u84 Z980 84),Z2170,Z3211,(R u84 Z980 84)⟩,⟨Z1353,Z2346,Z3517,Z1353⟩⟩,⟨⟨Z421,(R u96 Z1635 96),(R (R Z2725 u49 49) u61 61),Z3973⟩,⟨(R u7 Z695 7),(R u70 Z1949 70),(R u121 Z2933 121),Z4082⟩,⟨Z1045,Z2255,(R u96 Z3294 96),Z1045⟩,⟨(R u96 Z1408 96),Z2372,Z3654,(R u96 Z1408 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1414 96),Z2381,Z3708⟩,⟨Z434,(R u1 Z1647 1),(R Z2749 u113 113),Z3980⟩,⟨(R u71 Z721 71),(R u7 Z1973 7),(R u121 Z2975 121),Z4089⟩,⟨(R u6 Z1063 6),Z2260,(R u96 Z3299 96),(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1476 u89 89),Z2412,Z3827⟩,⟨Z513,(R u114 Z1731 114),(R u114 Z2792 114),Z4006⟩,⟨(R u96 Z784 96),Z2045,(R (R Z3099 u116 116) u123 123),Z4127⟩,⟨(R u71 Z1148 71),Z2291,Z3327,(R u71 Z1148 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z1518 96),Z2434,Z3878⟩,⟨Z596,Z1827,(R u115 Z2838 115),Z4029⟩,⟨(R u114 (R u84 Z886 84) 114),(R (R Z2142 u41 41) u58 58),Z3158,Z4160⟩,⟨Z1283,Z2330,Z3390,Z1283⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1566 96),(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3934⟩,⟨(R u6 Z638 6),(R u6 Z1912 6),(R Z2881 u64 64),Z4066⟩,⟨(R (R u84 Z1002 84) u116 116),Z2214,Z3251,(R (R u84 Z1002 84) u116 116)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2358,Z3566,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u84 Z1418 84) 96),Z2385,Z3735⟩,⟨Z454,(R u65 Z1679 65),Z2755,Z3986⟩,⟨(R u71 Z729 71),(R u71 Z1993 71),(R u121 (R u114 Z2980 114) 121),Z4110⟩,⟨(R u70 Z1091 70),Z2264,(R u96 Z3303 96),(R u70 Z1091 70)⟩⟩,⟨⟨Z141,Z1481,Z2416,Z3854⟩,⟨Z522,Z1746,(R u114 Z2797 114),Z4010⟩,⟨(R u65 Z821 65),(R u121 Z2093 121),(R (R Z3103 u116 116) u123 123),Z4132⟩,⟨(R u71 Z1155 71),Z2303,Z3337,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1523 96),(R (R Z2460 u44 44) u64 64),Z3902⟩,⟨Z610,Z1852,(R u115 Z2843 115),Z4051⟩,⟨(R u115 (R u84 Z931 84) 115),Z2155,(R (R Z3183 u58 58) u61 61),Z4164⟩,⟨(R (R Z1294 u25 25) u58 58),Z2337,Z3441,(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨(R u1 Z373 1),Z1571,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3948⟩,⟨(R u70 Z668 70),Z1926,Z2895,Z4072⟩,⟨Z1008,(R Z2221 u123 123),(R Z3259 u123 123),Z1008⟩,⟨Z1385,Z2362,Z3589,Z1385⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1428,Z2389,Z3759⟩,⟨Z469,Z1694,(R u114 Z2780 114),Z3994⟩,⟨Z739,(R u71 Z2002 71),(R u59 (R u57 Z3002 57) 59),Z4115⟩,⟨(R u70 Z1103 70),Z2268,(R u96 Z3309 96),(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z271 70),Z1491,Z2421,Z3862⟩,⟨Z527,(R u115 Z1784 115),Z2809,Z4014⟩,⟨Z845,(R u121 Z2102 121),(R u121 Z3138 121),Z4138⟩,⟨(R (R Z1184 u20 20) u32 32),Z2320,Z3376,(R (R Z1184 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z311 71),Z1547,Z2470,Z3910⟩,⟨Z618,(R Z1874 u5 5),Z2847,Z4055⟩,⟨(R u115 Z942 115),Z2166,Z3205,(R u115 Z942 115)⟩,⟨(R Z1320 u89 89),Z2342,Z3472,(R Z1320 u89 89)⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1614 96),Z2664,Z3960⟩,⟨(R u70 Z677 70),(R u70 Z1944 70),(R Z2910 u116 116),Z4076⟩,⟨(R Z1027 u5 5),Z2252,Z3291,(R Z1027 u5 5)⟩,⟨Z1405,Z2368,Z3613,Z1405⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1454 u25 25) u61 61),Z2408,Z3801⟩,⟨Z506,(R Z1716 u50 50),(R u114 Z2785 114),Z3998⟩,⟨(R u96 Z771 96),Z2019,(R u59 (R u57 Z3015 57) 59),Z4121⟩,⟨(R u7 Z1124 7),Z2274,Z3319,(R u7 Z1124 7)⟩⟩,⟨⟨(R u70 Z276 70),(R u96 Z1510 96),Z2427,Z3874⟩,⟨Z578,Z1799,(R u115 Z2833 115),Z4023⟩,⟨(R u114 (R u84 Z875 84) 114),(R u121 Z2109 121),(R u121 Z3148 121),Z4144⟩,⟨(R u96 (R u84 Z1200 84) 96),Z2326,Z3384,(R u96 (R u84 Z1200 84) 96)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1562 96),Z2485,Z3920⟩,⟨(R Z627 u69 69),Z1895,Z2859,Z4061⟩,⟨(R u84 Z998 84),Z2200,Z3239,(R u84 Z998 84)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2348,Z3524,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z425,(R u96 Z1636 96),Z2728,Z3974⟩,⟨(R u7 Z700 7),(R u70 Z1950 70),(R u121 Z2940 121),Z4085⟩,⟨Z1048,Z2256,Z3295,Z1048⟩,⟨(R u84 Z1409 84),Z2374,Z3656,(R u84 Z1409 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368195 ok2368195)
