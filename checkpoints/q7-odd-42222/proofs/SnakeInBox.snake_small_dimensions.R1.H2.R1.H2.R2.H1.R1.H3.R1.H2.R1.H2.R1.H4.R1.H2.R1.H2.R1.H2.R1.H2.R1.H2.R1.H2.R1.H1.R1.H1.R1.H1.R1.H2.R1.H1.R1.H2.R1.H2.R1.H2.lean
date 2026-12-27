import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (lf 2886000675) (lf 4228341791) (lf 136904835899561)) (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 1477224663142154248) (lf 13651140118577370775602)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 1810581) (lf 3408153)) (node (node (lf 88521223397525) (lf 16644751446) (lf 88521223397525) (lf 88521223397525)) (lf 7986470935) (lf 9298167940976811278492) (lf 3342661))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 55528357404707) (lf 1441187619047604256) (lf 7315742765)) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (lf 8560118009301034123400) (lf 5436448781) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 3288702993) (lf 1761433) (lf 3227941)) (node (node (lf 6375596055) (lf 2081016) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 6778806307) (lf 3457357))) (node (node (node (lf 188423) (lf 1597447) (lf 188423) (lf 188423)) (lf 125905424130211) (lf 1630403) (lf 130307497500845)) (node (node (lf 14026940553) (lf 123156577386536) (lf 14026940553) (lf 14026940553)) (lf 26941055131685) (lf 647239) (lf 3187075)) (node (node (lf 10330320810210796666888) (lf 15033172035) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 434227) (lf 1117015867253129368) (lf 3457325)) (node (lf 53330676293663) (lf 855787295844221082) (lf 128108474425509) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 2031751) (lf 92919001325701) (lf 92919001325701)) (lf 8412526037914533249156) (lf 1630279) (lf 202317522370640)) (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 941365585509941392) (lf 3195149)) (node (node (lf 102815008792731) (lf 16644636744) (lf 102815008792731) (lf 102815008792731)) (lf 169328347856916) (lf 68725718491165) (lf 3522871)) (node (lf 123708011454623) (lf 139101174472885) (lf 13208400242012121219142) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 12013838499) (lf 140200686117051) (lf 1049465172316979368)) (node (node (lf 253969) (lf 17046896664) (lf 253969) (lf 253969)) (lf 1333088032240467976) (lf 647245) (lf 15168323762)) (node (node (lf 12147925139) (lf 13087752250) (lf 12147925139) (lf 12147925139)) (lf 8781505959783715651750) (lf 65427317907527) (lf 3522841)) (node (node (lf 103914386186389) (lf 126458870415456) (lf 103914386186389) (lf 103914386186389)) (lf 1396180759026647062) (lf 1843297) (lf 3375433))) (node (node (node (lf 4630814725) (lf 10469212167) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 106115691389089) (lf 8389501029)) (node (node (lf 2214731789) (lf 138548935098396) (lf 2214731789) (lf 2214731789)) (lf 32438613270563) (lf 7315628109) (lf 208915598770268)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 4362477585) (lf 16711868617) (lf 3375401)) (node (lf 10805829783) (lf 1116998273120665752) (lf 15504023779) (lf 3359063))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 99517413531813) (lf 55530505183301) (lf 130307430383788)) (node (node (lf 7674638256168252833928) (lf 138549740404776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292645) (lf 1695943) (lf 3285391)) (node (node (lf 1261025489527685128) (lf 15435874371) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 483379) (lf 6241869851) (lf 3211569)) (node (lf 35736342732817) (lf 106115557187765) (lf 130307766132901) (lf 3490145))) (node (node (node (lf 7379454313395251101828) (lf 2080903) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 2751782947) (lf 98531217821735768159698950) (lf 202317522141232)) (node (node (lf 7748434236364146507923) (lf 17047060524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 6107586579) (lf 3260687)) (node (node (lf 120409073885339) (lf 15033172047) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447603) (lf 123709890977949) (lf 3211583)) (node (lf 106113677893777) (lf 103915996946589) (lf 131407143297191) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 12013887651) (lf 140200551866527) (lf 7449960547)) (node (node (lf 647215) (lf 102265050841116) (lf 647215) (lf 647215)) (lf 92919941079177) (lf 12175328519692063703106) (lf 16712016057)) (node (node (lf 99516071190661) (lf 117660227125306) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 12618104422856248672278) (lf 3440925)) (node (node (lf 8117414157133615939724) (lf 126459138850916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288703129) (lf 1585320401457348688) (lf 3490121))) (node (node (node (lf 11074117765) (lf 11543085063) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 869299194036617376) (lf 8389500973)) (node (node (lf 5436088337) (lf 102265856147496) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318601250) (lf 14027432077) (lf 139104060407996)) (node (node (lf 5838725143) (lf 16644571200) (lf 5838725143) (lf 5838725143)) (lf 106114751783081) (lf 1843353) (lf 3506473)) (node (lf 12819095703) (lf 11585104751532957909034) (lf 1876069) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 14362402902) (lf 22541666164741) (lf 22541666164741)) (lf 125906229469349) (lf 13758963909) (lf 7449960495)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (lf 130304007577765) (lf 6510223437) (lf 3416479)) (node (node (lf 6789122479188201341064) (lf 16913031292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840499) (lf 120960977617050) (lf 3473717)) (node (lf 53328528744465) (lf 103916399665325) (lf 1062977070778040484) (lf 3375461))) (node (node (node (lf 24740957921293) (lf 98966247473176) (lf 24740957921293) (lf 24740957921293)) (lf 3154436131) (lf 1646665) (lf 974931)) (node (node (lf 29139004465171) (lf 13087703092) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 1728659) (lf 3358995)) (node (node (lf 981886983952621714) (lf 2031823) (lf 981886983952621714) (lf 981886983952621714)) (lf 99517816152213) (lf 15101305037) (lf 3408193)) (node (lf 123708011454609) (lf 9298023808193998979228) (lf 1071984270166769830) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 1441187619047604256) (lf 109412288176133265261609002)) (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (lf 6789194545579406164104) (lf 119860593524930) (lf 8389615675)) (node (node (lf 10537312389) (lf 16644522042) (lf 10537312389) (lf 10537312389)) (lf 26941055115281) (lf 118211594469526) (lf 3178785)) (node (node (lf 4228128799) (lf 16644882534) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 123709823778976) (lf 3244363))) (node (node (node (lf 13221798021) (lf 12482723847) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 581699) (lf 59930162339885)) (node (node (lf 10805715085) (lf 109962437656616) (lf 10805715085) (lf 10805715085)) (lf 102266259734699) (lf 15906611405) (lf 2089150)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 16711950537) (lf 3244331)) (node (lf 35736342749213) (lf 105016045559963) (lf 1603340847750594596) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 15301927012) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565637) (lf 15369609413) (lf 131407076245678)) (node (node (lf 82814444134824463330082835) (lf 11543371820) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6936768500368374268044) (lf 6510223377) (lf 3547567)) (node (node (lf 50031738724379) (lf 117661166649416) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 68725718605853) (lf 3408183)) (node (lf 88521357631641) (lf 139100906021037) (lf 1892455) (lf 3506533))) (node (node (node (lf 9887797121270329483268) (lf 13087473688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127004935774371) (lf 1477224663142154308) (lf 1007667)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 1728661) (lf 3178773)) (node (node (lf 51129505521677) (lf 2080975) (lf 51129505521677) (lf 51129505521677)) (lf 828761849185206420) (lf 16980353229) (lf 3522881)) (node (lf 1335331) (lf 35738356244511) (lf 128108608659625) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87650737709102135901454371) (lf 11732417495893935505438) (lf 128108474212521)) (node (node (lf 112711552966797) (lf 125354526933016) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 1477224663142137864) (lf 1859795)) (node (node (lf 10268876947) (lf 17047126068) (lf 10268876947) (lf 10268876947)) (lf 12819226791) (lf 14832672917) (lf 3424537)) (node (node (lf 88521223397517) (lf 138552827412566) (lf 88521223397517) (lf 88521223397517)) (lf 1396149972701069334) (lf 53332690034775) (lf 3211591))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (lf 55528894275619) (lf 175926222913568) (lf 68726792478821)) (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034107016) (lf 6241755205) (lf 208915598884972)) (node (node (lf 1677910035) (lf 109964048269376) (lf 1677910035) (lf 1677910035)) (lf 35737416572945) (lf 15101255881) (lf 3309861)) (node (node (lf 6375858207) (lf 17047715964) (lf 6375858207) (lf 6375858207)) (lf 864792845361676440) (lf 7181492323) (lf 3178833))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 99517413499043) (lf 1728707) (lf 139104127393965)) (node (node (lf 11879587985) (lf 125355600674856) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786292772) (lf 778319) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 15033983072) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959857203) (lf 1794139) (lf 3522861)) (node (lf 18143888220177) (lf 855787295844155546) (lf 130307497681093) (lf 3408225))) (node (node (node (lf 110512261111941) (lf 16912449543) (lf 110512261111941) (lf 110512261111941)) (lf 8412526040113556504708) (lf 56630687899719) (lf 202317522370608)) (node (node (lf 12013723795) (lf 126455380754476) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 1728595) (lf 3162383)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 1387137825643986964) (lf 12839366271999406604316) (lf 3359035)) (node (lf 88521223381137) (lf 106115557073053) (lf 13208400242012121219110) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 15235063971) (lf 140200686117039) (lf 1117020815994978472)) (node (node (lf 647185) (lf 92369446043676) (lf 647185) (lf 647185)) (lf 1333091880732508168) (lf 876621) (lf 7986798679)) (node (node (lf 86321931657349) (lf 109963645616186) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 65427317907479) (lf 3244315)) (node (node (lf 121506572230805) (lf 16644833376) (lf 121506572230805) (lf 121506572230805)) (lf 1396180759831953430) (lf 53332690051153) (lf 3408201))) (node (node (node (lf 78582687194285503361908741) (lf 10470088732) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29139809902597) (lf 869299194305118384) (lf 7315693645)) (node (node (lf 2214731785) (lf 17046929436) (lf 2214731785) (lf 2214731785)) (lf 58826892337187) (lf 6241755149) (lf 16980476124)) (node (node (lf 5838675991) (lf 123158187999296) (lf 5838675991) (lf 5838675991)) (lf 91880723694654925561987088) (lf 16711868569) (lf 3408169)) (node (lf 12819112095) (lf 1531963) (lf 15369789603) (lf 3408215))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 95119098552453) (lf 55530236715013) (lf 138554371571884)) (node (node (lf 1204243) (lf 17047027752) (lf 1204243) (lf 1204243)) (lf 97318390292621) (lf 1958095) (lf 3293443)) (node (node (lf 1261025489527668744) (lf 2031683) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 417827) (lf 8255168603) (lf 3375413)) (node (lf 53328528777233) (lf 106115557187757) (lf 128108474179749) (lf 3514795))) (node (node (node (lf 7379454317793297612932) (lf 85772107743256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3154452519) (lf 127008023060679) (lf 202317387923504)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 12470404365078690807826) (lf 3293455)) (node (node (lf 120409073868947) (lf 15301640271) (lf 120409073868947) (lf 120409073868947)) (lf 101716973740197) (lf 16980353243) (lf 3277119)) (node (lf 123705863938193) (lf 139100905971885) (lf 1071984270166999238) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 15235113123) (lf 864796144299262110) (lf 8255299691)) (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716705222821) (lf 1679555) (lf 16712007864)) (node (node (lf 10268876933) (lf 123157785346106) (lf 10268876933) (lf 10268876933)) (lf 3288719401) (lf 12618104419007622332438) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 16644866148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184565) (lf 1585320401457348640) (lf 3539273))) (node (node (node (lf 13221601413) (lf 11543830572) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 869298094524989600) (lf 7315497005)) (node (node (lf 5436219409) (lf 105564391079976) (lf 5436219409) (lf 5436219409)) (lf 102816082665643) (lf 14832738501) (lf 139104060407996)) (node (node (lf 711652314142883974) (lf 138551351017536) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751766697) (lf 2040009) (lf 3522857)) (node (lf 855771900802187414) (lf 11585104751532957909018) (lf 59930162520101) (lf 3539287))) (node (node (node (lf 40133852209157) (lf 15033171975) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 15369576645) (lf 7449927727)) (node (node (lf 1812127763) (lf 11543273516) (lf 1812127763) (lf 1812127763)) (lf 130304812916909) (lf 6510223433) (lf 3449251)) (node (node (lf 1269787) (lf 2080835) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 1810525) (lf 3506485)) (node (lf 53330676293657) (lf 103916399665309) (lf 1044961022799544484) (lf 3391845))) (node (node (node (lf 24740957888517) (lf 102264782405656) (lf 24740957888517) (lf 24740957888517)) (lf 6912532515) (lf 44535120453701) (lf 974899)) (node (node (lf 15944596496389) (lf 109963242962996) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 14698602707) (lf 3391763)) (node (node (lf 1286173) (lf 16912449615) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 16980386013) (lf 3440961)) (node (lf 8265006124671624773784) (lf 1564735) (lf 1071983720075411622) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (lf 29139809902627) (lf 175926223028272) (lf 1941613)) (node (node (lf 1302663) (lf 10469629980) (lf 1302663) (lf 1302663)) (lf 8560118009301034123428) (lf 1679437) (lf 8255266875)) (node (node (lf 12147990677) (lf 138550948364346) (lf 12147990677) (lf 12147990677)) (lf 3288703017) (lf 1843415) (lf 3391779)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 1859683) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 12483354682) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 680003) (lf 68726792233005)) (node (node (lf 14026940557) (lf 11274936360) (lf 14026940557) (lf 14026940557)) (lf 102266125508770) (lf 14832738445) (lf 17114710206)) (node (node (lf 18143619768341) (lf 1597519) (lf 18143619768341) (lf 18143619768341)) (lf 797232803100295312) (lf 15101141145) (lf 3309867)) (node (lf 53328528793629) (lf 105015911211163) (lf 1603336999258325028) (lf 3244383))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 125906229436549) (lf 13758931077) (lf 139654017433774)) (node (node (lf 10403094675) (lf 13892943916) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 101553310987325458780586000) (lf 3383707)) (node (node (lf 50029859659795) (lf 123158724870216) (lf 50029859659795) (lf 50029859659795)) (lf 837768498751226002) (lf 68725987057741) (lf 3424567)) (node (lf 106113677910173) (lf 139100906021021) (lf 56631493189671) (lf 3539301))) (node (node (node (lf 86321394720901) (lf 109961363914776) (lf 86321394720901) (lf 86321394720901)) (lf 127005338443943) (lf 12101424440460528091144) (lf 811091)) (node (node (lf 10182728842672787832836) (lf 123157382692916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040468655) (lf 14832787605) (lf 3195157)) (node (node (lf 51129237020685) (lf 123159664394326) (lf 51129237020685) (lf 51129237020685)) (lf 846776247694688404) (lf 14832738461) (lf 3547567)) (node (lf 2617548835) (lf 4362592303) (lf 136904835915977) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 11208532131) (lf 106115691405487) (lf 136904835670185)) (node (node (lf 918828891648401540) (lf 16644243480) (lf 918828891648401540) (lf 918828891648401540)) (lf 22542605918217) (lf 15638012101) (lf 1859763)) (node (node (lf 99516339626131) (lf 105565599039546) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 120960373522580) (lf 3473689)) (node (node (lf 103914654638235) (lf 17047404630) (lf 103914654638235) (lf 103914654638235)) (lf 1396180759832051750) (lf 53332690001951) (lf 3227975))) (node (node (node (lf 2483200005) (lf 10200743943) (lf 2483200005) (lf 2483200005)) (lf 29140078370853) (lf 106115691421881) (lf 59930565189677)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 7315497029) (lf 208915598884956)) (node (node (lf 47830433718291) (lf 12885549120) (lf 47830433718291) (lf 47830433718291)) (lf 4362477609) (lf 16711950551) (lf 3211559)) (node (lf 86441664369572614550798358) (lf 1116998273120764056) (lf 7181459491) (lf 3244369))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 125905692565667) (lf 1859779) (lf 138554371768524)) (node (node (lf 14027071633) (lf 126455112319016) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786292748) (lf 909391) (lf 3227907)) (node (node (lf 1261025489527685140) (lf 15301640259) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187619) (lf 6376104027) (lf 3457327)) (node (lf 35736342732825) (lf 846779546229620890) (lf 130307497681061) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 16912539772) (lf 92919001391241) (lf 92919001391241)) (lf 8412526040113757855876) (lf 98530627489893313900199942) (lf 1657385143260282928)) (node (node (lf 14161207443) (lf 16644407340) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 6107619411) (lf 3211535)) (node (node (lf 102814874558611) (lf 17047289928) (lf 102814874558611) (lf 102814874558611)) (lf 1387137825643986964) (lf 15101305051) (lf 3391803)) (node (lf 106113677893785) (lf 139101174472877) (lf 13208400238163494748198) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 140200686117023) (lf 7449976939)) (node (node (lf 385055) (lf 94568469331996) (lf 385055) (lf 385055)) (lf 1333091880732491784) (lf 745551) (lf 974951)) (node (node (lf 99516339658901) (lf 12482895930) (lf 99516339658901) (lf 99516339658901)) (lf 26941189365801) (lf 65426780905495) (lf 3326235)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11437512784544167936022) (lf 53332690051105) (lf 3424585))) (node (node (node (lf 10000343173) (lf 11274616839) (lf 10000343173) (lf 10000343173)) (lf 55528894308389) (lf 869299194305118368) (lf 7315693613)) (node (node (lf 3288473609) (lf 94569274638376) (lf 3288473609) (lf 3288473609)) (lf 58827831877675) (lf 100344827939109294114897932) (lf 16980476092)) (node (node (lf 2080563219) (lf 125357211287616) (lf 2080563219) (lf 2080563219)) (lf 97318524526761) (lf 1843401) (lf 3424553)) (node (lf 10671579287) (lf 34638576050203) (lf 15504007331) (lf 3424599))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 125905692598437) (lf 11953832472922519257092) (lf 1957999)) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (lf 130303739125925) (lf 1712209) (lf 3326211)) (node (node (lf 88520954912905) (lf 2031811) (lf 88520954912905) (lf 88520954912905)) (lf 417811) (lf 14832853147) (lf 3391797)) (node (lf 53330676293661) (lf 106115557187741) (lf 130307497435301) (lf 3539297))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 56628003282983) (lf 7896134315035445444742) (lf 1007735)) (node (node (lf 15944596496403) (lf 105565196386356) (lf 15944596496403) (lf 15944596496403)) (lf 4228243499) (lf 1761491) (lf 3326223)) (node (node (lf 837756402579759250) (lf 15435874383) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973740181) (lf 14832853149) (lf 3350935)) (node (lf 123708011454621) (lf 139100905971869) (lf 1071984270166999206) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 1581121) (lf 7449960491)) (node (node (lf 1187975) (lf 10469531676) (lf 1187975) (lf 1187975)) (lf 101716168319113) (lf 1794253) (lf 8389615723)) (node (node (lf 12147957909) (lf 125356808634426) (lf 12147957909) (lf 12147957909)) (lf 4362477615) (lf 12618104422856248573974) (lf 3440927)) (node (node (lf 8117414157133615890572) (lf 138553766936676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101716973658265) (lf 1585320401457250336) (lf 3162443))) (node (node (node (lf 11074183301) (lf 12080021511) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 1597507) (lf 68726792429645)) (node (node (lf 82209907429036952849055752) (lf 11274838056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102815948431523) (lf 15906480325) (lf 2089198)) (node (node (lf 963857191877664902) (lf 17047224384) (lf 963857191877664902) (lf 963857191877664902)) (lf 97318390276241) (lf 1646745) (lf 3162411)) (node (lf 1318945) (lf 11585104751532957843482) (lf 59930162274341) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 15033491552) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 13490495621) (lf 13503516619794991923246)) (node (node (lf 5570224147) (lf 13087637548) (lf 5570224147) (lf 5570224147)) (lf 130304812884133) (lf 53331750363153) (lf 3482023)) (node (node (lf 32437673631771) (lf 2080963) (lf 32437673631771) (lf 32437673631771)) (lf 12148170899) (lf 68725987057755) (lf 3522869)) (node (lf 53330676293649) (lf 139100906021045) (lf 1062975421309026468) (lf 3424613))) (node (node (node (lf 42334217805837) (lf 105563317338136) (lf 42334217805837) (lf 42334217805837)) (lf 6912598055) (lf 44535120453641) (lf 1007715)) (node (node (lf 29139004497941) (lf 12080242740) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 14698569875) (lf 3424531)) (node (node (lf 51129237069845) (lf 16913129596) (lf 51129237069845) (lf 51129237069845)) (lf 846777897163571364) (lf 15101304989) (lf 3473729)) (node (lf 8265006124671624741008) (lf 4362592315) (lf 136904835916005) (lf 3375473)))) (node (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (lf 55528088969251) (lf 175926223028256) (lf 7315742821)) (node (node (lf 1433735) (lf 13892812828) (lf 1433735) (lf 1433735)) (lf 8560081976655523119240) (lf 5436448837) (lf 8255135803)) (node (node (lf 12147925125) (lf 17047175226) (lf 12147925125) (lf 12147925125)) (lf 35737416605713) (lf 1761481) (lf 3178789)) (node (node (lf 2080595991) (lf 17047535718) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 6913040483) (lf 3293515))) (node (node (node (lf 1105927) (lf 12885426183) (lf 1105927) (lf 1105927)) (lf 95119098552483) (lf 811075) (lf 139104127590605)) (node (node (lf 10805715081) (lf 13892911144) (lf 10805715081) (lf 10805715081)) (lf 102266259726498) (lf 8707854109071898083468) (lf 17114710206)) (node (node (lf 13745439023113) (lf 14362001475) (lf 13745439023113) (lf 13745439023113)) (lf 864788446912512144) (lf 16711950489) (lf 3391789)) (node (lf 35736342749209) (lf 102816351084699) (lf 1603340847750348836) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 15436144742) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412526040113757855906) (lf 15369543813) (lf 7449976881)) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486540) (lf 114912724066449) (lf 3178761)) (node (node (lf 50031738740763) (lf 125357748158536) (lf 50031738740763) (lf 50031738740763)) (lf 1482805) (lf 53332555702301) (lf 3473719)) (node (lf 123705863954589) (lf 106115557138605) (lf 61029808136231) (lf 3359079))) (node (node (node (lf 95117487743109) (lf 10201194520) (lf 95117487743109) (lf 95117487743109)) (lf 783718705347707014) (lf 12101424440460528091144) (lf 811059)) (node (node (lf 10182836931262867980292) (lf 125356405981236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11745452199) (lf 14161584277) (lf 3227925)) (node (node (lf 10478164982626875818004) (lf 125358687682646) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 846777897163456660) (lf 16980353181) (lf 3178821)) (node (lf 2885984291) (lf 4362592287) (lf 136904835915945) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 106115691405471) (lf 1117020816129425608)) (node (node (lf 918828892453707908) (lf 138548666662936) (lf 918828892453707908) (lf 918828892453707908)) (lf 1333091880732508196) (lf 8560226109437932765320) (lf 1728691)) (node (node (lf 10537312403) (lf 12482797626) (lf 10537312403) (lf 10537312403)) (lf 16040583343) (lf 1761367) (lf 3490073)) (node (node (lf 121506840682651) (lf 125359358771296) (lf 121506840682651) (lf 121506840682651)) (lf 1396180759832051734) (lf 12913148743045081579550) (lf 3342663))) (node (node (node (lf 4630683653) (lf 10201653272) (lf 4630683653) (lf 4630683653)) (lf 24741763391493) (lf 106115691389105) (lf 68726792478765)) (node (node (lf 1140957193) (lf 16644276252) (lf 1140957193) (lf 1140957193)) (lf 32438747504683) (lf 5167947789) (lf 1711436586065690716)) (node (node (lf 2080579607) (lf 13893107776) (lf 2080579607) (lf 2080579607)) (lf 3288670225) (lf 15101255833) (lf 3227943)) (node (lf 10805829787) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 3227987))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 125906229436579) (lf 1613893) (lf 138554371768492)) (node (node (lf 14027202705) (lf 16644374568) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786243596) (lf 1712335) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 15302418532) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3557187603) (lf 6241869907) (lf 3178801)) (node (lf 53328528777241) (lf 855786745484361882) (lf 130307766132933) (lf 3473761))) (node (node (node (lf 7379382255801213173892) (lf 2080775) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1368103) (lf 98531217785703672605851654) (lf 1657385143260282928)) (node (node (lf 12013756563) (lf 138550008840236) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 5839151123) (lf 3244303)) (node (node (lf 120407060603027) (lf 14362001487) (lf 120407060603027) (lf 120407060603027)) (lf 169328347742228) (lf 139103322218715) (lf 3440955)) (node (lf 123705863938201) (lf 139101174472861) (lf 128108608643239) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 12013854883) (lf 140200551866543) (lf 7315742763)) (node (node (lf 647199) (lf 98966515908636) (lf 647199) (lf 647199)) (lf 101716168335525) (lf 876623) (lf 974935)) (node (node (lf 10537345173) (lf 13893058618) (lf 10537345173) (lf 10537345173)) (lf 35737416622125) (lf 12618104422856248672326) (lf 3391773)) (node (node (lf 8117414157133615939732) (lf 17047486560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 53332689952801) (lf 3457353))) (node (node (node (lf 11074084997) (lf 11275395112) (lf 11074084997) (lf 11074084997)) (lf 55528088969221) (lf 869299194305052832) (lf 8389501005)) (node (node (lf 3288604689) (lf 98967321215016) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 15906513101) (lf 16980345020)) (node (node (lf 5838659603) (lf 126456722931776) (lf 5838659603) (lf 5838659603)) (lf 106114751783085) (lf 2040033) (lf 3457321)) (node (lf 12819095707) (lf 11584834533905444192282) (lf 1035953273856082082) (lf 3473751))) (node (node (node (lf 1122313) (lf 14362001415) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 11953940561512599404548) (lf 7449960551)) (node (node (lf 1812111379) (lf 102266124582956) (lf 1812111379) (lf 1812111379)) (lf 130303739125901) (lf 53331750395977) (lf 3350935)) (node (node (lf 12416458905) (lf 16912449603) (lf 12416458905) (lf 12416458905)) (lf 3959840787) (lf 14698569883) (lf 3424565)) (node (lf 35736342700049) (lf 139101174472891) (lf 1062977070778040516) (lf 3309923))) (node (node (node (lf 24740152582149) (lf 94568200896536) (lf 24740152582149) (lf 24740152582149)) (lf 6912548903) (lf 8486430125394151096454) (lf 974947)) (node (node (lf 29138736029715) (lf 12080144436) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 1794259) (lf 3457297)) (node (node (lf 981871590655615122) (lf 2031695) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996995733) (lf 139103053766813) (lf 3375425)) (node (lf 106113677861009) (lf 139100905906333) (lf 1044962122311188646) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 35738356162593) (lf 7181459499)) (node (node (lf 1302673) (lf 13087506460) (lf 1302673) (lf 1302673)) (lf 128105521225897) (lf 1794243) (lf 8389615707)) (node (node (lf 99516339626117) (lf 126456320278586) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 14430134471) (lf 3490079)) (node (node (lf 2214846491) (lf 17047519332) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 1585320401323032608) (lf 3195211))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 565315) (lf 68726792429613)) (node (node (lf 9731940489) (lf 13087604776) (lf 9731940489) (lf 9731940489)) (lf 95669055742114) (lf 13758931085) (lf 17114710206)) (node (node (lf 963857191810515078) (lf 13422362691) (lf 963857191810515078) (lf 963857191810515078)) (lf 106114751766673) (lf 2039961) (lf 3195179)) (node (lf 18144022470681) (lf 11585104749883086422042) (lf 1603340847750594628) (lf 3342685))) (node (node (node (lf 40133852274697) (lf 15301640199) (lf 40133852274697) (lf 40133852274697)) (lf 125906229502117) (lf 125907571875973) (lf 140203773452463)) (node (node (lf 5570256915) (lf 109962706092076) (lf 5570256915) (lf 5570256915)) (lf 130304812884109) (lf 5436416017) (lf 3522821)) (node (node (lf 32437539397651) (lf 13422420040) (lf 32437539397651) (lf 32437539397651)) (lf 12550824099) (lf 53332555816989) (lf 3359031)) (node (lf 87046200935750735069642768) (lf 103916399599773) (lf 1062977070777794724) (lf 3457381))) (node (node (node (lf 9887797112474236461060) (lf 10201096216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 88859811084653856798556166) (lf 44535120437257) (lf 1007699)) (node (node (lf 29138736029701) (lf 13893009460) (lf 29138736029701) (lf 29138736029701)) (lf 91277957943850287122169894) (lf 1728709) (lf 3522835)) (node (node (lf 51129505521685) (lf 2080847) (lf 51129505521685) (lf 51129505521685)) (lf 846777897163571348) (lf 123709890863261) (lf 3506497)) (node (lf 8265006124671490523280) (lf 35738356244527) (lf 128108608659657) (lf 3408241)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 29140078338083) (lf 1441187619047604256) (lf 8389501035)) (node (node (lf 1433759) (lf 117658213859356) (lf 1433759) (lf 1433759)) (lf 8560118005452542083208) (lf 6241787981) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 12885450816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477613) (lf 2040023) (lf 3195173)) (node (node (lf 4228112407) (lf 16913465468) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 7181475939) (lf 3342667))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 99517145063587) (lf 1614019) (lf 139104127590573)) (node (node (lf 11879456905) (lf 117659019165736) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 663631) (lf 3162371)) (node (node (lf 18143619768329) (lf 14362894422) (lf 18143619768329) (lf 18143619768329)) (lf 1466419) (lf 16711753881) (lf 3440941)) (node (lf 53328528793625) (lf 855787295844221098) (lf 128108474425541) (lf 3342687))) (node (node (node (lf 92918464454789) (lf 2031623) (lf 92918464454789) (lf 92918464454789)) (lf 8412490009117514285188) (lf 8412634141899923931268) (lf 7315529777)) (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (lf 8707709974640019669132) (lf 1008921229322191048) (lf 3178765)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 169328347856932) (lf 68725987057693) (lf 3506487)) (node (lf 106113677910169) (lf 106115557138589) (lf 65427854647335) (lf 3408231))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 1035923583015338118) (lf 1477220814650114056) (lf 679987)) (node (node (lf 86321931657363) (lf 16644472884) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 1810629) (lf 3375385)) (node (node (lf 10478164982626875768844) (lf 126458199326806) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 4228177943) (lf 139103053652125) (lf 3227973)) (node (lf 6644080675) (lf 4228341807) (lf 136904835899593) (lf 3506545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x164a4d2c31f0835 0x165a4d3c5570b06 0xe1a4d4c4d10aba 0xff44d5c5110cfe) (w 0x178a4d6c1310b0a 0x144a4d7c2750ca6 0x26ce34789b18256 0x26d60f581dd0145)) (q (w 0x1d1e37188110e8d 0xe1a4dbc8190e99 0x1a6435149b98eae 0x26f6369874e9377) (w 0x1aaa4dfc3e10d59 0x20343cc49c18ae6 0x270e00184910d8a 0x271604b80990825))) (q (q (w 0xd823bcc6d90ef1 0xc2c14e49c78682 0xd0c1af49c9809e 0x27363fe87d69397) (w 0x27462dc89cf8ea2 0xc362c6c70d89 0x1b0c40986e48d8f 0x5544e9c0030126)) (q (w 0x5fc0be807302ae 0x275e407877293ab 0x2766003801104bd 0x1dbc4edc8230ead) (w 0x277e41187dc93bb 0x1a224f0c3970d25 0xe3c21549e389ea 0x279e40c881693cb)))) (q (q (q (w 0x107435289e98ee2 0x27b64f4841c93d7 0xaf24f5c1d313d5 0x27be17082dd040e) (w 0x206a4f8c34306c1 0x1a9c1b089f3937a 0x8b41af49f58686 0x27e6276851893ef)) (q (w 0xd7a4fdc23306bd 0x157c2c949fd844a 0x24c36786ec8b27 0xe22376c7870d9f) (w 0x46c1bd49ff8692 0x1b8c40886dc9403 0xe1a02ec09300ba 0x52236ec34907ea))) (q (q (w 0x200c3404a03809e 0x281e4118814940b 0x200e34086a51006 0x28263a688190e01) (w 0x1b643aa4a0b828e 0x283630d86ac8eab 0x1eb2507c4ef0d11 0x203c3ad4a11901e)) (q (w 0x284e2be86b28eb7 0x4ca50ac1c50845 0x1a22099c1ad01c2 0x18042e84a1789e2) (w 0x1d8636c87609433 0xdda3f0c80f0fc1 0x1fda50dc3550212 0x1dc42114a1d93ce))))) (q (q (q (q (w 0x1f263e587c8943f 0x27a42114a218eee 0x28962fa86929447 0x170634985c10d11) (w 0x1aba513c3f30d71 0x16ac3444a298afa 0x1a0c27b85d29457 0x28be25c864a945b)) (q (w 0x124437288130f2d 0x208c37f4a318126 0x28ce0a287578eae 0x1aba51ac8230fe9) (w 0x276c3944a378a02 0x231a51dc3891473 0x1aba51ec399072a 0x20ec00b4a3f87c2))) (q (q (w 0x203c3ea49099212 0x290627880e88fab 0x1cda521c24911c1 0x26dc3b847379026) (w 0x9241c78298948b 0x4041bb4a478666 0x206439e4a4986aa 0x165a525c7710e7b)) (q (w 0x1ab2526c6d10f86 0x1f12527c63f07ca 0x102435c4a518da6 0x29561a9837494a7) (w 0xf1252bc23f06e9 0x8141314a59854a 0x1f4a52dc2a30542 0xcc40514a5d9032)))) (q (q (q (w 0x1d063fe874094bf 0x1b643894a61903a 0x298e36a87508e27 0x299617c81ab0145) (w 0xe12203c4070145 0x1d441b24a678682 0xd8a534c7d70daa 0x114c2e94a6b8682)) (q (w 0x29be3fe881c94db 0x29861638a610d45 0x287a538c6990d49 0xd9c368c74d0da2) (w 0x287e1f583748e9b 0x12ce25a84b30d55 0x1c3a539c5a90ba5 0x90c50f470f9032))) (q (q (w 0x29d631f85d0943f 0xfac53bc24306f5 0x29ee2d485ce94f3 0x1f5c36a875106cd) (w 0x29fe17f80a294fb 0x1f72540c2b505b5 0x103405147dd946a 0x2a0e2168a358816)) (q (w 0x15f4542c3e70d5d 0x2a261f686ae950f 0x15f4545c3db0d5d 0xf140d58a7e951b) (w 0x2a3e0d38a7f8782 0xf12203c405080d 0x1d8c1d94a91856a 0x104405146db8db6)))))) (q (q (q (q (q (w 0x9441bc4a93881e 0x2a5e30289e0952b 0xeca54cc3d10781 0x124254dc34907ea) (w 0x114c2e747978f2e 0x2a7e33c86a4953b 0x24aa550c2b5077d 0x264a551c1e503ce)) (q (w 0xd7a552c8ff045a 0x19e42dd8aa7939e 0x25c0fb4aa98cea 0xc041df41f383e6) (w 0x19aa0fbc65b060e 0x2ab61948aab89b2 0x2abe13a827313a5 0x1242558c59d0b71))) (q (q (w 0x28a3cac6c10f2a 0x174217dc0c305f6 0x281c3b14ab38482 0x94c22e85d2940f) (w 0x2ade2768688956b 0x16a422985f70ba5 0x2aee27785049573 0x3ec35f88110df1)) (q (w 0x30c05146f98006 0x1ba43f8876a957b 0x75c02d84da8dd3 0x1b8c36087190f46) (w 0xa1c14682f10126 0x15340b740b18162 0x2413240db81b6 0x208c3d4425d84ba)))) (q (q (q (w 0x1b062b58aba84cb 0x1dae0e98a230d45 0x106a3d1c26f0511 0x9bc14347a993ba) (w 0x16e433a86a28fe3 0x1f4e3e988171577 0xfd435189e90835 0x4ac4c24abf8d32)) (q (w 0xc7c3188abe9583 0x1a3413783849587 0x11ac2fb85ee958b 0x134c2404ac78b52) (w 0x16a42fc8ab29593 0x2b2e33a85b89567 0x206c3eb8acd8d4e 0x1d3c3a886d30daa))) (q (q (w 0x1d3e4eb87028da7 0x2b460a28acf8832 0x1c1a22bc4570ba5 0x6b40b84ad38f96) (w 0xbf410682bc835b 0x9ac1ff8384841b 0x2b5604182e085fb 0x1ed424886c90f35)) (q (w 0x1e6e113828c8d93 0x17423dac0830329 0x16c0a54ad78bf2 0x108a56dc1c715b3) (w 0x18b42dc4add863e 0x6b2570c59d15bf 0x297439540e181c2 0x1c12571c5bd035b))))) (q (q (q (q (w 0x52c572c72f0ffa 0xc9402d828d15cf 0x2bae0e2841c95d3 0x165a3ccc7990921) (w 0x275c3c64aed89a6 0x74c241842115df 0x275c3964af189a6 0x2bce12b837a93af)) (q (w 0xa32396c80f0e59 0xe4c34949d793ae 0x1b5636a872e95eb 0x2be61928af78fe2) (w 0x2b1257dc08305bd 0xdda57ec7730eb6 0x28240a54aff8236 0x1b9637280929603))) (q (q (w 0x1c0a36cc6d90e11 0x18a43514703901e 0x2c0e1ee83748e13 0x165a3ebca6f0fad) (w 0x1f5c2db4a6f838e 0x1d1c0494b058d46 0x18a42db47478656 0xcdc19780a2960f)) (q (w 0x2c2e23185e49613 0xe1a586c1e9080d 0x19aa587c12b0d1e 0x2c4e3518b11943a) (w 0xa2a397ca630e5d 0x8b45354a6384de 0x49c09189d2962b 0x2c661a0835e962f)))) (q (q (q (w 0xd2420c89dd161d 0x1f5c2dc4b1b87ea 0x19e433e86a70faf 0x2c7e1ef837c963b) (w 0x1202590c0f50295 0x15ac2a84b2389aa 0x2c9e07a8360964b 0x1c1c3e5875306c1)) (q (w 0x2c8659080f50e0f 0x52a594c3410711 0x20643e94b2b8e0e 0x1fc40d685b88fa7) (w 0x1d3c21147f18b3a 0x4ac597c149165b 0x2cce116828c9663 0x2cd61a883d106f5))) (q (q (w 0x2c3c59bc9dd0839 0x1e7e3cf84909673 0x1a9259dc38f06f9 0x150259ec6990abe) (w 0x15f459fc50509da 0x17944ef87289683 0x2c3c3ab81489687 0xb40a68066968b)) (q (w 0xccc215414d817a 0x205e5268816968f 0x2612526c5fd0d25 0xe5c1be4b498d1e) (w 0x1eb652887ac9697 0x51a528c5ad0d11 0x20343bf4b4d8256 0x204435f80028eff))))))) (q (q (q (q (q (q (w 0x13942c1850e969f 0x2d4e0b2818e96a3 0xb625aac2b50429 0x28a5abc23d056a) (w 0x134c3354b599076 0x2d7631886a896b7 0x1ae25afc0650191 0x3ac1b04b61946a)) (q (w 0x297e19c8a5e96c7 0x230a5b2c34113f9 0xd7a5b3c233044a 0x2b125b4cb1d0da6) (w 0x29ca5b5c6bb07e6 0x186c2eb4a73849a 0xd8c397828696db 0xf2c204842e96df))) (q (q (w 0x2dce03f818c96e3 0x23825bac3411589 0x1ba40494b77845a 0xc4c19386e98806) (w 0xccc1d3842c96f3 0x10244bc840696f7 0x1c7e409871e96fb 0x2116422884d0931)) (q (w 0x26e2426c64d0cd1 0x175a4dcc3f31046 0x204438c4b7f849a 0x198238cc0930dc6) (w 0x193435e4b818c9a 0x1aea5c2c6691707 0x83c3444b878812 0x17a62f485189713)))) (q (q (q (w 0x1c2a5acc90f16b1 0x1b160af80030d8a 0x2812385c2670711 0x5941e04a059046) (w 0x2e3625780c89717 0x1c725c7c3350145 0xc11d86bf1022 0x2e4633e85b88d7f)) (q (w 0x29925c9c5ab0429 0x208c3b140c38186 0x299615e82d88ec7 0xc22361c6c30005) (w 0x8ac363430984f6 0x17aa5cac347068a 0x1240994b9788d6 0x36e0c580da8267))) (q (q (w 0xada0a6c0470299 0x11c035418b8602 0x11be220846e80d7 0x16ba236c44108d9) (w 0x132c32d45af888a 0x117e21f845e8cb7 0x9f213fc04b04fd 0x132c32c427d8096)) (q (w 0x4d602481348cb3 0x137a09bc049026d 0x131c27044df898e 0x19e0238066898f) (w 0x287a034c04700d1 0x132c17d44e186a6 0x136e25f84da85f7 0x119a232c04508c9))))) (q (q (q (q (w 0x1142344467808a 0x113621b844c88d3 0x161a227c437089d 0x131432a45878986) (w 0x169e21e85a68cab 0x9da275c43b09d5 0xd4c53c42778086 0x29e62778b24943f)) (q (w 0x1724d7c68d135d 0x284547405d807e 0x7de26581f68143 0x2c5a4d6c68f1359) (w 0xc945bc4a8f8082 0x2c625f80b0962f 0xa366c6cd0005 0x1b5c01540038d96))) (q (q (w 0x1b2e37380928057 0x24a36bc6e30125 0x1bbc05a40938dd6 0x1b8e37980d8816b) (w 0x362373c6f501b1 0x1bdc06c46eb8de2 0x1bbe38b81a481b3 0x80a0d2c7150349)) (q (w 0x1d1417b42038e36 0x12463ce849085ef 0x13aa256c7a10959 0x1f3c2d344eb8f4e) (w 0x1bc63f386188b4f 0x1a0230cc7e90c31 0x201c34046f3900a 0x1bde40586808deb)))) (q (q (q (w 0x1baa340c8090d01 0x208c37846eb9046 0x1c563fe878e8de3 0x1fea38bc7fd0fc5) (w 0x1ff405a471b8ffa 0xbde3fe82f6816b 0x1e42256c7fd0959 0x1f2c3d847458f96)) (q (w 0x1bbe3e586ee8f1f 0x1b8a3b2c8190ec9 0x206410146e39032 0x1bce40c86f28407) (w 0x1b9a3c6c80f0f19 0x203c37a46e7901e 0x1d0e3bd87428deb 0xaa399c77b0e65))) (q (q (w 0x1dec06c402b8ef6 0x1cd6408873481b3 0x1b5a3bdc8110fd5 0x204c37046d79022) (w 0x1bee40986fa8dc3 0x1e5a361c8130d85 0x20343c247919026 0x1bf640686fc8f0b)) (q (w 0x1c9a390c80d0e41 0x20342754727901a 0xe3de800289d7 0x1242049c7bd0125) (w 0x1db438644918f7a 0x1b363b686cc8e1b 0x5a222c445002d 0x124c00b443f887e)))))) (q (q (q (q (q (w 0x110e22180168927 0x5a21ac435002d 0x125c00b44418882 0x1db64208016892f) (w 0x5a3cbc93b002d 0x235400b479d9272 0x1e9e45b80168f43 0x5a3d8c955002d)) (q (w 0x225c00b47bd928e 0x1f3e49f80168f97 0x5a3f1c8f1002d 0x253400b47e79242) (w 0x1fae43c80168fd3 0x5a3fdc951002d 0x4c24c40179286 0x2e00584988027))) (q (q (w 0x119200ac0150931 0x10e423344658872 0x11a621c846888cf 0x119a232c4c108c9) (w 0x130423444678982 0x11be264846e88d3 0x10d2236c4c908d9 0x13422044359086)) (q (w 0x126601e876c8883 0x1e72264c84b0f2d 0x20cc3d0476d9092 0x1e7641787a68f2f) (w 0x1ef23d0c8690f61 0x20ac3e547a790b2 0x1ef642887ce8f63 0x1f9a3e5c8370fc5)))) (q (q (q (w 0x21843f447cf907e 0x1f9e41387ea8fc7 0x5a3f4c8650ff5 0x26c050401790aa) (w 0x2c60cc80b08143 0x1c743cc86350475 0x14123f5cb4f0d8e 0x1a1c1ab87fb887e)) (q (w 0x20160b584968ffb 0x125c40283590789 0x20261a08386900f 0x202e445822d1145) (w 0x4da406c6870a09 0xf12407c1510a42 0x201e2a6880706ae 0x15642b086950f31))) (q (q (w 0xf0a408c6a90d46 0x204e20380a302c2 0x290240cc6291185 0xcdc409482386b2) (w 0x322197c3cb065e 0x20141e0481380be 0x12e425a85049057 0xd141a386c69083)) (q (w 0xb3c166803a90ab 0xd641ab8496859b 0x21e64db8758859f 0x225e1a0880906c2) (w 0x274a45bc4ef0aa1 0x1efa46ac4350992 0x187c51848f18d9e 0x214c4e94921862a))))) (q (q (q (q (w 0x88c49cc94112d2 0x22d44e9493b930e 0xe4c1bb493f9176 0x19b41d8494387c2) (w 0xd2413582a7070a 0x2536114828c928f 0x19aa4a8c74f0295 0x1bb42344955863e)) (q (w 0x1cb43fc46ed8982 0x19aa5bcc66b164b 0x8a45584b998636 0x2e761348a8e9737) (w 0x2e7e00a80130fc5 0x251a5d0c1d31635 0x289c587494787fe 0x2e761358b9c9747))) (q (q (w 0x1ec25d2c05b1591 0x24225d3c0150026 0x106a5d4c0150026 0x543cb4bab862e) (w 0x1cec1574bad8026 0x2ec630a8baf8006 0xdda5d9c4d11461 0x1c125dac355020a)) (q (w 0x90c1ba4bb78e2a 0x2bbc2414bb986a6 0x16c1928af09777 0x2ef6192841a95e3) (w 0x2efe08b81050fc5 0x1f3a5e0c7330f25 0x2f0e00a80130016 0x54009800b0f95)))) (q (q (q (w 0x2eb60058bac978b 0x2f1e18c8071058d 0xa225e4c6b911d1 0x13a43754bcb80a2) (w 0xab43cf86c7151e 0x1d403983ad0552 0x1b2c1a482c70586 0xeb620083ff0d9e)) (q (w 0x52c0a28055151d 0x2f3602d828c89d3 0x2f3e02a81d10295 0x2a0a5cfc00b173d) (w 0x1aaa5e8c433066e 0x17ec2f64bd38c36 0x2ea60058ba897ab 0x1fe25ebc59d0bc9))) (q (q (w 0x1e142334bd98f1a 0x118423c4bdb8d96 0x19342e785eb088e 0x1c6c33586690c36) (w 0x198a5eec5a90e2a 0xc1432d4bdf8c9a 0x17425f0c5eb0bde 0x1a225f1c5a90bea)) (q (w 0x1f243ff40e581ca 0x144413286fe97cb 0x74c0e288a097cf 0x2fae32686b497d3) (w 0x2f125f6c2290b71 0x2f1631e88f791ee 0x1e2a5f7c7db0b75 0x2b9c5994bf194ba)))))))) (q (q (q (q (q (q (q (w 0x2fce112874c95cf 0x27c25faca450839 0x8945e646d18da2 0x2fe6397828c97ef) (w 0x2e9a5bbc22516ed 0x249c5e14ba78016 0x2f0e2dc8944924f 0x1dc15687950dbd)) (q (w 0x2e0a5fdc2c70586 0x29141af4b8387e6 0x2ffe02d896097fb 0x16e2600c59b0b71) (w 0x2e02601c61d0b3e 0x4c3ce4b818c36 0x1e62602c00b002a 0x9541be4c078c56))) (q (q (w 0x22f645e8c049813 0x301621d843d1409 0x302e0de81a10289 0x303618883f70835) (w 0x303e0de83f90839 0x304625f84c30b29 0x19ac17985b5050d 0x198a609c3130cd2)) (q (w 0xbc417a82870b6a 0x111434445b58626 0xfb44464c158886 0xfd420d4c1787d6) (w 0x13143344c19864a 0xea41be4c1b897e 0xf841f68892983b 0x10401f8148983f)))) (q (q (q (w 0x308e0e6841c9843 0x24220e5c1cb0b2d 0x8742dc4c25822e 0xc6c19288d0984f) (w 0x30ae1f986b69853 0x107218cc3190519 0x4c3f44c2d83a6 0x30be4ba80150016)) (q (w 0xe1a3f6c7ed0ca9 0x7ec1454c318802 0x8bc1464c33851a 0x16ac2ea4c3580a2) (w 0x30e60e786ca986f 0xe1a618c1271861 0xa1a61dc385173a 0x1e6a61ec21904d2))) (q (q (w 0x30f4363879b80a2 0x310618f88ac987f 0xeca613c5a1184d 0xf74446419d833a) (w 0x1b242b14c4387be 0x6fc09381488d93 0x22841f488de988b 0x31260e78422988f)) (q (w 0xd245624c4b8646 0x313e10d86c2989b 0x2c0a628c3550fcd 0xd4c6124b0384ae) (w 0x30961ba837d06aa 0xa2a629c7370dc9 0x22545184c5586fe 0x16843634c579052))))) (q (q (q (q (w 0xd246184c598f32 0xbf61a482fc9863 0xeca62dc59f0b6d 0x31761fc841d032e) (w 0x25ea62fc6291229 0x1a22630c95b08d6 0x1b2a631c4f506aa 0x10ca200c40107fe)) (q (w 0x1e3440d4c65866e 0x5540db817c98cf 0x18463088a04836f 0x31a61aa83530fc5) (w 0xdea50ac3251429 0x1e5a635c3e9020a 0xd541a9825704b6 0x2332636c37706fa))) (q (q (w 0x2282637c88f07c6 0x2f42638c8df07c6 0xc6c5894bd187ba 0x1c343cf4c738c62) (w 0xec41d9860f02be 0x9f2069c3b301a6 0x17bc2f5815f860a 0x1c361ef837684fb)) (q (w 0x29c263ac63717d9 0x27cc1af4c7793e6 0x18a41168c798d46 0x1a8c50e866098f7) (w 0x273440e86a298fb 0x320638187c498ff 0x2f42641ca1d0cc5 0xf7c4484c858726)))) (q (q (q (w 0x175401b8908990f 0xdf4342835506a6 0xe4c581825707ba 0x288e51186a8806f) (w 0x1a8434a86970f3d 0x322e08a8b349913 0x32361a5834d0d85 0x8a418d862d0fe1)) (q (w 0x4a409289d2991f 0x139427389c29923 0x144079814a9927 0x325e0718136992b) (w 0x2dba64cc7170eb9 0xdd25b7c22d0682 0x326e124835107a2 0x2a825c5c3591715))) (q (q (w 0x7c4a84aa186ae 0x7e07b874d0846 0xc0e18183050d6d 0x1a8a182c3971935) (w 0x1c6c3ba495193d2 0x107c64ec66b1937 0x32860e0841c993f 0x1bd440d4ca387fa)) (q (w 0x329e2b986ae994b 0x1b025d4c5791751 0x15ac5d44ca988ba 0x275e4eb84229753) (w 0x1542655c5a90bdd 0x32be1ad8cad81ce 0x108a658c3fd13a5 0xc945e64cb39936)))))) (q (q (q (q (q (w 0x1aac1f58648996b 0x1c543e34cb78d5e 0xa3457281489973 0x1a4a65dc05b15cb) (w 0x32fe1cb8cbd8c02 0x330656289dd0841 0x2ea2661c1c70289 0x289c1c3490f921e)) (q (w 0x33160958ae49753 0x1d2a663c90f0d5d 0x1ccc5e64cc9940a 0x2c62666c7db1997) (w 0x2bdc3a84ccf8466 0x2f3257bc22516ca 0xc1c32c4cd18e5e 0x2474669c6b90d6a))) (q (q (w 0x335e1ce869299ab 0x224266ccaf511d5 0x14dc2be887301ea 0x5242c7851499b7) (w 0x1c54569878f0902 0x4ac1c4875d0ebe 0x51a2c7c68d08c6 0x244266ec3890eae)) (q (w 0x16c2c78cdf8a3e 0xe7443988b104de 0x244c4858693073e 0x2bd447583410a5e) (w 0x2c5448a458f8a66 0x1c042f789b70b52 0xd0466e814704ce 0x3d4542889099c3)))) (q (q (q (w 0x11b402d8ce119b6 0x1a3c09585331216 0x2bd4475883b0a0e 0xe74458839f10e6) (w 0x337c2c789170d26 0xa242258b9c8b1f 0x1b540a38bcf0906 0x1d4c3a88ad30e8a)) (q (w 0x2c5411684d300b6 0x17d42fd89151216 0x2a3a542c907121a 0xa2c10d822b05ce) (w 0x1b545628bcf0f46 0x1d4c3a889db15a6 0x1a3402d8cdd0e96 0x24341b0834104de))) (q (q (w 0x2a1448b8341120e 0x2f3e29789130b1e 0x27342f1865d0b71 0x2dbc3a5875113be) (w 0x24542ce8b15045a 0x9bc5e7890b0bfe 0x244c54289170d1a 0x10ca542c58f0a5e)) (q (w 0x2f3e0f48b6f8672 0x1ae435a840b0cb1 0x338e2ec860899b7 0xf8447580f51509) (w 0x14dc43983e71122 0x167453e85b8950b 0x180448a82330c5a 0x233c2c78a851162))))) (q (q (q (q (w 0xf8447580f507ca 0x14dc43983e71122 0xc6c02d8ae6950b 0x17ec48a88b11216) (w 0x245a573c5f50bfa 0x233c2c78ae7150a 0xf8447580f507ca 0x244c1f38891038e)) (q (w 0x163e29b88730a5e 0x2a1632686b51239 0x331a3eec7dd0bc1 0x19f4587458f8b1e) (w 0x276c52e83f30b72 0x6d4394872b085a 0x2b9e0958ae5051a 0x108a672c1d30841))) (q (q (w 0x12e43574ce78ef2 0x33ae356864919d3 0x1aba676c53710e5 0x74c6764cef8ad6) (w 0x14cc5ad890a99e3 0x33c421187750e36 0xc9429789130c36 0x243c355858f120a)) (q (w 0x33c61a089f6921f 0xd82679c62d0cc5 0x134c3344cf5948a 0x1dc44db89c699ef) (w 0x10844ee880899f3 0x163c659890499f7 0x33f4542866699fb 0x14cc48584d303a6)))) (q (q (q (w 0x14bc489858f120a 0x1f242cb855317a6 0x24140e984230eee 0x14cc48584d30b1e) (w 0x17825e9c52f1226 0x16743458cfd88c6 0x180429589151222 0xe8452689170d26)) (q (w 0x2a1433487f513be 0x243c4588bd310e6 0x244c299890b09a6 0x293466a452b8a5e) (w 0x1c1e3838144950b 0x331c1f7889101ea 0x14bc48981d30256 0x337c1a0858f120a))) (q (q (w 0xe84439839711d6 0xc7c467890f1162 0x2a142c789050a56 0x2ac2295c90f1162) (w 0x3d456d458f845a 0x2ece26c8bb2921f 0xa625e9c67b0bc1 0x18746034cc78616)) (q (w 0x108464d8666980f 0x1b5c36f807699ab 0x33fe51085948dbf 0x1f32680c2250519) (w 0x28cc4044ce799ce 0x340e26985949467 0x11d623a85391215 0x1de438e8ca30dad))))))) (q (q (q (q (q (q (w 0xca418a88210472 0x1c7651186a9064a 0x246a682cbe31229 0x28c4295860d0d42) (w 0x133c26a89190bc2 0x19dc33d85850b16 0x2d4428985150902 0x9944ef89e70e2a)) (q (w 0x52437f87010e0a 0x20e4483890d03a6 0x341e02d84630d16 0x2c3c0a481bf162d) (w 0x242c488805b0256 0x14bc299851f1226 0xe4c43988eb0682 0x276c41c8693073e))) (q (q (w 0x24143ed86d90fa2 0x1eb42874d09864a 0x343623184809a17 0x1dc433c89b706bd) (w 0x34463148b129a1f 0x2452689c5fd0be1 0x18c431488cf006e 0xde295891b0c36)) (q (w 0x29922c9c1c70b25 0xa7a532c24b0102 0xd8268ac02d006a 0x34125cac367172a) (w 0x1a543514d05842e 0xc544908a311a2f 0x345e30f8d169a33 0x141268dc6530cd1)))) (q (q (q (w 0x2aa463f4d1d888e 0x347e1168aa98b7a 0x34862db86750d41 0x19aa588cb110d51) (w 0x18a42c74d238c52 0x349e5c8835e9a4b 0x1b0c42a80ef06c1 0x2152694c6e50d96)) (q (w 0xd9c1af8d2b81ee 0x2c0658083669a5b 0x2c42697c31b1621 0x28c2698c4d30abe) (w 0x1642699c5850b06 0x279c3d54d0b9a16 0xc8c0ea84228f57 0x34de31485bc9a6b))) (q (q (w 0x328c1fd81d51461 0xa1a69cc41b0846 0x2be43a84d3b864a 0x1a543bc8d3895f3) (w 0x2c4c40085550ab6 0xd7a69ec66b1622 0x1e62141c3850506 0x1a9435184a90aaa)) (q (w 0x350634b86a49a7f 0xe8465e4d438aaa 0x246c3008c5e9a8b 0xfa46124c5f8a56) (w 0x351e1d08692984b 0x1a926a4c55b1a31 0x1eae34b8b510f56 0x2fc62db8bf108f1))))) (q (q (q (q (w 0x106a6a5c5550d51 0x1de43aa87610506 0x1dac48942838682 0xa2c2f2866b08ea) (w 0x33b436a87170e36 0x18a4192826f0d1a 0x24542ce852b1236 0x14944884d4d8bfe)) (q (w 0x33941c589130256 0x33b46a687750eba 0x3396192826f0d1a 0xa2c2f284750cd5) (w 0x1b5438b871b1226 0x2b14660875d03a6 0x1a346768ce50cf2 0x246c314832504de))) (q (q (w 0x17fc48a859d0a56 0x15424e8a3088eb 0x16dc33586950d2e 0x273438d8d4d0516) (w 0x20e4483890d0daa 0x18a4192826f19da 0x24542ce852b1236 0x11d41fe83fb0bfe)) (q (w 0xa2c2328b429983 0x2a3c36180550f06 0x9bc34681230256 0x2d0e33c86a288cb) (w 0x1d7440e84650712 0x87423a83fb1982 0x18a42ce87f1045e 0x243423885ff122a)))) (q (q (q (w 0x14ac48d8839120e 0xc94137868d19da 0x1aec1f9841a843b 0x1dcc34685e30c9a) (w 0x1ca44ef891d0e5a 0x874485805b0516 0x1196676832504de 0x193467b85251225)) (q (w 0xfcc09589110d76 0x119433e8ac50712 0x1cb44ed87f9123a 0x242c02d828b0e52) (w 0x1a346768325043a 0x3b4363421d84de 0x11d6297891288cb 0x1dd438d866b09a6))) (q (q (w 0x18a42fd890b177a 0x14ac48d85f5122a 0x1aee10e8917064a 0x1b643998c550291) (w 0x74c269866b1002 0x120a62ac32500b6 0x11d2660c66b17b2 0x245431486bb18aa)) (q (w 0x245c2fd85f51216 0x33b4295891b043a 0xa2c51c838a843b 0x28e63bc841a8d77) (w 0x193448a86290cc5 0x245c2f785f10b52 0x28e4133826f1002 0x2444236812b0d76)))))) (q (q (q (q (q (w 0x11c4295891b1076 0x147c676821d00b6 0x8743478cde843b 0x2b946828916843b) (w 0x4ac683861b0c52 0x244c48881d318aa 0x8741fd852f0a3e 0x33b402d852b1236)) (q (w 0x1aee33f8512843b 0x298a10ec3250439 0xd544844a39809e 0x14cc4854a6386a6) (w 0x19f42f2421d843a 0x1ebc3b087170712 0x179238bc68d0f66 0x19fc33d83891932))) (q (q (w 0x4ac23187170a26 0x9bc66f87178d1a 0x224262ac90b19da 0x14cc62a470d8e1a) (w 0x3ac0e3870c98ab 0x1a8a386c1470292 0x1c343808c9993ce 0x14cc485805b006e)) (q (w 0xcfc676852b1236 0xd0447583930cf2 0x4ac489821d120a 0xde66f852f19da) (w 0x522672c2650a29 0x2242014d059902 0x18a468485b88113 0x22437481bf15ca)))) (q (q (q (w 0x9ac295891b121a 0x9a436187690b36 0x3384077890701ee 0x874297891300b6) (w 0x20e4676868f0256 0x17bc2d48915045a 0x141c41d846d04ce 0x245c299890b19be)) (q (w 0x188c649408998aa 0x16ec2dc85110892 0x1d643af8a5d0f1e 0x24541168089161e) (w 0x9a42f7859b0b52 0x20e4483890d04ce 0x3dc01b852b1236 0x11b4485805b19c2))) (q (q (w 0x245c283883b0a66 0x337c347812b18aa 0x154c68e440399da 0x138c26985910906) (w 0x1c543c787c90a22 0x100c1c4875d0ebe 0x16c67080eb006e 0x11b429789131216)) (q (w 0x245c283883b0a66 0x337c347812b18aa 0x2241c4440399da 0x4ac3478037161e) (w 0x274a044cced19be 0x34a2271c26b04d2 0xa24145821b0626 0x2b4c0a481d109c6))))) (q (q (q (q (w 0x1d743af89b70daa 0x100c2c280890eb2 0x16c67080f701de 0x244c299890b08da) (w 0x20e4483890d0a5e 0x141c62a89171076 0x33b466f812b0d1e 0x22610e890519b2)) (q (w 0x524335871b0e09 0x1ba2201c1d1064e 0x120c68185b50b0a 0x1c5438d87c5161e) (w 0x1c1438189db0daa 0x134c20181490dfe 0x2c3a2dac12b00b6 0x1c323b4c9db162e))) (q (q (w 0x154c475880d0726 0x51c64480eb01de 0x1b0c3b486ff102a 0x304c22486e50d9e) (w 0x309c33584470896 0x1c544e6871b0906 0x100c48289070daa 0x6fc095805b09a6)) (q (w 0x14ac48d86290b6a 0x17ec48585f5122a 0x337c0448c55122e 0x243441c821d006e) (w 0x9ac374470d99da 0x1c343ae8b0f0712 0x134c20185b5037e 0xdc10e8839121a)))) (q (q (q (w 0x242c02d812b0d1e 0x18a46768cdf0bf6 0x245c04485f5122a 0xde295891b18aa) (w 0x11d2044ca0b1629 0x118c28a4037806e 0x14cc4858a4d122e 0xff40d18905073a)) (q (w 0x22c44ed8265161e 0x1a3c6768127006e 0x5240df8474843b 0x33b4093821d0dfe) (w 0x16145f38148843b 0x49c23a85b5837e 0x87433f868f19da 0x18bc490421d99be))) (q (q (w 0x9da386c3290cff 0x34a439280b31a1a 0xd7c1fd81fb0d86 0x26dc38a8b0f0712) (w 0x1bfc380870513b6 0x3bc347812b0292 0x2cac488890b01ee 0x74c1a0851f0a66)) (q (w 0xe741cb890511d6 0x33b441c8907121a 0x2ce10e80371162 0x1aa210ec6d90291) (w 0x279c28a81490b1a 0x1e4c3c582650db2 0x134c2318d0d0f12 0x1a4c5268c5f122e))))))))) (q (q (q (q (q (q (q (q (w 0x22c4295891b1216 0x2444095868f006e 0x2cc28f853319da 0x163607786c28167) (w 0x2d82059c0b308e9 0x2f6433547698672 0x242c23184d30902 0x17f462f8605122e)) (q (w 0x244434980371162 0xe7405989130a3e 0x20ee29780371162 0x147c488812b0291) (w 0x74c21187730e06 0x24140598ced1226 0x108a059c52f1076 0x33b423a883b83a6))) (q (q (w 0x2c3c1a680fc922f 0x28c437e83fb19f6 0x160c2af855b0f32 0x345c2698d030b2e) (w 0x514095868f03a6 0x4ac4d6805700a6 0x147c29989111216 0x2cc41c8907121a)) (q (w 0x279c3b7826513b6 0x1f243b987030ee2 0x33b40e989170eee 0x14ac48d852f1226) (w 0x1aa434b867e922f 0x189c351467f8d4a 0x15546a449218d2a 0x337a33fc3fd0cfe)))) (q (q (q (w 0x243433f89d3961e 0x246c0568839120e 0x282e67680b30a56 0x26cc2ed85a504ed) (w 0x16963478265140a 0x3f436181fb06bd 0x1a3c1c485a509ce 0x1e7c34a851f1222)) (q (w 0x24342af85550ab6 0x14ac48d8839120e 0x2cc09e801d006e 0x1c9c57686fb19da) (w 0x1b3c37286cb00ba 0x1f24651841d07f6 0x208440f87790eaa 0x20e44868a0b102a))) (q (q (w 0x74c48b80ad006e 0x3f6059801d19da 0x1dbc2d2c67f0839 0x176e3ac89db13ce) (w 0x1e237dc9d319d9 0x242c0bf80531352 0xa8c44886050abe 0xc7c4678249184a)) (q (w 0x1f241b088eb072e 0x207c37087550e26 0xff433f86e51042 0x22c407e86fb07f6) (w 0x74c2ed830b009e 0x245c05980ad19da 0x20e4295891b006e 0x1c7203cc90d120e))))) (q (q (q (q (w 0x24544858b1d00a6 0x180462f86050abe 0x92461282a31122 0x23ac1cb831f119e) (w 0x74c03c83410696 0x14ac48d8839121a 0x13c01b88b119da 0x11d448b830b0166)) (q (w 0x24141ce8a8480f3 0xde01b88b100f2 0x4f409f8bf506c1 0x102c13f829880f3) (w 0x2d2c2158353029a 0x321412483dd06ea 0x1a4c3028a4d0666 0x2ce40b86a8815b))) (q (q (w 0x2e5a07ec1630aa1 0x4fe2d48ac702be 0x63c0c684bb0109 0x7a40ed80a2829b) (w 0x9fe11685bc82ff 0x16ea23ac2230d8d 0xd8225dc35f0cfa 0x2154361852b81e2)) (q (w 0x178a37dc223046e 0x1b2a2f1c2e905ca 0xca4211471d8e4e 0x1ada41cc1c9102f) (w 0x1132483c6570816 0x3502485cb4f0efa 0x8cc5b4490d8ab2 0x245e01b89189223)))) (q (q (q (w 0x1a8a48cc59f18b1 0xd8a4e9c6950c46 0x282e116834701de 0xea2542c3e91401) (w 0x2c5e1bd837907ba 0x305258ec4cb0d69 0x2c4228b4f86b6 0x9bc38b4b698026)) (q (w 0x2da600a8b68972f 0x2af252ac24714a9 0x18f45cf41a7834e 0x22745d34abd92e2) (w 0x2a661a88a98913b 0xa7a5c7c2f9171d 0x52a5d3c29b017e 0x161a5ecc0f700a6))) (q (q (w 0xdf25f3c6c30f72 0xd543e74bf587d2 0x18a45584c25841e 0xf1417f82b698ab) (w 0x24a418f88dc98b3 0x32261278b4a98bf 0x199a66cc3d306ed 0x62c35e4cdf8c9a)) (q (w 0x322608b8c888d7b 0x1e8252bc35314ad 0x3142670c23f049e 0x2d2c1bb823f049e) (w 0x33b612982a298a3 0x2ad408c86830a09 0x342612688d09a0f 0x31fe3148c7f18a9)))))) (q (q (q (q (q (w 0x34760e3855f0165 0x35061aa810506f1 0x2a6a4c5530d51 0x1174683857b0ada) (w 0x208e0b288229a0f 0x2ce2af81cd0165 0x34723eec7dd0cc1 0x29a45584d4d89a6)) (q (w 0x1ad2534c62d0466 0x134c64f4d4f8cb2 0x35463168c9f83a6 0x10cc215840b02fd) (w 0x193c15686189aa7 0x144c3c786808c33 0x179410187de8d03 0x1a3413982a90442))) (q (q (w 0x270a101c3490b3a 0x34fa3efc4490896 0x16745854d5593a6 0x1eb63d685149617) (w 0x355e1eb81650325 0x5fa378c2ad0de1 0x3566215842d0662 0x2b825a3c3e5168d)) (q (w 0x4643e54ae18466 0x2e9c033829e9ab7 0x11b6026846c974f 0x32aa6aec6311329) (w 0x15e447b4d5f8bf2 0x358e08c87e29ac3 0x144a6b2c107114d 0x2f4e13289df17a6)))) (q (q (q (w 0x31644154d6788c6 0x5ac1ac8011000e 0x20ae3148d1e82d7 0x25e400a80130f41) (w 0x347e4f986a898b3 0x299a6b4c6771365 0x3e46274b37966e 0x11e2627c36106be)) (q (w 0x4ac661447989a6 0x35ae1fa88969987 0x5226b6c39906f1 0x13540e88481176e) (w 0x1cbe397835e89ab 0x31664bc800b18b1 0x108c1fb81d50d95 0x1342374d6f8836))) (q (q (w 0x298e1a88a6288df 0x2eb24b8c971173d 0x310c63748db91b6 0x28604b80a0973f) (w 0x22da376c0450dd9 0xd5463548b78aca 0x1ff61ac87fc975b 0x346a09fc5f7027d)) (q (w 0x20b449f4c438626 0x315e44d8c56927f 0x2992635c43b1925 0x10dc4854a658012) (w 0x2f4e3458bd29217 0x324246ac49911a9 0x10c2714c6f8082 0x26ae34789aa89c7))))) (q (q (q (q (w 0x2eca648c4c31a65 0xe3c0564bb3897e 0x1f7e21b87de815b 0x100a58ecb1d16c1) (w 0xca468c440389b2 0x5ae006816a96c3 0x100a26ac05709a9 0x1940a8440380aa)) (q (w 0x15ac3554c938736 0x346e0b485509a33 0x1f6a699c1690325 0x1d5c1c54d718ec2) (w 0x8f45aa47578292 0x1fa25aac3570b5a 0x1fa26b9c24304aa 0x32265da8a571912))) (q (q (w 0x1b1a0ebc71903ad 0x355238cc22b0436 0x279c1b3835f1a56 0x16c0a44d2b936e) (w 0x35de2ad86a89aeb 0x5a41e046358c6a 0x35ee15982d89af3 0x52236dc1530db5)) (q (w 0x35fe0e88d7d80aa 0xdea170c08105c1 0x8a45304d81848e 0xbfc16c4d838c6e) (w 0x361622e880c85ff 0xefa202c4050785 0xb3c5484d878812 0xd9a548c3d702d2)))) (q (q (q (w 0x3d456d8d899412 0x363607c88549b17 0xd826c7c35106ed 0x36464db89e7153e) (w 0x63c0c980b90109 0x364e33686a2810b 0x2932674cce90d59 0x29146784d95872e)) (q (w 0x2f326ccc41b1b2f 0x24b4459862915c6 0x2b8e43a89231266 0x297469b836711f9) (w 0x20ac4ae4d9b936e 0x366c3958cb511e6 0x21c441588829b37 0x29f469b482b9b36))) (q (q (w 0x20ae41588af1186 0x5253ec3d71541 0x35c45624d9b8af6 0x190400a4d718682) (w 0x367e1218a849b3b 0x1fc26d0c4af09bd 0x190c00a47f1864a 0xf5c2be86b31b47)) (q (w 0x369600780091522 0x1fc16e8da10191 0x1a4c1d18429080e 0x367c15a800f07ae) (w 0x3686004806b06ae 0x2d5c6d3c0830029 0x2a441eb8da11b53 0x36a26d0c00f0012))))))) (q (q (q (q (q (q (w 0x3c0048a9107ae 0x245488da69b53 0x13b42364da7801e 0x2a4c34481f70be6) (w 0x2c3c2ed8c9e83ef 0x232443688b30682 0x230445788b9105a 0x33526d5c8bb116a)) (q (w 0x4ac6ba4dad864a 0x200436c8dad10ea 0x36626bac4d30cc2 0x23cc4ae8923064a) (w 0x1a3c1928cfa9b5f 0x220447d892b0256 0x2946d58daf1aea 0x134c6d64cfb836a))) (q (q (w 0x25ec4ac88bf1252 0x11b42f9864d19f6 0x6d40bf868909da 0x7dc25780990192) (w 0x8141058609002a 0xb7416c861b0b92 0xf5c6d08da900d6 0xad400780091522)) (q (w 0xfcc6d283571b3e 0xd0458740999b4e 0x106c43a88ed03ef 0x1fd440089db0ef2) (w 0x22e267dc4d30cd6 0x36644954d759b5e 0x36864c388c111f6 0x65267dccfb1ae9)))) (q (q (q (w 0x366c0c84dab9b36 0x3c0048a9107ae 0x1c6c5ad8d749b37 0x24a26bac41b0eea) (w 0x368267dc92b19f6 0xd5c6cf8cfb1aea 0xcbc18583f30a3e 0xbe40518335056a)) (q (w 0x369c0618d9b035e 0x2a446ce861b0132 0x2c6267dc00f0012 0x22ba6bac771136e) (w 0x35d443888f3179a 0x367c20d87730e5a 0xcd418583f306ae 0x366c0d782f90146))) (q (q (w 0x85c04c800f0186 0x369c15a8cfb05be 0x134c5bc4da187ae 0x22cc3148b79979a) (w 0x21d44918933125a 0x85c1228da11256 0x28c19a8cfb05be 0xbe41978d9b035e)) (q (w 0x369c04c830b0186 0x369415a83d7001e 0x33ee19288c08133 0x2661eb80991541) (w 0x2626d0c325115d 0x367416f40998a6e 0x14bc04c42df848a 0x24b46b88d248133))))) (q (q (q (q (w 0x326c20d4d2591da 0x26629980989ae3 0x1dbc4ed8b7511fd 0x267c69283250836) (w 0x2c341f988c71332 0xd5c6cf80c31b52 0xad46d382df0132 0xf5c00780091522)) (q (w 0x34966c389a0961b 0x1fc44634da987ae 0x36a44c989311332 0x264c314899e8fe3) (w 0x36b62bd84bc9b53 0xad46d382df1b51 0xf5c00780091522 0xb7c04c87f10132))) (q (q (w 0x3c0048a91056a 0xd5c6d383d71452 0x1fc455288c68fe3 0x2a4415a82df0132) (w 0x369c1eb800f0012 0x2d5a3f8c3571b3e 0x366c0d787f1171e 0xf5c0078a29161a)) (q (w 0x1fc61eb8aa11b4e 0x2d52586c099118d 0x36644984b5584f2 0xc2c19788ff1326) (w 0xad416f820505b2 0xf5c00780091522 0x2c3404c83571b3e 0xfcc3f88b551b4e)))) (q (q (q (w 0x2644cf4b5794fa 0x20ac5714b8f9b4a 0x5425e844708a2 0x85c075810f01b6) (w 0x36ac0d785ad042a 0x2ef43e9877081b7 0x31c06d8b8e88a3 0xbe46cd81af0146)) (q (w 0xc2c19782d10186 0x3c0048a9105be 0x369c6d28d9f07ae 0x2d5c10a8a7d16aa) (w 0xd5c15a87f10b5a 0x11446928930818f 0xb7430d83f31326 0x16b45ab8215042e))) (q (q (w 0xd5c063809914fa 0xb7c3f88b55161a 0x2454882b51b4e 0x36944cf83d7001e) (w 0xfcc55040098132 0x31e1ab8a508133 0x2aea06dca090289 0x1d444de89cd1036)) (q (w 0xe2c339838285bb 0xd043978d3a85bf 0x27745ba42f984de 0x67c0a2438b977a) (w 0x11461cb8a56833f 0x11b23e9c39d1499 0xd5c34485170a66 0x16b413c85fd0bde)))))) (q (q (q (q (q (w 0x1f6c3aa8cce8a2f 0x90450c47f195c2 0x2f3c2038d589057 0xf4c2284407879a) (w 0x243f888e69433 0x266c50c890112ea 0x12d432545178a2e 0x90430085d10ba6)) (q (w 0x25d64ba80090b56 0x145e4ba85171329 0x25d65708233154d 0x132e26586b512f1) (w 0x33a4357856f0029 0x145e28b84cb07b6 0x163a415c5ab1055 0x272a2c7c22d154e))) (q (q (w 0xe4c1ba4979939e 0x29f61ea84509433 0x1f7a548c1c51635 0xc743724aa783f6) (w 0xe22571c791061e 0x8b41444b0d819a 0xb8612582e096af 0x172c01c848508bd)) (q (w 0x75436744858a0a 0x2f3e18b883a971f 0xdda692c2571669 0xfd46114d3b87aa) (w 0x366e11283669ab3 0x19a2590c1c71641 0x339c6814da59936 0xd9a6d3c1d3064a)))) (q (q (q (w 0x18c43514d8d9b1a 0x36be27183889b57 0x1aa26d8c1fd175d 0x36d63178db38ac2) (w 0x35da6dbc1fb0711 0x15243864db98c5e 0x36f61d9841b1b77 0x1a926dfc4630a1d)) (q (w 0x1c8c11c4dbd9b7a 0x13640e540038006 0x8e60ea88168397 0x28a2391c2231a51) (w 0x118c23c481787de 0x1aba6e1c4471b83 0xf643564dc587b2 0x37261ea86ae9b8f))) (q (q (w 0x10826e5c3cf0d59 0x17f46a34da59b4a 0x373e28f89829b9b 0x15f42b585791139) (w 0x15ec2b68c2e913b 0x15f44cf4c2f9152 0x28241b14dd1914e 0x258456389929ba7)) (q (w 0x31ea563c9991302 0x108a6eac66d0ce6 0x375e3398bfd97fa 0x19cc07a8cf51429) (w 0x19cc397828c99eb 0x37660d68cb48e5f 0x376e337862d17d9 0x377610b861b17c5))))) (q (q (q (q (w 0x2caa6efcad3028d 0x1f8a6f0c673038e 0x91412c8de11aca 0x359628285d501d6) (w 0x22e26e9cdd315b5 0x230a6f0c5fd0bf6 0x25c26f1c5fd0bea 0x31626f2c56b0af2)) (q (w 0x260a6f3cce90ade 0x1a3c44f4de98d1e 0x6542a681709bd7 0x379c3574ded831a) (w 0x37be34788dc9bcf 0x26d24e8c9d106bd 0x132c05149b58996 0x2a0e2658a828147))) (q (q (w 0x28d253fc4cb14fd 0x132c5494a358996 0x30e26580c29527 0xcba00ac4cb0029) (w 0x132c584432f8996 0x4e26580129613 0x3212005c4cb0015 0x132c5e84c858996)) (q (w 0x5fe265817e97a3 0x2b23b4c4cb0ed1 0x132c68340ad8996 0x2da62658b689a0f) (w 0x220d3c4cb034d 0x132c6a940098996 0x36762658d9c9aa7 0x297a6d1c4cb1b45)))) (q (q (q (w 0x132c2034a5f8996 0x4e41ae83a2880f 0x1a3c28f89848997 0x19fc02b81489be3) (w 0x206c41d841d0702 0x1d4c4de8ad30ee6 0x8b46eb4df383a6 0x340a6fac995064a)) (q (w 0x15142c34df78346 0x1b3c3df8d030b2e 0x328c11c8423062a 0x1d4c4de87c90ee6) (w 0x24dc33f4df989a6 0x161a6fdc957108e 0x28c43df84391366 0x304468181a30d9e))) (q (q (w 0x15542998dfb1842 0x1a9468b83150c5e 0x8e441d841d0d46 0x2b4c3e487731036) (w 0x1d2c3a989bd04ca 0x10e60e986710cda 0x215c4a28ca316c1 0x18a4317855512d6)) (q (w 0x206c41d86a30d4a 0x5a338c66d0ee6 0x34245f147bf86b2 0x20ea4d9c61b0c62) (w 0x1dcc40d82390b4a 0x1de465145a583a6 0xc544108d099a52 0x289c20e4dfb8652)))))))) (q (q (q (q (q (q (q (w 0x74c4de87731bfb 0x2d9c5bb88ac9bff 0x205c6fa88c896ef 0x33526fac80b16ee) (w 0x1ad41fa8e018c9a 0xf6c62f861b122e 0x227451488170d56 0x37e41b080f51bd6)) (q (w 0x213c4b3895909a6 0x1a3c28f85331bd2 0x10546f8867303a6 0x266e345899a98bf) (w 0x25ea265c4150995 0x37c628f852f0d1e 0x1a2c4714c5f98be 0x266c4c148e391ba))) (q (q (w 0x380e347897e9337 0x33fe0e98cff0839 0x8b44ae805b1655 0x1a2c4c84e058ce6) (w 0x1a2c4bd499192fa 0x22fa704c9891c0f 0x25f2462c8c50d16 0x1a3c4ac4e0b8d1e)) (q (w 0x383e00a87bc9c1b 0x113a708cb250515 0x1b3423f862f0f02 0x1e34077850d0d46) (w 0x86c7028b2f13ce 0x16c3b887730456 0x25744be84231bae 0x37541928857128a)))) (q (q (q (w 0x37746eb447f8cda 0x375633681d30ed6 0x15426eeca2d0d11 0x37ac702c01302ce) (w 0x37bc32084ff087e 0x28b45f185d301ea 0x9e41478361063e 0x10e46ea8ab50096)) (q (w 0x317c33985a91abe 0x132c3468e031be2 0x14cc28f846d0d22 0x20842628d08851f) (w 0xca418a8223086e 0xd7c2db8d9318fa 0x18a46888c2117b2 0x382c38189bd0faa))) (q (q (w 0x3834269828f0ce2 0x37c40e9851f0a66 0x317c337866d0ce6 0x257c3458958851f) (w 0x227c34588a48873 0x202c40b89948997 0x1bb2338c22d16ee 0x2e94681850d0342)) (q (w 0x2b4c3a287c90292 0x1cbc3a983270626 0x2cac07a867106be 0x22fa286c05b0ce6) (w 0xf94506495f8d1e 0x25746ed85b911ae 0x273c33789631246 0x19cc4ae822d06be))))) (q (q (q (q (w 0x24a4345892e941b 0x2f663468e0296ef 0x377262fc579124d 0x9f4684c20f040a) (w 0x14cc23685a90bde 0x375628f8bd90d22 0x37a46c5889d0d55 0x27342dc861b1be2)) (q (w 0x19cc1af87510cde 0x257c6ea8e0b045a 0x18a428f85331c1a 0xd7c3a889cd0b72) (w 0x257c6ea8e0b045a 0x375633786730a3e 0x1a3c6edc51f1251 0xa3c6ea839d1bbb))) (q (q (w 0x37565138418851f 0x37ae29485391c11 0x4a6f7c31f1075 0x380e31e8689195a) (w 0x38360e983810839 0x14240a48bb71749 0x2612284c05b0a16 0x293428f899d0d16)) (q (w 0x156c18a8c90976f 0x340c41d82391a2e 0x1f243b9881b0b2e 0x134c0e98753137a) (w 0x175c22c8e049c27 0x1a8c352861b0aa6 0x3816336877113ce 0x1f2420e8df71a51)))) (q (q (q (w 0x208440f87790eaa 0x8dc1118329062a 0x18a463f8d111b26 0x26444278967127a) (w 0x134c34581d30cda 0x33d43388dd69c2b 0x142c6814671864a 0x1d4c56987c9028a)) (q (w 0x3102285c67306c2 0x37d44458dd7102e 0x22fc464850b01ea 0x28940e986711bc2) (w 0xa3c28f86930bfa 0x24fc6fb841c8ce3 0xc5411187790f92 0x3bc410881f0652))) (q (q (w 0x364c3b5835f01ee 0x22fc40c8e130a16 0x22d44168de11bc6 0x19b4339867108fe) (w 0x17ec51285fd03a6 0x11fe147851f0d26 0x369c284868d12fd 0x147c0e988c50872)) (q (w 0x11fc14786930bfe 0x19c429986088ce3 0x19c623f828f0d26 0x238a462c28f176e) (w 0x3d411984cb102e 0x19cc6ff836106be 0x88c2c28d288997 0x1f2407b835f1a06)))))) (q (q (q (q (q (w 0xc5440f850b1c26 0x25244b6897f0652 0x38546888d9310b6 0x134c265899b0c52) (w 0x19cc28f84391322 0x32f423f81d30cda 0xa3c34986710c0a 0x14bc4ad447f918a)) (q (w 0x11fc14786930bf6 0x10e4292895a8997 0x10e623f84cb1bd6 0x261c02d822d0e5d) (w 0x289429788c119f6 0x11fc14786930bfa 0x14bc70444398872 0x10e623f84390a3e))) (q (q (w 0x37844ae8c7b1419 0x289421c866d0ce6 0x10e614786930bf6 0x16440df8c910dd9) (w 0xc9c5d28c030a1a 0x1d4c3e4874509a6 0x1b5414482e50086 0x112421b805b0e5e)) (q (w 0xd7c3a889cd0b76 0x154c337822d0ce6 0x27342dc861b0d56 0x19cc116835f0ea2) (w 0x382c4af869f0cde 0x18a46f4447f8bb2 0xd7c3a889cd0b72 0x257c3378673045a)))) (q (q (q (w 0x10e428f847f1c16 0xa3c34985fd144a 0x259430288ca851f 0x11fe3398b208873) (w 0x37c428f828f17b1 0x132e3368708851f 0x375a285c28f1341 0x375a286c1d3064a)) (q (w 0x2a7410b863f1852 0x24c42fb85a91572 0x19c4552850c8ce3 0x26040e9868b1332) (w 0xa3c1ae89311316 0x19c62b589708a1b 0xa3c463851d0a19 0x26042848da68a1b))) (q (q (w 0x1426147896103a6 0xc942698bbb1075 0x1414223872f80b6 0x2cac23f80eb1ba2) (w 0x1a7c339850909da 0xa3c4b0805b03a6 0x143414789311316 0x31e2284c28f118e)) (q (w 0x2ae454e82170c36 0x19b433985f70b52 0x216e28e89808a1b 0x143628689990d16) (w 0x19cc2868c7b1325 0x1752286c28f0cda 0x111c30d88c5842e 0xc94397876b1bae))))) (q (q (q (q (w 0x25842d481d30cda 0x25c249fc28f0a1a 0x26624a4c56d0af6 0x24c449f895f8d1a) (w 0xe040a4493f851e 0x34ac3b88701083a 0x16c49f8993154a 0x267c0e9850d12c2)) (q (w 0x252c42f89311316 0xa3c1ae866d12de 0xa3c46343818a12 0x146c4c043818702) (w 0xa3c286c68f0a13 0xd7a1c0c381127f 0x33a4338496d85ba 0x1a3c4c046718d5e))) (q (q (w 0x15ac55e497f851e 0x229a4c8c6af0d5a 0x19c414783e708fe 0x252459f499b851e) (w 0x11643208d64941b 0xbb43764b21851e 0x1d141db83b3174a 0x1d4c0e881bf0ec6)) (q (w 0x19cc1b08b2b0e96 0x34fa376c05b0cda 0x7e44f386c71a2e 0x117424187e30f16) (w 0x3dc077880d088e 0x59c48b86ed01d6 0x25c42a88d1b02a6 0x217c4a5896f1642)))) (q (q (q (w 0x239423f88a70a0e 0x267c269866d18e6 0x1764147805b1336 0x252427685a90d12) (w 0xa3c02d847f114e 0x116432085d688ff 0x258423f895e8baf 0x262c1c0897f0a3a)) (q (w 0x17c44cc447f851e 0x99c23085df0c9a 0x1fe41448ba50cc2 0x1f643ea87330e8a) (w 0x36a430585b90fb6 0x16c3378993154a 0xd7423f896109a6 0x14744b0805b1336))) (q (q (w 0xa3c1c0898b12fe 0x33a42b58c588703 0x18f4355447f8d5e 0x5421f45df8af2) (w 0x117422c88450026 0x252621f85d28ddb 0x4c0058015002d 0x2c0098e0e9337)) (q (w 0x2ede073816c9643 0xa3c463893f0701 0x6a405c81f48703 0x375a0d4c18f0326) (w 0x2fc249fc233063e 0x2d0435984470c36 0x3d44538dd107de 0x267c09c866f01d6))))))) (q (q (q (q (q (q (w 0x5125a0c28f12c2 0x26f456987731c1a 0x23945a083610ea6 0x134c0e98673127e) (w 0x24fe14789611316 0x9e455e87fd195d 0x3d45d385d11ba2 0x2c644e3821701d6)) (q (w 0x16a46fc8ab50d12 0x217c4b7835d0bf2 0x13b428381d310c2 0xe044cf851d12c2) (w 0x16323fec28f0272 0x271c3c18223046e 0x24fc6fc84691632 0x14744b087fd1326))) (q (q (w 0xd744bf8507074a 0x217c4a5896f0272 0xa3c4c5893103a6 0xa3c4af458d8bb2) (w 0x340a2c6c58d0f07 0x383450147fd8b0a 0x1f8c1858e050546 0x2e9c30d82790ed6)) (q (w 0x17e42d48d070ba2 0x74c1c081390cda 0x88c6fd493f851e 0x24fc4c98d110996) (w 0x85c07b80f5114e 0x37cc58c89c70e06 0x258426983a50b4a 0x4e41ae866d0a3a)))) (q (q (q (w 0x13b442f894b12de 0x24c44c5858d12fe 0x15b400944cb851e 0x257a2d2c57b0b1b) (w 0x30ba265c28f0996 0x15e44cd493f913a 0x1ae40d78bb692bf 0x1a244b883cf14f2)) (q (w 0x13b42d485df1322 0x8cc56f4991950e 0x19bc33883e511ca 0x264c1b08751139a) (w 0x2a1c45380f51322 0x23924c8c28f0ce6 0x186c31885d1049a 0x4f461583829407))) (q (q (w 0x19cc2f5846108f6 0x1f8c07185e909a6 0x17e455a826704f2 0x111c27685a90d12) (w 0x11ec4e48666827b 0x357c2f684610c9a 0x85c2e98447027a 0x1e3438d89c706be)) (q (w 0x206c40e89db0eaa 0x280c6c988151042 0x17e4147867309a6 0x26444cf85a90702) (w 0x4f6147851d12c2 0x31f402b82e90655 0x25842698d110902 0x1e1c3a484690a3a))))) (q (q (q (q (w 0x3bc11186cd0d86 0x271c4fd835f01ee 0x208440d87550f1a 0x19b43398da91b26) (w 0x141c2ec84150502 0x26444cf885f1296 0xa3c09e89930702 0x132c285828f1316)) (q (w 0x358a09ec78312fe 0x38c344432b820e 0xa3c286813c8703 0xa3e1928cf6827b) (w 0x1f8a1c1cc830d45 0x21fa085c10b01fe 0x4f4347847b8a3e 0x1aac68c895e8997))) (q (q (w 0x17d4655450b9382 0x132e29b84ca8a1b 0x2c00980150f4d 0xfec18a841a8bd3) (w 0x1d2600987e68ce7 0x25c23c1c3f5122d 0x93453a497f8c82 0x94c12087e29323)) (q (w 0x27265f5866684a7 0x221434785211301 0x1a4a09ec4cb027a 0x133424144cb873e) (w 0x7bc0ef80a2899b 0x117412c85d49407 0x1f5e3eb86a294eb 0x18ce3198075058d)))) (q (q (q (w 0x1d2600580150e91 0x47460a4adf8af2 0x15ec47b4b418212 0x6740694bb78ada) (w 0x8fc12787e281a7 0x2eee12a87a0833b 0x6d40c64beb8486 0xc5c5f94c2b82a6)) (q (w 0x40408887e297e7 0x1a60178068985f 0x25e04b81ab02a2 0x2f6a641cd8d06bd) (w 0x1c646414bdb8982 0x6e40e486ca9957 0x33d60668718995f 0xaba695c0cd0df1))) (q (q (w 0xedc2cf83f718a6 0x314e3b18a050766 0x6326b1c3170845 0x28a6b2cded035e) (w 0x2dce006816516e6 0x363645284631131 0x229a6d3c0ab03ad 0x110c3fd4dd78a6e)) (q (w 0x8fc12787ce8ff7 0x8fc12780169bc3 0x37ae57088e89bc7 0xea6f6c3230d95) (w 0x8b44e54df388aa 0x37de252890a9beb 0x31d26fcc3d506e9 0x157c6c84dfb8b3a)))))) (q (q (q (q (q (w 0x32ac1a3852a9b23 0x317e2b58c5e8a57 0x274633c867513a1 0x1f8a655c0a903ad) (w 0x91c3ce4dff8226 0x18fc6e34e0584b6 0x4c005876c9c13 0x38361a886889c17)) (q (w 0x57a2e4c5c90d59 0x57e2f785eb040a 0x34ea707c4a90b79 0xcc22f4d3b86a2) (w 0x10402182de8067 0x2e3e0e08b8e9c27 0x1f8a4afc56b12bd 0x107270ac24704b6))) (q (q (w 0x90c5404e1799f2 0xe641a88cd89503 0x9a46954cd9821a 0x278e1ac89e29a57) (w 0x5ba088c1111811 0xd5c344416f835e 0xefc0b783c49813 0x1a2270cc56b02df)) (q (w 0x87c1af4e1b86b2 0xcb46bd4e1d90aa 0x35ee13c85ee865b 0xc7c5768a21083d) (w 0xddc1aa819c9c3f 0x388652b8c2f06fa 0x9da711cc6906f1 0x134c4aa4e2583f6)))) (q (q (q (w 0x1bec64149558c5a 0x174a37dc6e50d96 0x4041bc4c838bf2 0x9e414e410186aa) (w 0x6e437d4e27847a 0x106c20e8673015e 0x38a63428378815f 0x1d54211852b1bd9)) (q (w 0x190c3584ded8ef2 0x17f42d68d7a8d63 0x36661fa8d989af7 0x4c42c28ce50edd) (w 0x15e462c4ce59946 0x38ae1f68a2898b3 0x347e4fd86371a3d 0x2fd2571cae31a71))) (q (q (w 0x29245f54bf5821a 0x2b8a5f5c3e917ea 0x128c7074ae39946 0x15fc2b787489c1f) (w 0x99c027829c9c5b 0x38c631e86b29c5f 0x2dfa628c39718a1 0x2f0a719c6010c7e)) (q (w 0xd441df4bc3887a 0x6e00d86de9c6b 0x1d5a61dcc8d1875 0x1d5e020803f0086) (w 0x93c12483550f2d 0x11441cb8b4b06ee 0x41408b879c9c6f 0x38e644588ad0012))))) (q (q (q (q (w 0xb0a2bfc57f1c61 0x245df4e31854a 0x32261e98c88977f 0x2efe4728bbf114d) (w 0x245a6fcc3511bf1 0x13d40094e3b8692 0x6a46ab80e90106 0x90c3ce40e982ca)) (q (w 0x1e5a27ac8ad04aa 0x13d4124823f049e 0x1e5e1288e0489eb 0xada702c19d118d) (w 0xd4221409f813e 0x38346fc8d3b01be 0x138461783769bf3 0x90c3f144e187d6))) (q (q (w 0xc7c6794e3d84aa 0x345668a8ba69c7f 0x2fba720cb8b1c09 0x1cc11a80530056) (w 0x73c02b8b2e8057 0x15a42bb801297df 0x63c03f8a7e9c87 0x39160b28e431aae)) (q (w 0x391219ec2b30679 0x16c1454e45801a 0x23f466c88a29c8f 0x594721818e99b3) (w 0x2040b287ca9c87 0x39260048195031e 0x392e21b843d0b6d 0x39364568e391669)))) (q (q (q (w 0x13d2727c20104ed 0xd4471c8e4d1c8a 0x30e60de8c389c73 0x39166ab80830025) (w 0x382a728c2551669 0x236a6d1c8d71b46 0xafc32448db8c7a 0x1de43aa80ae9c17)) (q (w 0x34547148ab4815f 0x18041cb8251174e 0x395604087e29ca7 0xfc6d34e57832a) (w 0x73c19484209b4f 0x7260e484228843 0x264272cc34706c1 0x12dc01949918b52))) (q (q (w 0x367e1a98d9e8067 0x299a4afc57312bd 0x4f44044a67827a 0x324e0f78c929013) (w 0x2a02539c5f914e5 0x1a2c5854a8187a2 0x2f6e0228bda9617 0x35aa641c5a91905)) (q (w 0xe547104d6b827a 0x32261cb8c889c43 0x225a721c3d71c85 0x4f45194897827a) (w 0x186634d86189467 0x25a6b3c68b1acd 0xf5c5b940978362 0x10f621e89188363)))))))))) (q (q (q (q (q (w 0x392200dc0a70035 0x4f4141491987ae 0x16d609485b48507 0x1eaa59bc13d166d) (w 0x1a3c67247ab8aaa 0xae225802a96e7 0x6a30cc6210c31 0x3cc015401b807e)) (q (w 0x26462fc89908057 0x395a672c2b502dd 0x19e41c34e498216 0x2c00a8c149caf) (w 0x39761248b349cb7 0x16ba5dfc8e5177e 0x310421142138426 0x1792620c1c5142a))) (q (q (w 0x2eaa2f2c0450086 0x4243f34e5f87e6 0x11dc3354e61823a 0x1cb438d85bd051a) (w 0x1dc43b9877514ba 0x3a223bc62d0452 0x4643f34e638b4a 0x29142954e65820e)) (q (w 0x35d66ba89a49ccf 0x37fa734c039087d 0x46c1be4dff8206 0x39b612483e91cd7) (w 0x2bfa737c3e91c6d 0x2c3a738c35107a6 0xc5c4eb46bb8d76 0x2b3e56781489ce7)))) (q (q (q (w 0x5a6b9cd7311cd 0x65273ac1070232 0x3d470b4e778232 0x1dbc20e4e17838a) (w 0x39ee07a88969cf3 0x34b438c80ef1729 0x276c13286ba9a5b 0x168c2f046bb8256)) (q (w 0x25ec5cb89889cfb 0x28b46044e7f92b6 0x17d42d4815f04fa 0x47408480169813) (w 0x3a0e1e98a009d03 0x1e7a739c2291ce5 0x3952313c63b0c4e 0x241eb81951c86))) (q (q (w 0x390e2aa86268c77 0x395608e81090fc5 0x1542741c3511d05 0x23da099c5190266) (w 0x2e5c45245198ad6 0x2fe46fa4e85913e 0x28dc69d4e87845a 0x118c35d4e8987aa)) (q (w 0x134c67f49899312 0x63c0b2819c99ff 0x18ea745c11b1d06 0x279c384463b8656) (w 0x29165228d629d1b 0x276c4f38a9f161d 0xb0a54fc76f0ee2 0x2d02525c83b1496))))) (q (q (q (w 0x257c3574e8f8b56 0x3bc07b893a9d23 0x225c58c8673037a 0x10843ac89b7083a) (w 0x108640489db0ede 0x2602749c2490751 0xf543594e958256 0x3a661198d749d2f)) (q (w 0xe1c13a8273151d 0x38743634e9b870a 0xd0c66489f09c3b 0x13d627a8e4c9993) (w 0x2f22726c6291575 0x39044534a999532 0xb0c01180769793 0x1c542404023858a))) (q (q (w 0x28c45b08c4880ef 0x39064bf88e49893 0x312274ec12b01b5 0x67a624c6970d2a) (w 0x8a4143419f8332 0x21140098e5a9d3f 0x161a751cce91d43 0x300434448f191e2)) (w 0x1803 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(4,102815948365981),(5,14631403653),(9,14631403667),(10,14631403683),(11,1008895386771816544),(13,23576857594766550171230217),(15,2398315446752919101445),(17,6085386449600359341903236829511696),(21,30528992835895347489480709),(25,125357748953229),(27,16711630906),(46,193140408490553001469529890820),(51,900803498022609028),(52,900812295524974729),(53,900812294652502148),(59,1914073826997092360),(60,19647332203721133792616457),(66,544755279439118144216222564484),(68,30527332484802529967898632),(73,14942214005766452543494),(75,495233748711197223085636001940),(76,846779545894019135),(79,94569476931743),(80,846779546229547167),(81,95668115996806),(86,77078208348275562740260998),(87,8782533445845597685855752194072582),(88,402910274813403923555219794054312712437766),(89,4612172460518827106333),(90,128451320029296518781566984),(97,105015240040582),(99,127007687401635),(105,3501383072076922303766703468608220092350824471),(108,130869245464505973024653331),(109,1391629878721429524),(112,119859250946199),(114,124256760553619),(116,304929558425733114329430414417468262088851),(126,990912328638914717),(128,828761848245592211),(133,1116981778567078037),(136,6936804533563640979589),(153,8117553798962191319192),(154,117658348617879),(155,117658348609682),(158,974901),(159,8523427204579470934178),(166,465517444485211665817465389188),(175,8560329705973257404581),(181,986391685037916307),(183,65893393987040003075834002),(191,869290396399935622),(197,131403183644834),(206,1116992224732946578),(207,1261042532360593428),(210,126940679326662691903455254),(211,797232802361991302),(212,4543804502870635766708869174321300),(214,2924841),(216,463042169349179571497212215443),(219,85837127659277656353087508),(228,1441187618107924497),(229,1585320401322614801),(235,1947304454500553425822304321011718),(249,1008911880453062808),(251,1396163717401845785),(257,3800484181233398816803),(262,12483649703),(265,126459139874987),(270,1950076232515371016),(284,175928370536465),(297,1117018613012013202),(302,1026919682631073957),(306,3383639),(315,10847144907794660253730),(318,8560329705973257404578),(319,13134568224770857803817),(321,1950094376940511273),(327,13577299087540454170665),(358,71636086715060426458071173),(359,986391134744920196),(366,1391681011582804004),(367,170428463366166),(368,71333560125763489614766213),(379,128452426897000134244384806),(380,463906499304169508),(381,1076457628526428294),(382,1396180759630700585),(383,57733144655100011179442316),(385,17114194087),(386,1121499123700572329),(388,71939609518613187676946601),(396,10920675176161690656776),(405,136350314766485),(406,56826413392396192471875724),(407,58337570675921678262050950),(414,58035339221018021035573392),(448,124258908037267),(449,563017031013466160),(453,463906499908247593),(470,2531907130027948291587576501395591534051252067746581708806),(512,14610172621787475607558),(513,3984933591626784358417),(514,7121289991997915218074),(515,7121285486748617646214),(528,564568361302099454804214620182),(538,89070240825411),(540,1144051210186719272),(542,250093812170447533423001124868),(543,887298196832829572),(544,109412279795844),(545,950348591616016516),(546,1022406185653944452),(550,1459208065542299652),(551,1459221259950268420),(552,1121499673456353443),(555,8560320698774203957381),(559,1026932878649892996),(562,982944339723124794798035222532),(563,179227241021511),(564,179227241136199),(566,14362935495),(567,15436677319),(570,982954919004746136508650536964),(571,11843264599019292565545),(572,1477234008990990404),(573,136899398909976),(575,17047724220),(578,8597173645729085038740),(584,14942340130748496445506),(585,923326993851793540),(587,986377388634980484),(588,89070240825351),(598,128452353245149422426816524),(601,16980222149),(605,13135468944696331903012),(611,114912656949392),(612,89070240825423),(613,136904768495769),(614,1477295581642129416),(618,3578997151557035933713),(621,12396644407632368042000),(623,123159329734856),(624,76473708504447704423047321),(625,193138594917351635189179219972),(628,46524562043843129727308233542983647236),(629,1787978535861379090),(634,56523960545023601475387420),(644,16644841558),(645,16980476000),(646,1121523316177813670),(651,9187320814757347565692),(652,1139532215451287604),(661,119997251088368065889673222),(703,1139536613564973213),(707,1576312102422495262),(710,121509726363795),(711,3984960646211776692265),(713,12987070831177568067609),(722,14832345235),(723,14905446649199623692322),(727,126459139874978),(730,35666890738840109945397256),(736,9187509988483094954149),(740,1139538814198841509),(747,1044961021390069924),(749,51676273877523005128047730119768408070),(751,16980418765),(753,13208400238163494576175),(754,1612353544697692167),(756,125358956970084),(776,124826092412250233525387314),(780,15495746963707577983021),(787,123315045777652445849600045),(793,11068393247788337758237),(794,1711436584656314445),(797,614086269680311599922192580765),(810,1648378493627318318),(812,16040902830),(813,17047609518),(824,16980574396),(825,21475369007),(831,63140865341167904531843073712408625158),(832,302093036513265115335368261654),(856,1139531665762648237),(861,15237542077473573290009),(862,1148522370128240802),(863,2028404381750012634529708617285636),(864,139102919360660),(865,14499438098204019703812),(866,1825580282690812405835944039596036),(867,14647012050793696116740),(868,262472305979671133941301526556),(869,14610172612439680614406),(870,15089733908562725355524),(871,15089787958356128956422),(872,2398342471100536193044),(873,11400650846886330859556),(874,3481897),(875,14351918195407746891782),(876,3547417),(877,15237708729900702588978),(878,1396180760033452054),(879,1582216129874555527191914881269764),(880,3219725),(881,126033542186047456325828627),(882,14462598659850004201478),(883,127242468005662085500534803),(884,193137991266184144307630505990),(885,124824616366432827151122451),(886,15369715909),(887,129660762420795607546544150),(888,1022575348745992497062811754541),(889,15385134061506068627506),(890,15532708014095745040434),(891,15938536383717355175986),(892,163418362088262686699541282820),(893,51177326554227825285614408649511403526),(894,3252501),(897,3449113),(899,1955580069388444942356),(900,208915598884965),(901,1396207701625028630),(902,2535571098588731946571302363709446),(903,3416349),(905,3547421),(906,3481929),(907,463918595274227737),(908,119988322805682997972582406),(909,3481969),(910,10883930309550351187974),(911,3219749),(912,3252517),(913,3434452247611263752108058764759410025710010372),(915,3252519),(918,3449129),(919,3578997150460208816153),(921,3547433),(922,3186987),(923,3219755),(926,3416365),(928,3481901),(929,3547437),(930,3514697),(931,1582186420220897410657437207363590),(932,119860458881048),(934,2398315446753187594260),(935,2629913),(938,3547445),(939,531458843037868039),(941,3449143),(944,3547447),(945,3383611),(946,3416379),(948,1148524019731210374),(949,37783433354953237272592409),(950,900808995714924616),(956,3547457),(957,3187055),(959,3252549),(961,12482781247),(962,3252551),(966,3449161),(967,3514711),(968,14499618272979467206722),(970,14352044320389790793794),(971,1031423831544315944),(972,14610298737421724516418),(973,10920688689159931633669),(974,756693807639068712),(975,15053020595190753755202),(976,139648849559684),(977,1333122117302255624),(979,1026909785281298532),(980,170978420703280),(981,4612217496515839189062),(982,13023932792477858709526),(984,729668911339962396),(986,66498484090646673965162644),(990,963859390498111574),(991,8264983616569360810080),(996,3514721),(997,810737003167514676),(999,864780198695960640),(1001,136904701386921),(1002,3449189),(1003,4612235516962333802532),(1006,35667370448773167937355846),(1007,2150185509078721673959301611405318),(1008,3449191),(1009,136350314676356),(1011,729666712316706840),(1012,1134996176338190460),(1013,11419197076555677939049360733958707010131013451780),(1014,1765472083938951214),(1016,56631627259949),(1021,8117297056945496178820),(1022,12986944724889034293279),(1025,37783433399989785114329138),(1026,8080516166485946712196),(1027,66801232054392092378579076),(1028,170428463489046),(1029,8412471988114417819676),(1030,120959433859220),(1031,55616491372029392790372488),(1032,119697676230353639839383581),(1033,62870636635070970534658181),(1035,16979959965),(1036,1026913082406707240),(1041,842259452048605331),(1045,1121526064956645539),(1052,175926222757905),(1053,1441205211434975257),(1056,130306222432404),(1058,14631403655),(1062,202326179184688),(1066,14647012061241271173124),(1069,16644644950),(1084,2548021),(1099,34088417411092),(1102,16980353052),(1115,15101288602),(1118,119860459012136),(1122,1062975421309026341),(1130,3286111874179291240596150509764612),(1133,9335119980317432447020),(1137,1035945573583085612),(1144,235235811468354868127023104006),(1147,119860459110452),(1155,140203236270255),(1156,837758600931737658),(1157,22972247214591635689095172),(1158,208915598630941),(1159,84628386370166254490329113),(1160,4612172462718655569965),(1163,1523770),(1164,544750141209241382111973376052),(1168,208915598762029),(1171,119860459208768),(1180,554626153516774707917492453380),(1181,37887541377321827859103476480848560132),(1183,14832074780),(1185,9335174003719268614292),(1187,11585951426612830773289),(1188,574473397570256385799292502148),(1190,10920927381589718278152),(1192,176480005865580),(1194,13577258555143807836205),(1199,16980353120),(1206,4612172462716038299684),(1208,16644784332),(1210,463926290513543213),(1212,196266785415204),(1215,1117023015085490349),(1220,8377204686430410922430695498825753),(1224,1139537714687090857),(1229,123159933714528),(1234,175926223028269),(1235,12986944727088997072925),(1236,1585320400316006429),(1237,12618969113984703643670),(1238,12618969115633971109919),(1239,196819494387759),(1240,12618104419007622332441),(1241,616563963479675691539154968640),(1242,1013405584475791494),(1243,3416373),(1244,1860091657383723030),(1245,208915598770235),(1246,3449141),(1247,139104060186805),(1248,16980476129),(1249,2150158270771006118228631549427716),(1250,105565935583377),(1251,20669964308),(1252,1657464857853296688),(1253,169328750534692),(1254,3481957),(1255,2924853),(1256,554002134572900388),(1257,208915598762085),(1258,25942680003081725013854013281011702741382419578886),(1259,2398292924906760044552),(1260,1026915284316102803),(1261,3383607),(1262,2629943),(1263,3383655),(1264,136904768397481),(1265,124259512311955),(1266,7121298999747328475305),(1267,3416445),(1268,3121473),(1269,37783433305410892592562201),(1270,209461327675424),(1271,71333560170801135491588236),(1272,169328750534676),(1273,3121461),(1274,37783433354950488090910740),(1275,1387164214124494889),(1276,14430027926),(1277,1387164214124494893),(1278,1387137825644060713),(1279,1396180759630626838),(1280,846776247694688413),(1281,869290396399902854),(1282,15237560108916392214578),(1283,3121467),(1284,2531609),(1285,11363649242107258019859),(1286,74961665858279718861865108),(1287,15168397490),(1288,3449175),(1289,139104060145821),(1290,1441187617638162457),(1291,15168061587),(1292,9187347846801680384164),(1293,103366442524819),(1294,3121521),(1295,1139510223138218132),(1296,2892097),(1297,4612172457769041264672),(1298,136904701681848),(1299,2089023),(1300,16980082845),(1301,125908175700131),(1302,127558718480548),(1303,138554371711148),(1304,2150158270771006118235229424582662),(1305,2287634973514098982932),(1306,1148524020670529670),(1307,16980082837),(1308,1333140813160775721),(1309,1337633963870830614),(1310,101716973527080),(1311,139102986444981),(1312,801725406134829203),(1313,8412530542063915925548),(1314,1391648022005620768),(1315,7121258459103539544200),(1316,846777897163366547),(1317,267424367335060721241883443225),(1318,136904701313193),(1319,139103590424749),(1320,127007687327907),(1321,17114341563),(1322,1031427681110368419),(1323,846777897163497635),(1324,846779546229489707),(1325,4706083584322330994628697533776004),(1326,3416421),(1327,869292046204256390),(1328,37783433354926297895436300),(1329,99517815881786),(1330,465521676315952699018717667461),(1331,170428463489062),(1332,3800484171886946000916),(1333,169328347742228),(1334,1044961022799585444),(1335,12986944727638283100185),(1336,208915598639163),(1337,1040457421158719657),(1338,1062975421308838021),(1339,6936791021115491508372),(1340,16980336794),(1341,1062977070912282820),(1342,9335174000420733657251),(1343,56826413405900393277423750),(1344,8707705475438841536675),(1345,77076142290422957528449158),(1346,815249400700108957),(1347,16980123805),(1348,139102986346653),(1349,139102986395805),(1350,16980074653),(1351,193138595101796555179694358532),(1352,3210026235240055545881),(1353,1148522920890466438),(1354,8449437547608159887508),(1355,136902688022697),(1356,855786745685557292),(1357,1414197357566189594),(1358,1062977070778040521),(1359,11843372695858327306265),(1360,855787295844180131),(1361,725165861937872960),(1362,1117018063993380901),(1363,17614319690372887953074601550686601222),(1364,4612172462717044957220),(1365,1657384043010195473),(1366,1657384043010334737),(1367,2089281327770965577786467373072388),(1368,1603340847884836900),(1369,1062976521021759651),(1370,1044961022799323269),(1371,15168364722),(1372,127008962584740),(1373,14021128846213328445476),(1374,1139547061073256666),(1375,563009331411771440),(1376,139652338229271),(1377,68723839295533),(1378,1396172513494843433),(1379,9150332714179885711432),(1380,1477234008990990344),(1381,1603349094557589540),(1382,114861087508179586625798180),(1383,19647332181193240051105800),(1384,19647332181193240051105812),(1385,3514649),(1386,71334187369106840803901597),(1387,8707903660214080315556),(1388,10330505466592283009044),(1389,84628386370159656615223316),(1390,175926222888992),(1391,1139532216390582296),(1392,1603338098971156525),(1393,53171270007002193323556708665327460358),(1394,14508622630536774728990728),(1395,262729227853096231965718331482450736390152),(1396,22065294469363942759276564),(1397,1441187619047448601),(1398,1585320401322975264),(1399,2695489),(1400,29319144656570032031342617),(1401,8449455562006669402260),(1402,136904768495797),(1403,463899901898891305),(1404,1391668914068725796),(1405,71334187369105191335133341),(1406,1445712109395918889),(1407,846777897163571357),(1408,1955517018993661739016),(1409,8449478081654275063981),(1410,4612235516962333802564),(1411,1603350193599430724),(1412,869292046472691846),(1413,13208332683068834390054),(1414,11437512777946292723731),(1415,1396163717401821209),(1416,563009333223882800),(1417,563017030879019056),(1418,1387164214124421140),(1419,614072969946706283666240372884),(1420,20669964324),(1421,3210026235240055570457),(1422,140200685731974),(1423,7121271974300132548756),(1424,119861130395734),(1425,12101501001654192971784),(1426,3023145),(1427,1387137825643929625),(1428,1396180759227973654),(1429,1955580069388444925960),(1430,154485746171936),(1431,2398292919958219440136),(1432,3210026229191667818504),(1433,10920927384338698674184),(1434,842272647731773588),(1435,292768064196624416),(1436,3210026236889457229849),(1437,7121289988698977632404),(1438,1711436584387567645),(1439,74961665948353913049776276),(1440,815249399961788550),(1441,208915598770227),(1442,26296424198080899766730760),(1443,9334921800491069710505),(1444,17047404663),(1445,9187325324954447413396),(1446,1261055726097432584),(1447,6862999532423120732292),(1448,12618104424505784590406),(1449,66497856896837421186056339),(1450,1040434329870999715),(1451,10920927384338228887560),(1452,837765198806908986),(1453,1657384043010400304),(1454,208915598639149),(1455,62870636635070971071570060),(1456,63140865323836744350787136037151031302),(1457,169334790332466),(1458,169328347815977),(1459,1026913077574344741),(1460,119860459159732),(1461,11438129874453697806377),(1462,1044961020786016365),(1463,7121289990348245041297),(1464,9408708775136103604384),(1465,436896997308899359),(1466,1396172513494868009),(1467,1035945574925262912),(1468,32644576126734451198951449),(1469,5030515483991691640136881287725208),(1470,869299743993495686),(1471,8707908163811694452905),(1472,202326180470864),(1473,17113669695),(1474,1657464863356223536),(1475,140203706032315),(1476,124258908168355),(1477,855787295844049043),(1478,71636418769958504596865160),(1479,123616244075262640916799494),(1480,1603340847750209572),(1481,8449410519962276364451),(1482,119997251088368065889599494),(1483,463918595274252313),(1484,1657384041869320233),(1485,13134568225872583958569),(1486,193138594917351632440735694852),(1487,869298635421351964),(1488,3579060199205321965593),(1489,1396256078056275993),(1490,12101501001654193168409),(1491,574464631308560197744541761668),(1492,1396256080136650774),(1493,1441187619047579689),(1494,815246651317002387),(1495,2150098839976533167854894152990724),(1496,2251510887994791519974630409420804),(1497,262472608100405034160608231430),(1498,846777897163399315),(1499,121508115750964),(1500,846777897163530403),(1501,9371761236095836373138),(1502,175926223028265),(1503,9150427333207399956508),(1504,2695465),(1505,1603406818917769252),(1506,9335119980317432512564),(1507,90673421170501635002310673),(1508,614075690398798355597749452828),(1509,10920657160113913798661),(1510,10920801280799883427865),(1511,11806353092075116109849),(1512,77076142272406910624071814),(1513,15237506057473788264470),(1514,9187550532427432140966),(1515,13208400238163696074790),(1516,15436791927),(1517,3763460089245669244944),(1518,128456928663761964417753136),(1519,202326179414064),(1520,1144041864204927174),(1521,1121526065091354788),(1522,3023201),(1523,1927051767548320303795608844550148),(1524,1008892082800304153),(1525,9371774751293301825689),(1526,13134568224772871004201),(1527,2693517395127330586641),(1528,32644723813294625893433412),(1529,2398315445104255696916),(1530,6789217065776431997081),(1531,89463204114834492072730649),(1532,1391638675888308232),(1533,27404360062709763976092039114932252269254893764612),(1534,2398315447853504561184),(1535,1117002661502328841),(1536,13135027634266732011556),(1537,195720251220004),(1538,1860053724232704050),(1539,14610312254268725903426),(1540,9187519006128649756840),(1541,10330604558978157584404),(1542,1441187618846269481),(1543,1441187618846138393),(1544,193520556695584),(1545,111232096331945067587952681),(1546,801729803912790148),(1547,1139514621720625180),(1548,175926223003689),(1549,24696709168),(1550,614076294861681134167680811156),(1551,1139514621720789020),(1552,153933775577095),(1553,1441205211435089949),(1554,7084364974254520827968),(1555,1603340847750127651),(1556,105564659392553),(1557,6936682918229544542235),(1558,1441205211435089945),(1559,1116992224263086229),(1560,1396180759630569497),(1561,1333091880732483592),(1562,10920927381589449711621),(1563,1062975419295498403),(1564,119686534126683053747281926),(1565,534975390778069401881089139322836465270788),(1566,1333091881000968227),(1567,8052849493102017217186781439606790),(1568,11806690918673359806489),(1569,1657381293090267177),(1570,1261061224058265608),(1571,8264992624863697272860),(1572,4237577169922159561787197415239810013039108102),(1573,1441187617638129681),(1574,1396172513494917161),(1575,7971749565248537874576325514248198),(1576,75262569062026832405233688),(1577,2531773935528423506101384423571959977234200415936241074182),(1578,1603350193733672996),(1579,386269332112014665571836854288),(1580,139654957080794),(1581,1603340848153272388),(1582,96725650673923516201844767),(1583,139103053545536),(1584,8523404677778193956936),(1585,124259512262803),(1586,7121289990348513476753),(1587,3121481),(1588,136351590015108),(1589,262469585527588075253608267780),(1590,8449455563656137965612),(1591,1764762774112797123438590556241924),(1592,8265010643660253265948),(1593,563017028999684137),(1594,13134644785966536302633),(1595,169882935853115),(1596,4612235516959112183844),(1597,4612235513110821486633),(1598,563017031013466192),(1599,563017030543646756),(1600,2892057),(1601,1040457421158686884),(1602,77078208348275562740187270),(1603,7121294495048188510236),(1604,76171513956542992826474620),(1605,842272647731773593),(1606,1769950940862922756),(1607,56631627194409),(1608,2150175607069896720337866078683142),(1609,7121204404911619604625),(1610,10330361346456203501573),(1611,117659757953175),(1612,229256563998828),(1613,3023169),(1614,176478864670768),(1615,32644576126743798457171993),(1616,1441205211435089951),(1617,175928370536479),(1618,14056968488198980911154),(1619,16980385980),(1620,1139536614504169605),(1621,1947304454500553425822304320987142),(1622,990912328639078547),(1623,119686534126683053747314694),(1624,12961311758888018157072052567993794564),(1625,202864257794080),(1626,10920801290145732263961),(1627,1139536064815923381),(1628,2892105),(1629,22064667280065436634521622),(1630,136904567095465),(1631,136904567070889),(1632,3984857048028190998536),(1633,10330613578271906013204),(1634,26295907648716638745993224),(1635,6789163018732612681777),(1636,36876591371245432701624340),(1637,15975209156996300570649),(1638,13171304057792448725017),(1639,169331569106989),(1640,11400416626716331769881),(1641,2089190),(1642,33249444896445932046254112),(1643,136904768495785),(1644,75264044828565527350116380),(1645,17114644673),(1646,35665156524189462820978696),(1647,1657456061760274480),(1648,1144013822497169554),(1649,1049464070926041191),(1650,539798683541831706846969430162),(1651,194068164771872),(1652,16980222140),(1653,139103523274924),(1654,70126146975193350909526149),(1655,16980336828),(1656,169331569106985),(1657,1657385142790258733),(1658,982944340424155119391730737158),(1659,1657385142522028080),(1660,21542379540),(1661,1008898681950707761),(1662,108203214782563297027350601),(1663,3579091728801162838041),(1664,10920711208807604494344),(1665,1585320401457192992),(1666,1589788262325731336),(1667,1044961018974019717),(1668,1044961022799306915),(1669,292183169190877664491053121606),(1670,12101528030949210136584),(1671,176479871082532),(1672,563017030409257008),(1673,9187550532425552830630),(1674,574464631308560197744541761685),(1675,25502392427),(1676,16980476123),(1677,990912328639144093),(1678,4612172460518826811417),(1679,4612140932570844381229),(1680,114861087508179586625798212),(1681,1657393389127729200),(1682,1031427131153162388),(1683,13135468948546837192740),(1684,419240837358325359305714266051415610802180),(1685,1338740556712291516172859351285764),(1686,119997251088368065889640454),(1687,4612172457770047873065),(1688,4612172460518357205021),(1689,66499000599488434212601996),(1690,1441205211434917905),(1691,1603350193599184932),(1692,53171270007002193323556708665327484934),(1693,1139513522411446420),(1694,2535568624824347401156394817552390),(1695,980563363679120083354257047618),(1696,828761848245624979),(1697,208915598680155),(1698,136904566972569),(1699,136904768299161),(1700,208922041360492),(1701,1711436585126076507),(1702,4612172460518357049369),(1703,17114644654),(1704,250093207080289873112565391385),(1705,77076142290422958602297478),(1706,980563363679120080605477978178),(1707,66497819940297229112336524),(1708,1441205211435065373),(1709,6641557535996735799348),(1710,1135032457738616877),(1711,1040457421292904614),(1712,1139532216390811700),(1713,1441187617906696224),(1714,472949921383446610264605212812),(1715,15237506057473788289046),(1716,1540298698364862489),(1717,292766414929051668),(1718,9187293798107452743828),(1719,8032626513990533241755717719015430),(1720,202864257908784),(1721,9297974255401676275756),(1722,292768064196681764),(1723,1711436585126076493),(1724,8080529691580627828893),(1725,1121523314097201315),(1726,10330361346455935041553),(1727,10330613552982870114321),(1728,8449455562006669320340),(1729,37783433323401100503883788),(1730,1031445272960598149),(1731,9408708775686597656746),(1732,154484940767252),(1733,29319144589002841736323097),(1734,8486403079599613861916),(1735,846779546632364180),(1736,15385147560757058314260),(1737,208915598860396),(1738,136904701288617),(1739,176478394687529),(1740,3726535069304258691113),(1741,1387137825308483604),(1742,1067479020399337635),(1743,99517413482653),(1744,810740296265924657),(1745,76473302829213116002795564),(1746,4058644019924580040736),(1747,237708063293524588113074257929),(1748,138555109965933),(1749,208915598884909),(1750,8707800064226497896588),(1751,421969742677092894486811320950697526165508),(1752,2150098839976533167856543420432388),(1753,1711436585125912605),(1754,208915598516253),(1755,11437512777946225729558),(1756,208915598680141),(1757,20771398447066532342024390612902699014),(1758,284378992093234247449779208708134702832377378155773958),(1759,103367511472574634396368969),(1760,12101528036447238037572),(1761,12101951378111416950857),(1762,139102986395821),(1763,139104060137645),(1764,139102986395829),(1765,139104060186811),(1766,136904701190297),(1767,138555176222806),(1768,136354273919004),(1769,1967574486820059665611604044750868),(1770,1441292072853569568),(1771,10470236188),(1772,13171304067138297561113),(1773,136902083264576),(1774,136902083534912),(1775,1932057985513848840),(1776,7084364968756828586048),(1777,8264956589474239889504),(1778,16980574429),(1779,139654956810397),(1780,138552827412599),(1781,13135225789351465885749),(1782,589382020818824303714407374620712511971334),(1783,1441205211434950681),(1784,16711082080),(1785,7416329789343385321605),(1786,1387164214527172649),(1787,32945885226412326380421124),(1788,76472896861220909553565830),(1789,13134644787066249257001),(1790,175938973736992),(1791,136350314733717),(1792,72237302579017722930528288),(1793,76473302878764807875084435),(1794,1116992224464355368),(1795,1008923972261961824),(1796,139103590375597),(1797,130307430383661),(1798,124258908332213),(1799,1603336998922854436),(1800,1661854653530554376),(1801,20804255751),(1802,1117018613817319570),(1803,292768064196550681),(1804,626464459966754170073913720978),(1805,124258908332179),(1806,983017480915911197966488092676),(1807,29319845655362831131189280),(1808,1116996073828982937),(1809,9150413822408183152772),(1810,10847144907794660253733),(1811,70126220726139199461548168),(1812,1022418282630906004),(1813,16980025501),(1814,1139532212296941592),(1815,8560081976655387877385),(1816,11068816619138860818468),(1817,9335174023511484506281),(1818,855787295844245674),(1819,9187325324954447282220),(1820,37388350937500530408859200991573377052),(1821,1523763),(1822,1116992225001382034),(1823,1657385142790397997),(1824,1117023015085490220),(1825,1010196855010560369844457848877),(1826,66498963701488990584733843),(1827,10920801280799883444249),(1828,5030582332148796657468059751227538),(1829,195720318328899),(1830,1711563579859968036),(1831,10847144907794861588519),(1832,842272647731642501),(1833,75264081780615867719270552),(1834,136351589875861),(1835,1396183512369315862),(1836,169328347611155),(1837,981896880899375238),(1838,842272647731814548),(1839,1441256888481456169),(1840,815240603197677592),(1841,37222278570143524183218062134084796563),(1842,729669461498568728),(1843,119997730703713982338015238),(1844,887299847174111366),(1845,846777897163456669),(1846,828761848849703069),(1847,75262310771581003788091436),(1848,102816686710941),(1849,3726535061606871859208),(1850,1008895387510153312),(1851,8117414157133615825029),(1852,226503757905952),(1853,279252315901468694),(1854,13208400242012389695558),(1855,69521499733066477287579673),(1856,1008905833206161504),(1857,102816485245085),(1858,69521130536906402029600793),(1859,3726508044407623983112),(1860,139100771778741),(1861,614084757342445465316829167773),(1862,229256563998821),(1863,8449631202392136654982),(1864,16980082784),(1865,74960485199096761776644248),(1866,136353803345943),(1867,1139540462862295221),(1868,454899300653506605),(1869,51509978416037945553652839655667793924),(1870,1391660115760979988),(1871,10920927381589718278182),(1872,14631403698),(1873,139102852186290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4e1bd8e9306ed 0x23c2752c3f51225 0x29ea478cd0300ae 0xb7a259c4b30c7a) (w 0x2b0c48b4ea785d6 0x27b64f686a29d53 0x276c4f38b43161d 0x18c420d876f0ee2)) (q (w 0x18a455f4b43863e 0x15c0298e9a9d57 0x332634c8cc89d5b 0x131a757c68f0d75) (w 0x27162cc89c5095e 0x2712099c4f30265 0x104a279c6b90a46 0x13cc0d586b5060e))) (q (q (w 0x11bc09941ab8d72 0x6ae0d586aa89e7 0x37e2291c1fd0761 0x16be1cb8a7d0b5e) (w 0x271646b86431b45 0x260c661874f0839 0x18a4511474f838a 0xe1c33c870894fb)) (q (w 0x1dbc3b889db13ce 0x3ac64f486a89bf3 0x30cc145826d18dd 0x30ce2ec865884db) (w 0x17e02f824b0075 0x38e64458e391159 0x3ace52e89e71599 0x12d4409818100bd)))) (q (q (q (w 0x28c19a82e1095e 0xacc47b81610102 0xefc6bc83c10f96 0xb8600488371716) (w 0x1962409c12b1465 0x2e40c74a3394e6 0x103c15b4eb58326 0xade0b28b8b078a)) (q (w 0xb6235ec2070d79 0xc060408a650602 0xbfe04082ff14c9 0x1ada532cd9d0ba9) (w 0x22ba17fc2ff0602 0x1fc05142e185c2 0x4143d0430193de 0x8dc23a4105822e))) (q (q (w 0x11d60958508822f 0x23940a2831f1659 0x20224f7c98b08ea 0x3ade20e8b2d93ba) (w 0x674161816514b1 0xf4c1a88e83042e 0xac405382c494b3 0xff410f87390d96)) (q (w 0x2c6470e8d1707f6 0x296447f80ef1d6e 0x7439e89b713ce 0x18c42118b2f0ee2) (w 0x217c1d589ef063e 0x23944cf894b12de 0x76463898b08ea 0x2bfa39cce9d138d))))) (q (q (q (q (w 0x27be1e98351072e 0x1a5c4e1849f0cd5 0x1a8c07780f7043e 0x1c6c4e38b191a2e) (w 0x1dc43ba89b713ce 0x198a24fc4231446 0x296618f8e3f1aba 0x23e26aeca271d6d)) (q (w 0xc7c24f4b439686 0x25a442988df0c62 0x14bc4c688fb1282 0x14bc460449f93de) (w 0x7600e849f1c3b 0x1dbc4ed8b0f0a11 0x262c1fa8349083a 0x263456188de893f))) (q (q (w 0x127c74ec9170a5e 0x25f200ec01d122e 0xf4c7454eb99d32 0x2cb659689a49d17) (w 0x3aee58c82311a51 0x3a2c47f8a271659 0x239423a81b50aea 0x3aa4463801d1316)) (q (w 0x1f7a745c99f11ca 0x35c2a382ad0552 0xec41d985b70d4e 0x1d9452e89e70de6) (w 0x1a342ce83870eb2 0x151e31b86990692 0x23e275ec2010561 0x87c75d4eb99d72)))) (q (q (q (w 0x7f41584ebb9632 0x312425582c5058e 0x248431886a90d46 0x18dc1198ab09893) (w 0x1dcc40d8c489d7f 0x3aec3a889bd0e82 0xfec20b86e50e6e 0x25a44a081cf037a)) (q (w 0x4ec67c441790a6 0x23ec20b8b2d134a 0x105e4f783ab0a5e 0x105c624c52f11bd) (w 0x33e6297898c882f 0x3a2c70e8e9d082e 0x154c758401d803a 0xfcc0d48637083a))) (q (q (w 0x2f240b28a411326 0xd44741819d04a2 0x231c0b9841507a6 0x1bc05a41a98236) (w 0x48c4b086c700ae 0x14745d987991462 0x156c2aa8c31070e 0x18c418f86a91b26)) (q (w 0x1dd44a5896f10be 0xaa4156877113ce 0x1a643b183b1054e 0x1dbc4ed8b0f1302) (w 0xfd41a481d3083a 0x162409c81a9122e 0x27cc75d406f83a6 0xff41fd831d0cfe)))))) (q (q (q (q (q (w 0x270c2ad8a22816b 0x1b3469f86970c4e 0x87c11880ef0d8e 0x279c58c89c71242) (w 0x74c41d8771136e 0x1dc44db8eba8353 0x2d41c3841d024e 0x6a418e830f0bb6)) (q (w 0x1bc47f813d0682 0x25bc4a588e5133e 0x1be00e81d310be 0xd441df86bd1401) (w 0xfcc1fa891707a6 0x1e5c12382b6816b 0x8c6741835107a6 0x19e428f8b0f117d))) (q (q (w 0x8c446186370d46 0xd4c3de423193de 0x147c6838d4106f2 0x46c1cb860104a2) (w 0xc3e28f88be856f 0x1a646d542b7856e 0x279c1188917063b 0x10743b7877113b6)) (q (w 0x373a118c0b503a6 0x245c20bc31f1636 0x74c11888c91912 0x2c3c15b88e08463) (w 0x1a644ed89e70e12 0x245c3b787710692 0x239c45689ef083a 0x2d60e980b50462)))) (q (q (q (w 0x259c49e831f0351 0x276c7098b4303ee 0x147c0e9841d0ede 0x85c71741a9944e) (w 0x2c640a483890616 0x1d5436c87610846 0x8c61a0813d0ef2 0x29041e3809f0269)) (q (w 0x1fa4083835902ca 0x1804683851f0a2e 0x26f43b98dee813f 0x26541198b19056f) (w 0xfcc1fa8917013e 0x4ac75b409f8272 0x74c28f8983078f 0x2324480809f1202))) (q (q (w 0x7403780b50352 0x20ec11c867e813f 0x3bc0fd86be8353 0xe244e38b1901ee) (w 0x1dbc3b889db136e 0x4ac11888210352 0x16c4300851f11ba 0x234c41888ad03a6)) (q (w 0x23341a0813d11b2 0x239c00e806f016a 0x3dc3914231813e 0x20843aa89c71632) (w 0xff41fd82390352 0x1a5c2ad89c28d7b 0x3dc07787238446 0x2c644e987090d52))))) (q (q (q (q (w 0x1dc44db89e7138e 0x23843b0c6290d7a 0x236446988310462 0x7403780b5119a) (w 0x2372118c09f11ce 0x3adc09589ef8a3e 0x2d404f88cd0462 0x76037801d03a6)) (q (w 0x10641d782a71871 0x13bc2a8831f02a6 0x8cc3638993157a 0x2c6407b80ef043e) (w 0x252c4b7885f1ad6 0xd241fa89c108ea 0x276c4db87650ede 0x26041fa81f70eb2))) (q (q (w 0x2a240d5891711fe 0x1a7c6e88415151a 0x3744544406f82e6 0x32a204fc1730d3e) (w 0x35e41ab82cf0656 0x245c1ed86b3157a 0x2d643083f307ea 0x33fc00f854517cd)) (q (w 0x141c28e89611c3e 0xc7c0e9894b10be 0x48c093821f1d2a 0x374405a8b2d1aea) (w 0x262a00fc1730d3e 0x264a05ac06f056e 0x23fc05a8ccf003e 0x2394037898b013e)))) (q (q (q (w 0x186c66a401f803a 0x23ec5d088f880df 0x27e18f852f0a3e 0x24e436282a7075d) (w 0x2c6407b80ef043e 0x25041a483f51ad6 0x73c4db876510a6 0x7dc58d8759037a)) (q (w 0x147c4bd831f0256 0x2d62a183f50a5e 0x134c18f8e010d69 0x380c1ad421f92b2) (w 0x13c507829d041e 0x1b040a485c30b9a 0x1d7c18580eb15a6 0x4ac0fb8b1b1026))) (q (q (w 0x186c300851f043e 0x2da4277853307ea 0x87e0e985df0d56 0x147c18f8b1b117d) (w 0x27c05a81d3043e 0x2c6a05ac5df16d2 0x38ac04f421f863e 0x8c6297897a813f)) (q (w 0x26dc667852f130d 0x147c11881f70eb2 0x74c10f8eb8856f 0x27c1fa851f056e) (w 0x15f45468917016a 0x7400f8e2b02e6 0x2d60e983c6813f 0x14bc28f88df11ba))))))) (q (q (q (q (q (q (w 0x2334546891707ea 0x7400f8e2b013e 0x1e6434b8d3e803b 0x15ec2b6899a803f) (w 0xc7c64e8dee813f 0x326c4aa421f89a6 0x25e457042b79bde 0x395c35143c78466)) (q (w 0x1dc44ed89e71b26 0xb1a20cc41d0ede 0x1b9464686c31b6e 0x2fbc02980ed02f6) (w 0x1dbc4ed8b2f028a 0x1dcc38187710e7a 0x25842e1c1c50846 0x10641fd83fd0a5a))) (q (q (w 0x364c2af898b08ea 0x108c3b889e70d52 0x252c4b7885f063e 0x267c31888e5038a) (w 0x2b72362c8e5114e 0x1b1249cc9bd0ee6 0x147c4bd46c5803a 0x266e29788a092f3)) (q (w 0x10641fd83fd0b85 0x214c28f897b0256 0x14bc4ad894112d2 0x279c3548d930a66) (w 0x71418f84230ee2 0x266c67c8c490c62 0x14cc5ad88988b87 0xc7c6f787750e36)))) (q (q (q (w 0x2906454888d0c62 0x2a263188eb11bdd 0x1de44f381a91845 0x235c57687cd0f86) (w 0x234c41881d30a66 0x23662af8a8911b2 0xde256ec81b0351 0x330c1c480eb067e)) (q (w 0x99c6f489830256 0x265472982510a3e 0xe5c299896312aa 0x1c0c3b789db0272) (w 0x37bc3ba871b0ee6 0x3d46618dce965b 0x1dcc3818b2d1202 0x290446c88e71bde))) (q (q (w 0x170e00e86c50b86 0x1b162c281550ddd 0x245c0d58a911301 0x1ae20d5c573082a) (w 0x270455e88b70772 0x333a1dcc5730d5e 0x3d41dc899301b6 0x1abc0d583d511fe)) (q (w 0xc7c0e284750ae6 0xaac32882f68357 0x1ee4363879104e2 0x48c2c383fb0f76) (w 0x51460588f100a6 0x9c6681831f0296 0x1a242d484f312e1 0x2cfc22c845d18d2))))) (q (q (q (q (w 0x154c2ab827101d6 0x4e44b08aed1352 0x7144a5896f10be 0x1f243b987030eea) (w 0x141c4c58def0eee 0x2582155c51d09da 0x264c4aa82f78a3a 0x37bc3ba871b0556)) (q (w 0x3a9a155c1ab1316 0x1c41df805d07e6 0x255452582c7054a 0x85c12889930c5a) (w 0x245c1ea835106f6 0x26b459780eb01e6 0x26040958cc31636 0xc7c0e2896f0556))) (q (q (w 0x1cf43b7826513b6 0x1c6c3b987030ee2 0x6ac4c58def0eea 0x26a42ab82708557) (w 0x1f243ba81c515da 0x1dcc3818cc30eee 0x260417b82719bde 0xaac47f80f51986)) (q (w 0x262c6f787730e06 0x252c47288a70356 0x170c00e885f12de 0xaae51388128357) (w 0x71415543b981ea 0x2c6c48b44f381ea 0x161e1cb8e888ae7 0x15cc2c38d5d111d)))) (q (q (q (w 0x74c28f889f0256 0x74446899b063e 0x25f2328c5c30356 0x15cc4ac89791aa2) (w 0x1bbe48b83f5063e 0xd243778b3911b9 0x32f4299891707ea 0x161e1cb852f0b0e)) (q (w 0x8c4138853312b1 0x213c4b3893d01ea 0xee447d423191f2 0x1ba138c1c50a5e) (w 0x154c32686ab144e 0x1f242698aed0d6a 0x37bc279877711e6 0xc7c118853304e2))) (q (q (w 0xee4466406f838a 0x147c0e2806f11ba 0x19440e2851f0b0e 0x3aba037c5c30356) (w 0x157c70e41ab944e 0x31043b889e70d52 0x222c45688c70c62 0x1ad2118c01d00de)) (q (w 0x3a8a279c4d3109a 0xd442c3c6af0ad6 0xee445745c387aa 0x22fc18f85730b86) (w 0x71411888c90a3e 0x1bc463888b115a 0x27cc4f8401d803a 0x18a46a6406f94e2)))))) (q (q (q (q (q (w 0x15ce2b588bc8463 0xfa454282ff18d1 0x92415f88a7177e 0x2cf44f48c2285ff) (w 0xa5c683465187ea 0xfa45428e6b18d2 0xa5e12488a705fe 0x2d02284c5070a11)) (q (w 0x245c1a88b351502 0x20ec611830b07ea 0x186c57687cd0ef2 0x157c0e288611a9a) (w 0x14244c582f70ddf 0x2afa3dcc249052e 0x2efc17f89170616 0x289c20c47bb857e))) (q (q (w 0x264611447588ea 0xd4459a87791682 0x1aa448b882107a2 0x11d44c5855f0ca2) (w 0x1ee46d487bb038a 0x2664cf88610492 0x11d634485bf1419 0x4ca2dfc6ed0ba9)) (q (w 0x11d42eb89710ada 0x16ac2d4832b08de 0x2caa099c4ed0d12 0x289c7568e9b01ee) (w 0x25bc42f83290bb6 0x74c1a0813d1296 0x20ec64d84f288df 0x17e44cc846f08eb)))) (q (q (q (w 0x104c35c446f918e 0x2e9c2b680fd0606 0x1744683897f059e 0x2584099868508de) (w 0x13b443084150272 0x74126851b1316 0x2b7207ec51d118e 0x262c4de81338ee6)) (q (w 0x3d470b8509138e 0x25bc42f80fd114e 0x2a3c75b40fd9296 0x88c18a8329144e) (w 0x134c4b68d3d046e 0xd044a5896f10be 0x3d44e3430383a6 0x36a418182f68827))) (q (q (w 0x3f44c9851b1316 0x4e404c88ff074a 0x267c463801d082a 0x15d4004863a8133) (w 0x2efc24f891681fb 0x3b402b8cb085ef 0x5140a4841d01e6 0x9d413986ff0ede)) (q (w 0x217c23187170356 0x6ae095894b12de 0x2ad43768c69141d 0xe962fc85a914e6) (w 0xd4459a8b551681 0x1e0c20c446f8492 0x26641d28da908de 0x218415f82f70356))))) (q (q (q (q (w 0x2afa0d5c99f0256 0x245c18582f79b52 0xafc5df82ff052e 0x1bbc0d54297933e) (w 0x9244c0899f12c2 0x2d020d5c297038a 0xf441a88b351542 0xbfe1f983f5122e)) (q (w 0x1064229860316d9 0xbfc20e8df91326 0x218414b81c50356 0x9244c0812b0d1e) (w 0x117451941ab933e 0x21844da80fc852f 0x25840318df2874b 0x36a41d2898b0606))) (q (q (w 0x92c19682971326 0x2e2c19587e30102 0x231c00e83d70012 0xfd448b86b7133e) (w 0x36cc5b0406387e6 0x206c211890d0e1a 0x3d44e389bd0ee6 0x3adc1fe8063114e)) (q (w 0x267c4a5896f10be 0x1dbc6de86a2852f 0x276c34c876513ce 0x3f40fb89170eb2) (w 0x74c453898b00c6 0xa5c0da81c5037a 0x252c4b7885f003a 0x23fc4cf83410256)))) (q (q (q (w 0x7404c89810356 0x385c47f4063918e 0xfd440b88a707d6 0x26633883d9122e) (w 0x18a07ec12b112d 0x1faa031c01d0132 0x183c067854901ee 0x272c53886a303fa)) (q (w 0x279c1d883b313e2 0x1dbc3b88763136e 0x2661a18699083a 0xecc20d8dbb0d45) (w 0x26f43b187731036 0x1a644f8806f0e96 0x7fc37a41ab8686 0xc543868d2909ca))) (q (q (w 0x20544e5841b0d46 0x1d9c3b189bd0ede 0x3dc1a18699027a 0x379435542978356) (w 0x36e06d89c68607 0x2baa1d2c3f51d6d 0x356a237cb0f13ba 0x142600483d71716)) (q (w 0x64c1de81a705b1 0x24641258081065a 0x14245db82e10ff6 0x20dc00483d71716) (w 0xb8615f8e6e834f 0x2ce21dec3971cd9 0x14261fa834903a6 0x39e22edc8fb11f2)))))))) (q (q (q (q (q (q (q (w 0x25e44ad8ea51312 0xbac0ac88f08c07 0x52c608889f12b2 0x30c41c283b30762) (w 0x1d8c38187c9161e 0x1dbc3b9877713b6 0xfd41a48757083a 0x1a645268bd90c06)) (q (w 0x157c576460397d2 0xef429986028c77 0x147c29785db072e 0x147c3a74603922e) (w 0x14bc17f88a9131a 0x21944808249077a 0x162c2ee866085ff 0x1c3439386a104ee))) (q (q (w 0xd2c2c182e50d96 0x26ac4d682df0cf2 0x1aec4f3871b161e 0x1c0438289db04ca) (w 0x74c56881450dfe 0x23ea172c12b0d1e 0x147c47c82e50a5e 0x23bc41b80a3014a)) (q (w 0x103c208883511ea 0xfcc031801d060a 0x7417f86b90c06 0x2edc75a42e580c6) (w 0x1f2a17fc3d70776 0xbfc16c824b1046 0x2a4c09a833500fe 0x241eb81a70822)))) (q (q (q (w 0x17410e4135906e 0x347435484d91042 0x2a7c611405d8abe 0xfcc29788fb0abe) (w 0x23e409a888f0d72 0x4e418289010a3e 0xb940758063003a 0x3a9459c897a826b)) (q (w 0x25640ba8aec834f 0x1f2458783b3113e 0x1dbc3bb89db0ec6 0x1a640d383f5083a) (w 0x3ac1bc833f17d2 0xfd42374175872e 0x5d44548983034f 0xde42978533067e))) (q (q (w 0x3ac1cb8249077a 0x5d429785da82eb 0xb9409a89170a3e 0x1e9a09ac063003a) (w 0x25220bac76d0462 0x8761268d07088a 0x3a2172c51f00c5 0x39d400b83590b1a)) (q (w 0x1ef217fc3d70012 0x74c07581070e72 0x259c49e8132866b 0x10409589bd00f2) (w 0xd0406d89c71656 0x46419a407983a6 0x341c17f41339cea 0xcd612686010bae))))) (q (q (q (q (w 0x5c2bd835901d1 0x3a61eb800905fe 0x2fba17fc56d1a65 0x30ac375434b8652) (w 0x3bc273874b01b6 0x88c1a5893b1a52 0x18a44b683fb07fa 0x3a400c80810842)) (q (w 0x4ac1a08335130e 0x25044b4885312b6 0x105409c8979131a 0x3a6299852f07ae) (w 0xcd61eb83591cc5 0x7d42b68169031d 0x87404a809b108a 0x2412686010bae))) (q (q (w 0x1e9a1ddc33507ae 0x1fa40958eb70ec2 0x1ef421a84c90932 0x28405143bd83a6) (w 0x15ec02f880d032a 0x204196800508b6 0xbfc00583d70496 0xcd41dd83bd0102)) (q (w 0xf5c297813301d2 0x7420a81390012 0x17e172813500c6 0x260c074c12b0e0d) (w 0x2aba03cc34100f2 0x4ac5b987170696 0x227c6c68899114a 0x3bc44a88291136)))) (q (q (q (w 0x2fa403c80f501ee 0x12c22e82ce8267 0x16a42f786ed141e 0x1aa2125c60114e6) (w 0xd7c68b87090e46 0x1af43b889b713ce 0x18a41a0812b1d6e 0x226c44f88a3065b)) (q (w 0x3bc45488951052 0x1e603c80f501ee 0xd74450827112f1 0x14bc09982718a5e) (w 0x1e2099c0630a66 0x11b413881330496 0x17c297853317d2 0xb9409a8063003a))) (q (q (w 0x259c49e81aa80bf 0x10409581271306 0x26203cc3f51ad6 0x1040958967127a) (w 0xe9204cc3f51d6e 0x14bc03141338256 0x263405a89828357 0x345c3398db0816b)) (q (w 0x26dc4f3876f06be 0xa5c3ac89db0762 0x25a4429897b1012 0x3dc077813b1282) (w 0x1e40de81cf03a6 0xfd405a86990132 0x17c48b83410356 0x4d400e82bf05ca)))))) (q (q (q (q (q (w 0xd447478d2480bf 0x22e440c8d4c80f3 0x2d045078ce48133 0x349403c8e830212) (w 0x1e61a883d104ae 0x46c27a8e390669 0x2d61e882bf02e6 0x26602f80991191)) (q (w 0x17436c80f31985 0x1aa41fd83fd1042 0x26423888190832 0x7140d588c10abe) (w 0x4ac03c80b51116 0x105409c851f117e 0x22ec4178063003a 0x6a202ec05f1192))) (q (q (w 0x1c0438189e70ee6 0x117401d804f0292 0x230a04cc1d304b2 0x1e740408099065a) (w 0x3bc4458009066a 0x36c07580f501ee 0x147c45f812b1d6e 0x22bc29788c103a6)) (q (w 0x7420a813900ba 0x20b445a88bb00c6 0x387202ec05f1192 0x2c3c4ed876f185a) (w 0x245c031834907ea 0x17c17288bf00ba 0x17e1fa8e1680bb 0x26667485190d5d)))) (q (q (q (w 0x2d2a05ac3d9060a 0x3ce12483eb146e 0x147c47c8349034d 0x245c40b80f3111e) (w 0xee459040b5816a 0x1abc5f4856b113a 0x205c1ec8ca719d2 0x17e02f889e826b)) (q (w 0x245c02f8be90265 0x2d428f81350a5e 0x18c02e801d102e 0x2d62b986ae80bf) (w 0x204c45f413399d2 0x3d4457851f07ea 0xfac1ec88af122e 0x205c44581c50266))) (q (q (w 0x74031805d00be 0x18e0e28dfc80bf 0x202209aceb514fd 0x96c220413b8342) (w 0x15420d0cab9048e 0x110a0d3c4ef0ada 0x326439541a9848e 0x6a612d81a88357)) (q (w 0x22ca0dec3f51899 0x73e49688d10452 0x2cd2125c6371575 0xc6c74f42718212) (w 0x143c0988bda852f 0x4246f042e58a22 0xa9c18682c2865b 0x1c4c3a18bc713aa))))) (q (q (q (q (w 0x18dc34c86a71042 0xcd6403816e861b 0x2e6c49784ef018d 0x54c0be87110faa) (w 0x18dc2af816f078a 0xc32063c893038e 0x24c2186c1c70abe 0xc341a5c92b0a5e)) (q (w 0x20f4492891f1266 0xc36459892d10ea 0x1dec32a43a591a2 0xe921dcc44d0efa) (w 0x91c12183730d5e 0xd408487cf03f2 0x454196811b1126 0x30ea1d2c21701d6))) (q (q (w 0xb1c37283ad00e6 0x1cf417e8c31178e 0xeb6394872b13b6 0x22cc43a80c70695) (w 0xd2e24a8648818f 0x31c4998e9702de 0x45407583a5120a 0x81c468892d0236)) (q (w 0x90c1b98371048e 0xcb401a81090f9e 0xcd641f8334818f 0x317c468830d1209) (w 0x90c10380c7066a 0x1f3c44981f9048e 0xdc4084811b065a 0x3ac10b811506e6)))) (q (q (q (w 0x18a44b640c7806a 0x14dc498430d9266 0x1a2219ac11f065b 0xe96104837389f2) (w 0x31c01a82610416 0xef612287ce8777 0x37c06e85c11261 0x1f3c2d583a4878b)) (q (w 0xe961dd8035078a 0xeee34f85171261 0x24cc31682dd06cd 0x147c23643bb8776) (w 0x24c46bd83c58a66 0x1d444e68ae1125e 0xeec482834306ca 0x41c3e78241125a))) (q (q (w 0x23b401a80eb042e 0xcd21ddc3a5018e 0x31c01a82630022 0x24c219ac8d10776) (w 0xcd61d28335197a 0x24ac11886af1265 0x21d449685010a5e 0x224c49885331246)) (q (w 0x8f43e78103020e 0xd41d28335049a 0xe966618dda866b 0xe944958ca70619) (w 0x1d4c569834110ea 0xc3647680eb14d6 0x24bc6bd8ab708d9 0x82c10488d115c2))))))) (q (q (q (q (q (q (w 0xd408387cf047a 0x224a1d2c0c711da 0x1d444e683a5061a 0x3ac10b83a114d6) (w 0x31c4768471066a 0x18a416e430d925a 0x1aba19ac93305bb 0xb7449983bb98be)) (q (w 0x24b418688b3162a 0x31c47680eb042e 0xc36297892a85bb 0x41c35488930abe) (w 0x90446887cf0c62 0x26f440d8035049a 0x31c476821706ce 0xef4468442181d6))) (q (q (w 0x1aa443a86310206 0x14bc495855f15b6 0x206c3a98ad3006a 0x23b410b8367137a) (w 0x30a2081c0eb018e 0x21d43e78bcd048a 0xd410b810f020e 0xef40818892877b)) (q (w 0x1d4436a84211166 0xb741dd893306ce 0x31c47680eb042e 0x14cc49841039262) (w 0x4a081c1031246 0x171434442dd8c82 0x140406e80df0d56 0x31c01a87cf04c6)))) (q (q (q (w 0xb5428086aa81bf 0x24b206fc10301be 0x24cc1f8824d1c9a 0x26f44e6881b01be) (w 0x3ac10b83670ea2 0x41c08180c711da 0x24ba06fc0350f9e 0xe9449643f195c2)) (q (w 0xd9c3a889cd0482 0x351c08f80eb042e 0x44063803511da 0x1c7413b43a581be) (w 0xe24178819f0156 0x4ac0fb8147028a 0x35ec1d2846b1252 0x20f44928ae1125e))) (q (q (w 0x90449681f90502 0x2b4c3a589db11a2 0xd9c3a889cd0ea6 0x351c43a80eb042e) (w 0xd0409e80df047a 0x2ae49880c711da 0x273449885fd07e1 0x3ac10b83670ea2)) (q (w 0x904496823d11a2 0x2ac06388ed01be 0x1a2427d86aa8157 0x85c19a836681bf) (w 0x82406f88ed01d6 0xb5401a82610416 0x31c05585b104ba 0x2b6c18640df8206))))) (q (q (q (q (w 0x2b4c36a83bd1126 0xd9c49187530ea2 0x24b429b88750a66 0x23b4075821701be) (w 0x2ae05588b3018e 0x31e68c85df124d 0x224a055c0ab1261 0x2fda06fc0f50afa)) (q (w 0x2c02081c8d11852 0x18045bf414580b6 0x8f602f8884833f 0x101212ec1cd0845) (w 0xb561eb817f0566 0x102451a807b1ac9 0xd0c4fd407b800e 0x10740dc8b60861b))) (q (q (w 0x39f20dcc90d0836 0x15ac56f43358c9e 0xca418a81d6874b 0xfc61d286ae877b) (w 0x334a202c00910dd 0x1dfc3d244218bb2 0x1a5431186a0886b 0xc9c1898a3088d7)) (q (w 0x12661e9889288df 0x51227ac35314ed 0x2e0c5e94145844a 0x36ba27dc12b1d5e) (w 0x1a22288c3491862 0x69228bc5a909ee 0x16140aa85151422 0x146607a8cc2834b)))) (q (q (q (w 0x74602b81d10291 0xa1a2b9c6991409 0xc9c1454583844a 0x1f5a2c6c0590b17) (w 0x17064b689d10cfa 0x3d448283db1125 0x17161af83670686 0x3a1a142c2851c49)) (q (w 0x147c4d045db80b6 0x16f22eec05f130a 0x129e31c82c7094e 0x245a301c12b1cf5) (w 0x1dcc50a4623957e 0x28c45b081c88d77 0x72668b890d1b6a 0x1af6314822d0b81))) (q (q (w 0x10cc21581ef16f9 0x96c71485d48dd7 0x157c5ae46ef88ba 0x86411389c28deb) (w 0x89e2d48ad68433 0x396209ac1650269 0x3dc1b3470781de 0xd6409a47118456)) (q (w 0x171406f86ae826b 0x21d411280df86c6 0x2f7c5ea45c58cfa 0x2f3414b892304ce) (w 0x17143a886d50e36 0x18b418d8875044a 0x17162ce892f0b36 0x171438ec96d1265)))))) (q (q (q (q (q (w 0x18b4112867d1262 0x1d5406f871c8b8b 0x2fb43ed822510ea 0x37e1a0862d0b8a) (w 0x279c52e82290495 0x1a9472186a28b8b 0x13c453284428e3b 0x367461b47238d06)) (q (w 0x1d5e1ce8cbc8e9f 0x1d8622e86c10015 0xb561eb82d50321 0x1a8a3bdc0811ced) (w 0x26723d2c3b3140e 0x13f439147b999a6 0x4741be44fd89de 0x1a4c29f86088e47))) (q (q (w 0x1eee0e18d7c8c13 0x1e6a3e6c3511b0d 0x18c45cc47eb8636 0x18dc18b8a229027) (w 0x208e1a183b69033 0xe2407b80ef09c5 0xd0409e8d7f028e 0x184676482d988a)) (q (w 0x21362d2818e907f 0x1aba427c39b0dd5 0xc9441d489b879e 0x22d63188d2e914b) (w 0x10cc216833716f9 0x22f6192825c916f 0x1fb231dc1cd0c75 0x345c354855b0f22)))) (q (q (q (w 0xa41b247ed9a96 0x2bb21b2c44f004e 0x1f0c576444f99ce 0x207c3ec8acc917f) (w 0x1364193866a91b3 0x8cc3168b9091e3 0x14ac3cc491993f6 0x246652e8918925f)) (q (w 0x345c6da89b7125d 0x2ef44108771121a 0xce45be42838506 0xe6c1e786eb085a) (w 0x13402489f8925f 0x24ee64d883a8093 0x211249ec32508e9 0x21124a4c5790ad6))) (q (q (w 0x19824b6c57b0ada 0x16c416497b8c52 0x1e8a416c8431096 0x193467b497f80b6) (w 0x12c625884c69313 0x522263ca5316b1 0x2dec217499982ee 0x17d422c8a7a9337)) (q (w 0x1244288b9710ba 0x5343d8445990c2 0x5c416d80eb01ea 0x10a42128089057a) (w 0x20dc1308409084e 0x3434983930d72 0x26c04a800f000a 0x21a41408495013a))))) (q (q (q (q (w 0x116442c805b10c2 0x26e4218414d8256 0x32ec14681b50e52 0x20cc19d82290636) (w 0x16c140809d012a 0x1ed20b8c12b0d1e 0x3ac3d8896d07c6 0x5240a381b5038e)) (q (w 0x9860078005001a 0x98437f89db1751 0x4ac347805b02e2 0xcec1a484c68677) (w 0x14bc00b814d0d22 0x2540078005001a 0x21a4430809d0136 0x147c428845910b2))) (q (q (w 0x14cc430409590c2 0x25604a88490137 0x209c0a6c53710c1 0x1e8204ac0950677) (w 0x3c002800d0d6a 0x15e435544278cb2 0xfcc38d8b8488b3 0x74c0a48acf0e0a)) (q (w 0x1400687a109a6 0x2144263c12b001e 0x34297851f002e 0x16c430800f000a) (w 0x1f3c19288490676 0x3c0068005012a 0x293443040958136 0x85c663866a8137)))) (q (q (q (w 0x13ec3e887f518aa 0x26c3dc804b008e 0x218465e88590c52 0x21a404d8d4e8cb3) (w 0x20bc430839d013a 0x2784131409b812a 0xa7c0078005197a 0x21841ce82a10666)) (q (w 0x1e8214fc04b008e 0x3c002800d00be 0x1ed66a388608543 0x209c3da85fd1a9d) (w 0x26c3e787a10542 0x140068095105e 0x256430809d001e 0x143204dcd4f0f41))) (q (q (w 0x12e430804d0096 0x2e5c4178601053d 0x1436430804b0f72 0x20bc3d0839d0cb1) (w 0x140068b9708c6 0x19662698861001e 0x19823e9c7d310c1 0x1c6c2418c130fda)) (q (w 0x1c144f386d50e2a 0x20bc02d82610e02 0x191c32c885d0fa6 0x210c425850d10b2) (w 0x147c428812b0c36 0x134c19d8861012a 0x14006801710ca 0x16c2634261801e))))))))) (q (q (q (q (q (q (q (q (w 0x343e782a1064a 0x20b2263c00f000a 0x1cc441b89db15a6 0x5c44a683930e52) (w 0x4ac430805b0636 0x20cc263850d10b2 0xe74526842682e3 0x24241a48171105e)) (q (w 0x131c13086431136 0x218404e851f10a2 0x3400b80950972 0x98619d800f000a) (w 0x212424385fb0135 0x3c002800d04c2 0x218404e804d008e 0x11e04a84af096a))) (q (q (w 0x11c026c52f10c1 0x25651287b8808f 0x1ee204dc5d90c0d 0x179c3dc409d8b52) (w 0xcee2f587b884c3 0x1ee2213c5ef0f71 0x17c43dc44878bda 0x12e62f987b8895f)) (q (w 0x1ee2263c5f70f71 0x17f43dc45a98bf6 0x17ae2fc87b88bcf 0x1ee22f6c5f50f71) (w 0x195c3dc45ad8b5a 0x9e613c87b88bdf 0x1ee213dc27b0f71 0x2acc3dc45f19572)))) (q (q (q (w 0x17d652887b88be7 0x1ee2184c3090f71 0x2f8c3dc45f797ba 0x17ee63087b88bf3) (w 0x1ee213ec27d0f71 0x344c3dc45fd949a 0x4fe09f87b88c0f 0x1ee2323ca7b0f71)) (q (w 0x176466d465797c2 0x209e48387b88fa7 0x1ee2416cd5f0f71 0x2d543dc482f9b2a) (w 0x20de6e687b89067 0x238a424ca730f71 0x26cc3dc484b8bb2 0x21762ec8b7690a3))) (q (q (w 0x1ee20afc15f0f71 0x389c3dc48659af6 0x226e64187b890d3 0x1ee2471c9910f71) (w 0x176474249079812 0x25b62ec8e7e9213 0x16ba259c4b30f71 0x6843dc45af8bb2)) (q (w 0x145e28b87b88343 0x84a113c2270f71 0x176430442138bb2 0x216402587b88bb3) (w 0x18262698c728097 0x21840e985370fcd 0x14006804d002e 0x32443de47b9801e))))) (q (q (q (q (w 0x113c2ad8d030a3e 0x5c4308843007a 0x3c002800d009a 0x1ee421187770f92) (w 0x12c1378c430b1a 0xa3c335860d0c52 0x1dcc3ba872d0e36 0x1e7419287b90846)) (q (w 0x34026801709a6 0x369201ec00f000a 0x1e8435a864d144e 0x134c3ce83250f72) (w 0x14006804d002e 0x28fc08f404b801e 0x117c42289490d82 0x14dc54387e70a1a))) (q (q (w 0x1243de8861008e 0x1402587cf08e2 0x39aa025c00f001a 0x1ec42a980eb090a) (w 0x2cf435081470d26 0x279c569839307ba 0x31ec3ac875f0f96 0xd2434c8b0f02e2)) (q (w 0x1ae41f98409122e 0x1e9c314884509de 0x1f9c02d850d0256 0xf43e787a10a6e) (w 0x5c023804b0fd2 0x1243de8861009a 0x14007800d0f3a 0xf4299876c807b)))) (q (q (q (w 0x21840078005001a 0x1ed415087e6807b 0x179c14f80478f9e 0x3c002800d10c2) (w 0x11a025c03d0502 0xa040078005001a 0x11e01e829f007a 0x330c0d280ed11a9)) (q (w 0x34343d88053038e 0x1bfc3c48a87122e 0x13ec3f483f30812 0x1ae426a827504e6) (w 0x4ac38b84630cb2 0x1a343d080490f7a 0x18143b684d30096 0xa843e7804d002e))) (q (q (w 0xf4140814d0fce 0x2184007800d000a 0x24fc3fd4005808e 0x3600280eb01ea) (w 0x1aba007c005169d 0x3c3fd8e5b06de 0x3e0028493092e 0x134c3d3871b1a45)) (q (w 0x9f42f68705064a 0x74c02d8b970292 0x14bc29980170eda 0x1e8402e8281088a) (w 0x147c3de812b0d3e 0xf600284410fc6 0x22743de83251521 0x3834531800f0a3e)))))) (q (q (q (q (q (w 0x110c01e87e90d12 0x143d0805f088a 0x1ef45f482aa801f 0x2da428f8a8d0a5e) (w 0x343d08493092e 0xf43f4800f0f96 0x124c24b8971000a 0x116c6d6400d800a)) (q (w 0x2742f685d2801f 0x11e348827c807b 0x2df2024c0050145 0x14541404b800a) (w 0x28e0028a7e809b 0x28d20a6c00505f5 0x145494171800a 0x30e00280c2853f))) (q (q (w 0xcba150c0050925 0x1440342ab800a 0xcbe002844285f7 0x10fa1b7c005092d) (w 0x14584443f800a 0xb3e00282ce8887 0x3052222c0051009 0x146424485800a)) (q (w 0x125e0028bd08927 0x1da20bfc00502fd 0x14056450d800a 0x16360028b1c815b) (w 0x297a302c0051aa5 0x142034659800a 0x1da60028b40880f 0x1fea3dac0051405)))) (q (q (q (w 0x1403c47b9800a 0x16be00285ae80f3 0xc0210ec0050439 0x1403d4301800a) (w 0x1bae00286ea80f7 0x6a23fdc0051cd1 0x1409a41a9800a 0xb5600282d4826b)) (q (w 0x213a27ec00509f9 0x1445b4805800a 0x16002892e900f 0x5ba421c3511431) (w 0x5be00882b50012 0x110a422c33916bd 0x77e40386eb03be 0x2e92427c0571645))) (q (q (w 0x47a42ccaed1972 0x14ac657411f806a 0x1e62430c7551bda 0x24346da81c91cce) (w 0xfec43088211a2e 0x142a141c28307fa 0x14cc4ad48618c7e 0x1d4436a8cb5116f)) (q (w 0x235607a82251b36 0x72497c3d91d21 0x14dc440892b11aa 0x24bc46f8a8d1142) (w 0x23564c78a53131e 0x3d41f980fd12f1 0x220454388a10d72 0x30cc1d1809481fb))))) (q (q (q (q (w 0x14cc4ad85db130e 0xd7435a86b9060e 0x24ac00e8281062e 0x235401b88df01fa) (w 0x263c4c685371102 0xa0467d85da803b 0xf9474840fd92b6 0x3f443089868747)) (q (w 0x14cc1d1892b00be 0x220446a8037003a 0x764c6898f0a6e 0x2d9207ec39d0bf9) (w 0x2dd21d1c22515f2 0xd5c3df45db9d4a 0x160e18d85828bfb 0x262a3dfc3cf1009))) (q (q (w 0x378c391401d803a 0x1a22402ca1b002e 0x257c4c64861813a 0x23ec51f898c91ab) (w 0xafc675492f803a 0x24ba4c8c3e11293 0x95432448d591aa 0x24be140805e8c93)) (q (w 0xda4cec5371315 0x2fa44bc85c31636 0x38ac4c7892f19f6 0x23ec4c5899d1102) (w 0x2354495898d003a 0xd4c1aa8016803b 0x147c4b688c091ab 0x263a4d5c533131b)))) (q (q (q (w 0x32fc4d549b3925e 0x28b41a986889357 0xe5c4dac15f04fa 0x14cc236809d0bda) (w 0x6a451649b98a3e 0x26e404a49c189e2 0x20bc13e49ab9356 0xf7412a82d89373)) (q (w 0xc6c2c688df00fa 0x85c573407d8616 0x5dc759458d86fa 0x253465d872b075a) (w 0xf7c46f88a10452 0xaf403e858d07ba 0x214c4a08969104e 0x4ac314898f00b6))) (q (q (w 0x33ec55f407d803a 0x2304314807d1256 0x3a044dc86910bce 0xd4c46a8df1006e) (w 0x26ac4c3868506a2 0x11b44ad8979003a 0x1caa03ec51f0a66 0xaf665a81778b8a)) (q (w 0x50a1d6c05b1299 0x5ec0bc82a718de 0x2f1c16182c7184e 0x1cf452e8eb315a6) (w 0x22841d6872b0e62 0x24ac1e483df006e 0x95446f831b057a 0x18a44a089690032))))))) (q (q (q (q (q (q (w 0xde410b805b003a 0x33ec4eb414386ee 0xf741f4892b17d2 0xddc10b814304be) (w 0x26ac4c38e8106f2 0x2a420a1c8c100b6 0xf7401b892b19f6 0xafc5dc83d1188e)) (q (w 0x16f4239866482f3 0x99c25c864d0452 0x19f433d83890a26 0x99452e87f917da) (w 0x1ca4395872d13b6 0x5e446f831b129a 0x50c2d68df10256 0x179c460862900b6))) (q (q (w 0x744d589870d22 0x14cc236895b12f2 0x25320a1c07d0a3e 0x230402d801d02ee) (w 0x26ac4c3853312b6 0x2bd4495417791be 0x50c46f8177062e 0x33ec49541779182)) (q (w 0x5e60a186930726 0x5ee2d68a0f02dd 0x166c10b8dd90b71 0x5ec740827d166a) (w 0x18a455f891707a2 0x11b400e83931256 0x23040a1807d0a3e 0x26ac4c3853312b6)))) (q (q (q (w 0x50c349817902ee 0x1144402407d905e 0x14cc28f896c8287 0x1bfc0a4417780fa) (w 0x263c02b81c309f6 0x139c36385470802 0x4ac1a482030d02 0x118c429894112d2)) (q (w 0x742ce802b0d32 0xf7401b88a111be 0x50c49583c907be 0x5dc46083971366) (w 0x14cc4bc8e0712b6 0x26ac4c3807d0a3e 0x81c164818a80fb 0x10243e6842b0d6e))) (q (q (w 0x22020a1c3931086 0x1f603e81778a6e 0xb520bcc3990bb1 0xaac22182cb02c2) (w 0x62e3ab898a82c3 0x27f446089fb130e 0xd0446f8759136e 0x70c4d2892a8387)) (q (w 0x70e4ed876f11be 0x262c4d98d451101 0xaf63ab892a8557 0x27f44c388c10556) (w 0x17ea155c98b13f6 0x220418d81f7179a 0x2742138693073e 0x23041128ac50bda))))) (q (q (q (q (w 0x1b544c582670316 0xd0453382ab0ea2 0xb260fb89788317 0xb2616484cb1101) (w 0xc6c29b8bcd1101 0x262c16485a912b6 0x23046fd82330daa 0xaac3a889cd003a)) (q (w 0x70c0c589870682 0x3f449542c991be 0xb24558898b0597 0x62c4c386370466) (w 0x1d444e6801d1256 0x237c1a081c30556 0xaac4de8773134a 0x20da0c5c34111be))) (q (q (w 0x237c6a289870fe2 0x89455d89868387 0xaae00e88df0c62 0x24ac1cf8af70129) (w 0xa0c6558d628593 0xbb415582c907fa 0x1dcc40d82c3058e 0x1d444de8741139a)) (q (w 0x23041128b650636 0x25a44a088530386 0x7446f86310316 0xaf20c5c98b0272) (w 0x89446081c39366 0x2f3445b42ab9102 0x70c46082bd8636 0xaac1af87510daa)))) (q (q (q (w 0xb2a0e1c8810682 0x263c15e88c100be 0x1d4436a89cd1562 0x70c4c3823313f6) (w 0x18c40c588811316 0x62e1a0801d11be 0x70e095870b084d 0xaae31b82330b81)) (q (w 0x15ca15ec3c90dd5 0x10d426d42c98692 0x262a165c49d089a 0x62c16ac8fb00fa) (w 0x8fc1c783788317 0x3c408b42ed86a6 0xef21d6c36106be 0x2afc3d289ed032e))) (q (q (w 0x26cc0bb41978d32 0x28c0c744359316 0x5942d280a39d6a 0xf5c00485fd002e) (w 0x18144c744738316 0xf8c199898b073a 0x136e21a892b0316 0x1dea27dc1651099)) (q (w 0x263a00bc017013e 0x262c1ce842b0812 0x24ac0c583cb0666 0xf744f2409f886a) (w 0x14cc4c545478666 0x31545538b068ae7 0x277c4e68b0b066a 0x1d2c3a884e509ce)))))) (q (q (q (q (q (w 0x167423189f11992 0x14dc44080fd01ea 0x136c450896910a6 0x10d44958757130e) (w 0x1f447d813d003a 0x256c04f89131316 0x1f64c589790ae6 0x2a8c638839f0099)) (q (w 0x22840c582bf1256 0x31c41cf8c64809b 0xafc4958aa3009a 0x263a026c8a10316) (w 0x44204fc91314a6 0x2e2c00b44358722 0xfcc0da800907ae 0x30645de84231226))) (q (q (w 0xa0c4508cfb0316 0x214c03e88c1003a 0x17e200bc9691282 0x176c55f84db8c36) (w 0x7403e88c11226 0xf451c803a8ae7 0x15cc239808108ba 0x3ac10b89871316)) (q (w 0x1cb44e38b1919e2 0x1dc43b989db136e 0xa0c45080170ede 0x744b4894110a6) (w 0x1f467d88c10316 0x1f44c6401785aa 0x263c02688808317 0x13629980170316)))) (q (q (q (w 0x1f446089db05f9 0x136026898a8317 0x13407a899d1101 0x31bc1c4404d93e2) (w 0x120c21384d704ce 0x62c28f897908da 0x1e34265888100b6 0x26ec40a881b13b6)) (q (w 0x17e401e861b088e 0x24ac4b489410bda 0x27c4012813d002e 0x17c44ad809d0436) (w 0xd0c63d8987009a 0x744e582170d32 0x1364c5807d1182 0x99c23e8461084d))) (q (q (w 0x16c5e682890cbe 0x191c26584471102 0x2742fc85ed042e 0x62e03e88c10c36) (w 0x1f4460892b12fe 0x197c26b826c8507 0x118c6358d0d0a26 0xa0c115821b12f2)) (q (w 0x25a44a0885300b6 0x230400e862f027a 0x24ac4ad818b00fa 0x1a8c4c581770a66) (w 0x1d1436a881b1a2e 0x1d4c3a889bd04ca 0x31ec4c3804d0e96 0x1f446086990686))))) (q (q (q (q (w 0x24ac04f801d002e 0x4747284017802e 0x13652e8aca803b 0x57a00bc01705a9) (w 0x77a03ec09d0bda 0x186c10f409f8796 0x205c2be88e90d56 0x1774381851882ef)) (q (w 0x74c6f78bf30ee6 0x3164355418b81ea 0x62c474863f1a32 0x265a0bbc1771156) (w 0x179c2f688cb0d7a 0x130426285e08317 0xd7c012823a83bf 0x10844bb421f938e))) (q (q (w 0x143c33d81de84db 0x12043c4826513be 0x130c26084bf00b6 0x18a42ce87dc83bf) (w 0x130425f860112d6 0x32cc60d4283898a 0x17c4bb42d5864a 0x21f4140839d124a)) (q (w 0x9b42f386930742 0x11ce546891684db 0x1eba23ec539002d 0x4f4095851500ee) (w 0x16c26184c1097e 0x9b445d853312ae 0x259a03bc53710fa 0x25bc03bc0770a3e)))) (q (q (q (w 0x135e126822684db 0x54009800b0991 0x14b400b44c98ad6 0x7b60f680168a1f) (w 0x5a296c52f002d 0x14f400b45258a4a 0x14c629880168a5f 0x5a0f5c1eb002d)) (q (w 0x15d400b41e783ce 0x14f62bb80168a73 0x5a2b8c571002d 0x149c00b453b8a76) (w 0x146e28d80168a4f 0x5a2b2c565002d 0x15a400b45678ace 0x7860f080168ad3))) (q (q (w 0x5a0eec1dd002d 0x166400b41f183e2 0x7ce2c481f2802f 0x150226fc58909bd) (w 0x16242c045418b12 0x7d62c481f48ae7 0x36fa2bac1ef1089 0xa0c2f345778d16)) (q (w 0x160634c8c7a8507 0x23622c4c6990f49 0x16bc417458d8c52 0x6960dd81a48b33) (w 0x2bd20ddc68f05c9 0x132435742e58b52 0xb5445d44c999d2 0x315c0e28977125e)))))))) (q (q (q (q (q (q (w 0x23c244848d07da 0x2494247808b0122 0x9b447a84c907c2 0x23e29b896e8117) (w 0x30ca045c08b10fa 0x27454e4091860e 0x14b44b7426d898e 0x4ac3d68c1085ab)) (q (w 0x13041c9892503a6 0x25bc03b88f50986 0x14cc4b7407785aa 0xc1e28f896e85ab) (w 0x1226183868f12cd 0x1e344b587f912f5 0x16c0ef84810bda 0x130425f82831176))) (q (q (w 0x25bc0458973098a 0x255c18389670912 0x1a4c047887d05aa 0x259c047887d00ee) (w 0x1de4b78489060e 0x290a045c2510201 0x153c344408f84a2 0x8946688d9a83bf)) (q (w 0x1dc4ea42838636 0xc1e03b8a8e85ab 0x1c32240c0771021 0x1dc274448980ee) (w 0x123e03b86ca891b 0x2e7225fc0770f31 0x1dc36b44c180ee 0x24e03b80928987)))) (q (q (q (w 0x1b3a262c0770dc9 0x1dc3cf44c980ee 0x153e03b879089d3 0x12422d7c0770f29) (w 0x1dc5fd449180ee 0x176e03b86c88bb3 0x10022fdc0771461 0x1dc374440180ee)) (q (w 0x197e03b8c6a8bfb 0x19fa069c07701a5 0x1dc69c467f80ee 0x1b2e03b86de8d93) (w 0x138a367c0771a51 0x1dc69f44e380ee 0x1b7e03b8d3c8daf 0x1f7a372c07716c1))) (q (q (w 0x1dc6aa46e980ee 0x1c2e03b8d6e8dd7 0x75a386c0770e8d 0x1dc65741d780ee) (w 0x1e4603b8c528e8f 0x10f23cac077171d 0x1dc00d443d80ee 0x1e6603b8ae28037)) (q (w 0x369a37dc0770df5 0x1dc057479f80ee 0x1e9603b89c2815f 0x862313c0770c4d) (w 0x1dc0dc421980ee 0x72603b81c88373 0x11ba288c0770a21 0x1dc603446f80ee))))) (q (q (q (q (w 0xef603b83bc8f5f 0x1c723e6c0770fd9 0x1dc0cb471d80ee 0x7e03b801e832f) (w 0x199404e864d0675 0x1cb43a287f91a1a 0x30a4081805b0e62 0x283c65687ce80ef)) (q (w 0x13bc432809d156a 0x14b426980771166 0x23b4299892308da 0x147c494853710ea) (w 0x1614363848e80ef 0x144c28a805309ce 0x134c3a2878f1a1a 0x1d7c5d1405388c6))) (q (q (w 0x9d449a84d500a6 0x1dc38b846304e6 0x24a449183410256 0x147c299869110ea) (w 0x249c62f852d0a6e 0x31c30d863d0c7e 0x20f448f88ed027a 0x31e08a84f480ef)) (q (w 0x1996226877f097d 0x4a3bfc3e11675 0x4a3efc4530d82 0x2f045d247ed8afe) (w 0x2ed2402cbcd0fe3 0x3d4141481187be 0x89418d88048507 0x55c076817c9087)))) (q (q (q (w 0x28e0b480a2908b 0x201c21581f10095 0x5741d941698796 0x6c05383f90bb2) (w 0x9fc2538021054e 0x273459982c3058e 0x1d443b186d50e82 0x27446fa83430e96)) (q (w 0x1a644fa4021845a 0x5764e78ebe814f 0xd0409e8a3b16ad 0xfd457e8bbc8bb3) (w 0xfe465048078692 0x55c0ac87a487f3 0x10b40508658909b 0x214e1c783510856))) (q (q (w 0x255420fcc9b083d 0x22060e68dd490fb 0xfcc34e815b0765 0x1df435b85af0986) (w 0x242c226864d069e 0x38fc15482ad054e 0x1c6c16184a70b7a 0x1443b1873d14ba)) (q (w 0x1dc43ba847700aa 0x74c41d8e730ede 0x146114831f0c5a 0x35da0adc44b09c5) (w 0x287440942a98c4e 0x7ac02444778dea 0x16f4165866a8b5f 0x106a165c71b139a)))))) (q (q (q (q (q (w 0x34d4247831107f6 0xe5404543119946 0xa401383668117 0x22de29b89a09143) (w 0x295c6708105163d 0x22ee1ef838f1022 0x2222460c4390d25 0xa0446088b70462)) (q (w 0x32fc4cb83970a5a 0x1dfa45dc8bb1156 0x28fc50d850119c2 0xe5c45d89a307c2) (w 0xc1436e891c8eff 0x1d7c3ff895511d2 0x1354139827500a6 0x4ac3bf89350e2e))) (q (q (w 0x2d24296899708c6 0x20bc4608cbf130a 0x254c43383970a3e 0x1b7645b88890502) (w 0x26823bfce2b1345 0x1c8c3d046dd8dba 0xfd41a48b38916f 0x1414287845e9177)) (q (w 0x162a460c0070212 0x4f4594458b80aa 0x236650d87a091ab 0x121e2f6809d090d) (w 0x2224455839917d5 0x237e29681d3039a 0x335a47ac22f1795 0x268a21cc8cb0872)))) (q (q (q (w 0x330c4c248fb88fe 0x1d4c569852908fa 0x23a407a822506ce 0xf841f288ab1206) (w 0x10e44d188fb07ce 0x1b4c678443988e2 0x1b4e0e387388a53 0x2c7a47dcc4509c5)) (q (w 0x2ed408287a104b6 0x6b44bf410594aa 0x32ca0d6c2291bf6 0x95439147a1864a) (w 0x244e5dc8a1b0f62 0x2496084811d0541 0x24ae1ea83e11209 0x1d824a0c09d0ba1))) (q (q (w 0xcc43da4957823a 0x256e64389048663 0x12664ad83c90931 0x22c64588e711115) (w 0x21cc43584051cc9 0x256e38c848e880b 0x103c20881e30361 0xf5c07f8b8b053e)) (q (w 0x2b54060833c81ff 0x2c320800f15f6 0x1174040803b05fe 0x13c4197400f87ae) (w 0x1a7427286808183 0x112431c8bf08363 0xa7e1a18a6883c7 0xbfe4cb8deb1205))))) (q (q (q (q (w 0x167431486991609 0xebc33c83b4867b 0x19f433a83b2875f 0x5640aa85fa876b) (w 0x15c42b2800a8cfb 0x259e23684b88ae3 0x5a4b4cc171151 0x279c59e45678ace)) (q (w 0x77e0ef855092d7 0x295c7028e551675 0x25b6463838f1436 0x35606a812b09d5) (w 0x17ea4b7c92f11d1 0xca44ef8315066a 0x25ce3548b11102a 0x2e524bbc53711c9))) (q (q (w 0x1d5446a831119ea 0x1fd440089db0ef2 0x25dc4374311851e 0x25de5cb88dc90df) (w 0x236a4bcc52d11c9 0xf9c35686af0ade 0x391c173895a8adf 0x1b545ba87a30b16)) (q (w 0x1c14093812313b6 0x16c4878cdd0dfe 0x17fc2f688d704de 0x25e447288d31062) (w 0xd0443780f5027a 0x8ac2c58306824f 0x337472382e70436 0x4f41378b750f46)))) (w 0x173c05b0682 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(2,9334921798840795529369),(4,102815948365981),(5,14631403653),(6,729663412841750553),(7,4645147224734983510237807119597701),(9,14631403667),(10,14631403683),(11,120960239009888),(13,2804112281281264459785),(14,102816485318789),(15,119697676230352541602906178),(16,17946626629894065510107665866214940700),(17,6085386449600359341903236829511696),(21,30528992835895347489480709),(25,125357748953229),(27,16711630906),(30,1121522214451314790),(35,75263971091146425163333734),(36,11678236816),(37,106115691405456),(38,1878068671827189796),(40,42371191129194479563251550132648484870),(41,39187828535114001626727583948856991276189444341766),(46,1148556447806980121),(47,140192094945305),(49,1441292072853413913),(51,900803498022609028),(52,900812295524974729),(53,900812294652502148),(55,563000534916046868),(59,76473745600603882857594944),(60,125906632220845),(61,631407757753843346914694824069),(62,9187509981884951339110),(66,544755279439118144216222564484),(68,30527332484802529967898632),(69,1031423831812808851),(71,815244452360388652),(72,16040583271),(73,1823983139865886726),(74,136904567095398),(75,495233748711197223085636001940),(76,139100838854708),(77,1117020815994978407),(78,15369789542),(79,869297544769151129),(80,846779546229547167),(81,66499000599488435621961876),(83,4612172457768638652436),(85,105564190449728),(86,9408960980014106779817),(87,1072086601833347573243160272902),(88,402910274813403923555219794054312712437766),(89,4612172460518827106333),(90,1139522868528611368),(96,14161297540),(97,12819243169),(99,846776247359135897),(105,427414925790639929054189556803002207272983),(106,1787978535659577367),(108,130869245464505973024653331),(109,238708374114582548),(111,58034047606599358383235113),(112,119859250946199),(114,124256760553619),(116,3209972187095651000340),(121,1139547607070515369),(126,136902151053414),(127,9408681745840482754707),(128,828761848245592211),(129,732918538042295384257480433689),(130,76775239023612806093512861),(133,1116981778567078037),(136,6936804533563640979589),(139,119989614136321549866778630),(143,6641571046246063448210),(147,70428378375986184320262173),(153,139100838756392),(154,66497856896837970941870227),(155,117658348609682),(157,1396168115448356895),(158,974901),(159,8449577170191053504614),(161,9408960980014576656565),(162,22064851765523321018589204),(166,131403519107230),(173,2048704130070959921577917788864528),(174,11400650844137551470637),(175,8560307172579944472678),(176,8117436689976502100125),(180,7121285486749087539296),(181,986391685037916307),(183,8043627195683594150051),(184,140200686117008),(186,4624884614615177746975814507012121),(187,628950012964109480003421773849),(188,9187505468939475034215),(189,6936818042713255731302),(191,106114550341789),(197,9372067513853161553973),(203,20771378172080639769551527132409298950),(206,1116992224732946578),(207,9187541524126652276905),(208,8449514118697630974054),(210,2393564519895237873843224539537430),(211,14698127514),(212,1031440325292630162),(213,163285866332268),(214,37782732347140043436269593),(216,292183471311629576360560050198),(219,85837127659277656353087508),(220,7708107968794513469805570184945670),(221,846781817947980025184741867536),(222,1396172513696243753),(225,6288121449621860498231775407259673),(228,7708107968794144530410048858595334),(229,1585320401322614801),(231,8412580083309285474341),(232,10330613570575056158737),(235,237698391407338813264566026246),(238,88521357631584),(239,1017934476763349170),(240,106113677910112),(241,30528992867438140020277293),(243,88521223381088),(245,88521223315552),(246,106113677893728),(248,106113677795424),(249,864779649611399265),(250,7084274890716094791777),(251,1396163717401845785),(257,3800484181233398816803),(262,12483649703),(265,125359560679527),(268,2150158270166174178968100162125830),(270,70126146925649906248163474),(271,762659319474213650280518844450),(275,1062975417483559014),(280,4612140935320965455897),(284,175928370536465),(286,1148554254622400552),(293,14021128846212858224676),(297,1117018613012013202),(302,1441205211434975261),(304,128108339716198),(306,3383639),(310,129757741654118),(312,842272647731773587),(315,10847144907794660253730),(316,92919941062758),(317,96218610196582),(318,8560307172579944448102),(319,13134568224770857803817),(321,2693463350283608498201),(322,10847144907794593128457),(327,13577299087540454170665),(331,1333121018059104294),(335,3800484175185682210836),(336,112710814679172),(340,1010273924621856611163716468781),(341,68726255165485),(347,3726679192189721223193),(350,7121285486749423108249),(356,15237573619715274326075),(357,8620291507129364616734062768422916),(358,71636086715060426458071173),(359,120409074065540),(362,3166831053069703132748883200831401373210902534),(366,1067479020399337619),(367,170428463366166),(368,9187293795359009251476),(370,1121506821087338598),(371,6288279868767808153524566239682580),(374,869294245227552916),(379,76171477247671636823859248),(380,463906499304169508),(381,8154447272264659714180),(382,1396180759630700585),(383,13135225820142959427687),(384,584364524919202901947090976925),(385,16980574444),(386,1121499123700572329),(387,19948973277232295430979588),(388,71938096822548198619160678),(390,1387164214527172653),(391,136900472651816),(392,18278852516533342874463074383915425798),(396,10920675176161690656776),(398,208915598368813),(405,136350314766485),(406,12886155328),(407,116009349562500),(408,869292046204280985),(410,1612353544966168646),(413,1071984269831225446),(414,563006585048694843),(421,130307430506668),(434,97934355033536117044846642),(439,120407396073604),(441,15168061589),(448,124258908037267),(449,563017031013466160),(453,463906499908247593),(465,463906499304202281),(466,139103053217816),(470,983017482207241834321506705414),(471,1414164371814563866),(474,1414184712981143578),(476,274854729019052312896213467140),(477,139101107355712),(478,237704134395291305010513772550),(482,2040007),(483,463926290916220973),(504,139100838625304),(508,1441205211435065375),(512,1783460091014545414),(513,3984933591626784358417),(514,5608481266640972120088),(515,869297544769118365),(521,169328347684889),(523,623997040007187965909645131801),(524,4612172442925432832022),(527,1661864000788758560),(528,2089063),(531,1044959371652808806),(538,7121289988699245977733),(540,9372067496265539092505),(542,30529029805961730265759748),(543,108312768168068),(544,109412279795844),(545,106114751766686),(546,986391133604241540),(550,1459208065542299652),(551,3579082721601907982368),(552,1121499673456353443),(555,8560320698774203957381),(556,16980476109),(559,1026932878649892996),(562,982944339723124794798035222532),(563,179227241021511),(564,179227241136199),(565,1711436585059000412),(566,14362935495),(567,262470491963644311155090112518),(569,16979828794),(570,9408276366892263145497),(571,4612122911574728187933),(572,1477234008990990404),(573,136899398909976),(574,16711753824),(575,17047724220),(576,14611532742963090702365),(578,97867407704196),(579,1121527164468248678),(580,309517956370640773950334025734),(582,5679238111011813100623777931362308),(583,1783450743219552262),(584,1824016129241743426),(585,9408960980014106779808),(587,9408708773487171707040),(588,851279839670779932),(591,9150017441862252757017),(595,107605466447052119063502884),(598,128452353245149422426816524),(599,1071984267951915110),(600,114912388055181),(601,1139538264443166822),(604,1071980969417031782),(605,13135468944696331903012),(607,1783483732595408962),(608,19948788832309556472315908),(609,1751925545827958790),(610,1765436344710070278),(611,128108474212454),(612,1841997538375368710),(613,136904768495769),(614,1477295581642129416),(618,3578997151557035933713),(619,1062975417752035430),(621,1121522212303380582),(623,114912656949345),(624,76473708504447704423047321),(625,19948788832312304915841028),(628,1837526928123854914),(629,1787978535861379090),(633,1657464857115041840),(634,846776247359135892),(637,6936818032816577216659),(638,8449559140399112691844),(644,436896996973305881),(645,16980476000),(646,140200686002345),(647,1646688),(648,51509978324424639326387677559229906948),(651,125907303284838),(652,10330613578273516658713),(653,1761376),(657,94905178124557991190765603),(658,16711868512),(659,14429659232),(660,37782916814591226429120548),(661,119997251088368065889673222),(662,2039904),(663,16711360608),(664,1253472),(668,14832345184),(669,13490135136),(670,121509793472608),(672,1117010368755073121),(675,869299193835266217),(679,1769972933713297474),(690,14832853088),(691,1139531116207931488),(692,121510732996704),(695,9335083931726117052460),(696,14832148576),(697,9298154428527721807969),(698,7674714822310257369228),(699,12618036868861838114889),(703,1139536613564973213),(704,4612140914428902522921),(705,1333094629780037670),(707,16980082866),(708,4612172441275964211226),(709,1333088032240377873),(710,1927609366770057252),(711,3984960646211776692265),(713,12987070831177568067609),(716,9335174022961124778153),(722,14832345235),(723,14905446649199623692322),(724,136904835670118),(726,15235047526),(727,783714856452989024),(730,35666890738840109945397256),(735,1062975421309206692),(736,563009333827641380),(737,16980074677),(738,1878069770868596777),(740,1139538814198841509),(747,1044961021390069924),(748,3726481016212118749192),(749,32040076413534073833144348),(750,47283362398233),(751,16980418765),(753,13208400238163494576175),(754,1612353544697692167),(755,136904835407974),(756,125358956970084),(757,128108473950310),(758,136904835899494),(759,140203772993638),(760,125907571605606),(761,1062975417483550822),(762,115460667629670),(763,128456928654684946174648368),(764,1121526064956604518),(765,262470491963644309505084358662),(766,19345137664821423367127046),(769,391847255998701593),(770,9408708775686396313757),(771,9187550514281664790630),(772,4612235510913140367401),(776,124826092412250233525387314),(780,15495746963707577983021),(785,837738257415938096),(787,15053106174029839482925),(793,11068393247788337758237),(794,1711436584656314445),(797,12987070831176159076381),(803,1062977070777794662),(804,8744783623815702028421),(808,563003284097818653),(810,1648378493627318318),(811,1144041863869153382),(812,106114751733918),(813,17047609518),(815,32039744327097051387052036),(818,32039854976034099578814468),(824,16980574396),(825,21475369007),(830,2150123604822501389363800002658310),(831,7707625163716342494809781101002758),(832,302093036513265115335368261654),(856,1139531665762648237),(861,1891547580375212057),(862,68726255165481),(863,2028404381750012634529708617285636),(864,139102919360660),(865,14499438098204019703812),(866,8701393906630612214259998047576086),(867,14647012050793696116740),(868,6490633545776634918179284158119942),(869,188180789725234124029280960516),(870,15089733908562725355524),(871,51176616607988650182734148460234194948),(872,2398342471100536193044),(873,3579060192606238744596),(874,3481897),(875,119697676230361338300080194),(876,3547417),(877,15237708729900702588978),(878,17047134377),(879,309517654397503338270586961926),(880,3219725),(881,126033542186047456325828627),(882,7707625161601091249870353375412230),(883,127242468005662085500534803),(884,262473817026188621641226010630),(885,119697676230361337964535874),(886,15369715909),(887,8707894628272793878661),(888,1022575348745992497062811754541),(889,15385134061506068627506),(890,1711436584387452957),(891,15938536383717355175986),(892,163418362088262686699541282820),(893,6247232241761881723086555094056966),(894,3252501),(897,3449113),(899,169328347652115),(900,208915598884965),(901,980545228758551464768329465862),(902,158471136067117589551607054342),(903,3416349),(904,1387137825039917061),(905,3547421),(906,3481929),(907,463918595274227737),(908,119988322805682997972582406),(909,3481969),(910,123324453689205225219964973),(911,3219749),(912,3252517),(913,846777897163456645),(915,3252519),(918,3449129),(919,3578997150460208816153),(921,3547433),(922,3186987),(923,3219755),(924,391842306787057684),(926,3416365),(928,3481901),(929,3547437),(930,3514697),(931,14610114065644726231046),(932,119860458881048),(934,2398315446753187594260),(935,8449590678241492107427),(938,3547445),(939,136904567169193),(941,3449143),(944,1139536613497536645),(945,3383611),(946,3416379),(948,99517749018773),(949,37783433354953237272592409),(950,900808995714924616),(956,3547457),(957,8117414164280642871429),(959,139650124718204),(961,12482781247),(962,3252551),(966,3449161),(967,3514711),(968,309054435489309510021877967085213273018297121681571846),(970,15089873537195483340806),(971,1031423831544315944),(972,6490633545776634918179284158095366),(973,10920688689159931633669),(974,756693807639068712),(975,29015916919841163728584713),(976,202864257736736),(978,262470491963644302907209203716),(979,1026909785281298532),(980,170978420703280),(981,4612217496515839189062),(982,13023932792477858709526),(983,1783485382601162818),(984,729668911339962396),(986,106114550341785),(988,990880988396667012),(989,10330361344806667599889),(990,963859390498111574),(991,9334921798841265365145),(996,3514721),(997,810737003167514676),(998,940872212884415595289923567662),(999,864780198695960640),(1001,17114341479),(1002,3449189),(1003,4612235516962333802532),(1006,35667370448773167937355846),(1007,9335083937775377088659),(1008,3449191),(1009,136350314676356),(1011,729666712316706840),(1012,1134996176338190460),(1013,1333090231464960005),(1014,9335083945471086141587),(1016,10957802869084200968217),(1021,108312969625746),(1022,12986944724889034293279),(1025,37783433399989785114329138),(1026,29319144665567884027920409),(1027,56629211389993),(1028,170428463489046),(1029,8412471988114417819676),(1030,120959433859220),(1031,55616491372029392790372488),(1032,869295895300251795),(1033,1657393387718156329),(1035,16979959965),(1036,37782658519626953905217568),(1041,11585104749883287748634),(1043,140200685985894),(1045,1121526064956645539),(1046,1031433177661751398),(1047,136901345747046),(1049,842268249416818790),(1051,136900540309606),(1052,175926222757905),(1053,1441205211434975257),(1055,70126146975193350909665413),(1056,130306222432404),(1057,29319144665570633075466265),(1058,85837127659278206108901395),(1060,1031432078418583654),(1061,963864886244073516),(1062,2150123604822501335320604474130436),(1063,12101501001654193037329),(1064,616563357651603215788301664320),(1065,7121298999747731169449),(1066,14647012061241271173124),(1068,29319845655365578500866073),(1069,16644644950),(1070,963875881360351296),(1072,125908175700070),(1074,1121505170209136742),(1076,70124191570778093102628966),(1079,11543085080),(1084,2548021),(1086,250093207080289873112565391392),(1088,11807064678409768927261),(1099,34088417411092),(1101,1031432078150107238),(1102,16980353052),(1104,169329421623301),(1106,1441205211434917913),(1112,6789217063020538429468),(1114,563000536325267497),(1115,76773726350062515630915730),(1117,391848905668821017),(1118,1441205211434917917),(1119,1873550777474687008),(1120,68916889231294379242709088),(1122,1062975421309026341),(1130,170427859386390),(1132,9371792767341615661188),(1135,9372067485269080154145),(1137,1139536611417333862),(1144,1657384043010138129),(1146,10920927377740957687813),(1147,119860459110452),(1149,46524947409624087877944253865619685380),(1155,9187509981886226432102),(1156,64683287197444554772152345),(1157,22972247214591635689095172),(1158,208915598630941),(1159,84628386370166254490329113),(1160,4612172462718655569965),(1161,6936804533563641004060),(1163,1523770),(1164,1878170376182603821),(1168,208915598762029),(1170,112712089878677),(1171,119860459208768),(1173,1139514621720789050),(1175,140199074471961),(1180,169878908936224),(1181,1661881593176129561),(1182,9408276366892263088153),(1183,14832074780),(1184,1062977070777532518),(1185,9335174003719268614292),(1187,11585951426612830773289),(1188,139103523274797),(1190,10920927381589718278152),(1192,176480005865580),(1194,13577258555143807836205),(1195,1139536613497806981),(1199,16980353120),(1203,8781668110262699606118),(1204,6973684497164993396764),(1205,1878069770600275997),(1206,1116998823077912616),(1207,774712049002709017),(1208,16644784332),(1209,11419297432633490541727322295361174403494271238150),(1210,463926290513543213),(1211,64683877493254913679237145),(1212,11543511084),(1220,1657456061022019632),(1224,1139536063003795501),(1228,84628238598039886771691528),(1229,614076597166954545914878099608),(1234,175926223028269),(1235,12986944727088997072925),(1236,1585320400316006429),(1238,12618969115633971109919),(1239,196819494387759),(1240,12618104419007622332441),(1242,70126147164356630692560998),(1243,3416373),(1245,208915598770235),(1246,3449141),(1247,139104060186805),(1248,127558718480565),(1250,9335119974268909715500),(1251,20669964308),(1252,1657464857853296688),(1253,169328750534692),(1254,3481957),(1256,554002134572900388),(1257,208915598762085),(1259,2398292924906760044552),(1260,1026915284316102803),(1261,3383607),(1262,2629943),(1263,3383655),(1264,136904768397481),(1265,124259512311955),(1267,3416445),(1268,3121473),(1269,37783433305410892592562201),(1270,4612235516959917588512),(1271,136900741087276),(1272,169328750534676),(1275,1387164214124494889),(1278,1387137825644060713),(1279,1396180759630626838),(1280,846776247694688413),(1282,15237560108916392214578),(1284,2531609),(1285,11363649242107258019859),(1287,15168397490),(1289,139104060145821),(1290,1441187617638162457),(1291,15168061587),(1292,9187347846801680384164),(1293,103366442524819),(1295,1139510223138218132),(1296,2892097),(1297,4612172457769041264672),(1299,2089023),(1300,16980082845),(1301,125908175700131),(1302,127558718480548),(1303,138554371711148),(1307,16980082837),(1310,101716973527080),(1311,139102986444981),(1314,1391648022005620768),(1315,7121258459103539544200),(1316,846777897163366547),(1319,139103590424749),(1321,17114341563),(1322,1031427681110368419),(1324,13577938670708035428397),(1325,4706083584322330994628697533776004),(1326,3416421),(1328,37783433354926297895436300),(1329,99517815881786),(1331,170428463489062),(1333,169328347742228),(1334,1044961022799585444),(1335,12986944727638283100185),(1336,208915598639163),(1338,1062975421308838021),(1340,16980336794),(1342,4612140932571649671200),(1347,16980123805),(1348,4612122918173140164633),(1349,139102986395805),(1350,16980074653),(1352,3210026235240055545881),(1354,8449437547608159887508),(1355,136902688022697),(1356,855786745685557292),(1357,1414197357566189594),(1360,855787295844180131),(1362,1117018063993380901),(1364,4612172462717044957220),(1365,1657384043010195473),(1366,1657384043010334737),(1370,1044961022799323269),(1371,15168364722),(1374,1139547061073256666),(1375,563009331411771440),(1376,139652338229271),(1377,68723839295533),(1379,9150332714179885711432),(1380,1477234008990990344),(1385,3514649),(1388,10330505466592283009044),(1389,84628386370159656615223316),(1392,1603338098971156525),(1394,14508622630536774728990728),(1396,22065294469363942759276564),(1398,1585320401322975264),(1399,2695489),(1400,29319144656570032031342617),(1401,8449455562006669402260),(1407,846777897163571357),(1409,8449478081654275063981),(1411,1603350193599430724),(1413,13208332683068834390054),(1414,11437512777946292723731),(1415,1396163717401821209),(1416,563009333223882800),(1417,563017030879019056),(1418,1387164214124421140),(1419,614072969946706283666240372884),(1420,20669964324),(1424,119861130395734),(1426,3023145),(1427,1387137825643929625),(1429,1955580069388444925960),(1432,3210026229191667818504),(1433,10920927384338698674184),(1434,842272647731773588),(1435,292768064196624416),(1437,7121289988698977632404),(1438,1711436584387567645),(1442,26296424198080899766730760),(1443,9334921800491069710505),(1446,1261055726097432584),(1448,12618104424505784590406),(1449,66497856896837421186056339),(1451,10920927384338228887560),(1453,1657384043010400304),(1457,169334790332466),(1458,169328347815977),(1459,1026913077574344741),(1460,119860459159732),(1461,11438129874453697806377),(1463,7121289990348245041297),(1464,9408708775136103604384),(1465,436896997308899359),(1468,32644576126734451198951449),(1472,202326180470864),(1473,17113669695),(1475,140203706032315),(1476,124258908168355),(1478,71636418769958504596865160),(1481,8449410519962276364451),(1483,463918595274252313),(1484,1657384041869320233),(1487,869298635421351964),(1490,12101501001654193168409),(1491,574464631308560197744541761668),(1493,1441187619047579689),(1494,815246651317002387),(1495,2150098839976533167854894152990724),(1496,2251510887994791519974630409420804),(1497,262472608100405034160608231430),(1499,121508115750964),(1500,846777897163530403),(1501,9371761236095836373138),(1502,175926223028265),(1505,1603406818917769252),(1506,9335119980317432512564),(1507,90673421170501635002310673),(1510,10920801280799883427865),(1511,11806353092075116109849),(1513,15237506057473788264470),(1515,13208400238163696074790),(1522,3023201),(1528,32644723813294625893433412),(1529,2398315445104255696916),(1530,6789217065776431997081),(1532,1391638675888308232),(1534,2398315447853504561184),(1535,1117002661502328841),(1536,13135027634266732011556),(1537,195720251220004),(1538,1860053724232704050),(1542,1441187618846269481),(1543,1441187618846138393),(1548,175926223003689),(1550,614076294861681134167680811156),(1551,1139514621720789020),(1552,153933775577095),(1553,1441205211435089949),(1554,7084364974254520827968),(1555,1603340847750127651),(1556,105564659392553),(1558,1441205211435089945),(1559,1116992224263086229),(1560,1396180759630569497),(1562,10920927381589449711621),(1566,1333091881000968227),(1567,8052849493102017217186781439606790),(1570,1261061224058265608),(1573,1441187617638129681),(1574,1396172513494917161),(1575,7971749565248537874576325514248198),(1576,75262569062026832405233688),(1578,1603350193733672996),(1581,1603340848153272388),(1582,96725650673923516201844767),(1583,139103053545536),(1585,124259512262803),(1587,3121481),(1588,136351590015108),(1590,8449455563656137965612),(1593,563017028999684137),(1594,13134644785966536302633),(1595,169882935853115),(1596,4612235516959112183844),(1598,563017031013466192),(1599,563017030543646756),(1600,2892057),(1605,842272647731773593),(1607,56631627194409),(1608,2150175607069896720337866078683142),(1609,7121204404911619604625),(1610,10330361346456203501573),(1611,117659757953175),(1613,3023169),(1615,32644576126743798457171993),(1617,175928370536479),(1618,14056968488198980911154),(1626,10920801290145732263961),(1627,1139536064815923381),(1629,22064667280065436634521622),(1630,136904567095465),(1631,136904567070889),(1632,3984857048028190998536),(1633,10330613578271906013204),(1634,26295907648716638745993224),(1637,15975209156996300570649),(1638,13171304057792448725017),(1639,169331569106989),(1644,75264044828565527350116380),(1646,35665156524189462820978696),(1647,1657456061760274480),(1649,1049464070926041191),(1652,16980222140),(1653,139103523274924),(1655,16980336828),(1656,169331569106985),(1657,1657385142790258733),(1662,108203214782563297027350601),(1664,10920711208807604494344),(1665,1585320401457192992),(1666,1589788262325731336),(1668,1044961022799306915),(1669,292183169190877664491053121606),(1670,12101528030949210136584),(1671,176479871082532),(1672,563017030409257008),(1674,574464631308560197744541761685),(1675,25502392427),(1676,16980476123),(1677,990912328639144093),(1678,4612172460518826811417),(1679,4612140932570844381229),(1680,114861087508179586625798212),(1682,1031427131153162388),(1683,13135468948546837192740),(1685,1338740556712291516172859351285764),(1686,119997251088368065889640454),(1688,4612172460518357205021),(1690,1441205211434917905),(1691,1603350193599184932),(1693,1139513522411446420),(1697,208915598680155),(1700,208922041360492),(1701,1711436585126076507),(1702,4612172460518357049369),(1707,66497819940297229112336524),(1708,1441205211435065373),(1712,1139532216390811700),(1713,1441187617906696224),(1715,15237506057473788289046),(1716,1540298698364862489),(1718,9187293798107452743828),(1720,202864257908784),(1721,9297974255401676275756),(1727,10330613552982870114321),(1728,8449455562006669320340),(1729,37783433323401100503883788),(1730,1031445272960598149),(1732,154484940767252),(1733,29319144589002841736323097),(1735,846779546632364180),(1736,15385147560757058314260),(1739,176478394687529),(1740,3726535069304258691113),(1743,99517413482653),(1744,810740296265924657),(1745,76473302829213116002795564),(1746,4058644019924580040736),(1748,138555109965933),(1754,208915598516253),(1756,208915598680141),(1760,12101528036447238037572),(1761,12101951378111416950857),(1762,139102986395821),(1763,139104060137645),(1764,139102986395829),(1765,139104060186811),(1767,138555176222806),(1768,136354273919004),(1769,1967574486820059665611604044750868),(1771,10470236188),(1774,136902083534912),(1775,1932057985513848840),(1778,16980574429),(1779,139654956810397),(1783,1441205211434950681),(1786,1387164214527172649),(1787,32945885226412326380421124),(1788,11843372710152917991446),(1789,13134644787066249257001),(1791,136350314733717),(1796,139103590375597),(1797,130307430383661),(1799,1603336998922854436),(1800,1661854653530554376),(1802,1117018613817319570),(1803,292768064196550681),(1804,626464459966754170073913720978),(1805,124258908332179),(1808,1116996073828982937),(1809,9150413822408183152772),(1814,1139532212296941592),(1816,11068816619138860818468),(1817,9335174023511484506281),(1818,855787295844245674),(1819,9187325324954447282220),(1821,1523763),(1822,1116992225001382034),(1824,1117023015085490220),(1826,66498963701488990584733843),(1827,10920801280799883444249),(1828,5030582332148796657468059751227538),(1829,195720318328899),(1831,10847144907794861588519),(1833,75264081780615867719270552),(1834,136351589875861),(1838,842272647731814548),(1839,1441256888481456169),(1840,815240603197677592),(1845,846777897163456669),(1848,102816686710941),(1849,3726535061606871859208),(1853,279252315901468694),(1862,229256563998821),(1864,16980082784),(1865,614076294861681139665842929812),(1868,454899300653506605),(1872,14631403698),(1876,102262970523693),(1877,563005483121074224),(1881,15385147566807594008612),(1883,292768064196575254),(1886,10994736881380318601255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1184223815f0ba5 0x2742698ac90906 0x276c36a871505ce 0x16c48786ff0e0a) (w 0x3d44bc88d311ae 0x14cc456812710de 0x49e472856f111a 0xe4c04a87d311d1)) (q (w 0x1d5c4728127119a 0x1b4c4bc412791ca 0x23944f7886f01ea 0xb9c543888c85cf) (w 0xf840938cea85cf 0x2392093c2e7119a 0x30a423a42e78a66 0x23a44bc82e711ae))) (q (q (w 0x2344437896f115a 0x14cc46b4127824e 0x22b449e82e791ca 0x25e4437896f11d2) (w 0x111c137803c88eb 0xa2c24188e1042e 0x1ccc3c68b33179a 0x134c47288010ff2)) (q (w 0x15be437805b12f2 0x118c323c5ed0c8d 0x120c223851f11ba 0x16c4bc84d31592) (w 0x17e2369c8e510de 0x2f34145821704de 0x238436987930e66 0x15bc5ad861b0c52)))) (q (q (q (w 0x25e409388e711ca 0x11ba2b7c86f00b6 0x118c6b38b510252 0x234c41889ef04ca) (w 0x15bc09e897910de 0xf140af47a391ca 0x17b404e85f911af 0x197436987890f46)) (q (w 0x239430d862f0c3e 0x15bc140812711ce 0x23741a081c28adf 0x17b404e851f078a) (w 0x70e472813d10de 0x21bc472851f12ed 0x118c48341c38386 0x245c230851f11ba))) (q (q (w 0x279c38a89bb1592 0x15bc0e187590eba 0xa044bc812711ce 0x70e472886f00b6) (w 0x9fc6018d4b0dd1 0x29744f38a0b184e 0x22213fc629136e 0x130627180ef0982)) (q (w 0x49c47386bd11c1 0x70e46681c3119a 0x31b4104807b04bd 0x46c57f8e6b085a) (w 0x71c474888d173e 0x25e44378aed036a 0x70c1c9835d0502 0x15be23a88d111ca))))) (q (q (q (q (w 0x39ac10487fb1019 0x2e7c08d881115fe 0x15bc2a9855f111a 0xd7409388e712f2) (w 0x70c23a88d10726 0xc4c3e6456f91ca 0x23843148b5b0cc2 0x1e3438d8d0d012a)) (q (w 0x1f143e388dd13ce 0x234c2b7851f0f86 0x25e4269812711ce 0x70c1c9886f00b6) (w 0x70e23a88d111ca 0x23440e187571159 0x1a022b7c8e508ea 0x45c34c865f024a))) (q (q (w 0x170442a88cf0446 0x22345cf84bf080e 0x234c41882310f56 0x112c42587dd0c9e) (w 0x23742318bf10892 0x1674269839d0a3e 0x22b423a88d101fa 0x239c31488e50386)) (q (w 0x23844378979024e 0x353444644078ade 0x23a4203850d0c0a 0xe742b788e10c52) (w 0x21bc47281c3115a 0x234409388e712f2 0x17da093c2e708ea 0x3bc27141c38bda)))) (q (q (q (w 0x20145358289064e 0x1d54388873300b6 0x37da173cba50f26 0x349c1a283471142) (w 0x1b3a1a2c35f0976 0x1d8c41143479896 0x14ac68b84be880f 0x89a23acdb5121a)) (q (w 0xd34586408f811e 0x1a5434b84be869b 0x4860908c928977 0x16dc62d859d0ca9) (w 0x1436393848e897f 0x1bea1a2ca5d0689 0x2bc41c867307fa 0xe1a2b7c7550ef2))) (q (q (w 0x32440dd45f787fa 0x184630986108377 0x29ba246cc950919 0xcc400246138abe) (w 0xcc62768540800b 0x14143f68015065d 0xcbe2be87610d82 0x1ee2198c3310a09)) (q (w 0x17340b38a0106a6 0x255c19780850dda 0x284c2be857f0236 0xcbe13388d4810b) (w 0x24a4236812b084e 0x179c2dc859b0a3e 0x1d4445989db139a 0x25d418680df0e96)))))) (q (q (q (q (q (w 0xd0c23882330c5a 0x32f4459457f90ea 0x25449484631086 0x15fc49680770a3e) (w 0xcb4498887511da 0xf9c1f683db120a 0x14b41f38930865b 0xcb60938a29065a)) (q (w 0x248a05dc0bb002d 0x24c22bfc533150e 0xcb6196857f150e 0x2aaa2bfc5331245) (w 0x100453343218642 0x16be0ee85ae8b9b 0x7560e081d50989 0x15162cb85450b29))) (q (q (w 0x17ea30fc3d51d21 0x15dc28a84e50252 0x152c2bb451588c6 0x139613284e5140a) (w 0x49a2a5c89d0d5d 0x18b4356857787ca 0x1f4c455465d8c36 0x179c32b468181fa)) (q (w 0x1b4e21f85d28caf 0x2ef23b0c5791019 0x1e8e354878993d2 0xefa3e3c1cd1445) (w 0x157c3e347cd881e 0x18b46e381268f8f 0x35c45ad47dd8c36 0x13aa3f6c6ab0c36)))) (q (q (q (w 0xf2c09340d781ae 0x13ce3d084f28797 0x201645781d31b42 0x19341338e11051d) (w 0x2742f6833b084e 0x14cc40288f2851f 0x2016476892f0a5a 0x204604e85ed0675)) (q (w 0x391c39489db16d5 0x2e1c475834904de 0x1fc41454729900a 0x121c408826708c2) (w 0xa2e4c4805b0e52 0xfcc2048c4d11d5 0x1fd44ed88050d72 0x1f401e44878516))) (q (q (w 0x1184223848700fb 0x1fe43c68ba50906 0x16c14084d30516 0x245c0b08b708517) (w 0x171434c8553024e 0x223c0bf87090d52 0x1ffc3e486290c26 0x279c26988fd104e)) (q (w 0x586402828b0fee 0x1abc1f2894d024d 0x15ac6b0448780b6 0x1ccc0b08901090e) (w 0xa2c47e88051002 0x121e32e89c882c3 0x240232ec62916b5 0x134c243c65d090e))))) (q (q (q (q (w 0xa2e14588fd100a 0x3434394c51f11f1 0xa2c3fc81610f1a 0x14520b0c4d300b6) (w 0xbcc224828b9922 0x15c23c83350bc2 0x3434231868b1616 0x277c3c6851f11f2)) (q (w 0x20d43fa87f904ca 0x3f42ce84d311de 0x121c402875711fa 0x584457875711fa) (w 0x201202bc80509a6 0x178c14541618fa6 0xa2e3458463066a 0x4ac139827500a5))) (q (q (w 0x1d14427868b0e2e 0x1eb4681405388c6 0x1fc5c6864488f3 0x5c4206806b0602) (w 0x5fc217877b16e2 0x121e54383e3176e 0x18a43098be50cc1 0x24041f280988a2b)) (q (w 0x17bc243888f0a2a 0xc6c09386b50c9a 0x16c40b080fd115e 0x201426984710272) (w 0x1f204cc0570616 0x118c394407d8eae 0x1184241844700fa 0x157c3e288590f1a)))) (q (q (q (w 0x16c26981c70c26 0xc6c0938a4f1202 0x201402b8757115e 0x1ca203ec09911fa) (w 0x1ea0b0c8af172e 0x137c064806b005a 0x1034180807f0c82 0x5fc2178b7102e2)) (q (w 0x11c409c81610bde 0x22bc18d8b9f024e 0xc2c04c88fd0eae 0x201403e888f00ae) (w 0x14cc479402d8d6a 0x184a016c52d005a 0x21c202bc1c71a0a 0xb6481802d0a6e))) (q (q (w 0x6642ca406b91fe 0x168c30c407b8b0a 0x14045dd837c80fb 0x125c04cca1b1772) (w 0x2620b0c39307ba 0xe4c1ee80c30d72 0xdbc2b9852c8133 0x2ee41be82550542)) (q (w 0x14041c983dd1436 0x39ac3028bba8187 0x2ee450d80990186 0x2660b0839307ba) (w 0x286c3f3800d0f9d 0xc9422740c38a6e 0x5c629b887482c3 0x1da415a82fb02dd))))))) (q (q (q (q (q (q (w 0xd441e88b35003a 0xad602f886c82ff 0x1e8a17dc3f515e1 0xc061fa880709b6) (w 0x1a920b0c1d302c1 0x10be34c83f50f12 0x21ec32e8eb30fed 0x121e19286290a66)) (q (w 0x95c0bf8301006d 0x154c26988b5024e 0xc06443853310f6 0x8a448b817f024d) (w 0x220c243842f042e 0x5fe44385530602 0x2dcc3d5844912e5 0x1674269846317e2))) (q (q (w 0x14cc441862910f6 0x147c65f868d10fe 0x154c0bf886d105e 0x5fe43b8825110e) (w 0x23ea126c24d024d 0x2d6c29643019afe 0x194c331442f8ff2 0x18a461383070626)) (q (w 0x125e13788f50b16 0x33a435686490f79 0x250c1be835306aa 0x136e1c983e10b62) (w 0x136c28ac3e1146d 0x146407a8d8889b7 0x1a5c15486c88ae7 0x272a154c9210e3a)))) (q (q (q (w 0x38541be458b98ee 0x2c00984408b2b 0x91409345e1802a 0x178e0e98b30848b) (w 0x31a2302c671133d 0x18c463c461984b6 0x1dec27d87e28c8b 0x363a324c0090656)) (q (w 0xd6a364c9170932 0xba4330471d81ba 0x2ac1bb42e98cd6 0x974435472986ea) (w 0xeba3c4c31f1bde 0x276c3b18a6705d6 0xe943f643af87fe 0x1bb23dec127063e))) (q (q (w 0x1ef431f8e331a32 0xe84299852d10f6 0x18040b883f50d26 0x1ef67168a8a8743) (w 0x18ea227c44f10f5 0x14cc22747d39442 0x157c43a81cd064a 0x114c31d887a889f)) (q (w 0x1bd430d8127033e 0x1ddc4f387c90d52 0x157c0e684230ee2 0x67c6e184d68fdb) (w 0x21fc3e2861b0f1a 0x134c28f85970166 0xc7c093855f039a 0x21d4227886d0fda))))) (q (q (q (q (w 0x113e299887a8167 0x206c0e440b38166 0x96c26384568fdb 0x95e12b812684b7) (w 0x115e30d86310baa 0x22123f8c69b1099 0xc5424748058a5a 0x1c2e11c83f90e16)) (q (w 0x33ca408c62d1731 0x293c09348278636 0xfae1f581269063 0x22020f1c4cf03c5) (w 0xfc241ac8010ef2 0x33a43a443e587ca 0x15ac51f43f187c2 0xd4c6c043f187e2))) (q (q (w 0x11d64f384749073 0x227a3a7c74f024d 0xeda421c86b0256 0x2eb43dc484b909a) (w 0x213e3bd811b1b3e 0x49a04fc09f024d 0x68c09d42d985b2 0xbcc17a8a668277)) (q (w 0x1600287be8347 0x49a159c2b3024d 0x6942474305860a 0x1ecc28941a58802) (w 0x55c07684e701b2 0x12c400b40d9869e 0xce402540178176 0xf241ca82bd10a6)))) (q (q (q (w 0x15602a83188097 0x49a05dc3dd024d 0xf5c09342bd87d2 0xd3e1f181268633) (w 0x49a19bc337024d 0x96409342498492 0x95612a812684b3 0x49a121c243024d)) (q (w 0xf6409343d187a2 0xf6631f812687af 0xaea16dc2db024d 0xafc13142bb857e) (w 0xf76321812684c7 0x49a1f1c641024d 0xafc15c40838106 0x97e15f825e8573))) (q (q (w 0x49a199c333024d 0x20409343e987de 0xb4616881268103 0x49a169c2d3024d) (w 0xafc32542d785ae 0x21e15f808687df 0x296a03fc07f024d 0x291c09344b1857e)) (q (w 0x18fe50f81268a27 0x49a320cb35024d 0xb3409344438886 0x190e15f8c28859b) (w 0x49a325cc8b024d 0x124c09347b39606 0x2b605681268927 0x49a3dfcd57024d)))))) (q (q (q (q (q (w 0xafc0b54855968e 0x2166550812682d7 0x49a437cd9f024d 0x3494093487195e6) (w 0x2600481269103 0x49a40bc817024d 0x138409345d78bae 0x22365fa812689c3)) (q (w 0x49a447c8e3024d 0x3924093489d9c7a 0x22b670481269143 0x49a079c0f3024d) (w 0x1e409342e185c2 0x87610e812680f3 0x73a466ce93024d 0x13d409341cf857e))) (q (q (w 0x9c6138812689eb 0x40a16ec2dd024d 0xafc4ec4103857e 0x67e0cf8126919f) (w 0x49a468c2bf145d 0x266c093477b8ef6 0x236e6e2812691a7 0x49a419c833024d)) (q (w 0x2ee4093486990d2 0x13f627e812691bb 0x49a424c849024d 0x151c09344d789ae) (w 0x5be0b781268a8f 0x49a0bdc17b024d 0x10d4093401d803a 0x4460888126886b)))) (q (q (q (w 0x49a470cb17024d 0x3c09340c7818e 0x238e7228126801f 0x49a472ca75024d) (w 0x5a409348e79226 0x1ac6358812682d3 0x49a07fc0ff024d 0x397409348df91be)) (q (w 0xbfe15f82fe91d3 0xcb2042c2bf0109 0xafc1a5432d857e 0x26604c8126857f) (w 0x49a1a5c649024d 0x213c09343e587ca 0x192612187fa824f 0x3a42051c0a311c5))) (q (q (w 0x125c1c4484f87d6 0x238e12a80c0892f 0x279c58787091105 0x2ef43b7877113b6) (w 0x23be1a483f511d7 0x25a445183251d55 0x14244c148f3857a 0x5841d24509910e)) (q (w 0x1ab42b585531b46 0x14241f586af19d2 0xe96296851f0a66 0x4ca47ac5371192) (w 0x14dc1f580f3074a 0x221c49788f481e7 0x13ca079c53701e6 0xad42998963064a))))) (q (q (q (q (w 0x221c0e98917060a 0xf442c3852d0a6e 0x3ce079891706a2 0xdec48b85ed11e5) (w 0x11b412a801d04fa 0x1a1c27680c10ed2 0x3cc34f805d0d06 0x1a1402343a5925e)) (q (w 0x1174479837b06fa 0x95400e8505122e 0x14cc28f846d023a 0xbec45d895889e7) (w 0x197217dc52d03a6 0x226445187a1064a 0x245c03c80330f7e 0x424282844705f6))) (q (q (w 0xe9428f84f3001a 0x1a7c0e9805d125e 0xbee299852d01e6 0x1da4435813509f5) (w 0xf4400e84850a6e 0x23ac436413586a2 0xb841a483f510e2 0x1a64435887f057a)) (q (w 0x4d448b80f30a6e 0x21b209ac51f05f6 0x14dc43582e109e6 0x4d434383550f72) (w 0x454730413585f6 0x35b209ac2fb026a 0xf440bd42e1822a 0x147c44f42fb86a6)))) (q (q (q (w 0xbec48b88bb074b 0x21bc170886b03a6 0x14b409a83530486 0xf450786ec826b) (w 0x13ce328852c85c3 0x21b227dc13501e6 0x1f9a243c883090e 0x1de403147a1801a)) (q (w 0x5844ae40638fb6 0x121c03185bb0f73 0x166c15a8217088e 0x1a2429982710a0a) (w 0x14dc06084850ed2 0xc1400e807905f6 0x157c27d891706a2 0x18e079852d026a))) (q (q (w 0x1ee403cc32514f9 0x1740e985330aa6 0x14b4031853702fe 0x17a2079c0f30d3e) (w 0x4d6451856d0af6 0x3cc12b84ff0079 0x2424435406380c6 0x108403140f39132)) (q (w 0x5fe060868880c7 0xbee009800b0f41 0xc1627a88e306f5 0xf4400e816f0181) (w 0x12162b5800a82df 0x11fe03183eb08fd 0x22ec48b835102f5 0x14cc4b28b9711be)))))))) (q (q (q (q (q (q (q (w 0x14dc44486dd1196 0x5ee031851f130a 0x166c191815b0b75 0x85c0af8cbb0512) (w 0x30c06582710d22 0x1b544d6817b001a 0x265c4ed826514ba 0x241c37f87010e0a)) (q (w 0x2e5c48b8149003a 0x259445d812b00b6 0x147c299898508da 0x237c20a85371112) (w 0x18c36e88cb12a6 0x13cc45540c38a5a 0x30c1e882bd122e 0x18e031847f1346))) (q (q (w 0x24d4061c0bb1431 0x24d20adc06306a6 0x286c45b417b80c6 0x56c0bd83930176) (w 0xe4c05d88d882b7 0x56c12a824302f6 0x5ee0318c5e82b7 0x2543808e8d0f4d)) (q (w 0x1e745908b971986 0x2b434c851f0eda 0x24941b787cf0f62 0x298c3f485331cc2) (w 0x18c296835306da 0x42408e80eb02b6 0x5d473040ad8236 0x237447387b31ae6)))) (q (q (q (w 0x14dc29683930186 0x14cc08d8109023a 0x5d66408ad88187 0x11440e386131166) (w 0x1f3c449892309a6 0x14cc06181711266 0x47407580630a5a 0x2bb2061c11b0212)) (q (w 0x2b4061417582ea 0x1412056c6af0a6e 0xca061c80d060a 0x6d4093819504ae) (w 0x120c3c986d90292 0x134c02d80571126 0x22cc49489230256 0x18c29681711266))) (q (q (w 0x14cc28f8e370d5e 0x15e05680c3088e 0xe4c50d864906f9 0x15e05680c300ae) (w 0x24a41be8b97008d 0x147c491825508da 0x1a141aa85330f9e 0x38dc459817109ea)) (q (w 0x1694449404780c6 0x248c3e484d30c26 0x954299858d0f9e 0x21c41bd892d042e) (w 0x5c40bd8933008e 0x15c2a980630a5a 0xfcc5a2404789ea 0x368c215812b00b6))))) (q (q (q (q (w 0x17a4168833f09b6 0x6d467481330ad6 0xfc44a1837d0a3e 0x14cc04c88310d5a) (w 0x38dc02383930926 0x140402b853702b6 0x25ac3e1404780ae 0x157c299892315da)) (q (w 0x24cc0b88893038e 0xfac05d82bd122e 0x14b4031804707a2 0x1dac0268770808f) (w 0x21aa026c325114a 0xdd202bc8870166 0x1752031c35107a2 0x205a04cc25707b2))) (q (q (w 0x5417d40ad865a 0x281430b8822802b 0x49e1a1813d0ec6 0x386a099c0f51b21) (w 0x35c1db415b8182 0x168c3078cfd140a 0x156c2aa84e90c1a 0x29c44dd848f0992)) (q (w 0x206c1fc8c0d1a6a 0x26f43b189df0ee6 0x1a641a1813d0e96 0x1db20bdc9cb01af) (w 0x1e5415442718012 0x4c609885f68553 0xb4637586350975 0x189a17dc2251b15)))) (q (q (q (w 0x2e5c4b243238992 0x2b6c4ac436d9196 0x2c543a98ad30a32 0x3b410c43f181ea) (w 0xd5408488708433 0x2394342887088ff 0x111c2664487823a 0x1336122874e8927)) (q (w 0x136e11486371d65 0x2282274c6290fad 0x42e004810b16a6 0x7fe0ff843d0d7d) (w 0x22ac497853710d5 0x3ca21ec6811126 0x10f444585330a3e 0xf4107851689e7))) (q (q (w 0xf1413e815f084e 0x10f4107c5ed013a 0xc9c26044fb89e6 0x120c5ab8b330896) (w 0x2b4c3a286d5188a 0x134c02d87530ea2 0x138c32f85b48983 0x300c19384690892)) (q (w 0x27345998ac90906 0x4f402d86d50e2a 0x9a4366878709a6 0xc9e26087111416) (w 0x138c234812b03a1 0xc9c3828c4505ce 0x16c13486cd0f0e 0x9a62608a0b0e22)))))) (q (q (q (q (q (w 0x9a42ec851f1085 0x20a4016880b0a5a 0x16c27d88a3112a 0x21ac27985331132) (w 0x14b2173c43d1116 0x2f3439687f912aa 0xe4c18d82291126 0x14cc44c82e7008e)) (q (w 0x222c27d88a310d6 0x8a402642e7887a 0x1af4454404d8c52 0xd12193c43d1116) (w 0x275c3b8805b136e 0x8b40e98325114a 0x11a64db8918868b 0xc42260c52f05cd))) (q (q (w 0x9bc17c838b1706 0x228c29f8899041e 0x222c44a8829064e 0x22ac1cc802d087a) (w 0x1304173839f1126 0xfd43d481bc85f3 0x83c1d188ad006e 0x222c1928399005a)) (q (w 0xe7c44982f9087a 0x366401b41bd85ce 0x333c49f88da8623 0x1f745ad88010eaa) (w 0x228c29f88990622 0x130417c869f037a 0xb421e888b064a 0xb9c1cf88930732)))) (q (q (q (w 0xb9e26986de837b 0x1e9217ccdd709f5 0xc9c45143118c5e 0x176217cc69f05f2) (w 0x147c484884304d2 0x2254414805b0a5a 0x9a621e888b10d6 0x1cb43fc865d0a59)) (q (w 0xbe401680470636 0x16c4a6843d1116 0x16a444c8dd710d6 0x11c18d81bd0d26) (w 0x10f444582f9005a 0x149429780f2864f 0x1fe418d84710cba 0x8a41938c550faa))) (q (q (w 0x222c17c802d008e 0x12640a1438b887a 0x2f3c18e88931122 0x16c40bc847d10d6) (w 0x1f5440d87db0ef2 0xe2c44c822918aa 0xb402383271156 0x50e21e888b05f2)) (q (w 0x1a4c2ff852501e5 0x6f421e888b0a5e 0xe92079c1431146 0x1e34269805b1a1a) (w 0x17fc44c8b5b0ff2 0x50c45181bd0d26 0x11c18d863101e6 0x10f444582f9005a))))) (q (q (q (q (w 0x3cc6eb886a81e7 0x6f40a188a3012a 0x50e6748e0a81e7 0x224c60f82f9937e) (w 0x22ac2e1803700a2 0x20a4023853710d6 0x22a421e888b112a 0x14b404a88a301e6)) (q (w 0x202c1344037837a 0x14dc2998899087a 0xb40de80951146 0xde4558421006e) (w 0x6ea028c6850ba9 0x12d41f740f384d6 0x2742e989410377 0x39820dec2510bd6))) (q (q (w 0x454084811d001a 0x8ec00080fa84d3 0x303460783468003 0x3ee4e5822b0436) (w 0x13f411dc3531455 0x5be277816e864f 0x16dc11a82211215 0x13c40d443478b72)) (q (w 0xe961e583c08717 0x229a1e0c5770a95 0x37d448b4037806e 0x134c2d489648843) (w 0x8a434c8c7318fe 0x10f419689a2887b 0x11c20a86c90d26 0xe4c1ef8105132e)))) (q (q (q (w 0x268436e88cb006e 0x16a2082c0370236 0x206c4b287d51bf6 0x268a196c6f50462) (w 0x232c349832d0a2a 0x26841c980470dba 0x18c46a6443d820a 0x17fc4b285151346)) (q (w 0x265c1c980470d26 0x10f608289a1087a 0x18c46a6853312c9 0x17241be447d808e) (w 0x11f44d183e10d26 0x147c560447d8726 0xcb421c89651976 0x11f44cb82290d26))) (q (q (w 0xe4c08281c7087a 0x11c36e88cb0636 0x6dc15841059342 0x1cd426180ed0aae) (w 0x18543be890b0cca 0x2f1c22682f30402 0x16f414b88270586 0x18b44aa8c35094e)) (q (w 0x297439e870f0452 0x1c6c3b9872d0ee2 0x6de18d825d0eea 0x15142ae86210431) (w 0x5845ad8adb196a 0x1f24299896509a6 0x1ddc381872d0e36 0x219c12e87730eea))))))) (q (q (q (q (q (q (w 0x2684023831b12a6 0x24d40e986dd1196 0xfb40424161820a 0x80664d8b5a810b) (w 0x2144d18631179e 0x232c18d853312ca 0x1dfa042c0470dba 0xdc0428997009a)) (q (w 0x232c082893502c2 0x14b44d080470dba 0x14b44d040859342 0x21429b8888820b) (w 0x7b401b40859342 0xea446e826882c3 0x46c01b41ed919a 0xc6c11286328237))) (q (q (w 0xac60e68bf28433 0x22d2196c9b708e9 0x18c45ad443989a6 0x36e400f443d8636) (w 0x26dc4f38d2d1a2e 0x1136192883b0ee2 0x11d61a186990c89 0xb1c35484ab0bb5)) (q (w 0x1a5c34a87411036 0xd7c3228751137a 0x14e401b447d8c62 0x12d61f48de68957) (w 0xea247cca3091d 0x2401b44c18102 0x13ce40b80368987 0x1fb21a7c34f006d)))) (q (q (q (w 0x26f41fe83fb0ee6 0x6e227dc4131c2e 0x19cc6da81c907fa 0x108a0dcc7731036) (w 0x365c45e41c98e8e 0x1d5c0bb893489ff 0x5de4d080851206 0xbfc25a8413006d)) (q (w 0x2594042890302ee 0x14cc28f898506da 0x5de4d085371112 0x4ec2ad86771a15) (w 0x1b1c36787a50dae 0x1eac4e3870701ee 0x9d419a81771346 0x207c3a987d904e6))) (q (q (w 0x1c5c26a875f0fca 0x254c433846300a6 0x134c0428903027a 0x4ac082853312ca) (w 0x14dc444851f130a 0xb8c13b41779342 0x1c944cb865b045a 0x109c25786c3013a)) (q (w 0x254c433826703f6 0x195a0fdc0851206 0x1c644cb88cb013a 0x345c6dc801f022e) (w 0x7ec46a875913ce 0xd044a9886706be 0x268404289030316 0xbc403d85fa8317))))) (q (q (q (q (w 0x74468b8d431b72 0x1f2440d88d5161e 0x1d4c4de89db15a6 0x4ac26983410e96) (w 0x1c1c07b818a83f7 0x254c43381fb138e 0x62e09580851206 0x2a340e988bb1239)) (q (w 0x3d406d40ad815a 0x240c0568037038e 0x62c4d1812b010a 0x22244c2846d02ee) (w 0x14cc29b851f12ca 0xda042c9a1020a 0x124439d40ad821e 0x5640aa832281b7))) (q (q (w 0xec41d986a7054e 0x41634c87671036 0x10fa087c31f1521 0xd4c2fa41778476) (w 0x14b46a6886c8317 0x18c41ef80370a6e 0x231c02383e11192 0xb8e29988b883f7)) (q (w 0x2120fdc8c703f6 0x7ec17fc8b3056a 0x2120fdc8c70a6e 0x1ab44644323906a) (w 0x14b21b6c61b0c62 0x22e44618d1109a6 0x1e5c391879c896b 0x14060fd8a1b14aa)))) (q (q (q (w 0x140429986990969 0xbe446444b58726 0x7ec1c98501096a 0xad445942f9808e) (w 0xad629b808505f2 0x1ab217cceb3117d 0xbe446487611c16 0x14cc28288b90aa6)) (q (w 0x1a1c1a9852d0ff6 0xdb41be8377042e 0x6d428088c31436 0x7ec18583930866) (w 0x245c15a831f1166 0x82c1b942f9808e 0x4743ce83531432 0x22cc1c98a1b05f2))) (q (q (w 0x11c48b82b5063e 0x3534171420b83f6 0x21b4023836d0a5a 0xeac45881fb0a6e) (w 0x38646e442b58416 0x1e7410382b51192 0x363c7388375023a 0x82c1a881fb1436)) (q (w 0xad61c982fe8417 0x231c105c5370416 0x28e2d280a285c7 0x21217cca4513f9) (w 0x1ae404242ff8d6e 0x248c21e893286db 0x240468088c886e7 0x15a429e800a896b)))))) (q (q (q (q (q (w 0x108c33c89508017 0xa9c33e42f985f2 0x2c62280c3b10766 0x36a0aec23302ba) (w 0xec41d982af02b2 0x42c00587e281b7 0xc6400481e701fe 0x217c4a5856f006e)) (q (w 0xc640f3810a8017 0x12044de83ac8217 0x154c08580370372 0x252c00588210d52) (w 0x16c46d4834110be 0x21435e823d0d3e 0x2bc410400b9262 0xd041fa89bb032e))) (q (q (w 0x17ec05482c6815f 0x1a5c34a84a30e82 0x1d441fe83fb17fa 0xc7c68f86451552) (w 0x2c1198b191d32 0x1af402e80af122e 0x16c449880851b52 0xd0434f885f1296)) (q (w 0x17651380848017 0xb62057c5ef0109 0x42e2898333041a 0x47a0cbc56d006d) (w 0x82419580dd06e2 0x16ac1238a6c81bb 0x38545c987e2823f 0x189437841e798d2)))) (q (q (q (w 0x245c40c864a841b 0x8f62af8651039a 0x267a1b8c195006d 0xfac01b89170ca2) (w 0xde21d6c2bd07a2 0x90e1a98243022a 0x17ac04782d3107d 0x300c374408f9326)) (q (w 0x16e2169c0030b7a 0xec416985a103fa 0x5640ab87630faa 0x1c242c488151036) (w 0xd74463808f0c52 0x1a6400c885f1296 0x1f2431d8530811f 0x25840478bbd0eee))) (q (q (w 0xcfc48b83f50a6a 0xde403180370fc6 0x30bc446810106fa 0xf4431140638486) (w 0x231c5248da9064a 0x18c124889d04ae 0x2eba031c9310d3e 0xd241da83b707fe)) (q (w 0x10d46348376811f 0x90c61780630176 0x13840888c6880c7 0x22741ba410187d6) (w 0x446524811118d2 0x55c3b185230005 0x1c242c48029102a 0x1a64314833d18fe))))) (q (q (q (q (w 0x18416b803a8007 0xde43428c690baa 0xc4c988c70492 0x245c1fa8349100e) (w 0xdc05d893107a2 0x267c0318111057a 0xd744a5885f0202 0x11747114029822a)) (q (w 0xc4c98029022a 0xd2440388c70492 0xdc498891707ea 0x44415e80bb07a2) (w 0xd74080899f00c6 0x267a001c85f1296 0x19c2014c32505ee 0x11743f1406387d6))) (q (q (w 0x8f401b410188fe 0xcc22f819504aa 0x267c06381011326 0x141429a814f00c6) (w 0x45424a853109de 0xc51e83911262 0x245c3e98d588223 0x44415e83d1006e)) (q (w 0x14d44b08063133e 0x14c400183911262 0xfd430d87a280c7 0x22043f18917090e) (w 0xeb4063855308fe 0x14c40318de5133e 0x28f41c88931022a 0x1e44c941118006)))) (q (q (q (w 0x267c01b81cd0222 0x18c2a98de50ada 0xe444988a3d0a62 0x157c03c40638006) (w 0xdc0e68993147a 0x214325889d01fe 0x181400183911262 0x245c338802881ff)) (q (w 0xe444988a3d01fe 0x1a1c18240298006 0xa6014853081ff 0x21c40808e4100a1) (w 0x454063802904ae 0xeb4298402980c6 0xa400183911262 0x17143b8841a8007))) (q (q (w 0x10e44ae4029862e 0x1464ca89930a66 0x212031c24f1675 0x294c04240c7970e) (w 0x44629b89928203 0x26ec1de85550911 0x205420e841b0d4a 0xc420a7c6990ede)) (q (w 0x26ec07b821b0a92 0x272c3838d170d4a 0x26dc4f383b306c2 0x2ef43b787710ec6) (w 0x176a0acc3430d32 0xd2a0cac9bb0952 0x7f629c83190a5a 0x301211ecca50d45))))))))) (q (q (q (q (q (q (q (q (w 0x90e09e86990686 0x1f3212ac6b50109 0xab401142d38566 0x30340ea85fb0dc2) (w 0x8e21181c11a6a 0xda16bc3d3006d 0x188401142f78632 0x97411c83f90bf6)) (q (w 0x8e18f841b07ee 0x2352182c3f50709 0xfba188c0410086 0x30472a88410fbe) (w 0x96c1368e1504ae 0xd2e4688504867b 0x3761048dff01b9 0xe6c0358b65118d))) (q (q (w 0xd6405143758722 0xe16296899e8147 0x212007c259001d 0x15e435843ad85a6) (w 0x541ee8458876b 0x26a40ff85b6877b 0x940788505088e 0x271c6788b1901d6)) (q (w 0x1ddc4db8a5d0f92 0x7346ac88830ee2 0xdc439861b07b2 0x1abc1f483d70d56) (w 0x150c402882510ee 0x7fe1de856b09de 0x229465a8c350595 0xb2e62586d5064a)))) (q (q (q (w 0x8b43a889bd0ee6 0x186c042805f1bea 0xf76299895c87a7 0x1dcc381852d121e) (w 0x264c1f48037142a 0xef42b583d30d5e 0xf640ff808500be 0x7fc46d891683ff)) (q (w 0xef468c83bd0ad6 0xef61f1801483ff 0x17521e9c13903fd 0x29c21fcc68309ee) (w 0x193417f4195832a 0x22945778d0c883b 0x14b4269805b051e 0xc94299896308da))) (q (q (w 0x2312147c51f1306 0x4e40a28ae9077a 0x13bc341808500be 0xef62998962828b) (w 0x21402f828f133d 0x26541a2852c851f 0x17c4cf8863051e 0x41c138428f810a)) (q (w 0x1c0c01b8ad90232 0x1dc43b989170266 0x74c41d8bf30da2 0xc9407585330a5a) (w 0x2c2138c08500be 0x204c11282c70942 0x150c0ca40b18c62 0x2c400484cd122e))))) (q (q (q (q (w 0x206c5de84231a2e 0x1b543a0871b0ee6 0xcac4e38751137a 0x264c22684fb006e) (w 0xc94138894b10be 0x3ac042805f0d7a 0x3402784c08163 0xc6400480a30296)) (q (w 0x85c0998703006e 0x22943a687710ee6 0x17c5f980b1064a 0x13e48b81d3010a) (w 0xa340da822503f9 0x1d4402d81450daa 0x141428789c712c2 0xc9401b89930a72))) (q (q (w 0x252c42f84fb0d7a 0x21402f804f0a5a 0x16ba027c9170162 0x51618c81fd05a6) (w 0x11f465a86790355 0x25840a28631044a 0x252c40683250a1e 0x21402f852d0a72)) (q (w 0x3d401b89170162 0x18c417c4145809e 0x74c042805f062e 0x65625e80148297) (w 0xfcc6168d0f13d9 0x65430d82cd077e 0x2f4062803b042e 0x2043bd80a103ea)))) (q (q (q (w 0x4e420a84ef0182 0xdc18c800903a6 0x52c48b880d01ea 0x141402781450162) (w 0x15ec00a403b8162 0xdc01d856d0272 0x17a01dc04f01ea 0x1132027c085114a)) (q (w 0x1dcc12187031842 0x74c042805f0ede 0x2a6a027c03b009e 0x26ec25485630a92) (w 0x1edc3b1881b14e2 0x3ec264874b137a 0x1a64296894b10be 0x30346078c4b009e))) (q (q (w 0x28601d808500be 0x14b42878bff1655 0x21402f80f5038a 0x316027803b0686) (w 0x2a9430d83f90a09 0x14b44e589bb042e 0x14e43b889b713ce 0xd7406280370142)) (q (w 0xec058808500be 0xfd40ac403b809e 0x1bb42778d1b122e 0x13ec4c980370a72) (w 0x17c4a5885f0d7a 0xa3c296803b010a 0x17c35e828e809f 0x251422640a1810a)))))) (q (q (q (q (q (w 0x21402f80a110ae 0x1132050c04f051e 0x17c3978937108e 0x13c01d8447010a) (w 0xa3c01d8453051e 0x3d4158403b8142 0x17c01d83d3006e 0x272c48b404f810a)) (q (w 0x894027857d1516 0x17c6b18771136e 0x74c042803b07a6 0x2582050c52d009f) (w 0xf4c14180b18a1e 0x17c050804f0076 0x8423940c5810a 0x252c4c980c5006e))) (q (q (w 0x17c1e983170142 0xec027850b0c36 0x124c2824021810a 0x6140c487450ace) (w 0xa0c5e680370e62 0x257c112896100b6 0x29e428784ef1d22 0x842ef80150a5a)) (q (w 0xec1e98317009e 0x8609c808500be 0xee14083a3041d 0x842ef85370e91) (w 0x1ef41008788809f 0x21ec43683a110e6 0x3464299861b0a6e 0x105401d831f009e)))) (q (q (q (w 0x2da201dc0210a5a 0xec1ec88ad1a32 0x123a01dc35d0bbe 0x39c1ad404f8ce6) (w 0x2741708865034e 0x111c43f846d1b82 0x206c282851f0f1a 0xd740378a7101d6)) (q (w 0x13bc299887b122e 0x18042eb87490ada 0x94000405f849a 0xd841af86fd0e42) (w 0x843bc87550e16 0x13ac37b40018686 0x111c2cd80cb1b82 0x20ac0cf85d1043a))) (q (q (w 0x345c30d801f09ae 0x43c988211376 0x14cc43d805f0ab6 0x9342eb87490a86) (w 0x16c409e886d0c02 0x2cc02b8877104a 0x245c34c8343082a 0x17e010803b110e)) (q (w 0xd7c0bd81c30ea1 0xc941a18877104a 0x221c299887b09a6 0x1dba050c0210076) (w 0x7541578423080e 0x118c5e9814e818b 0x21fc04683f70ca6 0x334067851f018a))))) (q (q (q (q (w 0x86c2fc80d706c2 0x21ec05082170e32 0x153c24885330e76 0x345c6a1861b003e) (w 0x21dc4128db91376 0x1a641a184150166 0xc9401d8887122e 0xaba046c02100be)) (q (w 0x33c06883b7024e 0x131438c821b0e6e 0x1c2c606836106be 0x1de43aa8c5d0472) (w 0x23440a88210ec6 0x245c1a1869900be 0xec4438877104a 0x180410e405f8042))) (q (q (w 0x101405187a1001e 0x17c1d583190012 0x221c20a80b300ae 0x21ea004c0210076) (w 0x21dc412853305ce 0x221c0048631063e 0x2629680210076 0x22007c2ef1761)) (q (w 0x27744d240098a6e 0x152431780d28077 0x162c54d89bb070e 0xd0409e83f50d32) (w 0x206c3a5876313b6 0x75a02bcb19137a 0x2ff41fe80a90552 0x8418f89a5058e)))) (q (q (q (w 0x206c3a887410682 0x2c644de87730ce6 0x4dc64b80e480bf 0x2742878966811b) (w 0xe02380028143 0x2272051c2eb1c9d 0xe5c15a40a9808e 0x3161a8816e8167)) (q (w 0x214a066c11d0ddd 0x27412d40d38792 0x39627888c081af 0x4c207dc4370cc9) (w 0x1a6c10641278d1e 0x5161a483048263 0x40a0a5c3430b01 0x49406c41038042))) (q (q (w 0x49634584e481b3 0x23820a7c0471199 0x11c0f64159808e 0x5ee1a0821e82df) (w 0xc8a0c2c68f0349 0x10240424189863e 0x67e2058084832b 0x2120d2c40d0109)) (q (w 0x103c04241a78822 0x5960b28036810b 0xda0b3c167006d 0x58c01b41838306) (w 0x61e0c3803682c7 0xda0d5c57b006d 0x43401b40838106 0x41e0838036821b))))))) (q (q (q (q (q (q (w 0xda0e1c3df006d 0xfb401b41d787ce 0x7d61e6803683db 0xda0fec3db006d) (w 0x7a401b41e583ca 0x6060c0803683d3 0xda08cc119006d 0x1fc01b40818102)) (q (w 0x76e0ed803680ff 0xda0ecc1d9006d 0x77401b41eb83d6 0x8061f4803683bb) (w 0xda106c2bd006d 0x64c01b418f831e 0x6460c880368327 0x5b201bc18d006d))) (q (q (w 0x5cc043416d82e6 0x5ce0b981f2810f 0xdb20c6c64d04a9 0x2412048c2550122) (w 0x7ce10081fd061a 0xcfc1a4892b0e51 0x1d7c0fb8b0f00d6 0x20f41b6805307e6)) (q (w 0x24a42998923123e 0x14b429b88750a3e 0x7ca107c5e70d22 0x14642a541f3964e) (w 0x1d7c4db8ad303e6 0xdb41f981f70eb2 0x1dc476892d0682 0x14b4107869313c2)))) (q (q (q (w 0x14dc43a851f1252 0x37c10083ba83e7 0x4e4296851f07e2 0x5c40f988b30a66) (w 0x24a45cb887481bf 0x147c29b80951246 0x37c49680770a66 0x1de0f988b306ba)) (q (w 0x2e5c2f6809d1369 0x147c491892908da 0x5c40f988b30a66 0x10ba04ac07700d6) (w 0x190c0b88bcd0e5a 0x7cc0e788b30c5a 0x24b403b806b008e 0x5d203bc57f012a))) (q (q (w 0x1f046814095838e 0x32442fd8265037e 0x2c1c6a584490516 0x37e2ce86290cba) (w 0x202409d87ad00f5 0xc7438f817a8277 0x202409d85fd098a 0x37c4968e5311da)) (q (w 0x1ffc3a987d9066a 0x9d43af87e5103e 0x22cc26a826704e6 0x2e5c095871700a6) (w 0x14dc43a891f107a 0x217426980771266 0x24a4299892308c6 0x11e206fc52d0a3e))))) (q (q (q (q (w 0x4a609481bf0b0a 0x24cc31488511259 0x3524282413b80ee 0x16e422382171a2a) (w 0x1fdc52e89e70b6e 0x24b42cd868305d2 0x134c499882d084e 0x37c09d85e71246)) (q (w 0x14cc296851f08da 0xba20b8c53700ee 0x248c269875d0e36 0x37c09d852d0a66) (w 0x1ca46a6849882f7 0xe2403583ff067e 0x5c413388d505be 0x377409d89231266))) (q (q (w 0x1dc299852d01be 0x5c60bd853710ea 0x23b446a82f11011 0x5c60bd8171072e) (w 0x197430d86471259 0x134c03b893305d2 0x37c29685331246 0x24b410b803c82f7)) (q (w 0x16c06f8b33051a 0x14dc43a85331246 0x27041a58646839f 0x24b20f9c0470bda) (w 0x46c02381f3129a 0x1f240e7861300d6 0x5ec40087ff0e66 0x16c1898483088e)))) (q (q (q (w 0x14dc43a81711166 0x248c26980771266 0x5c606f852d0a66 0x1dc499862905d1) (w 0x14b4299892309a6 0x214418988b282f7 0x1dc49982e90cd2 0x1934296892309a6)) (q (w 0x14cc236809d0676 0x5ec49685ed0a3e 0x5c43c687f901be 0x2cc6128a9482e3) (w 0x184c03581071166 0x1ffc4ed87c911aa 0x2ad433087cf0fea 0x21d414088650276))) (q (q (w 0x134c03b89330a6e 0xcec326852d1246 0x17b404e842704ce 0x147c299846d01be) (w 0x274008827c8277 0x17b428f853308da 0x2c94081417b81be 0x7cc12c88ed06e6)) (q (w 0x14b403b845d007a 0x14dc43a85331246 0x3424213410381be 0x11b406f85ed013a) (w 0xf20e7c51f0a66 0x37c22e81030156 0x2ac0bd87ce8157 0x2ae09d88b3039e)))))) (q (q (q (q (q (w 0x9c07781bf09c5 0x51c0a482890906 0x9fc380872b0f16 0x247c41e822d0806) (w 0x24b4314852d09a6 0x16c03b89330156 0x14dc43a85331246 0x40e08d86c8804f)) (q (w 0x190c1148ccb1001 0x9c035804706e6 0x14dc43a85331246 0x1dc055892d0a5a) (w 0xc7437a8102804f 0x1b2413389fe8207 0x184c326811b095e 0x276c38d87c90cc2))) (q (q (w 0x40c40a881d103e 0x12ba081c0470166 0x205432689db065e 0x4ee34c89bb18fa) (w 0x1f240e8807b0bf9 0x198440087ff0db2 0x7dc13386070c9a 0x1ff203dc4d311aa)) (q (w 0x19ac0e8870d037e 0x1d7c38d8ad30f92 0xaac09d807b0eba 0x179c6ee810311da) (w 0x24b431480271166 0x11b441e81710156 0x14dc43a851f1252 0x248c26980771266)))) (q (q (q (w 0x4ac06f852d0a66 0x147c29b892910ea 0x18c412685d0804f 0x8b429440778c36) (w 0x2ae013893080f7 0x64206fc07f06e1 0x794219410380fe 0x1124256413b8736)) (q (w 0x1d631c855d00ea 0x249a0a3c5ad1711 0x149c09b4015802a 0x67c024413782a2) (w 0x70c2194149834a 0x1f54693417182c2 0x208440d875502f7 0x5ee4de817a8323))) (q (q (w 0x9a20cfc03306e1 0x8fc1bd41bf90b2 0x6fc47441cf86a6 0x7ce24e80fa837f) (w 0x1212100c0af05fd 0x84035420f8af2 0xd641ab87ca843b 0x116c6c28cb6843f)) (q (w 0xd543d08269101a 0x8fe09c821d06a6 0x18b418f8c9f0709 0x246c4ca896307ea) (w 0x203422a8d851d52 0xd4c1aa87a104d2 0x8fc10e83510272 0x6d40e2837084b7))))) (q (q (q (q (w 0x307414085dd1176 0x1e846c284550066 0x9a440687fb0272 0x11c1aa8353082a) (w 0x2602134c21d04b6 0x194424f42718a36 0x11c134820d038a 0xd4448b821d04b6)) (q (w 0x96c023899f043a 0x177211fc21d047e 0x211c0db810f821e 0x1dd438d8955126e) (w 0x83c3d0425b9bde 0x8fc09c835306aa 0x23442ea420f843a 0x9ce544899e84d3))) (q (q (w 0x9cc0e98a89082d 0xd4448b823f0aa6 0x1e842b8820f043a 0x8fc09c835306aa) (w 0x15c43d0427f843a 0x8fc09c835306aa 0xfd434c89eb043a 0x83c13f8047133e)) (q (w 0x154c10e8351122e 0x119416a420f847e 0x1d211fc3ff0802 0xf440df4075899e) (w 0xed467785e8837f 0xa2e41089ba84ff 0x6fa147c0471325 0x2b0c48a41bf87e6)))) (q (q (q (w 0x7b44ca828f06a2 0xd543d3824f06fa 0x83c441839506a6 0x7b435642a98236) (w 0x204c5ad89950c36 0x1dd44ae871b09a6 0x264c297841b0a7e 0xfd415488c3062e)) (q (w 0x83c1a88883122a 0x14fc4ae42a9851e 0x14bc14788c30c12 0xddc0f689950d32) (w 0x245c154811b0732 0xaae4c9835d19b2 0x2b0c48a82d706ed 0xaa408d828f055f))) (q (q (w 0xdda158c2ab072a 0xac415ac99503da 0x46c15482ab072a 0xa3c15782b48557) (w 0x64a157c2a90236 0x14140728165096e 0xabc059899281cb 0x220a0c9c2810556)) (q (w 0x230c18b82ab0ed6 0x1a6414786310326 0x146c477897c855f 0x230c1558699055e) (w 0x14b44c942af8326 0x1cb465a83dc8563 0x85c1588bcf0ee6 0xabc48b82d706f6)))))))) (q (q (q (q (q (q (w 0xaac44182a90236 0x264c14781931186 0xaa60f6854a8327 0x264a0c9c193132a) (w 0xfcc20c42ab8a3e 0x18c452c864d05fe 0x108c3ba871b132a 0xabe09581c5063e)) (q (w 0x83c15783d50b0d 0x4444418a91122e 0x64e0c9828f063e 0x64e0c982ab12f9) (w 0xa3e67482bf0bd1 0x24b41f080470d5a 0xe4c50d42ab8326 0xf72157c193125a))) (q (q (w 0x52215ac6311a9a 0x47403142bd8672 0x24b422882af0f4e 0xad444140638326) (w 0x14b403181c30a6e 0x26540c9892d008e 0x10f41ee40638556 0x230c37a881d0e36)) (q (w 0xaac4ca804700c6 0x20342a98050855f 0xddc1be83530ff6 0xabc0e18a1b0236) (w 0x64c4968393008e 0x14b403188c30556 0x18e0f88b6e80a3 0x10cc0c9c3370291)))) (q (q (q (w 0x14602889928557 0xdc2040c0810f4d 0x122041c1ab0106 0x143c0cf42018402) (w 0x67e08d84ab0186 0x30f461f80ed0919 0x1a2157c7330db2 0x11642f44069817e)) (q (w 0x40448b40bf9a32 0xafe0a4836c856b 0x2fc147857704fd 0x147c074897c817f) (w 0x75c0e380f51326 0xd0c15881111106 0x23f405f83cf122a 0x44444140bf80a2))) (q (q (w 0x24b402888fd0042 0x7f44a440bf817e 0x8429b888281d3 0xdc40b2808083fb) (w 0x1e9a040c2f7031e 0x20604081070232 0x2020b2c1930859 0xe416c4081826a)) (q (w 0x60c0c087a7101a 0xeb41e18359030e 0x76c22180490566 0x65442c808103d2) (w 0x17a201cc92d069e 0xd3c0418371032e 0x1b6c0814081925a 0x1bc4f885530e96))))) (q (q (q (q (w 0x52403f808101d6 0x245434c834307e6 0x265402888fd0072 0xdb4496834f017e) (w 0xe40f482be8073 0x14447e81fd125a 0xc6c5fc40399326 0x6540fa842c8103)) (q (w 0x2de41ee410382c2 0x18c44618b670636 0x14447e88831326 0x17ea09ac0bf132a) (w 0x4a419a84d51b72 0x1f9440f82750f56 0x4ac029871708c6 0x14cc07e897d12ba))) (q (q (w 0xac44c981350a3e 0x4444418021125a 0xe409e894510ae 0x14447e80bf132a) (w 0x14ac33981c88073 0x6e419689bd0ee2 0x147c4be4053864a 0x4cc38080f51986)) (q (w 0x23f401c85371106 0xac405f899500a2 0x9ac00d40399326 0x1e7a028c28d050e) (w 0xa34331819905e6 0x1cac3fb8423052e 0x18dc2e280290ee2 0x1aba05fc3170452)))) (q (q (q (w 0x1af4035411183da 0x16f466689608253 0x143c10b8447064a 0x307406188851b52) (w 0x2ac08d820d008e 0x221a099c0390956 0x4cc03580210d7a 0x872099c0ab0072)) (q (w 0x4464af88050222 0x4ce29880ab0266 0xe209ac20d02dd 0x397c1df40bf817e) (w 0x1a641038771122e 0xb1c530800d0e7a 0xdec03688cf0062 0x18dc18b822906e2))) (q (q (w 0xb2a006c20f0072 0x26ec410881d0ef2 0xefa0c0c6370452 0x1dc4042873d1c62) (w 0x7740f584230092 0x245c16b800d036a 0x18dc18b82290302 0x83c08d84ab0072)) (q (w 0x1af40358133017e 0x4441c280390156 0xdda006c5310156 0x46c10781fb0752) (w 0x21b401088af0416 0x3600688b30a62 0x5ba05fc21d1009 0x209a099c35107a2)))))) (q (q (q (q (w 0xa43fb83f3083a 0x2afc48b81330b8a 0x14c43148325017e 0x267a099c0ab0072) (w 0x5be023816f07d6 0x187c48b8a9104e1 0x5bc2968317133e 0x2fc0998805041e)) (q (w 0x360558531001a 0x2fe023884f133d 0xb4010852f10d9 0x231c00688b30416) (w 0x2c4cf400d801a 0x5e00b83708017 0x14c405580211009 0x83408d814e8267))) (q (q (w 0x10640df8916829f 0x60609586291176 0x2604107814f038a 0x1ac02380bf110a) (w 0x2ac00680390266 0x177444241338a62 0xa0409985070a3e 0x4ce29880ab001a)) (q (w 0x392005c52d0015 0xdec127819d0182 0xb5c255811b039e 0xe2475e82c481cb) (w 0x124433c80710e76 0x279c4e986a30bf6 0x15842ac87710e7a 0x288c21183fb07fa)))) (q (q (q (w 0x6e40e2875b0832 0x2b0c18f891701ca 0x18dc107885f1296 0x2604095868f0072) (w 0x1ac2968885133e 0x4cc01c85310016 0x1772005c00d0156 0x14b4442800b0a0e)) (q (w 0x14c4055800d0502 0x1ac29881fe8017 0x245a038c69f017e 0x84035810f0c3e) (w 0xa0429888050222 0x2ac0058071001a 0x11c00188848017 0xe9c15588d28007))) (q (q (w 0xd3c0cf852d0a62 0x4da006c00b02c2 0x10b4467809700d2 0xe441be81710a76) (w 0x1a60e18161021a 0xb1a038c5311109 0x1543f58e0f0d96 0xbf461886a70636)) (q (w 0xe9c08189170d32 0x273440d80710272 0x26f44ed86d50e82 0x2c5b2874b0ea2) (w 0x217c4638233027a 0x267c01c863700d6 0x4bc00d0a5a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,71946493752998951630847978587239448582),(1,12147064856),(2,1139516821147558041),(4,136904566120501),(5,15302393952),(6,1026913080460017692),(7,274842637620885214372311384068),(9,14631403667),(10,119860459208856),(11,66498299623198789238259740),(13,2804112281281264459785),(14,102816484991020),(15,119697676230352541602906178),(16,4362510361),(17,435611277676259751311662625511887413256198),(19,16711680064),(20,4612140917728041345065),(21,30528992835895347489480709),(22,16711581748),(25,125357748953229),(27,6936696432327499284508),(28,1867876),(29,170978420703277),(30,1121522214451314790),(35,16711589932),(36,11678236816),(37,869297544567791769),(38,37782658542144952042070041),(39,14611262511589399592966),(40,732883474618589899148662898701),(41,37781367125938006959300614),(42,10920675176161690722321),(43,37781367125941306299547676),(46,63),(47,2535568615454618784219269924356102),(49,7121289990348244918368),(51,900803498022609028),(52,564558995263407854751018491932),(53,1474612),(55,563000534916046868),(56,16643784728),(58,128452095013248739093880861),(59,8560320698772056154221),(60,4612140932571649613856),(61,4612172462718655569961),(62,1891570674280390701),(63,79724055724060),(64,1391637026620866568),(65,7564011834921724510236),(66,12819325103),(67,918811848412078109),(68,30527332484802529967898632),(69,1031423831812808851),(70,124259176530071),(71,3501383071578644317318093191937761021559619588),(72,103),(73,1823983139865886726),(74,29319845655349634776899604),(75,9298185932831976063004),(76,9335083949869669720108),(77,1117020815994978407),(78,15369789542),(79,869297544768987180),(80,8781681621059299491936),(81,1324114368425951271),(83,4612172457768638652436),(84,99516876472364),(85,1572928),(86,10268876828),(87,16040452198),(88,16643784776),(89,1121498024188772392),(90,1139522868528611368),(93,106115557138476),(96,14161297540),(97,8117450201325408256044),(98,116011027570732),(99,15973490875),(102,1062975418490331269),(105,869299194237984937),(106,1787978535659577367),(107,1031434827734229094),(108,35666521727384797571129363),(109,3501383071578177821898116451357112008846884893),(110,136351455682709),(111,66497856775233633371127836),(112,119859250946199),(116,1139536062600028188),(121,31240779576294896357594730546780128734253529825286),(125,3911115109379162546180),(126,136902151053414),(127,950362887616102444),(128,1581243),(130,571695147480755868290649956702293539815430),(131,10000424988),(133,3914970575181272789438627425878060),(134,99516071190556),(135,2398342466701952786457),(139,119989614136321549866778630),(140,10000310300),(141,12147925020),(143,1044961021121700003),(144,7121204404911485362199),(146,124825391345892443556487218),(147,1396163717603147807),(148,98964435935273),(152,124825649640847370432765997),(154,475423685546721166076663922716),(157,7121289985950198472732),(158,974901),(159,8449577170191053504614),(161,1139541013154988077),(162,1396180760033452070),(163,115459929432166),(164,12953575568),(165,563005482718371881),(166,131403519107230),(167,7084364973703757660188),(172,54710461135147118309310508),(173,1017916330995769476),(174,563006585048571949),(175,8560307172579944472678),(176,106113677393948),(177,120407194820636),(178,7121289990348781912108),(179,120406926319644),(180,7121285486749086908460),(181,986391685037711405),(182,837756402512576541),(183,475423685546721166080623517740),(184,7121271974300937355292),(185,864779649342513181),(186,29319845655349634978226196),(187,8449554649994765680772),(188,9187505468939475034215),(189,1896074823529308196),(191,124256760643716),(192,3671534599776889302376324087939097),(194,65798753400507615135191978435238035462),(196,1661881593176104989),(197,115460868956262),(198,111),(199,8117414157133414563868),(200,1715930838434488356),(202,12953575611),(203,14832853020),(206,1116992224732946578),(208,8449514118697630974054),(209,170431751823407),(210,12953575583),(211,12819325087),(212,1031440325292630162),(213,14832738332),(214,37782732347140043436269593),(216,292183471311629576360560050198),(219,2048763550286114379647491600752646),(221,138554371514413),(222,9298190436981426405421),(225,106115557138460),(229,1585320401322614801),(232,10330613570575056158737),(234,14462684238689358585862),(235,139101174472732),(236,88521357598748),(237,106113677910044),(239,1017934476763349170),(240,106113677910112),(241,30528992943999333685575725),(242,106113677860892),(243,74961850240137769990111364),(244,106113677795356),(246,139100905971740),(248,106113677795424),(249,3911115112127941615620),(251,1396163717401845785),(255,1139494272970956844),(256,104464209018982),(257,3800484181233398816803),(263,12013019161),(265,125359560679527),(268,11068393250537116868637),(271,842272098378350644),(275,1062975417483559014),(280,4612140935320965455897),(284,175928370536465),(285,125908175724707),(286,37783433399995283075121202),(287,25942679986747672941148068486619007466936899518468),(289,1860055370077528117),(290,125905155678252),(292,99517145063468),(293,14021128846212858224676),(294,125905424130092),(297,1117018613012013202),(298,238),(299,125906229436460),(300,125905155432492),(301,495206544670058496060356272153),(302,1441205211434975261),(303,8412471993069535789101),(304,128108339716198),(305,8412526036265064235053),(306,3383639),(308,76170776262442421956411437),(310,129757741654118),(312,16643784790),(313,76171476657681943696351257),(315,10847144907794660253730),(316,92919941062758),(317,96218610196582),(318,8560307172579944448102),(321,2693463350283608498201),(322,10847144907794593128457),(325,237502901092411),(331,1333121018059104294),(335,3800484175185682210836),(336,112710814679172),(340,16980025372),(343,589435023785114135157846633184146078507014),(346,1581114),(347,3726679192189721223193),(348,102266259726381),(349,102266058326061),(350,106115691323561),(351,1581200),(356,15237573619715274326075),(359,120409074065540),(360,14611532742962621194306),(363,103916399665180),(364,6936768498718703976492),(365,8707709976289287110700),(366,1067479020399124524),(367,170428463366166),(369,12148080680),(370,1121506821087338598),(372,202317387923503),(374,869294245227552916),(381,29319144589005041095122969),(382,1396180759630700585),(383,1949886),(384,46524947409624087877944256064777158660),(385,16980574444),(387,19948973277232295430979588),(388,71938096822548198619160678),(390,1387164214527172653),(391,136900472651816),(392,20804182023),(398,208915598368813),(400,1657384043010170897),(403,69217681632972162196340780),(406,126035128678110234067312646),(407,170435509919766),(408,74961518284327128849875041),(409,106114751733804),(410,1612353544966168646),(411,106114751537196),(413,1071984269831225446),(414,614087478827555198228912947302),(419,7220805244477473162485590520905734),(422,1396180758221201427),(423,106115556016156),(434,97934355033536117044846642),(438,190),(439,120407396073604),(440,8117414157133011845148),(442,11364311348227960152109),(448,124258908037267),(449,563017031013466160),(450,16912449632),(453,125908242833573),(466,7121298999197371154476),(471,1860019085254189082),(474,139101979770924),(476,274854729019052312896213467140),(478,138555176222792),(480,139101173284892),(482,2040007),(483,463926290916220973),(485,106115557187628),(491,139100906020908),(492,139104127590444),(497,130307497500716),(498,1139516818797723672),(501,139100905971756),(503,138554371571757),(512,1783460091014545414),(521,169328347684889),(524,4612172442925432832022),(527,1661864000788758560),(528,1387210946589925417),(531,1044959371652808806),(542,13577366641534864564265),(543,108312768168068),(544,109412279795844),(545,106114751643692),(546,986391133604241540),(551,136899398795288),(555,8449626707039047622765),(563,179227241021511),(564,229254952820781),(565,1711436585059000412),(566,14362935495),(567,262470491963644311155090112518),(570,562982392571469860),(571,4612122911574728187933),(573,136899398909976),(575,1031427680908763180),(579,8707894630471817011244),(584,1824016129241743426),(587,33618507613255424523005066531505542319996599058457),(595,107605466447052119063502884),(597,14831845404),(600,4706083584322330994627046051708973),(601,1139538264443166822),(602,732936672225165383824067371016),(604,1071980969417031782),(605,1783494180170465346),(607,110629847076477989730943022),(609,102815276302364),(610,1765436344710070278),(611,128108474212454),(613,136904768495769),(621,15385147562958698946601),(623,114912656949345),(628,563017030409404452),(633,16978903068),(634,846776246687924268),(638,8449559135450303594540),(639,3726679187790869372957),(640,3501383071578177821898116451357111458084290566),(644,76170222526800505285910587),(645,16980476000),(646,1328587180855132166),(647,1646688),(648,51509978324424639326387677559229906948),(653,1761376),(662,2039904),(664,1253472),(672,1117010368755073121),(675,869299193835233324),(677,16980082716),(679,1769972933713297474),(690,14832853088),(695,130869946512859810582732806),(697,3579060192606708539417),(698,7674714822310257369228),(699,139101174472748),(705,1333094629780037670),(708,4612172441275964211226),(709,563000534916046884),(710,1927609366770057252),(711,3984960646211776692265),(713,12987070831177568067609),(714,74961850271670664969748626),(716,9335174022961124778153),(723,14905446649199623692322),(726,15235047526),(735,1062975421309206692),(736,563009333827641380),(738,1878069770868596777),(742,119695093388915505841176582),(747,1044961021389996076),(748,3726481016212118749192),(750,47283362398233),(752,14631403719),(753,3579060199204583579656),(754,1612353544697692167),(757,128108473950310),(758,136904835899494),(760,125907571605606),(761,1062975417483550822),(762,115460667629670),(764,1121526064956604518),(769,391847255998701593),(776,15237542090670196015154),(777,12987070831176628543513),(780,1117018613817434277),(785,837738257415938096),(794,1711436584656314445),(799,1139510222467006508),(800,842272647127662636),(802,4612235486722341052452),(808,563003284097818653),(810,1648378493627318318),(812,106114751733918),(814,13577366643735498661936),(815,32039744327097051387052036),(824,16980574396),(831,7707625163716342494809781101002758),(861,1891547580375212057),(864,139102919360660),(865,14499438098204019703812),(866,8701393906630612214259998047576086),(867,14647012050793696116740),(868,6789217052025824952348),(870,15089733908562725355524),(873,70126147164337937719640196),(874,3481897),(876,3547417),(879,309517654397503338270586961926),(881,126033542186047456325828627),(882,7707625161601091249870353375412230),(883,127242468005662085500534803),(884,262473817026188621641226010630),(886,15369715909),(889,15385134061506068627506),(890,1711436584387452957),(892,163418362088262686699541282820),(893,6247232241761881723086555094056966),(897,3449113),(902,158471136067117589551607054342),(905,3547421),(908,119988322805682997972582406),(909,3481969),(910,837768498751226005),(915,3252519),(921,3547433),(924,391842306787057684),(926,3416365),(929,3547437),(930,3514697),(938,3547445),(939,136904567169193),(941,3449143),(945,3383611),(946,3416379),(956,3547457),(961,12482781247),(962,3252551),(967,3514711),(968,309054435489309510021877967085213273018297121681571846),(972,6490633545776634918179284158095366),(973,10920688689159931633669),(978,262470491963644302907209203716),(983,1783485382601162818),(986,106114550341785),(989,10330361344806667599889),(995,4612172460517820334109),(996,3514721),(1002,3449189),(1008,3449191),(1009,136350314676356),(1013,1333090231464960005),(1016,2494924568084579732527707745992708),(1021,108312969625746),(1025,37783433399989785114329138),(1028,170428463489046),(1030,120959433859220),(1031,55616491372029392790372488),(1032,1657380193578623017),(1033,1657393387718156329),(1043,1657385142790234153),(1046,1031433177661751398),(1047,136901345747046),(1048,139103590424620),(1049,842266049990410284),(1051,136900540309606),(1052,1031427680908894356),(1053,1441205211434975257),(1058,85837127659278206108901395),(1060,1031432078149599276),(1061,3501383071578177821897209424914972315098333188),(1062,2150123604822501335320604474130436),(1066,9334921800491069677612),(1068,855787295844098092),(1069,16644644950),(1072,125908175700070),(1076,70124191552760394246045740),(1080,8449455562006669197356),(1084,2548021),(1086,250093207080289873112565391392),(1095,1139536611148349484),(1099,34088417411092),(1101,1031432078150107238),(1114,563000536325267497),(1128,138554371711021),(1130,170427859386390),(1131,9187523508076996239462),(1133,139102986395692),(1138,1062975421308510252),(1144,1657384043010138129),(1147,119860459110452),(1157,22972247214591635689095172),(1159,84628386370166254490329113),(1160,4612172462718655569965),(1163,1523770),(1168,208915598762029),(1180,169878908936224),(1181,1661881593176129561),(1183,14832074780),(1184,1062977070777532518),(1187,11585951426612830773289),(1188,139103523274797),(1190,10920927381589718278152),(1194,13577258555143807836205),(1206,1116998823077912616),(1208,16644784332),(1224,1139536063003795501),(1228,84628238598039886771691528),(1235,12986944727088997072925),(1239,196819494387759),(1240,12618104419007622332441),(1243,3416373),(1245,208915598770235),(1246,3449141),(1248,127558718480565),(1250,9335119974268909715500),(1251,20669964308),(1254,3481957),(1256,554002134572900388),(1257,208915598762085),(1261,3383607),(1263,3383655),(1265,124259512311955),(1267,3416445),(1272,169328750534676),(1275,1387164214124494889),(1284,2531609),(1291,15168061587),(1293,103366442524819),(1302,127558718480548),(1316,846777897163366547),(1326,3416421),(1331,170428463489062),(1340,16980336794),(1355,136902688022697),(1356,855786745685557292),(1366,1657384043010334737),(1370,1044961022799323269),(1371,15168364722),(1374,1139547061073256666),(1377,68723839295533),(1379,9150332714179885711432),(1385,3514649),(1392,1603338098971156525),(1394,14508622630536774728990728),(1398,1585320401322975264),(1415,1396163717401821209),(1416,563009333223882800),(1417,563017030879019056),(1420,20669964324),(1433,10920927384338698674184),(1435,292768064196624416),(1438,1711436584387567645),(1446,1261055726097432584),(1457,169334790332466),(1458,169328347815977),(1460,119860459159732),(1468,32644576126734451198951449),(1472,202326180470864),(1483,463918595274252313),(1491,574464631308560197744541761668),(1493,1441187619047579689),(1497,262472608100405034160608231430),(1505,1603406818917769252),(1506,9335119980317432512564),(1507,90673421170501635002310673),(1510,10920801280799883427865),(1515,13208400238163696074790),(1536,13135027634266732011556),(1537,195720251220004),(1538,1860053724232704050),(1548,175926223003689),(1553,1441205211435089949),(1555,1603340847750127651),(1560,1396180759630569497),(1562,10920927381589449711621),(1566,1333091881000968227),(1575,7971749565248537874576325514248198),(1576,75262569062026832405233688),(1581,1603340848153272388),(1582,96725650673923516201844767),(1585,124259512262803),(1587,3121481),(1588,136351590015108),(1590,8449455563656137965612),(1594,13134644785966536302633),(1598,563017031013466192),(1599,563017030543646756),(1607,56631627194409),(1608,2150175607069896720337866078683142),(1609,7121204404911619604625),(1617,175928370536479),(1632,3984857048028190998536),(1633,10330613578271906013204),(1634,26295907648716638745993224),(1639,169331569106989),(1646,35665156524189462820978696),(1647,1657456061760274480),(1649,1049464070926041191),(1655,16980336828),(1675,25502392427),(1676,16980476123),(1678,4612172460518826811417),(1680,114861087508179586625798212),(1685,1338740556712291516172859351285764),(1688,4612172460518357205021),(1691,1603350193599184932),(1693,1139513522411446420),(1697,208915598680155),(1701,1711436585126076507),(1702,4612172460518357049369),(1716,1540298698364862489),(1729,37783433323401100503883788),(1730,1031445272960598149),(1733,29319144589002841736323097),(1735,846779546632364180),(1746,4058644019924580040736),(1748,138555109965933),(1756,208915598680141),(1760,12101528036447238037572),(1765,139104060186811),(1767,138555176222806),(1768,136354273919004),(1769,1967574486820059665611604044750868),(1775,1932057985513848840),(1778,16980574429),(1783,1441205211434950681),(1788,11843372710152917991446),(1789,13134644787066249257001),(1791,136350314733717),(1802,1117018613817319570),(1805,124258908332179),(1808,1116996073828982937),(1818,855787295844245674),(1821,1523763),(1824,1117023015085490220),(1829,195720318328899),(1834,136351589875861),(1849,3726535061606871859208),(1853,279252315901468694),(1864,16980082784),(1868,454899300653506605),(1872,14631403698),(1881,15385147566807594008612),(1883,292768064196575254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2034341815f06f5 0x182c23680330a0a 0x22142878961035a 0xdc429688c7133e) (w 0x70c08d80690a36 0x58400684ab012e 0xcba006c00b0072 0x11b43748427025e)) (q (w 0x217c01c89610c16 0x14b403840339302 0xce28d803280d3 0x11bc0b48c31122d) (w 0x11c407d8c350616 0x166c2ac85610066 0x16e4601807b184e 0x217c4a5800b1a6e))) (q (q (w 0xd741d3822d027a 0x1b543a589db0272 0x163c2098751139a 0x36a446380390682) (w 0x14b4034899f001a 0x4ac4cc8b4c8067 0x206c353827100e3 0x1ee3ed87d50db2)) (q (w 0x23c1bf80ed0dcd 0x1d8c17e828901b6 0x205440d87590e56 0x1a641a486a71d66) (w 0x23e426867b0cde 0x48c37187011699 0x146c37480eb1302 0x23c2a985590186)))) (q (q (q (w 0x1124225867b109a 0x34dc2dc8c03088e 0x16c1a4885f1296 0x3b4288408f984e) (w 0x4ac3478b4d0f76 0x1b6440a89db00b6 0x39541bd40979042 0x99c21386850b5a)) (q (w 0x1c437f89db0712 0x8bc23680970d4e 0x16c03d808f042e 0xe44a589610c16) (w 0x1a641a480bb118e 0x1a3c0958101122e 0x1ee005851b1302 0x55c426890b18b5))) (q (q (w 0x1ee287807a811f 0x25e4b08b9704e1 0x25a05fc12b04e1 0x36a4463807b0a1e) (w 0x267c006803300d6 0x1c2019c0690a5a 0x1cac39884db15a6 0xc6c4a6407180b6)) (q (w 0xe44b0805b00e2 0x2c3a038c51b1302 0x1ee1f981951c76 0x1c204bc3c91c69) (w 0xcc03488c70a1e 0x36006852d133e 0x864019c2ad0a01 0x27443b3873f0762))))) (q (q (q (q (w 0x1c6316822902f6 0x36e03580bf1cf5 0xecc2558153031d 0x180c44b876501d6) (w 0x109403d806b0eb2 0x5240f883f3071e 0x65448b83490d32 0x21e4186407b8256)) (q (w 0xd3c0b8806b03ee 0xec42b0803281cb 0x1d643ad8765020a 0x55428640338d32) (w 0xec41d982a70146 0x2ec0198b0e8147 0x1ec03180e501b6 0xd24034851b1302))) (q (q (w 0x52448b8659014a 0x252c1f98195034a 0xe4005852d10be 0x532006c36d001a) (w 0xce216842b03c2 0xe1203dc2791ca9 0x1094748400d801a 0x372a072c00b001a)) (q (w 0x3941b640ed8286 0x1ac141896081cb 0x10941b64103918e 0x4464a4800c820b) (w 0x217c035834100e1 0xe448b88c71296 0x10cc08883368247 0x2c0a481f101ca)))) (q (q (q (w 0xce01982fe8223 0x446072800b0222 0x15dc1f0852d0245 0x3408883cf03ae) (w 0x2c0a480a507e6 0x524019411186da 0xfcc06d403380c6 0xcc1f0852d03ae)) (q (w 0x3403480e50222 0xefa005c36d0016 0xe2006c35105ae 0x297463a40338252) (w 0x18d433a87990ee2 0x18dc49086a31a96 0xfcc152800c80c7 0x1de43a18bab0586))) (q (q (w 0x252c42f80631042 0x18dc3e382290a6e 0xc5c31b8623062e 0x154c406400d8006) (w 0x3401c4069888e 0x3601980ab0016 0x1ccc1fe8051058d 0x208401484d10e86)) (q (w 0x18dc03186df0f8e 0x21dc00183170452 0x2c01c800d104a 0x267a006c0330156) (w 0xce44380298a6e 0x33c3c8400d801a 0x8e41b086f901a2 0x1d8c3bc875518ba)))))) (q (q (q (q (q (w 0x1a644dd88151042 0x21b2031c13d0686 0x34067c8c70a6e 0x83c09c8134801b) (w 0xe4026802100d6 0x7cc690404d8016 0x36e6a5859708d6 0x136006804d0155)) (q (w 0x157c0e980790071 0x34055804d0016 0x4e4107814e809b 0x1e649980211202) (w 0x8a43168b790779 0xe403c899f062e 0x13400689330016 0x396023899e80f3))) (q (q (w 0x24cc088c0211202 0x1e40db804d001a 0x1344998863129e 0x136006800b0072) (w 0x22cc01082e3115d 0x36006804d00f3 0x2c01c84ff00d5 0x3405584f3009b)) (q (w 0x11a439541238006 0x134417a801b1666 0x204441382c70382 0x1fe439f8bab0846) (w 0xc5c316817b0ee6 0x48c005806b0452 0x2ac02680ab0072 0x48c0f68948809b)))) (q (q (q (w 0x209a026c00d009a 0xdb432683f3083e 0x1340e6831704aa 0x2c09180390156) (w 0x83c09c816e809b 0x3434f802100d6 0x1aa091c0ab009a 0x4a605580210552)) (q (w 0x29740db84370b79 0x9747398771007e 0x48c114862d0252 0x74c0068039064a) (w 0x3602680ab0016 0xfe1f580470ce1 0x33a026c3b50169 0x360068079001a))) (q (q (w 0x328c6a58db90dc9 0x1f6c3ea87791036 0x754096841880f3 0x19fc2a786e5022e) (w 0x352c6dc82d113a6 0x2d619483150c52 0x1f8c04d80610539 0xd34065826704ee)) (q (w 0x13c4e38727022e 0x20844ed87790eaa 0xc5419480b5102a 0x4f414086df0616) (w 0x18a42e08223042e 0x252c26984710072 0x2c261853710be 0x217c5eb883680c3))))) (q (q (q (q (w 0x90c03180450086 0x245c4dd881513be 0x88c11b813d00c2 0x1ac00586290b82) (w 0x2582022c0390006 0x11429b80618a6a 0x153a022c00d0156 0x1674224823d0d2e)) (q (w 0x34413b84bf0c22 0x1c9c08b834d0fe6 0xd8433084c50126 0x1d5438d8ca3009e) (w 0x208440e89db0ef2 0xca405a8079102a 0x4f41a086df062a 0x134c31485c10446))) (q (q (w 0x21dc4128885089e 0x2c0068281008a 0xe4001806b0156 0x276c188856e808b) (w 0x1f547258821102a 0x18a42af86a91036 0x2ac001806b008a 0x25c2022c0390016)) (q (w 0x114019404f832e 0x1ac0c085dc8067 0x340e980210502 0x2ac00580390066) (w 0xce01980ab0222 0x1ebc32f869d0de5 0x11630e862b0b66 0x18e0ec8163031d)))) (q (q (q (w 0x19c203cc4f30065 0x26e01980938a6e 0x26c0ff803f00d5 0x1bea04dc0ab0066) (w 0x13443f840b5955a 0xebc17586670762 0x11405a83150346 0x45c2908981024e)) (q (w 0x2c6407c80f10446 0x26dc38d894b13e2 0x7fc29b89db0ec6 0x1dbc3b887750082) (w 0x4f46118eb7166e 0xd241fa81cd00d6 0x26c1f583d7122e 0x2c019803900f2))) (q (q (w 0x203475040338156 0x14fc44340418d82 0x255402f8963133e 0x273438d83111786) (w 0x333c3a5875113b6 0x8cc05580210c5a 0xcc005806b0072 0x17e29b8e20808b)) (q (w 0x207438d895500c1 0x245c29b899f1376 0x2c006805f05ae 0xcc01c862d0156) (w 0x83c1bb405f808a 0x18614080b318a2 0xb5c48b8ac30a11 0x18608d851f00c2))))))) (q (q (q (q (q (q (w 0x1a3c095805d1bf1 0x267c44285dd1076 0x34140805f00c2 0xcc18f80390016) (w 0x1e0a022c0450156 0xe40358e9901d2 0xaa405580450066 0x24e458c4045808a)) (q (w 0xe40358233039a 0x17e02280330016 0x258448b83f510f9 0x14d408a85371a76) (w 0x3401c8395063e 0x114019800b039a 0x43c442406180be 0x3ac66185dc80f3))) (q (q (w 0x22146f787730e06 0xcc0228061152e 0x17c005800d0502 0x32426e89708137) (w 0xefc0d380850092 0xb1c0b582a500da 0xa4c0ce82950586 0x26c69d837b042e)) (q (w 0x1cf403c891707aa 0x22141078def0ee2 0x18b40b98281152e 0x17c030831f0072) (w 0xcc005800d008a 0x221415b896080db 0x21ec0c4895480f3 0x1e42cc891704b6)))) (q (q (q (w 0x3401c806100da 0x17c02280330016 0x2a5c3e3899e80c3 0x3401c862d063e) (w 0x17c022800b0066 0x34c44cf400d80c2 0x24ec4aa405f92c2 0x1f1c18f888712c6)) (q (w 0x18b418f805f0a6e 0x2c01c8061001a 0x10fa006c0450066 0x34055403386a6) (w 0x1160d887a4801b 0x75c21682bd0275 0x32030c1e50736 0x14dc463406d9322))) (q (q (w 0x1840ae899e80f3 0x231c67184ca810b 0x258432e899e8137 0x1e429b80848167) (w 0x1ba2042c039001a 0x118c6e081250406 0x167400585211302 0x179429a89610072)) (q (w 0x14dc01c859d13be 0xd0414f807d01e2 0x1f4409e8005122e 0x2b843ea87d90e8a) (w 0x3403580850072 0xa429a800d0136 0x1f5440d80850dea 0x1ac005803915c2))))) (q (q (q (q (w 0x2644002c039191e 0x14dc4b04085801a 0x10b415e84328137 0x2d61c881e50386) (w 0x1d8c03a885f1095 0x8d4160864f0876 0x205440e85370442 0x31fc5898c7d1006)) (q (w 0xa434c86f50abe 0x12c48b8349016a 0x134c346862d0b3a 0x14d400280850136) (w 0xb8c01c800b001a 0x1fe421e409b800a 0x25844cf8dfb0faa 0x21404d828102f2))) (q (q (w 0xe40058535000a 0x21658c806a800b 0x1ac08083c7122d 0x264404dc039001a) (w 0x7a40a440b5801a 0x70c064c42b0866 0x245c0ca80d28197 0x5240ed842c819f)) (q (w 0xe3c06583390cb2 0x11ea065c2e30386 0xba42c8864f1922 0x134c03a83210cc2) (w 0x207c43d871b0f92 0x1bd42af8a97103a 0x221443b8825110e 0x55426240758c5a)))) (q (q (q (w 0xc8411f86c30b12 0x88411a89af108a 0x31fc4ef87130e36 0xd2440a8821103a) (w 0x267c37a855f0d32 0x18b42ce894b10be 0x1f8419a40d1838e 0x78c022407d80fa)) (q (w 0x80c03e80d90056 0x258c4c1812b08c6 0xd24346859d10c6 0x139c3ea83468057) (w 0x206c423895909a2 0x8c434c8d1d047a 0x167428f802b0dea 0xd243468a970c5a))) (q (q (w 0x253c11889368057 0x1d40688a970056 0xb8c06782e30196 0x1404d80b5191e) (w 0x1601c800b001a 0xae00681d71291 0x1161cd839f118d 0x1d9c4ed80a314cd)) (q (w 0xd7c4e8817b0e96 0x203a03ac3430466 0x17d2003c0070226 0x44104880f09f2) (w 0x46003800504c6 0x9846ff808d1925 0x12c4008829904f2 0x19640f78065000e)))))) (q (q (q (q (q (w 0x1400681a50292 0x1441b836d0a42 0x1e006804500f2 0x1d2008cdd10d5d) (w 0x341f98149014a 0xdb401c862d000a 0x1d6035802b10be 0x245c03cc3cf01d9)) (q (w 0xc3a03ac00d00ea 0x2c01c82330ae6 0x3400280fd10da 0x1ac003802b00ea) (w 0x273440d824a800f 0x267c0428751137a 0x1c01c806b0466 0x1d6002800d01fa))) (q (q (w 0x23240808475122d 0x1ac119800d00ea 0x42003c0070072 0x52c00340118d3e) (w 0x1ac015899f0072 0x1d629b800d056a 0x12d41538c310035 0x273416382c3094e)) (q (w 0x1d4439f89db0daa 0x221c186817b0e96 0x18b41408233027a 0xac03a814b0636) (w 0xad401c806b000e 0x174038401b801a 0xd040bd873f178e 0x32015c62d0466)))) (q (q (q (w 0xac48b405d80f2 0x252c035801b00ba 0x1c6003803910be 0x157c01c86371221) (w 0x1ac038899f0016 0x10c01540718036 0x1d4460286d5052e 0x245c21083430e96)) (q (w 0x4f431689d100ba 0x6c00380390466 0xbec1de402b80d6 0x8cc0c886f5110e) (w 0x1c401585370c5a 0xe403580070036 0x6e03680078016 0xae00380cb0019))) (q (q (w 0x524051812105bd 0x1ed2021c34907e6 0x10c21882bb0612 0x31f4190830b0c9a) (w 0x14d44b0805f09a6 0x1d8c38d811505da 0x1a6440a881d13b6 0x217c4cf89170dea)) (q (w 0x14005882f0096 0x34171838f0036 0xac01c862d000e 0xd24051838c8087) (w 0x19342cf81308097 0xfcc1ff82ff1766 0x4ac4d385850096 0x147434c89810d1e))))) (q (q (q (q (w 0x165c2c983c9122e 0x1d8c3e4896d0396 0x205440f896113b6 0x157c37a81c71a9a) (w 0x252c42f899f110a 0x10c171862d105e 0x3400580390056 0xae00d8007000a)) (q (w 0x382021c991133d 0x5441b880370a9a 0xd4c12f802f0062 0x4341bb8d8f06fa) (w 0xbe1c881c303ca 0x1c00689910051 0x1fec49f880c8053 0x286c1bb837d06a6))) (q (q (w 0x46c2a5899f0726 0xc600680070386 0x1c00282e50085 0x33144c14043801a) (w 0x221c02d81c70a3e 0x10c00d899f12c6 0x8a400580290062 0x6e015831b0072)) (q (w 0x16f46a5855b01f5 0x279c26d879b1806 0x20043fb873314ba 0xa618d862d0452) (w 0x1d643958c3100a1 0x13a42e28d830cde 0x193406389170d32 0xa4409882709a2)))) (q (q (q (w 0xc6c11482e5110a 0x2de44b0402988e2 0x6341c14031910a 0xc41c986c90d32) (w 0x105408d802f0052 0xa040038005001a 0xac18d862d0452 0x1e00d800b0072)) (q (w 0x16f417780730771 0x209c16182c71806 0x134c26887430faa 0x2c44410881b0fee) (w 0x1c2af86f50b8a 0x8a4002800b0036 0xac18d80390c5a 0xccc1ce80c8800b))) (q (q (w 0x1e1a788c9133e 0x24a00dc19516d1 0xa6002800d0aee 0x6e1ce801b10a9) (w 0x6c026822d1ba5 0x14cc75089c5067e 0xed447b80f50d5a 0x19c41e0857719de)) (q (w 0xe42bb802907ca 0x6e002800d0016 0x3d428f87391305 0x14dc4438007038e) (w 0x4ac6e74007933e 0x258c02d80390112 0x147c4cf4029910e 0x26dc4fb402b8036)))))))) (q (q (q (q (q (q (q (w 0x4ac2ec83010e02 0x3bc07b802b1306 0x14cc4b1805b0052 0x14003894f0682) (w 0x14dc44380390016 0x6c480800d133e 0x299c6958808800f 0xa6002803e8037)) (q (w 0x52405c80bd0215 0x2ec2a38433032a 0xae1248333071e 0xbe06481e502c9) (w 0x14003802901c9 0x21b41ce8884800f 0xccc4364029808a 0xa41a7802f0192))) (q (q (w 0x245a017c00d000a 0x554386403f813e 0xfcc0a483b3014a 0x198432682ff082a) (w 0x258405984d305d2 0x1d8c34f885f0a6a 0x1aa440e871b102a 0x2c2af80390c52)) (q (w 0x1c34c800d000a 0x3401f83430a6e 0xa60068029000a 0x2c442cb819b0e19) (w 0x1f240e5859105d2 0x207440f84d30e36 0x14cc31486a910f6 0x1ac0148825110a)))) (q (q (q (w 0xe4002800d082a 0x1c005802f0abe 0x340a582b48053 0x1ac0148039000e) (w 0xbe32a86608053 0x54c3aa8b63006d 0x1fc4dd85891042 0x52421489170682)) (q (w 0xdb41a783f3032a 0x3401c80070c52 0x110c0644037800a 0x10aa01fc34f034a) (w 0xfc21681db0886 0x3401b803f869e 0x4643f14037800a 0xcfc0ca83a48087))) (q (q (w 0x54c0538361122e 0x20843aa871302fa 0x71c2af86290d52 0x2c01c803701ea) (w 0xa40038005001a 0x14001802980d6 0xa401582e2806f 0x37a015c00d000a)) (q (w 0x13a022c1490852 0x10a408d80450106 0x116023803f0176 0x1ccc3ea871b092d) (w 0x208440d881d13b6 0x12e137868d102a 0xa4006804506d9 0x286c0544045800a))))) (q (q (q (q (w 0x12c59e404d86fa 0x84c344404b8692 0x3140ca809706a2 0x1144a5804b122e) (w 0x3400380370056 0x1402380390016 0x8bc06d404b8052 0x29744f38eb30f8a)) (q (w 0x216c66187010e06 0x18a4075817512c2 0xeda028c1c70abe 0x198c268800f011e) (w 0x8c434c8b11186a 0x1c6c39988150ec6 0x20843898845103a 0x1f5461381c70abe))) (q (q (w 0x3e3148b3d1036 0x17610b836b1801 0x131420086c51301 0x1b0c36383070a3a) (w 0x1741bd8c690032 0x309c478800f0626 0x1c4c3ea871b108a 0x206c40e881f12c2)) (q (w 0xd2459e82311042 0x157c314885f1296 0x11c02680ff038e 0x260423389b0801f) (w 0x19dc25d851d0f0a 0x2bb435089610cda 0x126c3c787c91036 0x1744b8858d0faa)))) (q (q (q (w 0x743208445042e 0x3c48b81951532 0x14407f804d09ea 0xac00680bb0096) (w 0x1401480471296 0x1c2af80390c52 0x2c01b8045038e 0x6ac22d80c2800b)) (q (w 0x41c02140078236 0x362d880048017 0x2e9a007c1bd0009 0x31a42f8837900f6) (w 0x17ac55a8251071e 0x4e404e806b118e 0xe2c3444019800a 0x76002835106f6))) (q (q (w 0x1f8c6c28007009d 0x46c41c847f10e2 0xcf42f84007800a 0xdea014c005013a) (w 0x85c45a8cc100d2 0xc6c318803109a6 0x58400b402b92c2 0x258402d802b0956)) (q (w 0x46c41c80070052 0x1e00281390386 0x134c22e84571a39 0x20e404e847f0fc6) (w 0x15947204017800a 0x21c43f184871b0a 0xa6002883908fe 0x25840ba80eb002d)))))) (q (q (q (q (q (w 0x157c0e382570be2 0x47c19e4017800a 0x35344b085f1098e 0x1404e80170c62) (w 0x47427e818a802f 0x1412b80291caa 0x11741348d848053 0xa404e837b18d2)) (q (w 0x186450b402b800a 0x27401580319c2a 0x2bc15c402b800a 0x99c0508215006f) (w 0x395466e824706a6 0x1a3c014802b01d6 0x245c02d89810692 0x143c08089610a36))) (q (q (w 0x1404e8017017e 0xc1c1578184802f 0x1fac61e84611302 0x1ccc0af813f128e) (w 0x131c08f89db0ec6 0x205441084d90be2 0x353437a88b512c2 0xa0404e81c70abe)) (q (w 0x1418d863110be 0xae08283788053 0xda46c288d10199 0x2ec015800518d2) (w 0xae002809d0062 0x99c050803703cd 0x3ac08e810919ba 0x16c4c0868f0056)))) (q (q (q (w 0x2fc28789610a36 0xf2448b83490052 0x1ac00380170176 0x5da003c0050032) (w 0x175c00a84ef18c6 0x2742f58ab51092 0xc9a00ac00504ae 0x540ac8e55023a)) (q (w 0x385200ac00504ae 0x1408d8379142e 0x662af8272802f 0x3ac0a087030d75) (w 0x258402d81c506f2 0x27400b80190a1e 0x24c4107800f118e 0x85c5724029800a))) (q (q (w 0x2fc4b0805b0052 0x5c0e280190a1e 0x3c46383a9062e 0x1ac498820f002a) (w 0x1409c809d000e 0x159427781de800f 0x1e003899e802b 0x16fa00bcb8105fd)) (q (w 0x1b4a00cc005013a 0x2ad4128808b05da 0x1408a809d0bd6 0x1452485948053) (w 0x1405d8c6c8057 0x134c23b81c28063 0x14d44b088c70056 0x14c408a83910062))))) (q (q (q (q (w 0x1ac00388850052 0x174c01983788053 0x2ad41ca82510116 0x1408a809d0bd6) (w 0x1ac00380028057 0x245c16b801c8007 0x15543bc87430046 0x22d4400855f0ab6)) (q (w 0x231c29884d3087a 0x14d442f893112c2 0x221408a802b0006 0x1c04e806b0052) (w 0x12001c99f000a 0x944002400788a6 0x8e2e78004803b 0x12014c5cb0009))) (q (q (w 0xf8c002402b8c7a 0xce12080048063 0x1201bc5c70009 0x2ad400240398ba6) (w 0x11600685a68087 0x12025cbc50009 0x34563404d957a 0x1463768004809f)) (q (w 0x1202eca2d0009 0xb74002405f8342 0x1b60d4800480d3 0x1201ec03d0009) (w 0x17b400240719136 0x1d62fc800480e7 0x1203cc5f10009 0x20b4002407b898e)))) (q (q (q (w 0x216006836480fb 0x12044c4b30009 0x274002408b8be6 0x23e1138004811b) (w 0x12049c5eb0009 0x270400240978eae 0x2764a080048137 0x1204fc26d0009)) (q (w 0x94c00240a190c2 0x29606b80048147 0x12053c8490009 0x239400240a9848a) (w 0x2d672080048167 0x1205cc8310009 0xf6400240bb911e 0x30e1268004817b))) (q (q (w 0x12062c2590009 0x8ec00240998132 0x32623f8004818f 0x12065c11f0009) (w 0x3400040098012 0x366c280048003 0x10fa002c0770009 0x6ec03a4077818e)) (q (w 0x3c46b8047007a 0xb4039808d008e 0x9ec14e40038006 0x76c0f480670092) (w 0xd3c0cb8167031e 0x144199808d0086 0x3e08380a70126 0xe201ec0510071))))))) (q (q (q (q (q (q (w 0x24c046808f0376 0x110c10882da8073 0xdc0738163087e 0x2adc2828551001a) (w 0x13b41a7808d032e 0x1782023c0790a82 0x1414018815f032e 0x234003809f00f6)) (q (w 0x31405480c10186 0xdbc0b385508063 0x8a03ac0c1032e 0x57c220806900a2) (w 0x31405480c3011a 0x19c05b82d880d3 0x1d434488690422 0xf46a684ef069e))) (q (q (w 0x24c0218333000a 0x1e44b08885011a 0x120c63389ba80cf 0xb3c223861b122e) (w 0x1a24282809d001a 0x2342778197008e 0x1e44b0805b09a6 0x2d400c4047910a)) (q (w 0x11e03388c7008e 0x11c07a855f0129 0x25844428067118e 0xbc4262404780f2) (w 0x3540e888d51012 0x11448b82c91862 0x124400f81f90986 0x36e468b800b0a9e)))) (q (q (q (w 0x1f2440d86131a86 0x1d4c4de89db15a6 0x217c09e89c70e96 0x221402380eb09a6) (w 0x10f200fc07912c2 0x231c5b287510e36 0x258400f8039008b 0x25c200fc00300f2)) (q (w 0x1a401483310356 0x314054803100ea 0x15cc42d89608053 0x231c0148d8b0063) (w 0xa610b88850186 0x109c2308d690c89 0x260409588d504ce 0xd04046807b0a3a))) (q (q (w 0x2c643a5826513b6 0x11d470d8916808f 0x258402280a309e2 0x85c442808d008e) (w 0x243c01840298052 0x30c05488c70016 0x3ca005c217110a 0x160c6dc8d170cbe)) (q (w 0x11402a804f0fd6 0x7e40198205118e 0x2c0bf821710be 0x99456986d51036) (w 0x1d2c3a98751137a 0x3ac01a80dd06c6 0x221400f82170052 0x2e0018341011a))))) (q (q (q (q (w 0x7e44280211261 0x10fa005c0030016 0x29c007842704f2 0xe9c23680930086) (w 0x1e4046803f0a36 0x86073816c801f 0xb3c1b68551034a 0xf427780150aca)) (q (w 0x5604680930086 0x231c3a9805b1bbd 0x3c00a841301ea 0x258400f80bf06ba) (w 0x202007c88500f2 0x231c5b2822500b6 0x22144b0800f0072 0x3e03c800b0006))) (q (q (w 0x104c4c08a091699 0xfc02d851b01ea 0x22144b0801f118e 0x30c287835d074e) (w 0x56007800b0006 0x2601380090059 0x9e03e850f08d9 0x231c18d8bcd0161)) (q (w 0x1b541c48267004e 0x1d2c3a8851b13b6 0x221458c8341017e 0x540018217027a) (w 0x252c34f800f0016 0x10fc281863e8017 0x2f41f580c90d66 0x3e05e80b30132)))) (q (q (q (w 0xd4104821f0e39 0x12c27786c10142 0x5603c809f000e 0x57c050835500bd) (w 0x294065801d0182 0x23403d8079002a 0x4e68c8012802b 0x1442778c6300ed)) (q (w 0x24c021801d00e2 0x6bc010401d811a 0x19c2010c36d14f2 0x142a013c99f07c2) (w 0x260427785e3009a 0x24c41078ab70142 0x231c02d831b004e 0x54007801d12c2))) (q (q (w 0x267c442808d00d6 0x37405040158016 0x1e402684ef0d82 0x22a003c007013e) (w 0x10c27780c1009a 0x28a013c08d0126 0x24c044808f0026 0x460eb80108027)) (q (w 0x28402682cf0041 0x24c02180270026 0x2e400380110206 0x221400a835d003e) (w 0x1e005808d133e 0x9f4213805d028d 0x23404b83c502be 0x9f2005c00700e6)))))) (q (q (q (q (q (w 0x741e2809b018e 0x1c039800b0012 0x252c0014007811a 0x39c07181b28013) (w 0x52402487b506de 0x19413d82790d12 0xf4151829b09de 0x24c02180c30666)) (q (w 0x2e003808d0736 0x9f2008c535000d 0x278c21f4013811a 0x30c0538833007a) (w 0x5604680930086 0x2ca00ec531000d 0x21644f1836f002e 0x173200bc3cb032a))) (q (q (w 0x4f417e8059050a 0x1fc0a48200803f 0x2b40cb806306e2 0x1fda010c00703ca) (w 0x23400b8021065a 0x56c3f140178796 0x5c05a80278166 0x2340ca83cb10b2)) (q (w 0x54463894b10be 0x130c30d8026802f 0x2ac19280530dbe 0x231c4b084d3002e) (w 0x2404680150022 0x564cf894b10be 0xba00bc34f0041 0x120c042848b094a)))) (q (q (q (w 0x1fbc3928781003e 0xbf438c8c4f0d9a 0x9410d80f10eaa 0x20843ac878b0fee) (w 0x2cf4196858b00de 0x134c1a0813d0abe 0x5c0418b68803f 0x7c05681e5069e)) (q (w 0x2c00888c712c2 0x252c42f835d000e 0x4145400b922e 0x2341408093000a) (w 0x6c4e3400190be 0x1dbc3b889db136e 0x44638c190456 0x24c432883f500ae))) (q (q (w 0x4e400a89170016 0x252c42f8009000e 0x60038531133e 0x14415083ef0045) (w 0x30434482cf06b2 0x24c02180390066 0x444b04005811a 0x252c0018005008a)) (q (w 0x11b2002c001133e 0x23419d80098a42 0x2e04980070a6a 0x1f4148838102a1) (w 0x14846ff80c108da 0x2bc01980a30f6a 0x14d41ba800b0072 0x231c0498043000e))))) (q (q (q (q (w 0x2344a5800316ca 0xc56189308007 0x245c18e88210eaa 0x74000899f000a) (w 0x236a001c0b90003 0x12e2002c0011bca 0x3694133864d0012 0xc940e684d3166e)) (q (w 0x1ac4b0891707ea 0x1429888c71262 0x3c05d80070006 0x13cc04680bd013e) (w 0x15d415f40038002 0x184044808709be 0x23429a80930086 0x160008003000e))) (q (q (w 0x2621381470025 0x22005c1130019 0x341b74009811a 0x15ac63180a1018e) (w 0x1c08a808d09de 0x1b40158018801b 0x454282804109e2 0x36003800d00a2)) (q (w 0x99c1fa803b0289 0xc002807d1262 0x1484236806b027a 0x2c16789170022) (w 0x13bc05080070ad6 0x1c6c66f40058002 0xd9c0a387510972 0xdc36080eb1bfe)))) (q (q (w 0x4003808d0c36 0x89418d8d1909de 0x11b400288c70012 0xc00384ef0a42) (w 0x2584000806b09a6 0x13418140038022 0x32001c0010006 0x14c2000c0011bca)) (q (w 0x14dc00380010006 0x91000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h52 h56 h58 h60 h63 h64 h106 h108 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z823 1),(R u27 Z1565 27),Z2688⟩,⟨⟨Z290,Z3953,Z290,Z290⟩,Z970,(R (R Z1843 u44 44) u52 52),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z469,Z4032,Z469,Z469⟩,(R u71 Z1171 71),(R u108 (R u106 Z2156 106) 108),Z3433⟩,⟨⟨Z679,(R Z4144 u60 60),Z679,Z679⟩,(R u27 Z1360 27),Z2379,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z871,(R (R Z1631 u28 28) u64 64),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z331 71),Z3973,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1021,(R u37 Z1909 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z493,Z4066,Z493,Z493⟩,(R u56 Z1198 56),(R u108 (R u106 Z2253 106) 108),Z3491⟩,⟨⟨(R u7 Z723 7),(R (R Z4166 u60 60) u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1440,(R u57 Z2497 57),Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z894,(R u101 (R u65 Z1698 65) 101),Z2798⟩,⟨⟨(R u71 Z367 71),Z3992,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1077,(R u37 (R u7 Z1971 7) 37),Z3318⟩,⟨⟨(R Z567 u28 28),Z4089,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2274 108),Z3531⟩,⟨Z768,(R Z1496 u125 125),Z2571,Z3758⟩⟩,⟨⟨⟨Z181,(R Z3934 u60 60),Z181,Z181⟩,Z914,Z1765,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4011,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1128,(R Z2060 u120 120),Z3373⟩,⟨⟨Z628,(R Z4111 u60 60),Z628,Z628⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2349,Z3579⟩,⟨Z794,Z1539,(R Z2615 u52 52),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z845 65),Z1583,(R Z2696 u120 120)⟩,⟨⟨(R u7 Z304 7),(R Z3959 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z994 u28 28) u52 52),(R u37 Z1873 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u106 Z476 106),Z4052,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1177,Z2187,Z3439⟩,⟨⟨Z684,Z4148,Z684,Z684⟩,(R (R u27 Z1365 27) u28 28),Z2435,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,Z877,Z1638,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z336 7),Z3978,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1028,(R u37 Z1913 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z500,Z4071,Z500,Z500⟩,(R u56 Z1202 56),(R u108 Z2257 108),Z3508⟩,⟨(R u71 Z736 71),(R Z1445 u91 91),(R u121 Z2516 121),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z901,Z1724,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z386,Z3997,Z386,Z386⟩,Z1103,(R u101 (R u71 Z1997 71) 101),Z3324⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4093,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2285 37),Z3546⟩,⟨Z772,Z1527,Z2580,Z3762⟩⟩,⟨⟨⟨Z190,(R Z3938 u63 63),Z190,Z190⟩,(R u27 Z919 27),Z1791,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z436,(R Z4016 u63 63),Z436,Z436⟩,(R u7 Z1139 7),(R u57 Z2083 57),Z3386⟩,⟨⟨Z635,Z4118,Z635,Z635⟩,Z1315,Z2359,Z3608⟩,⟨Z798,Z1543,Z2639,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z854 65),Z1595,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z316 7),Z3964,(R u7 Z316 7),(R u7 Z316 7)⟩,Z999,(R u37 (R Z1888 u5 5) 37),(R u108 Z3098 108)⟩,⟨⟨Z480,Z4057,Z480,Z480⟩,Z1187,(R Z2193 u44 44),Z3454⟩,⟨⟨Z702,Z4153,Z702,Z702⟩,Z1432,(R (R Z2456 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,(R Z1657 u128 128),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z343 7),Z3983,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1049 u5 5),(R u101 Z1935 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u27 Z512 27),(R Z4076 u60 60),(R u27 Z512 27),(R u27 Z512 27)⟩,Z1213,(R u108 (R u106 Z2262 106) 108),Z3514⟩,⟨(R u71 Z748 71),(R Z1469 u30 30),Z2541,Z3722⟩⟩,⟨⟨⟨Z155,Z3924,Z155,Z155⟩,Z905,(R u106 Z1749 106),(R u56 Z2810 56)⟩,⟨⟨(R u1 Z396 1),Z4002,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1115,(R u56 Z2025 56),Z3331⟩,⟨⟨Z593,Z4100,Z593,Z593⟩,(R u121 Z1268 121),(R (R Z2325 u111 111) u125 125),Z3568⟩,⟨Z776,Z1531,(R Z2589 u122 122),Z3775⟩⟩,⟨⟨⟨Z261,Z3942,Z261,Z261⟩,(R u27 Z928 27),Z1818,(R u57 Z2921 57)⟩,⟨⟨Z446,Z4021,Z446,Z446⟩,(R u7 Z1146 7),(R u121 (R u106 Z2100 106) 121),Z3401⟩,⟨⟨(R Z651 u69 69),(R Z4127 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1322,(R u106 Z2366 106),Z3615⟩,⟨Z804,Z1552,(R Z2645 u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z865,(R (R Z1627 u28 28) u30 30),Z2722⟩,⟨⟨(R u71 Z321 71),Z3968,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1017,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z484 106),(R Z4062 u60 60),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1194,(R (R Z2222 u111 111) u123 123),Z3469⟩,⟨⟨(R u7 Z713 7),(R Z4159 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1436,(R (R Z2485 u111 111) u128 128),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,Z885,(R u37 (R u1 Z1672 1) 37),Z2772⟩,⟨⟨(R u71 Z362 71),Z3987,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1939 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,Z1225,(R u108 Z2266 108),Z3521⟩,⟨Z761,Z1476,(R (R Z2563 u52 52) u58 58),Z3752⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z909,(R u106 Z1755 106),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z410,Z4006,Z410,Z410⟩,Z1123,(R u56 Z2031 56),Z3339⟩,⟨⟨Z609,Z4106,Z609,Z609⟩,(R u121 Z1280 121),Z2339,Z3574⟩,⟨Z785,Z1535,Z2594,Z3782⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,Z947,(R (R Z1839 u44 44) u52 52),(R u57 Z2925 57)⟩,⟨⟨Z457,Z4026,Z457,Z457⟩,(R u71 Z1163 71),(R u108 (R u106 Z2147 106) 108),Z3412⟩,⟨⟨Z667,(R Z4131 u63 63),Z667,Z667⟩,(R Z1338 u122 122),(R u106 Z2372 106),Z3619⟩,⟨Z811,Z1556,Z2677,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z833,(R Z1577 u63 63),Z2689⟩,⟨⟨Z293,Z3954,Z293,Z293⟩,Z971,(R (R Z1844 u44 44) u52 52),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z470 106),(R Z4033 u63 63),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1172 71),(R u106 Z2161 106),Z3434⟩,⟨⟨Z680,Z4145,Z680,Z680⟩,(R (R u27 Z1362 27) u28 28),Z2383,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,Z873,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2758⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1022,(R u37 Z1910 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u27 Z496 27),Z4067,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1199,(R u108 Z2254 108),Z3495⟩,⟨⟨(R u7 Z725 7),(R Z4167 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1441 u91 91),(R u57 Z2499 57),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z895,(R u101 (R u65 Z1703 65) 101),Z2799⟩,⟨⟨(R u71 Z368 71),Z3993,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1098 u30 30),(R u37 (R u7 Z1973 7) 37),Z3319⟩,⟨⟨(R Z568 u44 44),Z4090,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u57 Z1242 57),Z2276,Z3534⟩,⟨Z769,(R Z1497 u125 125),Z2573,Z3759⟩⟩,⟨⟨⟨Z183,Z3935,Z183,Z183⟩,Z915,Z1773,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4012,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1129,Z2064,Z3382⟩,⟨⟨Z629,Z4112,Z629,Z629⟩,(R (R Z1312 u28 28) u58 58),(R Z2351 u42 42),Z3589⟩,⟨Z795,Z1540,(R Z2616 u52 52),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z847 65),Z1588,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z306 7),Z3960,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1876 37),(R u57 Z3013 57)⟩,⟨⟨Z477,Z4053,Z477,Z477⟩,Z1182,Z2189,Z3445⟩,⟨⟨Z685,(R Z4150 u60 60),Z685,Z685⟩,(R (R u27 Z1366 27) u28 28),Z2437,Z3653⟩⟩,⟨⟨⟨Z61,Z3898,Z61,Z61⟩,Z878,(R Z1654 u128 128),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z339 7),(R Z3979 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1030,(R u37 Z1914 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u27 Z503 27),Z4072,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1203,(R u108 Z2259 108),Z3509⟩,⟨(R u71 Z739 71),Z1447,(R u121 Z2523 121),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z902,Z1728,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z387,(R Z3998 u63 63),Z387,Z387⟩,Z1105,(R u101 (R u71 Z2000 71) 101),Z3325⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4097 u60 60),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u57 (R u27 Z1250 27) 57),(R u37 Z2290 37),Z3563⟩,⟨Z773,Z1528,Z2583,Z3763⟩⟩,⟨⟨⟨Z191,Z3939,Z191,Z191⟩,(R u27 Z922 27),Z1799,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z440,Z4018,Z440,Z440⟩,(R u7 Z1141 7),(R Z2086 u42 42),Z3388⟩,⟨⟨Z644,Z4120,Z644,Z644⟩,Z1316,(R u106 Z2361 106),Z3610⟩,⟨Z799,Z1544,(R Z2641 u123 123),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z856 65),(R Z1600 u91 91),(R u37 Z2714 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1007,(R u101 Z1890 101),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u106 Z481 106),Z4058,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u56 Z1189 56),(R Z2194 u44 44),Z3458⟩,⟨⟨Z703,(R Z4155 u60 60),Z703,Z703⟩,Z1433,(R (R Z2458 u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3902,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,(R Z1658 u128 128),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z344 7),Z3984,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1051,(R u101 Z1936 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z540 u91 91),Z4077,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1219,(R u108 (R u106 Z2263 106) 108),Z3515⟩,⟨(R Z754 u111 111),(R Z1470 u30 30),Z2548,Z3724⟩⟩,⟨⟨⟨Z156,Z3925,Z156,Z156⟩,Z906,(R u106 Z1752 106),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z398 1),Z4003,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1117,(R u56 Z2028 56),Z3333⟩,⟨⟨Z599,(R Z4101 u63 63),Z599,Z599⟩,(R u121 Z1270 121),Z2329,Z3569⟩,⟨Z777,Z1532,(R Z2591 u122 122),Z3776⟩⟩,⟨⟨⟨Z264,Z3944,Z264,Z264⟩,(R u27 Z932 27),Z1819,(R u57 Z2922 57)⟩,⟨⟨Z451,Z4022,Z451,Z451⟩,(R u7 Z1148 7),(R u121 Z2102 121),Z3403⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,Z1331,(R u106 Z2367 106),Z3616⟩,⟨Z807,Z1553,(R Z2646 u123 123),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,Z866,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2753⟩,⟨⟨(R u71 Z327 71),Z3969,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1018,Z1905,(R u57 Z3123 57)⟩,⟨⟨(R u106 Z485 106),Z4063,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u56 Z1195 56),(R u108 (R u106 Z2250 106) 108),Z3479⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1437,Z2488,Z3666⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,Z887,(R u37 (R u1 Z1677 1) 37),Z2773⟩,⟨⟨(R u71 Z364 71),Z3988,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1074 u69 69) u117 117),(R u101 Z1940 101),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z547,Z4083,Z547,Z547⟩,(R Z1231 u120 120),(R u108 Z2267 108),Z3524⟩,⟨Z762,Z1487,(R (R Z2565 u52 52) u58 58),Z3753⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,Z910,(R u106 Z1756 106),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u65 Z418 65),Z4007,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,Z2033,Z3341⟩,⟨⟨Z612,Z4107,Z612,Z612⟩,(R Z1282 u91 91),Z2343,Z3575⟩,⟨Z787,Z1536,Z2610,Z3783⟩⟩,⟨⟨⟨Z284,Z3948,Z284,Z284⟩,Z950,(R Z1840 u44 44),(R u57 Z2926 57)⟩,⟨⟨(R Z462 u42 42),Z4027,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1165 71),(R u106 Z2150 106),Z3413⟩,⟨⟨Z670,Z4140,Z670,Z670⟩,(R Z1339 u122 122),(R u106 Z2373 106),Z3620⟩,⟨(R u1 Z814 1),(R u27 Z1558 27),Z2681,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z840 65),Z1581,Z2693⟩,⟨⟨(R Z296 u69 69),(R Z3957 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,Z973,(R u108 Z1858 108),(R u121 Z2943 121)⟩,⟨⟨Z472,Z4050,Z472,Z472⟩,(R u71 Z1174 71),(R (R u106 Z2168 106) u122 122),Z3436⟩,⟨⟨Z681,(R Z4146 u63 63),Z681,Z681⟩,(R (R u27 Z1363 27) u28 28),Z2389,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,Z875,Z1633,Z2760⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,Z1023,(R u37 Z1911 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,(R u56 Z1200 56),(R u108 Z2255 108),Z3500⟩,⟨Z728,(R Z1443 u91 91),(R u57 Z2506 57),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z897,(R u101 (R u65 Z1704 65) 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u71 Z369 71),Z3994,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1100 u30 30),(R u37 (R u7 Z1974 7) 37),Z3321⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4091,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z1244 57),(R u37 Z2278 37),Z3540⟩,⟨Z770,(R Z1498 u125 125),Z2574,Z3760⟩⟩,⟨⟨⟨Z184,Z3936,Z184,Z184⟩,Z916,Z1787,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u65 Z428 65),(R Z4014 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1135 7),(R u57 Z2076 57),Z3384⟩,⟨⟨Z631,(R Z4113 u63 63),Z631,Z631⟩,(R (R Z1313 u30 30) u58 58),(R u106 Z2356 106),Z3591⟩,⟨Z796,Z1541,(R Z2618 u52 52),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),Z1589,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z314 7),Z3961,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z996 u28 28) u52 52),(R u37 Z1879 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z478,Z4054,Z478,Z478⟩,Z1183,Z2190,Z3449⟩,⟨⟨Z699,Z4151,Z699,Z699⟩,(R u27 Z1367 27),Z2439,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,Z879,(R Z1655 u128 128),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z340 7),Z3980,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1032,Z1931,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u27 Z505 27),Z4073,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1209,(R u108 (R u106 Z2260 106) 108),Z3510⟩,⟨(R u71 Z742 71),Z1461,(R u121 Z2529 121),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z903,(R Z1734 u42 42),Z2806⟩,⟨⟨(R u1 Z389 1),Z3999,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1109,Z2011,Z3327⟩,⟨⟨Z583,(R Z4098 u60 60),Z583,Z583⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2311 101),Z3564⟩,⟨Z774,Z1529,Z2586,Z3764⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,Z924,Z1813,(R u57 Z2919 57)⟩,⟨⟨Z441,Z4019,Z441,Z441⟩,(R u7 Z1143 7),(R u121 (R u106 Z2093 106) 121),Z3390⟩,⟨⟨(R Z646 u69 69),Z4122,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1317,(R u106 Z2362 106),Z3613⟩,⟨Z800,Z1545,(R Z2642 u123 123),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,Z1606,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z319 71),Z3966,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1010,(R u101 Z1891 101),(R u57 Z3110 57)⟩,⟨⟨(R u106 Z482 106),Z4059,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u56 Z1191 56),(R Z2195 u44 44),Z3463⟩,⟨⟨Z704,Z4156,Z704,Z704⟩,Z1434,(R (R Z2460 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3903,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1659,Z2770⟩,⟨⟨Z360,Z3985,Z360,Z360⟩,Z1054,(R u101 Z1937 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z544 u91 91),(R Z4078 u63 63),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1220,(R u108 (R u106 Z2264 106) 108),Z3517⟩,⟨Z758,(R Z1471 u30 30),Z2560,Z3746⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,Z907,(R u106 Z1753 106),(R Z2832 u63 63)⟩,⟨⟨(R u1 Z402 1),Z4004,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1120,Z2029,Z3335⟩,⟨⟨Z602,(R Z4102 u63 63),Z602,Z602⟩,(R u121 Z1271 121),Z2332,Z3570⟩,⟨Z778,Z1533,(R Z2592 u122 122),Z3778⟩⟩,⟨⟨⟨Z267,Z3945,Z267,Z267⟩,(R u27 Z935 27),Z1825,(R u57 Z2923 57)⟩,⟨⟨Z452,Z4023,Z452,Z452⟩,(R u7 Z1149 7),(R u121 Z2109 121),Z3405⟩,⟨⟨Z659,Z4129,Z659,Z659⟩,(R Z1336 u122 122),(R u106 Z2368 106),Z3617⟩,⟨Z809,(R u27 Z1554 27),Z2675,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,Z868,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z328 71),Z3970,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1019,(R u37 Z1906 37),(R u57 Z3124 57)⟩,⟨⟨(R u106 Z486 106),(R Z4064 u63 63),(R u106 Z486 106),(R u106 Z486 106)⟩,Z1196,(R u108 (R u106 Z2251 106) 108),Z3488⟩,⟨⟨(R u7 Z716 7),(R Z4161 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1438,(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z891,(R u37 (R u1 Z1678 1) 37),Z2796⟩,⟨⟨(R u71 Z365 71),Z3989,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1075 u69 69) u117 117),Z1957,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,(R Z1233 u120 120),(R u108 Z2268 108),Z3528⟩,⟨Z764,Z1490,(R (R Z2567 u52 52) u58 58),Z3756⟩⟩,⟨⟨⟨Z164,Z3930,Z164,Z164⟩,Z912,(R u106 Z1758 106),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z421 65),Z4009,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1126,Z2050,Z3351⟩,⟨⟨Z615,Z4108,Z615,Z615⟩,Z1288,Z2344,Z3577⟩,⟨Z788,Z1537,Z2613,Z3784⟩⟩,⟨⟨⟨Z285,Z3949,Z285,Z285⟩,(R Z964 u91 91),(R Z1841 u52 52),(R u57 Z2927 57)⟩,⟨⟨(R Z465 u42 42),Z4028,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u71 Z1167 71),(R u106 Z2152 106),Z3415⟩,⟨⟨(R Z675 u30 30),Z4141,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1340 u122 122),(R u106 Z2374 106),Z3632⟩,⟨(R u1 Z817 1),(R u27 Z1559 27),Z2682,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1582,(R Z2694 u120 120)⟩,⟨⟨(R Z298 u69 69),Z3958,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z992 u28 28) u52 52),Z1867,(R u121 Z2944 121)⟩,⟨⟨(R u106 Z473 106),Z4051,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u71 Z1175 71),Z2170,Z3437⟩,⟨⟨Z682,Z4147,Z682,Z682⟩,(R (R u27 Z1364 27) u28 28),(R Z2408 u63 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,Z876,Z1637,Z2762⟩,⟨⟨(R u7 Z335 7),(R Z3977 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1025,(R u37 Z1912 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u27 Z499 27),Z4069,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u56 Z1201 56),(R u108 Z2256 108),Z3501⟩,⟨(R u71 Z733 71),(R Z1444 u91 91),Z2511,Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z899,Z1712,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z3996 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1102 u30 30),(R u101 (R u71 Z1988 71) 101),Z3322⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4092,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3545⟩,⟨Z771,(R Z1499 u125 125),Z2579,Z3761⟩⟩,⟨⟨⟨Z189,(R Z3937 u63 63),Z189,Z189⟩,Z917,Z1788,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4015,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z3385⟩,⟨⟨Z632,Z4116,Z632,Z632⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2358,Z3593⟩,⟨Z797,Z1542,Z2624,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z851 65),Z1594,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z315 7),Z3962,(R u7 Z315 7),(R u7 Z315 7)⟩,Z998,(R u37 Z1880 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u106 Z479 106),Z4055,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1184,(R Z2191 u44 44),Z3452⟩,⟨⟨Z701,(R Z4152 u63 63),Z701,Z701⟩,Z1431,Z2444,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z880,(R Z1656 u128 128),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z342 7),Z3981,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R u101 Z1934 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u27 Z509 27),Z4074,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1210,(R u108 (R u106 Z2261 106) 108),Z3512⟩,⟨(R u71 Z745 71),(R Z1468 u30 30),(R Z2537 u117 117),Z3721⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,Z904,(R Z1737 u42 42),(R u56 Z2807 56)⟩,⟨⟨(R u1 Z392 1),Z4001,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1112,Z2022,Z3328⟩,⟨⟨(R u108 Z591 108),Z4099,(R u108 Z591 108),(R u108 Z591 108)⟩,(R u57 Z1254 57),(R u101 Z2320 101),Z3566⟩,⟨Z775,Z1530,(R Z2588 u122 122),Z3773⟩⟩,⟨⟨⟨Z259,Z3941,Z259,Z259⟩,(R u27 Z926 27),Z1814,(R u57 Z2920 57)⟩,⟨⟨Z443,Z4020,Z443,Z443⟩,(R u7 Z1145 7),(R u121 (R u106 Z2096 106) 121),Z3395⟩,⟨⟨(R Z647 u69 69),(R Z4126 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1320,Z2365,Z3614⟩,⟨Z801,Z1546,(R Z2644 u123 123),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,Z1614,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z320 71),Z3967,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1014,(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨⟨Z483,Z4060,Z483,Z483⟩,Z1193,(R u108 Z2198 108),Z3465⟩,⟨⟨(R u7 Z707 7),(R Z4157 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1435,(R (R Z2461 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3904,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,(R u37 (R u1 Z1666 1) 37),Z2771⟩,⟨⟨(R u71 Z361 71),Z3986,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1938 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z545 u91 91),Z4079,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1222,(R u108 (R u106 Z2265 106) 108),Z3519⟩,⟨Z759,(R Z1472 u30 30),(R (R Z2562 u52 52) u58 58),Z3749⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z908,Z1754,Z2850⟩,⟨⟨(R u1 Z405 1),Z4005,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1122,(R u56 Z2030 56),Z3338⟩,⟨⟨Z605,Z4103,Z605,Z605⟩,(R u121 Z1279 121),Z2333,Z3572⟩,⟨Z780,Z1534,(R Z2593 u122 122),Z3780⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3946,(R Z269 u5 5),(R Z269 u5 5)⟩,Z940,Z1831,(R u57 Z2924 57)⟩,⟨⟨Z454,Z4024,Z454,Z454⟩,Z1151,(R u108 (R u106 Z2145 106) 108),Z3410⟩,⟨⟨Z665,(R Z4130 u63 63),Z665,Z665⟩,(R Z1337 u122 122),Z2370,Z3618⟩,⟨Z810,Z1555,Z2676,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,Z869,(R (R Z1630 u30 30) u64 64),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z330 71),Z3972,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1020,(R u37 Z1907 37),Z3158⟩,⟨⟨Z487,Z4065,Z487,Z487⟩,(R u56 Z1197 56),(R u108 (R u106 Z2252 106) 108),Z3489⟩,⟨⟨(R u7 Z722 7),(R Z4165 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1439,(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z892,(R u101 (R u65 Z1692 65) 101),Z2797⟩,⟨⟨(R u71 Z366 71),Z3991,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),Z3317⟩,⟨⟨Z551,Z4088,Z551,Z551⟩,Z1235,(R u108 Z2269 108),Z3530⟩,⟨Z765,(R Z1495 u125 125),Z2570,Z3757⟩⟩,⟨⟨⟨Z179,(R Z3933 u60 60),Z179,Z179⟩,Z913,Z1761,(R u56 Z2875 56)⟩,⟨⟨(R u65 Z422 65),Z4010,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1127,(R Z2058 u120 120),Z3372⟩,⟨⟨(R Z621 u5 5),Z4109,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2345,Z3578⟩,⟨Z790,Z1538,Z2614,Z3786⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,(R Z969 u91 91),(R (R Z1842 u44 44) u52 52),(R u57 Z2928 57)⟩,⟨⟨Z467,(R Z4031 u60 60),Z467,Z467⟩,(R u71 Z1169 71),(R u108 (R u106 Z2154 106) 108),Z3432⟩,⟨⟨(R Z678 u30 30),Z4142,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u27 Z1358 27),Z2375,Z3635⟩,⟨(R u1 Z821 1),(R u27 Z1564 27),Z2687,Z3831⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
