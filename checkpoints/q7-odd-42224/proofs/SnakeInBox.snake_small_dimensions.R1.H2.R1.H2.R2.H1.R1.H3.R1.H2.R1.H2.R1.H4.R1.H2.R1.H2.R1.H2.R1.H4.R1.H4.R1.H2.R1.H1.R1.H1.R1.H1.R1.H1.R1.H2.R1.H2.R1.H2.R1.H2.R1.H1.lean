import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s1954988 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 13134550210374361710628) (lf 16912678936)) (node (lf 10134659219) (lf 106115557187741) (lf 69826438291503) (lf 10134659219)) (node (lf 1269787) (lf 1794243) (lf 3195139) (lf 1269787)) (node (lf 95119098552483) (lf 48934106603545) (lf 3375445) (lf 95119098552483))) (node (node (lf 9463472261) (lf 864788446912544912) (lf 1071984270166999238) (lf 117659019165736)) (node (lf 83418980732527781374738436) (lf 106115691405471) (lf 1007667) (lf 83418980732527781374738436)) (node (lf 8117414155484147122316) (lf 647239) (lf 3211543) (lf 8117414155484147122316)) (node (lf 100617059377319) (lf 14832853203) (lf 3424613) (lf 100617059377319))) (node (node (lf 2751537157) (lf 20669825044) (lf 15638257893) (lf 16912957498)) (node (lf 47832446984211) (lf 175926222913568) (lf 7986798647) (lf 47832446984211)) (node (lf 35736342732825) (lf 14430150867) (lf 3391789) (lf 35736342732825)) (node (lf 6789194545579406164104) (lf 123709890863261) (lf 3457393) (lf 6789194545579406164104))) (node (node (lf 918828891648401540) (lf 101717107875993) (lf 7315693645) (lf 15034122324)) (node (lf 10330573011789929414664) (lf 117111747289221) (lf 2089087) (lf 10330573011789929414664)) (node (lf 11208532131) (lf 990910679573217476) (lf 3350935) (lf 11208532131)) (node (lf 130304007577765) (lf 15101321377) (lf 3473791) (lf 130304007577765)))) (node (node (node (lf 1597573) (lf 4362477615) (lf 1062977070778040484) (lf 10469531676)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 1144045712696787118) (lf 7748434236364146507923)) (node (lf 102814874558611) (lf 7315529805) (lf 3326211) (lf 102814874558611)) (node (lf 125905692598437) (lf 14564384981) (lf 3539285) (lf 125905692598437))) (node (node (lf 11074183301) (lf 483379) (lf 1071983720075411622) (lf 16912810024)) (node (lf 86321931657349) (lf 105015911309471) (lf 13651140118577370775602) (lf 86321931657349)) (node (lf 10805829783) (lf 1695943) (lf 3424537) (lf 10805829783)) (node (lf 6715398561535624495238) (lf 9224371956933029675162) (lf 3359079) (lf 6715398561535624495238))) (node (node (lf 2751668233) (lf 11437512784544503578646) (lf 128108541542568) (lf 1835075)) (node (lf 87421443301523) (lf 1614019) (lf 15571026104) (lf 87421443301523)) (node (lf 88521357631641) (lf 14430134419) (lf 3424565) (lf 88521357631641)) (node (lf 8560118009301034123400) (lf 139103053717661) (lf 3391859) (lf 8560118009301034123400))) (node (node (lf 1302663) (lf 12416524441) (lf 130307900350637) (lf 126458199326806)) (node (lf 119307280507029) (lf 1026932878448541828) (lf 14093884496544902398014) (lf 119307280507029)) (node (lf 8338730055520019054755) (lf 990910679573102740) (lf 3473729) (lf 8338730055520019054755)) (node (lf 8707709974640019669132) (lf 7181475939) (lf 12214919222) (lf 8707709974640019669132)))) (node (node (node (lf 1597587) (lf 35737416572945) (lf 1892455) (lf 116558702215196)) (node (lf 1946329107) (lf 69823350956091) (lf 1657385143260479536) (lf 1946329107)) (node (lf 981871590655615122) (lf 14832738501) (lf 3482023) (lf 981871590655615122)) (node (lf 30239321546787) (lf 15101272277) (lf 3490135) (lf 30239321546787))) (node (node (lf 73735) (lf 12550856883) (lf 57731273498665) (lf 16912842796)) (node (lf 954846693886673028) (lf 9371810785588751483038) (lf 1859795) (lf 954846693886673028)) (node (lf 12819095707) (lf 663569) (lf 3178785) (lf 12819095707)) (node (lf 57727112241189) (lf 1567303803656044572) (lf 3506535) (lf 57727112241189))) (node (node (lf 92919001391241) (lf 105015642841255) (lf 15906726115) (lf 2064579)) (node (lf 118209782161559) (lf 1613893) (lf 8523833403) (lf 118209782161559)) (node (lf 123705863938201) (lf 12544200349672429731908) (lf 3359031) (lf 123705863938201)) (node (lf 102815948431523) (lf 69825364451415) (lf 3449251) (lf 102815948431523))) (node (node (lf 3288604689) (lf 138001528610971) (lf 130307497500845) (lf 15436873830)) (node (lf 119307817394313) (lf 963883583311200390) (lf 2089213) (lf 119307817394313)) (node (lf 6778298403) (lf 119311441748167) (lf 3408201) (lf 6778298403)) (node (lf 11879702695) (lf 15369789603) (lf 1835143) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 97318524526761) (lf 108203214782563847118569510) (lf 126454307012636)) (node (lf 5704458261) (lf 69823350956063) (lf 974931) (lf 5704458261)) (node (lf 121506572230805) (lf 14832738445) (lf 3211535) (lf 121506572230805)) (node (lf 88859811084653856798556166) (lf 1794139) (lf 3342687) (lf 88859811084653856798556166))) (node (node (lf 1237127) (lf 12550824083) (lf 860261) (lf 15033876534)) (node (lf 47830433718291) (lf 175926223028272) (lf 8523800679) (lf 47830433718291)) (node (lf 14966841503) (lf 5839167571) (lf 3408169) (lf 14966841503)) (node (lf 101716168335525) (lf 139103053766813) (lf 3285391) (lf 101716168335525))) (node (node (lf 86321394720901) (lf 855785096552530070) (lf 15772442795) (lf 2064463)) (node (lf 7895918115861830975622) (lf 6778560517) (lf 17114816699) (lf 7895918115861830975622)) (node (lf 8265006124671624741008) (lf 121510599237843) (lf 3506487) (lf 8265006124671624741008)) (node (lf 1053937981860438178) (lf 9371954918371161129118) (lf 3359103) (lf 1053937981860438178))) (node (node (lf 11879587985) (lf 9224227824150619963546) (lf 1957999) (lf 139653278580836)) (node (lf 7969822190145161576596) (lf 12101532535098593296392) (lf 2072769) (lf 7969822190145161576596)) (node (lf 6778331173) (lf 972895731106496662) (lf 3195211) (lf 6778331173)) (node (lf 12819226795) (lf 8634112179769926238370) (lf 10201096216) (lf 12819226795))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 13134568226422339960868) (lf 139648178307096)) (node (lf 10403111059) (lf 103916399599773) (lf 140203773485287) (lf 10403111059)) (node (lf 10404368998033204142098) (lf 1925315) (lf 3227907) (lf 10404368998033204142098)) (node (lf 125905424130211) (lf 5973401625) (lf 3391829) (lf 125905424130211))) (node (node (lf 10000343173) (lf 864788446912512144) (lf 1071984270166999206) (lf 15033761832)) (node (lf 86321931657363) (lf 106115691372719) (lf 811091) (lf 86321931657363)) (node (lf 8117414157133615890572) (lf 778319) (lf 3326231) (lf 8117414157133615890572)) (node (lf 127005875314855) (lf 14832853147) (lf 3457381) (lf 127005875314855))) (node (node (lf 22541666230281) (lf 1499191) (lf 128108608659625) (lf 15033958464)) (node (lf 47832447049751) (lf 12953575601) (lf 7986667575) (lf 47832447049751)) (node (lf 35736342732817) (lf 14698586323) (lf 3457325) (lf 35736342732817)) (node (lf 8560118009301034123428) (lf 139103322218653) (lf 3482023) (lf 8560118009301034123428))) (node (node (lf 9961593105864873607174) (lf 12416639145) (lf 7315693613) (lf 16913170516)) (node (lf 10330573015638421454856) (lf 125908377182341) (lf 69827243663455) (lf 10330573015638421454856)) (node (lf 15235063971) (lf 990910679573217428) (lf 3375425) (lf 15235063971)) (node (lf 130303739076749) (lf 8302034753247350751392) (lf 3539327) (lf 130303739076749)))) (node (node (node (lf 1204359) (lf 35737416605737) (lf 1044961022799544484) (lf 13087506460)) (node (lf 1220629) (lf 1564735) (lf 1144045712428351662) (lf 1220629)) (node (lf 120409073885339) (lf 6241755205) (lf 3350935) (lf 120409073885339)) (node (lf 125905424130181) (lf 119311441764505) (lf 3359063) (lf 125905424130181))) (node (node (lf 13221666949) (lf 417827) (lf 1908841) (lf 15033794604)) (node (lf 117108525703317) (lf 140200551866551) (lf 2056419) (lf 117108525703317)) (node (lf 12819112095) (lf 1827023) (lf 3473689) (lf 12819112095)) (node (lf 8486285992611741450374) (lf 1810525) (lf 3408231) (lf 8486285992611741450374))) (node (node (lf 84122371432581) (lf 11437512784544503480342) (lf 1925227) (lf 1835203)) (node (lf 100615582834835) (lf 1630403) (lf 2056315) (lf 100615582834835)) (node (lf 123705863954589) (lf 14698569875) (lf 3473717) (lf 123705863954589)) (node (lf 8560118009301034107016) (lf 139103053652125) (lf 3473779) (lf 8560118009301034107016))) (node (node (lf 1433735) (lf 864792845495894168) (lf 139104127639725) (lf 16913186902)) (node (lf 119307817394327) (lf 1026937276495052932) (lf 14093884496544365527102) (lf 119307817394327)) (node (lf 1351717) (lf 1761367) (lf 3522881) (lf 1351717)) (node (lf 8707709976289488437388) (lf 7181492323) (lf 1597575) (lf 8707709976289488437388)))) (node (node (node (lf 1597603) (lf 4362477609) (lf 108203214782563847118798918) (lf 117658213859356)) (node (lf 1946361877) (lf 35738356211759) (lf 1657385142991847472) (lf 1946361877)) (node (lf 1286173) (lf 15906480325) (lf 3514795) (lf 1286173)) (node (lf 30239724216359) (lf 14564368537) (lf 3539287) (lf 30239724216359))) (node (node (lf 188423) (lf 12282388643) (lf 860263) (lf 139649520484396)) (node (lf 954848892909928580) (lf 9371810785588483047582) (lf 1859763) (lf 954848892909928580)) (node (lf 14966579355) (lf 114912791199888) (lf 3227943) (lf 14966579355)) (node (lf 10920940892388331929636) (lf 123709890978005) (lf 3539303) (lf 10920940892388331929636))) (node (node (lf 684626317392527492) (lf 105015642742935) (lf 15906726059) (lf 1835087)) (node (lf 118209782145171) (lf 6778626117) (lf 16980599019) (lf 118209782145171)) (node (lf 123705863938193) (lf 12544200349672429731860) (lf 3408183) (lf 123705863938193)) (node (lf 129205167038635) (lf 69825364418591) (lf 3187075) (lf 129205167038635))) (node (node (lf 10805715085) (lf 7010609527555859234970) (lf 139104127393965) (lf 2064608)) (node (lf 119309428072601) (lf 1035941177349128326) (lf 2089185) (lf 119309428072601)) (node (lf 3020234789) (lf 119311441649815) (lf 3424585) (lf 3020234789)) (node (lf 12819243183) (lf 15772475619) (lf 15301640199) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 106114751783085) (lf 128108608643239) (lf 16912711708)) (node (lf 1946329093) (lf 69823216705591) (lf 974899) (lf 1946329093)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 3244303) (lf 6936696433977169445004)) (node (lf 88859811120685952352403462) (lf 6376104027) (lf 3514795) (lf 88859811120685952352403462))) (node (node (lf 1368199) (lf 20669939748) (lf 7047258153) (lf 16912924726)) (node (lf 30238650343447) (lf 175926223028256) (lf 8523800663) (lf 30238650343447)) (node (lf 1318945) (lf 6107603027) (lf 3424553) (lf 1318945)) (node (lf 92919941079177) (lf 123709890928845) (lf 3375473) (lf 92919941079177))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 9224444023324234498218) (lf 2064591)) (node (lf 1253401) (lf 55531042086981) (lf 16846250171) (lf 1253401)) (node (lf 2617548835) (lf 119311307530437) (lf 3522871) (lf 2617548835)) (node (lf 1417261) (lf 9371954918370892693662) (lf 3383707) (lf 1417261))) (node (node (lf 14027202705) (lf 9224218816401005428890) (lf 8523735147) (lf 16913317990)) (node (lf 7969822186296669536392) (lf 12175328519692063703106) (lf 1843393) (lf 7969822186296669536392)) (node (lf 3020201989) (lf 999917878962077846) (lf 3244363) (lf 3020201989)) (node (lf 16040452267) (lf 59930162274341) (lf 117657945423896) (lf 16040452267))))) (node (node (node (node (lf 1204357) (lf 35737416622125) (lf 128108474425541) (lf 92369446043676)) (node (lf 14161207443) (lf 139100906021037) (lf 131407411994799) (lf 14161207443)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 3252619) (lf 87421711769747)) (node (lf 125905692565667) (lf 5973385241) (lf 3473749) (lf 125905692565667))) (node (node (lf 11074084997) (lf 1466419) (lf 1044962122311188646) (lf 125355600674856)) (node (lf 117108257235091) (lf 106115691372703) (lf 811059) (lf 117108257235091)) (node (lf 2214846491) (lf 909391) (lf 3375385) (lf 2214846491)) (node (lf 127005875298467) (lf 16846151899) (lf 3506533) (lf 127005875298467))) (node (node (lf 1677860873) (lf 11437260579116744491030) (lf 15638257833) (lf 16913006656)) (node (lf 84022336846697872777953286) (lf 565315) (lf 1908953) (lf 84022336846697872777953286)) (node (lf 35736342700049) (lf 14295916691) (lf 3375413) (lf 35736342700049)) (node (lf 8560081976655523119240) (lf 139103053717709) (lf 3539313) (lf 8560081976655523119240))) (node (node (lf 1302673) (lf 12416639129) (lf 13429720636300764741676) (lf 15034138710)) (node (lf 10330573015638421438472) (lf 1026937276964839618) (lf 14093884496544902529118) (lf 10330573015638421438472)) (node (lf 11476983971) (lf 972894631594852500) (lf 3408193) (lf 11476983971)) (node (lf 6936768500368374268044) (lf 1859683) (lf 10469212167) (lf 6936768500368374268044)))) (node (node (node (lf 1335431) (lf 3288703017) (lf 1062975421309026468) (lf 10469629980)) (node (lf 1677893651) (lf 35738356244535) (lf 7449976913) (lf 1677893651)) (node (lf 102815008776339) (lf 14832771277) (lf 3416479) (lf 102815008776339)) (node (lf 125905692565637) (lf 15101272279) (lf 3424599) (lf 125905692565637))) (node (node (lf 13221798021) (lf 417811) (lf 7047274597) (lf 125355869110316)) (node (lf 117108257235077) (lf 140200551866543) (lf 2056403) (lf 117108257235077)) (node (lf 14966595743) (lf 1958095) (lf 3277083) (lf 14966595743)) (node (lf 8486322024707295297670) (lf 51133398294557) (lf 3424615) (lf 8486322024707295297670))) (node (node (lf 92918464454789) (lf 105015777091751) (lf 109412288176133265261609002) (lf 15301640259)) (node (lf 118207768879251) (lf 1728707) (lf 8523833451) (lf 118207768879251)) (node (lf 123705863954585) (lf 8043744303020015894674) (lf 3506485) (lf 123705863954585)) (node (lf 1400875) (lf 9298167940976811344076) (lf 3539315) (lf 1400875))) (node (node (lf 927837191354318982) (lf 11585104751532957909034) (lf 139104127590605) (lf 139652339056726)) (node (lf 119307280507017) (lf 1630279) (lf 14093884494345342271550) (lf 119307280507017)) (node (lf 2751766563) (lf 103367511432038939215151174) (lf 3547567) (lf 2751766563)) (node (lf 3288719399) (lf 15504023779) (lf 1695879) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 108203214782563847118798886) (lf 15033663516)) (node (lf 46731190542357) (lf 69823350956087) (lf 1007735) (lf 46731190542357)) (node (lf 51129505521691) (lf 13758931085) (lf 3547567) (lf 51129505521691)) (node (lf 56628003282983) (lf 15101272217) (lf 3244381) (lf 56628003282983))) (node (node (lf 319495) (lf 12282388627) (lf 7047274537) (lf 13087719478)) (node (lf 1237015) (lf 1581121) (lf 1728691) (lf 1237015)) (node (lf 12819095703) (lf 123159329751184) (lf 3260711) (lf 12819095703)) (node (lf 10920940892388331929608) (lf 123709890977949) (lf 3391851) (lf 10920940892388331929608))) (node (node (lf 756683911430455428) (lf 7010591510958326464662) (lf 16846282987) (lf 1835215)) (node (lf 118209782210711) (lf 6778691653) (lf 16980598971) (lf 118209782210711)) (node (lf 123705863905425) (lf 12544182333624451366932) (lf 3424567) (lf 123705863905425)) (node (lf 102816082649251) (lf 12913148743045081579550) (lf 3219847) (lf 102816082649251))) (node (node (lf 10805715081) (lf 9224227824150620029098) (lf 1067481769849749676) (lf 17047486590)) (node (lf 6789122479188201341064) (lf 12101532535098593296452) (lf 2089153) (lf 6789122479188201341064)) (node (lf 55528357437477) (lf 999917878962176198) (lf 3457353) (lf 55528357437477)) (node (lf 16040468655) (lf 15504007331) (lf 2064391) (lf 16040468655)))) (node (node (node (lf 2483134469) (lf 97318390276241) (lf 128108608413863) (lf 94569274638376)) (node (lf 5704491029) (lf 69823216705583) (lf 1007715) (lf 5704491029)) (node (lf 8117414157133615939732) (lf 8707854109071898083468) (lf 3326223) (lf 8117414157133615939732)) (node (lf 100616656707747) (lf 6376087579) (lf 3375461) (lf 100616656707747))) (node (node (lf 1630343) (lf 20669939732) (lf 7047258153) (lf 139650191573046)) (node (lf 47830836387863) (lf 1441187619047604256) (lf 8523800631) (lf 47830836387863)) (node (lf 35736342749213) (lf 5704933395) (lf 3457321) (lf 35736342749213)) (node (lf 101716168335497) (lf 139103322218709) (lf 3408241) (lf 101716168335497))) (node (node (lf 95118293049477) (lf 855785096552431766) (lf 1941613) (lf 17047347326)) (node (lf 10330320810210796666888) (lf 55531042021381) (lf 16846119099) (lf 10330320810210796666888)) (node (lf 2886000675) (lf 121510330785989) (lf 3359035) (lf 2886000675)) (node (lf 11068532859376786292772) (lf 9371950412022486253726) (lf 3408255) (lf 11068532859376786292772))) (node (node (lf 1204243) (lf 9224227823600260169882) (lf 8523735143) (lf 139653412798566)) (node (lf 7969822190145161576584) (lf 1794253) (lf 139654889996480) (lf 7969822190145161576584)) (node (lf 6778363941) (lf 1777753) (lf 3260747) (lf 6778363941)) (node (lf 12819226791) (lf 13134568226422340206660) (lf 15033630744) (lf 12819226791))))) (node (node (node (node (lf 1335429) (lf 35737416622121) (lf 1062977070778040516) (lf 100066027552796)) (node (lf 14161240211) (lf 139100906021021) (lf 1144045712696983758) (lf 14161240211)) (node (lf 102815008792731) (lf 1679437) (lf 3285391) (lf 102815008792731)) (node (lf 95119098552453) (lf 123709622509781) (lf 3490133) (lf 95119098552453))) (node (node (lf 13221568645) (lf 450611) (lf 1071984270166769830) (lf 126455112319016)) (node (lf 117108525670547) (lf 105015911309487) (lf 679987) (lf 117108525670547)) (node (lf 6375596055) (lf 1712335) (lf 3408153) (lf 6375596055)) (node (lf 127005875364007) (lf 14967070875) (lf 3539301) (lf 127005875364007))) (node (node (lf 2751602697) (lf 11437512784544503578662) (lf 15638241449) (lf 14227767363)) (node (lf 84023517546408279781031942) (lf 680003) (lf 1908921) (lf 84023517546408279781031942)) (node (lf 10625473221738958618640) (lf 14698602707) (lf 3391797) (lf 10625473221738958618640)) (node (lf 8560118005452542083208) (lf 121510330736797) (lf 3359091) (lf 8560118005452542083208))) (node (node (lf 1433745) (lf 12953526441) (lf 139104127639781) (lf 125358687682646)) (node (lf 101715094462613) (lf 954875284410613892) (lf 14093884496544902529086) (lf 101715094462613)) (node (lf 15235113123) (lf 990909030104334484) (lf 3440961) (lf 15235113123)) (node (lf 8707709976289488486540) (lf 6913040483) (lf 10470088732) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 4362477613) (lf 1062977070777794724) (lf 13892812828)) (node (lf 46730922074131) (lf 35738356244511) (lf 7449976881) (lf 46730922074131)) (node (lf 120409073868947) (lf 15906513101) (lf 3449251) (lf 120409073868947)) (node (lf 1368103) (lf 14564384921) (lf 3473751) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 3959873587) (lf 7047274597) (lf 126455380754476)) (node (lf 117108525670533) (lf 140200551866527) (lf 2056371) (lf 117108525670533)) (node (lf 10671579287) (lf 663629) (lf 3391773) (lf 10671579287)) (node (lf 1384489) (lf 51132995575837) (lf 3457383) (lf 1384489))) (node (node (lf 92919001325701) (lf 101717107859607) (lf 16040960235) (lf 2064451)) (node (lf 100615985504407) (lf 1859779) (lf 8523833435) (lf 100615985504407)) (node (lf 88521223381137) (lf 1744981) (lf 3522869) (lf 88521223381137)) (node (lf 102816082665643) (lf 1826911) (lf 3252619) (lf 102816082665643))) (node (node (lf 1187857) (lf 11585104751532957909018) (lf 139104127590573) (lf 15302656100)) (node (lf 119307280490633) (lf 6912925767) (lf 17114718399) (lf 119307280490633)) (node (lf 3020202019) (lf 103367511405016791359471638) (lf 3375433) (lf 3020202019)) (node (lf 7449468967) (lf 15772459235) (lf 1835015) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 4362477585) (lf 108203214755541699262988326) (lf 125354795368476)) (node (lf 1677893637) (lf 69823350956079) (lf 974947) (lf 1677893637)) (node (lf 10477894764999764770828) (lf 15906611405) (lf 3162383) (lf 10477894764999764770828)) (node (lf 56628540153895) (lf 1008925627905638552) (lf 3277149) (lf 56628540153895))) (node (node (lf 1122439) (lf 12550824099) (lf 7047274537) (lf 117659958689846)) (node (lf 30238247673875) (lf 1441187619047604256) (lf 137454121795762) (lf 30238247673875)) (node (lf 14966579351) (lf 1728595) (lf 3375401) (lf 14966579351)) (node (lf 10920940892388331913224) (lf 139103053766869) (lf 3195245) (lf 10920940892388331913224))) (node (node (lf 24740957921293) (lf 855785096552530086) (lf 16040943787) (lf 15301640271)) (node (lf 6715326495144419672198) (lf 5704818693) (lf 17114816747) (lf 6715326495144419672198)) (node (lf 8265006124671624773776) (lf 12544200348022960848916) (lf 3473719) (lf 8265006124671624773776)) (node (lf 129205167022243) (lf 123710025195735) (lf 3416479) (lf 129205167022243))) (node (node (lf 11879456905) (lf 9224227824150620029082) (lf 1135037413930401964) (lf 16913301604)) (node (lf 7969714099905612644488) (lf 12101532535097922191368) (lf 2072801) (lf 7969714099905612644488)) (node (lf 2751766533) (lf 999917878962176150) (lf 3490121) (lf 2751766533)) (node (lf 11745452199) (lf 15772442787) (lf 2064519) (lf 11745452199)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 127008828350631) (lf 100066832859176)) (node (lf 5704425477) (lf 106115691405487) (lf 1007699) (lf 5704425477)) (node (lf 8117414157133615939724) (lf 663631) (lf 3178773) (lf 8117414157133615939724)) (node (lf 127004935774371) (lf 14967087323) (lf 3391845) (lf 127004935774371))) (node (node (lf 1122313) (lf 169328146415636) (lf 860201) (lf 15033909306)) (node (lf 47832447000599) (lf 1441187619047604256) (lf 7986798679) (lf 47832447000599)) (node (lf 35736342749209) (lf 6107619411) (lf 3522857) (lf 35736342749209)) (node (lf 128104447402121) (lf 123709890928797) (lf 3441009) (lf 128104447402121))) (node (node (lf 112711552966797) (lf 855784546461073558) (lf 7315742821) (lf 117661971955796)) (node (lf 10330573015638421454868) (lf 125908377247941) (lf 1139548160517701820) (lf 10330573015638421454868)) (node (lf 6644097059) (lf 121510599237829) (lf 3522875) (lf 6644097059)) (node (lf 130303739125901) (lf 15101321437) (lf 3441023) (lf 130303739125901))) (node (node (lf 1543675923) (lf 106115557187757) (lf 8523735087) (lf 17047715966)) (node (lf 7969822190145161560200) (lf 1925325) (lf 3162371) (lf 7969822190145161560200)) (node (lf 6778298373) (lf 5973401685) (lf 3342667) (lf 6778298373)) (node (lf 16040452263) (lf 13134568226422340206628) (lf 126454038577176) (lf 16040452263))))))
set_option maxRecDepth 524288 in
private def p1954988 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf4165432984021a4a178c32905e10bce19482f2860b17ac182401380260c12004c009060900460088304802b192c00a45b78ca200522cdc63500291586305801486030c0400a42cb85960052166c2cd00290b261648014859f0b3c00a40018ac20002299c5cf0a6514062ea85008adb17542db453f8ada14fa2b9c5d10ae514262eb8508889b175c22645918b3616422bbc59b0aed16d62e185c08b5f170c2d745758b8615d2254c5cb0951146e2e684a88a131724254444d8b6a1132031c51b00c5000628480008d2713bc22784888a1b00cc3a24155801205521ecc4bd0d250cb611886ea83f70cb40fd43d588d61c1214dc2310a1909561188254833708bc14d4035806a066a062c0330189066601a819886670c8c1ea40c78066031a173c2c905cd015601b805480a700dc0294327864e0cca19ac3270669036601c80d881af00e406b41ab807606aa0d4c03b035106b601d81ac86570cac1ec434d859a0d32172c2c905c90ba616482e885d70b241754487865a121a244c32d0911122e196848a87f30b3c1fc43dd86560f721edc32b07b50bc616582f085e70b2c1794133865604ca3bac47d07ce1052276c00109da14823b9c22d045605dc28145018a0200023b8c04d0381157e2b6855e8bb709bc2a2855d8bb6157236ac0790da91dbe252823e8b8f176c2e3476d83a209d23b5c4db04e91da61bb84b108451d9e06a82588ecb001c059473f8e7e08f218cc3170632079a3b1c231050614c22e9c2310a63136c0e982748a2f0f4c1e88578895f018c28b85d30a6109e60c4840e84e709e425782728c5b05e43164761844e1c02152c32d0652109a151c2a5054601b23afc17d02e618923aec03b007a109a3adc33906dd1d6605a83cf06ed1d5e0c081d103c91d560e881688ea7016c0a781228ea30de41bd834707b11d3e1c683768d471a5429b457f847a1a8c1a942fb8afe0bea3a6c179087606da3a5c0e50d4b1a9411e474987920d8a0dec259037a097a369c25b04b207f436946d786720dfc16a83550dae0ff23a3c22704751d1605d80b70a091d0e0bc8741844e08fa390c2d50e411cfe25383528e7b147c29b46d18b1614f6368853c8e77067436344c3817e130c124473985de105a39bc21f043601b2294c5d10a51146628c80628e6b1a9407247338ac60aea398c2ef0e5f0f9c209472d8ace1554380472b80be07a2288c5110a791c2623987088e53068c12b468d8d1a06da29dc5d10a751c9e0db82bf0d1b1a3429d472581a6096a2bdc57b05f51c8e0a082ba8a5714f42e1852a8e430f9c1fe471f81a20de22d1c5110b461c7616a843908051c6e0c781b28e33098c12c471785aa1b3a38ac28b04ad1c4e1c2804901c91c4627b86748e1f098412c470d81320d52385c19d04ad15f616f840c8a0f0bec283857c8e13017c0f542b7856e1c1e34685288e0b0a140e981e882ab1bec0c581c70812102c189802705cd05360a681548e07034412d47018982065c123462f88560ff420183e702fa05e431784450c391bfe218819703651aa6250849b0d511a4e11386928d231a4415c46fd896e09f41a1812f0221162e04c82408a3f176c2c543a38746044227fc4470316071a050c001014213fc2e9851e8df7062c171840a8df30f5c1a383748def04ec15d46f5852a0ae22ecc5d90bb61512379c455096d1bc6114823a89db175428041fb889e122410081fb04e90e9e25e829508fa10d4341413382660e9c1ec44eb81320e1411e84a706a91256276849509d509b6268826c8ddf126c25084e88d171a2c11d46ed83fe07d40e4429b897a0a6c12446eb8a1a01b42c1c107055209da286c1cf054e09d2157c50d0b060d52156c2ad055e01b2374c1d104f5148e1e4834106c5142e26a84d90cfd0a8629182fb0a1615fa14fc29f05411b9e10c806c84ab068415382548dcb12c41b146c9839205840e545a98d9216a2371c6a306a91b861f684068dbf11bc204452f8bae14ba36ec2c10d831b3412045478a8e143436046db833a08cc12d46d9847e1a2c20042a1854201b236bc5a30b86161236ac1f30da704ac03646d18a22152a2a1c5c30a8516f62de859f8bae167a367c33906a915062eb85408d2f1a5c2cf46cd82a615922dcc0a501f516862e885a08a6b16e429a46a98d520ae2365c68f0a6d1b262ed85ba8aa3037c2a885db0a4915e603182fb0a3217542bc46c784ae096c09a80d88d8b0efc1b14693852a1a4c15c46c387261322360c56505811afe1a083788d53139c2d6c6a90bb1156e2e885ac8a2b14542ad46bd888e102235dc5db0bb11ae62d685d10bbd1ade26a84b68d6b11f424846b382820b02358c34106ed1abe2ef85558ba21552356c5df0b1b17442c646ab868612da354c5db0ac5153e28a854e8d4f0d041ba46a58a8e175c29346a38a261532350c0a5068a0d8a0aac15500d9171e2e384a88a3b018c285851c8d3f016c036469d82e608ea34dc2d106a9161e0bc823a8a27144c2c34699845208f234bc5d70ac91a562ed85a88d27091c348c5630d1f176c2a8468d8ba2159a282c00100c614042ea85188a07000428285028d17152c344c5c30b451a1e113823c8ad714542b546858bae160a2a4c00105f6140c2e7857a8a1f143c2a441538bae151a0a5c153029601b2181c30300291a0e0cb8415094a091a340c20f0571) (q (ReplayFast.packedGroup 6 0xea619b849f0f660ea20fec4d509ba1ed20fcc1f903fa05a21fdc179045a023411f433b86aa128c1fe408f87f6023c19d8354871703441c586be8edf0d841b182d101161dbc200481d81fe04a407d481b82e205fc10f85010123024411e48198712132240bc34107120d8a029c1c30392009402948158912019c02940d781ae0f7c1b14813894e0dba408c341071217ac35f80d7026e0d8c407c39f06552036177875a8d5f12f42128421031e11e435785c0901702ac1b44809888e1322403c44509911dfe3c4877f0845201610981b290071104264472d852a1cb423e82130d5120062d785848e6b024c0a0873504811ffe28c80630a02087c046823c8ffb10ec0bc81b28ff71b8c12046ad82d6090219fc33f07a212ec23e82ef0d590d6e1ad80bd096d1fe623f847b0af11fde2a7823a8d2f008c01481c6857b1a5c15e47f5888a109a368c4ef04020ac2320c23d0ee6090231ac6d10f7d15ce31a864085f3011c19882f90ae6124a3f9c47d052e06543bd86b908311fc603f80c485f310cc17782f88e5f10b425c847d0e5d1dd62168774880705e42014731897611f439847ef8a961fb628887be8fd70b9c23683110fd3137c25584088aa30fc4205840908da0b9a1bac5510b85035e1bc8375026e020406b47e78ef61d9e24e84128ea30dec1bc8751096a04e43b347e587da0bfc23387cd8f121f3420347e3896609623efc46f0fbd1f861b984248faf13343eb47df83121e223eec29704120afa3edc0470e991f661a083608faf133c2bc47d58ad60ae23e9c4a308251f461f984b68f9f02b41b2802701f51e460bc8790835310940b081a88f9b00b417346a58d4a037a3e5c6cd0479161e11385868f8b10f416a87c48f931b3434947c78132173a38dc5110e351c1e29f87068f8b0e14389c0990e251cb610982950e5a1bd23dcc7b909211f0e0e181c700ee014a3e0c5910b611efe10987068f7b06140c683028f770fb4212468d8d1a0b023dcc5b50ad11ede15d86cd0f5517ae1c486a68033025c36e82c1003217aa36bc1f70dad006e04b801b01ca149c0a98685047e007c386479b82fe08fa00dc01900361e6a3b6c2370ed91e7e11c810904ed131e25e809d098d1b5e0b281d8898f0a542e7448d844e0a5412442f585aa0f9c1c284bf05de1b5c19085810b0a1a542ba8413091a0bd204ac79f0c52111c33b82d5088a19ec1f386730856131c27d84f30c8a19fc25c847d02820e1404a84eb0aca16ac29382bb082a037c1458295031e02d412e863a89d7054c34284ea8f3f19cc27d86450a5b14b42948567051d1c4e0bc8713094a128c3cdc6e3047d1c560c787148e2705e43cf46cf8b5e155a359c02b05d117262e483110bad141625084e683ff075c0b440bd846608d416440b9817a02e428241a9884a10840ff81a88a5b02540a0871286430e04367431f863e0c84296857305f10a3e10986b2824b0a3c15d812504dd081e10382970571091e1088145058106461238191049106de0a2806282b706dc0ad81b4806b00d40da445f8f3606d2047c46108be0fec17d8001067a023c1aa47b58cb6004c00480110b6d1ece1e784e88f630a44328459780860514072439b83320d4c185839a8a6b0a442b0452d863e0c942494507859a0b3c25b430b86a60c2c1aa439b8a0e165c1d8429d858e0b141aa428d827e0a3c15d426d88de137a0ccc33b07360d4a0aec4d1053a11fc273410389a212f4146822f0576158c347855d0d76066c123826d04de1ebc27484e7016e02ec0f7815d073a040c0cc85350a591ebe14887868f5b13dc31147ab84521a4a3d4c67f0f4f13cc339479984261a6414887988f4b11f425c84e487d3117c1f483fe8f47134c23384de8f431b3411d472385221c8a3cfc4010b4e16942a78513047e129c386479d8e0e14e40a982408f37063c05a825e8f331b3415c41938012064a316c1730c5900c6019803101c1168e2d1854a8a7b14f40db47978d9a0aea3c6c78d06f11e560b986dc8f270a5c14c80628f230f9c21883fe8f1f050430a45bd8b7a12423c6c0d506560dd23c5c1fd03551e261f6844108111e1e268877a8f0b108421281ff09111e0e16884008d5b1394356836c8f030b54200477f88ba11e424845ad89a20a4415c85ad0ef51df61f684410dbd1dee25c847d09cd1de617884248ae715cc2df47778c8a1d1627d86728e0f012421f81b68d5f1abc27347058ac21bae2b281530d391a4e04c823c8ca3084c15c464b88c61c7231ac4f70c7d158610582b88327004c00885608323064c0c8460b89f213dc3214191832214322f6c40b08120c4c17345eb8e0e03922f4c175036d179e25e82468baf12b41b145d58cde05c4241c6490ca617bc28241c189060fcc22d40c9846206040ce825b04ae033c153806d00a208740e040a5814a032c06480f504aa014403645d183a21dac0094531847214c400845cf844e170c11e81530aa5173626e83a886030fbc25b427f847208dc180421f845608b4281421b84620aac26c8274821b09fc10d821f0b99032611c83450192043404445cd853e01b40838272821f043c2e5c23704f5172625683648b87089c12445c1844e091a087c4dd0602043c11c827a821f043c180436785920d9a196c283065900562f880148b6f17dc2db459b8bd2166a2b0c5e70ac10c162f683048597) (ReplayFast.packedGroup 6 0x18a4006800704fe1fdc33b81f90cc61f1430082eb03ce058411b8065063a004c2e885cb03821b54098831502460994312825b07ba03a41f1867280cb0f0c141800d000e09fc03284ef0ba10dce0fa848880cb0f0c14181e303a207a40c08629001a001c13f87f70cee07e433187c50c02079c086816302c208dc00781f3044601941b983150382004c277c3c10ce50dce10d8625069a1bb41b9842887870a0c26a84df0506074400681e303ce043426a81e9030208dc13a81f304f604c40b1816103f2001c13f87f7001e0f0c1e5801308b613bc15984b7069a189433786230cc21f142fe462584ca1c0a276c6ff0d961d82218c1b307fe063c1f2816885f313b43f841e3801a001c13f828300be078c2e84271833e10c210ec00d0eae087437341f983a20a0c11b800d0e560e4413884b1095a09d413d81e302620be40c08757043a07e403642f985060034003827f03a208dc395839104e212b413a81e30fee12c41df86250d3e13cc38382f88fef061415681e88e0f08dc0e8827504f604c400683dd0e0e1b540f983e300f601b2383c1d1046e079c0f28161053d0be61c8844909e6132427d86450c5219ec109867f0cd619dc17781790e620be42d987070c0115f60c284710af91cde10986228e571a7c339462586820e241384365887e10e431242ad88d20d9214fc4b703f610a41a086ec83c70744006800704fe0a0c11b805f00b6004c14f82ad07ee172c26d8131065a0acc0fc820103c6116a34fc00d000e09fc14184d50792137c2e4c47308d6004a1b2c47100250c560f9810d056509c60e8800d000e09fc14182370b9209c40c283f103f20c5416f801308d2172c0f481310d3d0c561f8818506c210341e38469002509c62e481d1001a001c13f828306ca09c41b083c70232172c009427183a20a0c11b800d000e0ba41898311062a1cac0f381630daa047c13884b68b930744006800704fe0a0c3b685d104e613542e483c700be041c055836106260b7c39581e702d6060439b86450c52180433b843f0f7e14e40a9859f0edd1b7604981410db91e8611387a10de91fce1c786ec8b0f0ae436685868dd30474090807300c1026e04d821e84ff0a0c08584dd04fe1ba2047c0990f36023c11f476b88fa16f21a9c33706a51d560bd821e8bd3042c08f45cb89b6172a229c4530ed512be0bb816d0a05051e25781468b9b11c4206448d88f60852218c23707ea06043aa4417887a17a21cdc5150b4d0c8e25e848c85f30f9c13482650c5218ec0bc84310982089c0cb84170fee16ca14ec10b0b99085614e8322814b085417c400b80160292064c00d01910a8e22282a283ff0fdc0ff432386460e6a3f5c4b90fe50be621f82f883e312fc0f842d9858a0b621d4c49907511a0e3f582ea864b0c943fc40b989821a0a019c0330171145e1918516814b098405247bb897e1eea369c4b1105d15460038550867f133c19f42f588660bd2064c2610191174611b85d08887070c36942a384c60a8a0c9c44303251c2e006870a8e6310b4398469b843a1a6a390c42f0e41135e1318806806f098c01b41ff846e07fa0e0c4d703811de601d877883fb136c0fe42f3807a0bca0d5c1650355169621a88048a37130c28a851a8aef20041aa41f186fe0bbc19c83e7085e0b54200859d0b4a147c2bb851306de0bdc1aa80b5007e022c07d41ad809e13fc0e581f1035920d60e9827a90670ecc1dd80128d4b0e0c35247d387220b9a3e6c43305de1eee28f86950fa60dba3b8c1a309451b1e23781ea8d37061c3b844a388861eea22ac3e509461a6c205408f82e2023a203c425084e12cc042835b83861b1a17fc3ed08421e1417f844f0f990bc61f6839705e210843c28455089e101c171835a906308c40d082a704ad20be1b0836300560204167482d82fa118c40f482b8bd61e3417e839f0d67205c359836090530fd40cf84228e17003c38542a38546132239cc283021204822a4c42f07ce1ce216cc2d305b2152209ac25b026a095a413c34d096d1cee01c803b04b90d961b2836306220ba20e1c0390076096a03bc1c300ee0882012c1c3004a0722385c2330e75013610e804d030e072a2d4c2330e1503662d484908107020c06c448189720a5c24084e6904b08840e548238b3e207a410c60b0ce5207e1f3842d07fd1ece25c8774825f0f9c216841481b304bc06c47978466069412d402381f2008c07e4779883a0bca3aec79704811c9611982ca8da31f143374077838601dc0e340378346111401b86d104ae097425980390ef11b4622286d10346080430786f3884a1bb601e82f08c1f068c30746d1834611143fa875d05e1021611a8257040213bc12d80850c1e0dce3798488806f068c01b82c3846a1c9201bc44509920a8c0d18037038e072437681a30c1e10941b9825b04ba08cc11882c305961b440c380650441183e25983f304ae13bc24442a3834611143fa842306e612cc12d419387da062c0c182cb084900de22284c9071a0e3c1c481a3054a00dc0c9837304b60974119823105160b2c2b9804d054617f432186610f1e1eda0c9c0370346111415287f5084a12ac25983f504b6095c28381350402013403640878c1e064a016c23107da110421287850842069426d844f08ae12dc3c4840704fa021c01682cc89cb156c2ef85b10b2212ec1b6849f09c9))) (q (q (ReplayFast.packedGroup 6 0x205c045802b002a08cc1fa84b709aa1e6431f427389ee198440b8245014e1852138c7150ca1099e339838d0cd5092e1d584990936099c27b82450c360efc125866284cf0eac24c849b0ce6091430a83c90cc2092e04c83850afd091624d80930f960a3a111c4d509bd021e1e483b7078a021a10ec66b102e198a10dc465092107fe14882ba83f708c412d41f585aa1c320f3c44504d21b0a0f2c2630991078e14281ea83c3139c24783fc83bb085c16041d7817e1f1a0eac2ef06d9074614586f6838308243ff409b813609020dec65b09ee19520cac6a90dd60ae2000c00108c20bea0c1c7730b15059e01f880906fa038c05a81bc82c3089c14a85e680ef082c0b981dc80a70584305816100a6060c27082b509aa0a1c27b823702ce137c1e5865500ee0fdc0eb845b02d209d2083c3f1020d059e27b865502cd05a6100848a82cf0ad40b4807708ce00340b34169801a0a1c26a83cb09ee137c23681678cde19c40b2c47d0c5602c6107816880ef003414384d5046e001c007801302160ee413d84df0dd205940ea816708ea01dc35582690161060e0b084d5046e0704006819509e219e41f88183088e1024236846700261aac2a841c189e219720cac16100a60654278867c832b05840ca81c109e218cc0cec227105a05f43454195833a06520e0c4f10c79065611b826304ae0a2c1558633041e20b43ea85a682c3014c33d865b001a058414086450f5218c4107847d02d219dc1f88183088e1024205831308ee07fc0c7819d07b218ea0b4c46302d1058632d800d0c62014c33d823702c212ac1f881670cee09d43bb882d0b4e153c0be8463041e1d1c31d82ab0cfe11f40b441618cb6003431880530cf608dc0b086770306111c204840b062611dc22981ff0516063c0ce863b09821d14322820f0d2217020b0c77700a619ec32d800d0c6220b42d3854f02fa08dc15a87470c76098c0ce8257055619141078161000e19fc23e81690cee060c22388090812102c27e83130fa505a6416842d0b7901de0c1844700ed058622e84630cee041e0c186bc80a70fd4138819f088a0a94211805302c2098c08386310c8a18ec10782370ce613cc33f87a102d605a40ff81d50911041e1fa823709aa12dc278828709aa08dc083416180a60fd40cf8445084a108c1528237001e058426a8287099212dc3f9837109e20d6c083c1fb020d058e40c86ec82c3067c1fa8445084a19cc09884c8826b04d4418806c82630e34376405384ce0fd40cf8445084a108c11b84f509921fcc0988371096e136c0e0837300ce014a098c3f5033e1bca083c3f5046e12b426f83a10796004c0eb85cb08b6121413a81070565047e22484c882331dac40f410d8d9a1a1a07bc24b0936091203dc6850b3e0cea032c049070a06d429580e080ab0a542c3400d801a001c13f80650b921d14141823703a2043402a8275001a001c13f80650b92078c03d81e502d61d5c3fb81f90cc6117409d828b0c5219141098677057a1c7202ac283046e0744086827b04ea04c4006800704fe01942e481e300f61d5c0f2816302c205ac0fc866308ba1fdc0ca83190232004c1e6844f09e618a432282130cee19fc0f0867b03ce10a431d82b3023e019c04c80550dda180438e838f0b3a03dc0f4c68f016a0c8a0f3c4290dda1f14312860083c310ec3b58790832b0a0c11b81d1021a078c03d81e502c605840b58757001a001c13f80650b921fdc0fc866308ba003c091808b0162047c3128826823f18a433b863b0b461d0a086c00d000e09fc03285c90c8a074414181e300f607943fb86770eae18a40b081f9001e132c26c81fd0a160c64187810d020e047c091808b01620654339839507c5065611b83cf07ba189431d81e7097a1d0c2ec84e8823f0a0c0f181f9001a001c13f80650b92074403d87570c521fdc33b8663032a0544339410d800e003c08f81210162054427e407b800e0a0c006827f03a2078c3fb80650b92117411b810d03c201ec314821d020e09cc13d86d503fa0c5c08f407b8c8a080c33b828300f5079e14582950a161db203dc43b03a208dc0bc807b03ce06cc218818f0b4205a42df83f50cf6086c35a867e83cf05e429b85390d1e167c3c883ff0cf60f9424b8169031e06942e0863a80f705e40e8823705161db4255850b02d20a540c7863b0ffa069429c88230cf501960fc8283001a001c13f81d103c61fdc11b81e903ce05ac0b08181040604341e186630cee18a432280650cf607d410d867f044618ec03d828b04ae09940cac7c50c0101ee006800704fe074414181e303d205ac3fb8677030218a41f3843b03f2198c03d859d0f0101ee14181e303a207a40b581e704060034003827f0fee19dc0c08629021a191411b821b0cfe088c31d84b908fa193c2fa81630d2a1aec097877b092a065426584cd079e09d4196845b0daa01bc03d8013060e145c3358673071a0f041f14223852a13b210dc4d9043507d633d820303ea122c0e0821b843609d431d828b09d9070626d84d9091101961e1828303c607440f481810c5200340f3810d0c8a001c13f87f70cee07e4331816302c208dc3e2860100ca01ec193833504460c340a8839503ea07cc09184290eda022c37684ad0996142c312863b097a0a543a185450d1e1aec19180e98eb213a2032c3c30506078c0e881e90302) (ReplayFast.packedGroup 6 0x27426a83390c4619c4230862b050a09b40d5873707560a2c23e86a90afd11c626a828703560a2c311867108c218ac0068465016a11f432887bb0ac5119611881fb0f160962230c231041605cc23085610516096412b80b5031e1d6c39e81b288c3158c2b3851f0a761d6c0d980b5031e07ea206c1530d0a1cfa1e6c20b081907de1e687ae835708c413a825703ee06aa221c1d308b510c6153825d03ee09d2214c3b9023908461088792880f04f40a1806287e712bc04d4359850a09b204dc09b04750b3e1db83c506b20b0c25b83050012004c00882ce80cf019c2034373884a109c1f9837280cf09840d187f3088a019a203c38f080e0e4c3f9837d0cca188c33086150672027421182810cdd108e0bc82d50ff5101e203864307c719d4311867305120a1c31583e30ae5101e33a83930fe6188c321867302730994140866f02f20c6409c857286331ec436686f0827305e43308231038604e431584070c960a2c18c85a6879b178c2b587b0869b03ac1e6413989aa08c400682a3069a028c09c434d80b6053c00684d50ea6046c1dc83cb02120d3428382c30011107605180a90b6d103615c85630aca1aec0a986ef0d39101e26a82310f3e0e5c12b827502161b5c1a682c287ff082c3ca43e382e61bc4366853487c3048c01783cb05c90f7607983cd829e0af2161c4d30fa104860698121058507ae23981ea84670c1411943358cfe12f431d4021804213e43a2430d8cfe12ec335429383121b7a100c29304120ae20aac3c9101504e6054850680430084279802109e219ca010c02102aa04e427b867e82ab12f41878139861a19d2010c021040204e40aa80fd872a135c068826303ca0bcc38f837b096a0f8431281bf01f905561ca84d7066904e6100815507ba04e4222838d03c90806131815504020ffc1c7838781a20c1c0f282a5888a0bca100c263066a11140d1813909ae1fcc033c425084e12cc12b82010c1d008619682a5097219ec1c38021054a0f341ca84bb0cd6200c0688066855703441f1881880cf18a433b8067087e05e41a082ab07be1d3a1e6c1550c010e1e152815504ca180218cc56b0ca10a9627b80208273180c25d85fa824310741834021804213f2033c4970936198c206867680430f340aa82a500420f7419a838f023d008615283cd07fe101c1c780d109920c1c20e862504ba07ec25a83870ae60ddc099813905620cac033839f0046055c4108675093602a407c80fb027600840ff81210aca0a240a98318881b05e421d823b0a961a243c044078cca12ec33a43e386820e2c3e7841d070e189217fc0ab07921d4c15142a5879a05541f1880308820a9417f83ff82aa17f21f1c3dd066a0e3c06882f3060d0cd619a84b9097619a21eec603097217fa17fc7f305fd0a964018393054906f61a081bc879b055413285fc878f022c04986c50c350c561d983148787119c20643a18966068c2128025070d05660d0806c82530474090812900e605621cbc28704ed0e1e11a8724862b0eec1c383150012004416586a686e30e1c16f87d885c70044004801300290b7e17182df060a004400982c886bb0fc425b4245878e091201ec039007a0de218cc31904750cd619a867c868f0fb40c4840a866b12fc336415582aa0cb618e83278e2219fa18ec4f10f4d07d61c281f486331d7c316861c862f12c41ae840c837b0a241e484df02c60d8423982e8826b06f409a42ad837a0ab218ac1bd106500360de800c83f306f40fc4307837a1d42004c1bd001100460de8010801706f400540c9837a0322009c1bd00250b860de86d4857b06f4221414d837a0532151c1bd065901b60de806c829706f40a54245815e0b841b44233837a174c29880090a0d064e1e7849482c70d84015836282ab055425e82bd097618dc1c6863882ab0af425d84b902aa19a41c6867082ab0af411984bb01b605541c681310c42098c22281a3080d055606d82bd062a098c22281a302c60df433081930586055412285730132126434c854d0cde144c0fa42458346098c1518445046220c4307824483270af418a8263088a036c0d18163072d05561f6819302aa1f0a0b1c38902c6101a15ec4bd057a0c3c25e82bd0c710bee10785470d250af625c82bd060e12e433882bd85f60af218ac2330c450c3e27b863a861b12f431c430789ee19ea17dc23309ee0bec222862885f70794178c4f70c510af611982bd088a188a175c28504450af611981e50c450aae1c48341092e126c40b836101160b4436c42a587da1104401881902c60bc4125c03b084908ce12584fb04662082127c7c50ced092e119860b0c8909163f0825a846712ec25e84b9049608cc339866b0cf618ec13382450c36093c155828f8116026410e424f842605ac0bc81730cee18c440183ed08821e2422e846908e21ed41eb83470e9e0a741278573087e108c3d884790f7108ce12584b9046613dc338423389761384119828f054a1f6427b866101321b441f68441081605ac155c49b0fde08fa152c4bb04fd0a3e147838d071219843e2866f07da1104205816b0c690a3e33281310722197c3e286670503110417f4233897608cc13fc4f70cc908ce25e823304e713dc31c423385a2138411984f7069e126402487c5070a10fc337870d07da11043f285850f0a15d417682f6846709cc27b86610682)) (q (ReplayFast.packedGroup 6 0x188c0028639014619c431c86230c861cdc082862b052a02c4311846f07da04d43c4816b030a06343768319002a0d0431f82390d6d041611382950e0902e605c84fc81470a5405140b98c86001405c866f0c4618e414a87370b0d02e60028104814702e405141058c86188c31c8295044e1c14315846f020a19c422087890dc205ac0c682e706320c44175863e832b205c17985eb06f204dc407418b847212da074c68f0d7603a42e1415583f20a0c25a84ad06860d141668275048a074c00440698ac60ae2015c15509aa0a1c1e484df062601a41a1802b08d60c120b2c31308e900ae034802b03f201e41a182cd08e611ac004415789a203a40cd414987ea04e611b86b6826b11041f681a90f0a119c3c4412b8aa617742e185c109ce02d40c784790ed1041605c8104824f0c943eb84e68237125427484cf064902e608d80b909421c0205cc47d086a1dec08d86b90171046e2aa85df0aae16bc0cb8435082a1dea051c29508fa12542f185e10a2a16bc1d3407989aa0a1c051823902121e7c13d81d3039e01e408d811d00be0ee400841218472042441a8010820b04143b0410d89aa0a1c13683b9079601740c683d50011041623e85550bbe125207dc09d01eb043415d40b18b0e19ba03fc421084e0f940c783fd0736170203cc12b056501d6085842880c3048c26f831b00c101ce23c818f084d014602e83e0800b19d4321800500ea135c130803b1012090c32485ef0cde19c407a866500e600fc02880790cc21b0c0df81050ab6177c3d7863f046204d203cc2ef085e036c19c837f05aa07c417b817102fe15bc2b8851f0d0a1d6c1b68355024e01fc17c4073800a01d426b80f50cca0984404866f0ce200ec03c86c3085613f408281650ab6177c3d7863f019202c40398015019616e2039c0ad103a01ca058c28509aa0bfa03cc66109ae03d433282610ce20dfc2648105029216cc045856b0162027430a407388fa0f9c056818701fe055c03c80730d3600bc0c782d1025e16ac2ad859f0bbe0ff43d7845d03c615ca07ac261070d031615284c8816317c4130881d01fe04ec0a781ff00da20c431f406b88fa02c2034c0ab0e9100ee01c803b00d201ac39d81fb056101d627e86230c86001413284c9085617c42f786490ca6031433280f5100619bc0bc83190c7e135409080750c2a04e4315828501f60a2c32885630aca1aec0a9859f04760fa4252822b045a1bbc20083d105b104e611881790426118c09c825904ae032c0c7841b0ffa1bf429c81cd0a8201da09cc21305160a9c1548651032a0f34036856508fe0f4c03781530136018a07dc23104ca03ea090c6ed0cca188c330833906fe108c04e861507c604e207ac62304ca084c264842b0ce2112423e82ef03ee18fc11880f50cc20484315815982e606541458257031e1694351841882431354142846f04da0a6c1db83c509160b8c0e983ef08b503d633882ef06fe19c431181f7035618fa062c64304ca001426480f5018a0bca088c2310546012c2834075850e01d207dc25704b209dc20d80cb019e1aac088407584ca08c40e184d5100602ac1e481550b060d8c372822300ea0d0c189829f05d2094c2298008805702ac015400f801e1d92062c265000a034409080f5018a1de4011825d04b607ec14584b50ae60ddc26883cf09d2178c2b581d081eb0994068830681db15ac2a7809081b305cc3608560818b03441838797059500a61a782c300520d8a048c07d07e608b4048407d840e101c15d8211058101d611880fb01f210c403a806c80cf034407d80f900ea0af2015c3c90512175c26f4029810e1842002c675086e098403386710c8603b436d838f0cca0e4c330833905de1924329837d0486036c002808b01de12140a4843308fa0cfc0c5866f005201f405940298d2e00a4015818f0396103c20c820308ba0362002c3930cc210dc13080670ce2190c07686db071e199419c82ef0be21924329837d0486036c0028615013a0524219847d067e062c33780f5002a01f603e823504b609640c7828b083216ac2d8855b09ca1a142c885df07a60c2c3ad84e7018a133415040f584c2013c0ac80f483170ce416a85770e61056627f818b0342072c11082e10fc5052619c8447020a19bc2d582d5055d03b61c7866505de0e4c33085ef0c9209841be80b5019603b43ad858f0b1a16bc2da85df020a0524101843308fa104c249849d07d60cc419784810a2e1e920a4c6c90392072c00a818f031615243374105888e1cc43374005872619841c78665067217c40338671086e09841288149000a08d41a6825b04b203d40c781a1037e06ec03682a9020a18fc04484d1045212c42f6866f07ce05642a44149886e098436d83930cc20e3c332833900ce19c400a8255009e18fc0a484d10452111c33781f387ce1cc40acc5af0951052613080f504a20f740a481f302b1088622381cb00f213f4149822084ab0984128823104aa11c415481c300d9081615d82b900e208140a344858152121223bc25108ed1216051801488ef0524036447184621c3a1b3c2cd06cd0946028814f01e9056639d815904b907ce1188251056207cc0e44415893a138c20a44378c86019c33a86730ce210dc2b987370b5910de3118671086e0e3c33282ef0726198419c826506fa11c430a809d084619bc0d5c4710c2a) (ReplayFast.packedGroup 6 0xc2419883eb0af102ee23e843301630dfc177875b0f82106204fc17508c60462044c37f1019017e08481290e72022402f84ad0696048203bc2b509c20d3c00b406f8692034c1bb401f8796007a02bc44708de09e200ec1890039007e23684de802f005c321401d888e11bc3f4401b888e027a00bc4fd0cc2000c2fe8017003a0a14144863f0522006a00ec0990c56083c00e8573050e18543c7801b0dba0bec1ff82c105160a5414c829702d605bc0be817b044a08b431185670c7219bc24182630a52111c037883102ce209200ec7ab0522143c2b38680802f000c2fe801705160a5414886390ae608c426a827704ea04040e6801f017218543c78385013217bc3248653003a159429382c101be1cdc05a8718803b02642978153081a045c349858b07560eb41d7801d09421294115822d09be140c22e80c0803f0a2c14a8639052215cc26a823104ee040414b8299013218ac107801f0c2a1e3c36e82fb058205bc0bd822d0aca120c2978057022d007e315820f070a0a442b984d505160a5431c823104ee042c3158275039a02642f786490ca6007c2b282c1028a1e4c058854d0a96144c2a180bb0dae0b8c12b83cb04c6137c311845d00ed02ee26a827508a6116411184b707560d4a058c6930eaa162a00fc09902a610342c583ab02fa137c337846708da0b8a00bc0030bfa02642f786490ca6006c00b863f0f561edc26882290a8a15342878145027e157435d85130ace09bc3c3815d09d20ae4340839d0ce2147439b862b024e1f7c2cc866f06660b6c190401b8c2a1e3c07d82bb0c72158c2b286bb02a61a4c2c584a102d61dec33880370c4605cc0bc862b0efa19ba00bc3850226135400d862b0166007c2b285530b56149c2ee8016803f044c04c85ef0c92054c342840d0d26162c253822b045a05ac386830b01d6007c1cc85030b2a0ec200dc099041e1a042b185650d76054c3428693094e1bbc24686a8802f185426a80b30be202c431c8227064602dc05d801b0276051400b83b90216031406684de802f135400685f10c92194c171812101860c0c31180170321006e11384d5013217bc32486530fba0afc39b821701860e641dc810b0752049c136830b003617542c4854f0e81030e26a800d0be20b8c09080eb030e0c0a058c61509aa02cc00680990be217bc3248231054601bc02d80c3027604fc06282e3024203ac225830302d6063400b81870cde188c21d871305b6046c077854d0a2608540cc849f016103be11f83fb094208ac273847f090503ae26a800d0be20b8c09083d500ba0c0a066c05d03be043a062c3b90bd1030e15f80df04061cdc05a826304b6063c0d1867108fa04bc33781890d8d03062bd847b089902e626a80b3001a08c43b18397021608ca059c3cb08e6137a058c32509cd026e24a8071893e133410a402b858e0b14323870d0bf1000e0018674800b11141fa8104800713f40018643000a18e414a85ef0c92194c058839304d2079c03186710cca10cc17780610a8a158c340862b101219bc39880710ab618542ef802b0f5e18fa038c2b9057608040388079827a0142030c47d0d2a1aec3f340078302067c0e24003800a02c40018269100e19c433086430c720a542f7865301b6089c003863f004713443d785ad0bc6085c104856b0a9e157c15d823d024a0312003c0050c72190c11386610162000c13488070ce211f414a85ef0c92194c0038615013a131c07d823d016a04ec0a1813d0a8a153428780f900461aec28985670166139c10080cd093e1f5c332837f0615001e13488070ce218e4003862b033a2024337400780a617c403c80b90029000e00286390c86089c330838f0cca02c4134837d052a000c31f8061011603bc11e85450a9a143c34785130ace058438b82b9031e19bc10184470391000e31c82270cc20e3c332833906fa0a5426880030c2a027407d857f047a04542ed400389a218e41138661071e199419c87f3052a044c04d862b0512000c003866f05aa10e40f98671088a1abc1f285090b8e15942ee859d03c20ae2003c44708de06240a7400385121fcc0038003030e0a04060409b89a218e411382950bde194c06d809b0e8e05f433782810ce2083c2d640c1888e09a40d6409b8a8a143c2ae8567024a0812030c0050c72190c1138661071e199419c837d052a17bc324865300c2185404e84c701f615fc11e80c10186050c1d785450a9a143c34785130ace05841aa82b903da0b5c24187d702be171a030c0050162135433086430c720a1c0308079001a026a030c38f0cca0ce4134837d052a18ac07584c50d02083c2b1856507b21a3c0a9818f0b861d1c05a816b04a2071c078804f00c103ae1d583b907960b8c340856502a61a143a3835102d605f4168866f07de0f0a062c09d028d026e00a810d0005018e06283410bd61afc404813706560bf41db86b280a31464031881b0135000e054805101d6000a05cc1870171065e2b18680829f1a0c20740038152000a04fc3ef08ce1022017c09f05ba1b8c01740f3866e127c0744051809e061c028402f813e1e6a001c187009e0174017800300a203cc23b82e504321c2203ac28700e904d61348808819b09a41a480cd09920a941bc4105833e109205cc28904d2202402780a900ba207407f802f029e01b410c81eb05c902c633980b90c86)))) (q (q (ReplayFast.packedGroup 6 0xa017c08b005d02c630084f70bf900b6125802c8153008400040a3897a1a3c35d85050985027e0458074804f0834013408f84ca023a011c4bd0045027601080e880c312e403040638712018a04dc4bf0f9902660108374812b00842e74091850e02e2047c38f0555022614480b280ff13541cb407b87e215f201cc0390da501de01085c280e300842e04031894208f2015c22b0135003e0a28217057d000603b84f709c201dc007800100fe036c015867b012a18ec14a8099088e0d3c34381d705021bb42a2854d0a1e099c1c280f30a26159c386868105a20d1c318402b80ee13dc007807f0062098c20882f300ee11f431d829500560e3404c87c70d0e02d42a2837b0d76064a018c07f001e0004223807700f601c4015c3850132036c0078001088e0d3c23e84330cd60ce4177833f00c214942b185810b7600c4340870d00560c2c16886590c620624207845508ba104c248855b09ca085c10485df07a6049a038c0770002003c223807b052a19ac038863a80ff003c04880770002003c075860080f70e342644071801e098c14582910ae608c405d825880cf167c317400180ce000201ac45107f100be14a80350d0d008e34786bb01ee139c0c784790fe9000600085730cee0a44268800f00ee138401180db0f56151435d87af0cf6025403d863a8047003c03b85f50cb218041ca82690046201c33d40018cee003c03b84e10112036c2fa864f0cb2027c038867b012a18ec03d849d093e1334267822701320e1416a843903ea00bc2c085890b0a1a3c2a78689049208fc1fe80b702e2000203dc00f088a01dc11380990cb2193c2fa838505aa10e404e84e709d211e41e7807b00fe023c2a9812b098619aa047c1530d0a023a03fc13104ce108419c83e50a3501ee03f81310dda01ec095409584c6030a038c09f0cb2193c2fa800f08fa10b40358631012a18ec0518071013a1252038c49f08220f3c03882670cd60bcc0fa837b03d21602038c22701320e0405f84c3098e154c3428070814710b432c864f0bea02743bd4095885a11f404c85f70cb2193c2fa8263070a0bd4133866b03ca025430d800d013a1dec24a84cb079e01c4151806f0b0216dc34a869b031e1dd204ec2d5070a02642f185dd0a9e1a142cf81f5013a0cea04fc6590c9e17d4007828b052a18ec131823104ae063c0d1867b0eea16cc2d5854f0d0a167c1c281f50e420276253808e8137087c3ff806503b902260078089012309a43004089801e01dc2fa864f0cb218041ca88070cf611f4216806b0c62022400880910c350046006841d02a20a0c07f804f002216da048c09d00f216242f1877b0942127c26684cf047a143c2b382b90576085c104813d0af20b6c1d7835680f315ac2a782b90576085c10480788113003c03b8395100e19ec14582950c7608c407e825904ae19ac05a818f0161019e27b807680871dec35c8730801f01dc27b800e807f084c2b5853f01da1f6c062403581d21512007c00f0c5200fc01a824f08820fb432880430aca05ac20582d109d5019609f81b680871944366858a806b00fc314800f05320a5404c86590c9e17d401a85650ace054c29486930b160224115822d02ee1e4c28081450086165c29080dd0702031a01ac5f50cb2193c14a82970426104412387930a6602242a58511087e01240ad8034807f18a4007860100ee012c10986510ac615942b4868f02a616d401f867701de11041f682650c761d1c2e0816b031e06c43bf403f8ca2159c29d856502a60e5410981790b0e1d34120863b007e022c04e826501fe054430d404b872a084c2fb86590c9e17d41458291052a15cc31d82650462095c0778259031e069c0d28677019e032c3fe814d0b6e01b429c853b0096054c2b380ff012202a430d40118212004408e400f801e18a42fa864f0cb219ec10980a30c7609942d686010ae608c423e821300ca0ae435487c880cb026423e843504260a2c14b829900ce1e4c044854b0b6a124424983090fae0192044c1830d25019e0a282470086159c294853b08be0372032c213086a11f404c829705321e740b6817702f205cc3c985190ada12bc10f87ff067a15142a585c70b6a0fac10d4011876a0f0409084db0021003e00786290cf6028c31d400f8c5219ec0078213086a11f42d68573046202641c2804900ce044c07d8631001a119405a806501c2063c292852704ae1aec342828b01361dea033c52d0c35009e21a809e801f003c314402384520a44011400f81e2138415a803b00ee18042fa864f0cb219ec1ca8213086a16b42b98231001e019c335837f05de1184318808901da186c0a8800d01f203fc06581110b6e12ac0fe818d004e1732062c213040e19441608299028d0226177847d086a164c2d985c50ece0312007c2310116003c20e800d01f618c2007c67b0cb2193c2fa834f0c3603b42c98089001e1192044c0b501a2022433540fb841603640b9828b0482095c38d854a81e318a403b86010cf619dc1ca8179063215cc11880f100ce07c433540f18462022c0bc82410a8a143c34a856704e21dd205dc257016a063c05d40ef872a200a075c395101103361ca84f7100619ea062c21306fe0bbc06283d30fd60302062c33906fe0752061c1a3088a135c1c681310fea0dcc04283a106b50306177847d08660cfc24984910826) (q (ReplayFast.packedGroup 6 0xd0405082f307da1bec0518573011e158c39186810dea186c318820300a2041c414800708d22052006c001002202a43318391088e079431d82950006138419a86ed0cd60e0c05f80410cf60bbc006802b0ae61514117819b0ab216441b7833700d10106223839107da201c2518785084206e4020400d87060bbc0064069878e08f2006c0a90cc60e4422381e50c760a5427083350056158c340800d0c61004605486630722000400180db056a18a4008863b0e5a19ec1358802802302a433183910002000c04d8573046201a400882f307da01c2008c3410df200441dd87b503fa0c02008c01100b901a627086ed061a01a4335409b84260a440fb82b90cf601f62b385690a7616d401840698152198c1c884e1013601a433d844107da01f44014069887e084c177806100d1026e1c1843f042601242fa864f0cb213841458299052e00b433d847d014a1e4c05887bf02b605dc2578033011a026c29280e0816314dc29d86950b7e0302056c341007a1afc2f5878d01a60e7c1d287d902c60b2405e835c81030d0401e823105e6065435f85eb0f1a02041cf84dd0fb2058c25b83f10591028e3768071047208dc1654053800a1e142cd84db00a502861c8834101ae17aa03ec425049a00b2038c341096e136c00883df062900b61f68441005901761a086f906020dc202dc433087e189a029c345031500ae05f802a8063084c1f68441009210fc3df81b502d6063c3bf402b8d1e147c038400f8282024c39a874b01ca05dc03e40018ce6016c31486770002000c029817f02e200ac2b98629001e18ec148864f0cb2008402a861b077e040c09f81450062151434786bb00ee05742864031852217d432786590d321ffc147847f0402028c2b1400f89a20a441c885f50c9e196426b80a10cf6178c2b5854f0b5a003c14681c0805719dc000805b0c52014c0be86310722000c01580310c76003611385f700aa186c1df800d0506013c1a283410b6e19ac057805d0986048c347813b0e6501560a0809301e900c61c885f50c9e196402a861b0282024c03c82bb0bc615940508153006100ae029817d0c6205fc1c885f50c9e19642fb800305160a5414c8297016218ec30d80370462098c049867b04ae063c3d985b30ad6153c015823c80a70e4400180530ae60a4426882290de2151434786bb014218ec261866b06820272050c39109ae1dec33d4053872217dc056863b052a089c050861b0e8e151434784c30cd60d04029805081430a5405040ad872208c413184d70cf601ac31880550c36024c05082410516151412b8695031e1eca02dc6770002016c339404f809e0d8a02dc43d02f2000c1c8805b0cd60d0410987bf0dba14e430d81530b3e0efc3b7405b8722000c02481790bee0e0c39a861b077e02b4058805b00aa18ec11384c30fda155a02dc179063215ca02ac3bf0bee0154006828305520a9c028814b00da0d1402d85b7015e048a058c28b052201542b940ad887a05e4318820b082e14e40a9859f048208ec04584a50f060da2055c29700661e4c10f86a480fb14a410f856700f901560aa8054814f029c057801481430504049875c811f1aec347815680f70adc071407384161a32038c813098501560068051877e1b14027c36102c6029c164404b87120d04415403f87061992000c0210002198a009c0bf0d1e028c03980f6801713541ac400389c20ad405880b3001604d400580b7056a138405880210006004c01f82f1056a0084270800309ee0ad427080b30426008427082b50006012c33d863b08820fb414a86f507be158c347807100ee063c05a84250d621bb2025c02109c20ad4001867b0c7611041f68295009e0dac376804a809f03bc2fb86a1069e19ac10e83410fb2022c05680e7059203641bb863107ae0614156878880971e1421081a90083113c3c4403f8042138415a800304ca0332009c0b10042138415a800309ee02c405b800b09c20ad4059862900261cb431d40138bee104401084e1056a000c13286c305e610ac1c5847d042619ac2d682ef0ae608c4020863100260ecc1dd81fd007e1ed2020c02102b100fe1808469068a1ef418b40138d4208c40088013007e121c0b4845701720962009c6a10462004401f84b1002611a4221401386860b7c1b480ad059a01ec009403f86c2101425b4011895a136c26e82df06c1002e00580b10042138415a800309ee19da005c0b1016e008427082b5000602cc01f81e709ee19ec005863b044e008427082b500060674318804104d20d3c05583bf00221b1410e8573066e13440f9404188fa0a542fa864f0cb2186c03c85b30bc61cbc24a82ed079e17ac398866a8017008427082b50006079c13480fd007613dc335867b0e6201ac2ad86310bbe1ebc2b9883101920534005804f0b6d00fe05880b70042138415a8003017600fc02082f0808f1a04366874680830ad401084e10006084c02a830e807f008427082b500060d3c13286c309ee10ac32c864f0bea18a433d808f009619ac1098179057200fc2b285670bc6054c29d823b04821d340d9822b045a1bbc3548041008e07bc05083d300a102ee15a80b101760084270800305e21cb418740bb8822138415a80b30175013e02780ad01fd02ee132811e817312c425681550df902de05880210002138415a800309ee198a059c3950042) (ReplayFast.packedGroup 5 0x64056857305e601f43d84029871209ac016401f80560002007c0010f5a000c00680010022003c2b98213009200a4337400f801e0e240138050801f02a4330400d800e0004001800d001e15cc3d684f70f6207dc2b385690a7616d40188670801f1eb401584f709aa003c09d878f07920a1c00f800b0f4618ac171809f01b1003e3328213087e012401f84d50e4e01ec15f816b02e602fc2b3852901ca024c31c82310c5611bc00583170602021a006c0070002000c006800f0ae500a60bc843d0a7a05e4378400f89ee188c02482130f62159c29d874d0cdd003601584f709aa003431183650042084c02480510792137c22e800f027e0514332866f0bde19240bc874d0a6e14e429d86bb0b3e16fc20183e909220b4c23f85170235003e024821300521c9a006c28700a2188a003c0010006036c270828b05220a542b98007001e111c006802b09ee0d0400c881105e60fb40a486fb00671adc11c82ca801b09cc15a8021001a111c26a80db04c608c400b85a91062079412c84f70f1e00cc1be8615016a020c0ed809301be09f429381d902a61ab400d400d89c20032007c00300020a442b9800701b6138415a800f00560e2400c826b09ee00b640182f3102100661a0838909aa08c435b83ed05e602041de805c801f000c00082910ae60a540078639002313dc000400f8516001c010801101b6005c27b86ed05161384016862300b6084c01f8049063e084c3c786650bde192430a867101261b7423e80a5003205b40554007852a1384003800f005613dc03182630c71003e14582950056036c020828b052a001c14b84f70c2a1e3c01f80db001e18e4019c4f709aa098c1188259010609dc142862a801f083c16080190ace14a404986dd01ca037c0be816f008a193432b80330ccd001e0078297052a0a2c015838909c2009c0038038804f0d0401e84d5079206f4013403989ee014426a8389068213dc30f861d0462012c142876d0d6e09dc179841f0266097c03780d5074600e2028c365042601243c7868d005305e4337400787120d0401e84d503b6001c1e48027850e013c26f87d902720fdc0b2400786820e243af8365041e1b7430286170bca182430686070092009c3df8231000e186429c802900ca054c0458640801f0a5414580db0056003c020c4f7002e18e2007c27f07061eb40078040802f024400b400f8092003a020c4f70c29003e39a81790be6193432b800e805700840084017846213541e4828700fe137c13a808308a61b5c12f401189c20ad4006c4f7002d001e0ba8072800319cc2fb80010006036c27080a90cc60e44008844703ca0cd431d8295001a))) (q (q (ReplayFast.packedGroup 4 0x1bb4270800b07da1f7c37d878500a6006c0b580470c55002e332803f0c72005405f862b001e0624005801b010d002622386ed0ee20794004862b0cca005634080138ac619c4177843300c1002602b835f0015001600f800d000e00040018011000a15cc009803f0dda002408984d1035e19943378639017e040c04a8017004604fc0a2808d012e15142b1874704021752009c4d101b6098c38582630dda1384332866f008619c422281a30fea0dcc01280850029002631c8009017e003c30a400980aa184a002c6ed0012006400284450cca13542708639002601542b186150d020f2414380a70c56137c044846b0f0a0b8c258829d00ea04b41ed401989aa098c11881a3006e135c39482cf0fea0a1c19484de801319bc00486390cca02fc00bc67100ee1b3c39840098cde135406d84e1056a098c418823100761c2c00c80290c2a0f2400b828709be0aa4262845d006a01b402786ab068a0b34057824500b2048c1b4800902760b44235862b041e0afc0338564805319bc33285ef0c92194c33880790b661cc200cc0db04c61c2c27082b5007619bc332823109aa0ad42f786490ca619c403587310c5616cc14280790c2a0f2415180a7009a017c1b3400f8282024c04c400d80021eb4007800d0002000c06d84e1056a007c1c484f70052) (ReplayFast.packedGroup 2 0x1427b838909c2018c1318007001615cc2688021068218e4004802f0a45002e01380098c72015430a4005803e003400380010006001400880090ae6002c33282290c72130c34785550ac6177c34087af0c561f7c338400b888e1bb43b881e50cca0054315805706be0074144878f002607fa004c009088e)) (q (ReplayFast.packedGroup 1 0x1384003800d003e00141c4834109ee018c131881105e60a9400483ed0fbe1bec005857309a218e4315809d032d002e0a480328013000c000800d003e) (ReplayFast.packedGroup 0 0x63a000c19380010eed000e27b832d10420006000800301b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1954988 : (runProg 6 (evenMask 217) (s1954988,get4 s1954988 0) p1954988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h56 h58 h62 h64 h90 h100 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1954988 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1175 71),(R Z2565 u58 58),(R Z3958 u62 62)⟩,⟨(R u65 Z415 65),Z1529,Z2824,(R u65 Z415 65)⟩,⟨Z599,(R u101 Z1898 101),Z3319,Z599⟩,⟨Z891,Z2227,Z3707,Z891⟩⟩,⟨⟨(R u65 Z62 65),(R Z1232 u120 120),(R Z2641 u123 123),Z3991⟩,⟨Z462,Z1582,(R u57 Z2925 57),Z462⟩,⟨Z703,(R u37 (R u7 Z1971 7) 37),Z3424,Z703⟩,⟨Z948,(R u101 Z2307 101),Z3778,Z948⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u124 Z2675 124),(R Z4063 u62 62)⟩,⟨Z509,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3014 57),Z509⟩,⟨Z770,(R u121 Z2093 121),Z3528,Z770⟩,⟨Z1017,Z2370,Z3829,Z1017⟩⟩,⟨⟨(R Z296 u69 69),Z1428,(R u56 Z2765 56),(R Z4133 u48 48)⟩,⟨(R Z570 u28 28),Z1756,Z3211,(R Z570 u28 28)⟩,⟨(R u65 Z840 65),(R Z2164 u122 122),Z3613,(R u65 Z840 65)⟩,⟨Z1115,(R u128 Z2471 128),Z3884,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1191 56),(R Z2589 u122 122),Z3966⟩,⟨Z436,Z1546,(R Z2856 u120 120),Z436⟩,⟨Z631,(R u37 Z1908 37),Z3327,Z631⟩,⟨Z903,(R u124 Z2252 124),Z3715,Z903⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u26 Z1242 26) 57),(R Z2646 u123 123),(R Z3997 u62 62)⟩,⟨Z477,Z1591,(R (R u57 Z2929 57) u58 58),Z477⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1997 71) 101),Z3434,(R u71 Z736 71)⟩,⟨Z964,Z2325,Z3784,Z964⟩⟩,⟨⟨(R u36 Z161 36),(R Z1364 u28 28),(R (R Z2696 u100 100) u120 120),(R Z4089 u48 48)⟩,⟨Z520,(R u101 (R u65 Z1692 65) 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z520⟩,⟨Z785,(R u121 Z2106 121),Z3566,Z785⟩,⟨Z1021,Z2374,Z3835,Z1021⟩⟩,⟨⟨(R u71 Z327 71),(R u124 Z1440 124),Z2786,Z4142⟩,⟨Z576,(R Z1761 u100 100),(R Z3234 u64 64),Z576⟩,⟨Z859,(R Z2169 u122 122),Z3617,Z859⟩,⟨Z1127,(R u57 Z2493 57),Z3906,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1199,Z2594,Z3971⟩,⟨(R u26 Z446 26),Z1557,(R (R u56 Z2881 56) u64 64),(R u26 Z446 26)⟩,⟨(R Z647 u69 69),(R u101 Z1936 101),Z3335,(R Z647 u69 69)⟩,⟨Z919,(R u124 Z2261 124),Z3722,Z919⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1274 121),Z2651,(R Z4015 u62 62)⟩,⟨(R Z490 u90 90),Z1603,(R u121 Z2942 121),(R Z490 u90 90)⟩,⟨(R u71 Z745 71),(R u56 (R u36 Z2030 36) 56),Z3469,(R u71 Z745 71)⟩,⟨Z974,(R (R Z2353 u48 48) u62 62),Z3791,Z974⟩⟩,⟨⟨Z184,Z1378,(R u101 Z2732 101),(R Z4100 u62 62)⟩,⟨Z529,Z1712,(R u57 Z3118 57),Z529⟩,⟨Z797,(R Z2138 u58 58),Z3572,Z797⟩,⟨Z1054,Z2394,Z3861,Z1054⟩⟩,⟨⟨(R u7 Z342 7),Z1489,Z2798,(R Z4148 u48 48)⟩,⟨Z590,(R Z1813 u100 100),(R u128 (R u124 Z3291 124) 128),Z590⟩,⟨(R u26 Z873 26),Z2198,Z3653,(R u26 Z873 26)⟩,⟨(R u71 Z1161 71),(R u121 Z2523 121),(R Z3926 u48 48),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1209,Z2619,Z3975⟩,⟨(R u26 Z456 26),Z1563,(R u57 Z2921 57),(R u26 Z456 26)⟩,⟨Z685,(R u101 Z1940 101),Z3384,Z685⟩,⟨Z940,Z2276,Z3757,Z940⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1280 121),(R u56 (R u36 Z2659 36) 56),(R Z4043 u48 48)⟩,⟨Z497,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3010 57),Z497⟩,⟨(R u71 Z751 71),(R u57 Z2067 57),Z3509,(R u71 Z751 71)⟩,⟨Z998,Z2365,Z3823,Z998⟩⟩,⟨⟨Z284,(R Z1390 u123 123),(R u101 Z2745 101),(R Z4128 u62 62)⟩,⟨Z541,(R u36 Z1728 36),(R u121 Z3144 121),Z541⟩,⟨Z809,Z2144,Z3578,Z809⟩,⟨(R Z1072 u69 69),Z2432,Z3880,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z368 71),Z1497,Z2806,Z4157⟩,⟨Z595,(R u36 Z1843 36),(R u128 (R u124 Z3303 124) 128),Z595⟩,⟨(R u26 Z879 26),(R Z2220 u123 123),Z3663,(R u26 Z879 26)⟩,⟨(R u71 Z1169 71),Z2537,Z3946,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,(R Z2567 u58 58),Z3959⟩,⟨(R u65 Z424 65),Z1534,Z2843,(R u65 Z424 65)⟩,⟨(R Z621 u5 5),(R u101 Z1899 101),Z3321,(R Z621 u5 5)⟩,⟨Z894,(R u36 Z2232 36),Z3708,Z894⟩⟩,⟨⟨(R u65 Z63 65),(R Z1233 u120 120),(R Z2642 u123 123),(R Z3992 u48 48)⟩,⟨Z467,Z1584,(R u57 Z2926 57),Z467⟩,⟨Z704,(R u37 (R u7 Z1973 7) 37),Z3430,Z704⟩,⟨Z952,(R u101 Z2311 101),Z3780,Z952⟩⟩,⟨⟨Z158,Z1341,Z2677,(R Z4072 u48 48)⟩,⟨Z512,(R u128 Z1641 128),(R u57 Z3015 57),Z512⟩,⟨Z772,(R u121 Z2096 121),Z3531,Z772⟩,⟨Z1018,Z2371,Z3830,Z1018⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u124 Z1429 124),(R u56 Z2766 56),(R Z4138 u62 62)⟩,⟨(R Z571 u28 28),Z1758,Z3225,(R Z571 u28 28)⟩,⟨(R u65 Z847 65),(R Z2166 u122 122),Z3614,(R u65 Z847 65)⟩,⟨Z1121,Z2483,Z3886,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1193,(R Z2591 u122 122),Z3967⟩,⟨Z440,Z1553,(R Z2857 u120 120),Z440⟩,⟨Z635,(R u37 Z1910 37),Z3328,Z635⟩,⟨Z906,Z2253,Z3716,Z906⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u26 Z1244 26) 57),Z2647,(R Z4010 u48 48)⟩,⟨Z479,Z1592,(R u121 Z2939 121),Z479⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1999 71) 101),Z3436,(R u71 Z739 71)⟩,⟨Z966,Z2329,Z3786,Z966⟩⟩,⟨⟨Z178,(R Z1366 u28 28),Z2700,(R Z4090 u48 48)⟩,⟨Z522,(R u101 (R u65 Z1698 65) 101),Z3105,Z522⟩,⟨Z788,(R u121 Z2109 121),Z3568,Z788⟩,⟨Z1022,Z2375,Z3839,Z1022⟩⟩,⟨⟨(R u71 Z328 71),(R Z1441 u90 90),Z2788,(R Z4145 u62 62)⟩,⟨Z579,(R Z1762 u100 100),(R Z3235 u64 64),Z579⟩,⟨Z864,Z2170,Z3619,Z864⟩,⟨Z1128,(R u57 Z2499 57),Z3914,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u56 Z1200 56),Z2615,Z3972⟩,⟨(R u26 Z452 26),Z1558,(R (R u56 Z2884 56) u64 64),(R u26 Z452 26)⟩,⟨Z652,(R u101 Z1937 101),Z3337,Z652⟩,⟨Z922,(R u124 Z2265 124),Z3724,Z922⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1276 121),(R u56 (R u36 Z2653 36) 56),Z4016⟩,⟨(R Z491 u90 90),Z1604,(R u121 Z2943 121),(R Z491 u90 90)⟩,⟨(R u71 Z746 71),(R (R Z2060 u100 100) u120 120),Z3501,(R u71 Z746 71)⟩,⟨(R Z992 u28 28),Z2356,Z3792,(R Z992 u28 28)⟩⟩,⟨⟨(R Z189 u100 100),Z1384,(R u101 Z2736 101),(R Z4118 u48 48)⟩,⟨Z535,(R u36 Z1724 36),(R u121 Z3136 121),Z535⟩,⟨Z799,(R Z2140 u58 58),Z3574,Z799⟩,⟨Z1058,Z2401,Z3866,Z1058⟩⟩,⟨⟨(R u71 Z362 71),Z1494,Z2799,(R (R Z4151 u48 48) u62 62)⟩,⟨Z591,(R Z1814 u100 100),(R u128 (R u124 Z3296 124) 128),Z591⟩,⟨(R u26 Z875 26),Z2205,Z3654,(R u26 Z875 26)⟩,⟨(R u71 Z1163 71),(R u121 Z2525 121),Z3927,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1210,Z2624,(R Z3978 u62 62)⟩,⟨(R u26 Z457 26),Z1566,(R u57 Z2922 57),(R u26 Z457 26)⟩,⟨Z699,(R u101 Z1941 101),Z3385,Z699⟩,⟨Z943,(R u37 Z2278 37),Z3763,Z943⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u56 Z2660 56),(R Z4048 u62 62)⟩,⟨Z499,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3011 57),Z499⟩,⟨Z758,(R u57 Z2070 57),Z3510,Z758⟩,⟨Z999,Z2366,Z3826,Z999⟩⟩,⟨⟨Z287,(R Z1391 u123 123),Z2748,(R Z4129 u62 62)⟩,⟨Z546,Z1729,(R u121 Z3149 121),Z546⟩,⟨(R u1 Z814 1),Z2145,Z3579,(R u1 Z814 1)⟩,⟨Z1076,Z2433,Z3881,Z1076⟩⟩,⟨⟨(R u71 Z370 71),Z1498,(R u56 Z2808 56),(R Z4160 u62 62)⟩,⟨Z596,(R u37 (R Z1888 u5 5) 37),(R u128 (R u124 Z3309 124) 128),Z596⟩,⟨(R u26 Z881 26),(R Z2221 u123 123),Z3665,(R u26 Z881 26)⟩,⟨(R u71 Z1171 71),Z2560,Z3952,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1184,Z2570,Z3960⟩,⟨(R u65 Z428 65),Z1535,Z2845,(R u65 Z428 65)⟩,⟨Z626,(R u101 (R Z1904 u69 69) 101),Z3322,Z626⟩,⟨Z897,(R u36 Z2238 36),Z3712,Z897⟩⟩,⟨⟨(R u65 Z64 65),Z1235,(R Z2644 u123 123),Z3993⟩,⟨Z470,Z1585,(R u57 Z2927 57),Z470⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1974 7) 37),Z3432,(R u7 Z707 7)⟩,⟨Z958,(R u101 Z2316 101),Z3782,Z958⟩⟩,⟨⟨(R u36 Z159 36),(R Z1362 u28 28),(R u124 Z2682 124),(R Z4077 u62 62)⟩,⟨Z514,(R u37 (R u1 Z1666 1) 37),(R u128 (R u124 Z3095 124) 128),Z514⟩,⟨Z775,(R u121 Z2100 121),Z3563,Z775⟩,⟨Z1019,Z2372,Z3832,Z1019⟩⟩,⟨⟨(R u71 Z320 71),(R u124 Z1430 124),(R Z2778 u62 62),(R Z4140 u48 48)⟩,⟨(R Z572 u28 28),(R Z1759 u100 100),(R Z3232 u64 64),(R Z572 u28 28)⟩,⟨(R u65 Z849 65),(R Z2167 u122 122),Z3615,(R u65 Z849 65)⟩,⟨Z1123,Z2488,Z3897,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1195 56),(R Z2592 u122 122),Z3969⟩,⟨(R u26 Z443 26),Z1554,(R u56 Z2862 56),(R u26 Z443 26)⟩,⟨Z637,(R u101 Z1933 101),Z3331,Z637⟩,⟨Z909,(R u124 Z2255 124),Z3719,Z909⟩⟩,⟨⟨(R u65 Z71 65),(R u57 (R u26 Z1245 26) 57),(R u56 Z2648 56),Z4011⟩,⟨Z481,Z1594,(R u121 Z2940 121),Z481⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z2000 71) 101),Z3446,(R u71 Z740 71)⟩,⟨Z969,Z2336,Z3787,Z969⟩⟩,⟨⟨Z179,Z1372,Z2722,Z4091⟩,⟨Z523,(R u101 (R u65 Z1703 65) 101),(R u57 Z3116 57),Z523⟩,⟨Z791,Z2112,Z3569,Z791⟩,⟨Z1023,Z2376,Z3841,Z1023⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1469 u30 30),Z2796,Z4146⟩,⟨Z581,Z1765,(R Z3236 u64 64),Z581⟩,⟨(R u26 Z866 26),Z2191,Z3620,(R u26 Z866 26)⟩,⟨(R u7 Z1135 7),(R u121 Z2516 121),Z3920,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z1201 56),Z2616,(R Z3973 u48 48)⟩,⟨Z453,Z1560,(R u57 Z2919 57),Z453⟩,⟨Z656,(R u101 Z1938 101),Z3339,Z656⟩,⟨Z924,(R u124 Z2268 124),Z3745,Z924⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1277 121),(R u56 Z2654 56),Z4037⟩,⟨Z493,Z1606,(R u121 Z2944 121),Z493⟩,⟨(R u71 Z748 71),(R (R Z2062 u100 100) u120 120),Z3503,(R u71 Z748 71)⟩,⟨(R Z995 u28 28),Z2359,Z3803,(R Z995 u28 28)⟩⟩,⟨⟨(R Z190 u100 100),Z1388,(R u101 Z2740 101),(R Z4119 u48 48)⟩,⟨Z538,(R u36 Z1726 36),(R u121 Z3138 121),Z538⟩,⟨Z802,(R Z2141 u58 58),Z3575,Z802⟩,⟨Z1060,(R Z2404 u48 48),Z3868,Z1060⟩⟩,⟨⟨(R u71 Z365 71),Z1495,(R Z2802 u120 120),(R Z4152 u48 48)⟩,⟨Z593,(R u36 Z1839 36),(R u128 (R u124 Z3297 124) 128),Z593⟩,⟨Z877,(R Z2217 u123 123),Z3656,Z877⟩,⟨(R u71 Z1165 71),(R u121 Z2529 121),(R Z3935 u62 62),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1220,Z2630,Z3980⟩,⟨(R u26 Z459 26),Z1568,(R u57 Z2923 57),(R u26 Z459 26)⟩,⟨Z701,Z1957,Z3390,Z701⟩,⟨Z945,(R u37 Z2291 37),Z3775,Z945⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u36 Z2663 36),Z4049⟩,⟨Z500,(R (R Z1630 u30 30) u64 64),(R u57 Z3012 57),Z500⟩,⟨Z761,(R u57 Z2074 57),Z3512,Z761⟩,⟨Z1004,Z2367,Z3827,Z1004⟩⟩,⟨⟨Z290,(R Z1392 u123 123),Z2753,Z4131⟩,⟨(R Z567 u28 28),Z1732,(R u121 Z3150 121),(R Z567 u28 28)⟩,⟨(R u1 Z823 1),Z2148,Z3589,(R u1 Z823 1)⟩,⟨(R Z1098 u30 30),Z2434,Z3882,(R Z1098 u30 30)⟩⟩,⟨⟨Z387,Z1499,(R u56 Z2811 56),Z4161⟩,⟨Z597,(R u101 Z1891 101),(R u128 (R Z3314 u120 120) 128),Z597⟩,⟨(R u26 Z882 26),Z2223,Z3666,(R u26 Z882 26)⟩,⟨(R u71 Z1172 71),(R Z2562 u58 58),(R Z3953 u48 48),(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1187,(R Z2588 u122 122),Z3963⟩,⟨(R u65 Z431 65),Z1536,(R Z2853 u120 120),(R u65 Z431 65)⟩,⟨Z628,Z1905,Z3324,Z628⟩,⟨Z902,Z2250,Z3713,Z902⟩⟩,⟨⟨(R u65 Z65 65),(R u57 (R u26 Z1239 26) 57),(R Z2645 u123 123),Z3994⟩,⟨Z473,Z1590,(R u57 Z2928 57),Z473⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1988 71) 101),Z3433,(R u7 Z723 7)⟩,⟨Z961,(R u101 Z2317 101),Z3783,Z961⟩⟩,⟨⟨(R u36 Z160 36),(R Z1363 u28 28),(R u124 Z2688 124),Z4085⟩,⟨Z519,(R u37 (R u1 Z1677 1) 37),(R u128 (R u124 Z3096 124) 128),Z519⟩,⟨(R Z780 u48 48),(R u121 Z2102 121),Z3564,(R Z780 u48 48)⟩,⟨Z1020,Z2373,Z3833,Z1020⟩⟩,⟨⟨(R u71 Z321 71),(R u124 Z1438 124),Z2784,Z4141⟩,⟨Z575,(R Z1760 u100 100),(R Z3233 u64 64),Z575⟩,⟨(R u65 Z856 65),(R Z2168 u122 122),Z3616,(R u65 Z856 65)⟩,⟨Z1126,(R u57 Z2490 57),Z3898,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1197 56),(R Z2593 u122 122),Z3970⟩,⟨Z444,Z1556,(R u56 Z2863 56),Z444⟩,⟨Z644,(R u101 Z1934 101),Z3333,Z644⟩,⟨Z917,(R u124 Z2259 124),Z3721,Z917⟩⟩,⟨⟨Z87,(R u57 Z1248 57),(R u36 Z2650 36),Z4012⟩,⟨Z484,Z1595,(R u121 Z2941 121),Z484⟩,⟨(R u71 Z742 71),(R u56 (R u36 Z2023 36) 56),Z3452,(R u71 Z742 71)⟩,⟨Z970,Z2347,Z3789,Z970⟩⟩,⟨⟨Z181,Z1375,(R u101 Z2729 101),(R Z4099 u62 62)⟩,⟨Z525,(R u101 (R u65 Z1704 65) 101),(R u57 Z3117 57),Z525⟩,⟨Z795,Z2117,Z3570,Z795⟩,⟨Z1051,Z2382,Z3854,Z1051⟩⟩,⟨⟨Z334,(R Z1470 u30 30),Z2797,(R Z4147 u48 48)⟩,⟨Z587,(R u36 Z1773 36),(R u128 Z3246 128),Z587⟩,⟨(R u26 Z869 26),Z2194,Z3652,(R u26 Z869 26)⟩,⟨(R u7 Z1148 7),(R u121 Z2519 121),(R Z3925 u48 48),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1202 56),Z2618,Z3974⟩,⟨(R u26 Z454 26),Z1562,(R u57 Z2920 57),(R u26 Z454 26)⟩,⟨(R Z673 u30 30),(R u101 Z1939 101),Z3382,(R Z673 u30 30)⟩,⟨Z926,(R Z2271 u100 100),Z3746,Z926⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1279 121),(R u36 Z2657 36),Z4042⟩,⟨Z496,(R (R Z1627 u28 28) u30 30),(R (R (R u121 Z2945 121) u122 122) u123 123),Z496⟩,⟨(R u71 Z749 71),Z2064,Z3508,(R u71 Z749 71)⟩,⟨(R Z996 u28 28),Z2361,Z3811,(R Z996 u28 28)⟩⟩,⟨⟨Z261,(R Z1389 u123 123),(R u101 Z2742 101),Z4120⟩,⟨Z540,(R u36 Z1727 36),(R u121 Z3142 121),Z540⟩,⟨Z808,(R Z2142 u58 58),Z3577,Z808⟩,⟨Z1067,Z2409,Z3875,Z1067⟩⟩,⟨⟨(R u71 Z366 71),Z1496,(R Z2803 u120 120),(R Z4156 u62 62)⟩,⟨Z594,(R u36 Z1842 36),(R u128 (R u124 Z3302 124) 128),Z594⟩,⟨(R u26 Z878 26),(R Z2219 u123 123),Z3658,(R u26 Z878 26)⟩,⟨(R u71 Z1167 71),(R u121 Z2532 121),(R Z3936 u62 62),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,Z2636,Z3982⟩,⟨(R u26 Z460 26),Z1581,(R u57 Z2924 57),(R u26 Z460 26)⟩,⟨Z702,(R u37 (R u7 Z1962 7) 37),Z3412,Z702⟩,⟨Z947,(R u101 Z2304 101),Z3776,Z947⟩⟩,⟨⟨Z141,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u56 (R u36 Z2666 36) 56),(R Z4058 u48 48)⟩,⟨Z503,(R (R Z1631 u28 28) u64 64),(R u57 Z3013 57),Z503⟩,⟨Z764,(R u57 Z2076 57),Z3515,Z764⟩,⟨Z1006,Z2368,Z3828,Z1006⟩⟩,⟨⟨Z293,(R Z1393 u123 123),(R u56 Z2754 56),Z4132⟩,⟨(R Z569 u28 28),Z1755,(R Z3209 u122 122),(R Z569 u28 28)⟩,⟨(R u1 Z827 1),Z2154,Z3596,(R u1 Z827 1)⟩,⟨Z1112,(R u128 Z2464 128),Z3883,Z1112⟩⟩,⟨⟨(R u1 Z389 1),Z1528,(R u56 Z2815 56),(R Z4167 u62 62)⟩,⟨Z598,(R u101 Z1892 101),Z3317,Z598⟩,⟨(R u26 Z884 26),(R u36 Z2225 36),Z3670,(R u26 Z884 26)⟩,⟨(R u71 Z1174 71),(R Z2563 u58 58),Z3955,(R u71 Z1174 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1954988 ok1954988)
