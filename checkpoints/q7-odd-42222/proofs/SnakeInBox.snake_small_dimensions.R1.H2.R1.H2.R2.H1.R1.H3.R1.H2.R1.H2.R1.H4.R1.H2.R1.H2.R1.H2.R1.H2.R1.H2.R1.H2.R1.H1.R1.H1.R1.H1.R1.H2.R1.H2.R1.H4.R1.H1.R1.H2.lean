import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597447) (lf 57349) (lf 57349)) (lf 106113677893777) (lf 140200686117023) (lf 139654017433774)) (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 127005875314855) (lf 7315529805) (lf 3350935)) (node (node (lf 3556941843) (lf 123158187999296) (lf 3556941843) (lf 3556941843)) (lf 11879702695) (lf 136903762043033) (lf 3440941)) (node (lf 120409073901723) (lf 34638307680295) (lf 6778806307) (lf 3342687))) (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 6644129827) (lf 12953575601) (lf 1859795)) (node (node (lf 385031) (lf 125355869110316) (lf 385031) (lf 385031)) (lf 10920688686960707141640) (lf 15906480269) (lf 3211535)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 68725987057755) (lf 3440955)) (node (lf 121506572230797) (lf 12282306713) (lf 129757741858980) (lf 3408241))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 15369609413) (lf 8389615675)) (node (node (lf 3288473609) (lf 138550545711156) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 123709085556881) (lf 3408153)) (node (node (lf 87421443301523) (lf 2080975) (lf 87421443301523) (lf 87421443301523)) (lf 864788446778294416) (lf 123709890977949) (lf 3195205)) (node (lf 4228112407) (lf 1116992775226982552) (lf 991333) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 123155772080156) (lf 13745036271621) (lf 13745036271621)) (lf 125906229469349) (lf 630851) (lf 2089198)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 130303739125901) (lf 186923151294484) (lf 3178789)) (node (node (lf 1261025489527685128) (lf 136354877866086) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824099) (lf 1843297) (lf 3424597)) (node (lf 53330676293661) (lf 35738356244527) (lf 8389501005) (lf 10201653272)))) (node (node (node (node (lf 155655) (lf 1105999) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 140200551866543) (lf 7315529777)) (node (node (lf 86321394720901) (lf 138549740404776) (lf 86321394720901) (lf 86321394720901)) (lf 6715398561535624495238) (lf 5167947789) (lf 3514795)) (node (node (lf 29138736029701) (lf 138551351017536) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 16711884953) (lf 3391797)) (node (lf 981886983952621714) (lf 11437512784544503578662) (lf 15504023779) (lf 3490145))) (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 12013838499) (lf 565315) (lf 8121147495)) (node (node (lf 1187975) (lf 100067638165556) (lf 1187975) (lf 1187975)) (lf 25841543503907) (lf 647239) (lf 3326223)) (node (node (lf 810731505810817156) (lf 2080835) (lf 810731505810817156) (lf 810731505810817156)) (lf 4362477613) (lf 68725718605853) (lf 3277119)) (node (lf 990879889489084564) (lf 12953493657) (lf 129757741613220) (lf 3539313))) (node (node (node (lf 13221798021) (lf 17046896664) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 1630279) (lf 2072701)) (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 102266259726498) (lf 745555) (lf 3195163)) (node (node (lf 118208171548823) (lf 136353804124246) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 139103322218653) (lf 3227975)) (node (lf 12819112095) (lf 11585104751532957909018) (lf 1621361843396968488) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 138548935098396) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125905692565637) (lf 745539) (lf 17114710206)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (lf 8707655931444491223180) (lf 12618104419007622332438) (lf 3227943)) (node (node (lf 7969714099905612644488) (lf 17047715964) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140480991253) (lf 1585320401457348688) (lf 3408215)) (node (lf 53330676293649) (lf 34638576148527) (lf 68726792233005) (lf 11275395112)))) (node (node (node (node (lf 548899) (lf 15033171975) (lf 548899) (lf 548899)) (lf 8265006124671624741008) (lf 7084410014100092207262) (lf 974931)) (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 14027432133) (lf 3211529)) (node (node (lf 1946329093) (lf 1695939) (lf 1946329093) (lf 1946329093)) (lf 16040583343) (lf 6376087635) (lf 3522869)) (node (lf 10478164982626875818004) (lf 855784546461073558) (lf 1876069) (lf 3457381))) (node (node (node (lf 4630585349) (lf 102264782405656) (lf 4630585349) (lf 4630585349)) (lf 8338730055520019054755) (lf 1614019) (lf 7986798647)) (node (node (lf 1433735) (lf 13087703092) (lf 1433735) (lf 1433735)) (lf 58826892337187) (lf 1695943) (lf 3227925)) (node (node (lf 30238650343447) (lf 15033172047) (lf 30238650343447) (lf 30238650343447)) (lf 4362477585) (lf 68725987057741) (lf 3375425)) (node (lf 1302559) (lf 16711590041) (lf 131407143297191) (lf 3539315))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (lf 125905424130211) (lf 14564253893) (lf 208915598884956)) (node (node (lf 14026940557) (lf 117659958689846) (lf 14026940557) (lf 14026940557)) (lf 11068532859376786292772) (lf 14430134419) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 126458870415456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 1135030266232520860) (lf 3244363)) (node (lf 1318945) (lf 102816351084699) (lf 7181459499) (lf 3391869))) (node (node (node (lf 11342520453) (lf 100066832859176) (lf 11342520453) (lf 11342520453)) (lf 1368103) (lf 1695949) (lf 3195139)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 972895731106496662) (lf 3457321)) (node (lf 10404369013426501156891) (lf 1387137825643986964) (lf 123709823844560) (lf 3178845)) (node (lf 106113677910173) (lf 106115691405495) (lf 139104127393965) (lf 12080701492)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (lf 2885984291) (lf 175926223028272) (lf 1007667)) (node (node (lf 253969) (lf 11543371820) (lf 253969) (lf 253969)) (lf 2751782921) (lf 15906480325) (lf 3195149)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 3288719405) (lf 14698569883) (lf 3506487)) (node (lf 88521223397517) (lf 16711606453) (lf 6778560549) (lf 3285391))) (node (node (node (lf 2483200005) (lf 10201194520) (lf 2483200005) (lf 2483200005)) (lf 55528088969251) (lf 1613893) (lf 25233924214)) (node (node (lf 1140957193) (lf 123157382692916) (lf 1140957193) (lf 1140957193)) (lf 10994736874783114616866) (lf 6510223377) (lf 3277079)) (node (node (lf 47832447049751) (lf 16644694136) (lf 47832447049751) (lf 47832447049751)) (lf 97318390276241) (lf 8389369885) (lf 3506497)) (node (lf 6375612447) (lf 16711491737) (lf 843877) (lf 3252619))) (node (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (lf 99517413531813) (lf 118760544960648) (lf 2072812)) (node (node (lf 14027071633) (lf 136351656640566) (lf 14027071633) (lf 14027071633)) (lf 97318390292621) (lf 186923151409220) (lf 3244321)) (node (node (lf 18143619768329) (lf 126459138850916) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 53332690001951) (lf 3211601)) (node (lf 53330676293663) (lf 104466155389082) (lf 7315742765) (lf 3506557))) (node (node (node (lf 11342651529) (lf 13087604776) (lf 11342651529) (lf 11342651529)) (lf 30239724199971) (lf 1794243) (lf 3285391)) (node (node (lf 29138736029715) (lf 13087801408) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 136904298930391) (lf 3260715)) (node (lf 102814874558611) (lf 12148170901) (lf 123709555343520) (lf 3244383)) (node (lf 123708011454623) (lf 106115691372719) (lf 1957999) (lf 12483354682))))) (node (node (node (node (node (lf 155653) (lf 1105987) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 105015911309487) (lf 7449747505)) (node (node (lf 9887797112474236461060) (lf 125355600674856) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005338427555) (lf 5436448781) (lf 3416479)) (node (node (lf 15944596496389) (lf 125357211287616) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 16711950553) (lf 3457325)) (node (lf 120409073868947) (lf 34638307581975) (lf 7181492323) (lf 3375457))) (node (node (node (lf 1597587) (lf 2080775) (lf 1597587) (lf 1597587)) (lf 87650737709102135901454371) (lf 12953575585) (lf 1859763)) (node (node (lf 647199) (lf 136350985551916) (lf 647199) (lf 647199)) (lf 11342766217) (lf 8707854109071898083468) (lf 3244303)) (node (node (lf 99516071190661) (lf 16644595832) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 53332555816989) (lf 3522875)) (node (lf 88521223348365) (lf 16711606441) (lf 1062975421309026468) (lf 3441009))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 13758931077) (lf 8255266875)) (node (node (lf 5435957257) (lf 17047126068) (lf 5435957257) (lf 5435957257)) (lf 102816082649251) (lf 15101206673) (lf 3424537)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 139103053766813) (lf 3227973)) (node (lf 6375596055) (lf 1116998272919339160) (lf 827433) (lf 3473785))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 876621) (lf 17114710206)) (node (node (lf 1812127763) (lf 13087752250) (lf 1812127763) (lf 1812127763)) (lf 97318390243469) (lf 1761367) (lf 3195173)) (node (node (lf 1261025489527668744) (lf 17047535718) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824083) (lf 53332690051153) (lf 3490133)) (node (lf 35736342700049) (lf 35738356244511) (lf 8389500973) (lf 10469212167)))) (node (node (node (node (lf 286727) (lf 1695879) (lf 286727) (lf 286727)) (lf 123708011454617) (lf 140200551866527) (lf 1657385143260282928)) (node (node (lf 95117487743109) (lf 17047027752) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707362447494) (lf 7315628109) (lf 3547567)) (node (node (lf 1677893637) (lf 17047224384) (lf 1677893637) (lf 1677893637)) (lf 16040452267) (lf 1794139) (lf 3424565)) (node (lf 1286173) (lf 11437512784544503578646) (lf 15369789603) (lf 3514795))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 581699) (lf 8121147479)) (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 778319) (lf 3457297)) (node (node (lf 1237015) (lf 2080963) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 6510321741) (lf 3309887)) (node (lf 990879889489084556) (lf 16711688373) (lf 1892455) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 12027736546106338197510) (lf 68727732019293)) (node (node (lf 82209907429036952849055752) (lf 13087719478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 679955) (lf 3244315)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 139103053652125) (lf 3342663)) (node (lf 12819095707) (lf 11585104749883086422042) (lf 7315742819) (lf 3219847))) (node (node (node (lf 9731907717) (lf 17046929436) (lf 9731907717) (lf 9731907717)) (lf 125906229436549) (lf 876611) (lf 17114710206)) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (lf 1062946280693907596) (lf 12618104422856248573974) (lf 3309863)) (node (lf 1269787) (lf 1387137825643986964) (lf 1585320401457348640) (lf 3424599)) (node (lf 87046200935750735069642768) (lf 34638576148511) (lf 139104127590605) (lf 11543085063)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033491552) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671490523280) (lf 1581121) (lf 974899)) (node (node (lf 112710479093893) (lf 105564659515436) (lf 112710479093893) (lf 112710479093893)) (lf 2751782949) (lf 14832771277) (lf 3227913)) (node (node (lf 3557007381) (lf 14362001475) (lf 3557007381) (lf 3557007381)) (lf 8781505959783715651750) (lf 6376087579) (lf 3359031)) (node (lf 10478164982626875817996) (lf 12953510069) (lf 6778806341) (lf 3309929))) (node (node (node (lf 1409392645) (lf 105563317338136) (lf 1409392645) (lf 1409392645)) (lf 1351717) (lf 1630403) (lf 7986667575)) (node (node (lf 1433759) (lf 12080242740) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 1958095) (lf 3162391)) (node (node (lf 47830836387863) (lf 15034081376) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 53332555702301) (lf 3408193)) (node (lf 2214846491) (lf 12953395353) (lf 130857387704518) (lf 3162487))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (lf 99517413499043) (lf 118761216065732) (lf 1711436586065690716)) (node (node (lf 10805715081) (lf 123157516910646) (lf 10805715081) (lf 10805715081)) (lf 11068532859376786292748) (lf 14698569875) (lf 3490077)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 1135028616763637916) (lf 3260747)) (node (lf 35736342749213) (lf 855786745484361882) (lf 109412288176133265261609002) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 102265856147496) (lf 92919001391241) (lf 92919001391241)) (lf 30239321546787) (lf 1679555) (lf 3227907)) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (lf 3288719403) (lf 118761685827734) (lf 3522857)) (node (lf 10404369013426501148690) (lf 1387137825643986964) (lf 1013430876934635680) (lf 3277149)) (node (lf 123705863954589) (lf 106115691405487) (lf 138554371768524) (lf 12214255623)))) (node (node (node (node (lf 1597573) (lf 16643981319) (lf 1597573) (lf 1597573)) (lf 3422855203) (lf 175926223028256) (lf 811091)) (node (node (lf 385041) (lf 13892943916) (lf 385041) (lf 385041)) (lf 26940786647049) (lf 13758931085) (lf 3244301)) (node (node (lf 99516071190675) (lf 15301640259) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 120960977617050) (lf 3522871)) (node (lf 121506840682651) (lf 12953510057) (lf 59930162274341) (lf 3309935))) (node (node (node (lf 4630683653) (lf 13892780056) (lf 4630683653) (lf 4630683653)) (lf 29140078338083) (lf 6778626117) (lf 2040024)) (node (node (lf 2214731789) (lf 125356405981236) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318601250) (lf 12396644407632502292496) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 16912449615) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751766673) (lf 68725718491165) (lf 3522881)) (node (lf 2080595991) (lf 864791196094234776) (lf 8121016421) (lf 3375481))) (node (node (node (lf 1368199) (lf 10469629980) (lf 1368199) (lf 1368199)) (lf 95119098552453) (lf 118761216065672) (lf 2072796)) (node (node (lf 14027202705) (lf 138550679928886) (lf 14027202705) (lf 14027202705)) (lf 130304007577771) (lf 186923151409172) (lf 3277089)) (node (node (lf 10330320810210796666888) (lf 136354743648356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550856883) (lf 105784551419033653416149022) (lf 3244369)) (node (lf 35736342732825) (lf 102816283967642) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 1155085) (lf 11274936360) (lf 1155085) (lf 1155085)) (lf 88859811084653856798556166) (lf 119860593524930) (lf 3293443)) (node (node (lf 1677893651) (lf 12885549120) (lf 1677893651) (lf 1677893651)) (lf 4228243499) (lf 123709622509721) (lf 3309867)) (node (lf 120407060603027) (lf 12148056213) (lf 1013430876934635680) (lf 3277151)) (node (lf 88521223381137) (lf 106115691372703) (lf 13503516619794991923246) (lf 12885426183))))) (node (node (node (node (node (lf 286725) (lf 1597575) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 105015911309471) (lf 893009)) (node (node (lf 9887797121270329483268) (lf 126455112319016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298467) (lf 6241755205) (lf 3449251)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 15101272217) (lf 3522861)) (node (lf 837756402579759250) (lf 65425170161687) (lf 6913024035) (lf 3408225))) (node (node (node (lf 1597603) (lf 2080903) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 106115624206496) (lf 1728691)) (node (node (lf 647215) (lf 138550008840236) (lf 647215) (lf 647215)) (lf 792726454291169416) (lf 1695823) (lf 3260687)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 3288703017) (lf 8389369947) (lf 3211583)) (node (lf 121506572181645) (lf 16711606425) (lf 125909249589412) (lf 3457393))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (lf 29140078338053) (lf 15369543813) (lf 8255135803)) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (lf 95669055742114) (lf 1728595) (lf 3490073)) (node (node (lf 118207768879251) (lf 125358687682646) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 139103322218701) (lf 3342661)) (node (lf 6375858207) (lf 1531963) (lf 8120999977) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 745551) (lf 2089150)) (node (node (lf 82814444134824463330082835) (lf 12482895930) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 792728653582860428) (lf 12618104422856248672326) (lf 3227941)) (node (node (lf 10268876937) (lf 138555109113976) (lf 10268876937) (lf 10268876937)) (lf 6863008549520194945170) (lf 53332690051105) (lf 3539285)) (node (lf 53328528744465) (lf 35738356211759) (lf 7315497005) (lf 10470088732)))) (node (node (node (node (lf 286739) (lf 14362001415) (lf 286739) (lf 286739)) (lf 123708011454609) (lf 140200551833775) (lf 1007735)) (node (node (lf 95118293082253) (lf 98967589650476) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 6241755149) (lf 3383707)) (node (node (lf 3556974613) (lf 1695811) (lf 3556974613) (lf 3556974613)) (lf 12819226791) (lf 6376104027) (lf 3473717)) (node (lf 18143888187405) (lf 11437512780695877238806) (lf 15504007331) (lf 3539297))) (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (lf 12013854883) (lf 680003) (lf 8121147447)) (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (lf 58827026571307) (lf 909391) (lf 3358995)) (node (node (lf 17044108140563) (lf 14362001487) (lf 17044108140563) (lf 17044108140563)) (lf 4362477609) (lf 8389402717) (lf 3326271)) (node (lf 990878240020267148) (lf 12148088985) (lf 7986864231) (lf 3391859))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (lf 95119098552483) (lf 15503909063) (lf 1711436586065690716)) (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 59926672416811) (lf 5839151123) (lf 3277083)) (node (node (lf 118209782145171) (lf 17047404630) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 1135030266232520908) (lf 3162443)) (node (lf 12819095703) (lf 105015911276699) (lf 7315742763) (lf 3342715))) (node (node (node (lf 92919001325701) (lf 94569274638376) (lf 92919001325701) (lf 92919001325701)) (lf 6641602578041397330052) (lf 876635) (lf 3162371)) (node (node (lf 12013723795) (lf 125356808634426) (lf 12013723795) (lf 12013723795)) (lf 1062944631225090188) (lf 118761685926086) (lf 3408169)) (node (lf 32437539397651) (lf 169328347856932) (lf 1585320401457250336) (lf 3490135)) (node (lf 87046201075363972919820304) (lf 11732417495893935505438) (lf 139104127590573) (lf 11543830572)))) (node (node (node (node (lf 1106053) (lf 15301640199) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 35738356162593) (lf 1007715)) (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 15906513101) (lf 3326217)) (node (node (lf 3556941829) (lf 14362894422) (lf 3556941829) (lf 3556941829)) (lf 1450033) (lf 14832853203) (lf 3408183)) (node (lf 10478164982626875768844) (lf 12282405033) (lf 7315693637) (lf 3359083))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (lf 24741763391523) (lf 1728707) (lf 13798705064517816729654)) (node (node (lf 927837191354318982) (lf 13893009460) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827026554915) (lf 1712209) (lf 3211543)) (node (node (lf 47832447000599) (lf 15301640271) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 68725987057693) (lf 3440961)) (node (lf 2214846487) (lf 16711688361) (lf 130857387704486) (lf 3211639))) (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (lf 125905692565667) (lf 972891882010476680) (lf 208915598770268)) (node (node (lf 11879456905) (lf 125356540198966) (lf 11879456905) (lf 11879456905)) (lf 11068532859376786243596) (lf 981902380672499858) (lf 3522845)) (node (node (lf 18143619768341) (lf 138553498501216) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 1135030266232406172) (lf 3293515)) (node (lf 35736342749209) (lf 104466155454634) (lf 1941613) (lf 3441021))) (node (node (node (lf 10268844169) (lf 105564391079976) (lf 10268844169) (lf 10268844169)) (lf 30239724216359) (lf 1794253) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 17047175226) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 118211594469526) (lf 3195179)) (node (lf 102815008792731) (lf 169328347742228) (lf 123709823844512) (lf 3162463)) (node (lf 106113677910169) (lf 106115691405471) (lf 130307430383788) (lf 12214919222)))) (node (node (node (node (lf 1204359) (lf 16644104312) (lf 1204359) (lf 1204359)) (lf 6644080675) (lf 1441187619047604256) (lf 679987)) (node (node (lf 647185) (lf 117659287601196) (lf 647185) (lf 647185)) (lf 2751766537) (lf 15906611405) (lf 3326221)) (node (node (lf 99516339626131) (lf 15302418532) (lf 99516339626131) (lf 99516339626131)) (lf 3288719401) (lf 1810525) (lf 3359035)) (node (lf 86322065875085) (lf 12953510041) (lf 13134568224772871192612) (lf 3342703))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 55528894275619) (lf 6778560517) (lf 8389615723)) (node (node (lf 5435957261) (lf 126455917625396) (lf 5435957261) (lf 5435957261)) (lf 96218878664867) (lf 15101206733) (lf 3326231)) (node (node (lf 84023517438318590189256710) (lf 16913129596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 864788446912544936) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 4228112411) (lf 1116998272919437480) (lf 991335) (lf 3408249))) (node (node (node (lf 1630343) (lf 13892812828) (lf 1630343) (lf 1630343)) (lf 125905692598437) (lf 118761216049288) (lf 16980476124)) (node (node (lf 7674638256168252833928) (lf 17047142454) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 95119232770189) (lf 186922480205844) (lf 3326241)) (node (node (lf 1261025489527685140) (lf 138553766936676) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12282388643) (lf 12913153249393756454942) (lf 3375445)) (node (lf 53328528777241) (lf 1564735) (lf 8389501029) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 13892911144) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774371) (lf 1679437) (lf 3318163)) (node (node (lf 29139004465171) (lf 13893107776) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 16711885015) (lf 3326251)) (node (lf 120409073885339) (lf 99517749035156) (lf 6913040483) (lf 3293535)) (node (lf 106113677893785) (lf 140200686117047) (lf 140203773452463) (lf 12886007872))))) (node (node (node (node (node (lf 548869) (lf 1695751) (lf 548869) (lf 548869)) (lf 106113677861009) (lf 140200551866551) (lf 892977)) (node (node (lf 9887797121271134789636) (lf 136350717116456) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005875364007) (lf 7315497029) (lf 3482023)) (node (node (lf 1946361877) (lf 136352327729216) (lf 1946361877) (lf 1946361877)) (lf 11745452199) (lf 136904298930329) (lf 3375413)) (node (lf 981871590655615122) (lf 11437260579116744491030) (lf 106993846205060452603936802) (lf 3440993))) (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 1597507) (lf 15168323762)) (node (node (lf 9961593105864873607174) (lf 17047060524) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 663631) (lf 3293455)) (node (node (lf 702645114753925252) (lf 16913031292) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416605713) (lf 6241869853) (lf 3244351)) (node (lf 720662262378037388) (lf 12953493673) (lf 1062975421309026468) (lf 3482023))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 1026932878448541828) (lf 13946297033705294348346)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 102266259734699) (lf 712787) (lf 3522841)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 123709890863261) (lf 3211591)) (node (lf 10805829783) (lf 11585104751532957909034) (lf 991273) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 136349911810076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229502117) (lf 876623) (lf 17114710206)) (node (node (lf 10134659219) (lf 13893058618) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907620) (lf 12618104422856248672278) (lf 3162407)) (node (node (lf 14563877013) (lf 17047683192) (lf 14563877013) (lf 14563877013)) (lf 1482805) (lf 53332689952801) (lf 3359063)) (node (lf 53330676293657) (lf 35738356211743) (lf 68726792429613) (lf 11274616839)))) (node (node (node (node (lf 548883) (lf 14362402902) (lf 548883) (lf 548883)) (lf 8265006124671624773784) (lf 140200551833759) (lf 974947)) (node (node (lf 112710479126669) (lf 100067101294636) (lf 112710479126669) (lf 112710479126669)) (lf 26940786663461) (lf 7315496973) (lf 3178761)) (node (node (lf 29139004465157) (lf 1597519) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 6241869851) (lf 3506485)) (node (lf 10477894764999764770828) (lf 11437512784544503480342) (lf 1035953273856082082) (lf 3342691))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 15235113123) (lf 811075) (lf 7986798679)) (node (node (lf 1302663) (lf 12080144436) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 1712335) (lf 3490067)) (node (node (lf 30238247673875) (lf 14362992726) (lf 30238247673875) (lf 30238247673875)) (lf 3288670225) (lf 6510321693) (lf 3350935)) (node (lf 990879889489035404) (lf 16711590057) (lf 56631493189671) (lf 3424627))) (node (node (node (lf 73735) (lf 98966515908636) (lf 73735) (lf 73735)) (lf 99517145063587) (lf 14027382981) (lf 208915598884972)) (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 11068262641749675245580) (lf 14698602707) (lf 3326235)) (node (node (lf 6715326495144419672198) (lf 125359358771296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405347) (lf 1008927827197264028) (lf 3195211)) (node (lf 855771900802187414) (lf 105015911211163) (lf 7449960491) (lf 3375485))) (node (node (node (lf 10268778629) (lf 98967321215016) (lf 10268778629) (lf 10268778629)) (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 3187075)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 1062946280693858444) (lf 118761685926038) (lf 3424553)) (node (lf 10404368998033204142098) (lf 169328347856916) (lf 1585320401323032608) (lf 3539287)) (node (lf 88521357631641) (lf 11732412989545260630046) (lf 130307497500845) (lf 12080021511)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 1441187619047604256) (lf 1007699)) (node (node (lf 918828891648401540) (lf 13087637548) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670247) (lf 14832738501) (lf 3178765)) (node (node (lf 83417800140907063963435012) (lf 15033172035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416622125) (lf 14832853147) (lf 3424567)) (node (lf 88521223397525) (lf 12282405017) (lf 7315693605) (lf 3244399))) (node (node (node (lf 4630618117) (lf 13087473688) (lf 4630618117) (lf 4630618117)) (lf 29139809902627) (lf 1859779) (lf 2039929)) (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 10994520702001000833058) (lf 6510223437) (lf 3227927)) (node (node (lf 47832446984211) (lf 16643981391) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 8389369933) (lf 3473729)) (node (lf 4228128799) (lf 16711688345) (lf 127008761233574) (lf 3228023))) (node (node (node (lf 1122439) (lf 10469531676) (lf 1122439) (lf 1122439)) (lf 125906229436579) (lf 114362498449544) (lf 16980476124)) (node (node (lf 11879587985) (lf 126456051843126) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 6241804309) (lf 3178785)) (node (node (lf 13745439023113) (lf 17047486560) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 53332690034775) (lf 3342667)) (node (lf 53328528793625) (lf 104466155454618) (lf 8389501035) (lf 3473789))) (node (node (node (lf 11342585993) (lf 11274838056) (lf 11342585993) (lf 11342585993)) (lf 56628540153895) (lf 1794255) (lf 3260675)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 15101272279) (lf 3244331)) (node (lf 120407194837147) (lf 12148170917) (lf 123709823778976) (lf 3211615)) (node (lf 123705863954585) (lf 140200686117051) (lf 138554371571884) (lf 12482723847)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 2886000675) (lf 175926222913568) (lf 13651140118577370775602)) (node (node (lf 253959) (lf 123156845821996) (lf 253959) (lf 253959)) (lf 3288670217) (lf 14832738445) (lf 3162383)) (node (node (lf 86321931657349) (lf 15436636262) (lf 86321931657349) (lf 86321931657349)) (lf 4362477615) (lf 6510321755) (lf 3391803)) (node (lf 121506572230805) (lf 16711688375) (lf 129757741859012) (lf 3375473))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 11953940561512599404548) (lf 8389615707)) (node (node (lf 2214731785) (lf 136351522422836) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 14027432081) (lf 3375385)) (node (node (lf 84023517546408279781031942) (lf 2080847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 864788446912512144) (lf 139103322218715) (lf 3178821)) (node (lf 6375596059) (lf 1116998272919437464) (lf 843817) (lf 3424633))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 647245) (lf 16980476124)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 130303739125925) (lf 1531274456344330260) (lf 3359011)) (node (node (lf 1261021641035644936) (lf 17047519332) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12282388627) (lf 12913148743045081579550) (lf 3391829)) (node (lf 35736342732817) (lf 35738356244535) (lf 7315693613) (lf 10200743943))) (node (node (node (lf 24740957888517) (lf 117659019165736) (lf 24740957888517) (lf 24740957888517)) (lf 127005338443943) (lf 5436448837) (lf 3326211)) (node (node (lf 1946329107) (lf 117660629778496) (lf 1946329107) (lf 1946329107)) (lf 7449600047) (lf 14564384921) (lf 3391789)) (node (lf 102815008776339) (lf 1499191) (lf 7181475939) (lf 3318163)) (node (lf 123705863938201) (lf 140200686117039) (lf 131407076245678) (lf 548871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c4b5c3290831 0x148c2ab856a92db 0x12dc299856e8a47 0x139c30e838a8a67) (w 0x25be09c855907ce 0x18cc4b8c13509d1 0x25d6102842492e7 0x25de10181f30169)) (q (w 0x1c224bcc3cf05d5 0x25f63de897b8fa6 0x1ef24bfc7130715 0x193a4c0c7d10fa6) (w 0x1a1438549838c82 0x19cc3dc8750930b 0xdf24c3c01308de 0x151423d498981ee))) (q (q (w 0x1f4c3af498b8a7e 0x13d4095838a931b 0x2646345873a931f 0xdb24c9c34506dd) (w 0x1e9c3c84995868e 0x19d633a86728f23 0x1f2c35049978026 0x266600980a70ce2)) (q (w 0x1efc4cdc7c10e69 0x9ba4cfc41b133b 0x1c4a137c0170042 0x268e39889a18fba) (w 0x1f424d2c4d30c4d 0x26a639989a78fa6 0x106a4d5c41b0ca2 0x79c4d549ad9352)))) (q (q (q (w 0xbac11382c89357 0xd1c1b749af85de 0x26ce34487629363 0xdbc4dac9850fa9) (w 0xdb24dbc3470ca6 0x1a2c3e349b98486 0x7e410680b49377 0x26fe123836c937b)) (q (w 0x15aa4e0c23f06d9 0x1a0435449c38a6a 0x23417746a9814e 0x1a7c3e4868e938b) (w 0x187a4e3c0a700d2 0x82405a49c98f56 0x273629c86509397 0x13644e7c9b30e1d))) (q (q (w 0x18642cb859506da 0x13622cbc6510caa 0x1c2c3b0836d0b32 0x165e2cb87d50d0a) (w 0x1eac4e8c7dd0f9d 0x19924e9c61f0ca2 0x175432749d587fa 0x27663e986c093af)) (q (w 0x27760af89db8e12 0x11ea4efc68b0e21 0x1c5a4f0c5470a82 0x16242da47178f82) (w 0x27963e087be93c7 0x279e29781e10ad5 0x107a38dc68b0e35 0x1f4c3c249e98e66))))) (q (q (q (q (w 0x27b62b587d113d7 0x1ce43c4c78b0f11 0x27c64d4841e93df 0x189a4f9c3dd0cc9) (w 0x268c1c549f58b16 0x27e624e85f693ef 0x11bc35087cb0e9d 0x1f7435f49fb814e)) (q (w 0x27fe0ae89fd8e26 0x1aca500c58b0b49 0x13fc4a446b38f92 0xeb44434a038a12) (w 0xeb443a4a058762 0x1e6437c4a078752 0x1fe401346f98d9a 0xecc48348e391c6))) (q (q (w 0xeb445f4a098772 0x17b432f4a0b8772 0x283e4c687bc941b 0x1cca37ac7cb0de9) (w 0x105c1b58a1192f6 0x284e12e82a486d7 0x1d7a50ac5ed0cb1 0x1f0438049eb93d6)) (q (w 0x1f4c37f4a178e16 0x1b263e586c88dff 0x16da50cc52f09c1 0x14e432a4a1b889a) (w 0x287e26384dc943b 0x1aea510c6850f0d 0xfdc332467d8cfa 0x288e1fb83d68d77)))) (q (q (q (w 0x289616a86ff0f41 0x1f5c381c7a70e05 0x1b5634586d4944f 0x28a618181c90169) (w 0x2d2515c78b0fb1 0xd141c443f587ea 0x1a243878374945b 0x28c626e8a2f8ec6)) (q (w 0x9c218843308b1 0x28d61fe86629467 0x193a51bc34506e1 0x19aa513c2d5144e) (w 0x185c32845b18b62 0x194251dc4df1473 0x28fe29c8a3d8c82 0x27a2520c44d09e1))) (q (q (w 0xdd44f4c7090d06 0x291633289569487 0x195a523c5ed1055 0x1692524c499092e) (w 0x28441ba4a4b8b12 0x1b463e986d0949b 0x18ac442844d10fd 0x17b42d04a4f8c52)) (q (w 0x94c1be4a5184ce 0x29562c4859e94a7 0x9a52bc3090169 0xdca52cc36306c2) (w 0x273c26e4a5b939e 0x297e296856e94bb 0x29861ff84010169 0xf62531c62b0c71)))))) (q (q (q (q (q (w 0x18e2532c0b5057e 0x26ec31c4a678c5a 0x26ee20f873b8e76 0xaea534c5490cb5) (w 0x29ae16782d50b9a 0x2d2536c51d0cb5 0x72452b4a6f8666 0xfd252bc3d707b6)) (q (w 0x1a043ab43f587e6 0x29c64be86388d03 0x184c31c4a73946e 0x29de0ff816894eb) (w 0x199e25986671281 0xf6a53cc2c107b5 0x5d405a4a7b82ea 0x29fe3de863894fb))) (q (q (w 0x19944854a818d06 0x2a1630886389507 0x2d2543c4071215 0x2502544c4090816) (w 0x277c51b4a8b87ee 0x5d40e74a8d8eca 0x7dc0e48a44951f 0x2a4631689ba948b)) (q (w 0x1844341875f09b9 0x1a0e20f89bb0e66 0xf52369c6890da5 0xf7c1e44a938806) (w 0x1d3c2374a95869a 0x2a5e2c585a08e9f 0x29f254cc44d09e9 0xafc5494a7d857e)))) (q (q (q (w 0x5d420283d69527 0x1942549ca93016a 0xb041ea4a9b8c32 0x29de2828a76953b) (w 0x1a243ea87631475 0x1a16385870f0d0a 0x1f54344c7c10ec1 0x7f40ff89009477)) (q (w 0x22fc121895a953f 0x2a8e26384e69543 0x83e10780ab0425 0x1804188830b07a9) (w 0x2a963e087d48427 0x19c2553c9b50c9d 0x1d342374aa98f96 0x1f2439f466f8cde))) (q (q (w 0x2d23a6c43f0e9a 0x2192182c0d7060a 0x274438e4aab8b7a 0x2ab626784ec93a3) (w 0x16dc1408a6710a1 0x171c431884b0b12 0x217a555caab0b82 0x16f4432844d14c6)) (q (w 0x9540134aab9556 0x1e643944aaf84d2 0x29c1f78ab18d4a 0x2ad624e847a9567) (w 0xdd23b3c7dd0ecd 0x25f41b64ab7821a 0x2aee30a864e9573 0x2af602880530719))))) (q (q (q (q (w 0xf7c32789a90831 0x25f41b74abf8c82 0xca42f18abe9583 0x18c413b83889587) (w 0x286e2c48a1a958b 0x27020fbc1f71395 0x140431d49cb868e 0x266e4cd86c28a03)) (q (w 0x1b12563c4450b49 0x2b2e3e28ac98f16 0x1d4a566c09505dd 0x18e233cc46f0cf2) (w 0x43426e47539582 0x2b3e31489629583 0x572568c329083d 0x15940ae4ad383ce))) (q (q (w 0x27664ec875e95ab 0x1d442374ad782c6 0x2b6631688dc8ea3 0x169a56dc9ef0add) (w 0x99c1be449b8936 0x1bbe3e086ee95bb 0xbb2343c6870de1 0x1c5c56246f1812a)) (q (w 0x4d44bf4adf8e6a 0x58a346c68d0c66 0x1a84053497f93b6 0x1a2e34586c68d43) (w 0x193a361c7c10d85 0x28ac36246c78bba 0x2b860ee856e9457 0x2b8e19d83350169)))) (q (q (q (w 0x2b9609a86330715 0x194c573ca3b09b5 0x2ba630e84da8ca7 0x1c243af8aeb86e2) (w 0x2bbe1218a3695db 0x2bc6098812f1331 0x136a579c34506d9 0x2ab423d4af58c2e)) (q (w 0x268c5724af7889a 0xf7c1a684171347 0x2bee29684da95f3 0x160e2c18585130d) (w 0x9a2c2c07908b1 0x58a57ec11f0232 0x28ec3284aff821a 0x134407a4b0195f6))) (q (q (w 0x2c164cf86389607 0x257a583ca3d11e9 0x2a043e84b098b82 0x1e2c387836e9503) (w 0x262c32d46c58d8a 0x222a4c5c92b1282 0xd141c64b0b8b8e 0x1b163628162961b)) (q (w 0x107a587c5030c75 0xe42588c1611336 0xd541be4b1384e2 0x1b1608686c4962b) (w 0x56e1b789db02b5 0x194258bc75708dd 0x2c6e3208b198a6a 0x1d7c0898ae90ea5))))))) (q (q (q (q (q (q (w 0x2c7631c87bd0fa6 0xdbc58fc9cf09b5 0x2c8e1d188dc9643 0x2c964a6863311b9) (w 0x56e09a834502b5 0x189a3b5ca210ed5 0x283c26c4a218b1a 0x1a4e3dc8692941f)) (q (w 0x1952593c2f50711 0x1ee43a14b298a5a 0x1f2433680128e87 0x2340fd81ae9657) (w 0x2cbe0bc81a8965b 0xb92598c2c10461 0x2cd61268b338582 0x199259bc12b09dd))) (q (q (w 0x2a0454d4b39880e 0x2a943284b3b8c26 0xdbc3068aa58e16 0x2d259ecb3b0ea6) (w 0x18443a94b3f8ff2 0x2a043284b418c3a 0x2a96552836e9687 0x2d1630986111641)) (q (w 0x14745a3c10d1679 0x2d2e1408a1a9693 0x15462aa84750aa1 0x19422aac5c71101) (w 0x1ef43ea86390c1a 0x1c2438587d30f82 0x2d3659d89c10e13 0x1c2659d870906d9)))) (q (q (q (w 0x2cee13f85fd0b69 0x2d3e23984790a99 0x1c225a8c4c709d1 0xecc4414b538a3a) (w 0x13625aac247169a 0x2d663288b578c2e 0x1f043e987d50ebe 0x19525adc7bf0f7a)) (q (w 0x2a1426c4b5d8bc6 0x1f543e0876116bf 0x10e45ad85e30caa 0x2d4c1198b550b52) (w 0x192416589f90a3a 0x16a421c8b5e96a7 0x1ef411982471082 0x1f043b087d10fa6))) (q (q (w 0x2d2c42147618faa 0x19543b0870896ab 0x14745a48b530bc6 0x1c2632482cb13f2) (w 0x18b447f8b4b118d 0x16f448286390c56 0x1f4c3de8b4d10ea 0x1d862f186550fa2)) (q (w 0x1c243b085c11205 0x1cc06e47098a3a 0x18e44c08a3c80e7 0x27e654086548ec3) (w 0x19925a4c7670f75 0x2d7e2618b5394c2 0x15e25b0c0f706dd 0x103c05a4b638986))))) (q (q (q (q (w 0x27544194b65881a 0x2da62e3887496cf 0x2dae43c89e11095 0x220a5b6c3451381) (w 0x21c25b7c247047e 0x2d7c2bc4b718b8e 0xfec1fc80b496bf 0x125c249845287f7)) (q (w 0x14142268af716e7 0x153428a84ec95ef 0x2dce27f844d16e6 0x2dd60fe820b0aa1) (w 0x137a5bbc4c709b5 0x24125bcc43901ee 0x2bdc5b94b7b8b7a 0x9742c485a295ef))) (q (q (w 0x2df612e8a4a8b47 0x136421c85c11206 0x192457b88ff098e 0x224c47e88f90a3a) (w 0x1f4c3af8b7b0e12 0x231c31686390f7a 0x2dee2ea85a895ef 0x185c21c89030c9a)) (q (w 0x136c27082330b32 0x2bdc419810d146e 0x1f4c3ea87110ebe 0x1f1c3de87c10e7a) (w 0x18b428e86390f7e 0x185c3264599918e 0x131c507863895ef 0x2dfe22684ec941f)))) (q (q (q (w 0xe322ccc59916d1 0x13dc5af4b818256 0x2e0e0c5855296bf 0x15c3f28a770fc1) (w 0xfdc2124a7780b2 0x111e2188446970b 0x37424f808d0aa5 0x20941fa88f4970f)) (q (w 0x1f941fa88529713 0x2e3604681a69717 0x2e3e315862d11a1 0x2e4623884770a99) (w 0x29625c9c51707ad 0x145c5c981a70122 0x69c53e82ea972b 0x15445ca854d093e))) (q (q (w 0x2b125cbcb91169e 0x12742a64b99868a 0x15445ca8b971737 0x17543264b97969e) (w 0x136c119861705de 0x147407b81a515da 0x1d7c3df87c10faa 0x29925cec7bd0fa6)) (q (w 0x2e445cb819b03e2 0x16a44764a658aa2 0x10e432685d50b36 0x136c27082330c2e) (w 0x20c4462810d14e6 0x1d7c51e8b9d14ca 0x1ef43e087d30faa 0x154428e86390f7e)))))) (q (q (q (q (q (w 0x1dc1e04a658c92 0x2e765ce8638972f 0x2dfa5cfc6490aa2 0x18a45c788d709fe) (w 0x145c0d38b9f0c5a 0x374249854d0a2a 0x2dd419d8075011a 0x2e225cfc6490aa2)) (q (w 0x1efc3e087d5147a 0x14745308ad90c72 0x20925d0c6491722 0x28f43fc8ba387ee) (w 0x299c3df87c10faa 0x2e7c28e8ba10fea 0x1a963cc86a49743 0xcbc1f68ab1014d))) (q (q (w 0x2dd4212431d863a 0x16643248ba1065f 0xb6457e81a687db 0x2ac60ba83d90582) (w 0x2ac457ec5c710e5 0x2e445a78551016a 0x1f043ea8a3d0c92 0x2ac628e86390f7e)) (q (w 0x2ac655885c70fd1 0xcd4558862d16e1 0x2e845cf83ed066e 0xfb6324859916ea) (w 0xecc558c5c710d9 0xfb6384859907da 0x153424e8979135d 0x2345ce81a70a2e)))) (q (q (q (w 0x154405682010676 0x298447a4b9f8c92 0x1fe651e87f91743 0x2e7c3fc8ba307e9) (w 0x1f543248b910a3a 0x1fe631c87bf0f82 0x37428b84930a99 0x2345cb8b9d034e)) (q (w 0x18dc1b382010676 0x205a2a8c6490aa2 0x16c5098b978b82 0xd9c1e08a6500ae) (w 0x15463fc85510c6e 0x15443fcc3370781 0x20ba2a8c63706ce 0x14742a8862d168e))) (q (q (w 0x17843a6846e8aa3 0xf4326859b0bae 0x136c27086170992 0x1f043e987d50ebe) (w 0x4343df87bd14e6 0x223c415862d14ce 0xfb42a888951132 0xfb638485990a3a)) (q (w 0x15462828b7516c5 0x2e223a6c4af0af1 0x14145ba874d14c2 0x1f5451e86490aa2) (w 0x147431c87bf0f82 0x11c423b85528e9b 0x1d345ce8a7688e3 0x11de28e8b1d02a6))))) (q (q (q (q (w 0x2c7423b84711715 0x1efc3e087d5147a 0x19242a8851d0c72 0xfdc4a083f488e3) (w 0x154622684f288ef 0x11ea2a9c7cb0dc5 0x2782371c8051016 0xcba3a6c8051016)) (q (w 0x44c4d8432f8c92 0x1cf43de87111556 0x28f43e887db0fa6 0xcbe238832e8fa3) (w 0x2782238c5c710fd 0x5242794805900a 0x284e0898aa49017 0x108419b86651615))) (q (q (w 0x233c5af432f865e 0x18b45c78ad90fea 0x19245ba832f0843 0x226c44b89e0865f) (w 0x299458e884c94cb 0x19245ba8421065e 0x1dc5c3432f8a3a 0xfd44ba4a658986)) (q (w 0x29ce2a0820514ca 0x10e449784f708a5 0x1d7c26d84e1098e 0x43431c87bd0fa6) (w 0x29de25784b11076 0x1efc3e087d5160d 0x29cc4ba8a610c72 0x14743248a6514ee)))) (q (q (q (w 0xd9c1e082050a82 0x4a23a6c74d0c6e 0x27840d380230036 0xfd40ba83d905b2) (w 0xcec19a8205016a 0xd9c3fc874c94cb 0x16a4431474d8c6e 0x10e432685d50bba)) (q (w 0x136c27082330c2e 0x4343ea875f15da 0x1ef441387c10fa6 0x1fe631c8b1d0f7e) (w 0x21423a6c51d0e9a 0x18b42108a13040a 0x108628e86130c1a 0x225c44d89e10ff1))) (q (q (w 0xfb419784210e9a 0xcbe384851d0b32 0x1b5a1f6c25d0b51 0x242a210c69f0f92) (w 0x108405345998cd2 0x1d360898b3c8843 0x2e1a3fcc22d0c4d 0x12a539c2ef0082)) (q (w 0x124c53982d701aa 0x5e42a68027092e 0x2ad40cd819f0342 0xf5c5498b930582) (w 0x2e445a7840707aa 0xcbc3fe890b06b6 0xd6c549419f8c92 0x24145b9883294e7)))))))) (q (q (q (q (q (q (q (w 0x18ac314810d11fe 0x14743248761167a 0xdc20cfc19f11be 0x18e43098611163e) (w 0x29de57687d30f7a 0x171c4144aa5821a 0xe6c1ce8b47156b 0x67e0cf832f0a3a)) (q (w 0x241447f8b4b10e9 0x16f431589030b8e 0x242a576c7610b82 0x23f44f04b0796ca) (w 0x23d24f0c19f11f2 0xfea5a7c3f107fa 0x2341ce883b0fc2 0x5ac07b810d034e))) (q (q (w 0x1c7438883c91362 0x1f3c3ed87dd0e7a 0x2d3c1a38641147a 0x25d41ee82050a3a) (w 0x2cfe4738b3e92eb 0xff4412894107f5 0x299433288f4969f 0xcec5a7839d06ce)) (q (w 0x13ca402c80512ea 0x199c4024a658296 0x199e4ba833b169e 0x26c408686651091) (w 0x28f43ed873d0e22 0x2d3c333851d073a 0x67c4f089750676 0x2a1c197419f865e)))) (q (q (q (w 0xd1c3208a128ccf 0x215428e866711be 0x2b9c3284667833e 0x199e3338a82900b) (w 0x214a4bacb471091 0xbaa3e8c7d10e9a 0xdba4f0c49d093e 0x1c443af8a8395d2)) (q (w 0x1f1c3de873d0fa6 0x147435d897495cf 0x67c33387d1073a 0x73a0cfc32f0a3a) (w 0x27544534667828e 0xcbc0cf88930fa3 0x2a24485419f8e12 0x5f404a847a865f))) (q (q (w 0x1bf2384c1a9035e 0x173415c846f0d02 0xdb4327821905f2 0xb92340c641078e) (w 0xcba37ec1ab079e 0x8cc51b497583f6 0x2cb437e80f715d3 0x1cf4388832f011a)) (q (w 0x23f40cf86390f8e 0x2a7c197c62d0ffa 0x1a041c44a9f8a5a 0x1c4c38e87d50e22) (w 0x237c3ee87c10e7a 0x2a7c3dd87bf0f8e 0xb2c29285370c72 0xd1431688fb11ee))))) (q (q (q (q (w 0x25d4197468187ba 0x237a197c7fd11fa 0x18b4340832f0ec2 0x19d4365432f918e) (w 0x45433ac16f0026 0xdb410c80e30376 0xe2c1e383c91362 0x1cf4389871d0e22)) (q (w 0xd143dd87c70fba 0x29641ed46818c82 0x72c0d582d90122 0xce45b441c98392) (w 0x23e40e480b512eb 0x72618187fd11fa 0x1a02181c52d0ec1 0x18b431c87610a4a))) (q (q (w 0x1fec0cf81c911be 0xf740c588c711ee 0x10e426c41c9865e 0x50426980f4865f) (w 0x9c23d81750232 0xafc1608a59016a 0xbbc1738acd0122 0x1c2607b87088283)) (q (w 0x506177808d0281 0x28dc01382331665 0x2cb407b8119023e 0x29f41724a9f811a) (w 0x29641ea4a7d8356 0x2d1e04882e11667 0x2a7a0a0c14114fa 0x1ff447c819f14e2)))) (q (q (q (w 0x1c241b84a9f8c5a 0x18e43e3873d0e22 0x67c54f81410466 0x18b43fe88fd11f2) (w 0x296454e4141868a 0x1c2608c811f004e 0x188c43a8b3b1209 0xf5448585c50b76)) (q (w 0x5e41728aaf1206 0x2d415f83d90332 0x23e40a081fb03de 0x26620a0c7fd11fa) (w 0x1cbc3c745bb8202 0x161e00985870cfe 0xdb410e85830bae 0x1f54388861f0c9e))) (q (q (w 0x1f743e0873d0f56 0x14dc08a810109ae 0x1eec3df87c70a4a 0x18e43b087530b82) (w 0x23ec32083450c5a 0x50446f87fb11ee 0x17440b783ca8283 0x14dc340846f07d6)) (q (w 0x1eec3ee871d0a4a 0x19fc39787570c82 0x4c33987b90d96 0x4541a2836d043a) (w 0x1cf438889b10202 0x1c240d745838f8e 0x1ff447c819f0ce7 0xb640488b328d03)))))) (q (q (q (q (q (w 0x1c261998b688d97 0x1a0406b81ef016a 0x23f43fe81410d96 0x1f744e4414191f2) (w 0x1eec26b85830d03 0x18b431c87530ec2 0x1fec2c1c641068a 0x50446f88fb11ee)) (q (w 0x5060c588c70392 0x29640e4c17907ad 0xbbc1608091004e 0x125406e475785ce) (w 0x5e4094847b007e 0x29f40d781ab02fa 0x14b457b8afa807f 0xd9c0a083be8f1f))) (q (q (w 0x9745b441418c6e 0x165421c89030b52 0x14e432a86850baa 0xdbc38587c10faa) (w 0x50442a8113068a 0xefe5438141918e 0x21543a6c5390e99 0x5042968aec9393)) (q (w 0x171c1d0887494b3 0x172c4c34a7d8282 0x187c327836d043a 0x1cf43d587d50e22) (w 0x1efc3e387dd0f82 0x19041a386390f76 0x18942d883908f57 0x52c27d84ef09e6)))) (q (q (q (w 0x18a448588ff120a 0x135c3d545b18c56 0xd1c3a981150202 0x23dc3fd85370a4a) (w 0x16c62d8876111f6 0x92c33687c90dc1 0x5e4094466d8026 0x1d860d781ab008a)) (q (w 0x2d43d5c08d0dfa 0x21d2201c403080a 0x171c174890304ba 0x23415385d50b2a) (w 0x2d941e3864f1582 0x242c38e87d50ec6 0x18443ee87c10f16 0x1d4c383870b0e1e))) (q (q (w 0x237c1a386411362 0x23f40cf83670806 0x20cc08681410ffa 0x2cf2174c3dd14fa) (w 0xfa201c10d0a72 0xf4a01fc757168e 0x25416e847b02fa 0xfe1ad803f0ec2)) (q (w 0x10e42ca8a551205 0x1d8c3278ac10baa 0x1f043c589050faa 0x1c2c38786110c52) (w 0xd1c32089b10ea6 0x2154174803f11be 0x23e40cf83670806 0x4340a087fd11fa))))) (q (q (q (q (w 0x2c1a01fca7d1066 0x237c52c89010406 0x5043fe88fd077e 0x20cc2018855007e) (w 0x34c54942e994fa 0x11ec01384990096 0xf5c0be8179032e 0x1d5c5a382e50582)) (q (w 0x23f447c8aa50466 0xba41ad803f0ffa 0x29f4419840310aa 0x80c54940d38282) (w 0xd6c069852d1202 0xfc0a087fd11fa 0x29f4419840310aa 0x24142fe866a81a7))) (q (q (w 0x240431489771216 0x237c1a38a590ea6 0x100c42a82e901a6 0x20cc08687fd11fa) (w 0x2d9201fc03f14fa 0x1ff447e890b12ea 0x8c2069c03f0282 0x1b2c33941978b16)) (q (w 0xfc0cf88f901a6 0xb6c1ea42e98ffa 0x11c53980db0946 0xd6c1b382e90252) (w 0x5f423d8179035e 0x1ff401f86cb0356 0x50406988fd033e 0x3a40d742db91f2)))) (q (q (q (w 0x16a41718aaf0356 0x175421c85951206 0x1f543b1864f09ba 0x1c3c30887c10f16) (w 0x4341b787530e16 0x296448085b11066 0x5043fe88f9033e 0x19041a380d3007e)) (q (w 0x34e4e482db11be 0x29ca16dc0d71451 0x1c244bb42e381ae 0xb8c46f8a591202) (w 0xfc0a087fd11fa 0x29da01fc9c901a6 0x170444140d38a5a 0x171c43c8aaf0283))) (q (q (w 0xecc04686fd05c7 0xba61fa8b2d0232 0x1c721dfc52d1679 0xf2438383d38fba) (w 0x23ac1a286411362 0x59c2ba440391a6 0x3dc0b583bf0806 0xf740468b2d0356)) (q (w 0x1cf4391416785d2 0x1f6c201c3c9077f 0x193a202ca3d02d6 0x23d42d8c6411502) (w 0x298456c82e90baa 0x100c3e3467382ce 0x3dc0d4863902d6 0xba40b38ba08807))))))) (q (q (q (q (q (q (w 0xb9c08c82e285d3 0xf1c0b582a70352 0x1c1c3ee871d0792 0x100c32083471362) (w 0x19cc17483470c82 0x59c5308ad90766 0x59e01f819f07ba 0xb8e2968a810c99)) (q (w 0x24fc494858311e9 0xfc0b3842485d3 0x10920b3c03f073a 0x160c47344039516) (w 0x201c252818b0806 0xe744674403921a 0x59e01f81670806 0xb92201c7ab07e9))) (q (q (w 0x100c21246738592 0x59c01f819f06ce 0x1c4c55e82e88807 0x18b431c87bb0fba) (w 0x19ca174c18b068a 0x3a4094801904b6 0xffc04681ab035e 0xba61b382e914c2)) (q (w 0xc4a338c6710025 0xba4212431384fe 0x100c0b3803f033e 0x59c31b83670782) (w 0x2340b581aa85d3 0x1c741ee8a610792 0x237438387dd084a 0x4341a386411362)))) (q (q (q (w 0x100c174882f118a 0xba60b3803f033e 0x5e40d480e709e9 0xbbc1608091004e) (w 0xb8c49785d505ce 0x2bec2628617098e 0x1f4c3af84b11222 0x39e11986390f7a)) (q (w 0x28dc07385771265 0x1f1c473873d0e22 0x18b408686390b06 0x201c48688cf1076) (w 0x67c17484af094a 0x1092073c1670316 0x39c01f82e987e2 0x64022867287e3))) (q (q (w 0x6ac0d780e90252 0xfe61fc83fb011a 0xd2c1a48241132d 0xfc41fc842487f7) (w 0x59c01f819f06ce 0x28d44a0416781ce 0xfc07381670966 0x59e29c8b1c81cf)) (q (w 0x21441f8c5391425 0xfe6309860d0c5a 0x100e0098aa90d69 0x1ae4252c6a5014d) (w 0x12c62268584895f 0x1616263813509cd 0x21aa352c44d0b65 0xfc5c2816701ce))))) (q (q (q (q (w 0xfc17480e707f2 0x4341ce882682cf 0x1cf442887111362 0x2aac42987c70b06) (w 0x1d343f1885710b6 0xfe657a865085d3 0xfc073816705d1 0x39e18582c4807f)) (q (w 0x163a0a8c05902a1 0x12cc3004167886e 0xc2e21a84d485d3 0x17fa144c05b0511) (w 0x16c14544d58966 0x53e02c814e8517 0x19aa182c4b30609 0x14409e4583880e))) (q (q (w 0x4fe028813e827b 0x112a25dc4a70975 0x13c033444b80aa 0x1a6027806880cf) (w 0x156a2aec4ab0ab9 0x12ac2af455b8956 0x12b625685fa8abf 0x9ea21fc429087d)) (q (w 0x14409d427b80a6 0x163e43e8b6a8277 0x84a2fdc04f138d 0x18cc4b742138966) (w 0x18060288af08bff 0x2e5218ec32d0639 0x19fc00946cb88f2 0x19de33b80128cff)))) (q (q (q (w 0x29a009c67b0025 0x1a7c053467b8d46 0x29e35380a68d3f 0x392065c6ab0195) (w 0x1ab407246a38d5e 0x88e36f822281cb 0x174a237c75508dd 0x1eb430f45d38f2a)) (q (w 0x1aae3d7861e8d4f 0x18d230fc7b10c3d 0x1ecc31a46ad8f6a 0x18d63db86348d5f) (w 0x392323c7cd0c8d 0x1f7411140e58fba 0x174e3ee85d28447 0x32a36fc7a70f49))) (q (q (w 0x1e2c3b640cb8f4e 0x1a8e3c586a28dfb 0x1a9a384c7d30e3d 0x1f0435546a78fa6) (w 0x1c1639e87048d57 0x1dd2379c73d0de5 0x1f24373470b8f92 0x1a7e3e4869e8dcf)) (q (w 0x1a62357c7c90d5d 0x1f2c3a046998f96 0x19c63e586708e23 0x1d22389c7cb0e9d) (w 0x1ee4358471d8f72 0x1ade3dc86b68d63 0x1ba2372c7b90dc9 0x1ee431a46e98f72)))))) (q (q (q (q (q (w 0x19de3cc86768c6b 0x4a38fc77f0ef9 0x1dfc05340138efe 0x11be3bf846e814f) (w 0x1a7234ac72f0d29 0x1cbc35e469d8e5e 0x1b3e39786ce8d7b 0x1cb236ec72f0db9)) (q (w 0x1cbc33f47238e5e 0x10de21b80268cff 0x9a218c431004d 0x10d4013447388e6) (w 0x109e2138026886b 0x9a219c433004d 0x2004013447988f2 0x1cbe48780268e5b))) (q (q (w 0x9a39ec897004d 0x24ac013474190f2 0x1d3e48e80268e93 0x9a3aac859004d) (w 0x24540134757923e 0x1d8645880268ebf 0x9a3b1c8f9004d 0x248c013476d9196)) (q (w 0x1df641b80268eeb 0x9a3bfc927004d 0x8c23d40279232 0x6e00d847a8047) (w 0x112a012c02508f5 0x109a225c4a90856 0x17421944279006 0x11ee026872c8867)))) (q (q (q (w 0x1cf2396c8090e5d 0x1fa43a0472f8fda 0x1d0641287488e7b 0x1d523a4c8170e9d) (w 0x20643ab474f8fca 0x1d5e407875e8eab 0x1d8a3afc7f10ec1 0x1fd43b647618ffa)) (q (w 0x1db640e87748ec7 0x1dfa3bac7e10ef9 0x204c013477d9042 0x16163198584804f) (w 0xf6a3bfc18308f1 0x1e2e23c877f06c6 0xf6a3cac3450715 0x1e2e28b878b06c2))) (q (q (w 0x14a429d863d0ea1 0xf623ccc6550c9e 0xfd61fa80b502ea 0xfd23d2c5dd1105) (w 0xf5219ac3350676 0xf5a3d3c35b080e 0xd2c4cb477f8efe 0xd8423c47ab8692)) (q (w 0x25ec38a47ad86c6 0xd143ca836f0f5f 0x109c39689988f63 0x1ed635487808f67) (w 0xe3409582a302d1 0x175c4fd42a384e2 0x59415247b7863e 0x1ee604682e482cb))))) (q (q (q (q (w 0x228a3dfc99b02c5 0x1bf427447c18c76 0x9cc30047c98e32 0x94011876c8c03) (w 0x1f364f98ae48f97 0x1d3a300c2750c01 0x238a3a7c0250046 0x11523e9c0250046)) (q (w 0xc8420c4455889a 0x1f9631084ec8fbb 0x1fb601180250e5d 0x6bc0d5811d0311) (w 0x201e25b89fa9003 0x107241bc125035d 0x211c41dc1e7065a 0x21664d0873107be))) (q (q (w 0x216642c850312a9 0x216457284fd1295 0xf7c1a688470c76 0x21e627e863a90b3) (w 0x22c657288979296 0x216632d885911e5 0xae2465c32d0831 0xdba37cc16f0df2)) (q (w 0x4743b648f9821a 0x170c4ad490d824a 0x216432d8964921f 0x8c00d876090b3) (w 0x6c3af4911804a 0x136a48ac0250046 0x6c3f649198996 0x247627c85748fdb)))) (q (q (q (w 0xb5248fc4ad0c15 0x229a03ec32300fa 0x4bc07243238cca 0x7940b149238996) (w 0x1ec0d7492780ca 0x1ebe3d783709257 0x1f4a3e5c01b0f95 0xeac46047d38036)) (q (w 0x2b5426d492f9212 0x131c09a89338b0a 0x2b2437e88791296 0x43438a8719131a) (w 0x24ca458c9f31162 0x1c3c3b38ac91366 0x24ce09a84c70e0e 0x23cc423834d1161))) (q (q (w 0x19ec38e844a9163 0xfac1f4827700ca 0x2b941c684e902be 0x1c3c4d087671592) (w 0x4d4319834d0e0e 0x157438586d692df 0x143403281b903da 0x136c0af815d0b0a)) (q (w 0x1c644c68ac90dfa 0x1b5e09a84c70e2a 0x252c263896f11f1 0x25a44588955123a) (w 0x25941a6892f021a 0x207c49d884711e6 0x15da42cc8590cb6 0xe6441648b1896a))))))))) (q (q (q (q (q (q (q (q (w 0x24be2e18840923b 0x25be28f852b162d 0x16cc2db830f05d1 0x25d61358ac685d3) (w 0x189a4e3c5890b41 0x14bc26d40ef81de 0x1d9c35f49c9820e 0x1ccc4c689c88d7f)) (q (w 0x6c01187629427 0x2182467c8cf004a 0x2452514c1e703b6 0x24562f588b5916a) (w 0x106a51ac23f1485 0x27a44d84a599422 0xdc244808294ef 0x2c3c4754a7d9582))) (q (q (w 0x2a2e2e18862950f 0x57a549c5c3129d 0x1d3a54fc051009e 0x23f4488474f8036) (w 0x5b409686a291fb 0x2c5c4cb86a90996 0xabc15582b30ea2 0x240a096c10d068e)) (q (w 0x1fc096416d8b86 0x1f416a82d10102 0x2adc38687030e1e 0x28441b6407d847e) (w 0x2cc055833e80ff 0x4b627b84ec8167 0x2582351c4410b3d 0x147c26d49118b7e)))) (q (q (q (w 0x4ac0ae4aa98992 0x2bb64ea8966955f 0xd1c47c4af191b2 0x2c1e4ea896895ef) (w 0x10641ee866512d1 0xcb44d8897b0e66 0x23040868b071212 0xe6446d88f3108e)) (q (w 0x216432d896511b6 0x94011873c90b3 0x13f42774b078036 0x21f643e8b069667) (w 0x2164583c65b1111 0x10b4217868090b3 0x2d3e21081ec968f 0x131c2658403027d))) (q (q (w 0x132428684da8807 0x2d7e506895e8a1b 0x2d8e18d83e10831 0x2dae0ea83e30835) (w 0x2dce216842909b9 0x287c26d84850a79 0x1dc43bd855b098e 0x1436286869f094a)) (q (w 0x156e33c87730a79 0x1dc626d848509b9 0x12ac2b64b758e26 0x10dc3134b85894e) (w 0x1d0c21f4b87886a 0x14402781609713 0x2d1c1a688c89717 0x156e3b8855a9723))))) (q (q (q (q (w 0x2e561298acd0049 0x58a5cec1e10835 0x2c4a5cfc06503c6 0x1eac3a84b1387ba) (w 0xc9419688929743 0x2e9631688a89747 0x2e9e1ee8665127d 0x15d2551c62b1545)) (q (w 0x79c20d4ba989ee 0x6c011877c9757 0xe2a49ec93d004a 0x1c2c2af43eb87d6) (w 0x1dc458b470b8e7e 0x2eb630b86430c8a 0xb44167848f0105 0x2ec62c585a6975f))) (q (q (w 0xe2a5d9c1e30cf5 0x2162300c3890c02 0x133c31348598b8e 0x26764ce8418976b) (w 0x2ede31689d510e1 0x27ea42cc859160d 0x226644c87eb112a 0x2ee654f8b7313f5)) (q (w 0x136255ecabd0fe5 0x1d8a5ddc42d0852 0x12ac2b44bbd86b2 0x17843264bbf894e) (w 0x4940134bc18a6e 0xf225e1c861023a 0x4c40b04bc58376 0x78c20f41d783ae)))) (q (q (q (w 0x27ea5e4c32b178f 0x19c25e5c8231252 0x2f3e3508bcd846e 0x2f462c682850b69) (w 0x2f4e3f1885713f5 0x2f563a88581132d 0xfae1a6813107d5 0xe2a5ebc1b30791)) (q (w 0x2f5c20d4bd9836e 0x70c2b54bd787c6 0xcec4e24bdb836a 0x219408e87548677) (w 0x2f762968b428eab 0x2f7e3ea868909c1 0x2f8626983590c4d 0x79c19689f10ca1))) (q (q (w 0x14b44d54be38c82 0x2f9607b84dc9357 0x297a5f1c52d17c5 0x1db25f3c4b903ca) (w 0x19325f4c35906ae 0xdf25efc52d17be 0x13445204beb823a 0x4943b14a41829a)) (q (w 0x4943aa4bed90a2 0x9ac397475590ca 0x2fbe37e871890cb 0x5bc5f8c6cf162d) (w 0x2fce1e383c90b9a 0x18ea5fac3c901c6 0xc3c1444bf789f2 0x2fee2db85b317f3)))))) (q (q (q (q (q (w 0x2bdc5fec9b51479 0x193c4da836c97ff 0x300e2ee82431803 0x2c5a4f8c9f10ca9) (w 0x3016326863d0c7e 0x301e1a783510ce1 0x40e031810302c5 0x2cde5648b3702b9)) (q (w 0x6f404286990d41 0xdc2604c191032a 0x9045e74a5d94ba 0x22c628e88b0979f) (w 0x1612605c22b0589 0x7225f7cae517de 0xd8454e41c986c6 0xbc0188a5c953b))) (q (q (w 0x3036124837094bb 0xdc4607c03d1581 0x58c360897b131a 0x302a608c10914ba) (w 0xbc3df4c0b860e 0x1efe0848a43083e 0x304e20d8a1115ed 0x1b1260ac9a90c9d)) (q (w 0x273c1b74c1783ce 0x1ae409e4c1995f6 0xe341c486770382 0x30760ec841a9837) (w 0x190446d4c1f87ce 0xcc0424c21918a 0x30962c485b69847 0x16a2613c8e70fa5)))) (q (q (q (w 0x7740ae4c29892e 0x139c35f815c9857 0x136c4ec815c89cf 0x4343d84c2d83b6) (w 0x30c64bd88f8985f 0x1994330831109a9 0x30d64d987189867 0x2bba61bcbf711d1)) (q (w 0x21e4474810d1266 0xeac41888731156 0x2c3c47583b7076a 0x2242577c39f118a) (w 0x8cc11f89c70bda 0x21e449988e89873 0x20c458788eb06e2 0xe7c4628345076e))) (q (q (w 0x21cc1d588ab1872 0x43457788ed076a 0xedc1d588311156 0x30ee4c6876895df) (w 0x16fc61ec3b510e5 0x22aa577caef11de 0x27f40af4c3f8756 0x152c3e949fd871a)) (q (w 0x196c3e9c8e70a86 0x19841ff84d491cf 0x29b45bb4c418cca 0x199420684d49887) (w 0x79c20e4c458cc2 0x79c0868a42988f 0x22ac1d28c391062 0x16fc1cc88ed11de))))) (q (q (q (q (w 0xcb458788eb0b86 0x196a61ccaef11be 0x19642fa8c49893a 0x3136284863a9897) (w 0x41c4e489d915a5 0x131c6268831026a 0x239c429887911d2 0x30e44628b0f11d6)) (q (w 0x26e2473caef11be 0x170c47649b9868a 0x107c508836e95df 0x20c261cc1e10226) (w 0x24cc47c4c4f989a 0x2314628c345021a 0x20c447483a31156 0x23ac1dc8879075e))) (q (q (w 0x239e4738873161e 0x180630e86110c01 0x4cc629c2fb1565 0x201e25c88068267) (w 0x139262ac25d138d 0x27ac26c4c57898e 0x31562f68c5493d7 0x1a7e34f86970105)) (q (w 0x1e524f7c9ef0ad9 0x8cc1be49ff93fe 0xd74142839098b3 0x317630c864c98b7) (w 0x19ca272c76b09c9 0x1942339c25b0122 0x43457d476b93da 0x14b458049ed898e)))) (q (q (q (w 0xfec1b74b01898e 0x18f432743fb86ea 0xc7c3db89fb18bf 0x317e2eb8c5e98c3) (w 0x167c11984391461 0x2c7a518c589138e 0x2a6c32888f90c2e 0x1a245414b1f821a)) (q (w 0x2c7c3ed87d513be 0x318e2968b1f821a 0x1424281883111d6 0x319631d88e711e6) (w 0x19c43d580f906dd 0x1eaa633c6a10cf6 0x31a61ba836d0212 0x22aa4bfc97f06e9))) (q (q (w 0x27ea632cc650732 0x15a22abc5590aae 0x269c3b444e589ca 0xcac0f4841e98d7) (w 0xf940f489fa98db 0x31be20c841f183e 0xa3e1c4828f06d9 0x193c24585210ea1)) (q (w 0x18fc3284c718ca2 0x31d62988c6098e7 0x277c38d828f0831 0x193a147c3451322) (w 0x42c3384c778c32 0x18742744c7981f6 0x16dc2c48aee98f7 0xe3c138827711de))))))) (q (q (q (q (q (q (w 0x231462781350c66 0x20ec4754aef98ca 0x2bbc4d08731161e 0x14b42b5483b989e) (w 0x23a263ec1e715df 0x20ee41d8c7f90f2 0x263459b8b7711d1 0x14b462387330e72)) (q (w 0x313c47388f303ce 0x32042628afa9903 0x1ccc4c688e711e6 0x23ba640cc4f188e) (w 0x25cc474844d0b7e 0x2f9c640810b0c02 0x1ce44d087670f12 0x23844728c470e62))) (q (q (w 0x319446288e711e6 0xcb441d8449189e 0x23a426389729903 0x320439884fd0ece) (w 0xcb458788eb188e 0x11246278c65118a 0x2b5c57d483b9076 0xd3c6038c7900c6)) (q (w 0x18146024ad78c3a 0x1c544d386a9096e 0x14b438c87890ade 0x1c643c48be703ce) (w 0x23cc3fb88e111ca 0x23ac1f383e511ce 0x3194462883b161e 0x4d463f4c47989e)))) (q (q (q (w 0x2f9c3c6868b02c2 0x79c47388f300ca 0x31944628b0f11d6 0x177421f4be7989e) (w 0x2aa460284d90216 0x15bc2af84b70a22 0x26344d3878718fa 0x14b40f386c10d86)) (q (w 0x30ec5bb45118f02 0x9cc2258c7916a2 0x31fc09a838d04ee 0x1a8456b8c470a5a) (w 0x313c58788eb03ce 0x1d2c47088e711e6 0xf9c1f28be70d52 0x239463288c51076))) (q (q (w 0x27ac52f474b8fee 0x116c22c84b50872 0x1134288816100be 0xe1447488ef09fa) (w 0x1d2c30886330c62 0x2f9c35086a90e22 0x1fdc47088e50a5a 0xf9c1f288e711e6)) (q (w 0x20ec58788eb03ce 0xe166278c65118a 0x14461ab835911c5 0x13440a781cd0cc9) (w 0x1692279c4ed09e6 0x30d41c6474b8466 0x1e1e09a834513da 0xe1446f8345187d))))) (q (q (q (q (w 0x57a41dcc65118a 0xdc434588e38522 0x2bec3c389330eca 0x43426381350c66) (w 0x20ec47388f3150e 0x31944628c4f18fe 0x13ae3b384ea8f0f 0x20ee13a82731331)) (q (w 0xe1446f8787187d 0x14842988712870b 0x5840db8ae48f0f 0x23be09a868b0e36) (w 0x22aa52fc7770ab9 0x17843db4a87875e 0x56a56bc3310f6f 0x21cc20a8a87021a))) (q (q (w 0x313c63288c5070a 0xe141d7887282b7 0x56c6178a8697cf 0x4d4319838510e6) (w 0x56e6278c65118a 0xd1408689dd11f1 0xe1461e49dd826a 0x56c61ac8df180b)) (q (w 0x14b451c8afa82b7 0x31fa51cc9a7131a 0x1dec2af415b82b6 0x120431e863f0cf2) (w 0x75c2b789f10ca2 0x1ccc4d3852d15de 0x1ce43c487350d86 0x23ac27181e7083e)))) (q (q (q (w 0x313c0ad8c0511be 0x239c4798c65118a 0x5820ebc8e511c2 0x1b0c0eb88e9026a) (w 0x23ac0f3841f0e6a 0x56c6278c65118a 0x22aa0adcc0511be 0x231462789dd17ce)) (q (w 0x56e0ad8c3718ca 0x2b240ae81e30bf5 0x29741f283e70e1e 0xd140868c2f11f2) (w 0x4d42638be71156 0x23945fb88e90c66 0xe146278c65118a 0x79c20f41d782b6))) (q (q (w 0x30160eb88ea97cf 0x17ea61bcc4f17ce 0xe2c06183e507ce 0x15bc08581570c1a) (w 0x14b451c86511536 0x1e240eb88eb03ce 0x1ccc39c89a1134e 0x23cc4728c370e62)) (q (w 0x313c63288c511ce 0x2a1a061c15b070a 0x313c1c28873021a 0x195431f87b683af) (w 0x176c32747b78ca2 0x148463a4c378c7a 0x1cca3dbc3e70f6e 0x313c0f3841b1472)))))) (q (q (q (q (q (w 0x2a1a61dc8e711e6 0x1edc3ed89df06de 0x30443981d71876 0x23141c280c302b6) (w 0x1fdc47388f318ca 0x2a1a061c8e511c2 0x319446280c3068a 0x30d4602838510e6)) (q (w 0x56452c836e8187 0x5dc28d415782ae 0x56e2268a6482b3 0x1a920ebc3450f99) (w 0xe162c48a1b17f2 0x1ede10081f10169 0xdba3e6c23d132d 0x1eac33888e781fa))) (q (q (w 0x19ea52cc23d0492 0x1ba433d4a6587ca 0x3240e2867a8dd3 0x2a1e17b856f0ad6) (w 0x107a602c0c11565 0x30ee0ef8c358662 0x25ec4f28a7506dd 0x2c7253ac7330e6a)) (q (w 0x14a46394b1d8a5e 0x14d40828b3c8a53 0x15fe2bf8bd4987b 0xe325eacaf50c99) (w 0x12cc33048e391c6 0x1b8c1b28b86987f 0x311e01280230036 0x13d427684fb029d)))) (q (q (q (w 0x9421a84330eae 0x126a627c6e30046 0xc34118449b8942 0x185c5ee430d8612) (w 0x18e43de898d15f6 0x24e42f587ca8943 0x27ae4f5856898cb 0xdb23a7c85d0e9d)) (q (w 0x21764bd89a718ba 0x16da62ec35507ad 0x162413182510866 0x31d61ae843298e7) (w 0xfe263fc53916ed 0x1c3c4c289b30faa 0x320e29686509903 0xf1c10c82f31331))) (q (q (w 0x174a642c1e9082a 0x28fa2e9c8070c06 0x26345bb4603934e 0x32262ee8840990f) (w 0xb12645c9d511b5 0x1162646c3db0612 0x1f545ea4c8f889a 0x12642234c919366)) (q (w 0x1d2408e8862888f 0x325611d89969927 0x325e4d3851d0ca9 0x2d664c689a716b1) (w 0x30a044c089034d 0x324a64cc6411672 0x6b264dc863024a 0x269c32a4c9d82f2))))) (q (q (q (q (w 0x32862c482e8993f 0x1db2651c2811849 0x3143054ca586be 0x32343bf4ca7818e) (w 0x60c1b18021002e 0x128c0cd81868307 0xb5c16f83d701ba 0x22c00b80490082)) (q (w 0x12630485d28083 0x250401280230e81 0xb5e4da8654830f 0x1ec2251c1351855) (w 0x14e461645d387be 0x2b9438d861e8c13 0x4343d7838c8eff 0x27644e447af868a))) (q (q (w 0x250400d81868f63 0xf840f4867a830f 0x1d02616c419083e 0x6bc0d4809102f2) (w 0x23c606188f0991b 0x1f2a288c3550a21 0x226c3f647cb9272 0x1a8e2c486a28fdb)) (q (w 0x248a44dc35917d5 0x216c5e9492386a2 0x2f2e49f8bca9273 0x19ca201c0510805) (w 0x11ec3d946738032 0x297608a8a5c8f67 0x20ea300c42d0c01 0x12ac2ab483b80a6)))) (q (q (q (w 0x201e25388068aaf 0x2d4a543cb85150d 0x12ac2864b53987e 0x12625380488a1b) (w 0xd025e9c33118c1 0x60a19ec33d015a 0x3ec4914183803a 0x248e3158a0e8683)) (q (w 0x1822201c42d0805 0x18842cf4609820e 0x2fae0be851a941f 0x14bc08984c71641) (w 0x16341268b30987f 0x10840f54b3186c2 0x318627d85748843 0x32a61208237132d))) (q (q (w 0x1952655c52113f5 0x1ae409f4cad8a62 0x5f41eb46b9894a 0x32c615f82e4995f) (w 0x2f52575c98d15d5 0x582659c98d134e 0x2ef20f2c1e500ca 0x95c1be4bbd86ae)) (q (w 0x32de0be81aa996b 0xf521f9c3f307b1 0x3ec48c4cb987ee 0x32f608684da9977) (w 0x29e60be87ad14f1 0xdba087c10f0f55 0x32fe4bd89a71536 0x1962660c60d0c9d)))))))) (q (q (q (q (q (q (q (w 0x1ee41fa4cc39892 0xfd6112822b0506 0x1ee644185b91109 0x25662e185bf12b1) (w 0x17bc0124cc58f72 0x33262f88024998f 0x7c00c8a790049 0x29e404a80249997)) (q (w 0x2b92666c01f0032 0xcb44404ccf868a 0x334e196886e99a3 0x335612a8cc705d9) (w 0x259266bc5bf1209 0x331266cc95b0bba 0x6453c82c119aa 0x29ba662cccd003e))) (q (q (w 0x29be00f8b350672 0x2572598c27d1661 0x16341184cdb8b86 0x337e2e3888299bb) (w 0x19c2670c10d1089 0x1152671cbbb0202 0x152c012445589fa 0x197400f801914f2)) (q (w 0x29e466a8cda99cb 0x934444801f0032 0x339466682c105da 0x339e1ee8a9c99cb) (w 0x6aa4b8c4c712e1 0x29ec5374ce9893a 0x33241b08cdb1112 0xb046668cd519ca)))) (q (q (q (w 0x29ee00c801f14f2 0x16d2664ccdb1111 0xedc0944cdb8426 0x276e4ed815c8253) (w 0xfd465c858d19b5 0xd84160801f066a 0xfd62e38966866b 0xd843d3821317a1)) (q (w 0x170c43742138582 0x269c660838897a3 0x106439887331342 0xb94118831504e2) (w 0x1e540da89fa99b7 0x330418f863f0a6e 0x106c327865518be 0x268439a87d50832))) (q (q (w 0x8cc1b68707130a 0xf7454480b719b6 0x7c3d2888b07aa 0x21ec2c682c106c2) (w 0xd1459887e710ee 0x335453d887510e2 0x6453c82c1199a 0xcd45988213003e)) (q (w 0x333466a816c99cb 0x7c00c8a790582 0x3392675cce5066a 0x339c4654ced8b86) (w 0xd141b689850e6a 0x33546758ced11aa 0x6453c82c1199a 0x33ae6728213003e))))) (q (q (q (q (w 0x17541a28ce719b5 0x90c176890311aa 0xd846728ceb0466 0x29e41608ccd19aa) (w 0x163453d801f0032 0xc2a109c213066a 0x11560108a2108aa 0xd8400f801914f2)) (q (w 0x336e2e3895a9443 0x6417684471442 0x35406d82c104a6 0xb941188301067e) (w 0x33541b088bb04a6 0x6453c82c1199a 0xcd4598858d003e 0xc0419f4a218426))) (q (q (w 0x2882672c2e50462 0x184c1c34a218b86 0x33544ac438f871e 0x6453c82c1199a) (w 0xc041454959803e 0x1ee659a87b88603 0x33a259aca111325 0x93453782ed02ea)) (q (w 0x2a743dc82db198a 0xb046668cd512b2 0x332c00f801914f2 0x1ee60868840849b) (w 0x9324acc1c102b9 0x17044434a219442 0x3354510888314df 0x934598801914f2)))) (q (q (q (w 0x331600f82c1199a 0x339406a836108a9 0xb941768447092a 0x3314510886f04a6) (w 0x163459883350426 0x333466a8ccb049a 0x7c00c8a790582 0x14b44f840d586c2)) (q (w 0x169424c85f68427 0xcd66618186849b 0x111e25986611281 0x196c22ac5430049) (w 0x1152259c4471986 0x8fc16844558a96 0xc9c4fd49418642 0x29e6070838c9443))) (q (q (w 0x2c52598c1e90d51 0x8fc1ba4cc584ce 0x21660e888589997 0x88a115c22b0511) (w 0x28ec32642898b02 0x28ee65487508b03 0xdd2286cc790a19 0x178c327410f821e)) (q (w 0x178429d8654999b 0x335604881ac8a77 0x32b2673c5e10ca9 0x85c4cc4ce98bc2) (w 0x33ae0ce82ec9333 0xfa676c135185d 0x42433f4cef866e 0x7a461a410981f2)))))) (q (q (q (q (q (w 0x33ce1ef841899e3 0x256a3a5c4390e95 0x33d64b089491436 0x33de30686131805) (w 0x184c03fc07f083d 0x33ee43c894299f3 0x33f62a2853f0f95 0x133c5f54cff8cb6)) (q (w 0x160457d4d018a82 0xca44f488f88b03 0x340e0868ad293d3 0x34166618543030d) (w 0x1ac22184bf08b9 0x236c319894a80d7 0x278402281ae897f 0x196a022c09505ca))) (q (q (w 0x18cc47f49e19a0a 0x110c6474d05918e 0x14fc0c34c8f80e2 0x111c4bb4d078a8a) (w 0x2d622380b492ef 0x295a539c44714e5 0x111c4de4a57888e 0x7de22381f6937b)) (q (w 0x2a22530c44714c1 0x111c5b24a89888e 0xb6e22382da96cb 0x2b8a012c4470049) (w 0x111c0114ae3888e 0x6e223801a8047 0x1eda5cac4471729 0x111c62347b7888e)))) (q (q (q (w 0x313e2238c4e988f 0x331a53dc44714f5 0x111c06a4cc7888e 0x111e223845481ab) (w 0x253222ac60d1631 0x18cc4694b1990f2 0x27bc20d4d099286 0x18bc4a149ef83ce)) (q (w 0x18bc43f4d0b92a2 0x943ab4d0d910a 0x34460bd851a9a1f 0x344e0e082f70bf5) (w 0x304420d8cf1083e 0x18440f38c1715a6 0x1cd43878ac9021a 0x2b4e30988f9130a))) (q (q (w 0xdac0ae807d0265 0x1a7453e81db0a4e 0xb5401b843f0e8a 0x1c343818b2105a2) (w 0x1dc45608b73153e 0x2b245cf86111366 0x43430988f90e1e 0x25542f6889e80fb)) (q (w 0x2f9c4988cfb00fa 0x261439a8591065a 0x140c2ea861311f2 0x10e42cf85a50466) (w 0x23e438789b31582 0x1f62c486110c26 0x2724493869d0105 0x140c21f89010e8a))))) (q (q (q (q (w 0x2e8c44982d5006e 0xdfc03e89090bda 0x1c0c5648591073e 0x8cc08687710e1a) (w 0x10e42cf85d50b4a 0x23e438789b31582 0x1f62c486110c26 0x26143ea85d51981)) (q (w 0x167c03e861311f2 0x1c3c4d98ac10872 0x18ec308861311f2 0x140c440407d8b12) (w 0x17b4436832917ce 0x2222099c39f10ea 0x167c2ea81331982 0x1cd43ea8ac10872))) (q (q (w 0x23e438789851366 0x1844309858900fa 0x140c685407d8c76 0x261439a8be709fa) (w 0x335c309832d11f2 0x4ce31d839f00fa 0x2c1a1b5c32917cd 0x2fdc28e888118c6)) (q (w 0x4cc686810d1642 0x1f6308861300fa 0xcb45f385031525 0x261439a807d0c76) (w 0xe7c0b6861311f2 0x2b4c440407d80fa 0x1f443a887b0a06 0x342203ec39f0c76)))) (q (q (q (w 0x12fa099c4fd0a06 0x1f425fc8790cb6 0x184c3088b210a3a 0x4cc31d4527821a) (w 0x149a03ec07d0267 0x1c3c4d9807d15f6 0x1844309810d11f2 0x149e2678d1080fb)) (q (w 0x434590851d097d 0x1f41d186130c22 0x12fc57d8132897f 0x184c47c870f1366) (w 0x1f41d18611021a 0x4ce2a1887c80fb 0x1b1a25fc9d511a5 0x14b42c04a7d8c1a))) (q (q (w 0x2a4e03e83f48b03 0x222a569c5c512bd 0xd746524a939526 0x32a462f875086bb) (w 0x14c42908bd2960f 0x150c3e54ba38ca2 0x335e4338ca58a96 0x107c17b81c10d51)) (q (w 0x10fc3a2861302ae 0x1cd4684cd031582 0x14ac0328ac91366 0x2d1460b870f130a) (w 0x206c49b859111f2 0x18440f38c11021a 0x32f2685c07d0c26 0xdc438789b314da))))))) (q (q (q (q (q (q (w 0x318c4b28d0b1542 0x221c4838953021a 0x1f41b386110c26 0x4ca685c5c71543) (w 0x34364368a0d0a96 0x2b244d980c11a11 0x29d4387852b083e 0x164447c8b45182e)) (q (w 0x304408687e710f6 0x504309861103ce 0x2a845b48aa11a16 0x2d12550caa10aaa) (w 0x342e0868d0994da 0x10fc11980630541 0x1a8439f85a905fa 0x6dc389866f0baa))) (q (q (w 0x232c62f841f1982 0x149429b8591065a 0x1cd43868687168a 0x2b245cf89850faa) (w 0x26cc5608439021a 0x184430988f90e1e 0x221c40d8921126e 0x1f44838d0b12ca)) (q (w 0x344467b895a9a23 0x1f46858965110e 0x19941ee88ca9a23 0x345e2e38d109a2b) (w 0x2d14609851d10b1 0x19941ee840710e6 0x18b4438887502a6 0x344468b810d1526)))) (q (q (q (w 0x21fc527812c90b3 0x17544418a0f0c56 0x2b0466084390b2a 0x1c3c4c289b30faa) (w 0x344468b885911f2 0x4b630886131542 0x184c6848c1912c9 0x254c086807d0c22)) (q (w 0x283e2e3885980fa 0x9a527c5eb0cad 0x2a4e011801b004a 0x2592550c5391641) (w 0xba260cc07d1a16 0x1624315894d089a 0x343a684cc19159e 0x2e3a687c01b0046))) (q (q (w 0x15145274d1193aa 0x146c07881849a2f 0x233c29f84cf176a 0x10041fb88d70b12) (w 0x345c688866507fa 0x322c316862914d2 0x3c660c8d090c5a 0x3c403e8ad312cd)) (q (w 0x2362078c12d141e 0x61603e863313aa 0x2584279c44d09e5 0xff446c863109ee) (w 0x54c0c289490cca 0x13dc2bc418580fa 0x1fd44de80b50986 0x19941fe840107fe))))) (q (q (q (q (w 0x3c40c2862d1a22 0x15d2078ca0f025a 0x13dc1028413033e 0x3c4096862b129a) (w 0x26f603e8967141e 0x2a8630886131541 0x43455089bd10d5 0x4b4507818501e2)) (q (w 0x2edc09640f18b8e 0x1f407888871116 0x4b61af8c7481e3 0x3c45678b4b15b1) (w 0x1f44b3862b129a 0x1f42e08966830b 0x8420c2c18512be 0x6a40d681c7019a))) (q (q (w 0x91c1948cf8838f 0x101c1ad83908423 0x26f62e0894e86bf 0x283e4a4862f12c1) (w 0x283c314862b128d 0x283e2f887ca928f 0x2a862a1854b119d 0x2e1420d80c11a25)) (q (w 0x305c681841f1822 0x2b24078828d03ce 0x1c3c4c287350f12 0x2b4e308861311f2) (w 0x23fc2e08a1b1205 0x18ac078828115a6 0x2b4c4634b4b90b2 0x2d2e5a588590c5a)))) (q (q (q (w 0x18a45a58ad31209 0x286c4a7490590b2 0x250c46982810b82 0x18a4078890512a2) (w 0x241642c862d0c56 0x236a4a8c18513aa 0x2d1428e852d0cb6 0x21643168951021a)) (q (w 0x21643168185097e 0x2b644b34185920a 0x2416567896690b3 0x13dc22687e50b6d) (w 0x254653e895a8fcb 0x184430689d71461 0x1f54086807d12a2 0x259430988f9130a))) (q (q (w 0x22724a8cd0b00fa 0x16544a285a30bc6 0x2b0466084390baa 0x1c3c4c289b30faa) (w 0x1844309894b11f2 0x6143f2862b01e2 0x342c4a880f10502 0x13ce27b84f281e3)) (q (w 0x2ab422984bd119d 0x2b0421c84f7089a 0x2e3c47c870f1366 0x184c07889510c5a) (w 0x2412078c1850c22 0x18c446c8185988a 0x114e03e80f112c2 0x18b446b807d0309)))))) (q (q (q (q (q (w 0x1f607884530c52 0x29ca078c1011951 0xe944244185965a 0xa143b6445380fa) (w 0x16245638a1b1482 0x106458982a08b47 0x114e22989668fcb 0x2c92482c1e119f1)) (q (w 0x259c03e88490a02 0x1cd468a445388a6 0x1406309836d130a 0x8cc11f8a47138d) (w 0x20a4497807d0a02 0x1362497c3a500fa 0x277c344836d0e96 0x14b432887db0faa))) (q (q (w 0x1834309883f108e 0xe942c4807d0c22 0x211c67b88408e97 0x1d2c1d2807d1052) (w 0x2d23a5c453125e 0x764642492f80ea 0x1f41d2883292a3 0x4045e6474b8e96)) (q (w 0x184c1b7836d0072 0x20f4317884293af 0x1d2c43c807d074a 0x284420b462f961e) (w 0x18be1d1862e8e97 0x7ac0a180bf0fc9 0x95436e835d0862 0x228c58b84450466)))) (q (q (q (w 0x178c2928a55138e 0x317c32881b70baa 0x232c20f864f1782 0x261434387350faa) (w 0x207449089370e1a 0x184c1f8807d108a 0x16da0a1c32d0c1a 0x134c2278b87050a)) (q (w 0xd742a086270ae6 0x169422284410f96 0x14140a1836d0466 0x254c0ff8589103a) (w 0x183430983f110ce 0x169a0a1c07d108a 0x285445142858bda 0x3452227c501047e))) (q (q (w 0x14b432887db1322 0x113e306844f12ca 0x1f2c29f84c30aed 0x10345b281f71a2e) (w 0x1f4422881d0cca 0x23c2280c44f12a6 0x50c4b245739672 0x251c443844f0a02)) (q (w 0x241c2298887121e 0xa403341438c5e 0x72462d82a10eda 0x232c47883dd05fa) (w 0x1a1c39a8c2d0cf6 0x26140ec81e910ce 0xdb467c89050e1a 0x206c49b807d0c26))))) (q (q (q (q (w 0x13fc2d1444f865a 0x18d40a5844f0466 0x138c2d586af0d1e 0x243c03e884506fe) (w 0x1f2c2a28c60889f 0x13bc20684cf03ee 0x113c4a984fb0cca 0x1f4422814b103a)) (q (w 0x1f6c4ef89d6889f 0x2484306852d0ca2 0xdfc2d586ad1036 0x13042bc450189c6) (w 0x10345b281f70f96 0x13ec27784cf0cca 0x113c4b2850112a6 0x221c483881d08a6))) (q (q (w 0x18bc42281430296 0x2444443414380fa 0x1a7a0a1c62f0286 0x2112227c489006e) (w 0x1db2280c07d0742 0x50a2d1c11f0232 0xeea0a1c62f0a02 0x32a4532450186ce)) (q (w 0x50c62685008c5f 0x18d63068c828a03 0x313a099c1331095 0x330c62346878036) (w 0xf942f08caa8d5b 0x1064327865118be 0x7640f487350faa 0x184c1b68cf9130a)))) (q (q (w 0x943a446af8c1a 0x2e8a3f2c01b0046 0x261439a87d5183e 0x1834309836d0d5e) (w 0x20bc319883c8d5f 0x24460fd80b4920b 0x21e403e83b91209 0xf9418f8418928f)) (q (w 0x28c64f9896a93af 0x14060a189470a01 0x271a4a3c0230ee9 0x8b41128bb518ca) (w 0x29062c483851436 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(9,14942159955973048942596),(13,14631403653),(17,14631403667),(18,14631403683),(19,1008895386771816544),(31,435807185773713844141019365429),(32,2431064375634437656085536154981390103377748101),(34,61963942288379895728021637),(36,4605269957576641661647759859619637851299495942),(51,1188963496839159812),(52,1188972292932182020),(53,118761014304901),(57,62870636635070971071570060),(62,7986389017),(63,2398315447853504561184),(68,5903665253400882323589),(83,14942214005766452543494),(89,105564995911839),(90,95668115996806),(97,16711630906),(101,128451320029296518781566984),(105,4612231007312170745876),(106,102815948365981),(114,124824616366432827151122451),(115,131403183644834),(119,124256760553619),(120,119988322805682997972606982),(129,10330361346456203501573),(132,123615100264523036400721926),(135,983017480915911201266231123974),(148,9187347842401486127236),(150,109413689352324),(153,9335047908976142647324),(157,10256632915856673923090),(158,10256777031044749778962),(159,10256777044239291965458),(160,125355600846888),(161,864791741823115317),(167,819742003801809042),(168,963870386017198226),(171,19647332203721133792616457),(172,990912328638914717),(173,1040450275608289433),(178,6494015113553259995285),(179,126459139874978),(182,125357210992681),(193,120409074008211),(194,544750141319921844904694808710),(195,17047437516),(203,8449410519962276364451),(207,995364245246312501),(227,554663635604186041877978603668),(228,104466155282579),(235,11438129791437348708377),(242,10330613552982870114321),(251,1013405584475758726),(263,1008911880453062808),(264,4390779988842922745888),(265,4612172460517820334112),(273,124825206662251983023669283),(277,819750801170038951),(294,9298226492170550214820),(311,1026915284316102803),(317,10847144907794660253730),(322,9335083949869669654692),(324,124825317342716425280978979),(325,1035927981531660455),(327,130870573697653067947089961),(337,51511966255614090670908775577913057330),(363,169882935984220),(365,105015240040582),(369,4612235524110300315745),(372,139653480726726),(384,1035927981732987047),(385,563016481794433083),(386,1076457628526428294),(389,119861130453138),(390,8338788606713825362083),(393,71939609518613187676946601),(398,23576378033474275484352518),(401,12752093228),(407,186930197921874),(410,17047724250),(413,8707732492637753811089),(414,105564995944616),(416,1860016884418813971),(430,1116993324915392632),(431,1148520721598955670),(437,1441205211434950681),(450,8523427204578195865762),(455,1396149973036613654),(479,3547451),(489,3383611),(501,11437512782895235981337),(502,1062975419295572137),(504,563017027187785757),(505,869297544165146778),(506,17047683113),(508,1711554783766872084),(509,119997251088368065889599494),(513,3062402729309374701572),(514,46850487745575044143079474),(528,1947304454500553425822304321011718),(531,89070240825411),(536,887298196832829572),(537,109412279795844),(538,950348591616016516),(539,1022406185653944452),(543,1459221259950268420),(547,139103053308061),(549,21878325319),(551,193139501796143253401863561222),(553,139646030766133),(554,1711436585864273949),(567,14942340130748496445506),(568,117659019452502),(569,923326993851793540),(571,869299743993495686),(572,986377388634980484),(573,89070240825351),(589,1031448573240443021),(592,563016481794433044),(593,84628386433217747979804692),(594,14794640053176776130566),(598,1648378493627318318),(599,10293634499191645536262),(600,8523368657783979581593),(601,16979878045),(605,1513262256791060496),(607,1148541063234584630),(618,16040902830),(626,292183169190877664491053121606),(627,292182262238213470250569220116),(629,15237542081323004903446),(633,9408879932815281930392),(640,1121501868385558581),(646,35901925262420059790039300980004502622542233731078),(648,99517815881786),(657,12986944727088997072925),(659,990912328974442643),(660,208915598630941),(665,1585320400316006429),(669,208915598516253),(680,127008090284182),(681,3219749),(682,123156577591392),(683,2150175607069896720337866078683142),(685,462804624196584107091685422379279239577620),(686,1576312652513886238),(687,1576312102422495262),(697,140200014446650),(703,2048768509300306193827614299308036),(704,4612235516962065235988),(705,140203705983159),(706,1540282755446136857),(707,2150187987981889525463080228667396),(711,1013431423467847708),(715,4612140932572790562866),(716,130854770163776),(721,9150314730021503279224),(728,563016481794523195),(733,12961311729172318836749693278151032836),(745,35665710021103761037115412),(765,23575750763100529028571140),(767,103374594995273491332653087),(768,6287752498754880331020211216056324),(769,229256563482653),(772,4612055349332906549270),(783,15938536383717355175986),(791,869818908088816824021142967411176926896848902),(794,208915598860385),(803,15053101678127867445306),(809,4612235516961729691668),(819,7010586994713040208025),(822,2028404381750012634529708617285636),(823,14352044320389790793794),(824,14499438098204019703812),(825,56221544649715656646959237),(826,1825580282690812405835944039596036),(827,14794586003383372529668),(828,14794766178158820032578),(829,14610172612439680614406),(830,3318039),(831,15089733908562725355524),(832,15237560108916392214578),(833,4464418346349722075156),(834,1391681010508791828),(835,8302016730050466136150),(836,3449173),(837,3547417),(838,15237402452140222726169),(841,3252489),(842,3350793),(844,3219725),(846,3350797),(847,1582216129874555527191914881269764),(848,14462598659850004201478),(849,129757876101325),(850,130857387704535),(851,15385134061506068627506),(852,15089787958356128956422),(853,15532708014095745040434),(854,1139530564975902900),(855,20771601281066089173011675584687013894),(856,3252501),(857,3186967),(859,3252503),(860,1744480360882367976155257424183302),(861,17114341563),(862,3350807),(863,2810137),(865,3449113),(866,238718270189019144),(867,208915598884965),(868,3219739),(869,4482954797575102453441908524089478),(871,3350811),(872,3416349),(873,3514653),(874,3547421),(875,6308067097519710302440516527267860),(878,3350817),(879,3481969),(881,14631403655),(882,3252517),(883,3186983),(884,10883930309550351187974),(887,3449129),(888,8707786535833684967581),(889,3547433),(890,3219755),(892,17614096474918247351157474233877225490),(894,3514711),(895,3416365),(897,3481901),(898,3547437),(900,3416379),(901,1463722111738232862),(904,3219781),(905,14499618272979467206722),(907,3449143),(909,3547447),(910,3252551),(911,3318111),(913,3350847),(918,89070240825423),(919,774708206148550700),(925,21542936694),(926,756693807639068712),(928,139648849559684),(929,3252549),(932,1026909785281298532),(933,1391648023146528800),(934,68727597342749),(935,119860458913820),(936,14610298737421724516418),(937,545000429655048212),(938,8486317514509389709340),(939,963859390498111574),(943,810737003167514676),(944,864780198695960640),(945,819744202422255670),(947,3383639),(949,4612235510914550038560),(950,1116981777828708472),(952,186922480279572),(954,729666712316706840),(958,1134996176338190460),(959,2474746155116667824822939088732185),(963,118781573940590636859768898),(964,3514721),(965,8154447271713762754692),(967,14021056788619290484756),(968,3481957),(970,11437512784544503603222),(972,119697676230353639839383581),(978,1026913082406707240),(979,140200283398314),(981,14647012061241271173124),(982,986391134744920196),(983,35665341059191342092197910),(984,1265564827108220953),(985,3286111874179291240596150509764612),(986,12949965645805820968966),(987,869290396399935622),(988,1026904284635504661),(991,2398315446752919101445),(992,118758799507500),(996,11474406286437630132246),(997,136354073247864),(998,982954919004746136508650536964),(1000,106115154411564),(1001,1139532214243139642),(1006,1441187619047579689),(1010,125358956970084),(1014,119860459044908),(1020,124258908168355),(1024,544759510605740353169678114956),(1026,563017029805293588),(1027,262472608100405034160608231430),(1029,972895730300870809),(1051,8117382631936224231557),(1053,1582191373794258791636246970105860),(1068,139654621216887),(1070,15385147566806989709348),(1074,69217681669002059599462444),(1084,2040023),(1086,119860459012136),(1099,138555176222806),(1100,425883413369146834369548369936),(1101,99516809453715),(1112,123705796304977),(1114,119860459110452),(1125,175926223028265),(1127,119860459126838),(1137,51513264203524986388969750141889331220),(1139,1387137825643929619),(1143,130869429954477903000576008),(1144,12483231802),(1148,169328347856921),(1150,119860459208768),(1154,963870386016935960),(1158,9150400301163470823544),(1159,136354743648297),(1160,6420192104062886551686),(1162,9335119980317432512564),(1164,186923150901267),(1166,1121496922730168344),(1167,911234489611508778457467584558),(1169,66526628208708),(1171,10330613552982870097937),(1173,990879889489035277),(1175,783713206849839238),(1177,11400524734548804837396),(1180,386269332112014665571836854288),(1182,138553096503420),(1184,90673421260580225223573545),(1187,8043699239531991564312),(1192,234973840262091569683185329389895085664624758602383364),(1196,10330460425648139870228),(1205,175926223028269),(1206,1441187618846335021),(1207,15053020599040051101762),(1208,12618104419006816903193),(1209,12617964804669589348377),(1210,125909249466501),(1211,1013405584475791494),(1212,71333670855769177309012108),(1213,3416373),(1214,3088693),(1215,1955517018993661739016),(1216,3121529),(1217,208915598770235),(1218,3449141),(1219,2150158270771006118228631549427716),(1220,99517749035029),(1221,17047724257),(1222,3416405),(1223,767587811868264345315175751730),(1224,3547457),(1225,169328482099220),(1226,169328750534692),(1227,14647012050793696116740),(1228,12961311711839042777250506621497425924),(1229,2629913),(1230,207262304419888),(1231,207262304419872),(1232,3383607),(1233,11843201542577665228825),(1234,124259512238227),(1235,3416445),(1236,3121473),(1237,4612235510912603635737),(1238,209461327675424),(1239,8707700969090300878988),(1240,169328750534676),(1241,3514709),(1242,3121461),(1243,37783433354950488090910740),(1244,1387164214258737193),(1245,545000430460338208),(1246,125359358943328),(1247,1387164214124494893),(1248,1387137825644060713),(1249,12987070831177568092189),(1250,8707655931444088512657),(1251,129757876101284),(1252,1531277205123080217),(1253,1387141124380270633),(1254,208915598884893),(1255,2793781),(1256,3121467),(1257,37783433399989785114329138),(1258,17114341559),(1259,175926222970927),(1260,2793753),(1261,1391629878721429524),(1262,391843407707971592),(1263,3547445),(1264,17047724189),(1265,130857387729062),(1266,3449209),(1267,1585320401457127453),(1268,2398315447853303201817),(1269,3579091739247664300100),(1270,12544348973408069263385),(1271,3579091732649453535257),(1272,4612172457769041264672),(1273,2089023),(1274,125908175700131),(1275,11843341154166113714198),(1276,563016481794523228),(1277,2150158270771006118235229424582662),(1278,292170473846215003929512673288),(1279,292172589650934328110566522900),(1280,125907236061347),(1281,119307280253014),(1282,99516070953000),(1283,99516070494248),(1284,92919001186368),(1285,92919001186356),(1286,139103590645933),(1287,9335169524311380041848),(1288,2629941),(1289,1445708812203040793),(1290,16980418733),(1291,2531629),(1292,1531277204183556116),(1293,127008962699430),(1294,208915598770205),(1295,186922815750164),(1296,144294678971646624732516993322805295824902),(1297,1148524020402372762),(1298,13614183541548704366604),(1299,37783433354926297895436300),(1300,1008892082800304153),(1301,3121433),(1302,11437512784544503603238),(1303,187470289600532),(1304,175938973737005),(1305,7969723103255637049476),(1306,19647000139807061178581012),(1307,1387138925356941332),(1308,229256563793940),(1309,17614096554156082120614530692296097798),(1310,208915598639163),(1311,208915598368797),(1312,626472621802645730685984505976),(1313,2398315446753187594260),(1314,88521357598816),(1316,16980222149),(1317,127008962543780),(1318,176475173322772),(1319,139103590645965),(1320,1139536614974202029),(1321,815249400700100756),(1322,129757876101316),(1323,6899884012822066233478),(1324,8053089726611606117099180201844742),(1325,1535756613347213332),(1326,369324309858033669),(1327,1765463836863447070),(1328,1148524020670529670),(1329,25233924183),(1331,25233924151),(1332,16980385949),(1333,6085460710890110692861538700902412),(1334,2072669),(1335,136350716960808),(1336,20737630326),(1337,6899906537417474179206),(1338,176479736864788),(1339,2398342471100536193044),(1340,93696104699460626340290579),(1341,842268249014116476),(1342,208915598860389),(1343,27918278774),(1344,25569468534),(1345,1531393204271095828),(1346,25233924179),(1347,980554900165229981190756499462),(1348,1148522920890466438),(1349,125354794885148),(1350,1535757713060167700),(1351,7010605009111549714582),(1352,544971292731113504),(1353,123159933714528),(1354,11585104753182225391642),(1355,129757741351075),(1356,127008023134358),(1357,208915598639155),(1358,104466155413667),(1359,153933305774087),(1360,1139532213974704182),(1361,1540297599323136022),(1362,544986136003772441),(1363,169882936098924),(1364,186923487027220),(1365,206718655995932),(1366,120411020517574),(1367,1261090910939324436),(1368,94569275269164),(1369,193137688850243785514731831302),(1370,92369178271768),(1371,169328347742233),(1372,207261499015204),(1373,208915598770275),(1374,1396215947962236935),(1375,4612172442925231693872),(1376,1531268957846544409),(1377,562985691509088301),(1378,11437445230550093021225),(1379,125909249327237),(1380,3514649),(1381,3088665),(1382,8707786537483153735837),(1384,175926222888992),(1386,84628386469267435451236372),(1387,2535571098588731946571302363709446),(1389,1445708812874547232),(1390,1031423832416952468),(1391,11843273600171703156777),(1392,12986944727638283100185),(1393,869292046472691846),(1394,11437373172956055093273),(1395,207264116285460),(1396,1387199398630826004),(1397,15385971716740088102932),(1398,136352395354232),(1399,1585335794821480480),(1400,136352394838070),(1401,169328482099236),(1402,186925231865876),(1403,169328750534681),(1404,26296534919090384597680153),(1405,1531292599292936212),(1406,102265856663610),(1407,1261037034869563400),(1408,563017030140878868),(1409,7932901677101242024083),(1410,545000430460452896),(1411,517249968732870609721648164368748143329286),(1412,17047519353),(1413,17047027833),(1414,11437512780696078565398),(1415,2040033),(1416,2398292919958219440136),(1418,102816485245076),(1419,15053020595190753755202),(1420,17047691350),(1421,1711436584387567645),(1422,545000432607862813),(1423,68725651185689),(1424,414376249252003860),(1425,139654688219190),(1427,93696104730988573316489263),(1428,208915598770273),(1429,14351864145614343290884),(1430,8117346601489669456017),(1431,8117409653533988520083),(1432,1012664271464551554390421651462),(1433,136903627784342),(1434,176475307679764),(1435,129665264115498192266797076),(1436,17114292407),(1437,1148544913740521641),(1438,563016480049242132),(1439,837765198806908986),(1440,66526023950356),(1441,563017031751745628),(1443,1860053724232704050),(1444,3088727),(1446,4612231004563391750185),(1447,1947304459941199242945950717706246),(1448,1540295949585793046),(1449,140200685731974),(1450,69218936097140866101854232),(1451,186925231865924),(1452,229256563753028),(1453,207266331197508),(1454,208915598639149),(1455,1144053408338387044),(1456,169334790332466),(1457,1441187618846269481),(1458,1148522920622030982),(1459,1148518520494489624),(1460,105564391546944),(1461,1441187618846138393),(1462,1387138925357015081),(1463,1026913077574344741),(1464,100066833408054),(1465,22817562644),(1466,973123633484091252228661723156),(1467,186923151450132),(1468,1531332185201279058),(1469,125907236061293),(1470,1040457421158719657),(1471,127008090284242),(1472,11437661434118532382758),(1473,1135028616763637789),(1474,193520556695584),(1475,801729803912790148),(1476,1787984032748314628),(1477,153933775577095),(1478,6383294111765882896529),(1479,117659958976631),(1480,15237830327094399754299),(1481,995415926924337330),(1482,71334666952927559860641949),(1483,15301927033),(1484,11437445230550093045801),(1485,1135037413259452634),(1486,1441205211435089949),(1487,10330469437794794242065),(1488,2150158270771006118239079124484100),(1490,819754096349077556),(1491,647231),(1492,123709823836320),(1493,1441205211435089945),(1494,123322977940647937864851476),(1495,6085386431465328322524682710548484),(1496,1062975419295498403),(1497,980472087565787576298069237766),(1498,124259512541362),(1500,462830544142487053136747127508755028279312),(1501,22817767491),(1502,819754649997312054),(1503,193520556802127),(1505,8264956585624875040796),(1506,94905178124557991190716439),(1507,1441187618107891729),(1508,1441187617638129681),(1509,76770700660638330011238416),(1511,12961311729172319095035640455412973574),(1512,98967321616436),(1513,63140865323836744350787136037151031302),(1514,14021056788619290443796),(1515,96725650673923516201844767),(1516,93696104699460626004828182),(1517,1585320401322631191),(1518,563017031751745633),(1519,4612235516962065121300),(1520,124259512262803),(1521,4612122903329330503705),(1522,186926976614468),(1523,1441205211434975257),(1524,1116992225403764856),(1525,990912328639144093),(1526,55012803243485373355442204),(1527,3468379733113528795161),(1528,10441334576763365851202),(1529,28683330126454147512456834814838538996538088325138),(1530,28683330126454147512456834814838538996538088325143),(1531,16711950551),(1532,1076460377775333538),(1533,8523413684433464918178),(1534,169882935853115),(1535,563000534916046873),(1536,4612235516959112183844),(1537,4612235513110821486633),(1538,1582183947061197104456279076708358),(1539,14499438109751106387972),(1540,25942680003083386629978382538154258800297690316804),(1541,11544125607),(1542,11363649242107861958661),(1543,12544155294431480848389),(1545,2398355985198288732185),(1546,176480005865580),(1547,3578961113415845879816),(1549,3456776133339972999802994985281808532812906500),(1550,1441205211435089951),(1551,1441205211435032607),(1552,1135009372893569078),(1553,9887797121270665052173),(1554,127008962560166),(1555,119860459159610),(1556,1062975420973555876),(1557,10330613546385800347668),(1558,8032626513990533241755717719015430),(1559,4353710854812477890582),(1560,229251731570713),(1561,2089190),(1562,175926222782481),(1563,208915598762029),(1564,3578961113415846068253),(1565,175926222757905),(1566,4612231007312170688537),(1567,436896996167925789),(1568,17114644673),(1569,186933955977236),(1571,981896881436541108),(1572,16980484301),(1573,16980410540),(1574,2039961),(1576,436896996302168089),(1577,193137688850243783865464389638),(1578,1139537714687090857),(1579,1540295950055694406),(1580,99517748903973),(1581,1040435979809480854),(1582,104466155479194),(1583,25502392427),(1584,1013430876867133593),(1585,68725986730009),(1586,9335169524312118607992),(1587,419240837358325359305714266051415610802180),(1588,119997251088368065554096134),(1589,3121495),(1590,1441205211434917905),(1591,435579043897361967706576557386363226685446),(1592,980563363679120083354257047618),(1593,8523427179288354660498),(1595,208915598770227),(1596,14499438098204489588742),(1597,12618104419006816870422),(1598,12987070831177568362521),(1599,1531292598621413396),(1600,169882935853076),(1603,229254349119508),(1604,1026904286313685016),(1606,628940037776913479627451900052),(1607,8523368657784583561349),(1608,15829197995813016141844),(1609,68915450169053607925415964),(1610,982944340424173133789904551940),(1611,229263006474348),(1612,1148554806459080827),(1613,8412530538214551486492),(1614,8117409651884117090444),(1615,229256563884124),(1616,139653480751302),(1617,1040457421293019305),(1618,1139547059998924920),(1619,1657385143259897873),(1620,119988322805682997972582406),(1622,1711436585126076493),(1623,986392784549593245),(1624,6899875013320668119180),(1625,1878069771338743828),(1626,1031423832416870548),(1627,8117553783565672751244),(1628,1148524020402372778),(1629,186923150942227),(1630,1531274456344207385),(1631,1878069770264682516),(1632,208915598860396),(1633,2072781),(1634,1031427131153162388),(1635,1067479020399337635),(1636,138553767297148),(1637,1387137825308483604),(1638,208915598884909),(1639,11437373172956055117849),(1640,1008898681950707761),(1641,810740296265924657),(1642,8117346601489736564869),(1643,1139547059998621724),(1644,1135043460841013357),(1645,136354743484457),(1646,8523197496257114570915),(1647,125355600846948),(1648,1116976278525091861),(1649,973123632967415758586476806148),(1650,37554585544326720830197337870600110220),(1651,208915598639181),(1652,208915598680141),(1653,71333006696414731956347029),(1654,4353823448651587297305),(1655,3914933431841384573769681948114997),(1656,175928370536465),(1657,1441187618846335024),(1658,9150332724075624693846),(1661,136904230830166),(1662,1139547060267884664),(1663,139104865755256),(1664,1013430327111540893),(1666,963875885588340800),(1667,139654957113565),(1670,9335083917981214146600),(1671,119861130395734),(1674,175938973737001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2a523c4410b49 0x133c5bf4a658bde 0x3022567c5f10f96 0x137c20d8489006e) (w 0x1b4c4d98735032a 0xc7c1b7870f130a 0x30e4089852f0662 0x2b4e308861303c2)) (q (w 0xb542ce89d7089d 0x261438187910e6a 0x7640f481e10e1a 0x177c108832906da) (w 0x8463078613048e 0x11143e585271465 0x1e42588ca51492 0x207450d8a4104fa))) (q (q (w 0x228c1948c3910ce 0x1f44228613142a 0x18cc4a4863112c2 0x1404483814311b2) (w 0x149e66b8656889f 0x8444518acf15a6 0x206c49b844f12b6 0x25243188961120e)) (q (w 0x14040a188d90c66 0x92c10b83868423 0x27cc27788cb0256 0x114c1658a65099e) (w 0xe43e789a10b22 0x1abc30989df06de 0x33c435085531242 0x275c40d8937183e)))) (q (q (q (w 0x14b432887db1322 0x236430686331292 0x241c10889650286 0x28c445143878a02) (w 0x113c1c385a0889f 0x14b432887db1322 0x2584229860d0b12 0x236435782330c62)) (q (w 0x248410889650286 0x1404483881b126e 0x307c2dd836e870f 0x26444ef8cf113ae) (w 0x29f4124823d0fb6 0x1abc309838712b6 0x8444b2814311b2 0x241c40d89371242))) (q (q (w 0x33f463042118a02 0x207433085fd03ee 0x113e3308452870f 0x1f2c2a083f110cd) (w 0x7dc2bc8c610926 0x1834309844f0bfa 0x254c1c38965103a 0x258431989490422)) (q (w 0x21140a188d90c62 0x13fc280845300fa 0x50c46c86331292 0x50e280807d108a) (w 0xe7c1db88791209 0x2d20fbc14300fa 0x15320fac20703ea 0xc3c05a4211892e))))) (q (q (q (q (w 0x162450d86a500ea 0x179404082d480eb 0xe1e652865a8103 0x1994229444f90ce) (w 0x1406487888688a7 0x154e226844108b1 0x1d42a98aad0f95 0x114c200881d089a)) (q (w 0xe7446c86331292 0x1f442289670286 0x2824443890f03ee 0x50c03e88450826) (w 0x23643198a0303ee 0x1f44228143073a 0x18c4578407583ee 0x50c0fb807512c2))) (q (q (w 0x222a0a1c5c700eb 0x14b451e41f78742 0x223c5508a0c88a7 0xcbe28e832e8aa7) (w 0x2d22ddc54b0035 0xf5c15f860f82ea 0x260431a461387aa 0x150c2a588fc8d5f)) (q (w 0x251a487c855120b 0x6ba4a3c01b004a 0x21024c0c54b011e 0x20f450d8a098b82) (w 0x50c41482810c56 0x56a520c07500fa 0x2906520815b89fe 0x116c2488aad119d)))) (q (q (q (w 0x13fc22680790962 0x1f4417814310e2 0xe8443f4491971e 0x1d4315807d107a) (w 0x18b42488a410286 0x171c442414380ea 0xe840a180750c52 0x1f4421862d11ae)) (q (w 0x1d603a86290286 0x13ba03ec23d0ce1 0x2fd20a1c4d1029a 0xc8451a414d978a) (w 0x46408f877c8923 0x210e1d2896689df 0x221608d81230ed9 0xdb251acb0b1085))) (q (q (w 0x2d44406410f821e 0x43a02ac05100aa 0x77c33d4a419952 0x5c40724a7d83a6) (w 0x5c61d08a3481cb 0x28d6297811316ed 0x1d82567c321083d 0x2d2569c25704d6)) (q (w 0x2b6600e8179171a 0x16ea02bc057125d 0x7bc0d345bb8a86 0x25ec4c68a82925f) (w 0x30fc30c8b009507 0x150c5494af18226 0x2c966358b509627 0x18e25a2ca750831)))))) (q (q (q (q (q (w 0x2d2e5518b499692 0x1f12488c1ef1221 0x4640134b8d8f12 0x3842744ba3823e) (w 0x8fc15044cd899a 0xcac33d4bb78642 0x2f1612189949783 0x239e520834b11cd)) (q (w 0x26ea497c175125d 0xc2a520c32b03d2 0xa9c118430b8a32 0x2fd605d8420979b) (w 0x26ea5e7cb63179d 0x13242af4c118652 0x1e1e3c386a09833 0x1cf2569cad306f9))) (q (q (w 0x842622c26b04ae 0x6bc0d3804b0a2e 0x3543b642118122 0x31861aa8626989f) (w 0x2fe2635c0c70841 0x8962db85b3044a 0xe3a5fcc32d19e5 0x2cc263ac05100a6)) (q (w 0x44c4c94b3183b2 0x29462c48a509907 0x1cf2642c11f19a9 0x9941be4c8b823e) (w 0x95c135876c994b 0x44c59a841a9957 0x33562658b20966b 0x269267bc5bb1419)))) (q (q (q (w 0x40448c49a586c6 0x131c265813c9233 0x340e22285a899f3 0x1532684c3511075) (w 0x6a404a82dd0f16 0x8ec1b642dd834e 0xccc658478b8f56 0x342e13e85b69963)) (q (w 0x15ba606c1151819 0x7a420e80c98192 0x33560808cd49a23 0x1382257c4af0279) (w 0x10f460689cf939e 0x85c13d443d822a 0x5f42a18c849a27 0x19ec52c810e990b))) (q (q (w 0x267c555410f8d42 0x29660e9810e933f 0x277c20f88e71781 0x17c432e4bc19322) (w 0x61c68cc54b1a2f 0x266268dc741190a 0x106c51680c505ea 0xc9c54849998832)) (q (w 0x8ec33886a103d2 0x229c53d8d1a9a3b 0xf7c47a81c91a3a 0x4044cc83dd07ca) (w 0x1d4c60f8af3022a 0x1f1c4d0899113be 0x2c7431c886b0f76 0x192449f89291046))))) (q (q (q (q (w 0x255c0b888dd068a 0x342a53dc9671216 0x313453d4d0b8b1a 0x1564275873094f7) (w 0x308a275cc1f0272 0x153c0c9819108fa 0xd5462e8b9302d6 0x196c35088f50d32)) (q (w 0x106c18d83dd07be 0x14bc0f08acf1522 0x290460f89e110d6 0x18e43e389910daa) (w 0x29ec461893f1046 0x5c446e896712ae 0x230c1d6888b1216 0x29ec46183b114f6))) (q (q (w 0x105406486a08327 0x26643898c6f07ca 0x45431e863f090e 0x2f745ac8c1f0caa) (w 0xd1466a8a8315e6 0x14b449f89291046 0x277c4c887bb1342 0x1e243de89a70f8e)) (q (w 0x242c4b486390f8a 0x31bc18d8bca8193 0x195431e863f090e 0x2f745ac8a41183e) (w 0x24a441183ad1116 0x1f1c4c8852d127e 0x230c31c87bd134e 0x255c0c989690192)))) (q (q (q (w 0x326485817111ba 0x2662520c5e918dd 0x266601c879501c2 0x26fe4df85e705ad) (w 0x195461b863f1481 0x261439a87d50ca2 0xd1429689c10642 0x10e41198b7a9483)) (q (w 0x269c5ac8af30caa 0xee44454a7b92f6 0x24a44118a4116f7 0x2b5c6374a41927e) (w 0x18bc1474c23983e 0x15341ee86ca8c5f 0x7445798c8d1332 0x1e143b2856f13be))) (q (q (w 0x12045ac84d90e2a 0x354611847d090e 0x2c8407b811310d6 0x23d430b863d0c7e) (w 0x208c51e86510caa 0x14b4412893f1252 0x25a460f88a7068a 0x31b43174c2392ae)) (q (w 0x277c5798b7b183e 0x24a44118c230fb6 0xd142968cd5127e 0x25a406489671482) (w 0x242c0b888dd0326 0x257c53d873312ae 0x64c4b489570a5a 0x165a317c17111ba))))))) (q (q (q (q (q (q (w 0xd1429686510c2e 0x7a4543841e8b2f 0x26644cb83e50cf6 0x1e245798993047a) (w 0x1f6c3ec89a113be 0x208c60f85970f9e 0x10f466a893f1252 0x19522cbc3450a5a)) (q (w 0x269c5ac8af30b36 0x18bc2cb873312f6 0x14b4485817111ba 0x5c60c9896912ae) (w 0x230a0c9c1e115a1 0x3244b381710762 0x10a456088348193 0x1c4421f4171885a))) (q (q (w 0x18be3d5836c8b2f 0x2baa4ccc34b19a9 0x150c4a34a4192f6 0x2e4c2a74a7b8a96) (w 0x2b462a18cb6950f 0x14f63b8850f0a79 0x2a1e32d8cc3150d 0x2bae26484cb02dd)) (q (w 0xc8411f8a4d082d 0xdbc2928ba0949b 0x58a5bdc97b197e 0x30dc5104ba180c6) (w 0x308e2f888fc9443 0x206c5c58acb0c71 0x10a42ce891a9597 0xac34f4cb7885e)))) (q (q (q (w 0x346e4c68af499ab 0xcc425c8adb0839 0x474092873c95b7 0x347e425886d01aa) (w 0x57a2adc55b15e9 0x293a690cb510d7e 0x1b443604a4f8a96 0x243606a890c9a47)) (q (w 0x324a5d0c10b1741 0x324e43188a101aa 0x219a35cc0510d71 0x2222486c8a3121a) (w 0x1382692c8db072a 0x8743534d27807a 0x25426980229a53 0x5e40e38c9d01ea))) (q (q (w 0x71e12b8a9681eb 0x1cf254bc1e30d41 0x34ae436826504a6 0x964127825f0e5d) (w 0x984622424f9a56 0x3116292865084bf 0x1db2695c5370e25 0x6ba696c26504a6)) (q (w 0x26a44e64d2f8a8e 0x269c62f8b7a9a63 0x28ae515815c96f7 0x214444d8bed1629) (w 0x15042a380229a67 0x6a40468a569a6b 0x740bc8d35193a 0x34e601e87aa9a6f))))) (q (q (q (q (w 0x2bca25dc4bb0c15 0x6a2078c99301e2 0x1d7a69dc1791a6a 0x6bc0d4809102f2) (w 0x34dc3a44d3d81aa 0x35464d8b1504ca 0x326e1aa88631142 0x9ea69bcd1f1629)) (q (w 0x7545d94d3f843e 0x6e60dc84209767 0x76c0838a2b1399 0x327404a80229457) (w 0xdec3b18c9d9a6a 0x223c06a8d3304ca 0x80c52b4d4190a2 0xdec0be85410352))) (q (q (w 0xd5406a8d331a82 0x93a6a1c88f0fea 0x21b469b8d1f193a 0x134c5f54c9d9096) (w 0x34dc64e824f0a82 0x17c44674beb9096 0x35162f587ec8be3 0x106c198831f14b1)) (q (w 0x29664c889df0832 0x1eac6338bb31869 0x351e1a288f8986b 0x20b254bc1d5152d) (w 0x22d26a4c3b9075e 0x2443b64d4b8bde 0x185c2ad4d4d835e 0x2f4c0f189ba8ab7)))) (q (q (q (w 0x317c3f588951132 0x353e31c87bd134e 0x2d42697c0911a5d 0x34bc3e54d518256) (w 0x72415f876d12ee 0x35440e8caf07aa 0x30d61a48c349a5f 0x354e0ed810702b9)) (q (w 0x187461a803d09b9 0x277c4c88753156e 0x18e43de898d0f8e 0x76c5824c35821a) (w 0x77e0ef841e9aab 0x1f9a6abc16b07ad 0xd2c1b74d598b8e 0x245432f4d5b8202))) (q (q (w 0x2ad655a8844922b 0x357645d8c551179 0x8aa5dec3531779 0x1d4516422b860e) (w 0x1e5603a8794860f 0x2832516c0751639 0x1d46174b1d8a86 0x1ebe03a87ae985f)) (q (w 0x33b22e9c0750ba5 0x13fc2584ced8c66 0x4ce24e81328963 0x27fa3a9c0750ea5) (w 0x35464649ff80ea 0x15fe217857e991b 0x31aa66ac0b919a9 0x1d41474c6b894e)))))) (q (q (q (q (q (w 0x355603a8d54851f 0x1dfa275c63309d5 0x2ac020477f8c66 0x124c24a865c8083) (w 0x33560278cd48cbb 0x338a56dc1e915b5 0x350c4284ce3822a 0x10623a80409a87)) (q (w 0x3472510c3171441 0x3140dc4d1d848a 0x35720dcc41b0832 0x357644685bd0b82) (w 0x234a6a6c5a31a99 0x945c34d439a86 0x3cc1854d5f8036 0xc2e15e823081e7))) (q (q (w 0x228c48682591629 0x59e11781669ac3 0x1ae26b1c5c11235 0x34b26b2c1bb01c6) (w 0x28444734d3b9a76 0x35a65088af29acf 0x31ec5724d6b92d6 0x35b65a3870698f7)) (q (w 0x4d44d0876718f5 0x219c4868d2e98f7 0x13244024d2f9146 0x176c58b4d6f8a4a) (w 0x35ce2908d718bd2 0x2b3a4bfc10512fd 0x8c3b14a119422 0xdd26bac88f01aa)))) (q (q (q (w 0xd4c6974d778486 0x2adc01e8a1e9a5f 0x32ac681876c9af3 0x91c6b54d03838e) (w 0x2d065a084dc9ad7 0x1dd2467ccaf119d 0xdd26bdc01d002a 0x113445b4d7d8226)) (q (w 0x1e2c4cb4d7f917a 0x45412283748f17 0x223a6c1c78b1b03 0x1c40254d8581aa) (w 0x6bc04a887c8097 0x1c6425886d195e 0xafc42887f50c1d 0x34f669e888c8c1f))) (q (q (w 0x223a69ccd39156d 0x18fc6224d87872a 0x362619889ba988b 0xe541eb860f07a9) (w 0xf746c4862d1b0e 0xf0a307c0b706aa 0x212c43687e914e6 0x4fc33e872a9b13)) (q (w 0x2a44588862b07de 0x3624032832b1376 0x104c0a980b70c1e 0x183e31b80fb078a) (w 0x2f4c6a78add1ac5 0x19f631c87bd134e 0x19f4673c53719cd 0x1ef44d38c4501ee))))) (q (q (q (q (w 0x1f1c3458b8b0c72 0x19f61aa89bb0c72 0xe5440a85c50fcd 0x2acc3f587f315ba) (w 0xf14307867d0c5a 0x2352307c0f706aa 0x19f61aa8add072a 0x3dc6a7c5c11b0e)) (q (w 0x220410180709ac7 0x1c61aa884b1b12 0x363628e8d8b8b8e 0x363e31b80f70826) (w 0xcb43d28add10d9 0x3dc1aa8d8f0caa 0x1e245778d63134e 0x26ec31c87bd0f8a))) (q (q (w 0x14b46c54d6382a6 0x3dc20981530a3a 0x163c0384d8f8c6e 0x1a2c0b0829f1102) (w 0x363c328876b0fb6 0x183431b841302a6 0x1c607b8d631a9e 0x269c31a8d8d0ca1)) (q (w 0x353c038841f0e66 0x7040e28d630c1a 0x54c31b860f07ce 0x1c607b83dd0826) (w 0x2074451861310cd 0x34da14fc355075e 0x93e42581c9049e 0x163e1c18c590541)))) (q (q (q (w 0x315c2158c5f0cf1 0x311429685370aba 0x18f424386788c1f 0x194432a8b591776) (w 0x184e4d38c45131a 0x2b744ad839911a9 0x330430280ca9a6f 0x184c29b860f010e)) (q (w 0x1adc34c871f027e 0x1c9c39287290e56 0xf14588858f07de 0x19408580fb06aa) (w 0x1cc43b387370656 0x1cd43778733134e 0x2dc14f824f1792 0x21e1ee807101ee))) (q (q (w 0x2f2a065c3af1ac1 0x31141ee8c5f0cca 0x163e3328822853f 0x21e6738087053d) (w 0x1a2c20f8b8b0639 0xf1404387db1322 0xf7403880cb049e 0xa7e1cc8d42810f)) (q (w 0xa7c4a98d2f11b1 0x2a6c1118986853f 0xa542438223988a 0x5845dd82a70536) (w 0x185431e8b5907aa 0x1e3434587830ed6 0x269c2968655131a 0x264420f8aef0f0a)))))))) (q (q (q (q (q (q (q (w 0x71414f8aef0f1a 0x21c04f83e70382 0x42c03880cb049e 0x1c61aa83dd01f6) (w 0x21e6228ce717a5 0x26344d38b8b16e6 0x18e43e387bd0d16 0x362204fc62d1522)) (q (w 0x104c0a980b71a9e 0x170433e41618c6e 0x58425287eb0fce 0x2e541ca8bec82c3) (w 0x32bc08e8d870baa 0x1f1431c8aab1982 0x58c3608ac9134e 0xa561aa83150182))) (q (q (w 0x269c29b8c5f162d 0x1ccc2148d6f100a 0x107c341860d0c22 0xa5668f82951376) (w 0x47409280d50f65 0x2400587eb0fc6 0x58414a84a50002 0x27c1f787290e46)) (q (w 0x603883c507ba 0x265cf899b1791 0x3302000c5c70001 0x1f1420f86390c0e) (w 0x1b0c56489a70e6a 0x40e0815d0d82 0x339c5dc400180e2 0x269c3618c4518be)))) (q (q (q (w 0x107c3998735131a 0x27ea004c009065a 0x93a005cd6f0ee2 0xf7400080cb0012) (w 0x5ac62e400980e2 0x58664d894e813f 0xa5651c878515dd 0xe6469980d510a1)) (q (w 0x99c2e181608537 0xa7a0b0c3230536 0x241f381c5052a 0x61ee80710002) (w 0x18dc2098d4f1b15 0x29540e387548013 0x1a0c21c85951926 0x147400480f7024a))) (q (q (w 0x18d466086510baa 0x26ec555860d0c52 0x279439989a702a6 0x88a004c41f0e6a) (w 0x120430a863d18b2 0x194465d86551776 0xa7c296856f1742 0x1c64d3898d06aa)) (q (w 0x3dc4868a3902c1 0x24065824f00e2 0x1cd439c86c30f12 0xf9420f87310e66) (w 0x28417e82f705f6 0x1822000c3dd0002 0x3022004ca2b0c2e 0x654060802b091e))))) (q (q (q (q (w 0x1d9434586d502c6 0x41c4e6865515ea 0x1c600480510a72 0x30401584891811) (w 0x1a240b1819509c2 0x1f6c3ea868b0daa 0x14429c810700e2 0x2bd44e640098012)) (q (w 0x107c399898d134e 0x429c81070012 0x1b4404f81908013 0x107a038c1070a72) (w 0x1c4399800905ee 0x2d2a000c3dd0002 0xca400040098c56 0x18344d38ccc80e3))) (q (q (w 0x1c420f89bb0e66 0xebc440409f8002 0x32e2f486548143 0x5864a9839911a5) (w 0x88e49083991191 0x93e04d809907dd 0xa5629b85e913e1 0x3354119898902c5)) (q (w 0xf5415382d305a2 0x1b0c1f283e706aa 0x1ccc37f83dd0e6a 0x2fdc489429b883e) (w 0x93c041429f9242 0x2c5c127c69d0e46 0xf1414d8161053e 0xa9c16982d1006a)))) (q (q (q (w 0x1bfc1aa83dd07aa 0x24a20b0c41f0e66 0x10ac389429b8cca 0x4d42ae8b510eee) (w 0x93a14fc3e70b0a 0xb4c1688b17006a 0xf741ea82a70446 0x58414f8355078a)) (q (w 0xa542f182131982 0x1bfc4d38c45186e 0x107c39887330ece 0x27e000809f00e2) (w 0x403885e313e1 0x12ea000c09f0a72 0xb42038c09b05fe 0x1c144cb82d3006a))) (q (q (w 0x27e3e787db0682 0x311461b8d2b0ca9 0x554270409f813e 0x182c25685ad071a) (w 0x118c29b84830912 0xb4c168869f042e 0x268438286890dbe 0x1f3c3ed87d50fae)) (q (w 0x142f180a70f36 0x339c3894161869e 0x27c0b08c45186e 0xf5c1ea816b054e) (w 0x163c2f183550536 0x7542c78bb3152e 0xf741f281db03c6 0x1c204fc001082a)))))) (q (q (q (q (q (w 0x120c04186990eb2 0xb4c168860b006a 0x1f6c3eb87050dbe 0x58617d82ff0bc6) (w 0xb4c16880350105 0x1bfc3d08070806b 0x19bc3ac8697006a 0x30dc67382138e26)) (q (w 0x2acc17d8161188a 0x178c1e2858f0536 0xbec109422387ba 0x76c04f82228427) (w 0x10540f381e303aa 0x8bc313409f8002 0x151c04a88368447 0x32bc0e481870e82))) (q (q (w 0x255c453886b153a 0x27c1ee83550cca 0x40e881db03ce 0x27e29b80ca8003) (w 0x32e489880d13f5 0x2c2a127c0e70b05 0x9ac1be4295872a 0xa7e0928ca48537)) (q (w 0xc763158b4918ad 0x269c4f28cc10c71 0x178c30587a10f46 0x2e9c00043238652) (w 0xabc63c800a8003 0x259a005c6410566 0x27cc46e83418732 0x105600088f107be)))) (q (q (q (w 0x12064fd8bd3178d 0x311425dcc5f19ce 0x1f1c3de8991134e 0x12a462b892c8b07) (w 0xf7c14a88dc8b1f 0x420a89f311ea 0x105653288a28003 0x160a2cac9d916ed)) (q (w 0x160e6ac887b10ee 0x4346a3813513b5 0x32e49680ca8b5b 0x1efc20f8b7b0e65) (w 0x14dc08681e30662 0x70427345e9963e 0x34e450f44e7836e 0x1f544ef868911f2))) (q (q (w 0x1202303c10d0fb6 0x254a240c63f0c7a 0x234a304c8bf18c6 0x261a307c8a918c6) (w 0x35fc6514615988a 0x170445e886f1176 0x18d653185bd0b8e 0x12ea33ec1b712b1)) (q (w 0x311425dc7350faa 0x12ec4c28af68d07 0x714273471f9566 0x58462f821289cf) (w 0x17a438f41618bc6 0x2a7a109cb1f0a4a 0x1afe27180550d7e 0x12ea2c7c4ab0b1d))))) (q (q (q (q (w 0x1f54622881b126e 0x2d0401e8b7a8977 0x1ef44ef898d156e 0x2cf431c85370f8e) (w 0x24c408680750e3f 0x1c8e6318811122e 0x8fc4a08a17156d 0x7540f18c528e4b)) (q (w 0x178c08684910e4a 0x269c6738b7a8e4b 0x107c52187330482 0x4343a94729865a) (w 0x1a0e3ea86828e57 0x24a449f88230e3d 0x1a0a38fc10d00ea 0xf9c6a38755930a))) (q (q (w 0x24fc41188dd07ca 0x27cc00088c31252 0x61c03587408eb3 0x3545398caf0392) (w 0x1ca445381db10d6 0xd6c1d1888b0e4a 0x253427c875906fe 0x24a4412893f1046)) (q (w 0x259c6318957021a 0x446188f50e3e 0x1ed2035c9f307ba 0x16140ae855d03c6) (w 0x1c3c29287671592 0x351c09a8b210e0e 0x24fc41183e5068a 0x43426384e718c6)))) (q (q (q (w 0x44f988c300ea 0x58617b81608e4b 0x32bc0c384c10aed 0x25dc0b088a714e6) (w 0x14dc29c82f110d6 0x2c7c109851d0a4a 0x1c9446e835b0bd2 0x208c03584c709ce)) (q (w 0x1d44948825127e 0x23d46318957021a 0x27cc1ee80011186 0xf8c3aa8af680d7) (w 0x230c494806b07c2 0x44f98823127e 0x18b40f38aca8003 0x18e2035c81b1022))) (q (q (w 0x18b40f38b85171a 0x6420b0c9371262 0x186c02441878a5e 0x17ec01884dd0c2e) (w 0x58c5b9855f0ada 0x126252877b1552 0x1a2109c55512a5 0x58c02482b7000a)) (q (w 0x29c37d867b0d26 0x21a42a38954814f 0x1b8c0118d5e856f 0x354c691818689cf) (w 0x139a2b6c1e7020e 0x17a632d8cc30a86 0x256a30dccc309cd 0x16fc2e1896114a2))))))) (q (q (q (q (q (q (w 0x1bee67f89528dc7 0x1a2c33e8c0515fd 0x1c963e3834705ee 0x1c1c086832d0091) (w 0x1c3c3c489b31592 0xcb4053404983ce 0x1c1c4d081d6814f 0x1eac61841d79a8e)) (q (w 0x29d4392841e8e53 0x43403a86390ea6 0x1c9c39487328e4b 0x2acc1f78cf100c2) (w 0xae42e8868080c3 0x2eb437a800d0996 0x1a8435486b90092 0x1c3c4f480c11366))) (q (q (w 0x2bdc1a38a770e0e 0x57433e807500c2 0x1d4a006c10d02c6 0x17ac52a4049868a) (w 0x262c4b440619492 0xcd2060c9f30002 0xd5462e8a8702fa 0x2f9c67880a68573)) (q (w 0x79c49f882306d6 0x2b244d987890e6a 0x351c383870f130a 0x4344ab83e707ca) (w 0x23d406082b91186 0xf74000896907be 0x2722053c9f311ba 0xa5405340c1950a)))) (q (q (q (w 0x27cc053834113e6 0xae61a38752852b 0x25a419aca6910d5 0xd064f989570002) (w 0x208c1a081db0e49 0x230c053837f127e 0xd064f98967052a 0x208c1a081e70e49)) (q (w 0x230c053837f127e 0xd064f98967052a 0x25341a08bf712ad 0xbdc006434193e6) (w 0x208c39986c117ce 0x79c4f98929127e 0x345368a82801b 0xa54461810d0682))) (q (q (w 0x29c1bf800112d2 0x41c0c8400d93e6 0x341c4ab40a783b6 0x27cc4f08968852b) (w 0xd064f9886b0002 0x2ddc4c687bd14c5 0x25a4006865b0a3a 0x27cc4b3800113e6)) (q (w 0x15b21b5c341020e 0xe640b588dd026a 0x344f983dd18ba 0x23721f7c34106d6) (w 0xfbc47a83df0732 0x255a1b5c36b13e6 0x27cc4b4836b1316 0x355c053436b8002))))) (q (q (q (q (w 0xd0c1a386d511ea 0x147465e8b210eca 0x44b483dd0cb6 0xd04083800d098e) (w 0x64f9836b1186 0x364b28a3912a5 0xd0604f8c451441 0x26ac20d860d0e75)) (q (w 0x34ec1be436b83ce 0x219c1aa88a3121a 0x1954458860a87df 0x1ccc39b89a70dbe) (w 0xfbc19485e30832 0x20744bb86610bf2 0x4c42af44cb90ce 0x1e241c5877b18fa))) (q (q (w 0x1ccc39c89a10c26 0x1864306863f0e62 0x79c29689ab0836 0x426589530adb) (w 0x184e2048965126e 0x226412c8acd0d0d 0x275c62f832d0b06 0x754680832919ce)) (q (w 0x106418a841b03c6 0x311400087c71322 0x6aa343c7bd134e 0x2343ab89791a6a) (w 0xd0444e80d5053e 0x24b4489880f1512 0x269c20583550d0e 0x1eec4d08c750f7a)))) (q (q (q (w 0xc5420d81d503a2 0x43e389910832 0x2f0c4bc82dc8d0f 0x35414f808d138a) (w 0x204c1a08a89113e 0xd543438161122e 0x268463a87bd134e 0x79c0ea81d10f76)) (q (w 0x264420c83150836 0x43098a670f8e 0x327412c89c485bb 0x3404194832d114a) (w 0x20844a589551512 0xc5420d81e705ba 0x299c3e389910832 0x21a16ec0010c26))) (q (q (w 0xb74434885710b6 0x31d420d841903aa 0x1ef44d08991134e 0x453387bb0f8e) (w 0x325c2bb42dd8c26 0xc8c20c84b50e66 0x17e46a083290bc6 0x1fd44bb86611a02)) (q (w 0x234a191c8d110a2 0x2364191868786d6 0x102400082dd11b6 0x15b6000856c85bb) (w 0x1a1e000868711b1 0x21a16ec2dd0cc9 0x269c20d841903aa 0x1ae63e387bd1322)))))) (q (q (q (q (q (w 0x1fdc47288c514ce 0x447988f111c2 0x2a2426084e68e4b 0x2ee440485771a02) (w 0x55417a89390196 0x186431e838b0712 0x7540f1851d0a6e 0x311432a864f03a2)) (q (w 0x26344d3841b0832 0x1ef44d089910d16 0x18b453387bb0f8e 0x17541aa80010c26) (w 0x132e20484ca8e4f 0x426587270645 0x2c9c4fd43238812 0x75429b86190c7a))) (q (q (w 0x311432a864f016e 0x269c544841b0832 0x245c40989a11322 0x15b43dd87c70f7a) (w 0x184c0b0862d14ce 0xc8c343806b0002 0x12742bb406b8baa 0x25dc68084e7092a)) (q (w 0x25540f38b0482c3 0x236c4a5862d02c2 0x1ac410886912ca 0xb7420483550002) (w 0x532035c7250cca 0x311432786510916 0x26841e989a70716 0x5720b0c7bb0f7a)))) (q (q (q (w 0x122c5f9814d01f6 0x1b0c622864f0ca2 0x1ccc39a83d3134e 0x1904000841b0e62) (w 0x2fa408e8b0285bb 0xbac17380911a5a 0x1b24575800b1146 0xf1c15382f30d42)) (q (w 0x1f541e986890792 0x248449b86410f9e 0x21c18a88671036 0x206c49089370002) (w 0x53417c838e85d7 0x19442e6853713f6 0xf4c4d383c7188a 0x2afc39887331342))) (q (q (w 0xc8e1a686410832 0x2fa43b6827d19b9 0x221c12c86731136 0x2c45184d5065a) (w 0xbcc35086c915d6 0x1a241e483c7054e 0x193c3e787d507a6 0xc8c18a82eb0baa)) (q (w 0xf1400082dd03c6 0x248449b834d0c82 0x73443386611036 0xc4420881b10396) (w 0xf1420989490cc2 0x72e16686f88017 0x4bc17a821f0b9a 0xf1c20c8c450c9e))))) (q (q (q (q (w 0xfac1c583890792 0x26841e98991134e 0x299c3dd87c70f7a 0x1904000800b0c5a) (w 0x13cc46b400b869a 0x10620e6c6390c52 0x1ef44c889a7010e 0x10440d881cd0f8e)) (q (w 0x1fcc46686610622 0x2c46888d91192 0x420981530cca 0x299a005c06b078a) (w 0x24c41a6862d02c2 0x2c4698953122e 0x1ac00086411356 0x2bac28784da8017))) (q (q (w 0x1b245d683c902de 0xbd40f18a970d52 0x106c20c812f02aa 0x26341c5838907d6) (w 0x1ef44d083d31322 0x453387bb0f8e 0x236c0aac34d0c5a 0x207c49d892512ca)) (q (w 0x21a005c06b0016 0x1cc43e7841916d6 0x119c0e5406b8002 0x193c09782f9043e) (w 0xf1c0aa8419188a 0xe2c1c483eb0792 0x2e444c889a718ea 0x1f1c3de89a107a6)))) (q (q (q (w 0xd343168a670f76 0xfba0b0c6410002 0x10640e881d50682 0x1da44c889a70836) (w 0x248449b80010ede 0x35bc2ae416f9036 0x2a5c3548c790f02 0x10641a781d505ea)) (q (w 0x2644572838f0836 0x43e787db1342 0x248449b8ccd026a 0x6c605b85611036) (w 0x106c20c81d50681 0x1c544d089a70e62 0xfbc0d8861915ca 0x19942048a8912ee))) (q (q (w 0x2074000816f0b0a 0x219c40d8921126e 0x106c30c89a282df 0x6c600081e71356) (w 0x6c44a9816f11e1 0x14dc0f189fa82df 0x10645b582f30ba2 0xf1c62286510836)) (q (w 0x268438489a70e62 0xd34572877f0e2a 0x206c46c816f0c82 0x131c00089371242) (w 0xbd43da416f8016 0x16141c784a90aba 0x1544d0813518f6 0x21a0e5c4e30ece))))))))) (q (q (q (q (q (q (q (q (w 0x79c0e588c9119a 0x106462281d503c6 0x26444d380550836 0x1eec3e387bd0ece) (w 0x40b7862b0c72 0x2dd20b7c00b09c6 0x8842ae877718f2 0x72e28981bf0ba2)) (q (w 0x78c0f3850d152d 0x10641a782f503aa 0x2634572838f0836 0x1f1c3de89a11322) (w 0x453380090f76 0x24944b288db026a 0x2c0b7881f1276 0x5be1ca88868017))) (q (q (w 0x15dc04680db05dd 0x336428e88a304ce 0x193c32885d50bc6 0xcb420c8733134e) (w 0x10345b2864112ee 0x207459c866511e2 0x2c000886702de 0x34b4113824e81b7)) (q (w 0x101c07b81c906fa 0x1ccc478800d0f4e 0x79c4d5841b0c82 0x36c1a9800112a6) (w 0x200206dc00b10ce 0x1fa2047c547011e 0xe54238416f872a 0x23e23a808e843f)))) (q (q (q (w 0x23c27385411751 0x103c1a98b6512ee 0x171c0b78407081a 0x2aaa047c21f0cca) (w 0x215c3f1885b0d72 0x2202047c001011e 0x41b5416f872a 0x23c2e3816e843f)) (q (w 0xe542c1408f843e 0x106c0ea8419063e 0x18ac31c87c71322 0x36c04785c70002) (w 0x171c692408f8016 0x2c047896506fe 0x23e4d6864e8017 0x2a06dc3af10fd))) (q (q (w 0x15b4438416f97ee 0x1ce43c48b85075e 0x5bc05081e70836 0x36e00580db0002) (w 0x26844d38c7715c9 0x178c20c87310e66 0x21c45f5816f8652 0x1aa110c001075e)) (q (w 0x21dc43d834d0d1a 0x23c41d788710fce 0x1ae31b80010442 0x2840d883af10e1) (w 0x1540e5406b80d6 0x263437e83c70792 0x1c64255842f0e12 0xe2c5f7877f0e2a))))) (q (q (q (q (w 0x131c2718135069a 0x2c03580da8143 0x282035c00b0732 0x2c3c00540a18c82) (w 0x129c25589ee81b7 0x250a0e5c0010ada 0x88649688d10ada 0x28e444780f71a6d)) (q (w 0xd5439985e30bba 0x14b4061841913e2 0x234c5f1832d03ce 0x36c43c8220849f) (w 0x1cc446542218016 0x28216ec9a1059b 0x70c2ae40a18c66 0x3d428e8a9a8387))) (q (q (w 0x269c5e18b8715ca 0x1ccc06a829f1342 0x232c1aa889f0e62 0x28440980c302de) (w 0x420981530362 0x18dc00080db049e 0x36e110806b0016 0x1c4c4cb8a971741)) (q (w 0xd441a782750ea2 0xe3c62f8ce7188a 0x26844d386c315ca 0x232c39887330e6a) (w 0x1f8c42d8851026a 0x411080db10ae 0x1ae005839900d6 0x1ac00583af1111)))) (q (q (q (w 0xe3c0f28d0881b7 0x3d609a8ae50bfe 0x1d9c3618ba1112e 0x106c39887351342) (w 0x2c3c4aa81e701b6 0x24ec005800111b6 0x2c1cc806b124a 0x275c4c284ba8017)) (q (w 0x22fc49088d91a8e 0x22cc457808680d7 0x277c4d38c751a8e 0x1eec3e387bd1342) (w 0x30d206dc00114ce 0x1fcc4668075063e 0x1ac06d88a91192 0x236206dc0010832))) (q (q (w 0x22a20b7c8bf1a8e 0x79631c8a6700ea 0x2614098873500d5 0x22fc46c816f185e) (w 0x75406d406b8002 0x7943e389910836 0x72a035c00100d6 0x275c34140db8362)) (q (w 0x351c09889850e6a 0x245c4988811185e 0x430780db1172 0x1ae005806b161e) (w 0xc7c04386071765 0x43435f81d5126e 0xa4627408780ea 0x2bdc10d899711e2)))))) (q (q (q (q (q (w 0x26146348d5b11f2 0xc7c45184bb1766 0x106c20c896b03aa 0x206c49089370002) (w 0x25ec57b85728053 0x13dc0a180290e66 0x21c20c40299292 0x21e49080010836)) (q (w 0x25ec4c68d7916f5 0x2c7c29b80870e66 0x248440d88670052 0x1ae2014c10d126e) (w 0x22bc45f86350002 0x92a043c8b30fde 0x166c59586e1065a 0x5c43278329007a))) (q (q (w 0x269c55b8a9f1682 0x1ef44ef868b131a 0x18641a4834b0f8e 0xa43958b450c72) (w 0x54c0438075021a 0x1ac0058b0f0002 0x87c39188b88053 0x22e464c89aa810f)) (q (w 0x36e04386090002 0x446583a31101 0x303c5bd414398c6 0x2adc47c8ce70c3a) (w 0x1ccc4bd898d134e 0x245c49888110286 0x182406d8c63021a 0x2c0358029010e)))) (q (q (q (w 0x106c0ea8c348053 0x45a28a75063e 0x1d4492893b103e 0x2c3c4b2406b821a) (w 0x305a035c8c100d6 0x41a28c2f02ae 0x29d420d408792aa 0xe8c14e888881b7)) (q (w 0x25ec3618ab702c6 0x259420d87330e6a 0x79c04388db01b6 0x2304086806b12aa) (w 0x2e000800b0052 0x214c29f83550c35 0x215c42881550cb6 0x2c534885b0fc6))) (q (q (w 0x171c1ca884a8053 0xa60058a690052 0xa4035cb0f10cd 0x343a014c00b14d2) (w 0x79c1948af910f2 0x2a4c3f6801b0a22 0x330c50a8aa109ce 0x330c3f2865b0a86)) (q (w 0x21f2043c65b0a86 0xe1c04383af0b86 0x2c32d8cc30a86 0xd4c2f440878052) (w 0x3042043c00b010e 0x2a4c3f6862d03ce 0x1f942a18a151542 0x79c54940db8a86))))) (q (q (q (q (w 0x170406d41438836 0x36e005865b1986 0x36c1a985e90015 0x3d2043c029010e) (w 0x21e4425885f1742 0x216c42b8001075e 0x1d9c36188611452 0x106c39887351342)) (q (w 0x28a44cf886710a2 0x267c43383990002 0xa404380011452 0x21e534800a8053) (w 0x22d206dc62d1609 0x2c32d854b0a86 0x23c2014c029109e 0x420d8c1314ea))) (q (q (w 0xd1c4624155821a 0x25f45554157868a 0x5be42888671a8e 0x50a0d8cced1285) (w 0x4340008a830e66 0x150c2a5851d14d2 0x2fdc43041438cb6 0x261442f87351756)) (q (w 0x21440b78d4719da 0xa400580010286 0x190c322855a8287 0x2bac29e8b2082df) (w 0xaac25286cd0ee6 0xd1c0b783c70792 0x5be20b81d503c6 0x4345558a6d15cd)))) (q (q (q (w 0xa4005808700d6 0x23ac0f3815480d7 0x2eac31c8952810f 0x26144bd87350f7a) (w 0x1d4000808715ee 0x434194816e810f 0x1c3c4d9870707a6 0x2eac4088931122e)) (q (w 0x457b89850e6a 0x72e589865a82df 0x2eac0b7889f1a32 0x30c57b89850e6a) (w 0x19240008b39010e 0x1ac0a180290016 0x28a459c81548017 0xa40a1806b0016))) (q (q (w 0x234c02489528017 0x1ae698841a8053 0x2e3c043c0011609 0x4bc5f881728287) (w 0xe2c0538ce70262 0x19044d086d1134e 0x1864306863d0c7e 0x106c03587310e66)) (q (w 0x24dc49089650a72 0x29e0ed800111b2 0x1834316806b11b5 0x76c00080a7010e) (w 0x5be0058cff014f 0x1cd431689e50399 0x54c0b7841b010e 0x5be00581db0002))))))) (q (q (q (q (q (q (w 0x354c360898d1885 0x23644a481cd826a 0x5bc0a1821b820e 0x29e00581db014e) (w 0x4043860d00d5 0x19042b9414383b6 0x76c000896500d6 0x22241ca88c082df)) (q (w 0x5bc2e381431aaa 0x170c443416f8002 0x29c32d816e843f 0x29c0b78cfd0016) (w 0x38c0c7416f8016 0x1a404c80b9027e 0x1cfc3a286b30d2a 0x58c01885c1087e))) (q (q (w 0x1b0c26e87711aa6 0x184431586d1131a 0x106c04387330e6a 0x29c1bf816f0b8e) (w 0x2c08381db0002 0x343998b9c8133 0x364a981070002 0xad413c82390511)) (q (w 0x1c4c252843f00d2 0x1d0c3498997180e 0x157c3bc87770ef6 0x14cc015812f0a26) (w 0x354c0b1856b17b6 0x1e240c3819509c2 0x1ce4368898d0d86 0x106c39887330e6a)))) (q (q (q (w 0x236410d84e315b6 0x206c08381db0002 0x254c2978921126e 0x29e0058099001a) (w 0xe5444386e30679 0x17c25a8b6501ba 0x58c2b7807b0cca 0x1b0c3c48195117e)) (q (w 0x1cd439c86d11506 0x34053841b0e66 0x440e89530a5e 0x264107810703b6) (w 0x104c005818b02a6 0x1ccc4c680c0801b 0x234a053c73513ca 0x84c05cc8b9072a))) (q (q (w 0x106c04380a70c5a 0x404c800d1aaa 0x1cca006c00b03b6 0x14e420d806b1a36) (w 0x266587800c80d7 0x31fa053c1070399 0x1d2c57b40c1820e 0x5be0d888b8827f)) (q (w 0x25520c7c5950945 0x6c64698943014e 0x252c251899b0835 0x234a0e6c1db11b6) (w 0x21e4006416f82de 0x2e8430089c8841f 0x1cd44d0898d0d86 0x2b6c20d87310e66))))) (q (q (q (q (w 0x4053892d10fe 0x1cca053c52f03b6 0x29c468841b190e 0x6c40e6852f075e) (w 0x41c0ed800100d6 0x264107800d0016 0x22dc25188a880d7 0x1ccc39a8a830d86)) (q (w 0x1ac0b7852f0836 0x41c0ed8001041e 0xe64035c0990016 0x334409f40a7801a) (w 0x55209fc0011172 0x284c20b415583b6 0x55445b8cd3098e 0xe8c59c88f1027e))) (q (q (w 0x264035820f014e 0x18dc00581db0002 0x79c043400b801a 0x1ae17a8418801b) (w 0x259a04cc5ab09a9 0x2c8a053c00b161e 0x259c1d788c31a8e 0x420d873312f6)) (q (w 0x2c053895703ce 0x2dfc31082e8827f 0x258c4a6844d09fa 0x24fc46e85bf01ea) (w 0x1d9c4d089671252 0x1cd43618ba10e62 0x222c0f380010836 0x2c0538957027e)))) (q (q (q (w 0x3d600589670732 0x25a4453851d16bd 0x318c5268a831aee 0x222c07a88c3021a) (w 0x106c399897b027e 0x4053895703ce 0x226c3a040a78016 0x229c12c80d5053e)) (q (w 0x26444d384190682 0x1f1c3de81d506aa 0x584533808711ea 0x208c00088dd10b2) (w 0x21ac31b8929127e 0xe5400580a70286 0x3d438f88c281eb 0x29c585800b014e))) (q (q (w 0x76c19a40f58016 0x2164006808712ae 0x3d44b480a70c6e 0x29a043c3950016) (w 0x2c043888b0b8e 0x46aa8334810f 0x344ab80f512d2 0x29c04388c300ea)) (q (w 0x6a2005c00b0003 0x196a006c1ad019a 0x23405a40878a86 0x9243e640a7935e) (w 0x2bcc1228c66819b 0xaea07acaf30476 0x123416982d50432 0x178c32a864f0902)))))) (q (q (q (q (q (w 0x1904666413f986e 0x55611483648287 0x2bca0b0c2170cd9 0x18fc638416f848e) (w 0x7246af41ad8ea2 0xd6c2038a4f195e 0x5fe0bf876c8363 0x73651e89b51361)) (q (w 0x4fa0eac64111e1 0x78c37a80f5142e 0x25ac20f8a9707ce 0x106207acac313ae) (w 0x13a209fc3e5062e 0x30420edc42b085a 0x95c21a41e38c5a 0x115431c41e784d6))) (q (q (w 0x1ccc39a89a713ca 0x2fc29c81ec841f 0x33b44ee8b21036e 0x131c1a2810d0b5a) (w 0x1d455c863883db 0x86e2e188748433 0x240a110c4750be9 0x171c48342298436)) (q (w 0x93e2e089068473 0x212213cc5ef0045 0x41c25142898016 0xa7e0058844853b) (w 0xfca155c1e1083d 0x2f4a15ac7b7057e 0x14a420c841b03a6 0x1954298875083a7)))) (q (q (q (w 0xc7c21042e9986e 0x9c45e642eb8662 0xefc38d8389078e 0x16ac61942f3869a) (w 0x269c54d83888647 0xcd639887331342 0xd064c689a707f1 0x2abc47f84c51665)) (q (w 0xd2e0ee86c1020e 0x1ef41a58639120d 0xd044e486110182 0x2121a5c1070a72) (w 0x1b3c0b980030bc6 0x120c31e8b170d3a 0x195432881bf017a 0x61c0ca8a3f188a))) (q (q (w 0x1d9434486d50faa 0x1e142b789c30696 0x41c47d88f70682 0xf5a001c1dd0a72) (w 0xd5c529408581d2 0xe0018854817b 0xe32074c18f11fd 0xa720b9c61f0e36)) (q (w 0x23fa0c7c4c70f62 0x2854449419593da 0xd2e3208680837f 0x5ce2be827702e5) (w 0x22da148c2911a25 0xdb21a7c0750c56 0x2f4c0ef435382ae 0x317c294853b13f6))))) (q (q (q (q (w 0x77c1f381d283bf 0x4f21b2c9d70a76 0xdae1c683890382 0x13c21c3c53516b9) (w 0x17ea0a2c4d1028a 0xbf4471802f017e 0xdc40af815d0cfa 0x277c3458ccf071a)) (q (w 0x1d43ae87651342 0x57e09a810d068a 0x30dc04f8c450ea1 0xfce6ad861487df) (w 0x10fa1fcc5cb0d01 0x7744bf440d8076 0x19446b9864e8823 0x10b66638bb0882f))) (q (q (w 0xfe222ac7331a29 0x1eec03a83f309ae 0x1ef44d386510916 0x1f1c4ef89b1068e) (w 0xf244e8864e87f3 0xa5c3748d3e8793 0xf1c5eb82f5018a 0xefc679841b0712)) (q (w 0xd3431689910e36 0xefe32087c707be 0x2b82240cc3312c5 0x1c2c21f44838a5e) (w 0x120c098803108fe 0x57450c8aa90ad6 0x1a2c4c6878902c6 0x18e43e387bd0f8a)))) (q (q (q (w 0xc6297862d020e 0xe2a098c3551971 0x26441b2448387ba 0xd963de89a70f8e) (w 0x2f3a245c12306f9 0xd1c1e544a398da 0x12960ba83d68797 0xdd225ac78b07dd)) (q (w 0xf608a8b41007a 0x34c2f085d71475 0x14b448c8aa91966 0x1d431c87bd131a) (w 0x12ee19682aa81a7 0x28f2142c25d0509 0x132e1f183e10f0e 0x135629685dd17a9))) (q (q (w 0x128a26ec25b1961 0x232c6ad836d07c6 0x13c61a3899113be 0x1d42279cc811325) (w 0x14e4541450d91ce 0x14ec4bd850c8a27 0x1f6c399852918be 0x12d2286c28f1196)) (q (w 0x45408089df134e 0x18e43a987c70f7a 0x193c11b83f88a63 0x1f1c4ef8641132a) (w 0x12d21fcc7bd134e 0x9416444b59ab6 0x2cfc1af88248a67 0x2bc054805b00b2)))))))) (q (q (q (q (q (q (w 0x1d82054c7f50162 0xff441240af8016 0xfe41d087e88163 0x1343a98639022a) (w 0x1d43fa88031012 0xe5c3f880a9068e 0x2072026c8210fea 0x1363fa804d074a)) (q (w 0x1341fcc00b1af5 0xe4c3fa404d803e 0x16405883908a7b 0x1343fe87f500b6) (w 0x17542d0881680b3 0x265432782330486 0x1f1c3de89df134e 0xe7c3f4881d0c72))) (q (q (w 0x1d432087f50736 0x1fc402c86230152 0x208402687fd0a7a 0xe9400f83f8809b) (w 0x743b087f5103a 0x1cba02cc01f002a 0x2f144e58817142a 0x1d431c87c713be)) (q (w 0xe5c1d087f10fd2 0x2a43fa800b0fc2 0x7c00a801d0ec2 0x2072026c059009a) (w 0xe741cf8d7b0e56 0x14f43f88347003e 0x1363fa804d0152 0x16c40c8c25172d)))) (q (q (q (w 0x2c8202cc5bd00ba 0x288a02dc3450226 0x18ec40e405d86aa 0x162424040a980b2) (w 0xfe62d984808163 0x120229ec5b70901 0x16ac145455b8b6a 0xa0614084808517)) (q (w 0x12022aec58d0901 0x1134240455f8bfa 0x9f613e8480889b 0x120213fc27f0901) (w 0xa0c2404287850e 0x15b650d84808507 0x12022b9cb3b0901 0x271c24043138626))) (q (q (w 0x160e35184808afb 0x12022c4cbfb0901 0x316c2404385870a 0x165652a84808b1b) (w 0x31022cdc6a50901 0x31cc24045b38b56 0x16de61284808b6b 0x12022e5ca990901)) (q (w 0x323c24045518aa2 0xc062d583008b9b 0x1202258c4b10901 0x278c24045d196fa) (w 0x56e0ad84808bd3 0x12022facca10901 0x89424045fb94a2 0x17f66858480844b))))) (q (q (q (q (w 0x12022ffca4b0901 0x328c240460198aa 0x18603084808c0f 0x20720b3c5ab02cd) (w 0x140c054405980b2 0x31443af40a980b2 0x9c02680590756 0x5400587610152)) (q (w 0x162026c01f003a 0x5400e875710f2 0x1dd2026c04d003e 0x5400e804d189a) (w 0x194a00ac059003e 0x324200ec6190c3a 0x741b9870f130a 0x1d2200ec5390226))) (q (q (w 0x104c057401f8b4a 0x1660828c2a809b 0x2a64628d8510a1 0xafc1e880410169) (w 0x2b8c02282ef12f2 0x127404881750336 0x1e2a020c0150926 0x264c3cc824501fa)) (q (w 0x1ef44ef89a715e6 0x14b44fc40458f8e 0x2d600a80b4815f 0x295a0cdc01508ed) (w 0x5418243d1802a 0x11de00a86ca860b 0x2a22240c01514c1 0x5416d45ab802a)))) (q (q (q (w 0xfe00a803e85b7 0x10d2239c01508e5 0x545194435802a 0x11e600a84788c13) (w 0x10c221bc015086d 0x545714431802a 0x183e00a87ac8c1b 0x1eda308c015170d)) (q (w 0x545a94613802a 0x7d600a81f48c2b 0x29a0c2c0150309 0x540d840a7802a) (w 0x186e00a8cee8363 0xad230fc0151221 0x540f342b5802a 0x841d58128802b))) (q (q (w 0x239c53e41298032 0x1d420f3c9df1782 0x14a429d81df1ace 0xf940f387db18be) (w 0x12fa0f3c50d07ce 0x20fc480894303ae 0xed448041d792ae 0xedc43c81d6897f)) (q (w 0xe9446941d79202 0x2c626883e8a1b 0x293c0e541d783ae 0x20c34c86908397) (w 0x171c4a9406780ce 0xecc440408383ae 0x253a294c83f0106 0x9c42de85c10ada)))))) (q (q (q (q (q (w 0x1c1c4a189a10712 0x19941ee8d4719da 0xe6c469834512ae 0x75c4a9852900ea) (w 0x14a404188808a53 0x25540e589bc8a53 0x44c43081d712a6 0x72c1d080288397)) (q (w 0x2c41f80831102 0xa60eb85291202 0xa4041c3a71171 0x2404005883e8397) (w 0xeb445c41cb8396 0x72e2aa81cb0052 0x189a091c1230535 0x11340a241d78162))) (q (q (w 0x996132848a828b 0x254a14dc2cb1895 0xa445c81cb0756 0xa41d888b88917) (w 0x122c480800b107e 0x2402014c1cb12a6 0x20fa0e5c00b0756 0x12d20e5c1cb0762)) (q (w 0xa449889171022 0xdb412289a70917 0xd1444f871512f6 0x2c1dc883e896b) (w 0x220425f89530a53 0x33ea31ac9531382 0xedc41f4645999e 0x240425a89530c8a)))) (q (q (q (w 0x18d44c2873512d6 0x155431ac345113e 0xd424686548c8b 0x11438289a705a6) (w 0xbe431c87c70f7a 0x1a5c13d809b0632 0x3840098b2b0dd6 0x1d449889171022)) (q (w 0x8ec3a980290bc6 0x1161468345048a 0x1d40228a7115e5 0xe2c18386450b7a) (w 0x18d403a8345096a 0xedc4804045913e 0x79c5fa8ace84f7 0xb5417d827b07ce))) (q (q (w 0x2614381873505a2 0x8fc5b683250e1a 0x245c40883b91102 0x227c2f180451262) (w 0x2a0217cc1530052 0x914245431980ea 0xc64538889f15e6 0xbe44a9831980ea)) (q (w 0x122e03a8a7085f3 0x1924058824d0af9 0x16f401485c1129e 0x2c25f424d8466) (w 0x20fc11f8881091b 0x71405d8b4e896b 0x250c00e85850b5a 0xa4498881110f2))))) (q (q (q (w 0xb5417d80f5107e 0x1234440832505a2 0x1d9c38187350faa 0xdb4383870d130a) (w 0x24c448b8811096a 0x20fc01485e3068a 0x227c17c831912a6 0x1d4298401d808a)) (q (w 0x1864126836c808b 0x122c3de89a70c9e 0x227c03a85e30c72 0xe7c48040f58052) (w 0x254c41f88d30016 0x1432126c01d01ea 0x254a00ec24d003a 0x84a00ec01d01ea))) (q (q (w 0x7445c80f58396 0x9361a6834a8427 0x7445c83ad0425 0xc6622684ec85f3) (w 0x20fc00583a71201 0x84c00e88b905f2 0x84e3638028803b 0x253c4ca89850faa)) (w 0x8cc12c825d1172 0xa44758641003a 0x5f3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17046183961),(1,7084252354572324438041),(4,66526762426390),(5,532505),(6,990878240020267153),(9,14942159955973048942596),(10,1031440325292630162),(13,14631403653),(14,15033794656),(15,68311540670582851644719204),(17,14631403667),(18,14631403683),(19,1008895386771816544),(20,15033401440),(24,299611716231608082361280077849),(26,6085386449600359341903236829511696),(30,1531393206217252869),(31,53199119357137855168643125),(32,547231461933678811951114969221),(34,309521582705377753471826370566),(36,66524144902164),(37,7231884875401056583813),(38,729663412841750553),(42,188030850613255),(43,95668116070537),(44,10330613559580208341014),(45,414376249386246173),(46,1148524020402397338),(48,139103590522982),(51,22970623698441270076710916),(52,1188972292932182020),(53,1441187619047596071),(56,911225422667816618447591571503),(57,62870636635070971071570060),(58,974901),(62,973051398690463094309457543172),(63,2398315447853504561184),(64,11068393247788337758237),(65,1008912430745255988),(66,855786745484189843),(67,16980336797),(68,5903665253400882323589),(71,4612235516959917588512),(76,16040444007),(79,208915598516269),(80,37782474029666570345046041),(83,71333486338787744800817309),(84,6715348961458999623708),(87,563016481794523233),(88,15369789542),(89,105564995911839),(90,11678236816),(92,1008899231706431540),(94,99517413482644),(96,1531292598621413401),(97,16711630906),(100,1144037463540572278),(101,529870376669163829950157144080),(102,119989614136321549866778630),(105,2535600811265294980016903391707142),(106,102815948365981),(109,544971293200932896),(114,562193327265861663952377045139369488449555),(115,131403183644834),(116,4340911053476388671575207750869012),(119,124256760553619),(120,119997251088369166206705670),(121,14363025563),(122,123157450391648),(129,10330361346456203501573),(132,123615100264523036400721926),(135,51177326554227825285614408649511403526),(145,1031423832416788613),(148,136902151004309),(150,109413689352324),(152,1148524020402397354),(153,9335119975916029411356),(157,10256632915856673923090),(158,10256777031044749778962),(159,1441187618577834029),(160,125355600846888),(161,208915598368813),(162,972895727280873574),(166,3501383072076922303766703468608220092350824471),(167,819742003801809042),(168,963870386017198226),(170,6863008549520194969746),(171,102266795630643),(172,990912328638914717),(173,118209782161510),(175,12581071314322140340249),(176,2028404381750012643538557139468292),(178,6494015113553259995285),(179,125359560679527),(182,125357210992681),(183,1387164214258737197),(184,186927177818165),(185,2474746156628341608171440798244886),(191,74960300628061137415471224),(193,120409074008211),(194,66497819985342022083092628),(195,10478187500625012670484),(199,436896996301971481),(201,1441205211434950685),(202,841863911329520697180749733913),(203,8449410519962276364451),(205,106115691405456),(207,995364245246312501),(214,980563363679048020811141709890),(216,9408979014204228296861),(220,53171067177950769392573696896862978054),(223,1139536612691542060),(225,1576312652513886231),(227,129757741490339),(228,104466155282579),(229,136904231526496),(230,563000534916046868),(233,63144820480365259176496424994962907142),(234,102262970998904),(235,125908175700070),(237,1540295949585768470),(239,63144820480365258807557029473636556806),(241,544971292731088928),(242,206720401309817),(243,2535494339052261670414373613707270),(246,713091245102408706011483775001),(250,106114550341785),(251,139650258903080),(263,1445724207983632413),(264,5111721869549913748249012645986437),(265,1711491011891208288),(268,66524010659876),(269,105564391383104),(271,136350717116517),(272,130307430506668),(273,115460667695267),(274,8338820134109770457190),(276,125357211844672),(277,100067035119783),(284,136352327270441),(294,124826203092707527279206455),(295,136352327573568),(303,1031423831544315944),(306,815249400700018821),(311,1026915284316102803),(316,1067479020399337619),(317,1121519462786007104),(318,92919941062758),(319,96218610196582),(320,100616656707686),(321,96218475946086),(322,9335083949869669654697),(323,100617059360870),(324,17046896705),(325,819750800968704103),(327,15975173135896802664489),(328,10847144907794593128457),(330,139654957080672),(333,16980410413),(334,10330613578273650876441),(335,136349643374657),(337,51511966255614090670908775577913057330),(341,1441205211434975261),(346,7121285480700766822554),(347,9298154421375527026716),(348,66524413337620),(358,226503757905961),(363,169882935984220),(365,12819243169),(366,170978420703273),(369,4612235524110300315745),(372,8032775075258835173467764929609773),(373,1947304460243541378314050268758022),(377,71949049537185222856822018935915765815),(380,1008908582455124064),(384,819752450236145767),(385,563016481794433083),(386,131403519107230),(387,1396149973036736550),(389,68310876637341842658328739),(390,8338788606713825362083),(393,71938096822548198619160678),(396,118761685925990),(398,66526762426438),(401,2089063),(407,186931809394770),(410,97020909241567756383871014),(413,8707732492637753811089),(414,105564995944616),(416,229256563752980),(423,117659824758903),(425,1387210952025743396),(430,1116993324915392632),(431,1148520721598955670),(434,933444571431029033247564865542),(437,6288235307460345269194200354848786),(450,8449577159745693040742),(451,1711436584387452957),(455,1396149973036613654),(479,7646777942160270625346916821950470),(484,37783433354933995416469530),(485,11585104749883287748634),(488,842270997658943632),(489,3383611),(501,11437512782895235981337),(502,1062975419295572137),(503,14611532742961077436461),(504,563017027187785757),(505,517280375533227851047081188330981004722180),(506,17047683113),(508,130857051930726),(509,119997251088368065889599494),(513,3062402729309374701572),(514,46850487745575044143079474),(518,1459221259950268437),(520,3578907060873059311624),(522,9150652539580336504876),(523,1010273924621969205002758537261),(528,1947304454500553425822304321011718),(531,89070240825411),(534,8449590678241492107427),(536,108312768168068),(537,109412279795844),(538,116009349562500),(539,124805442584708),(542,454914143456477189),(543,1459221259950268420),(547,139103053308061),(549,21878325319),(550,14430036070),(551,139104864895004),(553,208915598680123),(554,228715531870249),(567,14942340130748496445506),(568,117659019452502),(569,112710814679172),(571,547235693063366998711170474132),(572,120407396073604),(573,89070240825351),(576,140200686117008),(577,11437841578103627202582),(584,2398315445104255696916),(589,1031448573240443021),(592,563016481794433044),(593,3568251274284576785656348202509811981467402246),(594,855786745484271773),(598,1648378493627318318),(599,1744480358463926014094042604896262),(600,968381683366830182),(601,16979878045),(605,1441205211434917917),(613,517249969057436205706030699464956550709254),(614,12618104419006816624659),(618,14021056788618820722708),(622,6899870508621260488837),(626,292183169190877664491053121606),(627,14631403698),(629,3579060201954503745567),(631,9297888682611179692156),(632,8782523542325283402811903733735430),(633,563000534647611412),(640,136354744041592),(646,1121519462786007094),(648,99517815881786),(649,1878069767647240212),(657,12986944727088997072925),(659,1139547061005254684),(660,1121519463859748929),(665,981896881436475563),(669,208915598516253),(670,124258102853734),(680,118761685434470),(681,9335083925677795622956),(682,123156577591392),(683,2150175607069896720337866078683142),(685,130857051668582),(686,15235047526),(687,140203772993638),(694,125908511146086),(697,1148542161538850918),(702,129757741351014),(703,250093812170447533423001124868),(704,4612235516962065235988),(705,129757741686886),(707,2150187987981889525463080228667396),(708,8338820134109770432614),(710,855784545454309478),(711,188030850613327),(714,129757741613158),(715,1769969634238832644),(716,130854770163776),(717,130857052069990),(721,9150314730021503279224),(725,140200551866512),(726,391843407708028953),(728,563016481794523195),(729,17114341479),(730,8449369985366539518054),(731,125907370295398),(733,139103053258885),(741,118211594076262),(742,7969961826473695289446),(744,1031432078418583654),(745,2398342472200383283220),(756,130857252995174),(760,9335119974267702583350),(762,139653346279526),(765,1139536611954237542),(766,108862993883238),(767,125907236061286),(768,1139536611417333862),(769,229256563482653),(771,1031433178601300070),(772,972866589752885380),(774,106114751766686),(775,120409074065540),(776,97867407704196),(777,106114550341789),(778,17114341520),(781,477897147441575260404673151029),(783,95668317429913),(791,119997251088368065553940484),(803,15053101678127867445306),(814,16980254925),(819,7010586994713040208025),(822,2028404381750012634529708617285636),(823,14352044320389790793794),(824,14499438098204019703812),(826,1825580282690812405835944039596036),(827,14794586003383372529668),(828,14794766178158820032578),(829,14610172612439680614406),(831,15089733908562725355524),(832,15237560108916392214578),(834,1391681010508791828),(836,3449173),(837,3547417),(844,3219725),(847,1582216129874555527191914881269764),(848,14462598659850004201478),(851,15385134061506068627506),(852,15089787958356128956422),(853,15532708014095745040434),(854,1139530564975902900),(855,207266331418721),(856,3252501),(859,3252503),(861,17114341563),(862,3350807),(863,531472586463412231),(866,238718270189019144),(873,3514653),(874,3547421),(875,6308067097519710302440516527267860),(878,3350817),(879,3481969),(882,3252517),(883,3186983),(887,3449129),(888,8707786535833684967581),(889,3547433),(890,3219755),(893,139104864895072),(894,3514711),(895,3416365),(897,3481901),(898,3547437),(904,3219781),(905,14499618272979467206722),(907,3449143),(909,3547447),(910,3252551),(917,66524010659865),(918,89070240825423),(919,774708206148550700),(926,756693807639068712),(929,3252549),(932,1026909785281298532),(934,68727597342749),(935,119860458913820),(936,14610298737421724516418),(937,66524010659860),(943,810737003167514676),(944,864780198695960640),(945,819744202422255670),(947,3383639),(950,1116981777828708472),(952,186922480279572),(954,729666712316706840),(958,1134996176338190460),(964,3514721),(965,983017480915911197966488092676),(967,14021056788619290484756),(968,3481957),(970,1396149973036736534),(972,119697676230353639839383581),(978,1026913082406707240),(979,140200283398314),(981,14647012061241271173124),(983,2029380559781438365718),(988,1026904284635504661),(992,118758799507500),(996,11474406286437630132246),(997,136354073247864),(1000,106115154411564),(1001,1139532214243139642),(1006,1441187619047579689),(1010,125358956970084),(1014,119860459044908),(1020,124258908168355),(1027,262472608100405034160608231430),(1029,972895730300870809),(1053,1582191373794258791636246970105860),(1057,139650258903160),(1070,15385147566806989709348),(1074,69217681669002059599462444),(1084,2040023),(1086,119860459012136),(1090,9150400301163202388088),(1099,138555176222806),(1114,119860459110452),(1125,175926223028265),(1127,61662227405367295362703414),(1137,51513264203524986388969750141889331220),(1143,130869429954477903000576008),(1144,12483231802),(1148,169328347856921),(1150,119860459208768),(1154,1139532214645792832),(1159,1139532214645030940),(1162,9335083946572611223604),(1164,186923151171603),(1166,1121496922730168344),(1167,911234489611508778457467584558),(1169,66526628208708),(1171,10330613552982870097937),(1173,990879889489035277),(1175,6899798442230055862412),(1177,11400524734548804837396),(1182,138553096503420),(1184,90673421260580225223573545),(1187,119860458881048),(1192,234973840262091569683185329389895085664624758602383364),(1205,175926223028269),(1206,1441187618846335021),(1207,15053020599040051101762),(1208,12618104419006816903193),(1209,12617964804669589348377),(1210,125909249466501),(1213,3416373),(1214,3088693),(1216,9334975827192111595665),(1217,208915598770235),(1218,3449141),(1219,2150158270771006118228631549427716),(1222,3416405),(1223,767587811868264345315175751730),(1224,3547457),(1225,169328482099220),(1226,169328750534692),(1227,14647012050793696116740),(1228,6174449683),(1230,207262304419888),(1232,3383607),(1234,124259512311955),(1235,3416445),(1236,3121473),(1240,169328750534676),(1241,3514709),(1243,37783433354950488090910740),(1244,1387164214258737193),(1245,545000430460338208),(1246,125359358943328),(1247,4612140932570844381229),(1248,1387137825644060713),(1252,1531277205123080217),(1253,1387141124380270633),(1254,208915598884893),(1255,169880721063956),(1257,37783433399989785114329138),(1258,17114341559),(1259,175926222970927),(1262,391843407707971592),(1263,3547445),(1266,3449209),(1267,1585320401457127453),(1269,3579091739247664300100),(1270,12544348973408069263385),(1272,4612172457769041264672),(1273,2089023),(1274,125908175700131),(1275,11843341154166113714198),(1277,2150158270771006118235229424582662),(1278,292170473846215003929512673288),(1279,18740379584583234373206036),(1280,125907236061347),(1281,119307280253014),(1282,99516070953000),(1283,99516070494248),(1284,125354527105048),(1285,92919001186356),(1286,139103590645933),(1287,9335169524311380041848),(1288,1391648022005620768),(1290,16980418733),(1294,208915598770205),(1295,186922815750164),(1298,13614183541548704366604),(1299,37783433354926297895436300),(1302,66526963474461),(1303,187470289600532),(1304,175938973737005),(1306,1531277205458821149),(1307,1387138925356941332),(1310,208915598639163),(1311,208915598368797),(1312,1878051625705439252),(1314,88521357598816),(1315,125909249663140),(1319,139103590523037),(1324,8782533445845597685855752194072582),(1325,1535756613347213332),(1326,369324309858033669),(1327,1765463836863447070),(1329,25233924183),(1331,25233924151),(1333,6085460710890110692861538700902412),(1335,136350716960808),(1336,20737630326),(1340,93696104699460626340290579),(1341,1139532212296941592),(1342,119686534126683053747314694),(1343,27918278774),(1345,229254348840980),(1349,125354794885148),(1350,1535757713060167700),(1351,7010605009111549714582),(1352,544971292731113504),(1353,123159933714528),(1354,11585104753182225391642),(1357,208915598639155),(1358,104466155413667),(1361,1540297599323136022),(1362,544986136003772441),(1363,169882936098924),(1364,186923487027220),(1365,206718655995932),(1366,120411020517574),(1368,94569275269164),(1369,193137688850243785514731831302),(1370,136350717378584),(1373,208915598770275),(1374,1396215947962236935),(1375,4612172442925231693872),(1376,1531268957846544409),(1377,562985691509088301),(1378,11437445230550093021225),(1379,125909249327237),(1380,3514649),(1382,8707786537483153735837),(1383,1441187617906696224),(1384,9335038892430503157900),(1385,69218087537911223741988928),(1386,84628386469267435451236372),(1387,2535571098588731946571302363709446),(1388,463042169349179571497212215443),(1390,1031423832416952468),(1391,11843273600171703156777),(1394,11437373172956055093273),(1396,1387199398630826004),(1398,136352395354232),(1400,563003285574164509),(1401,169328482099236),(1403,169328750534681),(1405,1531292599292936212),(1406,102265856663610),(1408,563017030140878868),(1411,517249968732870609721648164368748143329286),(1412,17047519353),(1413,17047027833),(1414,11437512780696078565398),(1415,2040033),(1418,102816485245076),(1419,15053020595190753755202),(1420,17047691350),(1421,1711436584387567645),(1422,1139536614504374429),(1424,414376249252003860),(1426,1715936335053242390),(1428,208915598770273),(1429,14351864145614343290884),(1430,8117346601489669456017),(1431,8117409653533988520083),(1432,123616244075262640916799494),(1434,2398355982999265476637),(1435,129665264115498192266797076),(1436,17114292407),(1441,563017031751745628),(1443,1860053724232704050),(1446,4612231004563391750185),(1447,1947304459941199242945950717706246),(1448,1540295949585793046),(1450,69218936097140866101854232),(1451,186925231865924),(1452,229256563753028),(1453,207266331197508),(1454,208915598639149),(1456,169334790332466),(1457,1441187618846269481),(1459,1148518520494489624),(1460,105564391546944),(1462,1387138925357015081),(1463,1026913077574344741),(1464,100066833408054),(1465,22817562644),(1467,186923151450132),(1468,1531332185201279058),(1472,11437661434118532382758),(1473,1135028616763637789),(1476,1787984032748314628),(1478,3088737),(1479,117659958976631),(1481,995415926924337330),(1482,71334666952927559860641949),(1484,11437445230550093045801),(1485,1135037413259452634),(1489,8264871014483444801632),(1490,819754096349077556),(1495,6085386431465328322524682710548484),(1496,1062975419295498403),(1498,124259512541362),(1499,89462908966927663184003080),(1501,22817767491),(1502,99517815881782),(1503,193520556802127),(1512,98967321616436),(1513,63140865323836744350787136037151031302),(1514,14021056788619290443796),(1515,96725650673923516201844767),(1516,93696104699460626004828182),(1517,1585320401322631191),(1518,563017031751745633),(1519,4612235516962065121300),(1520,124259512262803),(1522,186926976614468),(1523,1441205211434975257),(1524,1116992225403764856),(1532,1441187618846335017),(1534,169882935853115),(1535,563000534916046873),(1536,4612235516959112183844),(1537,4612235513110821486633),(1541,11544125607),(1542,1387164214124494853),(1544,545000430460313632),(1546,176480005865580),(1548,1576312102154035230),(1549,3456776133339972999802994985281808532812906500),(1550,1441205211435089951),(1551,1441205211435032607),(1552,1135009372893569078),(1553,9335119974268373672000),(1555,119860459159610),(1556,1062975420973555876),(1558,8032626513990533241755717719015430),(1559,279253417023709206),(1563,208915598762029),(1564,3578961113415846068253),(1565,175926222757905),(1566,4612231007312170688537),(1567,436896996167925789),(1570,25502392411),(1571,981896881436541108),(1572,16980484301),(1573,16980410540),(1574,2039961),(1576,436896996302168089),(1579,1540295950055694406),(1583,25502392427),(1584,124258908332213),(1585,68725986730009),(1586,9335169524312118607992),(1589,237708969987889299084955287558),(1590,1441205211434917905),(1591,435579043897361967706576557386363226685446),(1596,14499438098204489588742),(1601,169328482099229),(1602,76472638606797828695203973),(1604,1026904286313685016),(1605,50780861876043571369492520),(1606,76774906955189633609343124),(1610,982944340424173133789904551940),(1615,229256563884124),(1619,1657385143259897873),(1620,119988322805682997972582406),(1621,9150616484391481917560),(1622,1711436585126076493),(1623,986392784549593245),(1624,6899870508621260685452),(1625,1878069771338743828),(1626,1031423832416870548),(1627,1603406818917769252),(1631,1878069770264682516),(1632,208915598860396),(1633,2072781),(1634,1031427131153162388),(1635,1067479020399337635),(1636,138553767297148),(1637,1387137825308483604),(1640,1008898681950707761),(1643,1139547059998621724),(1644,1135043460841013357),(1645,136354743484457),(1647,125355600846948),(1648,1116976278525091861),(1649,118789505977467743968075782),(1650,37554585544326720830197337870600110220),(1651,25502392397),(1652,208915598680141),(1653,71333006696414731956347029),(1654,391847256133115929),(1656,175928370536465),(1657,1441187618846335024),(1658,9150332724075624693846),(1659,1139536611417235589),(1660,1252046328155013143),(1661,136904230830166),(1665,9150648035978226319480),(1666,963875885588340800),(1670,9335083917981214146600),(1672,106397278479194287239577617),(1675,139102986543277),(1678,11053687824636147982928570847921830126394315784198),(1679,56523960545025250742829084),(1680,35666521727366105403654152),(1683,1531274453324038149),(1684,126035018231848915955916835),(1694,544750141209182833666945351724),(1698,9335119980317432447020),(1699,169328482099225),(1700,136900539482136),(1701,8744788135111843749940),(1702,5030582327614918996534729945268344),(1704,1540314093608165446),(1708,11275280391),(1709,20669964307),(1710,9334863242146812952620),(1714,25994783057009696403808272),(1716,176475307679780),(1717,3726535070953660391469),(1718,1391679362986172466),(1720,123315045777652445849600045),(1722,539803519245128170964003504172),(1726,169328347742237),(1727,896315288739037236),(1728,169328347815941),(1729,119997251088368066158018566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc1b680fd0199 0xd2e314857c81fb 0xefc245c3a111a5 0x253c1a585bd0c72) (w 0x204432785d50426 0x1904005883f1262 0xa44a982f911d6 0x1d431680b88427)) (q (w 0x269c10940b98c72 0x2e64a980b90f7a 0xf2404781b305d5 0x2e20d9c641157e) (w 0xeb441f40b98a52 0x32c430f42138016 0x9c03680910422 0x2e8c59685ab0392))) (q (q (w 0x287428e886101aa 0x7401486490caa 0x135c694824a80db 0xd144c98af3022a) (w 0x1474325818511a6 0x2e8c03a80290596 0x248a108c01d01aa 0xdac24542f9887e)) (q (w 0xdb44c3821705f2 0x20fc65f8a9b022a 0x1adc3a180750016 0x311467387510b82) (w 0x356c49889a718be 0x245c01482131172 0x84443042f99022 0x97403682f90a72)))) (q (q (q (w 0x1d4437285c1129e 0x269c62f8c4519ce 0x1f1c3de89a113be 0x24c448b86390f76) (w 0xa405c828d003a 0x104c005883f0192 0x1b610988b900ea 0x20fc03683b912a5)) (q (w 0xf440d4406d8016 0x1474202400d801a 0xd1c32081af034e 0x23424089568173) (w 0xf7400e80b90193 0x32417240b98052 0x26c407b80b88193 0x22e41e38721130a))) (q (q (w 0xa9c1848613074e 0x234c1a680290c82 0xf7403689010736 0x7419b80c88173) (w 0x2e605c806d1202 0x7405c825d1379 0x3261da89528173 0x2e603689010172)) (q (w 0x9fc2af85e91379 0x184c4a989570b7a 0xcdc05c8425076a 0x2e600e806d1202) (w 0xa400e861b1201 0x66426e80268423 0x35430982b502f2 0x8440644199803a))))) (q (q (q (q (w 0x23ac0cc83a71172 0x2e603689010172 0x218441f81050091 0x24041d988d30172) (w 0x1b448080c900da 0x1b41cd89008173 0x1b448080830172 0xce419980b480db)) (q (w 0x1d41df86388107 0x32603680f48173 0xe7c46981ed19f5 0x171c58b89530dba) (w 0x14944c287d518be 0x2ffc57b89010a6e 0x220449889170016 0xa406488b900da))) (q (q (w 0xf4c0a68abe81eb 0x19045fc83df0e62 0x2fe41ef89f7068e 0x245c286834700ea) (w 0x9ec03688811262 0x19041f880f5107e 0xa406488b9068e 0x26445fc850c8193)) (q (w 0x1b44408c450fb6 0xa407a883f04f6 0x178455f850c8333 0xa413d81990192) (w 0x9ec66880f5107e 0x3d441f85c712a6 0x255a064c06d1102 0x3d606488eb0d76)))) (q (q (q (w 0x20fa0ccc06d0aa9 0x3d4480800b074a 0x18ba0f6c19912a6 0x8461fd8ca9022a) (w 0x2c1a0f6c1ed11a5 0x356c5798c4519ce 0x1bc2109c97b134e 0x11dc54982bf1736)) (q (w 0x9a449781af016a 0x2dc013894f0122 0x74421081c90b86 0x107c4eb83dd07ce) (w 0x2e8c10987331196 0x7b40f3886101aa 0x6644a981cb1172 0x24040058cd1107e))) (q (q (w 0x204406488eb01ea 0xa43248931122e 0x760368881003a 0x14f2013c5d50af9) (w 0xe7c11240298892 0xe4125406d8162 0x24fa064c99306da 0x2c47d40f58646)) (q (w 0xee441c83b50333 0x79e281801c8397 0xdc4345871b11c5 0x163c09a89330ede) (w 0x72c43d8075125a 0x313441c810d068a 0x7b6587801c8397 0xe7c46688790396)))))) (q (q (q (q (q (w 0x66662688390332 0x24da0e5c25d0af9 0x9ee49a81990b82 0x24d215ac44d0a79) (w 0x6c39642f98b82 0x2efa184c0250046 0x74199c639171a 0x66449b80750a7e)) (q (w 0x9ec03083090a3a 0x24da13dc65b01ea 0x1274614434b8b8e 0x816102801c87a3) (w 0x721f8c4f90039 0x152400e43fb8a0e 0x80e101801c880b 0x720ffc1ff0039))) (q (q (w 0x151400e448b897a 0x12d62a3801c891b 0x7225ec4c30039 0x141400e44bf8982) (w 0x130e27b801c8983 0x7226bc4fb0039 0x14fc00e420b8416 0x13de2a0801c89bb)) (q (w 0x720fcc1f90039 0x83400e41f383e6 0x826104801c841b 0x7227cc57b0039) (w 0x15d400e44fb8ae2 0x14162bb801c8a07 0x153200ec5790039 0x15842a745078ac2)))) (q (q (q (w 0x51627f81448a1b 0x186a294c6411805 0x19041e445318826 0x1c617b80708793) (w 0xc20b9c63102e5 0xe9c43d403183ba 0xbde13d88b30b8e 0x22cc17b83ab126d)) (q (w 0x2c41c427b84f6 0x66445983b105ef 0x14fe13d88fb126e 0x12a625584a90639) (w 0x133c184806105f1 0x28c04e84a90196 0x119c232845f014a 0xc6406545418a7e))) (q (q (w 0x294051809d0952 0x14fc233846508be 0x12a449645418a82 0x20e42a084ff0a8b) (w 0x9ec47d853f0016 0xbde17b88fa84f7 0x26213dc0f504f5 0x36427d40998622)) (q (w 0xec417b40d98a06 0x6660cc88b30756 0x10e425e852d13d5 0x2d402b845908b6) (w 0x15442768149098a 0x9ec49d84ab094e 0xcca0a4c4ff089a 0x24dc13d893b0a5a))))) (q (q (q (q (w 0xc3c0a4427b8332 0x15142b680b10b36 0x24da0a4c199126e 0xd2a17bc1990952) (w 0x1734184430f8332 0x13b426784d1086a 0x2334316827b0986 0x11342b6839b04fa)) (q (w 0x28c04e82f70196 0x119c232845f014a 0x2c47d8199126e 0xc3c43d81491072) (w 0x28e26184ec813b 0x66449b809d05f1 0x83400e409d81ea 0xbcc3e340a5897a))) (q (q (w 0x3d600588928197 0xf7c06541499056 0x21145c7882f0c72 0x94c00583af072a) (w 0xb32065c64106ae 0xd340ccc3c707a6 0x21141cc882f07be 0x190406588290b8e)) (q (w 0x564267865f108e 0x8bc0d28533014e 0xbbc56682a7057a 0x354418825305ce) (w 0x2c092811d0eea 0xa0c19f40a78242 0x146c01240cb8602 0x23406582310c42)))) (q (q (q (w 0x32e16c819d012a 0xd341ef82a70331 0x69406541598c82 0x20bc414815905da) (w 0x32e00580d51062 0x32c0ccc4b3108d 0x1dd41ab82530732 0x49408e81210016)) (q (w 0xaf405a40cb814e 0x2c0908ab4833b 0x9ee223865e845f 0x2afa065c0cb045d) (w 0xe5441781c71912 0x9ec42380cb062a 0x1dd406a8831014e 0x4840058125023a))) (q (q (w 0x31417a8420814f 0x2f741c4808f17ae 0x18b41ef834d19e6 0xf4c4c88395105e) (w 0x193c3e787db1342 0x2c3ef83af108a 0x12ba047c09d0c82 0x6ec071832b0636)) (q (w 0xd341ef83c9157e 0xe241c78633013a 0x2b142ae823104e2 0x20bc1a683df0fbe) (w 0x20bc1ef815905ba 0x20a42ea835704a6 0xe642e388448197 0x62c04788290196))))))) (q (q (q (q (q (q (w 0x4743ba80d51062 0x1754090800b024a 0x2c3ba8199014e 0x4840a4811d024a) (w 0x4942598760811f 0x32e04780a7823a 0x71a0acc3af049d 0x16bc1c64199998e)) (q (w 0x131c09a868109d2 0x8be3b389a10c5a 0x287c11784390ba1 0x26340cc8bb511fe) (w 0x299c1a687bb0f7a 0x240c2c58395118e 0x32c484864102b2 0x35446f835701ee))) (q (q (w 0x4943b083af120e 0x23c4198149023a 0x35c0ce40cb8242 0x1bc40d580d78166) (w 0x2cc0c480250936 0x162c06a8253172a 0x56424b802482b3 0x24242ee89031762)) (q (w 0x4943b08253014e 0xbb20acc5d5023a 0x6660d285150446 0x24220cec1c70ec1) (w 0x67448185dd0cbe 0x94c2ea81590332 0x474092876106ae 0xbbc06b82ec82b3)))) (q (q (q (w 0x146431340d78346 0x1b5c4c68afa834b 0x131c1ee8ae50e2a 0x88e46f88c7069a) (w 0x73c05a82830615 0x6940d5808d0446 0x5cc0cc855d01ae 0x5441a681350be6)) (q (w 0x62c07b8399118e 0xd5c12981211066 0x131c271847510ea 0x240c05389090c82) (w 0x4943b080d511be 0x171448340a7823a 0x29e43a8903014e 0x80c05a82bd19c9))) (q (q (w 0xe320a8c1a303e6 0x34141a681350dae 0x171c4838399118e 0x6ac170823104e2) (w 0x160427b8151034a 0x2c740ce89090c82 0x138c26380a70b16 0x484419818b01ee)) (q (w 0x35446f835704a6 0x21d408e81250ec2 0xd5c5da40a782b2 0x23fc08e81250ec2) (w 0x146c2f98cea82a3 0x5442c5855d02ce 0x474092876104a6 0x23fc27b84cf08ea))))) (q (q (q (q (w 0x240a0a8c4f70cb6 0x2f7c21c85c31402 0x54425989090c82 0x35446f825301ee) (w 0x21d408e81250ec2 0x1662053c0a702b2 0xaf417282db060a 0x94c0f98203016a)) (q (w 0x68c08e81250ec2 0x23fc27e8b3682a3 0x193426284c70fb2 0x19042968581120e) (w 0x35c61189090b8e 0x21d406a88df01ee 0x484419815103a2 0x474092876104a6))) (q (q (w 0x23f206bc0a702b2 0x6240d54151896a 0x125428240b38166 0x2540594167804a) (w 0x59c06a8025172a 0x1d8406b80a702a2 0x5b2059c11d024a 0x2cc5ef8439085a)) (q (w 0x29c25989090c82 0x237c12980f702b2 0x474092876101aa 0x52404780cb10ea) (w 0x2674531408f8242 0x25f447c8826814f 0x32e08980b39556 0x5e00b802104d9)))) (q (q (q (w 0x1e6206bc09d1565 0x27456b411d813a 0x56604e867a82a3 0x1a820b3c09d0ea1) (w 0x2743544173813a 0x66604e8b168313 0x19e20cec09d0e25 0x27433741a3813a)) (q (w 0x88e04e846e839f 0x2d3a117c09d13f5 0x2740a6424f813a 0x94e04e8c6e829b) (w 0x20ea136c09d0d3d 0x2745e9427b813a 0xa9e04e896e8507 0x30b215ec09d12a1))) (q (q (w 0x27421042cd813a 0xb7604e8a7c85b7 0x15fa176c09d1661 0x27468e42f3813a) (w 0x43e04e810e85ef 0x35920dcc09d0371 0x27452c42f9813a 0xc1604e89868603)) (q (w 0x74a184c09d1ae1 0x2740ef41d3813a 0xc2e04e83ee83bf 0x57a175c09d05d5) (w 0x274174415f813a 0xc3e04e83f285d3 0x132a188c09d0945 0x2741df432b813a)))))) (q (q (q (q (q (w 0x34e04e80d28667 0xd9219fc09d09e1 0x27420b434b813a 0x11604e804486cb) (w 0x2e20d9c09d0365 0x27410940b9813a 0x27604e81ac8427 0x26cc5bb887911fd)) (q (w 0x195c28e8d470e1e 0xee44638833021a 0x28bc27041ad8746 0x167c2d084390466) (w 0x6fe66581be871f 0x136c26384fd11fd 0x44c0df870f1366 0x6b443a890510aa))) (q (q (w 0x6b631d86570a3a 0x4340dfcc4d1065 0xfbe62683ba877f 0x79c1f9c1d10a05) (w 0x21e447f89330b5a 0xfa405f824e882f 0x24cc57285ad13ba 0xdbc38389a107d6)) (q (w 0x196a127c075068e 0x105a1f4c855120a 0x231c6a3893309ba 0x28d40f343eb8746) (w 0x332c387863b1366 0x17ac47e83eb10ea 0x6b42f68893077e 0x22b41f4887911fe)))) (q (q (q (w 0x265c0ac41ad837e 0x18ac5388994837f 0xfae3a18166877f 0x105e31384d309cd) (w 0x1542210c933146d 0x32216c4c10296 0x2aec2ce400d82fa 0x1c344c287910faa)) (q (w 0x1dc152445995e6 0x116e32089b6854b 0x2d222fc5ab0cc9 0x196a0fcc1f9041a) (w 0x2b7c465446589ba 0x3072233c34d07be 0x99c2be446f87c6 0x125e2468656892b))) (q (q (w 0x124e28184930039 0x2d224dc3091959 0xf9420c42038406 0x31b40ac831b0947) (w 0x356c6c1431b983e 0x36e1ef80da894f 0x212400583a71215 0x1d458644a9875a)) (q (w 0x12be1cf88dc8957 0x31e2b580c70ad1 0x20a2131c263158d 0x132e5038833074e) (w 0x22042c0eb0109 0x265c16e4009826a 0x157413e82b481d7 0x102c0fd8ad889d3))))) (q (q (q (q (w 0x4640e485ab0812 0xc9c18b815889e3 0xc9e25e84f8862f 0x7610484bd0039) (w 0x8ec4cb83170599 0xc2a27dc99508de 0x277c253c9a7094e 0x2d228cc7c70f7a)) (q (w 0xd02104c209148a 0x170445d45338a72 0x6760ce8a5e8a7f 0x14122a0c4491aa1) (w 0x17ac011454589ba 0x15261d088868a8f 0x153651a811314b5 0x2114576800b120d))) (q (q (w 0x1f2a2a4c5490a9f 0x5ca2aac4dd091a 0x2bcc6ad8c0d00fa 0x277c4eb8c1f19e2) (w 0x1f61a287db1322 0xfba2b0c3b91145 0x15841db83b1074a 0x229a2b0c8a31056)) (q (w 0xfec31d43238646 0x137424687ec87f7 0x228c0f387c08ae3 0x196c2a18d448aeb) (w 0x57c5bb45778cb2 0x21e4297889d0af3 0x15dc4268575020a 0x15843e8888f1146)))) (q (q (q (w 0x15ec1d5888c8af7 0x21e444e457b9146 0x3d42bd8c4a8aff 0x2c2b040f58ac2) (w 0x16060af89ec8af7 0xe7c44785750ac2 0x224c45183ab111a 0x15fc07a88a50af6)) (q (w 0x22842e080f59146 0x15d655880f48ac3 0x21922bdc4c10039 0xe840a4457f84ae) (w 0xbf406b458590da 0x3d42e385848b1f 0x22322c2c8a713aa 0x14cc3de45998092))) (q (q (w 0x264c1d6888c8a67 0x52431c87c713be 0x15d42c2888f0c5a 0x16642ba83a701ea) (w 0x15d607a8585111e 0x5222ccccb314fd 0x29e22cec3a7075a 0x18fc0b3435186a2)) (q (w 0x1674558459f8c7a 0xfac21f459d81ea 0x2dc54780b48b5b 0xecc44989d7045e) (w 0x1a9c30f86411122 0x7040958cf90ae6 0xc1c25580b107ba 0x85c10e86b71142)))))))) (q (q (q (q (q (q (q (w 0x317c1828167047a 0x22543f58c4519ce 0x223c07a83450c5a 0x20ac08081150b0a) (w 0x269c089884d021a 0x15d41a2832306da 0x26443dd89a10f7a 0x18b431c87c713be)) (q (w 0x1614447859d111a 0x84c44741c181ea 0x1ef444a87eb0b0a 0x21b407a862d0c72) (w 0x22342c2888f0382 0x317c18741c18b3a 0x704453432399ce 0x5600a837c8383))) (q (q (w 0x223a2b9c5351685 0x106a2bac58519e6 0x161444783df07e6 0x15c420981490982) (w 0x45c10b83be87e7 0xec0708997027a 0x1adc67c84d909b6 0x34445ed81590d62)) (q (w 0xcb443640e18016 0x19b208bc88d075a 0xdb410b803d1ab6 0x1fac2c88117051e) (w 0x223c1ef834d112a 0x104c0a480f50b0a 0x3140ac428f93be 0xdb460f841b019a)))) (q (q (q (w 0x45c1ef834d1ab6 0xe2417a828f1142 0x1ef44d089df131a 0x52431c87bb0f8e) (w 0x104c31688950fd6 0xfcc2ba83df069a 0x31607a8585111e 0x31408bc1c11149)) (q (w 0x1614533888e818b 0x31439a89e501ea 0x275c1f3810e818b 0x277c4c883011876) (w 0xa3e1f3838a821f 0x19c46718d27146d 0x183c5da42f59232 0x22740588d4504c6))) (q (q (w 0x171c53188a110da 0x31444885c10b7a 0x35121dfc65901ea 0x330c3f643f388ca) (w 0xfce32c83f30442 0x277c64180871099 0x161444783bf0f8e 0x15c632c85611a8a)) (q (w 0x2ed42978b771139 0x3dc090858b109a 0x48c2bf837d0e5e 0x60c2b8888d06aa) (w 0x26341f985611a8a 0x52432c83bf0f7a 0x45c06288910826 0x7600e85aa818b))))) (q (q (q (q (w 0x45e31f85211685 0x48e33280a50901 0x21340a4c1130ea5 0xd142e288a10aee) (w 0x223c07a859d111a 0xecc41541838b0a 0x22340628893021a 0x60c43687530b3a)) (q (w 0x3d42ce888d068a 0x7044528585111e 0x3d605b8614818b 0x19d20c1c54911b1) (w 0x190c1e583c7037a 0x6f61a3846d0566 0x80a0e0c6b506d5 0x146431c41f383e6))) (q (q (w 0x1864122836c8407 0x916174864f0f16 0xba60ec81e902e5 0xefe41783ad1151) (w 0x22fc433854d1291 0x32e0658752878f 0x232a00ec01d0cc9 0x27c21e5c6551352)) (q (w 0x10241ea43f383c2 0x15360058d4888db 0xcd21f9c53507e5 0xcd64eb83e504ea) (w 0x22b22b0c00b1059 0x2c41fc45718016 0x1b603685fe87f3 0x22aa2bac5b30ae1)))) (q (q (q (w 0xf741fb838b069a 0x1b61da806c8aef 0x2f422bfc9d50ae1 0x16162b888bb076a) (w 0x213c28a86130351 0x8b40c781a50c4e 0x157c2208129004a 0xfe4036853d0b12)) (q (w 0x15c42c283b50162 0x15dc33241299152 0x22a431981350ae2 0x11244b9876f0e36) (w 0x15d42bf88a90252 0x79c27e88b7098e 0x313441641298c76 0x63e46181298252))) (q (q (w 0x19aa116c52d0c99 0x17e465343f98b56 0xf741f3866b045e 0x107c61b8ce7188a) (w 0x269c36f813f0832 0x1f1c3de87c31322 0x22fa220c3290bc6 0x18b42b8c18f0c72)) (q (w 0x230a2bac18f117e 0x15d445787ef0882 0x10143a74441915a 0x123415b4405927a) (w 0xec441942b7880a 0x15d60058828880b 0xf7c23380270795 0x97612e80c4804f)))))) (q (q (q (q (q (w 0x20f22bbc347187d 0x123c033457f8016 0x19e16782d10056 0x1f545358c370655) (w 0xdd438689850e06 0x1c002802d0056 0x35b41954005809e 0x1d44ca8641068e)) (q (w 0x11841368a6a800f 0x460b986f50022 0xd9431f849b04a5 0x1c06b80110057) (w 0x1417682ab186e 0x76402781730dea 0x35a003c419083e 0x10643868af3132a))) (q (q (w 0x107c0ec804f047e 0x1a016cc6d0642 0xdb4003c9850faa 0x1bd400280110f56) (w 0xb40b981590e06 0x31b420c82ab047e 0x13c190841f03b2 0x8fc3818066800b)) (q (w 0xdb42968a9a8023 0xbec00887d70e1a 0x31b420c82ab047e 0x2652008c32117ce) (w 0xb40028703000e 0x31b411f83210022 0xa8402980d6800b 0x272c11f800516da)))) (q (q (q (w 0x31b420c86f313be 0xc844c8841f03b2 0x4661b802a800f 0xae4a6856d12bd) (w 0x1082016c00b1081 0x240c1d5818f0f72 0x31344a288410016 0xa4c4ad81ed10f2)) (q (w 0x4d40868d2080cf 0x19e2e180668657 0xe2c38c86fd16a1 0x18cc1fb88f1069a) (w 0x164467a8665026a 0x9c4058853d0892 0x5621b2c27700ce 0x1dbc4cb88ef01ea))) (q (q (w 0x34845a8810b01f6 0x14c09a83650702 0x112414c827304ea 0x241c49080b10a7a) (w 0x164413b8cf50c66 0x48a07dc27100ce 0x181464f410b8982 0x14b462b84e50ed2)) (q (w 0x103426c4123898e 0x19343ea868915f6 0x155c388863d0bae 0x131c490812302e6) (w 0x18645ec41238a5a 0x269c3c1864d0ad6 0x1da43b386050e36 0x15645a884e50ede))))) (q (q (q (q (w 0x14b426386330272 0xd9407a812286cb 0x14f4224827500a6 0x42c2c88cf50c66) (w 0x11f448380fb108a 0x2c43e5806112ca 0x3d6033827704e2 0x133401d89970b3d)) (q (w 0x269c65984d90c9a 0x1e7c3d08767131a 0x201a091c4c70c16 0x1f54305864d0c7a) (w 0x136c65986890f42 0x7246a643758a5a 0x22fc578886708ee 0xe061fb8cc5153a))) (q (q (w 0x277c4ca83a9117d 0x23c4320864d0fb6 0x17dc1ba80f70702 0x142c23a89210baa) (w 0xdd629684c70c92 0x23c4206cbfd1329 0x14b424a8381117e 0x178c16b8af28703)) (q (w 0x11865f08d0285af 0xe0407b8a8d09b5 0x118445f82d7018a 0x131c296836506ea) (w 0x150c1e343758162 0xea445f83450cb6 0x42c07a837512ca 0x138c07d884503ea)))) (q (q (q (w 0x9d4029890719ea 0x11242c882970526 0x156c2af85f90a7a 0x9dc13880670162) (w 0x189c1fb815481eb 0x5c32d85150cca 0x18ec05884510b4a 0x2c429e8a150756)) (q (w 0xcac2b6894a802f 0xa6413b8271108e 0x8c21940fb80ea 0x5c085c0250036) (w 0xeac0c780fb00c2 0x11241bf828d076e 0x9dc13880b10a7a 0x4d40838d20802f))) (q (q (w 0x21c68288ff10aa 0x6b447e856d080a 0xdfc00b890900c2 0x2c429e84490532) (w 0x17da00bc27704e2 0x21e2ff859504ce 0x192404384510c75 0x14241958832810f)) (q (w 0x11d4043818f0c76 0x314441940878892 0x63c31d850903ce 0x31e425c817281f7) (w 0x14b41b28d210246 0x101409a863b03ce 0x11f42c185d501f6 0x341447f808711fa))))))) (q (q (q (q (q (q (w 0x14c1bf88f70ada 0xa6414b827304ea 0x156c2fc853d0892 0x5c13b82710162) (w 0x31429682d6810f 0x2a9c4ca40fb8526 0x189c30780c30c82 0x9a4219827909a6)) (q (w 0x79c14980fb04aa 0x17542ff83ab031e 0x14f431d84510b2a 0x21c13b82710162) (w 0x5e03380f5002e 0x1cd45a883830831 0x2bcc38389850ece 0x954062408780ea))) (q (q (w 0xdfc14683ee81eb 0xf2a07dc0170826 0x2c423852d13e6 0x48c03084168247) (w 0x95c1bb85d50eea 0x11442ff859504d6 0x5c31d85090016 0x2c429e81ed01f6)) (q (w 0x3ee13b806704e2 0xf2c32a83831649 0x125406241238a5a 0x1ec56888f082ab) (w 0xb541ef81d110ce 0x1c1420c841f0556 0x2c7406242559322 0x22fc1358be884e7)))) (q (q (q (w 0x1454433862700b6 0x1382135c51d0a86 0x1bfc16a80370066 0x12e420f827b0e66) (w 0x182c2b18567026e 0x1dbc3d48c5716a2 0x17b406282550eca 0x1f2c13586570baa)) (q (w 0x24842fc829300c2 0x156c27584c70c66 0x11242c88cf5052e 0x19c07d80b10a7a) (w 0xce00b827104ee 0x17542f18155117d 0x11241498123010e 0x33d414b853d0c66))) (q (q (w 0x2c400b80fb0b22 0xde13b806704e2 0x315c305856309b1 0x9543b2876f0f52) (w 0x17542f68439018a 0xcc3e5857d0b4a 0x131c01b896500c2 0x14f422482970526)) (q (w 0x5c058855b0bf2 0x3ec13b8cf50c66 0xce13880670b22 0x82401bc4c10a05) (w 0x1f2c26e800b108a 0x180c433408780c2 0x232c27b88f10e66 0x13044f98503003a))))) (q (q (q (q (w 0x124a00ec00b108a 0x1f2a091c4c10412 0x21141048123003a 0xcc04389650016) (w 0x9c4058855b0abe 0x3ec00b806704ee 0x762f18c00802f 0x131c09a87c915c9)) (q (w 0x19e00b89668067 0x19c00b8c4d1091 0x5c144890a810f 0x2c6207dc08702a6) (w 0x5c04380671266 0xa4c0868a3703da 0x63a00bc08700ce 0x19c07d80170756))) (q (q (w 0x13dc15b40178b8e 0x21e26e87e480cf 0x22a4005815b1059 0x15c4314862d069e) (w 0x16b207dc18f117e 0xd0431e84870076 0x31145a1865516b2 0x29ec32d4123934e)) (q (w 0xe8c087882e82b7 0x1f6c19688291a92 0x20d42ee865513e2 0x2de42d442558fbe) (w 0x23c430b8267198a 0x30e451f89cd031e 0x175454d898d0c6e 0xe1c06285350caa)))) (q (q (q (w 0x78420f8733134e 0x77a135c833065a 0x26141f387330faa 0x320c59a83e5197e) (w 0xe8c2a6882f0226 0x14d40f087df106a 0x9d4135882884eb 0x2834062426b9066)) (q (w 0x2ad45aa884084eb 0x20f431486370b82 0x99c06242778c56 0x1374246894684cf) (w 0xa4e1308a4684f3 0x212213cc2790cb5 0xe5455a429793aa 0xc7c0ac42998c6e))) (q (q (w 0xc7e678846f059a 0x3344208a7b1419 0x13ec4ca80c5063e 0x40408a899113be) (w 0x28b43a987c7104e 0x9dc3ef88350c72 0xa64416834704f2 0x20b4516827884ef)) (q (w 0x6c441342998532 0x9dc41888490532 0x6c64248b671412 0x211213bca150189) (w 0x209a14cc1b10746 0x2a0c399436582b6 0xd9425d81130a5e 0x247413c82991052)))))) (q (q (q (q (q (w 0xa5c41981b1108a 0xa5e1ab8cb48363 0x264c12083511835 0xdb214cc34506da) (w 0xa661a28299046e 0x132467c86bd0331 0xd460d8882e8333 0x312172c2e50189)) (q (w 0x14c406242bf857e 0x6721bac04506cb 0x9120dcc1b9038a 0x277c4d381090612) (w 0x1f1c3de823b01f2 0x299c10c81170ea6 0x15ca07cc34500ea 0x150c00641098c82))) (q (q (w 0x45e0f08a90801b 0x31210cc2590189 0x9a406242458672 0x96e12d80c484b3) (w 0x312134c5ed0189 0xb9c06242ef85de 0xc262f780c485cf 0xb1a04ac0950189)) (q (w 0xb2c16242c78596 0x25e1658096858b 0x31219bc3370189 0x24406242c18582) (w 0xb7e16f80c48123 0x31219cc2cb0bed 0xb8406242d985b2 0x22e04580c485c3)))) (q (q (q (w 0x312046c08d0189 0xb2c0734381965a 0xfe01f80c481cf 0x3121c1c60d0189) (w 0xb2c605433b8676 0xcf6165833c878f 0x3121f7ca9d0189 0x331c0624417991a)) (q (w 0x11de56e80c488c3 0x31223eccc50189 0x61406240d581aa 0x123e67b80c4830b) (w 0x312249cc850189 0x353406244958c02 0x12e650780c48937 0x9ba05ec0bd0189))) (q (q (w 0xfb4062426f8596 0x10602080c487db 0x312142c2850189 0x174406244c98bf6) (w 0x72e0e580c4899b 0x312041c0830189 0x345c062426584ca 0x13ae27880c489cb)) (q (w 0x882278c5f10189 0x352c06242218596 0xb2e23085a0818b 0x20a2016c02d1205) (w 0x1343ba44618b86 0x14c6011801b009b 0x2b1a001c0031211 0x15361ac87610c46))))) (q (q (q (q (w 0x3a22abc0bd06fa 0x241442a810710f2 0xb2074c65b0a3a 0x21d41d885570b86) (w 0xebc10d4557875e 0x155c1d88267005a 0x9560f082548aaf 0x158e1d783b11051)) (q (w 0x15c62ab800b0b86 0x86613382191105 0x9ae423826b104d 0x158e2ab800b0ac5) (w 0x20bc423852d004d 0x158c2ab81ed0016 0x18dc58a88f10732 0x15c4016826704ee))) (q (q (w 0x20ba013c3ab0762 0x158e46385578016 0x15c600583b11081 0x14b400583b104a9) (w 0x15c41d8826a84ab 0x2c013808f04aa 0x209a12ac64903da 0x23c12a800b0762)) (q (w 0xebc2304255804e 0x2c42382771082 0x158a12ac3b104aa 0x10141d8839901d2) (w 0x1014001825503da 0x9c0f6808f04aa 0x9a42d340038756 0x23e0128530804f)))) (q (q (q (w 0x3a64a28c511081 0x21fc41485811111 0x14c6005884684ab 0x26444ef83111329) (w 0x114c0e687db0202 0x45415e45718a5a 0x2bcc27984190836 0xf4c320834707be)) (q (w 0x1f6c4ef89910f9e 0x114c3ea86891232 0x14b44e942bd8a5a 0x15ce1a380750c82) (w 0x422c0c2fb1281 0x4e4147401185da 0x93e086824e8273 0xf5a147c4dd056d))) (q (q (w 0x2540d744838906 0x168c597849a8b0b 0xbcc336449b81aa 0xee441342f3843a) (w 0x16761da88550016 0x16741b385b30775 0x2c42a43bb90d6 0xeec09483ab0b47)) (q (w 0x287a094c86b104e 0x21e421c885f02be 0x2c42a885100da 0x24cc574406d821a) (w 0x21e4228885f0bfe 0xeac0c7810d00da 0x18ec0f6800b10aa 0x2a2c0948851104e))))))))) (q (q (q (q (q (q (q (q (w 0x209a036c59d1096 0x3134036839f0b46 0x1b42de886680db 0xeee2f180ae8253) (w 0x1676434828f0cb5 0xe241c589d701c1 0x26844c8898d0f12 0x1eec3e387bd0f8a)) (q (w 0x386316834d14ce 0x212c07083a110a1 0xf743a784dd0b8e 0x196c661851d0cca) (w 0x1b443388570fc6 0x21ac005882710a6 0x32c1d3884e81c3 0x1b4433884b0766))) (q (q (w 0x275442885c7069a 0xa3a065c06d10ce 0x32c435428f8c92 0x32e42980e110aa) (w 0x219a070c3a71095 0x213c1a2806d0166 0x21541d9885501c2 0x170443340b39096)) (q (w 0x17e41fc45a380da 0x107c0ac8ca7016e 0x25ac19489d707ce 0x8ec2be89970baa) (w 0x356c6c0886b0466 0x168c431849506da 0x209c1d6884f068a 0x1f8c42580b30016)))) (q (q (q (w 0x2644065812910ae 0x1f0c36f87c713be 0x2ce03688671556 0x1d3a1fcc6bb10a9) (w 0x318432d8cc30a2a 0x277c0658b6d109e 0x1b44338aab0f8e 0x9dc09480b10166)) (q (w 0x11344c745a390c6 0x2ddc26d885f0c3a 0xf7416f8b1501ee 0x145428b8b9307b6) (w 0x167428e850d0442 0xd5432d86591986 0x268406586490252 0x2aac3de898d0f76))) (q (q (w 0x164403688670c5a 0x26e42d142df8b46 0x2aac3e389df0166 0xb7c427806d10ce) (w 0x9ee5ed827a8167 0x21440658b3910d5 0xafc18940b38166 0x329c32581228197)) (q (w 0xa0c1178681083e 0xc1c25583e70332 0x45417984ad042e 0x264c57989d70192) (w 0x212c1d08851068a 0x14640a980750252 0x1b7c4c887bb1342 0x88c3cd86e50f86))))) (q (q (q (q (w 0x317c67381670b82 0x1f8c3de89a7188a 0x2aac3e389df1ab6 0x21a4036886710ae) (w 0x1b443385c70166 0x317c10881668193 0x6666ad8c4519ce 0x84603685c710cd)) (q (w 0xcdc240855f0195 0x11410381f510a6 0x1f8c2968375147a 0x2cc434812910ae) (w 0x219c55587bd134e 0xe84428834500da 0x32442a82111096 0x82c28c83648197))) (q (q (w 0x2aac108884b0196 0x215c3f180c910aa 0x2cc434806d10ce 0x214c00583f88167) (w 0x2aac3e389df1362 0x219c0598827021a 0x1822059c86b00da 0x32603c84e9028a)) (q (w 0x7ac04d84ad194d 0x88c0db86db0f36 0x106420f80af0346 0x33046228ce718be) (w 0x382065c5e30652 0x213c03688670b8e 0x844425406d8166 0x209c059884f075a)))) (q (q (q (w 0x1b603688550016 0x27d2059c4990671 0x175417340e186ae 0x5161d589668253) (w 0x60a280011215 0x259c00083b11091 0x51624684e48003 0x600084a91615)) (q (w 0x2020fac20500d9 0x1242040c325047e 0x12bc485420583c2 0x171c421420787ea) (w 0x269c0cc421191ba 0xd1c320801c8333 0x81c108828885bf 0x185c553836e840f))) (q (q (w 0xe8c2a442118c3a 0x237410381f68513 0x2c1cd890a83ef 0x222c46e81f71092) (w 0x48c3de41f7840e 0x81e1bf852d03ca 0x230c0fb80751252 0x2ba173c5c10002)) (q (w 0x562189c0750bba 0x275c17b4375983e 0xdb46ad83f5983e 0x208c13b83b31216) (w 0xb9c4b483451252 0x18e43e389df1322 0x1d40fb85c112be 0xdb2173c0011186)))))) (q (q (q (q (q (w 0x277c4c8834507ea 0xfd603a86390f8e 0x32214ac2e70529 0xa5432d40c989fe) (w 0xfe606a806c852b 0x16f413f8a630055 0x824036890b0696 0x24a441181ff0416)) (q (w 0xa544b482e703ee 0x1474091402b8b22 0x1b43de80f7082e 0x1d3431c87530406) (w 0xd1403a89291046 0x48e00088c303ee 0x23d2173c4450961 0x208c2de80b90246))) (q (q (w 0x25a400088c303ee 0xae0158591052a 0x2c2401583b31215 0xd14395402b9616) (w 0x7dc00088c30173 0x259a015c02b1092 0x2c485802b076a 0x26844ef82988247)) (q (w 0x74a14ac7cf0fb6 0x275c29d81df07ce 0x21220e9c7350faa 0x230c0f3850918a2) (w 0xac4b381f70002 0x17d4226894d0c76 0x222c2df85c312be 0x2122000c02b12ce)))) (q (q (q (w 0xac4b381230772 0x21c32d40018002 0x7fc036402b828a 0x1f1c4c88192810f) (w 0x5162ba88748247 0x5020efc3b10756 0x2f5407b8b1504be 0x21cc1fb81c90bc6)) (q (w 0x1b44c6852d08a6 0x299c3de89a7070e 0x22240ef888710e2 0x1cf402085848283) (w 0x7243098d1f10fa 0xfdc1aa818b195e 0x4c415f82c100ba 0x30426a80308083))) (q (q (w 0x1ef44d3898d020e 0x21c4020806d14ce 0x1060ef88871052 0x175410c833b0c29) (w 0xe4c438862d05c6 0x77c44388730c82 0x190431682e30bba 0x1044398b1b00da)) (q (w 0x21c453387bd134e 0x221c2ba88750726 0x21d41c9814103be 0x10600088890aea) (w 0x241a02ec0751749 0x110446040c196d2 0x7ec22f41319152 0x28444e041418002))))) (q (q (q (q (w 0x7de22f800083cf 0x866041825b05c9 0x212fc6630001 0xf3404442998cca) (w 0x50400086650b56 0x12d400d4089823e 0x62c033401b89ee 0x1d846ad83f480cf)) (q (w 0x18e43e389df0766 0x1d8c23d842700ea 0xd8c1aa875f06b6 0x1d220a0c3610112) (w 0xa1621882850b82 0x1df403a8313040d 0xd6c3b18623050a 0x22421383550ebe))) (q (q (w 0x5060a0836306c2 0xd8c0a085c70e79 0x1d220a0c3610112 0x10c41198243004e) (w 0x504626876c804f 0x506044836106c6 0x62c3be82b70cb5 0x5041fd420788f2)) (q (w 0xc3c11e801e850b 0x2bcc6738c5f0466 0x1ef408a89df134e 0x188c31c87530f8e) (w 0x11ec21384310686 0x1d7c1ad876300ea 0xd8c142876d06aa 0xd8410383610112)))) (q (q (q (w 0x7e0a0808906c6 0x22b447b87fb0405 0x63c45f4089869e 0x1c2c084188283) (w 0x21743ed87330e0a 0x178c194852d0caa 0x2ec5124007847e 0x81e0db82db194e)) (q (w 0x79c20f86191829 0xa164bd84a683cf 0x12b42de81ed1089 0x1e6c0f5809b194e) (w 0x68c111852d0db6 0x19546738c45143a 0x6dc3d085e318be 0xa143998419083e))) (q (q (w 0x88e19487df106a 0x338415bc3a3105d 0x12b44d88ac30b7a 0xb4c11d85cf0576) (w 0x26c65380bb05aa 0x1ccc20f87a10bc6 0x1bdc3828329050a 0x1f7c6ad878b0f2e)) (q (w 0x1f6c4ef8d81106a 0x1224038409b8446 0xbec10884df05a6 0x7ac0ac85390226) (w 0x6dc3d085e30136 0xa143998419083e 0x1f5434487050652 0x356c3c5875b0db2))))))) (q (q (q (q (q (q (w 0x277c6c088350fbe 0x182a038c2230fb6 0xbec17f8035096e 0x1c41f98cf102b2) (w 0x36046ad878b0d36 0x88c3ed89df0e0a 0x1e8420c841f036e 0x20d43ef82850e66)) (q (w 0x20a442385e30652 0xbec2fc820680e3 0xf746be89410cc6 0x1f6c20c89df0e0a) (w 0x79c14282230e66 0x178c038823f000e 0x20d43ef80010652 0x15fc47f4007908e))) (q (q (w 0x26e005887480e3 0x1db20f3c27d0461 0x7fc275849b0036 0x2484087806d01aa) (w 0x7fc24d401b9036 0x4744c280fc83d7 0x14740f5806d03a6 0x248400d87db0caa)) (q (w 0x164466c83451036 0x241c000829f0c92 0x6cc18087da8037 0x3f61a283df1306) (w 0x1c0c11780bb05a9 0x1fc31f863d090a 0x116438683e707ca 0x35ac19489bf003a)))) (q (q (q (w 0x23c400d824715e6 0x241c66c800b01fa 0x192440d89210b22 0x14c4484401b868a) (w 0x476143855a803b 0x20f5c9f30001 0x19c03641ff8abe 0x81e2a1806c80cf)) (q (w 0x2112108c1130a25 0xd9c0d6422380b2 0x32ac0cb876c835b 0x3bc0b4419797d2) (w 0xfcc4f884c103a2 0x99c15085e300be 0x3be29c832d0466 0x1c144cb823505a9))) (q (q (w 0xb74088818d08fa 0x27c426f88f10fb6 0x175421c8abf0caa 0x1a24077857d0b4a) (w 0x131c0e983350dde 0x5c19680b10a72 0xe144a4863301be 0x248414688850eda)) (q (w 0x2c44ba8be91036 0xea448385c312b6 0x3aa00bc39711b2 0x137c4eb80ff0222) (w 0x3843448991098a 0x19544f881d30fb6 0x16942ea84390a72 0x5c10a8257038e))))) (q (q (q (q (w 0x241c196839711b2 0x170c4ad80b10752 0xfca00bc81b1242 0x1d0c0e783170bb6) (w 0x156423f843f0e7e 0x279c2b785230222 0x1a243c484d909b6 0x7841c387d50fb2)) (q (w 0x1aaa06fc52d098e 0x1b2075c633069a 0x101c00040ef835e 0x65c186828a81ff) (w 0x46c2c582c107de 0xd5458a8265110a 0x44613383ad072e 0x2814088846711e1))) (q (q (w 0xe5c46c83a9120e 0xf6a08dc1550223 0x2c540d288850582 0x259455f88f106aa) (w 0x46c2ea8269082a 0x236408880b1065a 0xea44838a05072e 0x170c502411184ce)) (q (w 0x2362088c11112b6 0x280a08dc907157e 0x1aec000418d946a 0x71e0828cca832f) (w 0x2e2211ac3b112b5 0x317c674809d0076 0x27629689a716b2 0x260c175852102a1)))) (q (q (q (w 0x1f3c20d84190ca2 0x244a0a8c6410e62 0x198400041db83b6 0x9a615f846c84cb) (w 0x8bc34c82b30069 0x7646368b6305d2 0x325418b4035883e 0xa1e1d08d58845f)) (q (w 0x26345dd85dd0139 0x18e43de8341015e 0x1abc07d409d8a5a 0x34f204ec09d00ea) (w 0x4134861f0b76 0x2c416801f023e 0x2742dd88c08517 0xf5407386688577))) (q (q (w 0xaec0d781fb0b56 0x2304145801f0032 0x2c416811f013a 0x24c45a40198002) (w 0x230408f800d0032 0x2c416801f013a 0x27425988c0801b 0x68448a4019858a)) (q (w 0x14fc00c83db02fa 0x27446080b5011a 0x66005882d003e 0xf540e482c30ebd) (w 0x7c05680010b56 0x2049c00b105a 0x5d41eb80e78b56 0x7c04980190156)))))) (q (q (q (q (q (w 0x36006800b105a 0x6605a85ab0949 0x2b40738caf1169 0x293c005882d003e) (w 0x187c56888b48127 0x3429f8a4f0126 0x274460800b105a 0x1b409180fa801b)) (q (w 0x274460800d04ee 0x22c12d82ee801b 0x14fa049c0ab0106 0x176401a400d801a) (w 0xaac28f852b054e 0xca420c83e10312 0x21ba01ac46f19e2 0x2b61d080ab8b8e))) (q (q (w 0x2c416896d1152 0x22ac07d87c71322 0xf8c20e400d801a 0x306426c40e783b2) (w 0x357405540fb9246 0x36006809d1182 0x236a091c3df0711 0x265c10b81230742)) (q (w 0xc4418f88890313 0x2c423881f124a 0x26541a387bb1342 0xf46ad899108de) (w 0x1f1c4ef87bd131a 0x21f20d0c0750c72 0x343444141af949e 0x8ec11e82370742)))) (q (q (q (w 0x277c4ca8a2d00da 0x6c403a86390f8e 0x171c43b428b8016 0xe846ac831f132e) (w 0x264400581b10516 0x1ef44c6803d1ab6 0x1d431c87c713be 0x23242b280da854f)) (q (w 0x154c46a40db9776 0x265c06682170246 0x2af418f80db09f6 0x356c01e81a1054e) (w 0x28b40368347132a 0x277c4c887bb1342 0x18e43de898d0f8e 0x123c6ba40db80ea))) (q (q (w 0x23544628273149e 0x9cc24a81ae8343 0x32bc4c087e4835f 0x1ee400f80190c3e) (w 0x19ac2af81af11da 0x28b403680f70b7a 0x8f411d836f01b6 0x85c1c483dd046e)) (q (w 0xd243e389df06da 0x1d431c87bb1342 0xdb411d823d0342 0x1f1c4ef8a2d00da) (w 0xd2406d80750c72 0x1d2408f83808343 0x23b401684eb0032 0x9d4476802d003e))))) (q (q (q (q (w 0xd1455e83f4854f 0x179421f42bb80ea 0x1dec3a2860b01f6 0x35c33b867f05fe) (w 0x15945dd82bb0fe6 0x356c67881c50ace 0x25ac6088d810652 0x26443dd89a10b82)) (q (w 0x1ef44c687c713be 0x1d431c87c30dbe 0x13c404983bc81f7 0x1d8c13484930032) (w 0x158c054801f09d6 0xa9a049c06d118a 0xb406a801f04d2 0x1f92054c27511da))) (q (q (w 0x150c2e385bd035e 0x104c2e080a90a96 0x6be0008a2d00da 0x6613483810031) (w 0x36c0d080fb035d 0x3ee0068001013a 0x14740d0c5c10151 0x28b403680010826)) (q (w 0x2a459c87d2835f 0x27406d84130b82 0x28b4036800101f6 0x89c16242a7801a) (w 0x21cc44187a70afa 0x171c2de85d50742 0xbfc2b382f10c16 0xca467881c501ae)))) (q (q (q (w 0xa9c2e0896b1822 0x1b7c3e38991050e 0x36c03a86390f86 0x3ec0d8837f013a) (w 0x3ee005800d0002 0x2bcc17b822f0945 0xf3c10c83bc838b 0x101c30f8091034e)) (q (w 0x9a4277877d0816 0x18dc06a84eb0cca 0x45188219803e 0x36c07d884711e6) (w 0x1b404e800b0826 0x18e43e38991145a 0x222206dc00d00ea 0xfd446d85c70742))) (q (q (w 0x18e43e389df1ab6 0x207c005884700ea 0x86400040fb924a 0x356c01e8188844f) (w 0x23cc1a38995063e 0x2684516806d044e 0x1f1c4ef89910f76 0x1d431c87bd131a)) (q (w 0x249440f800b108e 0x274006841301f6 0xcfc10c88f28313 0x407d81891112) (w 0x1f1c516806d0826 0x211c00680750c72 0x274492881f0016 0x62660f81c481f7)))))))) (q (q (q (q (q (q (w 0x7a417482fb175d 0x1a6c18b89bb0832 0xdb41a487ab0ce2 0xf1c3d341c580ea) (w 0x21fc439814b06be 0x1ad409d8aa30742 0x71411d823f0ce2 0x1eec3b38a2d09f6)) (q (w 0x6c41bf87051322 0x356c6c0800b0002 0x1d431c87c713be 0xbec49582ce8277) (w 0x8fc63680d703a2 0x1f7456783211396 0x3dc28e83a110ee 0x1b409d8b731776))) (q (q (w 0x1c144ef8991145a 0x18e43de898d0f8e 0x2c0d8837f00ea 0xe845db87e68277) (w 0x3042027c04f00a6 0x13c09d814b83b2 0x1d431c87c70de6 0x612027c00b0362)) (q (w 0x21cc06a84eb1916 0x6c2054c0a90486 0x9a06ac00b0742 0x8c223887d086e) (w 0x13c2a1854b0b76 0x3ec06a8a2d00da 0x246a013c00d01b6 0xc7c4cb88770486)))) (q (q (q (w 0xa2c1438d5b007a 0x35401382750152 0x1f1c4ef89910826 0x1d431c87bd131a) (w 0x13c00580010362 0x34516806d01b6 0x104c0d0402781f6 0x43e389df132a)) (q (w 0x1b403a8639009e 0x171c43e404f945a 0x152c2a183a10153 0x2c0d88027009e) (w 0x3ec06d8a2d00da 0x52c0e24027801a 0x356c57988c90fe6 0x277c4c88a2d1b02))) (q (q (w 0x1d431c87c70e0a 0x6600f8018809f 0x26540278af30125 0x1f1c4ef8a2d0826) (w 0x3ec00080750c72 0x13e0138637001a 0xf7c35b813d0f29 0x307c00c88e1063e)) (q (w 0x232418e80f70a3a 0x3c41a8b731776 0x1b4005842b0ffe 0x26443dd89a1145a) (w 0x18e43de898d0f8e 0x2352007c00100ea 0x265c06682170246 0x356c01e8abd063e))))) (q (q (q (q (w 0x26443dd89a1068e 0x1ef44c687c713be 0x6bc00cc0750c72 0x13c007851d04ea) (w 0x3406d80fb004e 0xba41f2806a81ab 0x26344c8821705ea 0x18e43e389df0f7a)) (q (w 0x11fc21f406b80ea 0x1adc066836b1246 0xf9417481590e22 0x2af401e806b060e) (w 0x1eec4d0800b068a 0x15a406387c713be 0x7643de898d1232 0x18e43e287890ad6))) (q (q (w 0x293c623406b80ea 0x62063c8d504e6 0x24c1e280c70b22 0x104c00780d500d6) (w 0x406d8a2d00da 0x9c31b800d01f6 0x2af427d400f809e 0x1fca00cc075068e)) (q (w 0x14602880530956 0x293c4b583dd119d 0x158c46a88c5003e 0x1b420980190312) (w 0x91c6c08991145a 0x1443e389df1ab6 0x1d431c87bb1342 0x25b417686468033)))) (q (q (q (w 0xda45a38c1113ae 0x11a42358b731192 0x13c00780510032 0x26444c680fb004e) (w 0x1eec3e387bd1342 0x27400680750c72 0x356c64a836c801b 0x1794136400f9b02)) (q (w 0x25aa00cc2d1059e 0x56c003401f83d6 0x320c0368c4d0016 0x50400f873312f6) (w 0x2754000401f801a 0x13e1348000804f 0x344224053816a 0x97a035c00b04f2))) (q (q (w 0x7cc03640938bf2 0x31e39984ba813b 0x9da06ac9d706e9 0x9e40d8882f003e) (w 0x7e0058367189a 0x33a462f828304a5 0x12a06dcc1f188a 0x13643ba84390122)) (q (w 0x12ac1ee8cf90392 0x85c15e8831060e 0x32a41258829042a 0x2bcc07b81150466) (w 0x9ac2c88d5b1326 0x1b9435b852d000e 0x275c60f8cf102b2 0x1f5434487cf1342)))))) (q (q (q (q (w 0x104c00f884701b6 0x277c00587df106a 0x20d43ef80db0fb6 0x12e005801f108e) (w 0x17541f6843916b1 0x269c10986551052 0x20d43ef804b0e66 0x7c423852d000e)) (q (w 0x25ec0cc404b8016 0xe8c2ba845501f7 0x20d43ef804b0ac6 0x7c42384130002) (w 0xa5200fc1ed0016 0x9742d2404b80ea 0x7e626801e8277 0x2614342842903a5))) (q (q (w 0x4f629c81131906 0x48e0918ac302c1 0xe2c28785e10299 0x19042068a951306) (w 0x26841a2807507be 0x26143ea870707a6 0x4416d414b95e6 0xb5403f83e70176)) (q (w 0xd14005832912d6 0x275c3ea870d0e06 0x4657989850e6a 0x48c1c580e31529) (w 0xd1403a89a107a6 0xe2a03fc64107be 0x2f5c0da87210e2e 0x1fc39881510836)))) (q (q (q (w 0x2c03a83df0c82 0xa14399407f868a 0xc08840bb92d6 0x446058897481c7) (w 0x21c200ac6250029 0x3d41654123877e 0x4e6319813882a3 0xcaa0adc3470a51)) (q (w 0x18cc019416180ea 0x61621785868067 0x93a0c4c4fd0631 0x10bc17941998016) (w 0x6be23782cc8343 0x20dac46b0379 0xfdc00041bd87fa 0x7262078000838b))) (w 0x20e8c3ff0001 0x1d38802 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,254),(1,16711589932),(2,792319407653467446512659537929),(3,9297843596030659371032),(4,544987237797257241),(5,532505),(6,98964167467073),(7,119997251088368066493784070),(8,20771378097804237154147269260521734150),(9,14942159955973048942596),(10,1031440325292490898),(11,614072969024152880806208282653),(12,408346816606203134717848882137094495977476),(13,614076292537116624464803979317),(14,138551351246972),(15,136904566120501),(17,14631403667),(18,14631403683),(19,1581239),(20,124255954845767),(21,1139536056761974828),(22,125357211713636),(24,36573695829053720991342617),(25,3210048754887929774105),(26,53175204794466207999212264189394755590),(27,120957017727072),(30,1531393206217252869),(31,53198639584163748913782828),(32,9297974257051346149416),(34,37783396272289715241459718),(36,66524144902164),(37,7727811004627348921133997612007430),(38,729666712316706881),(39,102816284008492),(40,170436516552711),(41,842270997457535020),(42,188030850613255),(43,95668116070537),(44,10330613559580208341014),(45,414376249386246173),(46,100067638714487),(48,139103590522982),(51,121504357154844),(52,1188972292932182020),(53,1139547057247420481),(54,1277980),(56,117660630319190),(57,62870636635070971071570060),(58,974901),(62,943340838891370662472672780294),(63,1393932698822381789674710373147069850455162884),(64,11068393250537116868637),(65,97318121750572),(66,104466155217043),(67,88520954478620),(68,64684615709823625838723117),(69,79724056453164),(70,86321394720812),(71,119860458881089),(72,86321126219820),(73,1556591),(74,112710479093804),(75,918813498284212269),(76,16040583271),(77,105564390883353),(78,95668316930076),(79,208915598516269),(80,37782474029666570345046041),(81,118211594469472),(82,118760208998496),(83,544983388030222384),(84,119860459012217),(85,98967321780276),(86,824257698123948084),(87,563016481794523233),(88,15369789542),(89,138554371514413),(90,11678236816),(92,66524144902169),(93,37781367125942955567063046),(94,99516742271020),(96,136352328122432),(97,16711630906),(98,8744788135111842758700),(99,1873550775662485533),(100,968366838885941350),(101,517290348698313165346608335559787607719960),(102,119989614136321549866778630),(105,309521583406354028272185147398),(106,119695462494940364082905094),(107,19042721724462630468452358),(108,120960775757920),(109,940931148534581083136799989766),(111,2535548817783977035445281738694662),(112,125908175724707),(113,99516070953004),(114,562193327265861663952377045139369488449555),(115,11806353092076055691295),(116,68916667609099536098058293),(117,127243943961394303509946423),(119,990879888884989980),(120,119997251088369166206705670),(121,14363025563),(122,125905155678252),(124,2535600811264852208619538729869318),(125,15385147543714628182022),(126,170159130087173402502007377056232668069894),(127,12819325111),(129,10330361346456203501573),(132,4612231018859995815965),(133,14631403719),(135,1072086601833347569394869575686),(136,125906229174374),(139,4464548950739385712669),(141,614076294640067977311995519024),(142,1071980968410472550),(145,819684822485368856),(148,792727003912314924),(150,109413689352324),(152,9298023804345707298861),(153,9335119975916029411356),(156,11437373174605322534943),(157,1031448572636504108),(158,4611978782643293757446),(159,1441187618577834029),(160,12080578612),(161,208915598368813),(162,105564391800872),(164,66524010659869),(165,309504959495711182306547105820),(166,427414925790639929054189556803002207272983),(167,819742003801809042),(168,1031448574112849964),(170,1062975418288357420),(171,102266795630643),(172,1783450743219552262),(173,563005482718371881),(175,1535775305380569113),(176,3210048751039504654344),(178,6494015113553259995285),(179,1783483732595408962),(182,125357210992681),(183,1387164214258737197),(184,186927177818165),(185,1765436344710070278),(191,74960300628061137415471224),(193,136347495350312),(194,262474119626695481120495026180),(195,10478187500625012670484),(196,136903627784294),(198,102766701243288189990772765),(199,16711581748),(201,1441205211434950685),(202,841863911329520697180749733913),(203,1581243),(204,26296313540146000719716358),(205,106115691405456),(206,32040076422541273087885342),(207,995364245246312501),(208,2008181402939800806741027747577860),(209,1806001730732261442),(210,124259512238235),(214,9335174023511215177781),(215,119695462494940364351602694),(216,139100503080984),(217,170159129985684600992166132798790010339334),(218,52174369198478483303354660162113683460),(220,3568263527441137181737739875197353055163187206),(222,12953575607),(223,163421989087109479419942584324),(224,7951472123122296508295468504252434),(225,1576312652513886231),(226,12953575611),(227,11363433064927097757721),(228,12819292319),(229,1062975417483051052),(230,563000534916046868),(231,1751958535203815490),(232,12953575599),(233,12953575583),(234,102262970998904),(235,125908175700070),(237,1540348728224276502),(239,136901345738792),(241,544971292731088928),(242,206720401309817),(243,68310876614821645363994726),(245,63),(246,2039904),(250,106113677393948),(251,1532048),(252,106114550341728),(255,16040452198),(257,37783396506484042891632646),(258,29318849441099861742297108),(259,139103053766684),(260,95668317397088),(261,106113677860960),(262,106113677795424),(263,1445724207983632413),(264,229256563433501),(265,126035128678111334384345094),(269,105564391383104),(271,136350717116517),(272,130307430506541),(273,693321381008979744645200453654),(274,8338820134109770457190),(276,125357211844672),(277,100067035119783),(278,1711436586065690721),(282,1026920231111426148),(284,136352327270441),(290,97318121644076),(294,124826203092707527279206455),(297,53171270007002193249724695823788670982),(298,623986463529971650449780416552),(300,125905155432492),(301,92919806599212),(302,125905424130092),(303,1949886),(305,125909249368197),(306,238),(307,125906229436460),(311,1026913085091373101),(315,16980418604),(316,139098422247448),(317,479133691380275356906772583492195738320900),(318,92919941062758),(319,96218610196582),(320,100616656707686),(322,15385147543714628214790),(324,100616656322600),(327,139103052759068),(328,10847144907794593128457),(329,1031448573240582313),(331,125906229420180),(332,190),(333,16980410413),(334,10330613578273650876441),(335,136349643374657),(337,51511966255614090670908775577913057330),(338,792726454291169425),(341,1441205211434975261),(346,124259243704422),(347,1121489226148790296),(348,66524413337620),(351,102816082649132),(354,95668988559405),(355,102266259726381),(363,4612100379833232891940),(364,97318255829036),(365,237698391407338813264566026246),(367,562982392571469860),(368,130303604662316),(369,4612235524110300315745),(370,792727003912568876),(371,8449577152597860589670),(374,15089873537195483340806),(375,1062946280089681964),(378,7971828866552503143702025703014406),(380,3173083200348500451344),(385,563016481794433083),(386,262470491963644302907209203716),(387,1396149973036736550),(388,130307497500716),(389,1783634368037142573),(391,63144577091458477837188633433221414916),(397,119695462494940364083109894),(398,66526762426438),(401,940927521756982620511921029124),(403,990910676015915104),(407,186931809394770),(409,933444573017611153173440290822),(411,106114751733804),(412,138554371571757),(414,105564995911725),(416,229256563752980),(421,113945870481970540329541638),(424,139098421903384),(425,1387210952025743396),(430,1116993324915392632),(434,58336906516547439484641324),(437,6288235307460345269194200354848786),(449,106114751643692),(450,8449577159745693040742),(455,8707894651356564594708),(477,563016481794433069),(483,11476983853),(484,4612172441275964211226),(485,4612172457769041379369),(488,125908914118820),(489,3383611),(500,139101106339868),(501,1463728159052103746),(503,104466155331628),(504,136903762042976),(505,4612172460517820334109),(508,102815276302364),(509,16711360608),(513,3062402729309374701572),(514,1121501872478748696),(518,563000534916046884),(520,3578907060873059311624),(522,9150652539580336504876),(528,29319661106850701928243220),(534,968374535467090016),(536,108312768168068),(537,109412279795844),(538,116009349562500),(542,454914143456477189),(543,1459221259950268420),(549,21878325319),(550,14430036070),(551,139104864895004),(553,208915598680123),(556,37782916814578032423903268),(557,4612172457768638652436),(560,92369178107928),(562,16980336736),(568,117659019452502),(569,112710814679172),(571,1031423832416747564),(572,120407396073604),(574,1031427131152957484),(577,767579348206737263809467400214),(581,14027432032),(586,1139536611148349484),(587,139104060285024),(592,563016481794433044),(597,1396146124611698710),(600,968381683366830182),(602,121509793472608),(604,9335169524311379607596),(605,1441205211434917917),(606,14026940512),(607,114912723607648),(608,14563876960),(609,14564384864),(612,1139536611953655852),(613,99510097608728),(614,1031432078149599276),(619,119311441272928),(622,139103053766752),(627,14631403698),(628,118208842719334),(633,563000534647611412),(635,121510732996704),(636,990910679237263456),(640,136354744041592),(641,120960775880800),(642,120960239009888),(643,1135028616763637857),(646,995415378107793505),(648,99517815881786),(652,13909408017817864085510),(659,1139547061005254684),(665,207266330681364),(670,124258102853734),(672,1540340484102078551),(674,1139531116207931488),(675,1139541013222342803),(676,136351723749416),(678,69218087537911774571675712),(679,136351724011640),(680,118761685434470),(682,1139547059998621792),(683,100065759207478),(686,15235047526),(688,98966247579700),(689,105565331324982),(694,125908511146086),(696,2535541380773754532879218289917958),(697,4612127424522687569973),(699,436896996570603549),(700,3394592752970265468948),(701,10268844128),(702,129757741351014),(703,117657945423937),(705,129757741686886),(708,8338820134109770432614),(710,855784545454309478),(711,19042721724458782177755142),(714,129757741613158),(715,1769969634238832644),(716,4612231018860734283796),(717,130857052069990),(719,1783494180170465346),(728,563016481794523195),(730,8449369985366539518054),(731,125907370295398),(741,118211594076262),(745,2398342472200383283220),(756,130857252995174),(766,108862993883238),(767,125907236061286),(771,1031433178601300070),(772,972866589752885380),(775,120409074065540),(776,97867407704196),(814,16980254925),(819,7010586994713040208025),(822,2028404381750012634529708617285636),(831,15089733908562725355524),(832,15237560108916392214578),(834,1391681010508791828),(836,3449173),(837,3547417),(854,1139530564975902900),(859,3252503),(863,531472586463412231),(866,238718270189019144),(873,3514653),(874,3547421),(879,3481969),(883,3186983),(893,139104864895072),(897,3481901),(904,3219781),(909,3547447),(910,3252551),(917,66524010659865),(929,3252549),(932,1026909785281298532),(934,68727597342749),(937,66524010659860),(943,810737003167514676),(944,864780198695960640),(947,3383639),(950,1116981777828708472),(952,186922480279572),(954,729666712316706840),(958,1134996176338190460),(964,3514721),(967,14021056788619290484756),(968,3481957),(970,1396149973036736534),(978,1026913082406707240),(983,2029380559781438365718),(988,1026904284635504661),(997,136354073247864),(1006,1441187619047579689),(1010,125358956970084),(1020,124258908168355),(1027,262472608100405034160608231430),(1029,972895730300870809),(1084,2040023),(1099,138555176222806),(1114,119860459110452),(1125,175926223028265),(1144,12483231802),(1148,169328347856921),(1150,119860459208768),(1159,1139532214645030940),(1164,186923151171603),(1167,911234489611508778457467584558),(1169,66526628208708),(1171,10330613552982870097937),(1177,11400524734548804837396),(1184,90673421260580225223573545),(1187,119860458881048),(1205,175926223028269),(1206,1441187618846335021),(1208,12618104419006816903193),(1209,12617964804669589348377),(1213,3416373),(1217,208915598770235),(1218,3449141),(1222,3416405),(1224,3547457),(1225,169328482099220),(1226,169328750534692),(1227,14647012050793696116740),(1228,6174449683),(1232,3383607),(1234,124259512311955),(1235,3416445),(1236,3121473),(1240,169328750534676),(1241,3514709),(1248,1387137825644060713),(1252,1531277205123080217),(1253,1387141124380270633),(1255,169880721063956),(1259,175926222970927),(1263,3547445),(1266,3449209),(1278,292170473846215003929512673288),(1279,18740379584583234373206036),(1282,99516070953000),(1285,92919001186356),(1295,186922815750164),(1299,37783433354926297895436300),(1302,66526963474461),(1306,1531277205458821149),(1307,1387138925356941332),(1310,208915598639163),(1312,1878051625705439252),(1314,88521357598816),(1326,369324309858033669),(1329,25233924183),(1331,25233924151),(1335,136350716960808),(1336,20737630326),(1345,229254348840980),(1350,1535757713060167700),(1357,208915598639155),(1362,544986136003772441),(1364,186923487027220),(1366,120411020517574),(1370,136350717378584),(1376,1531268957846544409),(1377,562985691509088301),(1380,3514649),(1383,1441187617906696224),(1385,69218087537911223741988928),(1386,84628386469267435451236372),(1400,563003285574164509),(1401,169328482099236),(1403,169328750534681),(1406,102265856663610),(1408,563017030140878868),(1424,414376249252003860),(1428,208915598770273),(1429,14351864145614343290884),(1441,563017031751745628),(1446,4612231004563391750185),(1448,1540295949585793046),(1451,186925231865924),(1452,229256563753028),(1453,207266331197508),(1454,208915598639149),(1456,169334790332466),(1457,1441187618846269481),(1460,105564391546944),(1463,1026913077574344741),(1464,100066833408054),(1467,186923151450132),(1472,11437661434118532382758),(1473,1135028616763637789),(1479,117659958976631),(1484,11437445230550093045801),(1501,22817767491),(1502,99517815881782),(1518,563017031751745633),(1519,4612235516962065121300),(1520,124259512262803),(1522,186926976614468),(1524,1116992225403764856),(1551,1441205211435032607),(1552,1135009372893569078),(1555,119860459159610),(1559,279253417023709206),(1564,3578961113415846068253),(1566,4612231007312170688537),(1567,436896996167925789),(1570,25502392411),(1571,981896881436541108),(1572,16980484301),(1574,2039961),(1576,436896996302168089),(1579,1540295950055694406),(1583,25502392427),(1584,124258908332213),(1585,68725986730009),(1586,9335169524312118607992),(1589,237708969987889299084955287558),(1590,1441205211434917905),(1601,169328482099229),(1619,1657385143259897873),(1621,9150616484391481917560),(1627,1603406818917769252),(1633,2072781),(1636,138553767297148),(1637,1387137825308483604),(1643,1139547059998621724),(1645,136354743484457),(1647,125355600846948),(1648,1116976278525091861),(1649,118789505977467743968075782),(1651,25502392397),(1654,391847256133115929),(1656,175928370536465),(1658,9150332724075624693846),(1665,9150648035978226319480),(1666,963875885588340800),(1704,1540314093608165446),(1708,11275280391),(1709,20669964307),(1716,176475307679780),(1727,896315288739037236),(1728,169328347815941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f4c40b0001 0x5e403640018812 0x5ee0bd806c82f3 0x1b20bac17500d9) (w 0x5f4036417782ee 0x25604a806c82fb 0x1b2090c12100d9 0x7f403641198232)) (q (w 0x7ee0fd806c83e7 0x1b20fec20100d9 0x47c0364125824a 0x246048806c823f) (w 0x1b2046c08d00d9 0x7bc03641f183e2 0x80627b806c83df 0x1b210cc4b500d9))) (q (q (w 0x6ac03641a98352 0x1b60d3806c8357 0x1432093c18b024d 0x25c447f418b8316) (w 0xa620d3c449089a 0x153204cc2650132 0x120a113c37d052e 0x8b446f861902f2)) (q (w 0x2422116c5e308a6 0xd64001822d07d2 0x231c47f81351a0a 0x1c6c4d3829d080a) (w 0x25cc3b787690d16 0x2641c288ff098e 0x7b40108405118e 0x9bc05882250892)))) (q (q (q (w 0xebc1cc80990006 0xebc5698228845b 0x8a2116c377045a 0x89e11683af044e) (w 0x8409383e90671 0xec431d84510b12 0x11c24c80b10006 0x89c04c857d0bfe)) (q (w 0xdec1d7887502da 0xa92023c399044e 0x11720b6c0b50106 0x372113c48b0886) (w 0x1de03b84bd011a 0x20cc4638c5111fd 0x22b41dc83a310f2 0x97a114c1ed008e))) (q (q (w 0x86a116c5f907ba 0x3cc1eb421b8452 0x318c0f642298c4e 0x11c45681ad1212) (w 0x3134419821b1206 0x6b626384d8808f 0xf6210dc0470471 0x6aa117c1ab05b2)) (q (w 0x15dc0a04239811a 0x1fe2121c94911e2 0x23c47e424b8aba 0x74c0e880b4849f) (w 0x86e10d887483a3 0x9a61a2839b11b5 0x9ae1b1817907ad 0x1df2136c4d10b95))))) (q (q (q (q (w 0x4d44a5826d04c6 0x9c405884ab0256 0x299c3dd89a104fa 0x9b6423828111b6) (w 0x257413683a71181 0x16f42e388890b82 0xecc484426d803a 0x9b4137c3ad001a)) (q (w 0x2d42136c5c71112 0x236c09a85b70892 0x24243dd839b0ece 0x9ce315800b14c6) (w 0x211a13ac3a70039 0xad44a5826f04e6 0x25742de80b104da 0x9b62e388890b82))) (q (q (w 0x1cfc17e86e70521 0x1c6c21f8a37071a 0x5843b78a5d13be 0x131c09a803316a2) (w 0x287c0148033821a 0x131c086815f0ee2 0x9a446d862b0162 0x230400589090736)) (q (w 0x171c444884704ea 0x257405882b51296 0xa8a014c5bd0b82 0x1d4c3dd80f71342) (w 0x5861a2862d14c6 0x16da134c2e70191 0x21c0b081690a82 0x1eec07b81130ece)))) (q (q (q (w 0x23041a28a630ea6 0x236c316826d0982 0x9a44a580790742 0x25742e388890b7a) (w 0x171c44483ad0b82 0x171c444827504df 0x2b043b8859684e7 0x2fc0348691098e)) (q (w 0x27f451b815d005e 0x1c544c6897b068a 0x4d425587191592 0x9bc0868846817f) (w 0x2fa13ac2731182 0x98c21a40bf8c5a 0x1134276828389a2 0x9d405f894b0986))) (q (q (w 0xa0446d82731182 0x211c014827104fa 0x2c4444826d04de 0x17042de85c712ba) (w 0x11246a881688053 0x97e0ff825e817f 0x1d7a136c3390af9 0x202a137c36306c2)) (q (w 0x5d41eb427389ae 0xa1e1d68cde84eb 0x94a13ac1e904e9 0x2d6c31e8487065a) (w 0x18b42968bdd015e 0x269c62287c71322 0xa1c01640af8f7a 0x104c01682350826)))))) (q (q (q (q (q (w 0x330c11087e4805b 0xb41d589028443 0x94e0fe80b4846b 0x1b2143c02711a9) (w 0x2443a4428b82f2 0x80410c87e48523 0x240c1d38cde852b 0xb611a895b005a)) (q (w 0xa6211ac19711e1 0xedc4ad42a383a2 0x3a2152c8830b8e 0x3a601688bb10f2) (w 0x256a153c39f11a9 0xa9407442b583da 0x256c15382b512b6 0x256a152c8830b8e))) (q (q (w 0x15e2153c2a5076a 0x88401542b5821a 0xecc152402b8cb2 0xad456a80088443) (w 0x1241534009826a 0x210401688bb021a 0x8861438221054b 0x256a143c3a511a9)) (q (w 0x240c0058841189a 0x21c01b42a78442 0xac00682a6806f 0xae1108903005a) (w 0x1cca110c1971205 0x220a153c8cb0426 0x20541ee82a70772 0x2104015895d1236)))) (q (q (q (w 0xa6401688bb0016 0x2c42082870442 0x1542110c95b0442 0x4ac4d083f11732) (w 0x6646178707128a 0xed4420888315ee 0xb445d8815076e 0xa641ee839f11aa)) (q (w 0xf4c0a642bb91da 0x174c0e687070a4a 0x1fc2f081151362 0xd1c153814b0366) (w 0x1cca03fc00b0c82 0x1fa0a5c8cb01f6 0x2054143807f87be 0x2104015895d1236))) (q (q (w 0x240c01688bb0016 0x256c11088ed0576 0x109419b8cde829b 0x337a0d9c903038a) (w 0x257401688bb06ca 0x240c0fa89030056 0x12f40394221829a 0x171c441824500e7)) (q (w 0x7a400080b5011a 0x2c4208087029a 0x246c40a807e83d3 0xb445d802b12ba) (w 0x171c1d08882848b 0x91446a800b1082 0x5340f4824591da 0x3bc0bc829083d3))))) (q (q (q (q (w 0x47c3a442878352 0xa541434085810a 0x91404383ef010a 0x2c420814d03d2) (w 0x5d411740858442 0xedc6318840829b 0x2574042802d1176 0x8cc09441758056)) (q (w 0x2d45528599057e 0x7c442087b90706 0x1d40d981f303fa 0x256c296802d1176) (w 0xac4ae890302ea 0xc0c4764129810a 0xb445d80750252 0x256c042802b12ba))) (q (q (w 0x3c2094c90302ea 0xc6c06d87db13be 0x235444182130e66 0x246c40a83a50772) (w 0x2c420802b12ba 0x141a078c02d1176 0xf5c24f80910c1e 0x3c4042417580da)) (q (w 0x344ad40f18252 0x4a4016808501e2 0x3c61db8902810b 0x2054078804512b5) (w 0xac4ae80851236 0xb445d88d5068a 0x4a62968b5c81e3 0x178c00883b916dd)))) (q (q (q (w 0x2574042891b102a 0x6ce01688bb0056 0x6cc0f4c20312b5 0x21403a891b102a) (w 0x22ec46a802b12ba 0xf52078c0f1005a 0x18e44ad41b3838a 0x23e44bd87bd03da)) (q (w 0x22ec420834500ea 0x3a44ad41fd805a 0x22ec48d884101f2 0xac4ae8815005a) (w 0x235404280f103fa 0x2c42083a501d3 0x1d448d881503d2 0x22ec042802b12ba))) (q (q (w 0x3a40138903005a 0x20540f5814a810b 0x22ec015895d1236 0x3a64418903005a) (w 0x235407483b70549 0x29605282a281e3 0x3c644180f119b5 0x3a6078802701d1)) (q (w 0xb445d88150279 0x3c6042802b12ba 0x3a407883b51205 0xb408988ba81e3) (w 0x3c44ad8049010a 0x3c646a802d1176 0x3a607883a301d1 0xac4ae874d0109))))))) (q (q (q (q (q (q (w 0xb445d80e912b6 0x1c742258c568057 0x18fc31e859f033a 0x26843b386810272) (w 0x1c1c2dc843b0b26 0xd1403a8af308b2 0x329a016c4c70bba 0xcc420f8419045a)) (q (w 0x1b7c09c89d702b2 0x1f6c3eb89a11322 0x356c06683230f9e 0x92411e85dd068a) (w 0x40409b80e4810b 0x317c0d183050d9a 0x1f5409c8c4519ce 0x21438389851342))) (q (q (w 0x131c016823d0492 0x1704015402d868a 0x3960238906810b 0xaa074c1ff0169) (w 0xa3c32d40f18b86 0x4de13c884681f3 0x4e601585c101c9 0x15ec0ff81c90169)) (q (w 0x29a0a5c2650532 0x155419340a783d6 0x13040ff8209016a 0x2c1fd882882b3) (w 0x3c453780f110ea 0x6c46c419d8056 0x50400dc3b912ca 0x23403941e981c6)))) (q (q (q (w 0x9d40278083016a 0x9d4029404f810e 0x1ce2e081e880a7 0xa34041c3b90a91) (w 0xb2039c0730b82 0x17740a080fd027a 0x20d409b88450006 0x1704005882f0fbe)) (q (w 0xa34144402d8afe 0xb6039802d0b82 0x1ce01580730339 0x3641008219128d) (w 0x3f409e88f103ee 0xfc43ef8835105e 0x2c09b85dd108a 0x211400183a30282))) (q (q (w 0x67401685c10016 0xb603981390056 0xac0ce801b1415 0x17040ce828d0106) (w 0xebc422401b8056 0x17040058073905a 0xb4005819d000e 0x6e09c801b0056)) (q (w 0x56452285550a05 0x26426083b904ca 0xac2e0800b04f2 0x6e0ce801b0272) (w 0x1402016c3ad116d 0xac230801b076e 0xc07188448107 0x43435f819881b3))))) (q (q (q (q (w 0x170c43f40fd80ea 0x6c0cb88f101fa 0x29207ec02b0282 0x6c07e80a58986) (w 0x170c0ef40838106 0x20e0158083043e 0x6c078839f10e1 0x20e015821f0106)) (q (w 0x14e4089845b0469 0x50400d80f10f4a 0x20a2041c0831992 0xeac04140fd876e) (w 0x20e04285010036 0x211209bc1f50849 0x74404183b50af6 0x33b40a041598036))) (q (q (w 0xa340c183dd074e 0xed40ac80a51292 0x21414c80830036 0x4de19b81368107) (w 0x5660e284650d59 0x119400184b90cb1 0x6c041829b02b2 0x6c0138299010a)) (q (w 0x50415a88d88037 0x15c06e40839292 0x44c10240dd816a 0x1964099865a82b3) (w 0x20a462688868267 0x21d4005808501e2 0x33406a419981e2 0x60c490881b15e6)))) (q (q (q (w 0x277c6788d5b0772 0xa3459487db1322 0x6c06c81410bba 0x33601581390332) (w 0xadc2ee807d1651 0x33442287df106a 0x6c01580d90282 0xac2e081390332)) (q (w 0x3361dc884680fb 0x21403e89650332 0x2d203ec1390016 0x1db206ac1fb03de) (w 0x6a208cc11f0232 0x113a08fc1ef02ee 0x67603e81990772 0x330c32d8207049d))) (q (q (w 0x172a0cec07d033a 0x17040ce41e9899e 0x12e4177419d8056 0x12c412d8043155a) (w 0x252418a80c9089a 0xee451a8c39031a 0x43c3b280e30282 0xac1dc89211036)) (q (w 0x6c0ce807d0332 0x38c0a083450272 0x15fa021c02b0b72 0x20b41a28c3f10f2) (w 0x10c00580d9108a 0x170409c801b033a 0xee40c140438056 0x2c1a880c9851a)))))) (q (q (q (q (q (w 0x66401580430b82 0x2592021c13900fa 0x14465b8011019a 0x1c1c38689a10f22) (w 0x2c2ef837f02de 0x1f6015824701ca 0x39400580c9000d 0x664021814100fa)) (q (w 0x6641468a0480fb 0x664005807300fa 0x1ce03e836701ca 0x61ed80010589) (w 0x1ce01585c100e5 0x1ce039829b0085 0x60c1a283291871 0x6c0a0828d0772))) (q (q (w 0x1f603980430332 0x3262ab8d690555 0xca406481b1000d 0x504005824700fa) (w 0x1cc021801b0056 0x662021c02b0b82 0xa7a039c043075a 0x10c0cc8073075e)) (q (w 0x1ce21c81ac8087 0x10e09c80850085 0x1e3a03ec1df110d 0x2bcc0c140c999c2) (w 0xe9c03e40cd8282 0xecc1db888681cb 0x4e643c887e821f 0x179c4d987d50191)))) (q (q (q (w 0x3344b2870f130a 0x10c00d83b3076a 0xa6c0158141048e 0x65c16f88f08193) (w 0x91c02180c91112 0x170c14d802b0282 0x94a064c0850056 0x39402140cd83e2)) (q (w 0x32607880850192 0x4cc32d83b519ad 0x22241da89648267 0x4ce07880430266) (w 0xc1c3ca80b704f5 0x4ca0b7c3dd03a2 0x10a099c02b0b82 0x21401585c3021e))) (q (q (w 0x115c32e87ca8307 0x4ac21c844d03d2 0x58c0ae84e100be 0x290438786c11366) (w 0x17e29781dd146e 0x2cac362868f00d1 0x7444ff80b7025e 0x14bc21e81dd07ba)) (q (w 0x17c11e8299068a 0x248440d88450106 0x236429781410226 0xad409c405f876a) (w 0x17c44388711052 0x264013852f0282 0x4cc00d802b0b86 0x17e04281830086))))) (q (q (q (q (w 0x236a034c3b712c9 0x44c44483a10092 0x1a42e288c100d2 0x236c15a889680d3) (w 0x10c4b2839f108e 0x1a4042801b0a5e 0xac099805f1182 0x214072405f8086)) (q (w 0x17e02f80f10086 0x43c41483b51089 0x8d2034c0850086 0xac02f804302b6) (w 0xac2e2814100d2 0x2d84036406980d2 0xf243ed816b13be 0x23c40ab808d1306))) (q (q (w 0x7140de81d10846 0xe7c2a440f187ba 0x17740788298821f 0x324021802b00be) (w 0x21c2064c02b0b82 0x7141eb40f1876a 0x116c1b788f10686 0x277c36a819102d6)) (q (w 0x14d42ee86550fb6 0x3240828c3d03ba 0x17c021801b0056 0x2140a0401b80d2) (w 0x6e02180e50036 0x6a020c3a70081 0x6e01585c3010a 0x3c2015c0fd110d)))) (q (q (q (w 0xe9c4434043821e 0xab415881be80bf 0x5e4048804c80d3 0x1f2a042c1a901de) (w 0x3bc0d4809502fa 0x3960a683828193 0x3c61fc81190191 0x3f632d82070d59)) (q (w 0x6a082c08d0335 0x171c444410f8b22 0x4ce130801a825f 0x6a09cc10f0b91) (w 0xc2400d414d8b42 0x576087843e82b7 0x6a0b1c4450035 0x94400d416b84ae))) (q (q (w 0x6362d2801a8307 0x6a0c8c5b50035 0x11f400d419998ca 0x6760878cf48337) (w 0x6a0d8ccab0035 0x160c00d41bd9a06 0x77e2ff801a837f 0x6a0f7c57d0035)) (q (w 0xe1400d41f18ada 0xc6087803083ef 0x6a0fdc5b70035 0x165400d406180c2) (w 0x2c6058801a83fb 0x6a102c6070035 0xf4400d42138bd2 0x886131801a843f)))))))) (q (q (q (q (q (q (q (w 0x6a0aac1550035 0x43c336422d871e 0x75e0eb801a845f 0x6a00ac0150035) (w 0x31400d423d8a8e 0x446088801a818b 0x6a122c4cd0035 0x54400d40f581ea)) (q (w 0x91e149801a82a3 0x6a0e5c1cb0035 0x9dc00d4249882a 0x94e24a801a84a3) (w 0x6a12bc2670035 0x11dc00d425b8992 0x97612e801a84c3 0x6a12cc2590035))) (q (q (w 0x43c0c240e181c2 0x98e14b801a830b 0x37a00fc01f0035 0x4ec00d40df821e) (w 0x99e136801a8277 0x1fa019c10f0065 0x9a400d407f821e 0x6e141801a821f)) (q (w 0x63a134c09101dd 0xc00fc047003e 0x69417081aa84db 0x312427342758462) (w 0x9e6058858884ef 0x9e2109c27f0425 0x9ee058853d0496 0x7ba13fc2770cbd)))) (q (q (q (w 0xa0e058844d044a 0x10c2143c13303dd 0x5dc0d542898222 0x75a04bc097016a) (w 0x18645c0417786c6 0x175406282e303d2 0x26840f882710396 0x31646086390f76)) (q (w 0x33610880cd06c9 0x2c42cd81ff0052 0x17431c87bd018a 0x269c0948028818b) (w 0x31402e86390f7a 0x1d0c01d815c818b 0xc2c04f8b590682 0x269c46088af0a5a))) (q (q (w 0x248c21c82448077 0x27e46088b70a5a 0x220e5c1ff0425 0x252c1d98847021a) (w 0x1a2c0e5809f019a 0x2631c87bd0f8e 0x17431c803b0f79 0x14b45dd85188077)) (q (w 0xa404fc7bd131a 0x1d9c02a80090076 0x31402e86390f76 0x1ef404f80cc8013) (w 0x1fcc46d88a90c72 0x2602e81cb0012 0xee0f980e5007d 0x7141fc81f704aa))))) (q (q (q (q (w 0x27e209819f10e6 0x85413882f50381 0xd1427181f703e2 0x632062c91900a2) (w 0x9ac3ba80cd84b2 0x20f41fc89230872 0x309a0e0c0b11062 0xe0c0728095023e)) (q (w 0x7040f9803f01de 0x454086816f018a 0x67c04f80d301ee 0x1e243e389df0826) (w 0x1144c689190f8a 0xd143dd89a100a2 0x84429689a7147a 0x26345dd86390f7a))) (q (q (w 0x17429686390f7a 0x6fa01fc0090156 0xfc014409f82b6 0x71401d882e807f) (w 0x28f406988c5021a 0x2d343de89a70422 0x21c4296819f0c72 0x1fcc46488db1152)) (q (w 0x1742098009007e 0x196c10388b48013 0xc614e80308077 0xec01883b31059) (w 0x18e43e3868b00c2 0xc600480ab00ba 0x52401dc19701f9 0x42c0128278807f)))) (q (q (q (w 0x316030865b040e 0x240188345007d 0x22a4516803a8063 0xb8a004c0090062) (w 0xa4018c52d16ae 0x5540c685d50872 0x1ef44c680b104ae 0x171c020403f8c72)) (q (w 0x2cc0c640418752 0x10e42ea80308167 0x22018c18d029a 0x44423c40418082) (w 0x62c5f0851501c2 0xe9c32d8cc3018a 0x2605880090082 0xc63de898d0061))) (q (q (w 0x304022863904ba 0x23dc02e80b11212 0x231c45683450ff6 0x9aa020c009001a) (w 0x9f4183876107ba 0xae40fd88df04e2 0x592069c10d034e 0x6a40c1827d019e)) (q (w 0x5f430786110356 0x6d2067c0b1134a 0xf41a981670476 0x33c46f800f1ab6) (w 0x147c29588fd012e 0xd143fd88f70a3a 0x3e06a8253118e 0x23f43b0817b0351)))))) (q (q (q (q (q (w 0x10e40ef8183121e 0x3c5bb892301ee 0x20cc06a810f11fe 0x88403088c701a6) (w 0x1d9c4ef898d0162 0x1f1c3de89a107a6 0x22b402e81e50f76 0x3410d81cb001a)) (q (w 0x344568041145a 0xc431c400f8012 0x2c42b1801d0c5a 0x2409983ad0063) (w 0x2ef41304041801e 0xfc018862d0242 0x36a018c2570222 0xfe005801d106a))) (q (q (w 0xc60048031001d 0x21cc47988e1015d 0x4114409794ce 0x98c00a84d102f2) (w 0xfc000c1210c4e 0x25b46ac8511012e 0x1f1c4c880b10222 0x3c53387bd134e)) (q (w 0xc402080090182 0x66a018c04116e2 0x42425088df01ee 0xd2c097403f9212) (w 0x26345dd803f1ab2 0x1040078a670f7a 0x18b400480310a5e 0x24241908116807f)))) (q (q (q (w 0x18b401f83bb1112 0xfe01880410012 0x231c438820f0975 0x24018803f11b6) (w 0x17f43b040318082 0x20cc5f08111034e 0xfe05883ad11fa 0x31841be84c517c9)) (q (w 0x25b41d6883106aa 0x26444c6803f0016 0x1eec3e387bd0ece 0x3124129862d14ce) (w 0x4cc0c68439050e 0x54c091403f8162 0xd9c146803f0ac6 0x3c0188b69007f))) (q (q (w 0xcbc0fe40418012 0x545f0823d04fe 0x44428881d7098a 0x25b41e181210162) (w 0x1f1c3de8991131a 0xfc12d804114ce 0x2dc40048031001e 0xc40078009007e)) (q (w 0x75c1ac8288802b 0x263426c84c501c2 0x10e42978a670f7a 0x234201fc13303be) (w 0x248c01f8563021e 0x14bc09981df0872 0x78a020cb69007f 0x2dc412d804103c2))))) (q (q (q (q (w 0x3c0048015007e 0x73411a40098062 0xecc0a08ce1001f 0x141a00ac0090a5a) (w 0x24c3054031843e 0x2400a8964807f 0x56004828d00be 0x1b2020c3f903ed)) (q (w 0x17e0be8175020a 0x96404a828b08e5 0x17c018850701ea 0x318c422405f8192) (w 0x8fc16b40938012 0x240498140812b 0xfe408c805e8127 0x9c4025405f83e6))) (q (q (w 0x572025c4e303e2 0x3ac0d6818508c6 0x1d140258949098e 0x1f54080867f0d12) (w 0x28f40e68241046e 0x17c4788641081a 0x54c29689211036 0xfbc0fb404b92ca)) (q (w 0x7344a488f1038a 0x14b4025811315e2 0x24c44388d90282 0x2540048965002a) (w 0x259429688d90282 0x12e0048015110e 0x49c5ef83f903a9 0xdf45f080f70eda)))) (q (q (q (w 0x2fa42ea82490872 0x2c40888155031a 0x17e004825701c6 0x6cc114822b03e1) (w 0x2ca049c0b1038a 0x2c40fb828302d6 0x21142248972812f 0x3dc1be83a9044a)) (q (w 0x50c3e787671602 0x2c404988f10c82 0x131c0888be911b2 0x259402f80971292) (w 0x5600480150096 0x244046860f00a5 0x324018851700da 0x103410e822e8063))) (q (q (w 0x45401888f10ae6 0x13cc4cc80d501ee 0x9744a484c7187e 0x206c14681cb021e) (w 0x21144b2852d1242 0xc60a083450016 0x248440d81eb054d 0x221c483896511b2)) (q (w 0x23640188009002a 0x240a08015120e 0x5cc3448ce28063 0xb5c67887d50476) (w 0x13cc09f8c1f0252 0x206c14287330a5a 0x259401889210282 0x2446c8015120e))))))) (q (q (q (q (q (q (w 0x605880008063 0x175414180df1291 0x248440d800107e6 0xeb4443832112ca) (w 0x241c00580d9108a 0x240888be9002a 0x26a43ee404b8062 0x23c202fc3df08a6)) (q (w 0xeb4443805f0096 0x2c422803101b2 0x23644b28015120e 0x5dc3b640158012) (w 0x2c411084e90036 0x12e26781d68063 0x8cc21c89cf06e5 0x149a02fc1ef03fa))) (q (q (w 0x196a036c0150012 0x540368199040e 0x131c02d406d8012 0x50446c80311292) (w 0xc6004806d0a5e 0x25241198a8d1469 0x1b4089828303de 0x240a088d90062)) (q (w 0x7dc267824a80b7 0x66461f8949033a 0x54036803100b6 0x2446c8141068a) (w 0x261439a896a8063 0x4c3c9813880b7 0x2bcc6ad8d810476 0xec48383df00b6)))) (q (q (q (w 0x248440d828d04a6 0x23c40a0801511b2 0x9ea009c0090062 0x31201dc44d099e) (w 0x1db2009c0150026 0x7a402584e901da 0x66412180b10442 0x23641a2801500be)) (q (w 0xc400981130a5e 0x92025c0090282 0x12c12181f70076 0x5403080310026) (w 0x4443b640138012 0x66428a8be101c2 0x2405886590cb6 0x742004c0150026))) (q (q (w 0x4e19b813700ee 0x11200ac5b11155 0x55c39588350fbe 0x65c00985e3002a) (w 0x27402e83b30052 0x9ba009c0090396 0xccc455804f0442 0x20b408788b714c6)) (q (w 0x22a43f788c10016 0x5605888ad0262 0x2c4226801b0145 0x248c39f815c8037) (w 0x339c62f851d039e 0x311401e80f7010a 0x2e4419883d0ea6 0x277c4c689a702e2))))) (q (q (q (q (w 0x17431c87c70f7a 0xd1400e81cb013a 0xfe400d80150ac6 0x1cac0038832804b) (w 0x542b18345004a 0xd8c1108608800f 0x1e426083f9009e 0x32c09581da804b)) (q (w 0x26444d386df02d2 0x1ef43e180f70ece 0x18e43a987bb0f8e 0x31ac01f403182a6) (w 0x4fc20f83dd07ce 0xa1439987a10176 0x2741a28030807b 0x1fcc4648202807f))) (q (q (w 0xa402e8089007e 0x130403c810f004a 0x540e580b1000e 0x1f7c03f8830800f) (w 0x743958833106a 0x2652012c1570ac6 0x40412689df0342 0x1f1c2928537022a)) (q (w 0x298c5a187530f76 0x237c47f8641098e 0x1fc474403f8ff6 0x2fa025c80d1226) (w 0x1eec0fd80f70ece 0x12c53181610ea6 0xd4a01fc28d007e 0x14dc34089df0342)))) (q (q (q (w 0x1f1c08a81010a4a 0x298c3a98b430f76 0x1fcc61088d1098e 0xfe0ab828d007e) (w 0xa401f80310111 0x942608079021e 0x4c00a800702ae 0x17400481cb013a)) (q (w 0x4e2b088ac800f 0x85c225831d06d5 0x59c187871d0d6e 0x311462f81b90072) (w 0x2bcc6ad899319ce 0x26444ef89a713ae 0x1eec3e387bd1342 0xfe421a4015868a))) (q (q (w 0x15ec074402589a2 0x22dc6bf859b04e6 0x1c05540318162 0xfe0fa85028073) (w 0xfa025c19f00cd 0x104c1e0804b0982 0xd14022404b8012 0x171c43b87e710e2)) (q (w 0x1c02540458052 0x10443f404b8072 0x1fc00a887314c6 0x21d443b87e710e2) (w 0xa42e3805d0136 0x1c01c804b008a 0x41c29940078012 0x1741d9882d0c72)))))) (q (q (q (q (q (w 0x22dc1a58a62802b 0x544568013021e 0x1fbc45788a9000e 0xa200ac0ab1182) (w 0x1e00a80070e9a 0x2c41ab827d04e9 0x9a200ac2870266 0x2f8400a8479024a)) (q (w 0x63424c824f0402 0x27414380b10266 0x63424c83390396 0xe9c14380b10266) (w 0x133c070801a802b 0x14e44918071049e 0x63424c8439002a 0xe9c14380b10266))) (q (q (w 0x1c1d68009000e 0x10c45f0810a802b 0x95c0c6811104f2 0xe60aa815b0162) (w 0x69410082390545 0x2c401c835702a2 0x24c57e404183ea 0x25c5c785b10a22)) (q (w 0x10608880410bc6 0xe401081270179 0x2e3c31c40218222 0x2d743ea89e5012e) (w 0x10429c8021008b 0x171c04d8ab48043 0x5400380090042 0x48405e80388043)))) (q (q (q (w 0x132c56188728083 0xd640008b710b8e 0x54c13182790866 0x8402081110242) (w 0x2010c007002a 0x248c238400186aa 0x54421c803b0a72 0x540588039031a)) (q (w 0x11400382570042 0x1c00a80210a72 0x13a400d40078052 0x12f42a28c46802b) (w 0x65c14c81d1041a 0x6e004800700c2 0x29a010cc49092d 0x4c01680398652))) (q (q (w 0x320a016c253115a 0x5407c802d14e2 0x231c01c88d0805b 0x94c02e8015005a) (w 0xc940538030805b 0xc643788ad0026 0xc45b881130091 0x86c01b806a8063)) (q (w 0xb41288031051e 0x6e00480070036 0xd5432d84dd04ed 0x2c41ab81e6805b) (w 0x2f8411e40318266 0xb416380310512 0x4cc14381df0396 0x1c00d80b104a6))))) (q (q (q (q (w 0x1194054401b8012 0x24003801b0042 0x6e10c87ca800f 0x1ebc4fe802f02b9) (w 0x14f43a382710e22 0x2b0401984490896 0x131c09a815f0a6e 0x1d405889490106)) (q (w 0x338442288d9068a 0x2405280070282 0x74425f87ca8043 0x141400480070532) (w 0xbe1008502805b 0xbc003801b007d 0x84004820b0982 0xb6004802c8043))) (q (q (w 0x3a017c57b0545 0x50401081130a72 0x692007c00712ca 0x3440d580ef06f2) (w 0x80414c850503a2 0x7d4016402183ea 0x6c05880090042 0x2400780b10042)) (q (w 0xe0c172401b800e 0xb2421982670116 0x252426784f501c2 0x744478814f0142) (w 0x7fc1ee81c503a6 0x2f8413282990362 0x21144b280b108ea 0x1c004800f11b2)))) (q (q (q (w 0x7e40e8825e801f 0x86004802d041a 0x845c1849d037d 0xba007c01b001e) (w 0x7ba007c00f0012 0x178c19c80110466 0x5f428d862500a6 0x206c0a0807f11e2)) (q (w 0x11d44b288d91242 0x21c10084f9097a 0x241c00588450982 0x460048007001e) (w 0x3645f083390379 0x4f4008401b88ea 0x206c058801b0282 0x241c005896511b2))) (q (q (w 0x23c2008c007001e 0x502000c0010236 0xf200dc81b027a 0x86407885e30652) (w 0x50403f88f10f96 0x259446c89211036 0x2c42280870022 0x24003800f120e)) (q (w 0x178c00088448043 0x8406c832912ca 0x1c00789070016 0x1c00887ca8003) (w 0x91c00b88868023 0x236400d88450162 0x3c48380010016 0x1bec008800712ca))))))))) (q (q (q (q (q (q (w 0x9c000c009000e 0x2c40ff811c800f 0x26340f881948013 0x30441987bd0502) (w 0x74000800d0c72 0x3e003801300ea 0x5b2008c2210259 0x97400883910392)) (q (w 0x2d440b885190256 0x1ef43b3898d00aa 0x11240388a630f76 0x2c41408205002a) (w 0x51200ac00900ea 0x3c00a80178b8e 0x1c009801d0002 0x4e00680c0801f))) (q (q (w 0x112c18e81c316a1 0x68c0b3877b0e3a 0x269c62f8c4519ce 0x298c3dd87bd0ece) (w 0x10b42e3887710fe 0x4c01480750742 0x3c1d08007015a 0xe5400b400f8002)) (q (w 0x40078013804e 0x3e000800f072e 0x8a41ea83c703e1 0x56058835b01fe) (w 0x134c21a81910461 0x4408582c703ae 0x86c14082050442 0x1841288009002a)))) (q (q (q (w 0x1c00780010162 0x52a007c00f00d6 0x3c1d0821b001a 0x4a006c0070002) (w 0x360068001072e 0x153a007c1630199 0x2008c001001a 0x941144013873a)) (q (w 0xf740ec857111e2 0x3ec39988cb083e 0x189c490881b065a 0x241c000854906ba) (w 0x504058800f0026 0x8440634017801a 0x15240098907002e 0x259400681410002))) (q (q (w 0x8a200bc011001a 0x2d8c478401b8162 0x152440d801b05b6 0x2a6a00dc001001a) (w 0x137c1b786890faa 0x6c08985390d0a 0x2dc25e845d0872 0x6dc3338057016a)) (q (w 0x1ccc465841f07ba 0x24104832d01f6 0x189c0798013120e 0x206c058800f06ba) (w 0x25940a085491242 0x252426384c102a6 0x40088017085a 0x16340bf4017801a))))) (q (q (q (q (w 0x3400081470cce 0x7642c782a08037 0x10646368acf000a 0x103414287330dda) (w 0x14b400989070642 0x8fc490881b06fe 0x340a080010a92 0x18644c289c0800b)) (q (w 0x1ec1688a270e02 0x12f406b80dd05f6 0xc8411f80b5016e 0x89c3e540218412) (w 0x199c00d818100de 0x2b3c07f81b70042 0x178c39988f10832 0xcf4104828505be))) (q (q (w 0x1c48380090642 0x5c11f80050982 0x248440d837f0022 0x5040008549051a) (w 0x944002c00d12ca 0x342278004800f 0x100c15482f88013 0x272451a82d10376)) (q (w 0x1c0c2ea8223030e 0x18c56486d31366 0x1c3c386822d00ca 0x71c29781dd0822) (w 0x2c44228ce10012 0xc940a0823f06fe 0x1c000800d0a92 0xabc00c40098026)))) (q (q (q (w 0x460808115132e 0x142c1598807123d 0x24842ea81991282 0x1c3436f8703000a) (w 0xbb43ce832101ce 0x1cd45b1881b159e 0x50400389cb130a 0x342a48009120e)) (q (w 0x4401a822d0002 0x33c40d780e716c6 0x1c344c287030e6a 0x2c400a88f11396) (w 0x50411f89211036 0x152400489070642 0x5640038001001a 0x42a48009120e))) (q (q (w 0x1e003800d0282 0x1c002800d0df5 0x2c1cb8844800b 0x340008393120e) (w 0xfe43084001800a 0x1e09d8588800b 0x2c400289a50045 0x10c42198006800b)) (q (w 0x2c4002836306c2 0x1a2403981de800b 0x318c3ea8233107a 0x1e2968453081a) (w 0xdc421c823303bd 0x4340af8933143e 0x1c46d88471296 0x3c00280c302ae)))))) (q (q (q (q (w 0x21e40c780b1013e 0x25401540058002 0x18dc2968c63105e 0x1e000801f031e) (w 0x252c086823f0841 0x1c46d88471112 0xed40c78879000a 0x2002c001003e)) (q (w 0x140f64007989a 0x2002c001000e 0xebc00040098756 0x23c428882288017) (w 0x25c1e58ac307ba 0x14b42f1800b00fa 0x24023801d0ac6 0xc31b80b10222))) (q (q (w 0x46268001000a 0x7a001c00103da 0xe640018001073e 0x20ba001c0010006) (w 0x1c08984f318c6 0x1600081ed0a5e 0x2c844a584c50311 0x236c423834518a2)) (q (w 0x44c0f6852f000a 0x40c78003000e 0xfaa002c001073e 0x12003c15d00d2) (w 0x11a002c0010756 0x2d743ed89910326 0x74001853904da 0x4002801f0762)))) (q (q (q (w 0xc0f680008007 0x20f41a28c3e8007 0x314443f4005905e 0xeac0c786370086) (w 0xb440dd80068013 0x5c42708aa90102 0x1b4c4d98703030e 0x249c081870f0e1a)) (q (w 0x2411f83251996 0x14400281dd00b2 0x26642ea87150d82 0x44c297822d1506) (w 0x313405880c510f2 0x9441da839f03da 0x400183ab031e 0x38428a865a800b))) (q (w 0x3134023801f011e 0xc000800500c2 0x1c088804c800f 0x7c030808f17c2) (w 0xc6268005008e 0x4c80b10002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h42 h44 h52 h56 h58 h63 h64 h92 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3912,(R u1 Z3 1),(R u1 Z3 1)⟩,Z798,Z1589,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z267,Z3992,Z267,Z267⟩,Z952,(R u37 Z1908 37),Z3328⟩,⟨⟨(R u42 Z450 42),Z4072,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u71 Z1161 71),Z2259,Z3530⟩,⟨Z641,Z1352,(R u57 Z2497 57),Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z830 1),(R u92 Z1637 92),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z312 7),Z4011,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z991 u28 28),(R u101 Z1941 101),Z3384⟩,⟨⟨Z478,Z4097,Z478,Z478⟩,Z1193,Z2332,Z3593⟩,⟨Z687,(R u92 Z1428 92),(R (R Z2589 u116 116) u122 122),Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z878,(R u100 Z1750 100),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z340 7),Z4032,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,Z2052,Z3433⟩,⟨⟨Z520,(R Z4131 u63 63),Z520,Z520⟩,(R Z1234 u120 120),Z2359,Z3633⟩,⟨(R u7 Z722 7),(R u92 Z1444 92),(R u56 (R u52 Z2658 52) 56),Z3861⟩⟩,⟨⟨⟨Z152,Z3973,Z152,Z152⟩,Z905,(R u37 Z1874 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4051,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1112,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3488⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4159,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u121 Z1279 121),Z2435,Z3710⟩,⟨Z774,Z1555,(R u56 Z2767 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3919,(R u1 Z9 1),(R u1 Z9 1)⟩,Z802,Z1594,(R u56 Z2875 56)⟩,⟨⟨Z284,Z3997,Z284,Z284⟩,Z964,(R u37 Z1912 37),Z3337⟩,⟨⟨Z454,Z4077,Z454,Z454⟩,(R u71 Z1169 71),(R u100 Z2269 100),Z3564⟩,⟨(R Z651 u69 69),(R Z1363 u28 28),(R u121 Z2516 121),Z3762⟩⟩,⟨⟨⟨Z35,Z3940,Z35,Z35⟩,(R u65 Z845 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z3001 57)⟩,⟨⟨(R u71 Z319 71),Z4017,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1024,(R u37 (R u7 Z1971 7) 37),Z3390⟩,⟨⟨(R Z490 u106 106),(R Z4101 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u56 Z1197 56),Z2339,Z3610⟩,⟨(R Z701 u94 94),(R u92 Z1432 92),(R (R Z2593 u116 116) u122 122),Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3959 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,Z1765,Z3158⟩,⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1075 u69 69) u117 117),(R u57 (R u42 Z2070 42) 57),Z3443⟩,⟨⟨Z526,Z4144,Z526,Z526⟩,(R u57 Z1244 57),Z2371,Z3645⟩,⟨(R u71 Z739 71),(R Z1470 u30 30),(R u52 (R Z2671 u36 36) 52),Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3978,(R Z164 u36 36),(R Z164 u36 36)⟩,Z909,(R u37 Z1882 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4057,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1125,(R Z2194 u44 44),Z3501⟩,⟨⟨Z594,(R Z4167 u63 63),Z594,Z594⟩,Z1296,(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z778,Z1564,Z2773,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3925,(R u1 Z17 1),(R u1 Z17 1)⟩,Z809,Z1600,(R u57 Z2921 57)⟩,⟨⟨Z290,Z4001,Z290,Z290⟩,Z973,(R u101 Z1932 101),Z3352⟩,⟨⟨(R u42 Z458 42),Z4084,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u71 Z1175 71),(R u37 Z2287 37),Z3570⟩,⟨(R Z675 u30 30),(R Z1393 u123 123),Z2541,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,Z859,(R u101 (R u65 Z1692 65) 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z328 71),Z4021,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1030,(R u101 (R u71 Z1997 71) 101),Z3415⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,(R u56 Z1202 56),Z2343,Z3614⟩,⟨Z705,(R u92 Z1436 92),Z2639,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3963,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z894,(R u100 Z1846 100),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4042,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1098 u30 30),(R u121 Z2106 121),Z3452⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,(R u57 Z1251 57),(R Z2378 u106 106),Z3665⟩,⟨Z758,Z1490,(R u37 Z2719 37),Z3874⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3982,(R u100 Z183 100),(R u100 Z183 100)⟩,Z917,(R u101 Z1889 101),Z3319⟩,⟨⟨(R u65 Z430 65),Z4062,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1129,(R Z2220 u123 123),Z3512⟩,⟨(R Z623 u5 5),(R (R Z1312 u28 28) u58 58),(R (R Z2482 u111 111) u128 128),Z3742⟩,⟨Z787,Z1580,Z2799,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z817 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z304 7),Z4006,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u52 Z980 52),(R u101 Z1937 101),Z3373⟩,⟨⟨Z467,Z4090,Z467,Z467⟩,(R u56 Z1186 56),(R u101 Z2320 101),Z3578⟩,⟨Z680,(R u92 Z1424 92),(R u52 Z2557 52),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3949,(R u1 Z43 1),(R u1 Z43 1)⟩,Z868,Z1712,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4027,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1046 u5 5),(R u56 Z2031 56),Z3427⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1220,(R u42 Z2348 42),Z3618⟩,⟨(R u7 Z714 7),(R u92 Z1440 92),(R u56 (R u52 Z2648 52) 56),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z901,(R (R u100 Z1868 100) u116 116),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4047,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1105,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3471⟩,⟨⟨Z551,Z4153,Z551,Z551⟩,(R u121 Z1271 121),Z2389,Z3690⟩,⟨Z768,(R (R Z1497 u94 94) u125 125),(R u56 Z2757 56),Z3878⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3986,(R u100 Z187 100),(R u100 Z187 100)⟩,Z928,(R u101 Z1898 101),Z3324⟩,⟨⟨Z443,Z4066,Z443,Z443⟩,(R u7 Z1141 7),Z2255,Z3522⟩,⟨Z631,(R u92 Z1317 92),(R (R Z2486 u111 111) u128 128),Z3753⟩,⟨Z794,Z1584,Z2806,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3913,(R u1 Z5 1),(R u1 Z5 1)⟩,Z799,Z1590,(R u56 Z2869 56)⟩,⟨⟨(R Z269 u5 5),Z3993,(R Z269 u5 5),(R Z269 u5 5)⟩,Z956,(R u37 Z1909 37),Z3331⟩,⟨⟨Z451,Z4073,Z451,Z451⟩,(R u71 Z1163 71),(R u100 Z2266 100),Z3531⟩,⟨Z644,Z1358,(R u57 Z2499 57),Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3937 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,Z833,(R u92 Z1638 92),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z315 7),Z4014,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 Z1004 92),Z1957,Z3385⟩,⟨⟨Z480,Z4098,Z480,Z480⟩,Z1194,Z2333,Z3596⟩,⟨Z689,(R u92 Z1429 92),(R Z2590 u116 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,Z879,(R u100 Z1751 100),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z341 7),(R Z4033 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1060,(R u100 Z2055 100),Z3434⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1235,Z2365,Z3635⟩,⟨(R u7 Z723 7),(R u92 Z1445 92),(R u56 (R u52 Z2660 52) 56),Z3862⟩⟩,⟨⟨⟨Z155,Z3974,Z155,Z155⟩,Z906,(R u37 Z1876 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4052,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1114,Z2170,Z3489⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4161 u63 63),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u121 Z1280 121),Z2437,Z3713⟩,⟨Z775,Z1556,(R u56 Z2768 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3920,(R u1 Z10 1),(R u1 Z10 1)⟩,Z803,Z1595,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z285,(R Z3998 u63 63),Z285,Z285⟩,Z968,(R u37 Z1913 37),Z3339⟩,⟨⟨(R u42 Z455 42),(R Z4078 u63 63),(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1171 71),Z2276,Z3566⟩,⟨Z652,(R Z1364 u28 28),(R u121 Z2523 121),Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3941,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),Z3395⟩,⟨⟨Z493,(R Z4102 u63 63),Z493,Z493⟩,Z1199,(R u42 Z2340 42),Z3611⟩,⟨(R Z702 u94 94),(R u92 Z1433 92),Z2594,Z3833⟩⟩,⟨⟨⟨Z87,Z3960,Z87,Z87⟩,Z887,(R Z1788 u36 36),Z3166⟩,⟨⟨Z360,Z4037,Z360,Z360⟩,Z1076,(R u57 (R u42 Z2074 42) 57),Z3445⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,(R u57 Z1245 57),Z2375,Z3651⟩,⟨(R u71 Z745 71),(R Z1472 u30 30),(R u37 Z2706 37),Z3868⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3979 u63 63),(R u100 Z180 100),(R u100 Z180 100)⟩,Z910,(R u37 Z1883 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4058,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1126 u94 94),(R Z2195 u44 44),Z3505⟩,⟨Z599,(R (R Z1309 u28 28) u30 30),(R (R Z2458 u44 44) u64 64),Z3719⟩,⟨Z780,Z1565,Z2796,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,Z1606,(R u57 Z2922 57)⟩,⟨⟨Z291,Z4002,Z291,Z291⟩,(R u52 Z974 52),(R u101 Z1933 101),Z3353⟩,⟨⟨(R u42 Z459 42),Z4087,(R u42 Z459 42),(R u42 Z459 42)⟩,Z1177,(R u37 Z2291 37),Z3572⟩,⟨(R Z676 u30 30),(R u92 Z1421 92),(R u52 Z2544 52),Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3945,(R u1 Z40 1),(R u1 Z40 1)⟩,Z864,(R u101 (R u65 Z1698 65) 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z330 71),Z4023,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u101 (R u71 Z2000 71) 101),Z3422⟩,⟨⟨Z500,Z4119,Z500,Z500⟩,Z1209,Z2344,Z3615⟩,⟨(R u7 Z707 7),(R u92 Z1437 92),(R (R Z2641 u116 116) u123 123),Z3850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z895,(R (R u100 Z1865 100) u116 116),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z365 71),Z4043,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1100 u30 30),(R u121 Z2109 121),Z3456⟩,⟨⟨Z546,Z4150,Z546,Z546⟩,(R u121 Z1265 121),(R Z2380 u106 106),Z3666⟩,⟨Z761,(R Z1494 u94 94),Z2722,Z3875⟩⟩,⟨⟨⟨Z184,Z3983,Z184,Z184⟩,Z919,(R u101 Z1890 101),Z3321⟩,⟨⟨(R u65 Z431 65),Z4063,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1132 7),(R (R Z2221 u111 111) u123 123),Z3515⟩,⟨(R Z625 u5 5),(R (R Z1313 u30 30) u58 58),(R Z2483 u111 111),Z3746⟩,⟨Z788,Z1581,(R (R Z2800 u117 117) u120 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z819 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z305 7),Z4007,(R u7 Z305 7),(R u7 Z305 7)⟩,Z982,(R u101 Z1938 101),Z3375⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,Z1187,(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨Z682,(R u92 Z1425 92),Z2560,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,Z869,(R u42 Z1729 42),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4028,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1049 u5 5),(R Z2033 u36 36),Z3428⟩,⟨⟨Z514,Z4128,Z514,Z514⟩,Z1222,Z2349,Z3619⟩,⟨(R u7 Z716 7),(R u92 Z1441 92),(R u52 Z2649 52),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z902,(R (R u100 Z1869 100) u116 116),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4048,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1106,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3472⟩,⟨⟨(R Z567 u28 28),Z4155,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1274 121),Z2404,Z3691⟩,⟨Z770,(R (R Z1498 u94 94) u125 125),Z2762,Z3879⟩⟩,⟨⟨⟨Z247,Z3988,Z247,Z247⟩,Z940,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3325⟩,⟨⟨(R u42 Z444 42),Z4068,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1143 7),Z2256,Z3524⟩,⟨Z632,(R u92 Z1328 92),(R Z2487 u128 128),Z3754⟩,⟨Z795,Z1585,(R Z2832 u63 63),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3914,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,Z1591,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R Z270 u5 5),Z3994,(R Z270 u5 5),(R Z270 u5 5)⟩,Z958,(R u37 Z1910 37),Z3333⟩,⟨⟨Z452,Z4074,Z452,Z452⟩,(R u71 Z1165 71),(R u100 Z2267 100),Z3534⟩,⟨(R Z646 u69 69),Z1360,(R u57 Z2503 57),Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3938 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),(R (R Z1656 u94 94) u128 128),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z316 7),Z4015,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1019 u116 116),Z1958,Z3386⟩,⟨⟨Z483,Z4099,Z483,Z483⟩,(R u56 Z1195 56),(R u42 Z2335 42),Z3608⟩,⟨Z696,(R u92 Z1430 92),(R (R Z2591 u116 116) u122 122),Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3957,(R u65 Z69 65),(R u65 Z69 65)⟩,Z881,(R u100 Z1754 100),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1072 u69 69) u117 117),Z2064,Z3437⟩,⟨⟨Z523,Z4141,Z523,Z523⟩,(R u57 Z1239 57),Z2369,Z3641⟩,⟨(R u7 Z725 7),Z1447,(R u52 Z2662 52),Z3863⟩⟩,⟨⟨⟨Z158,Z3975,Z158,Z158⟩,Z907,(R u37 Z1879 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z410,Z4054,Z410,Z410⟩,(R Z1123 u94 94),(R Z2191 u44 44),Z3491⟩,⟨⟨(R u92 Z586 92),Z4165,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1282,Z2439,Z3715⟩,⟨Z776,Z1558,(R u56 Z2769 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3923,(R u1 Z15 1),(R u1 Z15 1)⟩,Z804,Z1597,(R u57 Z2919 57)⟩,⟨⟨Z287,Z3999,Z287,Z287⟩,Z970,(R u37 Z1914 37),Z3341⟩,⟨⟨(R u42 Z456 42),Z4082,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3568⟩,⟨Z663,(R Z1365 u28 28),(R u121 Z2529 121),Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z851 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z3003 57)⟩,⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1027,(R u37 (R u7 Z1974 7) 37),Z3401⟩,⟨⟨Z494,Z4116,Z494,Z494⟩,(R u56 Z1200 56),(R u42 Z2341 42),Z3612⟩,⟨(R Z703 u94 94),(R u92 Z1434 92),(R u52 Z2599 52),Z3835⟩⟩,⟨⟨⟨Z88,Z3961,Z88,Z88⟩,Z891,(R u100 Z1799 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1080,(R u57 Z2080 57),Z3446⟩,⟨⟨Z535,(R Z4146 u63 63),Z535,Z535⟩,(R u57 Z1248 57),(R Z2376 u106 106),Z3661⟩,⟨(R u71 Z748 71),Z1485,(R u37 Z2710 37),Z3872⟩⟩,⟨⟨⟨Z181,Z3980,Z181,Z181⟩,Z911,(R u37 Z1885 37),Z3317⟩,⟨⟨(R u65 Z427 65),Z4059,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1127 u94 94),(R (R Z2217 u111 111) u123 123),Z3509⟩,⟨Z605,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3722⟩,⟨Z782,(R Z1577 u63 63),Z2797,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1614,(R u57 Z2923 57)⟩,⟨⟨Z293,Z4003,Z293,Z293⟩,Z976,(R u101 Z1934 101),Z3359⟩,⟨⟨(R u42 Z460 42),Z4088,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1182,(R u101 Z2307 101),Z3574⟩,⟨(R Z678 u30 30),(R u92 Z1422 92),(R u52 Z2553 52),Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3946,(R u1 Z41 1),(R u1 Z41 1)⟩,Z865,(R u101 (R u65 Z1703 65) 101),(R Z3024 u63 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4024,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1036,Z2011,Z3424⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,Z1210,Z2345,Z3616⟩,⟨(R u7 Z710 7),(R u92 Z1438 92),(R (R Z2642 u116 116) u123 123),Z3852⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z897,(R u100 Z1866 100),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4044,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1102 u30 30),(R Z2112 u106 106),Z3458⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,(R u121 Z1268 121),(R Z2381 u106 106),Z3668⟩,⟨Z764,(R (R Z1495 u94 94) u125 125),Z2753,Z3876⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3984,(R u100 Z185 100),(R u100 Z185 100)⟩,Z922,(R u101 Z1891 101),Z3322⟩,⟨⟨Z436,(R Z4064 u63 63),Z436,Z436⟩,(R u7 Z1135 7),(R (R Z2222 u111 111) u123 123),Z3519⟩,⟨Z628,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2484 u111 111) u128 128),Z3750⟩,⟨Z790,Z1582,(R (R Z2802 u117 117) u120 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z821 1),(R (R Z1631 u28 28) u64 64),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z306 7),Z4009,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u52 Z986 52),(R u101 Z1939 101),Z3380⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R u56 Z1189 56),Z2329,Z3589⟩,⟨Z683,(R u92 Z1426 92),(R Z2566 u58 58),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,Z873,(R u42 Z1732 42),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z338 7),Z4029,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1050,(R u100 Z2048 100),Z3430⟩,⟨⟨Z515,Z4129,Z515,Z515⟩,(R Z1230 u120 120),Z2353,Z3620⟩,⟨(R u7 Z719 7),(R u92 Z1442 92),(R u56 (R u52 Z2652 52) 56),Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z903,(R (R u100 Z1870 100) u116 116),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z386,(R Z4049 u63 63),Z386,Z386⟩,Z1108,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3475⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4156,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u121 Z1276 121),(R Z2406 u63 63),Z3707⟩,⟨Z771,Z1553,(R u56 Z2764 56),Z3881⟩⟩,⟨⟨⟨Z261,Z3989,Z261,Z261⟩,Z947,Z1905,Z3326⟩,⟨⟨Z446,Z4069,Z446,Z446⟩,(R u7 Z1146 7),(R u100 Z2257 100),Z3525⟩,⟨Z635,(R (R Z1339 u94 94) u122 122),(R u57 Z2490 57),Z3755⟩,⟨Z796,Z1586,Z2850,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3918,(R u1 Z7 1),(R u1 Z7 1)⟩,Z801,Z1592,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R Z272 u5 5),Z3996,(R Z272 u5 5),(R Z272 u5 5)⟩,Z961,(R u37 Z1911 37),Z3335⟩,⟨⟨(R u42 Z453 42),Z4076,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1167 71),Z2268,Z3563⟩,⟨(R Z647 u69 69),(R Z1362 u28 28),Z2511,Z3760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),Z1659,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4016 u63 63),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),Z3388⟩,⟨⟨(R Z488 u106 106),Z4100,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1196,(R u42 Z2336 42),Z3609⟩,⟨(R Z699 u94 94),(R u92 Z1431 92),(R Z2592 u122 122),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3958,(R u65 Z70 65),(R u65 Z70 65)⟩,Z882,(R Z1763 u106 106),(R Z3129 u63 63)⟩,⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1073 u69 69) u117 117),(R u57 (R u42 Z2067 42) 57),Z3439⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R u57 Z1242 57),Z2370,Z3644⟩,⟨(R u71 Z736 71),(R Z1469 u30 30),(R u56 (R u52 Z2665 52) 56),Z3864⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3977,(R Z163 u36 36),(R Z163 u36 36)⟩,Z908,(R u37 Z1880 37),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4055,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1124 u94 94),(R Z2193 u44 44),Z3498⟩,⟨⟨(R u92 Z588 92),(R Z4166 u63 63),(R u92 Z588 92),(R u92 Z588 92)⟩,Z1288,Z2444,Z3716⟩,⟨Z777,Z1559,Z2771,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3924,(R u1 Z16 1),(R u1 Z16 1)⟩,Z807,Z1598,(R u57 Z2920 57)⟩,⟨⟨Z288,Z4000,Z288,Z288⟩,Z971,(R u37 Z1915 37),Z3351⟩,⟨⟨Z457,Z4083,Z457,Z457⟩,(R u71 Z1174 71),(R u37 Z2285 37),Z3569⟩,⟨(R Z673 u30 30),(R Z1366 u28 28),(R Z2537 u117 117),Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z856 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z327 71),Z4020,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),Z3408⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,(R u56 Z1201 56),(R u42 Z2342 42),Z3613⟩,⟨(R Z704 u94 94),(R u92 Z1435 92),Z2610,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3962,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z892,(R u100 Z1845 100),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1097 u30 30),(R u121 Z2102 121),Z3449⟩,⟨⟨Z540,Z4147,Z540,Z540⟩,(R u57 Z1250 57),(R Z2377 u106 106),Z3663⟩,⟨(R Z754 u111 111),Z1487,(R u37 Z2716 37),Z3873⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3981,(R u100 Z182 100),(R u100 Z182 100)⟩,Z913,(R u37 (R Z1888 u5 5) 37),Z3318⟩,⟨⟨(R u65 Z428 65),Z4060,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1128 u94 94),(R (R Z2219 u111 111) u123 123),Z3510⟩,⟨(R Z621 u5 5),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2461 u44 44) u64 64),Z3724⟩,⟨Z785,(R Z1579 u63 63),Z2798,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),(R (R Z1627 u28 28) u30 30),(R u57 Z2924 57)⟩,⟨⟨(R Z296 u69 69),Z4004,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u52 Z977 52),(R u101 Z1936 101),Z3372⟩,⟨⟨Z461,Z4089,Z461,Z461⟩,Z1184,(R u101 Z2311 101),Z3575⟩,⟨Z679,(R u92 Z1423 92),(R u52 Z2554 52),Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,Z866,(R u101 (R u65 Z1704 65) 101),Z3052⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,(R Z1044 u5 5),(R u56 Z2025 56),Z3425⟩,⟨⟨Z509,Z4126,Z509,Z509⟩,Z1219,(R u42 Z2346 42),Z3617⟩,⟨(R u7 Z713 7),(R u92 Z1439 92),(R (R Z2644 u116 116) u123 123),Z3853⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z899,(R (R u100 Z1867 100) u116 116),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4045,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,(R u42 Z2124 42),Z3469⟩,⟨⟨Z548,(R Z4152 u63 63),Z548,Z548⟩,(R u121 Z1270 121),Z2383,Z3670⟩,⟨Z765,(R (R Z1496 u94 94) u125 125),(R u56 Z2755 56),Z3877⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3985,(R u100 Z186 100),(R u100 Z186 100)⟩,Z926,(R u101 Z1895 101),Z3323⟩,⟨⟨Z440,Z4065,Z440,Z440⟩,(R u7 Z1137 7),(R u100 Z2254 100),Z3521⟩,⟨Z629,(R u92 Z1316 92),(R (R Z2485 u111 111) u128 128),Z3752⟩,⟨Z791,Z1583,(R (R Z2803 u117 117) u120 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z823 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z311 7),Z4010,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u52 Z989 52),(R u101 Z1940 101),Z3382⟩,⟨⟨Z477,Z4094,Z477,Z477⟩,(R u56 Z1191 56),(R u42 Z2330 42),Z3591⟩,⟨Z685,(R u92 Z1427 92),(R (R Z2588 u116 116) u122 122),Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,Z875,(R Z1735 u36 36),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z339 7),Z4031,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u100 Z2050 100),Z3432⟩,⟨⟨Z519,(R Z4130 u63 63),Z519,Z519⟩,(R Z1233 u120 120),Z2358,Z3632⟩,⟨(R u7 Z720 7),(R u92 Z1443 92),(R u56 (R u52 Z2654 52) 56),Z3860⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z904,(R u37 Z1873 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z387,Z4050,Z387,Z387⟩,Z1109,(R (R u42 Z2142 42) u58 58),Z3477⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4157 u63 63),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u121 Z1277 121),(R Z2408 u63 63),Z3708⟩,⟨Z772,Z1554,(R u56 Z2766 56),Z3895⟩⟩,⟨⟨⟨Z264,Z3991,Z264,Z264⟩,Z950,(R u37 Z1906 37),Z3327⟩,⟨⟨(R u42 Z447 42),Z4071,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u7 Z1149 7),(R u100 Z2258 100),Z3528⟩,⟨Z637,Z1341,(R u57 Z2493 57),Z3756⟩,⟨Z797,Z1588,(R (R Z2855 u117 117) u120 120),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
