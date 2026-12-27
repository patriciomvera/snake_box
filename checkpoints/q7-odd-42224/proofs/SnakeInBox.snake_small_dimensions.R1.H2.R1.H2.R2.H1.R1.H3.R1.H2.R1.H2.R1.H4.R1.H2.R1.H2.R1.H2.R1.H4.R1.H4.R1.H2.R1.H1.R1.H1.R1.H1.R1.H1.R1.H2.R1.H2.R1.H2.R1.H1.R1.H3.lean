import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3441003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 106115288670369) (lf 15906726059)) (node (node (lf 1433735) (lf 17046683655) (lf 1433735) (lf 1433735)) (lf 97318390292645) (lf 15906513101) (lf 679987)) (node (node (lf 100615985488019) (lf 13893025846) (lf 100615985488019) (lf 100615985488019)) (lf 483379) (lf 123159665344664) (lf 3285391)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 6913024035) (lf 3440955))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 96218610196643) (lf 5704884293) (lf 7315497005)) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 1958095) (lf 1900728)) (node (node (lf 10805780631) (lf 125356808634426) (lf 10805780631) (lf 10805780631)) (lf 3355738132) (lf 1810525) (lf 3522835)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 130307497681093) (lf 3424585))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (lf 10920940888539839889416) (lf 7047094343) (lf 7449960495)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 14295916691) (lf 17114816699)) (node (node (lf 120409073885339) (lf 1695811) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530086) (lf 139103322218701) (lf 3522845)) (node (lf 8265006124671490523280) (lf 96114251527134608588390430) (lf 128108608643239) (lf 3539285))) (node (node (node (lf 756688309476966532) (lf 647175) (lf 756688309476966532) (lf 756688309476966532)) (lf 32438747504683) (lf 1925325) (lf 7449747505)) (node (node (lf 117108525670533) (lf 139649252048936) (lf 117108525670533) (lf 117108525670533)) (lf 4362477609) (lf 990909030104334484) (lf 69827243663455)) (node (node (lf 8117414157133615939724) (lf 14228774996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 140202699612375) (lf 3244331)) (node (lf 3020202019) (lf 140200551833775) (lf 7047258153) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 1026915284316102788) (lf 869299194305052832) (lf 9224444023324234498218)) (node (node (lf 927837191354318982) (lf 94568200896536) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915460059301) (lf 15906611405) (lf 2056371)) (node (node (lf 18143619768341) (lf 125356540198966) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 6241869851) (lf 3416479)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 15369789603) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 6778560517) (lf 139104127639781)) (node (node (lf 1812111379) (lf 94568469331996) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 123709085556881) (lf 8389615707)) (node (node (lf 12416458905) (lf 12885450816) (lf 12416458905) (lf 12416458905)) (lf 30239992635415) (lf 68725718556749) (lf 3326231)) (node (lf 88521223381137) (lf 35738356211759) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 1630343) (lf 10469212167) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 1477237857751449668) (lf 69826438324327)) (node (node (lf 5704425491) (lf 102265856147496) (lf 5704425491) (lf 5704425491)) (lf 1450033) (lf 8043744303020015894674) (lf 1711436586065690716)) (node (node (lf 981886983952621714) (lf 14362894422) (lf 981886983952621714) (lf 981886983952621714)) (lf 855784546461073558) (lf 121510330736797) (lf 3178789)) (node (lf 6644080675) (lf 106115691405471) (lf 1071984270166999206) (lf 3473751))) (node (node (node (lf 95117487743109) (lf 14227767303) (lf 95117487743109) (lf 95117487743109)) (lf 10994736881380318601250) (lf 1925315) (lf 1657385143260282928)) (node (node (lf 30238247673875) (lf 13892943916) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 12618104422856248672278) (lf 14093884496544902398014)) (node (node (lf 2214846491) (lf 1835215) (lf 2214846491) (lf 2214846491)) (lf 11585104749883086422042) (lf 9371950412022486253726) (lf 3391789)) (node (lf 55528357437477) (lf 9371810785588483047582) (lf 128108608659625) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 581699) (lf 7315742765)) (node (node (lf 5435957257) (lf 10201096216) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 1695823) (lf 137454121795762)) (node (node (lf 10330320810210796666888) (lf 105565599039546) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388643) (lf 14967087323) (lf 3178765)) (node (node (lf 35736342749213) (lf 15302656100) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 8634112179769926238370) (lf 3473729))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 125907840311429) (lf 139104127590573)) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 1728595) (lf 8523833403)) (node (node (lf 32437539397651) (lf 116561118134336) (lf 32437539397651) (lf 32437539397651)) (lf 11437512780695877238806) (lf 12839352759550854397980) (lf 3473689)) (node (lf 123705863938193) (lf 69823350956063) (lf 1892455) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 11543085063) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 1477237857751449608) (lf 140203773452463)) (node (node (lf 5704458261) (lf 11274936360) (lf 5704458261) (lf 5704458261)) (lf 3288719401) (lf 1531274456545771588) (lf 208915598770268)) (node (node (lf 10478164982626875818004) (lf 15302418532) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 101717107875993) (lf 1826911) (lf 3309863)) (node (lf 11476983971) (lf 140200686117047) (lf 1908841) (lf 3490139))) (node (node (node (lf 112711552966797) (lf 1835015) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 5436448837) (lf 974947)) (node (node (lf 47832447000599) (lf 125355869110316) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 14967038151) (lf 140204511707326)) (node (node (lf 2080595991) (lf 15436734566) (lf 2080595991) (lf 2080595991)) (lf 138001528610987) (lf 15101321377) (lf 3359031)) (node (lf 3020201989) (lf 175926223028272) (lf 1925227) (lf 3359079)))) (node (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 1630403) (lf 7315693645)) (node (node (lf 10805715085) (lf 116558433779736) (lf 10805715085) (lf 10805715085)) (lf 8707655931444491223180) (lf 909391) (lf 7986798679)) (node (node (lf 1261025489527668744) (lf 13893058618) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 837769598262853778) (lf 14967070931) (lf 3244303)) (node (node (lf 35736342700049) (lf 126459138850916) (lf 35736342700049) (lf 35736342700049)) (lf 864795044787617948) (lf 13134568226422340206628) (lf 3227973))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 1026937276495052932) (lf 1067481769849749676)) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 6107619411) (lf 16980599003)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (lf 101717107957927) (lf 139103053766869) (lf 3244315)) (node (lf 123708011454609) (lf 69823216705583) (lf 108203214782563847118798918) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 12483354682) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 1144045712428351662)) (node (node (lf 83418980732527781374738436) (lf 15033761832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 1531274456545656852) (lf 139104999932092)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (lf 12953526441) (lf 123710025195735) (lf 3457321)) (node (lf 1351717) (lf 105015911309471) (lf 860263) (lf 3211615))) (node (node (node (lf 1187975) (lf 15435874311) (lf 1187975) (lf 1187975)) (lf 11068262641749675245580) (lf 7315497029) (lf 1007699)) (node (node (lf 100615582834835) (lf 105565330604086) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912544912) (lf 1761433) (lf 3162371)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 7010609527555859234970) (lf 6913040483) (lf 3506487)) (node (lf 95119098552483) (lf 175926222913568) (lf 7449960491) (lf 3506535))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 7121298999747529801888) (lf 16040943843)) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 103915728511147) (lf 14832738501) (lf 13651140118577370775602)) (node (node (lf 118209782210711) (lf 116560447045686) (lf 118209782210711) (lf 118209782210711)) (lf 417827) (lf 1794139) (lf 3293443)) (node (node (lf 10671579287) (lf 138552693194836) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 106993846205060452603936802) (lf 3522875))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (lf 100616656707747) (lf 6778626117) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 138548666662936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 1712209) (lf 2056315)) (node (node (lf 10268893321) (lf 126456320278586) (lf 10268893321) (lf 10268893321)) (lf 3355738132) (lf 68725718605909) (lf 3178773)) (node (node (lf 123705863954589) (lf 139654889193596) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244527) (lf 130307766132933) (lf 3457353))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 10920940892388331929608) (lf 5436399625) (lf 8523735143)) (node (node (lf 1677893651) (lf 139648446742556) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 14698602707) (lf 16846250171)) (node (node (lf 102815008776339) (lf 14227767363) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530070) (lf 123709890863261) (lf 3178785)) (node (lf 1335331) (lf 96114251522628260181950494) (lf 131407277777063) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 1695751) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 1794255) (lf 7315529777)) (node (node (lf 954846693886673028) (lf 100067101294636) (lf 954846693886673028) (lf 954846693886673028)) (lf 3288670225) (lf 1761367) (lf 69826438225983)) (node (node (lf 8117414155484147122316) (lf 14362001487) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11584834533905444192282) (lf 8265145767599913156766) (lf 3309867)) (node (lf 6778298403) (lf 140200551833759) (lf 7047258153) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 869299194036617376) (lf 1941613)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 14832738445) (lf 1859795)) (node (node (lf 13745439023113) (lf 126456051843126) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 6376087579) (lf 3482023)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 103916399599773) (lf 15772475619) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 55531042086981) (lf 130307900350637)) (node (node (lf 5570207763) (lf 100066027552796) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 123159329751244) (lf 8389615675)) (node (node (lf 6789122479188201341064) (lf 13087801408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579116744491030) (lf 51132995575837) (lf 3375385)) (node (lf 106113677893785) (lf 35738356211743) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 1122313) (lf 10470088732) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 1477224662940811272) (lf 69826438291503)) (node (node (lf 1946361877) (lf 105564391079976) (lf 1946361877) (lf 1946361877)) (lf 35737416622125) (lf 1744981) (lf 208915598884972)) (node (node (lf 1286173) (lf 1835075) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 139103053717661) (lf 3211559)) (node (lf 2886000675) (lf 140200686117051) (lf 1044962122311188646) (lf 3490135))) (node (node (node (lf 95118293082253) (lf 14228185172) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 1925339) (lf 1657385142991847472)) (node (node (lf 47830433718291) (lf 116559775957036) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 12618104419007622332438) (lf 14093884496544365527102)) (node (node (lf 2214846487) (lf 15301640271) (lf 2214846487) (lf 2214846487)) (lf 94905178124557991190806554) (lf 15101321437) (lf 3440941)) (node (lf 2751766533) (lf 1581121) (lf 15638257833) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3539313) (lf 1597603) (lf 1597603)) (lf 56628003282983) (lf 680003) (lf 68726792478821)) (node (node (lf 3288604689) (lf 13087473688) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 663631) (lf 8523800679)) (node (node (lf 1261025489527685140) (lf 12482797626) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12282388627) (lf 14832853203) (lf 3326221)) (node (node (lf 35736342749209) (lf 15436873830) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 1876069) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 125908377182341) (lf 130307497500845)) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 5839167571) (lf 8255266875)) (node (node (lf 50031738724379) (lf 117660629778496) (lf 50031738724379) (lf 50031738724379)) (lf 11437512784544503480342) (lf 12839492372788972978204) (lf 3490073)) (node (lf 123708011454621) (lf 34638576148527) (lf 61029942616103) (lf 3440973))) (node (node (node (lf 1677860873) (lf 12214255623) (lf 1677860873) (lf 1677860873)) (lf 6789194545579406164104) (lf 1477237857751433224) (lf 1144045712696983758)) (node (node (lf 1946329093) (lf 13892911144) (lf 1946329093) (lf 1946329093)) (lf 4362477615) (lf 1531274456545771540) (lf 139105067180221)) (node (node (lf 10478164980977407000588) (lf 15435874371) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12416639145) (lf 69825364451415) (lf 3375401)) (node (lf 12013854883) (lf 140200686117039) (lf 7047274597) (lf 3244381))) (node (node (node (lf 385041) (lf 1835143) (lf 385041) (lf 385041)) (lf 1053944579064430763) (lf 6241787981) (lf 974931)) (node (node (lf 47832446984211) (lf 138550008840236) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 999917328870719638) (lf 140204511576254)) (node (node (lf 6375596059) (lf 16912449615) (lf 6375596059) (lf 6375596059)) (lf 138001528610971) (lf 15101304993) (lf 3408183)) (node (lf 6778363941) (lf 175926223028256) (lf 7449976939) (lf 3408231)))) (node (node (node (node (lf 2483101701) (lf 3473779) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 1728707) (lf 7315693613)) (node (node (lf 11879456909) (lf 117657945423896) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488486540) (lf 1712335) (lf 7986798647)) (node (node (lf 101715094462613) (lf 116560715481146) (lf 101715094462613) (lf 101715094462613)) (lf 3355738132) (lf 14967070875) (lf 3260687)) (node (node (lf 10625473221738958618640) (lf 138553766936676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1135012671898730668) (lf 13134550210374361710628) (lf 3342661))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (lf 26940786663461) (lf 1630279) (lf 1957999)) (node (node (lf 14161240211) (lf 15033663516) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 5839151123) (lf 16980598971)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091751) (lf 121510733455517) (lf 3277083)) (node (lf 8264866511433774596240) (lf 69823216705567) (lf 108203214782563847118798886) (lf 3424597))) (node (node (node (lf 92919001325701) (lf 12885426183) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 1695949) (lf 7449976937)) (node (node (lf 86321931657363) (lf 125355600674856) (lf 86321931657363) (lf 86321931657363)) (lf 4362477613) (lf 14295916741) (lf 1139548160517701820)) (node (node (lf 6936696433977169445004) (lf 17046683715) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953526425) (lf 140202833862875) (lf 3506473)) (node (lf 24741763391523) (lf 140200551866551) (lf 7047274537) (lf 3244383))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 11068532859376786292772) (lf 7315628109) (lf 1007667)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 864788446912512144) (lf 1843413) (lf 3195139)) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 7181475939) (lf 3522871)) (node (lf 125905424130211) (lf 106115691421881) (lf 109412288176133265261609002) (lf 3539303))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 869299194305118384) (lf 16846282987)) (node (node (lf 1695903) (lf 85772107743256) (lf 1695903) (lf 1695903)) (lf 97318390292621) (lf 15906480325) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 417811) (lf 6376104027) (lf 3326211)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 15504023779) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 127004935774371) (lf 6778691653) (lf 68726792429613)) (node (node (lf 1204243) (lf 139648178307096) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 663629) (lf 8523849851)) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (lf 294932) (lf 51133398294557) (lf 3211543)) (node (lf 106113677910169) (lf 35738356244511) (lf 130307766132901) (lf 3490121))) (node (node (node (lf 1237127) (lf 10200743943) (lf 1237127) (lf 1237127)) (lf 10920940892388331913224) (lf 7047094341) (lf 7449927727)) (node (node (lf 46730922074131) (lf 94569274638376) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 14430134419) (lf 16846119099)) (node (node (lf 120409073868947) (lf 14228676692) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 139103322218653) (lf 3244321)) (node (lf 2617548835) (lf 106115691405495) (lf 131407143526567) (lf 3408215))) (node (node (node (lf 42334217805837) (lf 1105999) (lf 42334217805837) (lf 42334217805837)) (lf 10994520702001000833058) (lf 1925327) (lf 1657385143260479568)) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362477585) (lf 12618104422856248672326) (lf 14093884496544902529118)) (node (node (lf 8117414157133615890572) (lf 14362992726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11585104751532957909034) (lf 9371954918371161129118) (lf 3326251)) (node (lf 3020234789) (lf 7084410014100092207262) (lf 860201) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 30239321546787) (lf 869298094524989600) (lf 7315742821)) (node (node (lf 2214731789) (lf 102264782405656) (lf 2214731789) (lf 2214731789)) (lf 103915460059277) (lf 15906480269) (lf 1859763)) (node (node (lf 18143619768329) (lf 138550679928886) (lf 18143619768329) (lf 18143619768329)) (lf 3959840787) (lf 6107586587) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 15504007331) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 127005875298467) (lf 97926681115943859833552900) (lf 139104127639725)) (node (node (lf 1812127763) (lf 102265050841116) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 114912791199888) (lf 8523833451)) (node (node (lf 1269787) (lf 12885549120) (lf 1269787) (lf 1269787)) (lf 11437512784544503578662) (lf 68725718556701) (lf 3408153)) (node (lf 123705863938201) (lf 69823350956087) (lf 1062975421309026468) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 11274616839) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289447) (lf 12101532530699875680264) (lf 110621361574202983892762670)) (node (node (lf 46731190542357) (lf 11274838056) (lf 46731190542357) (lf 46731190542357)) (lf 3288719405) (lf 51132995624981) (lf 208915598884956)) (node (node (lf 51129237069845) (lf 1835203) (lf 51129237069845) (lf 51129237069845)) (lf 106115288719513) (lf 139103053652125) (lf 3227943)) (node (lf 11208532131) (lf 106115691372719) (lf 1071984270166769830) (lf 3539287))) (node (node (node (lf 112710479126669) (lf 14362001415) (lf 112710479126669) (lf 112710479126669)) (lf 102815948431523) (lf 1053962173398220994) (lf 1657384043480219696)) (node (node (lf 30238650343447) (lf 117659287601196) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 12618104422856248573974) (lf 14093884494345342271550)) (node (node (lf 4228128799) (lf 15302516836) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 123710025212065) (lf 3522861)) (node (lf 6778331173) (lf 35738356162593) (lf 15638241449) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 811075) (lf 68726792478765)) (node (node (lf 5436088337) (lf 10201194520) (lf 5436088337) (lf 5436088337)) (lf 6936768500368374268044) (lf 647239) (lf 8523800663)) (node (node (lf 1261021641035644936) (lf 13087752250) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824099) (lf 16846135515) (lf 3162383)) (node (node (lf 35736342732825) (lf 16913268860) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 59930162274341) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 8486322024707362447494) (lf 1026937276964839618) (lf 139104127393965)) (node (node (lf 14161191059) (lf 13892812828) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 6107603027) (lf 17114833147)) (node (node (lf 10404224882845128286226) (lf 15033958464) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93696104730988573316399126) (lf 139103322218715) (lf 3522841)) (node (lf 106113677861009) (lf 34638576148511) (lf 61029808365607) (lf 3490125))) (node (node (node (lf 2751602697) (lf 12214919222) (lf 2751602697) (lf 2751602697)) (lf 8560118009301034123428) (lf 647245) (lf 1076488969238724782)) (node (node (lf 5704491029) (lf 116559507521576) (lf 5704491029) (lf 5704491029)) (lf 35737416605737) (lf 1531270608053633044) (lf 139105000063196)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (lf 12416639129) (lf 69825364418591) (lf 3408169)) (node (lf 15235080355) (lf 140200686117023) (lf 7047274597) (lf 3277149))) (node (node (node (lf 647215) (lf 15301640199) (lf 647215) (lf 647215)) (lf 1053944579064422562) (lf 5436448781) (lf 974899)) (node (node (lf 47832447049751) (lf 139649520484396) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 1761493) (lf 140203706269886)) (node (node (lf 4228112407) (lf 16913129596) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 1013431976714698912) (lf 3424567)) (node (lf 6778298373) (lf 1441187619047604256) (lf 7315742763) (lf 3424615)))) (node (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 1859779) (lf 8389501005)) (node (node (lf 11879456905) (lf 15033630744) (lf 11879456905) (lf 11879456905)) (lf 8707709974640019669132) (lf 1695943) (lf 7986667575)) (node (node (lf 10268893333) (lf 117660227125306) (lf 10268893333) (lf 10268893333)) (lf 409636) (lf 14698569883) (lf 3293455)) (node (node (lf 10625612834976808796176) (lf 139653278580836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1135011022429847708) (lf 13134568224772871192612) (lf 3375433))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (lf 22542605918217) (lf 6912925767) (lf 7449960551)) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 14430150867) (lf 17114816747)) (node (node (lf 102814874558611) (lf 139650862661696) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841255) (lf 139103053766813) (lf 3326235)) (node (lf 8265006124671624773784) (lf 69823216672815) (lf 108203214755541699262988326) (lf 3473749))) (node (node (node (lf 92919001391241) (lf 12886007872) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 1679555) (lf 7449976913)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 3288702993) (lf 121510330785989) (lf 139104060407996)) (node (node (lf 8117288054694580748428) (lf 17047249022) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12416524441) (lf 140202833862871) (lf 3522857)) (node (lf 2751766563) (lf 140200551866543) (lf 7047274537) (lf 3277151))) (node (node (node (lf 1433745) (lf 16912449543) (lf 1433745) (lf 1433745)) (lf 11068532859376786292748) (lf 100344827939109294114897932) (lf 811091)) (node (node (lf 100615985504407) (lf 13087719478) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 1745049) (lf 3227907)) (node (node (lf 10805829783) (lf 15034122324) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 6778806307) (lf 3359035)) (node (lf 125905692565667) (lf 106115691389105) (lf 16040960235) (lf 3359083))))) (node (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 1026915284316102818) (lf 869299194305118368) (lf 16040943787)) (node (node (lf 1695919) (lf 92369177608216) (lf 1695919) (lf 1695919)) (lf 130304007577771) (lf 13758931085) (lf 2056403)) (node (node (lf 1253401) (lf 15033876534) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 6241869907) (lf 3350935)) (node (node (lf 14966579355) (lf 15034138710) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 15772459235) (lf 3309887))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 5704818693) (lf 68726792233005)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 663569) (lf 8389615723)) (node (node (lf 10268876937) (lf 139650460008506) (lf 10268876937) (lf 10268876937)) (lf 1499191) (lf 68725718605853) (lf 3277079)) (node (lf 123708011454623) (lf 69823350956091) (lf 1062977070778040516) (lf 3539273))) (node (node (node (lf 1368199) (lf 10201653272) (lf 1368199) (lf 1368199)) (lf 101716168335525) (lf 5436383241) (lf 8523735087)) (node (node (lf 1946329107) (lf 100066832859176) (lf 1946329107) (lf 1946329107)) (lf 8781505959783715651750) (lf 14698569875) (lf 2072701)) (node (node (lf 981871590655615122) (lf 14362001475) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 139103053717709) (lf 3277089)) (node (lf 2885984291) (lf 106115691405487) (lf 1071984270166999238) (lf 3424599))) (node (node (node (lf 9887797112474236461060) (lf 1695879) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 1794243) (lf 1657385143260479536)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (lf 91880723694654925561987088) (lf 12617996332616565440534) (lf 14093884496544902529086)) (node (node (lf 1302559) (lf 1835087) (lf 1302559) (lf 1302559)) (lf 11585104751532957909018) (lf 9371954918370892693662) (lf 3375405)) (node (lf 24741763391493) (lf 9371810785588751483038) (lf 15638257893) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 56627600613411) (lf 565315) (lf 8389501035)) (node (node (lf 2214731785) (lf 105563317338136) (lf 2214731785) (lf 2214731785)) (lf 130303739125901) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 18143619751945) (lf 139650191573046) (lf 18143619751945) (lf 18143619751945)) (lf 12550856883) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 15772442787) (lf 3440961))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 125908377247941) (lf 139104127590605)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 123159329751184) (lf 8523833435)) (node (node (lf 32437673631771) (lf 13893107776) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503578646) (lf 68725718491165) (lf 3424537)) (node (lf 106113677893777) (lf 69823350956079) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 1677795333) (lf 11275395112) (lf 1677795333) (lf 1677795333)) (lf 101716168335497) (lf 1477237857080344584) (lf 140203773485287)) (node (node (lf 1677893637) (lf 13087604776) (lf 1677893637) (lf 1677893637)) (lf 35737416622121) (lf 51132995510293) (lf 1711436586065690716)) (node (node (lf 10477894764999764770828) (lf 15301640259) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12953526455) (lf 9298167940976811344076) (lf 3260711)) (node (lf 15235063971) (lf 106115691372703) (lf 1071983720075411622) (lf 3359067))) (node (node (node (lf 95118293049477) (lf 14362402902) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 1679437) (lf 1007735)) (node (node (lf 47830836387863) (lf 15033794604) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 103367511432038389123694614) (lf 140204511707358)) (node (node (lf 6375612447) (lf 15435874383) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 15101321425) (lf 3178801)) (node (lf 55528088969221) (lf 1441187619047604256) (lf 128108541542568) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 1614019) (lf 8389501029)) (node (node (lf 5436219409) (lf 13892780056) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 778319) (lf 8523800631)) (node (node (lf 1261025489527685128) (lf 12482895930) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824083) (lf 14832853147) (lf 3211535)) (node (node (lf 35736342732817) (lf 17047486590) (lf 35736342732817) (lf 35736342732817)) (lf 139100905906333) (lf 13134568226422340206660) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 954875284410613892) (lf 1135037413930598604)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 5704933395) (lf 16980599019)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091763) (lf 123709890977949) (lf 3162395)) (node (lf 123708011454617) (lf 69823216705591) (lf 61029808136231) (lf 3375445))) (node (node (node (lf 2751668233) (lf 12482723847) (lf 2751668233) (lf 2751668233)) (lf 8560081976655523119240) (lf 876635) (lf 1144045712696787118)) (node (node (lf 5704425477) (lf 117659019165736) (lf 5704425477) (lf 5704425477)) (lf 26941055115281) (lf 12544200348022960848916) (lf 139105000063164)) (node (node (lf 88521223397517) (lf 16912449603) (lf 88521223397517) (lf 88521223397517)) (lf 106115288604825) (lf 12913288357382577569822) (lf 3424553)) (node (lf 8338730055520019054755) (lf 105015911309487) (lf 57731273498665) (lf 3162463))) (node (node (node (lf 9961593105864873607174) (lf 15301927012) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 6241755205) (lf 1007715)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 797232803100295312) (lf 1843415) (lf 1148555359906676926)) (node (node (lf 6375596055) (lf 17046683727) (lf 6375596055) (lf 6375596055)) (lf 138001260044443) (lf 1859683) (lf 3473719)) (node (lf 88255274378863047984037892) (lf 1441187619047604256) (lf 7449960547) (lf 3457383)))) (node (node (node (node (lf 2483134469) (lf 3539315) (lf 2483134469) (lf 2483134469)) (lf 88859811120685952352403462) (lf 1613893) (lf 8389500973)) (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488437388) (lf 1827023) (lf 1908921)) (node (node (lf 101715631349911) (lf 15033909306) (lf 101715631349911) (lf 101715631349911)) (lf 409620) (lf 9224371956933029675162) (lf 3326223)) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 13134568226422339960868) (lf 3408201))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (lf 10920940892388331929636) (lf 963883583311200390) (lf 8523735147)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14698586323) (lf 17114816731)) (node (node (lf 120407060603027) (lf 647235) (lf 120407060603027) (lf 120407060603027)) (lf 7010591510958326464662) (lf 139103322218709) (lf 3391773)) (node (lf 8265006124671624741008) (lf 96111964126363120197550110) (lf 108203214782563847118569510) (lf 3490133))) (node (node (node (lf 684626317392527492) (lf 1597575) (lf 684626317392527492) (lf 684626317392527492)) (lf 1400875) (lf 1794253) (lf 7449976881)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 14832804037) (lf 2089087)) (node (node (lf 8117414157133615939732) (lf 14227767375) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 140202833862815) (lf 3195179)) (node (lf 55528088969251) (lf 140200551866527) (lf 860261) (lf 3318163))) (node (node (node (lf 1302663) (lf 16912539772) (lf 1302663) (lf 1302663)) (lf 11068532859376786243596) (lf 14832771277) (lf 811059)) (node (node (lf 118209782161559) (lf 12214460470) (lf 118209782161559) (lf 118209782161559)) (lf 450611) (lf 1843353) (lf 3252619)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 7181492323) (lf 3391803)) (node (lf 95119098552453) (lf 106115691389089) (lf 15906726115) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec422c4b2783da17841224b25822e2c8e55783f895b715e42eb8a9f15b616623f3c82d0fcd2c8617f8330963f0d0c1278348944f0d141a182c1144d2c7633d867f0d9e2c6e12b8598963312cc21284d5162f28bc2cb4b158afe16044da4b1387420c1c1f789c715f12bf60258afc962319e42694b0f85fe0c72586c0ed01d22702585c1ed16130bfc1904b0784160d12566c42515992c1634084d296071f0c3a94b018d9e2bfe53684d295fb082c1214afb8d9627e433642238446281257cc0f10d3a0cba515c43d0b791dbe17982eb01110b9e173876f00ed1fae365859704af095c3f5473394561cca39ac6170d951cbe411872e8e1f1c3c39a4af78f1a0fca38bc71700ed2bd621e8af38af216e2578c41f089d2bbe35a82b315db261427d89968293061c0a44aeb8f1e1dd4553475980e20a72385c70b0eb12ba631a8ab895cf08ac1a04ae5890211fc36e4ae3938609123abc8230ead2b8612283f71387270c3ab47ab8f56116256fc2e100ae091408c89e58eb2204439847b993ca1ee256dca1f0ea92b362bc859685672b341594acb884a177c2cf49a986a60d0a159c6b50d6e1aec493895d12f20acc4ce830115b6035446189a90dba0e5c5654add8b3619f426a4adb8d6a1aec4e9892695b303544e94ad7884a286a159c2b30d6a1aec542892694a30d541a042b38d6a1aec493830112ba25e4528868503b216a42d685ed090e120c47081e511ea2b44159831e95ab015c08c4ad3914a13fc4cb42b3817e035406888c3114a0e5c14e829f02ca0acc0d482fa95a30e4c36e4acd8d761ad4493830112ba25e45668a50959f0d441a14acd8c5e18d44ce8acb93ae23d2564c5e90b512b1e06884d4958b0e540d586dd158712340b24ac18c6a1b7255fc62f0b512af61118340957710bc2d647ad8faa1c0622c87010f592ae6038829e956f08441d9832c956b0aec0e8827495671f8439949b98d0a161c4dc86d495630fbc557c9c30e5d2ab61c6826f05392aae18089d8955303fc1a24aa78d3608541964aa585b6187c551c6ab07421b2c550c9cd07e120ae01e803f06611f9e3f3882b0b3219dc3654a9f8bae085411f4a118cf619d45084a9d86f60de43628183028d2a6e10a85dd04812a6606883248f8720e43e14209861e0f141be4207840e001c1044a9780ee0f0c3c2c71b100a1e1254ac5ed04060962549c1810e47027c04440d98002036437c88250e452a4610184330b552a3e1d683f093c7278c3be4a8d938a20a2545c6050d212a262c385a6950f027c15c8088950b0c0418e4a83865e0cb40798219042e2702540c8270df529fe35286ca94fb17f432b82c5057e0dea0e0c697075a190c2ed89aa837b06f403d81c094f712cc2744a79889e024422446ed81a20c7c34084d48dd71bb433786ea94ef1ac41b24a758cea19ec3744a738cf60c72538c1ab035a24d2537c3230cf61a0436684d714db20bc3ddc8230f7529ae34b83b7065d29a633d86cc94cf298c044813b07b20df2531c26b14c5299625a852309ad1ea63d4845894c70f5c1bd47098e121ee426a4a6187ba0f7c0444a5f8aba1bca52ec26d0701296e35d86c113451ca639484590e0f1c1c3d84a31878e28c2521c37d070205fc5214a5985d2022252bc38f0db129561ed834294a7089c1eb833e94a31adc35c846c949f152c526c3950db1292e4f9882894930f4c1ea80889413096c0e6825c8fe328243f84a47878a0d0a522c317062a0052521c2bd011129062c285a6947f18c42d4473f905a1cfa51ec631111128ee35a86d494731b041c14a378d561b3212bc811106108860fc82e90442095a51ac22306220d12519c3d10de128c61e48088945f1fac40887bc945b089c1e6834694571f844194a29856e289e0bf80888e831c3c3a04a2584fe1da44054a2385da0222510c80b143f20b43f34a1d87960df250dc4b309a9286629686ce8ed320b43b449cf939e1f9a50bc6310dad1d7e413875e928b251400a4a1590d6258404447e990461fa248ac91510b20052509c6b50ddd16d62da86e68e9f20143a74a1193ce0fc2507c62f0b5a120c36e4a0d938a1d4a505c187028d282641c88088ee3044c3b888390e55281e03b84590e2e209c3d44a0586820d140c4810494071a2c26d85aa9403152c36c49ff8d6a1b5a4fec5e70d4127ee4e683f893f3272c40549f793e620224f3c6e7106f279c41b47f590461fd23bdc70f0ef527d62f685a893e720e441b49f18fea208c41e49ef8c86199a4f6c19507f127ae41e877590461dd24f4c83d0f8f208c3e344bf897e1a424f3c8390f152796416872c902b1a0c366881513c720e441449e18a5a1b324efc8150d05277634d85bb0cfe0cc24edc06b053d1c7e03b87070e3d27660f2831c93af07cc18e49d5883e13523dfc1ed06391c3638687be93a70c0418f49d1939a0fca4e7c82d0f1927363c689cb905a20aa4e4c8390fe1271e3c589c590721dc24e1c8230f1d270600080770df6209c38b46ff80021bf637f86fc937f20443f549bd85fe0c7a3cac70f0f2926ee41687b8937314d42a0846c936f01ec03e83e4936b000422c86fd10421eaa4d9c6ab0d951dbe38a88250edd26c61c5836f053526be0d881a3011126b6490891b084a1342234c469002926ae10a85bb0cfe0cb24d4c53d0a9a11b24d3c2190c8a16ea4d2c2db07e1) (q (ReplayFast.packedGroup 6 0x22645d1880511092ea617083f09747225c1cb8564973f186c56547fd974e2e7a2b2cba71745106636c86dd0d0a1a1c35186b50d6e1ae4577860b0c6a18c42b28ba70831159624f849b09e715d44b444198d2e0e8400880130fbe0b842f08ba908321a5c1838a6b15f22a9c19680e70ffe1ff410584f709e6173c2b280830cad2ea63bb87750fee20f433686e9094615442ba80148ec717e4133c0010ec6099a5d3c6d90dba1adc35c863500112e9616a83f097471b6436e86b70d7218d45d0c013002220425cfc6d90dba1adc35c8635122b004c00889148fc3004c00887e0973b1b6436e86b70d7218d43a4c0130e912e6e108820d16192e663bc87cb09d5076e10681db04812e5e2f38585172b16ac2d48b93890a017a557caaf02310bde03d82f696e71a5c196464f8c9e171a533c8d1119a2702522c38b00d60a5251cc99103c628764a5896710e227024aec2d30c1e281a4acc38b13b52556327858b0c1125461e28385069a100c3b780fd171925361778357080525261368b810025251618b8b73002124ae362851e91fb161c34848cf861e0f6c51c48b3862e0c54233489386060c1437f448791262df414d848709c1224e244848509c121fe09d83d906f121be18783db10d71b041bd48678d82287242fc38505d60bcc41c484b8c2e236a41cca31011204ec1bc482d8a2e1b140a2c145104f0c541c04825914e07b445e482385fe0cba410c2ff065905163628467028a0c5c1c04145828a119a40fc96104da09bc004874980222062347c68f062a1be620b84e083ef1be437f87490f56188c0fb481d8716291240dc38b14cd00564398014902f21fc40b4811908e2042407c855101d200642e8800903321ac4a247ff90de1ffa3fec87b0ff91f8642587e08fbf21dc3ef47d791061f5a3c4c84f0f1111b6433846c8833012420c443f893a10fa236c85f08d9004e009846c801300242364011802211b200ac94d0029205e4ac80149023224c00a480f91fa0052400c92b00291ffe4a480148ffb255400a47e1916600523efc95100291f5e4ae80148f13233c00a446788ce005220cc4190029106e20d801488bb117400a4417882e005220ec41d00291c163c487048e7b1e2439e47138f121c4a22cc7df08b101de3ef807680031f7c000474d90421d323d4c8270f511bee41386fa8e2b209438a4737904a1cda3cbc8250fad02be3cb80ae8ebb1e5c3ae476d8f2e1db23dac8230f691e8641187a08f6720b43d94721905a1c823bfc82d0efd1c763f0871c8e331f8438c47cb8fc21f2a3d2c7e10f491fde408880e8fc720443fb47a390221e8a3d7c8390f5d143e41c850e8d07206c34147d1903a1a0a3e7c81f0d051ed640c86828f67205c34145fb900217ea3d7c7fd0bf51c863ff85fa8b071f8c2c1450f8f9e143a38ec7d10a1d11f63d9847c8e331ed423e44598f5e1162057c721015d01de38e80768e2b1c5403b47038e3201da000c70300011c163828000972317f432b4a838d322a0a522c46714892c3601e8b0c95bf179456f4a67861e299a58ac415162929f62508a7c937310744dc4ac58a9a2b125c6c30f0685269e34d89a6955b18b45564a63861e298a529c30f14a529ae1838a6a843f00fc10f421b807e086a07bc03d01ed087601f821c8b0710542c1464d893219322abc4970aad10b6207842c95270f6c5c64a8789422a1a21bc49f1525017e20b84368087010c02f44ad893612b2257c49b095d12ae24d84aa820b01140824235808e08d2119c0470465195625086548463011c1184237808e08da2b2c49f0ac9132620d84c8886b105c21a4439882e10e2329c4a10ca5195e25086568cb3128432c4591883a16422b4c49f0ad1158e24f85628acf127c2b3443f883210fa030c04300c12d0615f8b40971f190c2bc85ba95030f44205437f86fe01da392c00115021c925c6c6c10ded2e2e182830303d61bfa38dc6e70cce0b44372866702f20b8c1dfc71b077d1bee37d8000971320d41b387838f2e1e0a3bec8390ef928a604f8a28970f0d0408f8348970b19fc2cc49df9072277a5c1c26d06f52e06361837a8ecb035c39cc1370dfb000437e87388e0f099c22c87070ec9040e081834296ff1a2437945158a2a14443794b05960a0c7a5bec48909160a6a5bdc045008e0d225bcc68906812bfe57f86cc867f2d0c044830f008a011c19f4b4392322d0a5bbc30f07162dca5bac30f16e71b0c137837a96e3221c0f6889e96df15542a98a0696db01dc38a88250e852dae10085ae96d3193c378480581aa0c7a3c2c6a50d991c6e3c2807686ff201438d437986fe1a241bc4b6783da23c25b2c4890a9d2d8e17f8aa6948b145c5b1815b00de29125b1c5150a2e0df25b0c06b02b52d7e1c283cb08112d7625984d296b7128424e85cc96b3039c1a34b57879e0f340444b5583e6079446d4b5385fe27625a8c0d511092d3e17a8a228c0b1bd437984a10d1218141a0822b0ca92d361f083e301112d2e3388598969312cc2754b4788d6153a5a2c5850b8d2d0e42c80889683181c1384b3f83f209b414a4b3d84da075a59dc30106452ce635286e8966f01ac0d481648df3209437c80008f3320843cc4b3581ce13aa599c58d0d210cde34483370de128b61a58a2c9663263c34e890e965f0bbc2024b2d939220a2595c9c90ea52ca6065831e8f63) (ReplayFast.packedGroup 6 0x26fc41886ca8e3f0d3c1e88a810ede0bac2af86f50de61af432a42d78d9627e433241e78d3210f430f8c7b0d9631fc25184a5094e20a433e84b90aea1f0c4e485bd0b721544109863d0e3e13b20edc0570bba1a6c10a8a9b03b60cc412181e705ae2c32642c5cb0b8e0b0c1184c838b2e19f4268473d86ca0d9c2fa81370e7a1ec2640c0cd032a2b52634c4b50a4631a43664b938bce2e4a63fc61f18f631f636584a3105215d43e1855109c931ee30f82d915f52e6634d84b3087a03c45cc8330972716142e585c70ca208c400381cd17be2e4c2d54c7991de0e4445d4c77932631d627b898a98e7124c24a8c39179a11424f6c2e113d917de2fb89de98e31e844174c6f85e61032636c34f07a2101a631c34f16ae101a062c0570c2e1094365882f10621e843dd87e90fee113c2298c450b3e318c2cb8c550082104425281ef0cfa134426a8523018931ae18383b7154e27ac5ed43b5876a0ecc3814c69905e1eec26849db85e6276a25bc4b709a9317e62c8c5e98cf0e941f9816906cd31960b5811498c715ec2cb4ab7860e2ada630c67d0b79190616886408afb1eac2be86fe98bf3174503819307620fca62ec2cf075e0fc262dc1dd0df5316616f87ad83320fe2298c7ad0a61315e1e8834286d714a430e86c882e305d40b8836a905720ac4294c55892612643324c458afa31125cdc32d17360cba629c1990e05314612281c5048530fe61f85c88c8319043334c099812090a062c0c51369183630c860d0b2a1ec438284b7018a135240bc975002600240088816989f15443744c4d874e2ea23a4c9610e912e8635c86b7112e00245d04c4b81ce2c1a624c2d905c2239a5fec39317f9311e44987aa988b077c2cc4c4386060c140f586ff17e13106028819902312e8644b86b70d722e8261fc20b187b076411f47d59852134c61a87d498771bec37f87170c821eaa610cc21060e23ea61cc493093219aa61bc41b083a1a4261ac4d308ee13523eac7010faa14ca619c413081e1352618c193074a0fca617c2cf07460fc2616c6310db530ae0c98177022530a625a850509a5309e0b6816f0dd130965b6819c9847126424b86e49843104c20a89de86370c6c6104c1f91a6307a3a7c6b10d2e0e8418383f30f1627143be89f314d60cb453b8367177e1ba437380e901da0abc0e5850b026e08743a7873a9843232446a8bad110d307e004801300221e22222c669088a199a5dfc3a717b52ebe1c98bbe86370c6c5d74c1d975a228a60dc74d043d306632186930dc9305e05980e2982b18342bd85989827107c2474c11810601ec17d4c0f93ee199a5cec6b70c521b6a38fc7b101de1c7a18dc31b12362e7444c474980121d225cecb9d155623aa5cec961173a0e5c606c8b70a03032c4e9431b86361402605c59b0fda1c341908681158d2fe61a78bbf881a101c1e7876e8a0314045fc8bbf153207945d688e49813082c0738348980f0d3c3504bb9925e2ee25dfc0d11812301c36e87fd0c5a18d41808bbf03da0c82603c393180d30263188ad1180f2eb448847e180121f825b3c1e516cd301601e803b02292fe617080d1175a2ff45fc88ad032a2c8e5918ad498072484600c1ed15312ffe0f6832497fb23945fdc1e515312fe61cb87fc97ef03ac37f4bf583ca2ec25acc39f04162d625f9c1e506492fc61d783b10e05175e2bc85d70b312fbe21e8699101220343e187a109ca2f3c2284bed8c8610f434c84b30f4e1f343fd8451089e139427585b9094a109c2a980eb16292fae058810497d3065445d4be79202004c0048011101d2f963e1872a97c7288433340b981721a425f0c2c104652f7e2c285e70b512f6e3588bc09653171c2e582c30cad1406446888b17a614045b88a84947b032406b89b48a03226c51e888f0aca0d3c44486a113fa079416c85d11142140421e8b29114a0acc1e88a810daa2f7c3784b298d3212cc358864317b6128c2ba855113d31b944f484e4947b0c041708b290b0a179c54281d903ca28f42d44bdf8c522f7615c865497b70c0435886430cd620244f98bc106460e7c06a8407072a22125ecc4250b352f5e3058bd6965322845ea82b30daa18c45944bd78c76199a5eac6b1074e20de1f8883717812f4e27b889c97a316142f38a3e979f1544251857497831a4c32186e686370c6c4c188a3178224925e6c7a1101910662bc85bc8637106418d8911123622345d988e505fe03445e5c1e5064124560048914979313dc48f4bb387261ff25d8c05717910c6e183841917662ec41db8aef0db22f044988bc311d60e5418d4bbd91da297c4774bb197622ef218dc8b703ca032c18d4bc98bca09125d8c30717822f0c47581e517621dcc57c8bc792f62f1627b897c976325843bf831b1762032c45b4bc392c20e4c5cecba717392f061838baa977f1b6435c896d174e004c00887de977b0c1c5d58930977724cc27b89349773004c008800910012ede34b82110c8e0cb45dac9eb0dcd2ece447856511120c1c4ec4bb1872a1b7436c86a30d6e1ae41b3812d02be0584015848d0022038a2b2c8970726159220cc419175f260c4518925175b03444e9441985fe106448d8bab11192e8e17f8baa8ffb24643fe441985fe10645948bab13b223aa594c9d91111106617f8ba308322eac59488b69757034418f441997460e5c20c4ba385fe))) (q (q (ReplayFast.packedGroup 6 0x11242dc89c90f3933361008bde99970ebc16983f699931abc5034cc58cfa16e2660c58b0d21175e0f685d6997b172c0e68c84996f00d402f4cb18bd61a8264cc3f7138e208a631c5510ddd1e6e382879a98070bfc3df47fd8ffa239218dc31b123d2ff61e9865494470d645f68c6316ae0684511840497db06bc17ac2f508192ece25984d314f3139448ac9bb0f890c6e53c86a117fa248427b891d09f6246c2e884ff111a10945f68bfd12420c6c48a8bb30c3623925d9c91917660e4c2a08535196e1b5a5fec4fb12360c6c64c8c030bda23245fe8cb0980713ec48d831b180e331447b4a7989f6246c18d835b06b20d3c44688c911ee03445fe8b0b1932248248ac4fb12360c6c53c8c99124224541ad8359111a3004464491592321ae435b89150a8229e436e8c991242182c27d891b0d4213dc2e8891d09fe22342128bed8216248c2f58bed119129e627d891b06360e5445680d514f21a8427b891d09fe223465e8c03119132f62e885ed0bd633044904c0389f6246c5fe831a94f313ec48d831b06b60d644468bfd119126b616c8bb0863726b465e86a109fe223466288f706a623246018cbd198a23dc350835311920c6c3188a7911c9331e2128bec998b13fc5d1888c821717540854cc3945e134265ec4fb1236174465e89230bce17ac49088c909fe10945f6888c997b0c6c27d891b09ee24742e8860b0216248431885ed11ca23245fd8cb0821710f434c84b30af2109458c85970fca1fb43e187a509d6113c0858cb094f307944ec8a9914f132ee06a8324996f18b448a4cb58b3e1fbc3ae8bb086370c6c4d6c4fb12350c6e18d89ad12212fb60688bec94f3223417f835511ed26b665e8cb51242246427b891d096613fc4468425135a1b5435c82b30d6e24542378ac7084a13dc48e84b30ba2215c48989170f821c3c53c8923196e32ec4564a798f7a26fc3d187b713921f0c34a8579087a165c27285b914f217cc3258b6e935b13dc48e85d1124214842a289ad115a1f04066870f196e330632e8922997b24843508cbd196932fe0ca84d30f731ee40894cbd89ee24746588425197622b4066819514361f043878c8102262324078835311ed32ee1cb88e5197307cc54c49ad8966132c4d64cb78bd6232427f8c81111932d648c86d70dba1ae435b854112290c6e27d891b063623242f686a109fe0d4c4468cb3974623da18dc31b196313fc4464aeb85c20eb45758a8e8637244408384cb0472326448c89b90d8e32c44568545072e239406881e515be063c18d4cb1819a06546408adf0e5a07644dd85ad195f107c3764cad89d22f940894cab934e2c32654c25504b202740214ca797ca13aa652c6b50d21328e24185ae99431f2c3fc4c9f93d62f0264cc919193e1ae435b8c99122a150436e4c9f8db21b5c29a8c98993b0b845d84a9b95361bba64dc1fd040a11a264cc9190c5218bc48a4c978b0a172a571cae307f132563da882e99271fdc3c84c91939a1b2a557c2c105870b0c378401b819e0c941fc801b155d302e15d8c0a9913033c64481190e5a26ec1908025158d323e0fa83209913006c1904b83862a2e0a63dc317027a0df2621c0d51379302e0e88270841f17440668995041e237c2f585ed133e266c32e8c0a98770bfc1d6832e8cbb10942bc8699087a2c6450d87b70f7a27243d185b90cba11225f7c78b0f1e1e444e4872f0fee16e408c84430cd52f3e3c68ab393761bb23c9cc810e5e1e3c4f6420f932a17445f7899b0bce267c1078ab30f4a1c343e58057019a2b540c78c0b0d3212cc21e8b5d08a213942908bce841f2fbc4cd80570bce267c4ca80cd0ba21e4c4f6893b041e045407384f7131a03c4486834f175a2494523c30f148d083e4b9895710fa083c605c4f71319083e39689bb0e561f0c38780cd0d3212cc21e8b5d143630d45a48525084e03ac58a820e97df03342e8842517db07b45f6867f06412fb60f68c0a9733085455385bf13f71f8c3bb48598cf61b9a38fc4b9097626d2185c3110626105a184c0ef01d627020f3c30906161bea0edc9fb0da10316446891b122e244c42b85d100ae076c49386a5018a185c30e860f1242179c49186430d26247c06884f7123a12cc5f6843d13d215542a987a90f6231ec16882e30e2d031635280570ba2031449085e71246247c64486930c8612cc21e8bef13d22f3c33240c58d4a03120edc91b111a310c48880570ba2245c4898857123e13dc48e84b3191e24842f389230d322fbc34f871f11ca187c16c81e70cce19ec35186770d5218ec322820f14661dec3ae81db11ed1c7e491891910b21c7c47b821505fe2e620f3c91f09ee247425989171226215c0688b011876079c29682c911ca22b41c8840c991f185c062867701a22c62646c1ed0b31310e2e8891b180224842f389231886322e33d8baa9887015c48f82e1122e244c42b8c3b124e322c3ca875d18b20fc45d88c431755322e48b885717da322627b891c990f29fc63ec9f90ccd30ee068891f122e244c42b86df09ee24742598699087a30ec30e860f18fa148c63fc6cd14da2d7263ec4b301a21ea43d887d918f61f345a484e501de155a63dc0570eba1c3c5d88c51022a07ac0758704987731f457d420f887a015c3d387cd0ff6113c2288b490b7a16e42138421094e03ac077820f18752a6e31d85b89503) (ReplayFast.packedGroup 6 0x365e4bc80091b2d07460e88232997f2be43bd87ce953714b465f4a959536135211bc05b152a097415a82369b3309bc1c04d178c5a1b5a630c3311a2e1ddc27587e318c1316e18f831d01a6316a68dc2151a3510a621481f50b35346e2ee8d1a9b2f25e400980110fad01a630b8d00806b01a4002803500520a24140828b06fa028c2478159028d36562ec843d1989364e04a80930cd133163e189c9198a13aa6c8c22b192d363e318829e9b1b0f141878340992f17a464b4d8b8d6e18a436b49d58aee19f44ea85aa97872f0c475457d83c615f26c3c3c50d76361a502cd6b140933562c285c7165211842fe8cd49b130c3c11383d70681361e1c4830f0412060c1a14d85872a153436e4d8383e6186c6a34a23872a288a597c393165d0bb6202840705da34725edc5770416172a525ca4b17b510662ea84188447003c1114d81871604f40b14d7f8baa15e45154189868a06241a04d7d8d820f6c3784d7b89d617ee3e587d084c718f413185fa9af313243484d198ae215bc05143358d36346419a4c6389da18ec6314d77819a19726bac20f130535ce0228047068d35c6189810499071b3c41787bb0fd2320a6b7c1f3064535b633786ca9abb2a442198d5d0b0e152429d80089ad7011402383449ad3060c4674d67844e0f841a04d658d3219dc33c85bd194213aa6b1c6990c2e15e42de87f30ff2272c3e586cb0cf213aa6b0c61715023522111c3110445357e178805903fe097255ec3111579357654880e10d1613826adcc6109d51fc63f88666951b2a343644d598c3e29fa0c1c0b70305192e34983af0c961b9a659c6a50c2e32ca6abc5d31aab185c64342f985f209726a9c0cd0a5a2bfa6a8c93105b623aa6a7c6170c8235226a6ca1f1a8d352e20182c71a39352630b8d478af2174c2cc4d458942127c3774d4383021bca6a0c643130134fe41489c91a7b15e42e985ba8e770dfc39d8a07026e1acc1b341838306041269dc55b0d7e1bca69cc52d16b9096646c8c011321027612a809d04b134de06a80cb113110fe024843e95172a2c32b4add9376287c56e48b593960c7433d86ce8fc322d43f045a7861e16142f385cb1652171c11686c30bfa181c3488bdf0b4e0e0c05d80350835313e35286950c2e177c607863f0c8e1b2c6798829094a129c4f98b6f0dd11c8e3fa883d0ff21f2c34a84e50cf21b920bdc17b0e45147e2588679189e147a69ac6bb0d8a205a699c2bd0582075a698c63113fd0c6600983189a5f238c0f288c686330044004846d063230da696c1ed060a030c19046138d4e184c365459589aa19f42cb457d8b2a183425a84d48af715ec2be4d0d8c8616ea293c5271a1934ae0f98625063a34a633d86ca9a4f19441e986f09a4b0ac43264d2383c607d444986fb1a43031c18f4d1f83c61bfa68ec1af0342022218dc3d1080e101418d8a8697fb144428a8bfd0ddd185635386150d9532ce2e98d1296ff06cc206464184ae29fa062c64116fe0314659447b85fe1a5c3528af9137a1dcc3ba80cb139620f453f86cd16721b9c282847b0be614c24aec2e50c3a25723ecc7d90aad0846108820d1381346e34d80f1087a345c27586810cfa0cc468cc9fb0b79345e34d87cd0f921dec3f183310cfe16f268ac69b01e210f45a44c0f981e1b9a689cbc10c86303a11dc2ff0f2a1dec11d83f0976b1a5c2e585c7041618ec5da88209a2327cc5e04d0f86ba331a686c6a90d99342e30e86d084770cb411d831c9a13182c5ef4bd797be2f5c2e44cdd8bca090a5fbc6170b3d2dfe5bf888c9793190c6754aeb875a2bac32182e114212dfe27f891e95371f8c3de49f99392154454d491d81960c9248bc325063a033c44948c98e2e1c0c37d889301860c7a42bc61703da2c9c3aa8a1f0e632e1418e40c5818a190648d84fb123d0c6e0be818116fd042e0d781a116ae3372062cbc90636249448f84ff111a33bc18d89250216248468388c9123a247c27f888d122e244c42b83270c82244460384cb0a4214b445681b30189190602b80d10bca33bc291852915322fdc398811503ba07ac3d58c410612183c67b89f90c81341e1a98cc78bda1a825fbc0d10bca015c54c8731022a07740f58bf682172f242ef831b124a185c48e891f09fe223466388c9021634161a98cb099df0344677882f0f762c12677ca6917551cc6170872d0e621cbc4e5870b0f1e33bc1218c5907f20fc41568193152d340e30b85988217042c4914d0183da167c5398a8099ff17840f6823e99fb12e42a986950c8610f44f44cfb875e0ec45034cf78c1e33da67cc2d312ba281c67bc6a70d95273e323863f140d009e013803104b10fd64e783f499eb17ac2e64cf38c2e177c57d4cf1863e2e2c1924cef8d4a29fc366836b0c1e148c62f4c8d8c2e3232676cbc10c2e292c53f4bcd80aa129c6738bcd0cd533ae5e089f10b7d2cb630b8af5165a29fa674c0a701ed339e2ec843d08a12bce2e986930c862bca5c7c5d3171d33960f6859e95eb1a543218af4991b15e46464ce394fe0eb44e84ce18c86321a5bfcb7f0685337e188822d069131b61a78c6d07a2068466ec76f0809336e02f862f0906336636d86850b511dc63b8882299af2f0433b85b899ab2f7c65bccb70b4d1c5638a871100cd33363188ccc99a7076454c4b0785fa2c1a664c6ad1991334625984e4999f)) (q (ReplayFast.packedGroup 6 0x237c2bc85e100c2260c6f487e517b137a61c58b2d04da0a740ec829b0592003400388b303fa266c0fc88df10be24ec18a84af1346283448686930c86255c43e81cf139227cc69e8bc10dd6084c35186ad10361824045801308de2dbc545c98d09ee2652506c3ad141912be3608a8a8573267c16482b90cb212bc545c86f06f624341cf8a0c895f1b0c3608656887337941c58b2d04da0a740fc88df001a0a6c00388b303fa266c03089831802228c21c80a109fe12ba21ccde507162cb4136829d03f2237c0068007116607f44cd80611306300445184390536073418a8a8b091e004c4a488270c9e28a40c28dc702ca0d5408e8344951737941c5800d000e22cc5458de9129137ae15c8656951737941c58b2d04da0a740fc88df001a001c45981fd133601844c18c0111460a6c42f81cf039a0c5400782b705f601ec5458dc70c9e004c6f4c54313292a2e4378a9f099210fc54585ce9bcf30044474de587161aec36b4aa9955226426f1cc0111492aa646c897d1802227254fc3551551283654f8a0d16c5378611f8599041615dc0eb4c1b98362fc2392c0d701921c946744ddf933a1f9c49e4ddd9396376e58586c91baf02fc29081648fcf17845d487e70f192cb6006800711660e2c0388b2d12912cf61128b3c9aab0b243218d5494b3003459f82f114b1375614d82950c1607642cc4d139a26313c49e4dd38d762802689c6a51782344c41d82e1143e352449b4dcd91b6237c4708d4f11b935de49c8c8d926e23e46bb8c8c82ab24ec170815499332664585890a897b236c4708cb311b9018627d806083fb07f425e829c989f2ea43c5878d13e6287c646899d15b71a945e0406189fa01822d2cdc90b4a2aec17088de95770c7417f8b1d121116960aa848787e222d43c6415591be24344cd8adb133d01861c5800d000e22cc030894917061a1455d831509ea09b41bc81830d0e04ec0aa80710d821a8c6e98935090e16946274abb83fa18cc55d4c4f932e241c1d68c4e8b4b0d0c66f834906a623640e6829d097a26544c8899303da3582243c06107162e0c13683790d0e003400388b3129204ec0aa893500e20b2459f83ff85c223620aac76f090e0554204406184da0034030885f126a0e2c596826d07fe0a740fe81d900c2003451485a5030a0adc04482f105920e7c27a8dd319320f6c1f8878f0eae0c7417f88c71762222a64cc39f189d0ffe030800d04da0b241cf84f51ba6001c459838b097a0ffc4378c4f90e2252c4b38997132a2644627898687ff003400388b3097a01845968a290b4a061415b808905e20ffa5f5c5e50bbe236a2d2c26d001a001c459838b02c2209c2a48012897b18ac6e643ff93222364601890684430bfc57c4061965a0e7c18a826d001a001c459838b04420ffc030829b052a16940e681cf0bde375c0098549090a376c240807d00f6028c68e8beb0d22375425e83db130e063c46c889d120e24d4078869d05c232625f5c3150d0e1b0427083e909ea1a7c5f583449bb728c45308dd506e605840bf81be9bab1a4453e8dd49bb310fc2e74dd78d8617f43488dd58b9e12f421f4b2d84da003400388b307160c54038806b002628c4530858f104e1b0c0c2881b07d234cc16282930c110ffe136800d000e22cc1c5831503f22cfc52280710026163c4138d3316590886136800d000e22cc1c583ff03f22cfc52280710086004c1108827165b061404443ff9ba609b4006838b07fe21bc43f83c507ae022452281d9039a07f40e784f5087e172c46c8dc91baa2cb44ca4dd5931a26244c58d4f131d2cb649a8dd5132e2cb44c84dd5933222841708dcf80ae215a1ffc00700c209b4006838b0d420d7c1ff8dce9ba7003400388b307161aec2a586db1ba318d431680129b9f28c403580a3053612042554dcd8c66004a6e5c90913322bac49b4dc7856e371a6e4cdc90bc2176c4cc4dc991b6174c46e4d7785fe35dc5534dc790be0fa26e2c827002532d6447893b126e232c2f186171969370e27c843e9b831ad46dfc6d709121b626dec3b716e52d1e2308b469b77272c534831e94bb034c44948b38716050436288b314b915f60688c8f0afa0c823a5c0d109a5087e3a5821e90d70f2c4354db9878e0de26dbc64317c536d60f888929b67222c60089029b6305040b04c83884a320a6d7c75d0489209e36188269b5b09ac14a4dab8d8a36a60a0837c970318045c04da7886a00da6d2c99d075a242263fc52d18fd368e0f581dd0dfd2db65b6819a9b4318fc3ea4d9f9a3626326cec39f07421bcc36080c4967b0c542c681f91679366e1c5837c9aef1dec3f74c3b8d2e30ea6b1c14102c524ae0a0892a9867174c6b147d598661f5254dc0cd15352f361718bcc90af178442b4bfd8d7e2ff238dcc230e3533e61728cf897df17645f747d5892e1f52630c69d18c12f362f28bcc8a3f19cc28f4cdb99b610e25fec46b17f9042e1c8810a939f12644e74211807e08424d5c69b13550c2601e830897331a6c5cc4b6f892e2dba4f4c69513d1331634c8cc499fb174c6bb4c8d8bb63232636c39118d931a63578cfc8e3f104c38f465d8bb2197241cc3871071299e4268a6692930c544a44a279ad6289a111c00d04452bd62e98af4959b1aa4634468f862e1a3a4edc5d5159925561c889da8c9f1af44aa458b8b16193a69ac6c31a69) (ReplayFast.packedGroup 6 0x299a08fc38b04da003408f83150b1a08b40eb829100c2001c4598b2d03fa0764437842b167a05541eb83f512fe24dc4ce8a99113e0d5454f8341087e26241cf85cf0d2a18ec243c6a513ce2ea21ebc84b07ad047e1368b2d07160a6c305800d000e22cc18a858d045a075c59e806103fa0764437842b02aa047c54f83d7090e24c4327897e890f2cf41c5826d10de0c542c6822d03ae076414d860b07ae2ccc54c889e87af236c46a88e10c822b2a08fc4870b920c54136858d071621fc0308b2d001a001c459800f09921a4408f83d706e602240b181a901c5047e116800f19be0d0408f81048b9309b4006800711660e2c5be81591b89121e18a838b001a001c459826d165a2cf4116858d00c217245be8013053617f42e7882b0e3a121c46a80d1110d121e596838b001a001c459826d16fa25241cf829b0a42182c243471d967a0e2c0068007116609b459681fd053617245be83150b1a08b40eb806102aa25241cf85210c16076438e8487862a09b42c6822d03ae07641c5842b02aa003400388b3165a07f4506893705c2121a38ec8db11aa109453745c98716001c13683150b1a08b4596829b10de0184007816102ca038c38e837314fa1722415c355068a03fc21f471d845a337c08d834088570184596826d001a001c459838b001e217c52d842b078a25444a480e316fa0592215c26d165a0e2c0068b3d10be0a540ec842b0e3a2c24463471d885609b4596838b001a001c45981fd00c2217c14a8b9103b22dfc1ad8b091b662422215c31504da2cb41c5800d000e22cc0fe806102aa2cf442f8b91196a296c43581c3017e05945be8013129217c4518808b0e3a10ac46a80d11822221a38ec97f01a2304444f442b873e0e2c108890301a23044445421188560bfc2f080bf02ca148414a81d90536182c3648ddd105e1dcc405883b0fd231545fb8dd5081e008c33884af17360cbc45280a70dd205dc108442b85fe178405f815b025a0594290829503b20a6c305814b020e1b246ee882f10661dcc40587e918aa2fdc6ea840f004619c433e84af10560cbc05380d90e0a084421581770e3a1ec265ac38b10d61a8c352837b133a23844c283c5121e2c2c06888a518230d6c5bf4b9194b600340308007001e09b41c58b2d10be22cc0aa86c7155205940718951167a07f45c84c0f8956028a5c8c0bf11b226445858906969720ec3734aa996fa153a52dc38b001a001c459826d167a2cb40fe8061036606ac5544a0d965a01840aa81d9039e0e2c0068007116609b41fa82911666182c18a8a5b0d820dec1cf81d9141a13dc3f38934941b003c5064a5b8716296c1c5864f126224f447c86a515961fa44178b0b0d9202fc2908a7102c92cce305826d07160c5443781ad14b60d5454f8341087e0f5c5c885ce94b7193c6f389308c9f178413687e7073e2e0c35186cb0f7e20bc33f87e91ba9172654f8dd887eb01841c5800d000e22cc1368b2d02aa0a6c42f83f504da21bc0ec81cf03fa0a6c2f08617059207e436383150b9237ac2e7843f153e193c3f3839f17061a8c36587bf147b20bc33f87e90b31193e49884251969172643785e10c2e1b0c5ba8609073e18ec6ef86670d4a202c6078a1f16950fd60fc826d165a0e2c14d800d10be30441fa843984da2cb41c5829b001a001c45980131292193c6e343f584da2cb41c5829b00c2073c0aa846108721b041fa443983860c541c5826d00c205540ec800d165a0a6c42f846f0872185c1bd839f14521f9c49888f90b922b2a506c4c91665172630b87e9105e376a21cc6170d461aa4353837b073e1f9c498885b125a24a447c8a3d16150fd66f585c90ba21efc17f890305731094034415580c20e2c0068007116609b459681fd057237444c1899b08722cfc46f81551bda0d6c5bf8994835b0d3c6c6415587160c5413681ad02aa0dec006800711660ae46e88b2d08720a540ec8b3f03fa01844c1860b031e0e7c46f893b05c2266c1fa8aca82ab0e2c18a826d035a003400388b3057237445968439167e237c14a81cf039a076403089830c1607f452d8b7d0026153c2fe8a0d10de055437785cf0aba10fa506c8df12760b844cd89a31a9a267c6db85cf141a034421f84f9114536de2e7843f18022a7c4514d4d8bc236dc2eb4a5b87160c5413681ad165a10e414a81cf039a2cfc006800711660ae46e881fd00c2003c0b280bf01c6283454f8d78941b237c4cd8b0b121906b6006800711660ae46e8826d07162cb421c8061001e34d45be81ad02ca038c27f8994835b0e2c5968061001a001c45982b91ba209b421c8b3f11be07f44cd89831bda06b44ca4439800e0e2c00688b304da2cb40fe82b91ba2182c18a885f052210e446f8a5902760de41c08a291a6a27be2448160887324ec164899b071610e2257c67f0ce20cb221cc5e104da0c540f68439141a08fc6f0820b0fd2075c406858d133e12bc4f789a2941b07b43a98755138a287c2eb8599133e15dc33881d7041608b4410890c887307b41368315073e2e0c3428a5b03ae0eb4105890d19fe08b43aa8d4d133d0ae6030838b001a001c459826d165a07f418a829d053607640e681f90592217c6f289831336237c49d8439133e0ae425789a3141a24346f4839f06820d546f6cc01114537a60068007116609b41c58b2d053a07640fe899b03f2)))) (q (q (ReplayFast.packedGroup 6 0xb1e025811701ce2c7a148c2ff075a2dca12ac2d503ca09ea108c35304a907f654789cd14fd070e2c481c283f7151436c41f985b6186c6c185d317c5073e1c38bed14620bb20e1c1fb13e9062627a843e82f706246c48088824b13dc21f411f8522018208dc175022501860aa838b04da070c437800d165a047c43f84610ca6049408d82c9039e0e7c5c186a306f2001c45981fd14b237241938061062a0d84163821102f61484244829d039a0d041aa81f902da1b3441a88310eba1fdc1928245047e30e408781d70076023c1568a971a9e2282108c26d0716001c59681c310de21fc52c811f023601842308653024a073c1cf8b830d0a0c5400781d9053a0fd4244809f02ca084407142c791c2236c6aa88dc84230d5408e8b8c82f71b1c6e682c9073e003410887e702f60ad45c34211800e003c07181f9031e05920fcc58f064a0fe43c689cb0d96185c0ebc97f01a2227a08dc38b001a09b4596811f038621fc0e7839f08c221bc329812514b205543638061000e22cc0fe8315052a2df40ec81cd1b9a0d041a482c7023605944d7893504da0a540ec829b0c16193c4c8411b800e003c08d80e2839f0e2c596826d038621fc52c886f023e11840aa800d000e22cc0fe8653024a1b1c1c581d71b9a073c305829b059210e449b8939196624f20ebc38b03b20a5425e882b0421073e6e486c71b9a0ccc0e74125878a04920e7cd131271070e08f846102aa0e2c0068007116609b459681fd062a070c42f886b052a2df40ec8653024a0e7c51881af02ca02fc58489e512110496136838b165a003442f8295039a047c14d848116fa0184003800f1a960b1c41c8d1d0146059409280e28387047c0aa838b001a001c459826d165a07f40e1859f0b4a28a40e781f914b20a7409d89ee839f00342cf838b165a001c459826d03fa055408f81c30b4a28a4463838b04da075c0e7829d0912059405f89bc8b4b09b459f8295039e075a2cfc1c302aa1b1c1c5800d000e22cc1368b2d03fa2e0c1bc86c10276296446588c711c20eb425e829503b2373225ec2c90979070e1c5800d000e22cc1368b2d03fa0c540e182110e3a07b46e58909133a1b041bd839f07af2ea44e38b6283870e2c0068007116609b459681fd02aa070c14d860b07ae193c2e443d78472372449b893911f235dc6a38579042a1a6c1cf87e51706272436085bb0c8624f20e1c38b001a001c459826d165a07f40aa82c903862e0c36083d70b1f24dc49c893d0c2e35321ebc155071600345968007116609b40fe806103862e0c36082391b9210e46d2861707ad10e611c8dc9189e0ccc215c6171331070e1cf8a291aee2ea43c689cb063a0c946eb8a68823f05541c5800d000e22cc1368b2d03fa004c4a4858f104e1b0c1cf813b14b2070c14e829b0c120764164885f056e18ec215811f1b9219644378d7717521e443fb831d0cce0bfc30b8908823f070c136838b001a001c4598013104e04ec08f8438885709b41c5800d000e22cc009882702762cb452c858f129205540fe895083870e2c596826d001a001c4598013104e04ec52c8949073e05540fe83150b4a070c46d88cb10be21ac215829511c223740ec859e83870e2c596826d001a001c4598013104e04ec52c85a513ce07f410881c293cf0e2c0068007116609b459681fd1b921784215893684230e2c0ec829510be07b449b41c38b4a182c1c5800d000e22cc4a4839f02aa09b459681fd03860a4449c8d1310de32320e1c00d000e22cc009860b07162cb41368949073e17c40aa806103fa0c540e1885f10d610ac1e2821114612796485890f0b3f35243528d110fc908461088909133226745b186a5193d08460d7808b0422351c2cf8425130108463f289e51216268464c86a5042127964f989c516c62b6c48745a5801a001c459801307162cb41368827027629644a4858f03fa05542d289518522075e46d88dd03ae076411aca731ac1075e1cf826d062a0a540eb8d33059208d443784bc8b4b055400680071166004c305838b165a09b4413813b14b225241cf858f03fa0c541488dc90b4a075c699823510de0ccc415cc4f0e3b07b44cc433387d6344c19945a58e3a0e2c596826d001a001c4598013104e04ec52c81fd052237240aa83eb0c1625241cf86c703b20ccc689886f0b4a14843f3c165017e0c9238ec38b165a09b400680071166004c413813b14b207f41488dc905c205541f5860b12920e7c0c78a29052a07641998d1307ee1e3450f83dd1a8e26bc4c843338fce2662195c3330cea0caa320c74503350fd614a81d7056a0bea196c0570486279408a42af8eba090a148c11f085616340aa838b001a001c459826d165a07f418a8291065a07640f6829d126e242430582ff07ea0aba196c11f0716003400388b304da2cb40fe832d0b932c3c48443f5873e36943608b82865b0e2c136800d000e22cc59681fd00c2055408f8291065a182c2f083d7957634046018325099e240a196cb2d04da0e2c14e81cd07e90a462158b3d023e0e2c0068007116609b459681fd02aa232c46382ff167a163413683150386212c14888e10d820dec1cf82af03b20c72157c29503ae0b2410583f10f161e344e289cb1ada0cb2148c2ff0d4a0eb434b8ce314fe20a441a89c513e61e5461d832d0dce309c1f889bd063a029c15782e50042) (q (ReplayFast.packedGroup 6 0x2ee253eca7d1595292649a834f120d0c2e54f84f509f62b6c27d886309f6236434f84f5087e16142e5820b061619d4170831d0bca015c0ec824317be29243aa4aeb92121a744c44adb93261a644c34a7d8d3629f2565c90b0d3a262a185c30b153f0d4c5374a7d8d322412537c4f509f629b64c3869d120d0c2e1f581cf020e19d41af831f063a02fc0658a6903b20c2c26e8a6110490c2e34f830a94d313ec4ca4a618d6a0e5c50044dd96aa2d9c46243378d1613742d6430b9406298418584df0e2a18a42d7430b8d6a1b5427086290866168465283370616020432a4a6189ea10fc2c285ab0b96136c19c8ca494bb0c5c00a4a5b8c16187c5ef820111dd218e43188d8904f19d441341cf8fce073c1a9890f0d3a29664c78a5189ee265a524c60b139635b20e7c7e711c21f9c0e78a4913421a6427b898e94931f9c34f84fb024a26146008cd51339073e3f38996803300640e7417b803205ea08fc019023d018600c8060948700645a74a31803237420aac01902a90bb600c82ec94470064511431980320c62514c0191ab9042e00c810a944f00646364a2180323472506c01917f127d600c8bae801300640044011803200424f7c019174d251600c89448edf00643b7485f8032217a009c0190025279e00c8b5693cb00645a649c1803229824dcc01914910cfe00c833e935f00645134979803226e24bac0191485206e00c881a92e300645184089803202224b6c019135d25a60f68d0292cb01c414a8b7d12c300c40b2495191561a7445c494d921a1a744c649498c66081421885ae928300645ba8945001230da480c38f1ba51f9e3f386970d2a241427b89068fcf1a543498c770fce1a5448084f71a0a235a497c695130d24066828900923319cc33888d511be236c5f5884b009a109458b49018fce2362474c0470b95234e27d8906916729fc44bc1d91a111566600899a8987156429b84c3125521fe4bd8c01131121be1b380c490c71c744c848399836090a415c4f5130d1f9e349869518ee19d43f384f709ea209e5d5897c8fcf1a5436f8987024a13ec4bd8c0113121f862f38cd48e9b19d418e471d8cea1efa38ac54b0a72151c3f046e5874e0fca223c30f068901362128ac6803325a402680190dca32c422389708dcb25a427f889700320d4c5d18900888f111c4b486a109fe225c00c85ed12da1966068865c8ca7276c51086648c9f0d64663461987121b5a126c389035a0f14350824d080918263a68bf0885310a40f188c88baf0b943d645c98dce197c2cb452f85ca0fe2279c1ab1299006600c88d284a70b6c30f8c868087010c12944a1887a139224fc1c51381126e30e852f0da1012e02582428923071c13344658c3e1b2a231ca5d0649116e64f8b628873368c3d543f58a421e121bfc1d915c50cce212861709a2021e53686c88033006427b8968803300644b440858186368a026c4fb12c1006600c892f09fe013444b84fb17562582026c8970472021c04282fd06020bfc0628901035a0f141a784fb06862584082800f04660ccc600896c803325044318491093e12841fa8901003225e437a8a931a8a0e7c48c86a30d6a0c044ba801d97521e2c3c6877d13960d9c1b28a85063e1b2c3668cf7038e07ac054861d0a1226d200cc019003a0b84321804d11d21a4c243897508b62f541f880c50f1a34d450f84f2809b28444ec401d8032190c2ed85b107ea2404170823908c6021c232845b073e0e9c062830f003a25d469a843903a20d041aa8897009a199c30586d7071a0e3c47487e104f3079448e404d87ea24041cf83a7018a0c3c0438239003216c400e8975087207441a08355112e097c22d8d3507620ebc2ed82e110c61244409880b0eda1d7450f837f00aa013427988e903ca09e424d891d0e2913ce1c686d70c1618c42eb896c8937188412a437f85c22c9c122896d03ca23a41c68a16803b0fd448083a7018a0c3c1cf80190d26190c2ed82e11282218c2488c870c3a183c00e837f0cd6204c2e087950eba317c1218897041629421bfc4a705c200642ed801d0c86321c307861d0d4a0ec41d786931282218c2488a0706fe1b945b7844792d213dc4b2437f90c612441bf874705c22504421883b0f2a1d744e583f9048a314429381eb1192066a00ec643190e183c30e86a507620ebc349894110c6124424d849f003a281c2e0866b088e3064421883b0f2a272c1fc86cd031e148427944479282218c5b78965088e13d456689608b831a94404880b13e6272c37285050d990076047809107f2324c335401987ea0b844a08863092225c4199896d0bc2170435280690c2e215c3df8afb00320074449809117e117064b8833312da07b41fa890108c6119422d89750b920e7c1d380c5061e34d430487e1123a225c1aa84fd0d420d041a184f90b8203e46bc4609871e07ec4b445c992e20ccc4b683f5003307b4170894110c60fc43c78757063a0c945938cff06060c1450880190df6191c10f43338bce0cca2d2c7050c321ec21fac3eb04720c9c2d28aeb12e20fd42f38c0312d916964bc8087010a127c25086f51a8a1b041f2459f81ce13b22c7cb8b153116262a2838f0db912f61838dbc893b0f142034439861e1aec2318087010a0dec1c1838f028e02dc007823306910fd624e80870942171c5ad858d04610cce24e84a11689) (ReplayFast.packedGroup 6 0xd545f088bb01aa1aec46c8993160623bc1c682bb07fe0e7c3218a11063d2f8635d838f05760e7c36388d913262c0c4778155174a039c3218ba9198a1e2a5d2c30f088e2f841a14b03861e0b540f28bf7174a0e7c1a1834101ce082c5a48b03047d2fde3c5878f0f861d5c5a4823f01ce082c2234bed8d762fe2582c9bb160925364a68bbe85770c3c1bd834103a30aec0e84bd3833e056a5b4c08f16d92d86005813d16c20222596c53d02bd1f9e1cb87e695d70b7c5f84adb8322065c3814a819b46118a536c38d185928fe01e8041169221b2231c46306390ae615c867586a232c215cc4f9057213f46e188d912fa22ec06a8bff0fc2264215cc4fd1b8619d446c82b9072e0e3c4778aab018919d627e8dc311b224d433a82b9932a25f43f089910bca0ae233ac3550fc226440f68a85018a07b44be830f1ad619d44778a3f173e0e7c60887ee929b210c3ca8c4c928304844a646758d760c3c08f881b1282036c33a494180d606a408f86bb166e056c29e854d027a132461b8941001128fe35d830f18f62e2c1a0837b0282302c26489409467035435288050d022bfa4d7c165006e153421a4969825225360d489ae92831adc660492f830e06040ad4919827a02f23f6c1f311dd1d361c98a168e3b00240098c7c8e1711b44a0467391862cb447a466f8d7a2da22a7c6c118f5144602f807109060592233c4830a9d073e0da81a50111026e33781cf09fe19bc0e7809b09f22b6a0e7c1cf01361c2c4b4409b923213e4497891908ce19cc27f8a6d09fe0d6c1e8871d1a4e28cc37985c3035a0d1c022811d024203f418d840b0112158c3b7809b0a22146c0ae839c8e3b1a2435f8bed068201ec2e185630de919ce48c867186b61a82233c91906b624bc27e871d0ce61b1c3508cb109fe119c5758bf7167e10940f686710fda1c3426a84d101aa14843a644678d6a349c1e88a330de6170c1a38341008a03e408e8123024203f418889f5081602242b182070136117c6d3846692331c2c0e7871d113e24bc6278919114628fc2e885eb129a221a51fc1cf180e313a2ccca810b3124661a783d10d421ad448c89e48e3b073c2f389fd180e0d6c5e9469b840228fa337c66f0e3a1a6c53e471d8e3a19bc62f84f90e16317a63ec011102131de1d48c6d85a60fc262fc1cf189e0d746584c5583520222627c88b0d3a226a38ec92f0cde1c725ecc0090022004c3ef471d8e3a13e45ec4bf9871a1b5a526c8a7149a23125c9c8ef0c5a2dd238ecbd914fa2fdc6e184fd17261c745754bf7918e1a7446b4bd9839e2f4e445869d16632f4c44d49e58d6a1bc244bc6511bb1218e04782428ceb037c61b466f8cde19d427c86750e17073c5e94103811227940814675839e34144b484ff1a0a2b6a337c86309ee218c0e7866f09fe25a2337c863039e19bc27f888e8cdf24bc43184ff039e2cc40e788870cde19d42f3858513fa10fc2c585c70b9613ec2f2863b04160cec19c82e11a762f64451870b10621b2c44b831c8e171c2c3fb823f112e199a5eccb67194a0044264486390c62f6456d496991361a64450494d92d2185c3f4882f1ad9218e4a685e710c52fb66b589e506820d0c11780fd01112f8e63e86ca96632fb4443494d839e2f8c350492f925e2cc40e784f912992cc659886970d2a24124a6c8a50d2e222a497c92f129a13fc5fc894d929a2f6627c8bf6929b0d4c658894c8ce319c45ec4bf9839e2fe2608c795175124be49781cf09ee13fc452869511352fe6452869509ee226a5f6c71d113d24be5f68bf709f225344fe8675125e23843df899c97ef073c44e494d929a1a4c34a898a97db073c5f1c35511392f662f08bd8978f03246d1470583c61c125d7c6290b59151e2a38b7488ef05045ba444988ee11225d3c3db061e0d225c8c22701112e3635f842f0b5506fe0ec8a8482fb057c0b1817d013206fa5c5c38f06f92e1e29c8d9696cf15045b34b7f8012004400987fe96eb004400480130029105e20b85aa885f10cc217846d0022004c20b4b738a8e2d9e3178a3a92d319c44b44b5b885e18cc2d74a55861e2952251c4a308a12d5e360830f0d212d3e60088f086370c6c5194b3f92f61a744814acb933630044c1410b82162832500c9db145e013248cc6f30b860d1c1a0818b1ae1209e470899d180226123f3caef1401073e41387e7039e1a842f589fd10c613ec48c81cf0d4217ac4fe886309f62b2a3f3c7e7104f209c27a84fb15b51f9e0e786a10bd627f43f3886309f62cfa3f3c7e711c21c744ce4b4d9322276c4c94b4592fa151445b4b3f8d6a19d45d5831f063a25fc06581f3116e23ac1cb86d71b822c5e36c862d0a7a1d22526c53d0c5a307a4a6c94d13412546105839f068d253634c898e8617060c1be41cf8cea2eac0e7835306151d364a6874d12a11a6e27b89930d36241a0e7c6751756073a3a6c6b51499073e0e7830b8616240c34e8bc6839f0c2c33a874d039e0c2c565473b8e760a9c1b241cf839e0c2c413c675104e13dc58b4b3d89ee25ea0e7c30b0cea073c3a6cbab11a9073e33a8bab0616073c2c2869f0e9a209c0ec81e5024a2f7c475858b0b9618cc19d8d3b0e912cce02b8242965b0e5c50b4b17962e1a6458fcbab12f52c5e33a8bab13012b2e3a681070cea07b4537c1d7063d0c2e18584fb14de0c9c5244a9f8a8e))) (q (q (ReplayFast.packedGroup 6 0x2464147846903b2081400b81ff132223641908d2d0cf60c0c373864714390a3e35d811f10e62dd448c8aad00de11a20a2c06f051e0512325c53d1b61184e1fb811305920ffc0738353068a082c11589930c8634f44c882011b1d17a63d5863f0e41172635d858d023e0c3c5bb8b8b02821c2a108c5eb045608422dac5870b5116362a686350db5151e18286f8893f1bac33c86ad0fa910d66d1841b91260c72151c413081e250c5638890844b1a1c36286c30e51024e0108823014e024a003c007132d02962f5858d0449024e1f883f31042024c151849e804f1e541fc80f90149001e27e841b004e241c49a8007132a25f417f86a5075a21c44a589670472041c27c8dc3130e12cc14889930bd62ed42bb8585102a1f443da89910a4614a4386882f0c26109425b87b1161e10d438242918d4a0bfc40283ad07ea16d43c58829161e26f42a38a7f0f0a008406485230a5207dc58a81c50f9e1dec14845b585fe0eb44e289f313be16d41484547875a0fcc5a5816b184e27ac61d400789fa001a262c191025108de32189c913e6335a06fc6b1177e2f5442182e505a61e543c183f3063e319c2a340db938a192a003c027126a106c00380db123d001e483897d098a1ac448382ff12fa13e44c384b31b860eb42f488ef072e001c06f8991084a177c34189930bd62ed42bb87b313be1e3441d87e50b920fc206fc5ed0c6208045044007872e370c00380df03fe1f8411b45e9920e2c3c0f989910fc2264c16d8bd4846f17b41ae823681b7009c483897d01b6131662188ba81b7009c20d86bb12fa24d4483838f0bd2036c08f84c48bd313e44c384b3075a23bc36c85210a7a15345ba89a50f1a26ec58784d103b207cc20f89910b0e2eba2a3c0d516d9131600a854701bd118e2f485aa82531c5c3818d2308c5037e06f84c5024204a251ac78b1349282666d85ae8253037c09449af8bbe165a4d5c5870c5216a210ec1c50439131602d81ff09891be6064831e896f035c647412983fe016c0378037000604a42624435819212da094c1290df210d41748ae892d3126424b86ea8e130e3c3844225844a172a324c2e91b5907061d686490381095e30b85e10d92095c6724777862e1a421c0c37b0eee0e021f3c64307cd25464e78cc90dcd250637586e90d5e273a3bbc185028d192632487770cf62a9a3bbc6430bb62f0432489f1135519263ba883d0eee1f8c10a85db0c922f021f4c43f039907061d686430dd6210c41f877b0fc6070206dc6bb071e036c18b813d18f60e04137826b07d2056c0af80710a7a004248cc317027a366400845478d760e3c616853d0a9a01bc1028aad001103ee06d80fa8a7314e42a347f1807a00fc195441b89fa106a394c42f09c1106e013893509f2261c6e1890711b21ca44c981cd180626420e6c5e7039903ee18b80fb08350fa60bf83e88f8f1b5c36c860b0a42330c672472985fe0eb421e85dd0c862e62384c1411659192e18386b1097a2f6c3d945cd812a2db22ddc6850d462ed20e6c585190a172c00381cd172d167e3188bec8a3b18ec10585cc898b01bc4d7446780de05940ad80370a2e119a20dc4c512310f9e4e489f30b7619dc60c43d9939628da0fcc64303f10d46022804700fe02046b9844707cd0b7e004805e85732cac2df42b78f86167c4a8425d83da2a1212dc539153d094628e84c8824f1e54093420382762f4a093c0f701f32a041828d2081ef317456d83f315d60fe2072c9d31221029616f870280c32c143c64027932e01841a882b9132624d407c8a3509f2261c27e897d096610f44a58967064e041c07b80bf024e2c0c10185d90c8631a41248991004e02940724027804e00c4019820b04ba16bc2df82c90c161fc20cfc8090ccd03de27e897d00c20ae44c9893501f213e44c3819f117603541248251132102960528313068a0d0c105839f0b7e1fcc3fc87f50e4626ec3e5883d0aaa30d45a486e701ee1ab4394425186a2331a124c4b3084a2a5457a4203896617b412489910fe6109438440f989f2261c21e84fd12fa21c44a5835101ce03e40918b490f921f1c3f187f7107a092410182c90bb2190c2dc866b0cee15fc25384a50c962dbc60c42039412096c12e80150416080c6bf8990849317b457a8990833f13f44be84f9130e12cc43982b9132601841a8805d033e00141898941068a0d0c095820b044e0944124808907b204e448f80bd0d620c043458b95132215e415b8d7e833f01841a88a3509fa25f427c898709660ae44c980150836016c48f819f0d620c042f689910d0715e457a82b78fc61a0a0cfc351025601744b4819f056e0cf220dc35100ba0c3c529841b07b235ac0444b4b87e60fc404982cb16d92c0e06f8b028df3017437c495193e62542581c0db002925463e189c909ca19e433e86e912a216f2567c05b01be017409586f9833e022220dc30f159d06a620d86f880bb01740d4812a9467067c62a433d9ae62e441a342b7861e0cf41f382b704b5192633b86e10b75018649a82b9132e264c46c835509f213f44c3897d087a17745f0899500c22fda1fac57f0c921ecc5a5406191b2047445d8b0300c223ba08ec52d146501861878061071625045d280e701f204745a480150f8a01bc4e583f502c92f864c98be117ef03141ff8bd497c323644c985dd09f2261c21e84fd12fa) (ReplayFast.packedGroup 6 0xb6c67c87a9105215fc3d7826506062eaa17cc0d105f20c92234c4690fa314a4677446981a211a40cc84cd87f21e3400d832c88d32a6432186a517e20be467d860f0bb2321a17cc0d10a461b3441787bb17562994148c025112507f646888cd109a1a944438355118e0eb41488bc11076272c4de84cd0d990246352809303fa0d54048887912de254c45080d10572121c5d48a990c7e1e340f589cb06d60be215cc3af076211a2048c09303fa0d5435282e10bb614cc15c80908a67308c4fb8c3885730b842ed8643057214cc20787d115661fca15cc041007600fc15c82428a671a9409c83b1075e0b842ed86430a66321a15dc4a719f5024617085db0c86321c30e860f0d4a04e44228891112a09143c6879113961fdc366866b0a4633ec3d5809501220aec571416b8a6e150c0aac9190d860042049c1550126237c4cf81c11219024e0aa86a5106e231c42688cd11a223741d68bc110861e543bd8b0f10460fcc4de816b012520de0aa81fd8d4a0b8441b890b10f225bc4a983ad05fe08ec24381fd106a18fc30e86cd0a462c3c18f8bc70f5520de17081c10bb6190c42988ff11f6121c64383af076214cc0e0805f0e6713fc445424585c2321c30e860f0fc60fe44208095011e19ac409880b0b821d743d58245057707ac6d180c90659055615d8155109a233446888df11ba1a940688cef0a52148c41c883b177e2f04062839f061e0d0c0738733106d20e6677852901a22acc213832c8e670ec41f68cf90e66044a41bc5d90c861a94643860f093e33ec41b449f8332014c592415585760c9c0aa887912de254c4cf82e101a2179402b8a9919de07ac0ee8529065a1e343aa8c5d1752316441c432d939633dc17c415585760b842ed864317aa031418789a901a2015c4d5814b17e623cc0aa8ba501ce0cb408a820b0e561cb41a089f313760e7c24f8bc093571e4c46049a9861e190c2ed82e101a2121c1cf83430682039c105832c8a672a640f581dd0a6522ce4e689e08577017c15d886f89fe221a06fc301074e037a15dc05f05761ff2420c2e118ba2ea41fc83b116d90aee02f82bb104313fc450460985c235640f28daf10690aee02f82e10bb6190c5ea80c509fe0c3c1708845112222543f18487110a321c1cf860b0c3e0d04444811f07162ddc11982bb04d60ad4362829b00e21c7210dc60904351ff627f88a2899f133c19247e38d4a049c41a89e082730b8441b40bd820204e405e46878682039c10586868fab185c21286cb105e1eec3f485948dc319744cd44478cee272437082b6815b190c5e08843108220fc3c187cb0fc62d242dc85bf01ce19fc58a820b015a111c4374419939215e420c8b0713bd1f4e4df8b9e8dc31b842dc47d1882210542dc44a1896612823d9c5230d991a1e32185d90d0d1cfe3218d568e53187c6704687887a2d2465085be898f066438b417d827a05f46c080bd00e21a1c263891880bf0fac36f84cb00c500be017805e8dd71534375472196922f9408a470d93762c42385c6d90d761ff2382c5ed0c622daa341c2010d051be630e89ce8dd718bc36d406380c624d2341c5ed0c623362325c5ed1355184e2a6853d177117a635d8a56829f1d545d8406392fa001c03180c5028b2eb444e406380c605141cf83ad07620ebc0a78995120e0c3c2f48d0706a634144c883411326185c10586431a7e29fa2f4c8711296259c46c8469953207740f5853314fe20d43ca84688a67034430e860f05f21e34234cc5911910be66dd831f0a46311a0a7c007113905160318007113a03444ca814511b2053c4de8906829f1a946838d05132233b44c9414597523004243878d1322190c4e5899301db22cc54c406392fa001c44e806301da0e341cb891f074e0512076c0d111de0b6c5d680c5071e22ec5f48145123a2eac5f983f9073e0eb41d883af03b207840f981f105fa0c1446c878f120e264450e83530e5e17b40458d89058e0be2031c007113a03b41cf83ad074e241c062830f0d760df41bd812d04be018c2e488bb17d20344438894b12ce053c3c6872d07f2044c1ff80e71351053e068873f160a053c5d58a990a421494295801f0cf619fc18183050db61bfc30585e880c70e7c1d68907074e031435d830f06fa04b41d783b101a223bc16d846911762fa448e8bab07f207840f883050f1a287439f8063029d11a647782db074e031435d839f075a241c187837d028223bc438894b12ce11a43c683f903322fc428fcbab1b6a2a62234c0d1160a2a6429081f30db62644314862f16e903b6003889d028a03b4147cbad123d051645d8be918860fcc483878b13e62eac54c867b03b22f044c98d0511b207940f688ef17a22642076c14b0d761b1c0a288ef0b1a0a3c3c687730fe61cb441d80ec851f052c068887112961b1c4dd8b0517562a643408303060a07645638c35051e009428186ff0fa614ca0a2c0d105b626943c5878d13e626ec5d5868114ea368450840ed91761aec2c688730c26241c17f8c3b01d203b428f818f033211a429e81410c96051436d44698d76047c439894b12ce2dd448c868308d2236400b8b9a8a3f0bfc35d80d119960fdc1ff82e50d0614f40a0851f185a322451c8b088d071aec08f887316ea246414781ff08d1184e45d86bb0b1a047c0688873061e206c045806b0c26063c0c9864b16ea)) (q (ReplayFast.packedGroup 6 0x2eb402f87fd074e1ac430b86cb105220d43be89f30f2a2ce41f883f302de0b944e98301019203541b3819b0a1604dc39b874281d301a41b080e9133621d44a7896b0afa03442cb8265133234144de890884cb034435286431782210c41d8795139636ec1f8826507e5165e4b5894f10ea1b7c6d282f91a0a26622bec05f043713fc44f40e980d2086c2de887d12ae25cc2eb863f133e3414486857d0cee19e435686af05fe034421285df009a12dc3db87bd138a26fc19783210b2e03a40f185a48afb01a42f5805f05fe25cc4ab887d0bbe15f4373863b024a2a2c2e384b30aee32fa31fc0d10cba2a2a2bec42501a220ec4dd8a1f009a15f42ca45d792e6255c43e8069073e0eb44868353061e0d04105822b133e2e3c3f989bb143e01344ed857d8d0215f2263c193098d14be1d683af0762214c47d852e8b7b086c30b8a7f105e1eec21286ec8b1f21e44a9852f95322eac0fa81e311262324122852e843701a410d835d06a6228c42288951116185c1d682ff14fe201409a421b80be086c3fe44c58f2a0fc41f982e505a6131210dc069043601a4658882100bd086e11c81c18ba6190c30b86a514fe353c39f82d710520b941698493139227cc5c786e7007e07141d6821a80d3070402f886f00d214ce5d680c480d30704265805f00d214cc43780d10dbe0d442cf88a7118a065416d8bab07f219fc21a88dd0c862fba299c1c100be01a42998bad1532031426784dc8ab32f044f88af48a670704437805e899f1aec1c68bed099e18b436c8535183d07060e0805f00d2034429985590b13274c062455986a2167c3c98bfb115114ce54c879303ca13744128545072e2eb438544cf8a822b0206dc78b01b61e320e0c05f00d2133c27f84cb0dbe017c21a81c11142179417088951122211432180df018a0c3c299860b0c5e18a4333871d102614d409385e9110914ce35d88951122211426589790b121b5434888850a4212c469b81270f82134a267c4ff0bca21144488895113e2dc454280c5099e1fbc093850f86a22212267c42519ca2e7c3058bed1111070644581c1114111a627b83e886a315142f442b992c612cc24a8499092e27a20fecd1b121103b61b7815a812312bc2de4069812201a446f80ed03fa15642f3858517522a643c681d90b56107c55942458326314a0fec0ed00d2237c068897312ae21f4122878f0e5e07f46208bf0848b21f44b9895718b211a210fc5e1084a327456e875481db01a412288a280d31a9404880690572213446688d101a203b41a885e70b0a087c2948523099e33dc53f87ab0c162f7c0ec891686a32344466884d0d4a212c46d8a7f105220d44f987950dce0fcc5d58a990c8e064c0cc830303ea2322076c35101da133e2c285e7105e1eec54c81d9195e16aa1a8c3b1075e212c46d8a7f106a1e545d58a9906060c140fa85d714cd0ae603486a501220b8415c84930932308c299883f0ba217843fb896b0cd216143058cd30b510ae603486a50122017c06882b9090e2ea431f878d139636ec5d58a9906d629fc291830503b207b43058bdf0fa221d421c42b98b621b7c2658351086a1f4443a82b8881f103c20a8596886b04943f043518c2e0b8435286cb106a1e5462c882f0fd21d741d783ad0bc2311402b8243007e306a034c05f00d213fc44a406980be01a443741358d4a20a441a89f30f2a1b9c59c83f107e6191c0b782e516d901a60488069048a04d20b5c13d02d6057a122c4ff00bd04d617086a507e21e2c3c6878f13e6272c3ab86e714fe18ec30586170cb6227c049c5e70b0a30fc5ef406980be01a427f884480d30eb404885b1026a23ec03485e70b0a17943f183b1075e0b8435280930a5218740ed85cd15f5024e04986a50b1e087a034c9090c2e07b403485e1099e2aea09ac3b1075e0b84352809100be0d441aa88910fc604d4294861d06d6076c4198b6d012a02342108718826b017c1a883550bca04d210fc6cd105e1eec192831f03b21a042d5841f09ad04d644885b1102e024e06b80c90126148c10f89cb19ee10d43d5409381261f8c1d883a705c21a943668829106a272c3ca875d043e09141fc84b50dc6023c2878c510dfa04d240bc89101260b8435285b1102e163e291821f065a07ac192421f81260ebc1d682e10f1a1d542c7824507f218fc04787a918a2087a40bcdbb0f1a0fe4192809503b22dc46848afa86a30e9c062830f073e0d04117822d09fe0d423e8c40f129e01a62f0806886a30e7c1d380c5061e0d0410583b1075e0b8435288910fc60d44294861d06d6076c4e5881716d90d4636f83eb06a222443f1888512da0e7c1d380c5061e0d04105834305c2024c0458089020204ec40887d1102f17942c747d1802e224435289cb065a356436680bf11121484037815c8b1f1e343aa886307f1024e3f186a510821e344e586cd19ee148c67d40918126024446f887d12ae25cc4cf82e1038224341aa8bd511460314187858e8ebf34d46d488168b1f190c170858f14222eaa2c7c0d10bb60b841cf811108d32fc40fec58f175504460cc8c5900a21e3c397875718120442048c0930d4a024442688cd11a2237432181fd01a20be45e0884310761e544e58dbb07e20fcc5d6826586d6148c169819304c90be632186a5074e0ebc1d8846905ca2fc417c87d104cb257417287170ebe) (ReplayFast.packedGroup 6 0x247418f811903d603da04fc3af073e0c3c04d805f11aa015c4a1895f10d20fac17085e50b7618240ec88eb024e22dc5bb811f071636ac3a486330a8601c43ac8bdf157209ac0e882fb0142027c1a48079091e05940588430824f179404d805f1286257c43481271a820aea1bfc2e113da270c5d8432b819626f201dc03b14d20caa070c0e102c900ee19584f5065616f41958253007613ec0bdc6a512ce0dfc4c3817b0b910dfe1d6890682f7104c20a88fb05fe15ea01dc37f081e094c2e681f503c605ec01d898682f70e9c062830f073e05ec2aa42a781960a9a2aac8d913260d4c573440f89f60caa01dc6a50136185c2ef85d714fe20a441a882f13e61e543d087e912d21b9c37483f1081e191c33085551192010401d8450854f026c08c831f0e561a043e189c9054e13922ffcbf111260c7a2ebc2e5094e33ca2e6c6170bbe29fc51e831c8b9311ec483437f86560dfc2dec4fb132103de39788930f1e03da2ddcae3122e091206ec0dd01c200522d2cab1022d0b5616a8ae28a73141425c84e48657094c36f83eb0136018c02f895f1286260c4bf832b11aa05ec4c08d0512060eb428ec47b16790cae04d805f06fe25fa0f7c0f1138a07bc28e832a88bb1aec536443188621172153c6e30b71094e36f83eb032e16920e5c64304a61a941d38301177e08dc29c884310521e0c53f8cf70f0a0d9c1b2861d0a12072c15387068b4f190c35289c90fea202441e86670cd63064307861d094e2dba1bfc1ed0b4d065e27f809b000d049e2f283b105c2049c15d88350a4e29fc37c860b032e01541bf8bde85770b84643860f0c3a049c40988350cd6149c15d45a78bc21efc30b867f163629fa2d2c09b00be165e44c84fb1139165647485a6838315240aac53b02a905ee34981c0813b02740bd40e3827a0dbc07180311489094604d805e843f244c3588c2083df1a5c4e289f310b22be20efc0cd0bc21094640821f0e5a077c0f789bb143e13542ca84b50c1902ee05d82508b2300240098c368b1f02fc384403588be00d21fac6ad07e9121e04d848682f70c3c0bd42638c22098a2c6c6b5149d11ee5d1847a84571a5c115403580f600d22bec7f1150515ee34e8cbe8a731a4c5e443f58d260fd211dc09b04750ef61de8bb68a5f124c2e643e78d260f9a11bc693046d143e20a857a898f0e2c5b0417b9ad605ea250c6991b29098e359826288c7026c3b8416b871605aa223c38f0b91110e0018ace886b122452640bd862602f21a2c3970b190cbe2c28462860b1a6425042f98d3235fa0aac38b02a90ae635d8b8a84cb0e4c69842498136208a10bc53f0a7107e635d861883cf0c1418f416f825a0df208ec19707f1037e1f98c77098e04240f3832e81b7066417283f6815b0b6c5508d5880d300ec5b4405f81b601a4056805f0dbe132c27f8d0701be10d409b40df886a228206dc069015a017c06d8d0709fe037c06889bd00be01a405685ed01b604d4683811d11c504d631889790d35047602f80ad01b601a468384ff01be190c0688bad05b603141a888ab032a2eac1fc867f17dd037e2658845112a222c06f80c506a2221469b89bc81b7047402f84f701b603440838069015a17b426586430bb204d4259843d18d208dc395878b0f6e202460289a5158e0a8c61a841f02de25cc47982010b5e275430585b90cce1fd439182e505a620f42aa895082df1a9415c816e81b7017c27b811d075a04d406d890d11fe214c47d816e826b26344368963128e05ba08ec1f90bb2190c02f84f709fe228c4228891112a226c08e86a5096610f4634813513d208dc53f85550f1625741f841f980be13dc1d6805f0e66017c27f80db113503a62d48b950c6618ac00440b992ba29fa056c0b901d202b44cc40e9817201a4658835d06a6227c5d18908815b02e40568909174602e4056890900be03a44b5887501be03141a88c43117902b602f80b9099625ac43a806906a613fc35084f7113e075c2e8898918d212cc21e80db046e1edc5d58a990dda30d433d80250159036e0348353073e0e9c062830f0d0e0d0a05cc0e90172036a09bcba31215036e02f8069026e036c27b8ba3084a2acc41d878d01a223fc48285df175614bc33d867f07e21b9c32f8b1881b7017c03481370e6613dc1d6805f00d210fc0fc84b3042e13fc1a880c5075a22842f585bb01b607ec4d283971111085e27f84cb108a224444a88851a6e13143e08ad683f313fc44d4137884a0d4c27f8d0509ee22844b7887912a6262c0688ab315ae1e343e08bad1756031417e8351026e131445f40b980be03a42ea842504922acc3c687730fe61f1405c81f91a2a13dc10b41f9884a2acc41d872d0fe62efc062835101a21754455864303f22bcc0ca88e302322fb4221860b0ca5085e2bc8963128e24145478b8f161e30ec172821703ea32aa05cc42500be03a41248ab310761fcc06881070baa01a41a984f7044602e421e826515ad02e62d881f9177e2e3c47680c504162fb435d830f068a281417c80b88493017c27f84f7108a225444d80df0492031406a850e8833065406687b915ad0be62ff859084cb099422387b684cb12cc56b821b0f6d08ae4e289f306561b9c105863b19e9086e21e87c3166a10620b7c2f9175a099209bc39f075e0ec41a0822b0b1d03a602f80e9018a04dc5d6821a826f))))) (q (q (q (ReplayFast.packedGroup 6 0x16145488b29013e192c0ec8b0e854f261c483822b01e223bc16a820108ba192c38a4181887e36440c088ef130e08ae4d281ef8f16264c21e85d9046d060638284df08b90296029804f003600ec12980b9014a03140f7843f0302052c3588239130e264448380f10e9e26f415c822b0326066406180cf0f162c3c63b8a3883df1ac41a989871322156465889928303241c0c080f105aa22ea0c0c32b1171029621f82a71a0a02942f589870d761b7c48381ef06561e2c45d89a50a960e3c06e88ef0db60d143168b2916ea1a2c49587090302159a15cc993049227ec57a42a7854e240445d42a79322261c438894b12ce264c26287fb15e902e627d805380a6013c00d803b04a60fac21f809b00be0a9c4bd82b90bda02e409a82ff15f223ac4e28a3485ab0654065846285730fac04d805f054e094c4bd897f057222dc1a880c50d62250c4af88690472177c2ac89811a0a17ac48181ef176a1d3c3c587e50aee064c0cc8a8518ee10a215cc94312be21a4262832b0ff6240c57a8d05130102b64c88c0112f9013e02780ad09ea09444be40ad89ee013e00d803b04a6013c05680c505aa0ae21d3c8d505f713ec46c42d585aa0bea19bc4df15110bee626894d0f1e1e443ab87f7013a264a16ac4fb0dbe026c02f843f0fc225344c040ad815a0ae646b88d90d2a017c0fd40ad815a13ec35d82b9031e2fa42a5838f0dd611745ce88ef16ea163c5f942b9930e0b842f280570d762b842d283f703b20794078878f0e5e04640658907061e23bc318845d066e23f438a41278c521d22027c01b0076094c027812701890a9e36f8062824f049c46c805705c231343c78757164e2642093c09b00be049c0fdc4fb11a9049e27d809b00be09744bf40df917222ac68d88be809f037c27d86bb009e23645f5809b05c2015c16a854b0db6182c09381930332261c4c88871129607b459387530eaa1d5c4f98a1f101a339460a86670846191c5b78940824f015c170812715c1013e1c782d511b1006e01d8253074e0eb4062804f0036026c02f80b91a0e234a05ccd071205006e129803b074e0314027801b09ea02b604d81fa8037094c01d83a7018a0eb400d890704a600ec1d380c5009e026c27d81fa80370e7c027809b03f6041c15c84fb087e0e7c36f80b911b202b4170805718e60b845f4898710e2252c45d89930196190c5e6801b0bfd07ee02f86df07d6235403183510b3e22dc13c88ea809f013c27a8052814307cc48e40538dbe0fac04d84f700c5013e1cf83ad0142013c35d810703f60e7c1d680a1009e0ebc27d8be90d76041c45d8053120e0d4c187834303060df41c688ee80a70b6c1fc801b0f1e1cbc065891d0232044c0f981e100a6253c4b583091311013e36f809b00be0eb41f5897b120625fc434895f1286018c1a98d0506a21a844c088b70ba215e421e804f032a0a9a050c0a109ea037a16acbeb05c2015c5f48ae3024f07b44c840df8dbe0fac04d806300be0d444bf88d5116e07b41bf40a1875a0e7c06f86bb020e049c05081fb871e07ec15c890681430b54050817a8573111c15c42d591b2133c46240a180ae02820bdc4fb1175028648e81ed10ea253c4b580a0824f026c09340df8d760eb406f890903e624744558907071e07ea06fc107073e09dc04d8127057205ec4c888d90bc6015c5f480de85730c3c35d854b071e0ae436d837b03062e04605834882f7026c27d812780be1b7c1f588d510d2257c4a180570142018c1a888b6809f032c02780530bfd03de29184b515fd03b603580ed1489037e0f482d48127108c311844f18e21b2a01dc03b132a00ec128808589f6260a01dc03b04a6024c06f808509ea341c0bd408581be024c01d825309ea03dc06288d9074e10fc35281270bce16142e3863b0136259c37388430f2a31741f989d3150a21c44a580850489049e1d3812681ef13d421f80f702720aec46c41398bce16142e38cbd190a16a42d58a03062a04e215dc987120e346c4c941398bfa1a44362842e81ef13d421f86a50136259c07b88d9024e179c2c285c70c761b9c421879518ba0fcc438894b016302c412241278d4a04e44c940f789ea10fc26586df073e02e446c81270136259c438894b130e264c07b80570bba10f43d387cd0ff620d42278a7f0f0a11e429c85310be6072e2bf85b8824f259c4a5887111b2015c050409f814a2ca440786c3013d037e27d8092817316142f38594815b17642f288dc813f13043bb409d85c216142f380570bca327412181d904162f5a049c6df07d6024c04d8062812700ec129809d018a0e9c04d805f12be250c04988d5013e1474481409f8136017c4a1895f1a0a13dc4c0897b0bb210f40e54093874e024a04ec09b00be21a44af8943013e17b405c809d120611ec195897b116e02b4475820101be26042c284c301d1037e04d86a5178226f442180cf0f2a1dec06f409d8bda017c35283531a0a13dc4c0897b0bb2190c21e80ad19d623ac1058201013902e604d805f1286257c434839f075a0ec41d78903061e0d4c682834109ee0d0c4c0820b12f6039c2ec8643087a31a466285bf105202e42d3409f8136017c46a8093075a027c48140938136017c35282e1090e2ea42f281390c761e343c7898113961d5c53f860b012503de3ca8c5917e202c648b8da3018633c2050c1950196) (q (ReplayFast.packedGroup 6 0x32b407889071a7611045f38b6702ea242465c88e2888315444f2866f0bfa242c22086d4813b027429941758a8218d451d409d80360e7c03682b30996034404e8175061e0fdc1c68bbd064a118e0f981e51322341c46c4175861e279452f848f02e9103e05d88ce82eb279452f86f30abe34ec083842900f62d9c20a409d80da006c1cf82b31746241452f890680eb07cc5cf406d803e01b45d6806680db01b417e8baa80db0344036839f003e026c259817509c62e8c486801b12e621f403a81990de61bc42a88bad124a2a5c150846d11be118c53d87cd0f921d743fb8bff13360274207446381ce007c0688ba3121a01b403a839f032a230423688df175a249427184cb15322ffc0ec81e5133623cc1c58b7703aa118c3af446d9a0a341c370899e80eb0e7c00f8ba3121a034400d806d09662eb404d817512e621f44ca86f30aa2157c65680e7068601d41a982a51646237a036c39f003e01b2235c6550de1111e48f83a1120d1106290843d1765075637981d5069110a6682833d0ca90fde37886d90a2a36fc36b85fd00f50a3e30382bf0ca901ee236807a83ab2abc11980f7801e07543488519099101f625a84d280f700442c8406d931a297c4ca40678d6a1b04492401f975a006c036899701a2026c4ad888312ee2204493807b0d461b0c3628d9708de01f4193828f131e12cc0ba842300ce2bfc6a980f705420ac415282a90a42230c4b6844108521eac00f844511ea1cd4365811f071601c44ce860b02c20ddc09e8759040a1f5a03dc01b00da0e7c493899701a2026c4ad888312ee22041fb84e3096605d45d1890f061e108c67780670a42148c294852d05420a94461842912da007c47a8b7710360e2c03d8dab0ad2365c2548574803f0a94259801e87ef01b400d898f051f006c0368a5080fb006c0368ba3121d01b6036807d0d820a3a088c9d3123d01f65d6806d088e026c08884b301a205d4438894b10e6259c2718327073e247c187806719de0a8429688bb07ee23645fd88ef16ee206c1c5807b1b562dd42b1807d0ded0fde187810706a60fdc55e8a550dee060c0c588cf06fa158c1c5846b04e110460c3851b0ac50fde187810706a62af452a80e703062a6c467837d11760e2c5a04111975a04421e1c82f07ed0c0e3c681eb13960ae41964111822201b44c3839f0de61bc42b0807d16e904460368cef0a5a22ec294852310e2252c4b38447018a0e7c2f88b770f56147c5de407d80da33bc29688bb088e03141878873073e118408888ef1036047c1c5807d18f6195400a85b10aaa30044c885e71291044603688711296259c2118447064e0e7c00d82db0852064c54b82a10caa2fec2d88554816b33bc29080d11376272c5d5867b0d021b2c26a860b182501d6193839f018a2a5c1878ba701162dec557808880db01b4360853280db111c193839f0996041c08884e3096634ec37986f10aa2157c1e1830300ea0a8415682a5074603141878b7b0112103c3378d05020e132c25983c30136034416a8429031e33bc296852109c620e43e2875514f6039c0868ba70b8a337460f88a700da02d45ab440f8996123c32a43c38136104453c82a28607026c06882d5096605d4271801b00ce103c3e289bb0a8e2a645d58bad14360c0c1e1802500021e1a16ac4e3147e2f94602406788460b5200fc61f003e33dc033417582f205d216ac01b175a2a5a088c447073e006c16a8a5f0de221b44b184c31a0a235c1708111055a20e42f280570eaa090a261c4470996262c23d88d702220a841d18655018a123e3038603090f233c05d8b5688f7034468389890c2e11e62ef8a010cf21f52088c96310da044219ec07d06a6359c6b8833c82230b842f2842903260b84068844700362eb4193839f018a2a5c187811087ef0a9c3c7882f07ed046e0b6811a816b02ec26480b502b911d656b89150609118e3198bde888f2eb4223845d9746241a223cc8b018a1b041cf801b174623fc47d885310aa026c0688a5f0de61bc448285510abe18ec2598d5319de03dc45585210a52108c0ba8a9705420aa4044896d08821eac22287350d962424305861f11c60e2c5c1806b107231ec0b287c5101e00c41828bdf12151116068882f0f762eac1488a1a888333dc30788290f5e10c633f8baa885333bc29480d1099905d60b681751959108e677852901a2066417284cc882b21fc46b441380da028a207c49519a2258a1fbccf70572281c67c87ac8763146c50543ad8a520eb2033c2a905621ec438087130fba0ec42ab87670ed21f0c40584e50cd21104333401f85520ac4259861f105220d441788310f861db43dd87f704fa09ec3348667003e11d403387110f2e0ebc5668a1b0882155c08484e6876309f413d801f00cd0ebe158844485ab252c16a895a875b189c36842d594be251a15cc5291a150a9e35487b285230a4454c422b8d7200420f7c6c31b31060665b85a88253047c47140db814a02e606b81f10649029637f889303c20c7204fc67f0b39014e3c18364809f09244e2878b01b60fcc4de8b0f18ee064c06180cf147100ee17281288037014c27a8053009e006c01d8253014a02e404f80c50302261c180890715f227143ba878b107a26945df88ef199a264a0c0c43f1b22261c11588ef0e0a137c341839717d207bc372409f830217b421f86df054e) (ReplayFast.packedGroup 6 0x1ec062897b1aa22c4c0c7816f12fe2d9c0bf855b1a7615d44db84ac82df07cc587410d863e030c0524085803e05bc1d3801f021a03140ea8085048e2652042c01f010a13ec4754085803e2a94042410d803e04345348982821b007c0ea801f021a067e47584fb11dd0436360819f0496043408489bc849721c44b3894b0332064c1d48b0f03c20aca0cfc19f09f6007c4af886912862cf411089bd138a030c0678290833f063c00f839f07da367452f86f109f625ec17f80f1033e275c4bf419f92f618ec2af8d3b198e10fc2b7861f033e26043378651192e1d2450a824b049e104a0cfc5d90942067a159cb0f03e22322086c10d13490a463c580a507e20b2c1224247954a23ba0b7c01f02de0756469890282df1b7c0ea84fb132a252c4b3887111de187c04d82ff05b6076c1fc878b0f1a1e444e289cb0fee2c3c4de8cf70d9607840f880c30d5213d437f89b5130e200c239816f01e219b433483a9066216cc32641d58dbe007c1f5895f10d2250c475898312fa354430f83f903b61e343c889cb0fee26f45878cf70d96030c06781e10d5202944da880309ee11cc4bd866d0cd205bc2ec8d2482c70fcc086c9c7049103b60fa8d1e819b02244b682f101d902d60b1809902bd00ee02c81ff006d007e01d801b132e00ec00d801f003600ec27b898f1746243c0688d0513421974683899c803f238400f89a300360acc01d88e10996209c54c879303ca19ca00fc0d10076006c4ad89771102007c5d48303153101b63ce844e80cf185c2ef8b190cee1f52030cc510486084c184403b8076019c030803b016a019c0ca801f06a6331c0368990816b00ec033832b120d01863c988d88077006c03384cb020e00ec0308d05016a138c08681d480c3018405a84e30076019c066801b0996041c0ea82b301ee16220eac0cd032a007c3c981d480c302d4271803b0036019c265810706a61a84030820f021b0acc07b853280c300ec03380cd0a5a018408641df819a34e205ac0b500ce13dc3c988d6816b00ec0338195003e341c27b898900db10945598af68077019c265806d016a13dc21f8135007611a45d1890911f6214c47f81df118d00ee0668195003e32c45d188fb10a623fc123890908322b5c07787c10f2a0fbc169803a848f007c6668c9711c6091c16d832f07de107c5e741358656241205ac10707d601b403380cd032a13dc05a835f0d4217bc5d188c715be0c7c697859f024902d653e80cd003e065405a82d5026e006c5d188fb0cba24242f6813511c60b6c1f7878b0f1a1e3c3e189bb0e5e0c1428f8c2908dd02d6621890480db01b405a41d591be14b41f981d50e1a1e320eac8b307e5019e14888bb03aa006c03382b3054614ca15fc53d17250a8e1c782a187b60c3c1fb429183aa019c148801b0566132c08384f701ee2eb445640f787b603da148c44100cd075603381d5174622aa0eac45d06a204945d5417f96ce18a418c407b94be157403d817f14260b141f2412585fe0c0447b407b94be15742ba89b7090212b2033c07b1182265405a80d103aa237c2658acb153207640f288f300ce27f42f38585024a172c074833b1a75019e00f80d103aa237c17085e500ae0a441f7819903262a640f288f303d607744ab897310fa2eb446480c500ce0a841ed8b7708d50a46068878f0e5e1d5c5d6811504860314073820b174d075627b846d131902d65d1890c80f701ec4a5896710e202d441c878c816b21c44b3894b003e0fcc1f8819305a60f0c12287bb17561a041488ac680f7108c0ea8d0505461e345d58bad05fa031436083db0de634ec5bd866f0de2157c03d8651011212a45d5867b153207644e586cb0c162f7c26e882500e202d2151c01f07e6064c1f88d0501a2026c67785230a5213dc19682d517520b4c46888cd0545075621184cb020e2eb406286c107b6297c37886f3091e157c214865503aa0afc6b4432d9752235a086c35309ee1a842e8801f07e60fc467785230a5204340c9895312de21e44c582d30547111467c410d99de14a42908d0701a2026c265810708f60b5408689bb15660a8c56b842712d60cb2086c43d0966063c3e2879f060a13ac2a8810d094615d20eac4cb17562eb417e80c50d820752222c4450489108e22e806d803e13dc5d188fb10a623fc482883908461e341f983f103260b4c03684450e05121e38087dd0aad11be61587db0aad05d61ed834082df0b6c30f83f10f161e344e289cb1a522be204ec9d10d9501b615c82a719f1007e5d6809d003601b42378ba3121e033400f89a3124e0e3447a8bf311c2341c050899c813b01b400d846f019a0274259801f13460acc1cf86d90a421d2c18f87c105fa0c043a0892702de05d2237c06d0036230c243801f13460e7c06884c3071e006c036846e89870acc36c8dbf0a7a0c7c6cb82fd06022e0449344878036007c03689a305661b5c1c7846f975a249a0bac195019a054204ec01b14b201b604e84e300360e7c03682b30996041c0ba853301ef1bcc4f2830f01ee0fdc0c1818b071a233c082800f168105d603681751746065448388ab08830d4429941758996027400d839f00da0acc37985510966034404d84e3195a039c0ba853301ef1bcc4f2830f14aa2e9c1fb835301ee0e340ea8b410b8a121a0bac09d01a212cc04d801b073e01b415986f30aa2))) (q (q (ReplayFast.packedGroup 6 0x2322139c31d064a0c040658911071e22ba123c31d14e619fc2cc42458c8a084c2df405580aa0b8c12140ff86aa03fc52a4229887a3182111c59f11cd08462c284db0d21081e278843e83c7177459941cb86fa0a0c1c141c98d820dec14786f0837b346c4bd41a982da01a20cac5e7180e13ec234418b823e01c4035806f12e206a43478dab128905ce1dd836702e61ba20bec2e505a62db20b5c63d0395058e137885f053505761c58a2104d636e20aac5ed16d5018e04d8aef0d6a018a087c8e718922fd2086c01b130a007c452410387720d9415586e682031b7436c86b9146103365178ad6817b27244e286430bb608544ee40598452225a016c207006200b41c8815a809f091408681f1122d005e00b86df00f601643f3804f09f602f405180c4817b1ad41c682a0809f005c03d80590dbe1f9c02740a18d6a0e345f686d90c5a085a02cc6b5003e00ec02c80c5003e3032049cd3713a5016600f86b5007622dc1c68bed1b821b6431687490a2a0f6c130403b872e0d1458b86d6802f005c17d803a802f00ec00b84fb0142024c4ca8353020e088c27d80c50d560c0403d810710e6252c4b388710146037402c89910bae1cd418e883503ea078c3ca8c3111920e8c636405986a608042f68b5b145201640428ca914060c4c05e8011027e2ad411386910a76022427082f100d6168414c40a38a0222ea050c03b002e0d4c27d809b00f60fac08383610d820c3c1ed8d8914aa0d04573820b09ea0acc0c181bd17d2233c1be826f05060a3432a8a9303160cfc2b1845f097e12ac2bb80a3058e1cac4e48555130e1764515401780f609dc0498017018a049406689070742265435580a1137a064c0cc80cf018604244a5896710e2261c12481c90ee627141b289cb0f160c7467b8c770921033627d803a81430e840b1803d01e2258c4a380a0802f00ec00b804f89f6241c27d832b1175005e01d807b023e13ec06e84fb003e0fac08381fb120e252c4b3887101e20bfc0808991019a005c027831d07520eac0f188c905ca127a066c38b023e033400a8549062e05f2080c2010bda2d6c51480cd8716047c06e8015062e05540be409389ea00ea042c62b0b6901661008a29083a105a01dc01f13060654042801f017e041c03d88d51a6e033c061805907c60f8450a808b073e0d4c45b803b018a091c4bd83010d56026c4a1886912be09dc05081930212043c6828d07130225fc2bc843d0baa35ec04984b903921cec6194059820e007c46a835300f622dc01d80c5048e088c4bd894310d2257c13b80cd0142063c4be8d050206341c4c0816b12fe0bc403581010d120c4c379881900b23462080c3430682060c105815d05f214841ec87f2819b041c00f88d506a60314123822306021aac03d83a3074a25f40668d07103204044bf416b867a2852066c0cd02070d4c041855f0c09033619e80cd1429040600f88d506a6250c434895f0626359c1a18101142a022c38b86fb03c60c72066c1ff06a6250c434895f01160bc46af8717042217b437d898112fe078c6b0403b8d820c3c1ed8d890566047c1c58d6b1b56040c63d803b103102160ca80bf003e260c46a894310d2257c03d8277020e240c123897b167e03c469b80cf01860bfc45b80cd018a1aac1d082210ee61de43bf87cb161e0d941b381c702d6064c042873882d70e8405040cd803e047c1c58291031e25f4139816b07ba0f7c40c800303fe0332148c01f12f603c4148816284e71b0413986f285230e2c08f86c1073e367463d881900de09cc148892f0ac50a4628a8d6284e7047c360838b18f620640ff806f0c9234ec2af8a15007701bc0ff82f112b200ec5228485103d0656139801f048e23541a9807b020e0a440ca88b70b120ace360830f07b629541c5830a8523007c123897b11aa0d4c2c4809b0d820f6c52a86f301ce154418f8681195909ce00f89bd1205091e00f8bc483ef185c4bf41c993a6033c18086ab01361e043be878b10522a141f886cb05a6257446484b903921ed2050c3010d560fcc3c5878d0efa272c1b2836713a62a1451b86cb038e17d40548509019e07da042c50d0a1613a203dc24705f601ec123808509f622ec47784fb1a0e02844c8424780f6007c45b88eb010a235468380a112fd0216123832b010909861958902848f01ec11ac01f02f705ec45b41fb905625f209fc685171901ee00f807b027e0e9c35a82a3018a007c683819f003e07ec27d817f132107ee4bf817f83e62a1209fc17f027e236400f81fa827f01ec11a813f09f626544c8894b12ce21c416d8246827f0d4c27d83eb020e17b451484f5044621cc06e801504c2130418980bd0d821afc35e8d67011209cc5ba8549027d098643980dd002a130418980bd11fa359c0448271027e093e2a4853b16e904fe26084e1085e04fc467839b016908d600f898300f6341c00f897f1a0a26040f9823484971764336424783e618946958917106a1e543b683f907e209ec0eac2a904890436449810c80f7007c03d819e82ff007c0cf407b803e01ec0ea4085803e075203dc085029601ec2a58901018a05fc0b785bc82ff1ad436a8b730c520c6428183a109f613d44c382db04422c4c3b9819303321dfc438894b060e0e844de8b0f019e030c0f08a1d0e7209841b1407b810a007c35a814b07d62d144be86d50bd2) (ReplayFast.packedGroup 6 0x261c259842509a21edc148857906a223642f281ed0f8e1ae435b8b750a9a0b5605188ba841313e44c384b303e6109426887d30f79051649a897d05aa051406286bb03f20e242cf8dbf0c5223bc5ba853d0a2e22ec10480d5120e0bfc1c08322828b25f416a8935028a25f424e84f9130e12cc35883010a42026c26983230f6e07641c089df11de15dc1c98631142e16b435c86b709062dd224ec0bf01aa22ec1ca8ac50a7a362c5ba438183ca193c46c42d5926a0b2c062830107021b6416a839511de22ec06a849d0bda2f2c46c449d85aa23bc24e8671113912763278bfb11b10e0649a82cb018a1ae435b8b75020218bc6c288ef11760c0449a82178c9e23640f280a381aa0c8a03dc99500f6006c49a8381042e0404477849d09fa227432788d9093e1ae45ba862f1b0a028c45d449f949e09e445d449d9322006c49a8381042e040447782cb045705fc0624101872604044f78ad10db2005431a822a8703006c49a86b705f623bc52788bb09fa028c44e435186b2104a051c0cb003602844c881f3064902860658351126901ee4ca899709fa227405080c500f62984051407b932e265427e80a1018a22744778381126a2aac03d438186020e04248c9d713210e0644e858d1176032c1a8c64f17e62362050c997120202841a8833f87960e2419f4351932e02844778901117613f444e893504f201ea11dc23b07560ea41a88027804e03e456d42ad926a0d645248b0b11b106d63e189c91ab5069616981b5034a117a136c00f04da047c1c0400380060ab207ec00301f90b4e00182d28217000c08542c780060b1a14dc00305350a8600182a082c7000c0b1415d800605720c5c003031512060018a32836b000c0da41cf8006073a18dc003063511fe0018a4285db000c176447b8006288a237c003144d11b60018a2088d7000c50644698006326a232c00313e9117e001876e886f000c416438f8006217a1bbc00313cd0dd600189c08463000c4dc415980062072094c003150d022600184368103000c4ba407f800625c203ec003011101e615a823080930d241f085aa806b000c1c5847f091201bc09d81590ede259414f89b104d60ddc1ba80350111011647b8129115500e600f838f1031003629680d50646002e33d86811601000e001800d00160054040807f00f20034001800b09ee13ec27f87ff142a204401c8789009230043ef4039801a002c00184ff102201e4040807f09f6285427b87ff00fa12cc02288650072044c0268cc70fbd0a3e2d88bdc80b316c4147401980b200620cac1950031087610e80188423084400c41c98b62072215dc5b10575037e2d880de827304e400c445d8cea0062222cae70031110665e801887d30fa400c442f8fc20062215ca5b003110a62d88b4c83a316c40e84423972e006220ec5b117f910665948018882f290400c4413996200621fbcd0500310fbe642801887db2f7c00c43e58b160062117c22f003108b6116801887c7170c00c43e18bce00621ecc5eb003108ce2d88232878716c432a43b98b9e00621d6c5cb00310e6e2e380188693161400c41cd93fa006203ec00d0016000c40c801f10ba0d64427839b0093011419380490472346c0e6887a808f148c03e4045869201140238846808b0114006800b00062eb440c439b980221da1c7c4fb00290d2627d8872808f0034001800b09fe0052022c855010201fc03c8047001a000c022800b16860c3c5d3888306920f1400d880084eb05ac5b7411b802609d2059c0b302350e0e0f980cc81531df44f989d301520c721b2c34d09390d5e294850e847708ec1a8c835026f149c67b849b026d0cfe36086f10de60cfc5a0837b06f20c5c1d8433f801e0c541d8837c8033264c27f801885331aac232413781f21eaa00cc8a106a2267c09b88dd003222fc1c189810a5a0cfc3dd882f17562e8c33d890b0d9e341c2154019826e2374450829912720d644c9887b0032248c1ab8bad11410d8e33e8220867f03444c98b5d18e904de1b1813711420d9402b838f06a2267c4b7895310f20d3c41c872d022a039c523833e826f04dc450436593260d94450438f914203441b1438389f6264a1a8c8a113260d441b2c939003e0d5a1a8c99306a20d5a1b1c99306af13ec4c04351914203444c98351121613dc1a78d8713a6248a1a8cba311410cfe5d68922867b2c74191432f87422ea2095c6b1038903f61a6840305921dbc07e812b15fa0d1a196c31d0d6202a2185c9d703e6186c5c2408f811e1142181c3c5061e0dea17dc3931a2d0b960ff864885ab0e4c61642d3881a101c179897082170d3c08542cb8d760e2436c42c786ae06d214dca2102ba09ac0ab829a85670c041b440cd819a2e7a156c40d080e0f3c52142ab86ce278c36540e180de0382150c38b02ba058214cc01b002e2682110c617135d079e06181e6843b161456441498c2a0eb415387aa8237146c0a4411381e2034417f809b0f6e1f044e287c30e1e08841988b4906420454089811b055a023c03b843d0ea20872148c09b06021ac44ef41b5881a10140da8970851b1ad436c40a98206008453b83670dce17e40e380a904cd07160818021076e29ac25e8a770dce029c0e28762823b33dc293849b140e33e408e423d85fe1aac5518735105220d43be8795098a319c0be83f2843b08f410e42838042)) (q (ReplayFast.packedGroup 6 0x204177829500de01ac1ac840d08da0b0402140fb800e24d4023839105de0af423680b586b21032040c047000e24d41c8814b05de29c42798029123e019c05f89d280cf0c0402f86ab073e011c1c88277129621c4033806b04620ddc4cb8907010214840af812d030a0aac03e860b057a06fc14b408186021aac04d8a3713a60c7441489c50efa27cc0e2406786021aac0b2815b0a4204b45c48a3680bb011c1c5811f00c6005409e81c1016a02040af4007800e07a402dc4fd1139001e0f4889d00be25f40be800711760354296824d105e1eec104400783d22274088804700be1b1c08f838b1606001c4c380fb002a07fc02d400782fa026c1f581e9113a001c088806700ba2642033c97d096605f404d83eb03d22274003805f0222259c43880670bbe109406b80c9048e2b340ec8169105e1eec3f484d106ae088202ec97d008e047c581838b06ba026c02f86c7040205a402e882901ce048c09087c308ce2d2421e842282fb026c1f581e9113a001c1ae897d00be044402386c70c16185c4c8820109f2070c0aa898702e222ec1c58b0300ba048c09084670a2105c606a88050cf631fa0b4c97d0d82011c02f86c70da2093429088bb023e0e2c5818b3706ea31ec00a805b80b601bc233864909010176023838b023e01741ba854f002a110c0378648822304442238907123e0c0402f809b03d222740ea86ab008e259c4a5887102e2264427c85ed130e13f44be880509660274305861d085605542d4843d083e15dc6bd8547159a1f3c07a87830e7902763558aa3055602740b4817c82e3185c11e4111822207a444e845d064e247c180805f01361aac44e8967129621c427e897d09f2261c21e84b302e220a441a877d0f86277c3ca8b490b02319c39241718966035c064830101361aac67b82a705722c5438089b50f9e35ec5428727038e1e0c0b88ce883ab06fc48f417584de18ac14e404f84660d02023c04f04ca241c1aa805f11de026c4a5887103aa264402386df1b8613e427e842f04ea261a023c04f09f2011c27e897c808f132c4cb81d51322017c477861f009e09944838355020e026c4b3894b10e2261c25981750d9620a441787c313921eec0e685d9087a0c140b584eb01ce05dc52a891f0602277c2c08725008e30d42434175887e261c02f86ab123e0c3c52a817501ce082c150834907c20f94117822d16ae09c420742a18bb210f46b241d583aa23ba027c8ef04ca241c02784630d3e174402f861f113a0a844c885ed07c2236416c8ce11762265c3aa876904f62aac54c825f123e25f44678a5509ea060a150c5d10616118c34f805f0c3e227404d87e50fd220bc53f899715320c74539817f03f60bf4340891f02ea086c1f18d7c809f23bc027899103ab177c0f9805f0c3e091a027c05f11de099430f889d120e259c4a58871009e118c68381cd180e23645248c490bca015c64e8ae30eaa1d5c3b4878f04aa245c0ea89a484eb10f42ec861f0d4a29fc3218ce110520b5c16682dd13920adc2528274809f23bc13285d9113a241c04d8967129621c42318d07180e236449a8c4900ae007c64e8ae303f61d4c21e89c9048a013a132c2ff11de0a8424882ff063a22740f288d903d20992150c8ef05422d4c46c42a191de0bfc68784908523370c21742658c9e24d2014c8bb00fe06bc1e483c7070e047c03580e304ca056c263836f002a29145be8029181d099607185211176047c02f83cb132e1a9403f83c5120e0e7c1c386c701ba2d1c132836d06e20a444aa860b09122d9431b86c90a2620a44f98bc106921a42148c2ff017e07641904265948a2aa4018843681c722ec03f806b023e06bc1c3816505422c0c06e80e2849b14b4368420989f22d744c340878a5a021c0ef41e98036265c0c8c239002d05160f48b9e82030d2c12640a3874a06441f940a190e2252c4b388c916d901ee3148a3a80c70c5452e405f80f625f44ca809b01420fac02f801f00c6265c44e80a311de040445d80d5028a236410489910b3e162210bc907088e2d8a104c1ed197505161ae8d0f0d4213e420989910ba2261c2bc843d15ae11d44fc87b6820323bc1cb8345051a0afc36b40a380f625f4050899507d6018c080899103e6026c02f899702de028a080c97d07d6018c04d805f132e007c44e8d0f11b207945a980a3920e32ec54288bb05460312050c07b12fa265449a80a3132e2bbc050835b0d4213e42e889870966040447781451322073410489ff051a3704314841d16e908264be8389072a031445d8301042d051647781f304121484165828d018a0e5418082d482030e4c13282fb051a37044c88b75084a10743e3835111b102864ca807b01462bbc4cb893512fa22740508101028a23bc1328258820324d43278100828b034446c811b83ca2c22050c935120e292418d8393072a23bc45d80a10201028e49a897d028a028c44e810181a2264449a842504b20d641a885790baa040429084d90f7a26fc214859b0c1607640f981f911de0e4c1778b2f0dae0a7c14b86b90d6e122c15e811a82030b2c062830107021b6435b810105210e061c982918fda0c82051c99105220b2c062830107020e4c1ca88ef117607cc051438189f2261c36c86b90d6e2dd408088ef03e6033405f80d5158a22ea148c9910a420824477835b07260694062830109f2) (ReplayFast.packedGroup 6 0x1aac1808a8511760774010809b002a24d40238277129621c40b3845f003a29c444e81e70066241c23789970c860eec1fa86e704ce014c42140338002001c46c832709ea0aea00ec04704ee005449a8c791176019c204401580be005448f800707fe00dc1fc88711296259c46c8033003a0e941d180010296274c542802103ba028462c805a806f005448f88711296259c02f800711b200cc00e83a30d560c043df89910136052c00084cb008e09dc3c5878d0efa1f0c4e589d3150a33dc36686cb004207640ee860b0c3a13d41f68531130e14242838505087a0acc27780a704cd007618086ab003900ce02f8015123e001c46c8967129621c445d8027805a1e3461780a3004e20d408e4015802a241c003800111b2017c4b3894b10e2006c4cb8033117600b43c689ed00b500ce1ed86c100020c3c0238d9b09ea1044379402d939604da00ac00707fe000446c804700be259c4a58871047622ec00a878b0f1e27143ab89bd161e300c05f81d91322006c4cb85e5005a1b0402e806f0866012401b8215009500b602f8327000e236448f82171546182c1f6401592ce252c438800711b2017c11d88bb07fe0004023832f17520fe463b8a8f123e0e7c1d5818f132e047c1c5854f002a0384037824f016201a442b8991040a05d2000c00711b2011c02f86c712ce252c438897d0002247c0288997005a24d400f83ff113a00cc11d88bb023e0e2c58180990f1a1d545d483f918ee0e7c1d5818f00d22db42a78b27011600544c8806f040a080c0b2817500fa05645ba826b16ca1d6204cc9cb0a8e2c3c15382b919ee10e2019c05f12fa001c46c8967129621c44838033106a0a9c15c8cf70f56151c044ccf11b46035c20d403380a2265c000891f061e0f6c4be802d126a007c44e83550682082c07f898700be001c1ff88d9129621c43ca875d17520fe42a3816d0bca015411f81711b461902016c0470002247c02889970d820e141e58b83005a005403188670286117c435826b12fa0fac5af8405039e22745d18a48805b00b4000891f00a2265c1e58047070a1b04002803306f20ec43794033805a00cc000891f008e09ac4be8051132e0f2c5af81cf113a02240dd809919a600b445d897d01aa017c01980470002247c2968385053e182c005c00b063d02263608d428067000448f804704d601444cb83cb0d8200cc04486f28067000448f8047070a0b4c4be802d11760fac6218a48805b000448f8051132e1b04023838507962e0c4be80070a9e0054037802d006a02b413580bd12aa01f409d886702b61a3458180330b5a038a05ec001123e011c02889970d820e141e58b830a9e0054037802d015a00d41438b5e815b0e141c78294806b0e140d0846d08be36b2016c001123e01444cb86c1008e0e141e58b830a9e00541f5800711b2081401680bd14e202b444e402d808e0814018812300de0e14003829b02ca00b401a80fa80a3000448f897d008e094449a8051022203f445d412385020e3a088c09b12fa094449a805f0002247c00388d90a5a201406a8c430cfe1a043c28dbb120e20bc3f981ad0f76082c19284d703b207b420f89910092176c68640e384b2227205ec0470002247c08f805f0d8e0a2c1498379027a050400a8b6512c10146071804712fa094449a805f0d4a292462188bb0002247c1c7828108be04ec0b3828707fa0b24088835b113a034417f800711b20ef44b3894b10e20ab4584899103d607741f685db042a048c02882430ea602f41f380e70aa20632091c251184a2c3405e872b15a9038e088897d04a224d41ad889d01a2017c3528a49188622ec17f809b0002247c0238385000e23644b3894b08120e7c03f80e30116148458481d903d625545cd860b151904460238001123e25f41288a49188622ec08f893506b622740038385080211b40ae826b027a055c00a8295040a096207ec38505a60684236845f078e1012000c111113a25f4000899704a224d402f800711b2011c13b894b10e20c043df8805132222ec63c81ab0522048c2f28c6b106a010c483875d073e274c05f80fc8247252c4b3897d00be0a9c00388d90d560dac67b887102450006180897d000e2014088889d02420ffc088889d00be1aac180800711b225f44028871024200040b1861d057214a40ed8829106a1df43ca8c67185e14bc2f28afa8003017c4be83010d562014088889d0242001c46c87bf0136011c13b894b10e2115c29182a7096a274c40a8829106a035c064877d0f861e546178a8503ba0004133858306d213e42858305130d058e02f897d06021aac088889d000e236404d8967129621c427c85e5130e12cc0918cf70c1e20a42fb8be282471eac54285471b45048645d804704ee24d4538812118f20d6c63741219176011c13b893514e231e41ad8231080d04465d6897c81f7011c0ad816308ed02a617882e900f902063de8677137e0882014c42506c6135a003c007123e0c0401488bb100a25f427e85011139010e180809b0d5602a441440078086001c49a8047070a0d2c17783c50809010e01488bb120e010c195889c8087001c49a8047070a0bbc1634029808e001c49a82ef02960e44021891f01020d6401484028103011c08f839108da057409e815705ca0052021c047000e24d41c8804306b20bb2021c1bf01f6001c49a80470722)))) (q (q (ReplayFast.packedGroup 6 0x71605e80630e91070e03186d4834f11fc2054133826204cc0d341c1817a1b620dfc0dd01c601f20dec0510379061e1a383110465042e1c8810a815302a41ef86f7030e072a0ddc38505a61014071807e836f014421f411b823600d449841818c760e6a08dc1810c62239c0db81bb111e0d741aa88cb023623e20ddc1810c62239c0db8bf3119606e61a98ba311f106de0c086290c62239c06a80d1115e223c30985e906ba031455588ca836713e41f44181821e06dc36a89310366232c34f81810c2622bc06a8bf301cb088c072418188c2161c0c041b7821e1a7c0db41b3821e17b41a9835d11f2223c0d981b78daa0cdc12d41b3974624c2087c6bb021e076454280c4836310f434489c90942312c2df414380c6050a0d6c047110900b602883e8804f00b4013409d805a0272089c02d022505260168148835300b40d44061805a01820d3c02d136901a60168068834b00b428741a3805a0efa0cac02d15b5063e0168b6c831b00b4173418b805a23220c2c02d061105f601683b482eb00b46124173805a2e6a0b8c02d0a6105a6016845882cf00b43804163805a1ea20aec02d0e2d01de016807682b700b43d54159805a1c0a0abc02d1629053e016857c8257038c1bb410f8d760314180812b021e18bc5d58143808e2e82087c035021e1ae435b86850b5a1b7424182de8257043c01a86b90d6e1a145078748821f050c577801b006a043c0958930821f050c35d80c506022bbc00d810f11960e5440288a6821f1a1436985ad083e1aec0628aef00362b64023814f111e22bc55983970eaa043a0a7c395072622144548ab303ca0b640a741438c9e2bbc00d86b90d6e1a145dc85ed157d04e645b8bab110904de04182f6825704ac08386b90d6e1d2446a862f1b0a22dc69b8bf311d6018c568412b806a048e02388988243101c20683cf08bd047e444801f11cd047634b812a82231a6410d4103854a0eba07fc6b1020503f6358817281f7176c12240558bca0152001c34b000503c60298b44800315d400040e383720002070c1a3000103760d3800081b314dc00040bd8a6a0002058c573000102b60db8000815715c400040a78ada0002051c55f000102862ad80008133157400040678a860002031c5410001017e0d8800080bb1514000405b8ad60002029c53f0001014627b8000809706cc00040378912328a016c047112a00b4496801f009500b6016803711a2011c44a805112be30044b5819500010146028834f00a613d44b14053808e225401b88d100ae23fc17f893f08aa218424b84950926026c07884ed0f9a1f24387877b0f460454198844b08a2034406180cf041a178c3cd842c80a300dc468802d039a25ac02388951802012e01a895e806f00b41ec86a106ba225411c8359125a006c00b8976805b00d44af802d11a2026c025896b006e225400f864f1259012e24c8495092615e42ea8425199d00de01a895f005a343c468402d813600b44b18037112a011e27f8000805b1254249809b0bba13e444a805708a21e744e484310059010e52f8000806f125c24a849300ae1774228879d0f862724272867d005900d627d8000805b125424c85b8803b00cc4ce40159b7e1b643168b86800f0e140d24001802a24d4000800711b2017c00e891f006e00cc4c8802d132e1b041e583e10de6301c10381388067185c2f081ed048d00b601b801d00be026c000800711b2259c4a58871006a22ec016872d0eaa1e7c405883b09fa22740658001002a0f8427e889d0692017c352800711b221c427a8987087e17940198057022a0e6c078863b0e3500d60008037003a247c00a8935008e0f8401a824f038211a404240358002011c08f80dd070a062c112816500ba081401a4037800e236400a8935008e007448f8385006e265c36083cb03921bc437982fd00c60c5c02c87bf06f226441d8820500de02b201bc043113a005449a801d123e012c00388d90bb6017c04d86a50c8601444c880530b7e1fec3f987f90eba272c3d287cb19ee00dc36540538002132c21e81fa80a307b46a7404b800e23641058215035a241a021c4fd000100de019800711b2179402f861d0136259c4a5887100ae00dc0f581dd008610f438f8ce709d6198c2538060808720ac0004037800e236402b803300022ec43318ce7105500ce00388d90bca182c000834907da0f840ec841709fa107c44e805717620904331820b089a10ec1d6401d800e236402f8a8503b2000418087bf132200742f2834903ba274c010809b002a24d4265804712ce252c1f083ed00920214305841f136620a441789c50f4213f444e80cb00ae22ec01984f503f610fc22983ad0832129c105846f06120cc4483401d93a6000400e80cb00b5007645d800711b20c0404d8015126a000400e82d1042600cc3a981e300b500ce02f86ab000e236402389c50efa27cc55b8103120e11bc4cb401d80be274c000800711b21aac1808a85117607740108015126a132c0238277129621c400e80ab01b200dc019890708de265c1dd8bc10086210c67b878304ce29da00ec01d006f001c46c8015006e241c6358033132e048444e403780be274c000800711b22a1445d8015126a011c4b3894b10e211bc4cb805b0c86176c0ee80210136079c14182e3094e3384335861d0c1e17044da401d80be274c05f800711b2) (q (ReplayFast.packedGroup 6 0x22f401a88b70412229c60081ac80c31b1c03081391179018602388850186221409f80610027082445380570136027c01a8051116e22e406f80d1087a1c841e880e7002501861f58885027e230c10488a700ae190c2ed809b013e22c4424803500a222dc45c80df01a210f45e681c70e4201b4395875301de109c56a806105a205d209fc1cd013f011c442809f069e030e11a88ae80470b8404d8057027e007c0cc819302b21e640118c9d18a207ac6d18185018612ec653811480471d6c3d28ce7089e11c4011842c827f03ec10982af0ff504e610488a70066230204fc17b0412229c04f88bd1802221204fc139013e082401683e1069206241f7844107ca0eb4024813f03a6084209cc8ab05fe0824453888501be13d409c409f8412229c461801b115e0d3c04f80510519027e461801b115e0d3c4428035116e08244538c01013e22f2104c209115e006c4618191035906ee12881ba8413082432788af0036230c0c88d0f11090a5614888de813f00d4016404d884a034404f804d0d0235ba04fc1f30c4a1ef44df809f1add0a4e451887d121a013c4c6400d8c4a003201bc03701b21c72117c047040f01ec45141fd8d7a011c00886850d7e16ac2d484850e39061e4c481fd113d013e25982068027315c1a380130d120b0a009c3d1030d003e0078313009d0026009800880731b646df8d8b017a2ee2008c22f12fd0026008800900710a464868d9f11450a3606f8884807300e44084111887a12cc212857909a21edc3e189c90222277c5a482f90652222a117c22f126d09de35b828c83f700d4023810c80db1a4c036411f83f6047a0f3c27703cd049e13b8126840b081408f40a98152047a0ddc1bb023d005600a811e8217042c08f413784ee04da003c007023d09b6136811e8243048408f428d85f6047a145c2d3023d05560aa811e810b021408f403b8076047a0f7c1ef023d03a6074811e85132e0c08f428788d6047a142c469023d0a0e22f811e85032ae408f427594c6047a035c06b023d09c6142811e84df0bac08f426b84de047a132c62d023d098e315811e84b709dc31c406f80de047a12cc397023d0946177811e849f0a7408f407180e2047a122c633023d090631a811e847f0a7c08f423d84ee0e7211dc289023d08de179811e842f0e4408f41318716047a060c6f3058a0f0a057c30d0262030425d80af0f9a13aa064c0c90ec907ee087874c831b09ac08f4145852a047a0a1c9cb03f503de2fd84e481270ddc202407b806a226407b888d00f6047c0a1888f003622940a2828d072e024c442414580ba2d444e940f780f6047c0a1888f003622941c68bed051a18b411d407b8b2e2cc40a1888f0036229457784e3087e03dc442805d0bd21b54446817f113e01ec317871d01421bcc37782c50786017c0e6834907c200041d684ad067626da07bc4e30996052c69b80f70706227a07bc2770286223c00d8aef114a06341cc823701ee17b40a241438286227c0c68389111a0c0401a8395110a34dc1c9811f137a222c6838bcb110d05164458b53110d050e0a181450aca047a0a2c143006a2264028889b028a2e840f980cd017e03544428d8500960e54561414591321b641ca81f3110a34dc0664143806a22642128051113612cc290823b0286134417d82170f7a047c4df814513b60d44443418d831a362c11dc0bd00c61c7211bc8850b3e08dc19f888e846f226411b83eb0d42043c1af805101ed08de6838c43111508c635b85fd0dad08be00f889e845b226c00f897a844b0b6439442018402047a111c017110d08862bf8262811f0254047421b88ca047a0d9cd0f039a0d540d94187830e315a08bc34907c20e6a010c43d00ae179408b8ae307f21e3c39787570f4204646288ce70042129c10d41178d32045c39587c318c6331210dc0eb0dfe03bc0ac82cf00c108661c2811e810312cc21284d101020cca104c8bd04120d4210bc60b0c361b5c106c393023d082601a804700a222dc4428659117108161c283931249038637f80f502b1017e070805e824f00d408f812711aa24c408f8aab018a0174165412792620e5423d890305fe275c4bf810f031a1bac36b853d024d080e4e489c5134e08641d484ae8303182c2d185a10302199208ec11d150907fe35386a902b5025e33380970cc9063608786d8812f025c0c641fb8936149c07c8cf702b5062e62c818a823f01440fd81070406238c08f834f03fe23cc6c388e5006a2eb44754203806a23ac5d181fa83ff07fc08f81fb00a200d447688eb0406073421e8205118a015c68d88e30d32034439080e7148e274c4724205823e193c101c05111da00d447584b303f6214447886170406231410288e3040f044c026420580a223b401a88eb096607ec50083f6840723c401a88eb180207ea0ffc11f03f60d641a788c511c6014401a88ed11d62d3c0cfc23909c6346c01a83e8823f07ec083811f033d07ee023888880db176421e81c700d907a6525829883cf102c202804b0739058e0b187d883c719fc33b836683b7174c2bc86170d561faa0eac3011add052606a80cc81b7272c06d81488057057c015816083970d242d441c98c4a0722067c1eb019e2c2200acaef002a1b5a0e4c1f3048d009604d8b2080470094011832481b7151c06d41c78c862724662823716b216fa02fc05f00f9) (ReplayFast.packedGroup 6 0x4361ca801280e301c4009410b8a9a004a084c13b0025041e09e801282071b7c32b40158dde0052080c6f3002903c6378801481d71bd400a40a381460052074c3dd002903261ea801481830f4c00a40bb87960052057c3d1002902a61ed801481431afc00a409d8d7a0052044c6c10029021634c811080db1a640d8406981aa032202fc327033d010e01d82728073043c01c40378d320402017c5db044900ae07580ae804f2f0c0024025862a09b200cc219051500160028930802313f40d94009808e03c401d8253002a211444888a30012088c17085e5002203143558019036e0f841a483ad022e00d4105863b000a2f8c03b860b0eaa30f41f640198076094c00a80090446224407888a3108a0044062802706021aac2f282e1006a001404480770efa1e343aa879f1016319c61783f900d214bc121866b0b6e1142008c03b07d603c400c80110049006601d8253002a002411185e501e2228c00c803500760b841298015112221140028043011201dc44582030f1a1d5410a83d707f2090c62181a880331b040db83e106920eb40e68051006a00b419d833916ae1bcc05d80a1119e0df411d80e8801300ec129801501e20fac2c985ed1a0e0144445803505fe00140088201100a02140fe8013006e01b44468131005e08741a480190846002402f8141005500be1008085005e002405080c10ddd00be0988201010a16a4017868d051e02a2036c03b04a617b4683888b05fe0fac01a800501e2228c028889b0966201400882011122211404d86ab07420274305861d0c1e08740aa85a9087a107c2bb80f71af62b3403640f18076011c03d40c384d60de201ec0a1002900ee00f8025806a0012004c24504c60022011c9f30efa0c0404d832d13a5008601e803f004a214a00bc1310025001601d801b002a250c43480471132005c1708057004217941f08349036e0eb410582430eae1e3c00286c101860312002c0471132006c00a80170076015c17085e5004206dc1f08349075a082c12187570f1e1d4c3e181cd032200b419c833b00a225ec04d86f30d22154405084b1099213a4002842303b20c9408483f88043014400d80150076011c44c801701e2240c02180c50602176c02b82e10b26250c434897b087a008c01086850d7a1afc3a483f9063a27643c781d9048a1e8457885ac8043250c4bd80471132006c00a80170bb600ec2c98869087a008c170802080871b041ed8d7d0086016424788cf0786060c5578ba681e306f444c403b807625fc00d80150206011c44c801704f2004c12e80f10bd20312081c97f003600544c1803311aa0644091403b824625fc00d8015020e064411181ed0066260c35a803b06fe004a06dcc950d95026604c8014803b032c068801c81730c1c0f183690766099a059c165002500be2d78281005e08fa052c013042e057a04ac11b0d41023617f811d13a501ce1ac81a680a7014c0e2401191462244422801b002a0b6c30f801103ca043406d8095150a03143c688350d820fc43b6839f1976095437882a90c76042a008c8871146025405c8891108a151c0528745105e1eec16d80db0f1a0fc41fc816d1016187c2658011033605642968d370166040c26b4011812a20d405c8891108a151c05287610eda0b6c06d878d07f2202c30f84cb00e6364c046827f04fa07cc0f085f9002209a45528d071115025616d88451122036c3c683f107f205b4405861f003633dc15c82a7049a059c0b48747100e066c0398d93012a092c326410d93b20fe433d8c90821705b40c78d93011a2892005c0d10015040621e81b4801b07cc006400786b6001a066c42504ad02264148088802b2bb400a8ad28163085c009401581a20052030c359037500564de8014803b049c0094015802a00744708d07121d00764ce8061002a2384487801d03f605fc49e8101124d0076030890f03f62bbc00e893c80c32b4c4d181070162018449e40b38d020c7a058c01511c2243c3278035133a26141fb861701a211e200ec34f041a086c05886d8800302cc0004015802a0074452801f15d901de4e58088803b00541f58196802b24f400a8013121e011c452803502162fec4c24015921e005400e89a303f624f4106827915a5018601a810c803b00742968aec803b17944ad888100c200741f581430f1a27b40cb88a4803b183c30e861f121e00544ad8881127a086406283010d5628dc4148835003a1df43a08b3b03d6077409982b306ce05440a982a902da02341e080770f0d0186487801512b62204368883510621e543fb801d00c224f44e98bf304320312030c2e117520fe407c86670562065200ec0d5019604e44c24015802a268c030801c816f14b406a833c80c301840fd893c80c3052c11c834f039a02dc0628301100a2bb200ac015021e36fc36c8d8b017a365a00ac99d002a261406a898500c224f40cb810c80c307b46f184f900c203344c74015802a2fcc065813989fa2292025c04b0025037e1418408816f0c3c1e28d8d148e07441bc80b71539030e54281eb03ba30bc618818a813f14e40b88473089102262a382a7057233dc044815a80db05dc0b14061869a083410d81cf079a09bc202401382f6011c442809f00c2230400988c3003622bc028806d0412229c1468d870a65004e0368035008e22dc442801f002622ba036c09f039a))) (q (q (ReplayFast.packedGroup 6 0xa3c2e983c30816020c0258081010a021c130408592f614b46414081814a2264296808480e702ec1ac807d02160204099809900a201ca040c35900fa042c04080b0813302ec062835900fa042c01a8099008e34dc4de888a813305fc058400780160014051847f000e0d2c06780fa800f001c005814b0009024e02581110811022e1bc83170261001e00280bb018a022c0034081817608aa003c005000e0264005800300e701cc05d80c50d5601f4071839f006a0d6430b810b0162049404980870ee62be44814073920a00d45d1897a800f028c0058005000e02ac0394007800a002c051808101760314003808b82fe000a040c0af019e01ca003c005014611fc003803700e602b4445803505fe201444c40078006185c04c8005073e02ec03e80c5024a038c04080930ee6001c0458125000a000c12480f506a2011c4488035029e12dc44c40a5913602b40394007911600d402b80070245024e355877f1396274c1b386cf017e04b40a685210149020644d805709fa001c4bd4037809602c4204400b806a002c46f800d808e2b2c103400b801600dc001808104f2003446a4081806e002c001862503e6048c05480b6801700dc00280030016237c4c181ed01aa020448680af069e045459d82048103310c01b400b800a000c005808111aa231c42580d5015e01441a7811511ae086406286ab1676001c0438b70810307b448e8123007707b42f08617016d002e002800300762354425852d000e002c443404d811204ea003c0d50a5a001c06286ab143200a641787bb0fd200a201dcc03000500de01a8037000600ec04088df009a2352040c03b006e000c040898305b2373a040c03b1802000a01dc037000a000c11780ed0bc20b6431281f301821dac13d825f02fe1efc06282fd0112024a01bc0350006001401b803b010201e4481408180f23004463403b806e000c5d18c0311a900ce0198bad11a900de002803700ae01e4445403780060bfc01b87bf110d00de02b8004803f02240ab4005806a004401d800300a20014023822d0102007c10383530c2e0fdc2ef842513b6076c3f28037018902061168005003e222c4228891040e185c17f85df0102091a08bc1f30291040e05e8c1e81df099460f40ed808e221a073c033000500ee02380e7119600ec44340e7808e0044073803b00f5039e0088003007600cc45140db80060724054c5df000502060fa84250c2e026c25980810a8e2b3429481a501da07fc06d4003808e227c00181410152266a067c0af0696011c06e81bf044e28b41a08b790626039404c810480db1edc5d9855101ca03ac31d806c815304ac00bc52d19dd000e00b8103019e006c49b804b008e227c01a800312fe044409f4017802e2d540a9804b019e00d41928a8503ae24840888364806f0c3c05480ef0682039c10580368207033c0818153020f012c057834b081611fc051810101d61a2404e828f0889040e0678153002e236c1a780c915562482067c13d1211032602580bb0222101a049c0bb02220dea03cc0b1069e024a038c1090185015e058811706b6103420380c9050500e60848038802f005c490803512fe011c5d6889e802f054449b8017006a015a00bc04b002e1b143618bd900e2019c00983730212037a02bc017126e012c143890905fe018446d81411336055c35283bd126e012c00c835b03ae227c00b82871212018446d894f10ea01e41cf807f0116033c02b817515a9033e17f809b0e562714067817280f3005c025815700320d6c143806111b61024144828304de01e408381090d1a0de4028826b087e061c08183b882af02ec0aac1010812028c14141418282054e49b81518076011c44f40658a5601942108c35094a1eec23e40f789662ecc07b85250a56055a0a5c0ab014601ca0a3c0bb01e1044e06881128283011c44f813d12120d3c02880351b0e25fc09fcbad124104f6023803505fe29ba09dc0bb0201044e0898b5c811f0174047412b806a25fa090c03d01c90466090812b0229024e090811d02360a0c0494115880a101c13781be8217038c17a401580b60052077c0a9068503a604480e901dd041e00b810906f903ee057840a81df06341bd40c18fd21cc2048c7730fe6024203ec0c9018201f2072c0af02010256086810b0db9023e08686dc80ef0b2c008404380d6004a01cc01304e20de2008c011006a0012008c13d126e04ec46580110072011c44780d101ca079402140118276232c49d892910b601dc023888f0276232c068893b0022026c494885b0fe61f14396879f15aa015c04a85290a462eec2ed843d060a05ac07d808f16de058a04ac047111e33bc49d405780ae319456a4049820e07ba008c13d126e04fc0ec804907c2072c04a893b0276232c494885b00ee1cb4405801100a2179421f888f1266015c0c0854719de034408a8119094e368c29680ef0e8a067209fc13f15320c7444782ff06aa23e209fc13d039a24da09ec13d02763004465413b80a204fc09d893710b624cc027813c827f23e409e8353027624dc068805112661974209413b827604f6023888e827706e46634139876e07a2099c14b047904c60a5814680270584009412784b2004a02ec05d0025019e033801281b30364009411d8342004a035c06b002501be0378012823706bc00941178356004a088c3870025) (ReplayFast.packedGroup 6 0x1c02380270012004e06582790b12001c065800d0432014c07482fd063d003e09a889a8013231c1958886800f006c013801300ba0144023800700120a52003c01b008e01440258013001a009c1a780af01f604dc00382b5001e08cc08283110685002600d861f0bb2026c00b81e516a623ec482888b087a00243a987550eb61f0c4e488b50f4a05ac54c809e802f221c00ac8c717460e9a009c01b001a009c021805700f2014414a8035001a015c03c80b10096014400f8125018a0124013806100262244422888b1136226402f89d28027004c5d58902802700cc58f400d808e00340098207005e009c4434013803600342ec809b07d6005400b805d003a09e401180350026014446a884d119a006446b80c5087a12cc18086b1005601cc191807503c203dc37f855302b618840324023806a003400a801700ba09e401388d51886231a00cc00507120b2c0188102802f005c0f280351532260a00bc02711bd005600d800d0bb2190c04d83eb0d8e1a9430f8d59005e01ac6708829094e0b2416689c913e630645e0839f02f20054195806303ce0d840d18041007e16fa00ac01b0096024c20580c50272018a006c035001a34dc00a820711321a9463f8b30802b006c013800d006a010c00a8983041e237c0288c070521005601a800d1a6e005c1958903004a08642c4400d8036012c058807900760034103888b110e1a9422d8c6b073e031401b80390506019c06c810901861c72006c01b0162012c01d8079008600340288294801b01e401a80151206003429940158036014401186a5016200d4019802d08b603141cf8019006e019c06c828300e22dfa006c07901620d8400c804500ce03645f3800d002a09ac027880e804702c4025803b006a235406889d3018a006403380d9183e0034011801504d61e24027c04f00de093a02fc01b0bb20bfc21e8077042a08a407980f50d56035c02f875300aa2a140ee802080bf006c06b84b305fe026c3be87c31392277c668816b0b02017c05c402f805e006a03ac0d300e901de00d83b30c8a2e6203ac1f1167501ae30f82d680d3014c044821904e9018646388d70102213446a81130a420064299402d98d6006e000801b180e00d41a8802c800b00a400281c280bf142c034405d8052017408686d880a706fc008c089017608640aa400180020042004c1e5135900060048000809f0a140004043823e0002016c02d000100ce02f80008063362c0004029821e0002013c64f0001006e1f080008027341c000400d84c60002005c6290001001631780008007028409040018002001401a801b0022002c0018983004e09dc0294003801600d402380010136001400d801110d2000c0fb80e711aa0944030891b0bbe0c044d9882910621df44f987f701fe03f404b864307ee0032005c047000a00d400d800b0022000400980b1009600ec01980190a4200a400180050d4a0332014c0050d4a000c425888701a200a4364401980960064058803907fa01fc0358043010602cc1b78031028900e60258039006d00ce0008005006a006c00880130162012c01d80790016000c06281250f7e000c0198886807302c401c82828017081c000800500360044009804b0162000c01d8c010016237a01dc2510169004e002801b00220004001804f0432004c6218061004a00ec46340138006081c0278c01000a006c008800100ea018446f8013017a01da03ac00500360044000806103f2237a027cad9018900961a7811880471b0c012402181e60382006c9c5004227cc3be80050136000409280c5043e0c7c046802311160e7c0658036801709dc00586b90026025460f400181b600d4027800d009e000413c822e809f000c02785df0391013e01a8003010a013c4c188df121a01d41fb87e51392021a027c00500360044001800100a2011c03d8d37009e0d4446a81170829013e00181f3000a006c008861b1a8e07543f280c513921aec0fc8389009e2bd430083031209021e002800315ea2a2a042c16f00050006002801b0022012c02e810d011e0b2c36c86b704b62b94246800080c70d3c1ac88c6809302c4024823700c60a0a040c35b06b2221a03ec089028d01ce11087f502d5018e03e811d080d0126202840d023601f200ac3170091004e12080ee8017049c36b84350db1001e1a08d71068d00160028007001601cc106400b8016001c002801315de020407840138016001403e80e3081a005411b400180ba02cc0008012802b001c57786d900c60052041c043182e02ca005c005069e002a031c0830dad002e0038aef0016018c08040839b7e020a031c03d010a001c0028aef001603c40318073800a001c1c4822b0005018e36c806300e61b5c2fe8318810b001c0028aef0016083436c81010146029c06f40838bfa096a039c231009f07e46df825a8017000c00280070176002c09289d680170fec05d8aef038209dc6df8318800f000c002800b000e00d44c18051131a013c083804707ee33f4451404f809e01444c68035130601cc08b8359006a260c06480c5008e3072039c35904a2102c0568292809f01444c68035130621f4057890d008e013c451400780160014001800700e50206203840501ba04a2039c35900e602bc06780e507ee03ac205809d051d01ce1ac80510c2e00d403980eb02021a8c04e8351008e)) (q (ReplayFast.packedGroup 3 0x2e0038013000500160038003001a002402380351a6e014444d827900d21622001c00d0012000c013800f11be00a400280e5183e016c00586d4801f006c0068027001200d446a805111ae10f40238887180e17440038d37015e0d3c04d852d00da077a004c01b008e001c01380510012081c14a804304f2009c0238009002a081a004c01b004e011c02885d9000e00240078017112221144458b530022031400d843d05fe01dc10a809b137a2a1407c80d3018e077462d801900aa050c3aa4019803605740be8021025e024419a877f03c5004600d8007001a02ec008821900fa013402980dd00b200f404580e8802f) (ReplayFast.packedGroup 1 0x40038047001200d46038003000a081c13c80431ae9001600d800d0012301c2e88007008e00d469b80af069e026c002843d00162264296806d16b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h56 h58 h64 h90 h100 h108 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3805,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1649,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z328 71),Z3937,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1103,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z531,Z4040,Z531,Z531⟩,(R u57 (R u26 Z1242 26) 57),(R u108 (R Z2271 u100 100) 108),Z3324⟩,⟨⟨(R u71 Z740 71),Z4135,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1498,(R u57 Z2503 57),Z3593⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R u36 Z1723 36),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,(R u101 (R u71 Z2000 71) 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u108 Z579 108),Z4059,(R u108 Z579 108),(R u108 Z579 108)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2329,Z3410⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,Z1554,Z2573,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z994 u28 28),(R u36 Z1824 36),(R u56 Z2810 56)⟩,⟨⟨Z441,Z3978,Z441,Z441⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨⟨Z635,Z4082,Z635,Z635⟩,(R Z1389 u123 123),Z2369,Z3458⟩,⟨Z810,Z1578,Z2624,Z3715⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3917,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1025,(R u101 Z1892 101),(R u56 Z2869 56)⟩,⟨⟨Z484,Z3998,Z484,Z484⟩,(R u56 Z1200 56),(R Z2168 u122 122),Z3225⟩,⟨⟨Z702,Z4115,Z702,Z702⟩,Z1447,Z2420,Z3521⟩,⟨(R u26 Z869 26),Z1597,(R u56 Z2660 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z916 u90 90),(R Z1656 u128 128),Z2748⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3941,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1107,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨Z547,Z4044,Z547,Z547⟩,(R u57 Z1250 57),(R u37 Z2285 37),Z3331⟩,⟨⟨(R u71 Z748 71),Z4141,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1530,(R u121 Z2523 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,(R u36 Z1728 36),Z2784⟩,⟨⟨(R u1 Z392 1),Z3961,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1143 7),Z2052,(R u57 Z3111 57)⟩,⟨⟨(R u108 Z591 108),Z4065,(R u108 Z591 108),(R u108 Z591 108)⟩,Z1355,Z2346,Z3430⟩,⟨Z795,Z1558,(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3897,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,(R (R u36 Z1839 36) u44 44),Z2817⟩,⟨⟨(R u26 Z450 26),Z3983,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1182,Z2112,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4088,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1393 u123 123),Z2373,Z3488⟩,⟨(R u1 Z821 1),Z1582,(R Z2642 u123 123),Z3721⟩⟩,⟨⟨⟨Z285,Z3921,Z285,Z285⟩,(R Z1049 u5 5),(R u101 Z1899 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z496,Z4007,Z496,Z496⟩,Z1209,(R Z2193 u44 44),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z4119 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1472 u30 30),Z2434,Z3528⟩,⟨Z877,Z1604,Z2677,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z341 7),Z3946,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z567 u28 28),Z4050,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1276 121),(R u101 Z2304 101),Z3372⟩,⟨⟨Z761,(R Z4147 u48 48),Z761,Z761⟩,Z1540,Z2537,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,Z964,Z1757,Z2797⟩,⟨⟨(R u65 Z415 65),Z3966,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),Z2064,(R u57 Z3118 57)⟩,⟨⟨Z605,Z4070,Z605,Z605⟩,(R Z1365 u28 28),(R Z2351 u48 48),Z3436⟩,⟨Z799,Z1563,Z2594,Z3670⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,Z1006,(R (R u36 Z1843 36) u44 44),Z2850⟩,⟨⟨(R u26 Z456 26),Z3988,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u56 Z1189 56),(R (R Z2138 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z675 u30 30),Z4092,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1428,Z2382,Z3505⟩,⟨(R u65 Z849 65),Z1586,Z2647,Z3739⟩⟩,⟨⟨⟨Z293,(R Z3925 u48 48),Z293,Z293⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u57 Z2920 57)⟩,⟨⟨Z503,Z4011,Z503,Z503⟩,Z1220,(R u108 Z2201 108),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4123,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1488,(R u108 Z2468 108),Z3572⟩,⟨(R u26 Z881 26),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2700,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,Z935,(R u101 (R u65 Z1698 65) 101),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z362 71),Z3951,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1125,(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4055,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1282 u90 90),(R u101 Z2313 101),Z3385⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,(R Z1547 u90 90),(R Z2563 u58 58),Z3635⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z970,(R Z1762 u100 100),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z428 65),Z3972,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨Z626,Z4074,Z626,Z626⟩,Z1369,Z2361,Z3445⟩,⟨Z804,Z1568,Z2615,Z3708⟩⟩,⟨⟨⟨Z179,Z3908,Z179,Z179⟩,Z1020,(R u37 (R Z1888 u5 5) 37),(R Z2857 u120 120)⟩,⟨⟨Z462,(R Z3992 u48 48),Z462,Z462⟩,(R u56 Z1195 56),(R (R Z2143 u44 44) u58 58),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z682,Z4100,Z682,Z682⟩,(R u124 Z1438 124),Z2409,Z3512⟩,⟨Z864,Z1591,(R u56 (R u36 Z2653 36) 56),Z3752⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3929,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1097 u30 30),(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,(R Z1232 u120 120),(R u124 (R u108 Z2259 108) 124),Z3317⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1494,(R u57 Z2490 57),Z3578⟩,⟨Z891,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1653,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z330 71),Z3938,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1104,(R u101 Z1936 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z538,Z4041,Z538,Z538⟩,(R u57 (R u26 Z1244 26) 57),Z2276,Z3325⟩,⟨⟨(R u71 Z742 71),Z4138,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1499,Z2511,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,(R u36 Z1724 36),Z2770⟩,⟨⟨Z386,Z3958,Z386,Z386⟩,(R u7 Z1135 7),Z2011,Z3105⟩,⟨⟨(R u108 Z581 108),Z4060,(R u108 Z581 108),(R u108 Z581 108)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2335,Z3412⟩,⟨⟨Z788,Z4167,Z788,Z788⟩,Z1555,Z2579,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z995 u28 28),(R u36 Z1825 36),(R u56 Z2811 56)⟩,⟨⟨(R u26 Z443 26),Z3979,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R u121 Z3149 121)⟩,⟨⟨Z637,Z4085,Z637,Z637⟩,(R Z1390 u123 123),Z2370,Z3469⟩,⟨Z811,Z1579,Z2627,Z3716⟩⟩,⟨⟨⟨Z261,Z3918,Z261,Z261⟩,Z1032,(R u101 Z1895 101),(R u56 Z2875 56)⟩,⟨⟨(R Z490 u90 90),Z4000,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u56 Z1201 56),Z2170,Z3231⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,(R Z1468 u30 30),Z2430,Z3524⟩,⟨(R u26 Z873 26),Z1598,(R u36 Z2663 36),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R Z1657 u128 128),Z2753⟩,⟨⟨Z334,Z3943,Z334,Z334⟩,Z1109,(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z548,Z4045,Z548,Z548⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3335⟩,⟨⟨(R u71 Z749 71),Z4142,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1534,(R u121 Z2525 121),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,Z1729,Z2786⟩,⟨⟨(R u1 Z396 1),Z3963,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1145 7),(R (R Z2058 u100 100) u120 120),(R u57 Z3112 57)⟩,⟨⟨Z593,Z4066,Z593,Z593⟩,(R Z1362 u28 28),Z2347,Z3432⟩,⟨Z796,Z1559,(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,Z1001,(R (R u36 Z1840 36) u44 44),Z2824⟩,⟨⟨(R u26 Z452 26),Z3984,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1184,Z2117,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z652,(R Z4089 u48 48),Z652,Z652⟩,Z1425,Z2374,Z3500⟩,⟨(R u1 Z823 1),Z1583,(R Z2644 u123 123),Z3722⟩⟩,⟨⟨⟨Z287,Z3922,Z287,Z287⟩,Z1051,(R u101 Z1901 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z497,Z4008,Z497,Z497⟩,Z1210,(R Z2194 u44 44),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z710 7),Z4120,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1473,(R u108 Z2462 108),Z3530⟩,⟨(R u26 Z878 26),Z1606,(R u124 Z2682 124),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3832,(R u65 Z33 65),(R u65 Z33 65)⟩,Z924,(R u37 (R u1 Z1677 1) 37),Z2758⟩,⟨⟨(R u7 Z342 7),Z3947,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4051,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u121 Z1277 121),(R u101 Z2307 101),Z3380⟩,⟨⟨Z764,(R Z4148 u48 48),Z764,Z764⟩,Z1541,Z2541,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,Z1758,Z2798⟩,⟨⟨(R u65 Z418 65),Z3967,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1158 71),(R u57 Z2067 57),(R u57 Z3123 57)⟩,⟨⟨Z609,Z4071,Z609,Z609⟩,(R Z1366 u28 28),(R Z2353 u48 48),Z3437⟩,⟨Z800,Z1564,Z2601,Z3674⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3905,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1017,(R (R u36 Z1844 36) u44 44),(R Z2853 u120 120)⟩,⟨⟨(R u26 Z457 26),Z3989,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u56 Z1191 56),(R (R Z2140 u44 44) u58 58),Z3193⟩,⟨⟨(R Z677 u30 30),Z4093,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u124 Z1429 124),Z2394,Z3508⟩,⟨(R u65 Z851 65),Z1588,(R u56 Z2648 56),Z3745⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3926 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1073 u69 69),(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨⟨Z509,Z4015,Z509,Z509⟩,Z1222,(R Z2222 u123 123),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4128,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1489,(R u108 Z2474 108),Z3574⟩,⟨(R u26 Z882 26),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2703 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3839,(R u1 Z38 1),(R u1 Z38 1)⟩,Z938,(R u101 (R u65 Z1703 65) 101),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z363 71),Z3952,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1126,(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z575,Z4056,Z575,Z575⟩,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R u101 Z2317 101),Z3386⟩,⟨⟨(R Z780 u48 48),Z4156,(R Z780 u48 48),(R Z780 u48 48)⟩,(R Z1548 u90 90),(R Z2565 u58 58),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z971,Z1765,Z2806⟩,⟨⟨(R u65 Z431 65),(R Z3973 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨Z628,Z4077,Z628,Z628⟩,Z1372,Z2362,Z3446⟩,⟨Z806,Z1569,Z2616,Z3710⟩⟩,⟨⟨⟨Z181,Z3909,Z181,Z181⟩,Z1021,(R u101 Z1889 101),(R u56 Z2860 56)⟩,⟨⟨Z467,Z3993,Z467,Z467⟩,(R u56 Z1197 56),(R u108 Z2145 108),(R Z3209 u122 122)⟩,⟨⟨Z699,Z4101,Z699,Z699⟩,(R u124 Z1439 124),Z2411,Z3514⟩,⟨Z865,Z1592,(R u56 Z2654 56),Z3753⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3930,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1098 u30 30),(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨Z523,Z4036,Z523,Z523⟩,(R Z1233 u120 120),(R u124 (R u108 Z2261 108) 124),Z3319⟩,⟨⟨(R u71 Z733 71),Z4132,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1495,(R u57 Z2493 57),Z3579⟩,⟨Z894,Z1633,Z2722,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,(R Z1654 u128 128),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z331 71),Z3939,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1105,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z541,Z4042,Z541,Z541⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2278 37),Z3327⟩,⟨⟨(R u71 Z745 71),Z4139,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1528,(R u121 Z2516 121),Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z947,(R u36 Z1726 36),Z2771⟩,⟨⟨Z387,Z3959,Z387,Z387⟩,(R u7 Z1137 7),(R u56 (R u36 Z2023 36) 56),(R u57 Z3106 57)⟩,⟨⟨Z586,Z4063,Z586,Z586⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2336,Z3424⟩,⟨Z790,Z1556,Z2580,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3895,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z996 u28 28),(R u36 Z1830 36),(R u56 Z2813 56)⟩,⟨⟨Z444,Z3980,Z444,Z444⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨Z644,Z4086,Z644,Z644⟩,(R Z1391 u123 123),Z2371,Z3471⟩,⟨(R u1 Z814 1),Z1580,Z2633,Z3718⟩⟩,⟨⟨⟨Z267,Z3919,Z267,Z267⟩,(R Z1044 u5 5),(R u101 Z1896 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z491 u90 90),Z4001,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u56 Z1202 56),(R Z2191 u44 44),(R Z3232 u64 64)⟩,⟨⟨Z704,Z4117,Z704,Z704⟩,(R Z1469 u30 30),Z2432,Z3525⟩,⟨(R u26 Z875 26),Z1600,(R u56 (R u36 Z2666 36) 56),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,(R Z1658 u128 128),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z336 7),Z3944,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1110,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,(R u57 Z1254 57),(R u37 Z2294 37),Z3337⟩,⟨⟨Z754,Z4145,Z754,Z754⟩,Z1535,(R u121 Z2529 121),Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z958,Z1737,Z2788⟩,⟨⟨(R u1 Z398 1),Z3964,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),(R (R Z2060 u100 100) u120 120),(R u57 Z3116 57)⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,(R Z1363 u28 28),Z2348,Z3433⟩,⟨Z797,Z1560,(R Z2592 u122 122),Z3666⟩⟩,⟨⟨⟨Z155,Z3899,Z155,Z155⟩,Z1003,(R u36 Z1841 36),Z2832⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,(R u56 Z1186 56),Z2124,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z659,(R Z4090 u48 48),Z659,Z659⟩,Z1426,Z2375,Z3501⟩,⟨(R u65 Z840 65),Z1584,(R Z2645 u123 123),Z3724⟩⟩,⟨⟨⟨Z288,Z3923,Z288,Z288⟩,Z1054,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z499,Z4009,Z499,Z499⟩,Z1213,(R Z2195 u44 44),(R Z3236 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4121,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1484,Z2465,Z3534⟩,⟨(R u26 Z879 26),Z1614,(R u124 Z2688 124),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,(R u37 (R u1 Z1678 1) 37),Z2762⟩,⟨⟨(R u7 Z343 7),Z3949,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1123,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4052,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u121 Z1279 121),(R u101 Z2310 101),Z3382⟩,⟨⟨Z770,(R Z4151 u48 48),Z770,Z770⟩,Z1542,Z2560,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,(R Z1759 u100 100),Z2799⟩,⟨⟨(R u65 Z422 65),Z3970,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨⟨(R Z620 u5 5),(R Z4072 u48 48),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1367,Z2358,Z3439⟩,⟨Z801,Z1565,Z2607,Z3677⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3906,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1018,(R u37 Z1873 37),(R Z2855 u120 120)⟩,⟨⟨(R u26 Z459 26),Z3990,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1193,(R (R Z2141 u44 44) u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z679,Z4094,Z679,Z679⟩,(R u124 Z1430 124),Z2401,Z3509⟩,⟨(R u65 Z853 65),Z1589,(R u36 Z2650 36),Z3746⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3927,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1075 u69 69),(R u37 Z1909 37),(R u57 Z2922 57)⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,Z1225,(R u124 (R u108 Z2252 108) 124),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4129,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1490,(R Z2485 u128 128),Z3575⟩,⟨(R u26 Z884 26),(R (R Z1630 u30 30) u64 64),(R u37 Z2710 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,Z940,(R u101 (R u65 Z1704 65) 101),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z366 71),(R Z3953 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1127,(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨⟨(R u108 Z576 108),Z4057,(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2320 101),Z3388⟩,⟨⟨(R Z782 u48 48),Z4157,(R Z782 u48 48),(R Z782 u48 48)⟩,(R Z1551 u90 90),(R Z2566 u58 58),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z973,(R u36 Z1773 36),(R u56 Z2807 56)⟩,⟨⟨Z436,Z3974,Z436,Z436⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u121 Z3142 121)⟩,⟨⟨Z631,Z4078,Z631,Z631⟩,Z1378,Z2365,Z3449⟩,⟨Z807,Z1571,Z2618,Z3712⟩⟩,⟨⟨⟨Z184,Z3910,Z184,Z184⟩,Z1022,(R u101 Z1890 101),(R u56 Z2862 56)⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,(R u56 Z1198 56),Z2148,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z700,Z4102,Z700,Z700⟩,(R u124 Z1440 124),Z2414,Z3515⟩,⟨(R u26 Z866 26),Z1594,(R u36 Z2657 36),Z3754⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3935,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1100 u30 30),Z1931,(R u57 Z2926 57)⟩,⟨⟨Z525,Z4037,Z525,Z525⟩,Z1235,(R u124 (R u108 Z2265 108) 124),Z3321⟩,⟨⟨(R u71 Z736 71),(R Z4133 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1496,(R u57 Z2497 57),Z3589⟩,⟨Z897,Z1637,(R u101 Z2729 101),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z912 u90 90),(R Z1655 u128 128),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z332 71),Z3940,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1106,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z546,(R Z4043 u48 48),Z546,Z546⟩,(R u57 Z1248 57),(R u37 Z2281 37),Z3328⟩,⟨⟨(R u71 Z746 71),(R Z4140 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1529,(R u121 Z2519 121),Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,(R u36 Z1727 36),Z2773⟩,⟨⟨(R u1 Z389 1),Z3960,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1141 7),(R u56 (R u36 Z2030 36) 56),(R u57 Z3110 57)⟩,⟨⟨(R u108 Z587 108),Z4064,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1341,Z2339,Z3427⟩,⟨Z794,Z1557,(R Z2588 u122 122),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3896,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,(R u36 Z1831 36),(R u56 Z2815 56)⟩,⟨⟨(R u26 Z446 26),Z3982,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1177,(R u121 Z2109 121),Z3158⟩,⟨⟨(R Z647 u69 69),Z4087,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1392 u123 123),Z2372,Z3472⟩,⟨(R u1 Z817 1),Z1581,(R Z2641 u123 123),Z3719⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3920,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),(R u101 Z1898 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z493,Z4002,Z493,Z493⟩,Z1203,(R Z2192 u44 44),(R Z3233 u64 64)⟩,⟨⟨Z705,(R Z4118 u48 48),Z705,Z705⟩,(R Z1470 u30 30),Z2433,Z3527⟩,⟨Z876,Z1603,(R u124 Z2675 124),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R u37 (R u1 Z1666 1) 37),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z339 7),Z3945,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1112,Z1957,(R u121 Z2944 121)⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R u121 Z1274 121),Z2299,Z3339⟩,⟨⟨Z758,Z4146,Z758,Z758⟩,Z1536,(R u121 Z2532 121),Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,Z1755,Z2796⟩,⟨⟨Z410,Z3965,Z410,Z410⟩,(R u7 Z1148 7),(R (R Z2062 u100 100) u120 120),(R u57 Z3117 57)⟩,⟨⟨Z602,Z4069,Z602,Z602⟩,(R Z1364 u28 28),Z2349,Z3434⟩,⟨Z798,Z1562,(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3900,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1004,(R (R u36 Z1842 36) u44 44),Z2843⟩,⟨⟨(R u26 Z454 26),Z3986,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1187,Z2135,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z673 u30 30),Z4091,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u124 Z1427 124),Z2376,Z3503⟩,⟨(R u65 Z847 65),Z1585,(R Z2646 u123 123),Z3733⟩⟩,⟨⟨⟨Z290,Z3924,Z290,Z290⟩,Z1058,Z1905,(R u57 Z2919 57)⟩,⟨⟨Z500,(R Z4010 u48 48),Z500,Z500⟩,Z1219,Z2196,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4122,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1487,(R u108 Z2466 108),Z3545⟩,⟨Z880,(R (R Z1627 u28 28) u30 30),(R (R Z2696 u100 100) u120 120),Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,Z932,(R u101 (R u65 Z1692 65) 101),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z344 7),Z3950,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4054,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3384⟩,⟨⟨Z772,(R Z4152 u48 48),Z772,Z772⟩,Z1546,(R Z2562 u58 58),Z3620⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z969,(R Z1760 u100 100),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z424 65),Z3971,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u121 Z3136 121)⟩,⟨⟨(R Z621 u5 5),Z4073,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1368,Z2359,Z3441⟩,⟨Z803,Z1566,Z2613,Z3707⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3907,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1019,(R u37 Z1885 37),(R Z2856 u120 120)⟩,⟨⟨(R u26 Z460 26),Z3991,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1194,(R Z2142 u58 58),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z680,Z4099,Z680,Z680⟩,Z1437,(R Z2406 u48 48),Z3510⟩,⟨Z859,Z1590,Z2651,Z3750⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3928,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1076,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨⟨Z514,Z4034,Z514,Z514⟩,(R Z1231 u120 120),(R u124 (R u108 Z2255 108) 124),(R Z3263 u123 123)⟩,⟨⟨(R u7 Z723 7),Z4130,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1493,Z2488,Z3577⟩,⟨Z887,(R (R Z1631 u28 28) u64 64),(R u37 Z2712 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3841,(R u1 Z41 1),(R u1 Z41 1)⟩,Z943,Z1712,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z368 71),Z3954,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1128,(R u101 (R u71 Z1999 71) 101),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z578,(R Z4058 u48 48),Z578,Z578⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2325,Z3390⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,Z1553,(R Z2567 u58 58),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z992 u28 28),(R Z1813 u100 100),(R u56 Z2808 56)⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨⟨Z632,Z4081,Z632,Z632⟩,Z1388,Z2367,Z3452⟩,⟨Z809,Z1574,Z2619,Z3713⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3914,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1023,(R u101 Z1891 101),(R u56 Z2863 56)⟩,⟨⟨Z477,Z3997,Z477,Z477⟩,Z1199,(R u108 Z2154 108),Z3211⟩,⟨⟨Z701,Z4114,Z701,Z701⟩,(R Z1441 u90 90),Z2418,Z3519⟩,⟨Z868,Z1595,(R u56 (R u36 Z2659 36) 56),Z3756⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3936,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1102 u30 30),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,(R u57 (R u26 Z1239 26) 57),(R u124 (R u108 Z2268 108) 124),Z3322⟩,⟨⟨(R u71 Z739 71),Z4134,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1497,(R u57 Z2499 57),Z3591⟩,⟨Z902,Z1638,(R u101 Z2732 101),Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
