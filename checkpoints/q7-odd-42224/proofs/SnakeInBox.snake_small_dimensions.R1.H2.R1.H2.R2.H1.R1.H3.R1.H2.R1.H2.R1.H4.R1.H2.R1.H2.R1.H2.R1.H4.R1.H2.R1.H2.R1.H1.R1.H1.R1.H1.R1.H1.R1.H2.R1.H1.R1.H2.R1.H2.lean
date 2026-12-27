import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1688557 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7315497029) (lf 3391829) (lf 141839281831940)) (node (lf 1261038684137005078) (lf 12913288357382577635358) (lf 125355600674856) (lf 1261038684137005078)) (node (lf 819750800968704162) (lf 7047094321) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 31339772715033) (lf 140754468831452) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 92369178402948) (lf 12544308438262509879364) (lf 3457381) (lf 92369178402948)) (node (lf 6375612447) (lf 128108474425509) (lf 1736788) (lf 6375612447)) (node (lf 129754184630436) (lf 2056419) (lf 129754184630436) (lf 129754184630436)) (node (lf 69823350956079) (lf 141304359002305) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 11879587985) (lf 999917878962176198) (lf 3441021) (lf 11879587985)) (node (lf 4362346525) (lf 1071984270166769830) (lf 4362346525) (lf 4362346525)) (node (lf 1450033) (lf 17248887001) (lf 1450033) (lf 1450033)) (node (lf 140200551866543) (lf 3244303) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1745029) (lf 8389369941) (lf 1245208) (lf 1745029)) (node (lf 15369281699) (lf 8389501035) (lf 15369281699) (lf 15369281699)) (node (lf 1466515) (lf 17114816747) (lf 1466515) (lf 1466515)) (node (lf 1613893) (lf 3359031) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1089541) (lf 15906611405) (lf 3408215) (lf 1089541)) (node (lf 10805780617) (lf 193520355475536) (lf 1490998) (lf 10805780617)) (node (lf 89464347826477860678582308) (lf 1007733) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1126004372998078634) (lf 14093884496544902529118) (lf 1126004372998078634) (lf 1126004372998078634))) (node (node (lf 1302673) (lf 119311307530437) (lf 3375473) (lf 1302673)) (node (lf 6375858207) (lf 1044961022799544484) (lf 2064508) (lf 6375858207)) (node (lf 7449485359) (lf 1859763) (lf 7449485359) (lf 7449485359)) (node (lf 69823216705583) (lf 3195139) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 1237139) (lf 14564384981) (lf 3359103) (lf 1237139)) (node (lf 4362346513) (lf 7047258153) (lf 4362346513) (lf 4362346513)) (node (lf 4362477585) (lf 2056315) (lf 4362477585) (lf 4362477585)) (node (lf 9371810785588751483038) (lf 3326231) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 30238650343447) (lf 68725718556749) (lf 139648178307096) (lf 30238650343447)) (node (lf 1351813) (lf 8389501005) (lf 1351813) (lf 1351813)) (node (lf 12550824099) (lf 2072701) (lf 12550824099) (lf 12550824099)) (node (lf 125358017388676) (lf 3522871) (lf 125358017388676) (lf 125358017388676)))) (node (node (node (lf 1122437) (lf 5839167571) (lf 3375457) (lf 1122437)) (node (lf 120409073868947) (lf 7181475939) (lf 1523770) (lf 120409073868947)) (node (lf 1342130966160039970) (lf 1007735) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 68723839311931) (lf 14093884494345342271550) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 5435957261) (lf 1761367) (lf 3506545) (lf 5435957261)) (node (lf 10671579287) (lf 128108608643271) (lf 125358687682646) (lf 10671579287)) (node (lf 11879702695) (lf 8389566549) (lf 11879702695) (lf 11879702695)) (node (lf 140200686117051) (lf 3449251) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1253523) (lf 14967087323) (lf 3473791) (lf 1253523)) (node (lf 11208532131) (lf 128108541542568) (lf 11208532131) (lf 11208532131)) (node (lf 12953460881) (lf 8389615675) (lf 12953460881) (lf 12953460881)) (node (lf 11806208975238779568176) (lf 3522841) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 118209782161559) (lf 139103053652125) (lf 1277980) (lf 118209782161559)) (node (lf 30239321546787) (lf 16980484301) (lf 30239321546787) (lf 30239321546787)) (node (lf 93696104730989123407855654) (lf 14020088513050138345532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 181426532859980) (lf 3440961) (lf 181426532859980) (lf 181426532859980)))) (node (node (node (lf 22541666164741) (lf 14295916691) (lf 3514795) (lf 22541666164741)) (node (lf 10478164998020239958028) (lf 15504007331) (lf 1572928) (lf 10478164998020239958028)) (node (lf 15906250923) (lf 1007667) (lf 15906250923) (lf 15906250923)) (node (lf 35738356244535) (lf 1153061709118423230) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 5436088337) (lf 119311441748167) (lf 3219847) (lf 5436088337)) (node (lf 1318945) (lf 128108608413863) (lf 139653412798566) (lf 1318945)) (node (lf 12819226795) (lf 8523800631) (lf 12819226795) (lf 12819226795)) (node (lf 140200686117039) (lf 3227913) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 1253509) (lf 1810525) (lf 92369177608216) (lf 1253509)) (node (lf 15235113123) (lf 16040943843) (lf 15235113123) (lf 15235113123)) (node (lf 3691405331) (lf 17114833147) (lf 3691405331) (lf 3691405331)) (node (lf 11806208974138999439392) (lf 3424553) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 963857191877664914) (lf 1826911) (lf 139648446742556) (lf 963857191877664914)) (node (lf 100617059377319) (lf 8523735087) (lf 100617059377319) (lf 100617059377319)) (node (lf 104465887019158) (lf 139105067180253) (lf 104465887019158) (lf 104465887019158)) (node (lf 15705260236) (lf 3227975) (lf 15705260236) (lf 15705260236))))) (node (node (node (node (lf 1335429) (lf 5167947789) (lf 3424597) (lf 1335429)) (node (lf 1261038684137005064) (lf 140202699612375) (lf 126455112319016) (lf 1261038684137005064)) (node (lf 1035923583082487970) (lf 1657385143260479536) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 35737953443865) (lf 2089087) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 1207006482650996740) (lf 1531274456545771588) (lf 3424615) (lf 1207006482650996740)) (node (lf 4228112411) (lf 130307766132901) (lf 1753174) (lf 4228112411)) (node (lf 129754184630412) (lf 2056403) (lf 129754184630412) (lf 129754184630412)) (node (lf 69823350956063) (lf 17249067201) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 7674638256168252833928) (lf 999917878962176150) (lf 3473789) (lf 7674638256168252833928)) (node (lf 35736342700049) (lf 1908841) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362477615) (lf 2097384) (lf 4362477615) (lf 4362477615)) (node (lf 140200551866527) (lf 3260687) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 954848893111255172) (lf 6241820701) (lf 116558433779736) (lf 954848893111255172)) (node (lf 1384613) (lf 68726792478821) (lf 1384613) (lf 1384613)) (node (lf 12550856883) (lf 17114816731) (lf 12550856883) (lf 12550856883)) (node (lf 55531042086981) (lf 3408183) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 872488965) (lf 663629) (lf 3424599) (lf 872488965)) (node (lf 1269787) (lf 193520355475488) (lf 117659958689846) (lf 1269787)) (node (lf 128104447402149) (lf 958563) (lf 128104447402149) (lf 128104447402149)) (node (lf 1126004372998078618) (lf 14093884496544902529086) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 1433745) (lf 14832836821) (lf 3408241) (lf 1433745)) (node (lf 10805829783) (lf 1062975421309026468) (lf 2080894) (lf 10805829783)) (node (lf 7449468971) (lf 1728691) (lf 7449468971) (lf 7449468971)) (node (lf 69823216672815) (lf 3285391) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1269907) (lf 14564384921) (lf 3383707) (lf 1269907)) (node (lf 725166411895472272) (lf 15638257893) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 12953460911) (lf 8523849851) (lf 12953460911) (lf 12953460911)) (node (lf 9371806279240076607646) (lf 3375385) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 47832447000599) (lf 68725718556701) (lf 92369446043676) (lf 47832447000599)) (node (lf 1876133) (lf 139104127639781) (lf 1876133) (lf 1876133)) (node (lf 12550824083) (lf 14020088513050675347548) (lf 12550824083) (lf 12550824083)) (node (lf 21878325319) (lf 3359035) (lf 21878325319) (lf 21878325319)))) (node (node (node (lf 1155205) (lf 6107603027) (lf 3408225) (lf 1155205)) (node (lf 1286173) (lf 15504023779) (lf 116560715481146) (lf 1286173)) (node (lf 12550758563) (lf 974931) (lf 12550758563) (lf 12550758563)) (node (lf 68723570860061) (lf 141304358887615) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 2214731785) (lf 12618104422856248672326) (lf 3252619) (lf 2214731785)) (node (lf 12819095707) (lf 128108608643239) (lf 126458199326806) (lf 12819095707)) (node (lf 12819243183) (lf 7852564565) (lf 12819243183) (lf 12819243183)) (node (lf 106115691372719) (lf 3547567) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1286291) (lf 16846135515) (lf 3506559) (lf 1286291)) (node (lf 11476967587) (lf 7449960491) (lf 11476967587) (lf 11476967587)) (node (lf 106114751733905) (lf 8523833451) (lf 106114751733905) (lf 106114751733905)) (node (lf 11806208975238779568160) (lf 3391773) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 118209782145171) (lf 995415378645057692) (lf 116558702215196) (lf 118209782145171)) (node (lf 30239724216359) (lf 1957999) (lf 30239724216359) (lf 30239724216359)) (node (lf 93696104730989123407855638) (lf 14020088509751603462204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794253) (lf 3473729) (lf 1794253) (lf 1794253)))) (node (node (node (lf 22541666230281) (lf 14698602707) (lf 3539297) (lf 22541666230281)) (node (lf 990879889489084556) (lf 1053968771944571042) (lf 116561118134336) (lf 990879889489084556)) (node (lf 15906201765) (lf 811091) (lf 15906201765) (lf 15906201765)) (node (lf 35738356244527) (lf 1153061708313116862) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 5436219409) (lf 119311441748119) (lf 3375485) (lf 5436219409)) (node (lf 4362346527) (lf 1071984270166999238) (lf 4362346527) (lf 4362346527)) (node (lf 12819226791) (lf 7986798679) (lf 12819226791) (lf 12819226791)) (node (lf 140200686117023) (lf 3195149) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1745049) (lf 6241869909) (lf 100065759117336) (lf 1745049)) (node (lf 1351717) (lf 16846282987) (lf 1351717) (lf 1351717)) (node (lf 1499315) (lf 16980599019) (lf 1499315) (lf 1499315)) (node (lf 140750441922736) (lf 3506473) (lf 140750441922736) (lf 140750441922736))) (node (node (lf 963870386017198226) (lf 8523604059) (lf 100066832859176) (lf 963870386017198226)) (node (lf 127005875314855) (lf 131407344877742) (lf 127005875314855) (lf 127005875314855)) (node (lf 100617260679318) (lf 1153060609606910172) (lf 100617260679318) (lf 100617260679318)) (node (lf 1679437) (lf 3195211) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1335443) (lf 7315496973) (lf 3539285) (lf 1335443)) (node (lf 10805780631) (lf 140202699579551) (lf 138549740404776) (lf 10805780631)) (node (lf 1035927981531652258) (lf 1657384043480219696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 94905178124558541550665770) (lf 69827243663455) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 385041) (lf 1531287651155091538) (lf 3457383) (lf 385041)) (node (lf 4228112407) (lf 1062977070778040516) (lf 1867876) (lf 4228112407)) (node (lf 129754184581260) (lf 2056371) (lf 129754184581260) (lf 129754184581260)) (node (lf 34638576148527) (lf 17249050817) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 1204243) (lf 972895731106496662) (lf 3506557) (lf 1204243)) (node (lf 2214797329) (lf 7047274597) (lf 2214797329) (lf 2214797329)) (node (lf 35737416572945) (lf 2097368) (lf 35737416572945) (lf 35737416572945)) (node (lf 140200551833775) (lf 3211543) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1237015) (lf 6241755165) (lf 117657945423896) (lf 1237015)) (node (lf 11342749829) (lf 8389501029) (lf 11342749829) (lf 11342749829)) (node (lf 12282388643) (lf 17114816699) (lf 12282388643) (lf 12282388643)) (node (lf 55531042021381) (lf 3424567) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 4630585349) (lf 663569) (lf 3277151) (lf 4630585349)) (node (lf 32437673631771) (lf 193520355377184) (lf 125356540198966) (lf 32437673631771)) (node (lf 792726454291169416) (lf 958547) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1126002723126591642) (lf 14093884496544902398014) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 1433759) (lf 14564368581) (lf 3457393) (lf 1433759)) (node (lf 12819112095) (lf 1892455) (lf 138552693194836) (lf 12819112095)) (node (lf 7449468967) (lf 137454121795762) (lf 7449468967) (lf 7449468967)) (node (lf 69823216672799) (lf 3293443) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 1728659) (lf 14564368537) (lf 3408255) (lf 1728659)) (node (lf 864779649745649816) (lf 15638257833) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106114751783081) (lf 8389615723) (lf 106114751783081) (lf 106114751783081)) (node (lf 1581121) (lf 3424537) (lf 1581121) (lf 1581121))) (node (node (lf 10256777031044749778962) (lf 139103053766869) (lf 100066027552796) (lf 10256777031044749778962)) (node (lf 15369281669) (lf 16980484331) (lf 15369281669) (lf 15369281669)) (node (lf 1458340) (lf 14020088513050675347516) (lf 1458340) (lf 1458340)) (node (lf 1753287) (lf 3375425) (lf 1753287) (lf 1753287)))) (node (node (node (lf 1351813) (lf 5704933395) (lf 3440993) (lf 1351813)) (node (lf 51131384602653) (lf 15369789603) (lf 138550948364346) (lf 51131384602653)) (node (lf 1053944579064422562) (lf 1007715) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68723839311901) (lf 1153061709118554334) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 3288473609) (lf 12618104422856248672278) (lf 3449251) (lf 3288473609)) (node (lf 12819095703) (lf 131407277777095) (lf 139652339056726) (lf 12819095703)) (node (lf 16040468655) (lf 8523800679) (lf 16040468655) (lf 16040468655)) (node (lf 106115691372703) (lf 3383707) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1745043) (lf 14832853147) (lf 3539327) (lf 1745043)) (node (lf 15235063971) (lf 16040960235) (lf 15235063971) (lf 15235063971)) (node (lf 3959873587) (lf 8523833435) (lf 3959873587) (lf 3959873587)) (node (lf 11806208975238779502624) (lf 3440925) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 118209782210711) (lf 1135028616763703452) (lf 117658213859356) (lf 118209782210711)) (node (lf 56628540153895) (lf 8523735147) (lf 56628540153895) (lf 56628540153895)) (node (lf 93696104703966975552176150) (lf 141304224768237) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1925325) (lf 3506497) (lf 1925325) (lf 1925325)))) (node (node (node (lf 1188972292932182020) (lf 14430134419) (lf 3391845) (lf 1188972292932182020)) (node (lf 1302559) (lf 1876069) (lf 117660629778496) (lf 1302559)) (node (lf 15906201741) (lf 811059) (lf 15906201741) (lf 15906201741)) (node (lf 69823350956091) (lf 1148555359906676926) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 10805715085) (lf 122610110881943) (lf 3391869) (lf 10805715085)) (node (lf 35736342732825) (lf 1071984270166999206) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040452263) (lf 7986798647) (lf 16040452263) (lf 16040452263)) (node (lf 105015911309471) (lf 3162383) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1286277) (lf 68725718605909) (lf 102264782405656) (lf 1286277)) (node (lf 11342749859) (lf 1941613) (lf 11342749859) (lf 11342749859)) (node (lf 1532083) (lf 16980599003) (lf 1532083) (lf 1532083)) (node (lf 140750441922720) (lf 3309867) (lf 140750441922720) (lf 140750441922720))) (node (node (lf 1253401) (lf 8523604055) (lf 1376296) (lf 1253401)) (node (lf 127005875298467) (lf 139654017663150) (lf 127005875298467) (lf 127005875298467)) (node (lf 35737953558569) (lf 140754468946156) (lf 35737953558569) (lf 35737953558569)) (node (lf 5436448837) (lf 3260747) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 10872832132) (lf 13758931085) (lf 3359063) (lf 10872832132)) (node (lf 119307280507017) (lf 139652943790238) (lf 102266795671606) (lf 119307280507017)) (node (lf 1384489) (lf 974965) (lf 1384489) (lf 1384489)) (node (lf 94905178124558541550665754) (lf 69826438225983) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 148437157003280) (lf 1531287651155091524) (lf 3285391) (lf 148437157003280)) (node (lf 6375596055) (lf 1062977070778040484) (lf 1884262) (lf 6375596055)) (node (lf 4228259887) (lf 1859795) (lf 4228259887) (lf 4228259887)) (node (lf 69823216705591) (lf 141304291885248) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1812127763) (lf 999917328870719638) (lf 3539325) (lf 1812127763)) (node (lf 4362346521) (lf 7047274537) (lf 4362346521) (lf 4362346521)) (node (lf 4362477609) (lf 1900760) (lf 4362477609) (lf 4362477609)) (node (lf 140200551833759) (lf 3277079) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 30238247673875) (lf 8389369885) (lf 138548666662936) (lf 30238247673875)) (node (lf 15369314469) (lf 7315693645) (lf 15369314469) (lf 15369314469)) (node (lf 12282388627) (lf 16846119099) (lf 12282388627) (lf 12282388627)) (node (lf 125908377247941) (lf 3473719) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 4630618117) (lf 1712332) (lf 3318163) (lf 4630618117)) (node (lf 50031738724379) (lf 193520221159456) (lf 139650191573046) (lf 50031738724379)) (node (lf 1044928033423917192) (lf 958515) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738222026781) (lf 14093884496544365527102) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11678236816) (lf 990910679573217476) (lf 3482023) (lf 11678236816)) (node (lf 14966595743) (lf 108203214782563847118798886) (lf 139652204838996) (lf 14966595743)) (node (lf 7449600047) (lf 8389566565) (lf 7449600047) (lf 7449600047)) (node (lf 106115691405495) (lf 3350935) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 10403111059) (lf 119311374647448) (lf 3441023) (lf 10403111059)) (node (lf 864779649611399312) (lf 15638241449) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12953460905) (lf 8389615707) (lf 12953460905) (lf 12953460905)) (node (lf 96716463925156082222497824) (lf 3490073) (lf 96716463925156082222497824) (lf 96716463925156082222497824))) (node (node (lf 10256777044239291965458) (lf 139103053766813) (lf 102265050841116) (lf 10256777044239291965458)) (node (lf 1368103) (lf 16980484325) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 14020088513050675216444) (lf 1499191) (lf 1499191)) (node (lf 1884359) (lf 3408193) (lf 1884359) (lf 1884359)))) (node (node (node (lf 1613957) (lf 14430150867) (lf 3490145) (lf 1613957)) (node (lf 10478164998020239958042) (lf 15772475619) (lf 139650460008506) (lf 10478164998020239958042)) (node (lf 11879669925) (lf 1007699) (lf 11879669925) (lf 11879669925)) (node (lf 1564735) (lf 1153061709118554302) (lf 1564735) (lf 1564735))) (node (node (lf 5435957257) (lf 122610110882003) (lf 3187075) (lf 5435957257)) (node (lf 14966579351) (lf 131407277777063) (lf 139653278580836) (lf 14966579351)) (node (lf 11745452199) (lf 8523800663) (lf 11745452199) (lf 11745452199)) (node (lf 140200686117047) (lf 3178761) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1286297) (lf 16846151899) (lf 85772107743256) (lf 1286297)) (node (lf 11476983971) (lf 15906726115) (lf 11476983971) (lf 11476983971)) (node (lf 3691405347) (lf 8523833403) (lf 3691405347) (lf 3691405347)) (node (lf 11806208975238511067168) (lf 3522845) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 819742003801809042) (lf 1135028616360984732) (lf 125354795368476) (lf 819742003801809042)) (node (lf 100616656707747) (lf 8523735143) (lf 100616656707747) (lf 100616656707747)) (node (lf 104465887019174) (lf 141304224768221) (lf 104465887019174) (lf 104465887019174)) (node (lf 1925339) (lf 3522881) (lf 1925339) (lf 1925339)))) (node (node (node (lf 83572548509828) (lf 1744981) (lf 3424613) (lf 83572548509828)) (node (lf 4228128799) (lf 107598678076773038304280612) (lf 139650862661696) (lf 4228128799)) (node (lf 96768433094796) (lf 679987) (lf 96768433094796) (lf 96768433094796)) (node (lf 69823350956087) (lf 17249067261) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 10805715081) (lf 119311441649815) (lf 3416479) (lf 10805715081)) (node (lf 2214830105) (lf 1044962122311188646) (lf 2214830105) (lf 2214830105)) (node (lf 16040583343) (lf 7986667575) (lf 16040583343) (lf 16040583343)) (node (lf 140200551866551) (lf 3211535) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 1745053) (lf 6241820749) (lf 105563317338136) (lf 1745053)) (node (lf 1351843) (lf 7315742821) (lf 1351843) (lf 1351843)) (node (lf 1466531) (lf 16980598971) (lf 1466531) (lf 1466531)) (node (lf 140750441808032) (lf 3326251) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 31338296188951) (lf 8523603999) (lf 117659019165736) (lf 31338296188951)) (node (lf 127005875364007) (lf 7449747505) (lf 127005875364007) (lf 127005875364007)) (node (lf 35737953558553) (lf 140754468946140) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241787981) (lf 3342667) (lf 6241787981) (lf 6241787981))))))
set_option maxRecDepth 524288 in
private def p1688557 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8861b78317044109de189822484eb09dc0f982748487019413c8242891f0d2c1c643b988660ee2044c4b5067e123a01fc2cd0685007e01f80110112007a278c26706dd0b160bd817902760b12277c4d908060dba276c415051d136619884d8898f131c21044e7862e0892272c06900ce12f221ac31f04491086035833f02e5052e0a8814b005d0f4605f828e87970f2c21043cd886a0f321d9c3b307a10efe1df802689bb0d6425544c3864a001402484c302f604ec0bc43d9886a0f621f2c3e5051d1326039817a87fb063c05e81d286430d6c1ac832107f912fe063808088330e941c043fd857e0aec09e82fc875707c41d583fc834b03cc0d28170879f10641e741cf82f605dc03281970102073c221c4bf079910fe19e80f502e1101e2258406887b05740b64417815e010401741e783ce07e20e8c19f03a104d60208135005d089e21c83a8819f0ce40cf82f7058e089a066c0cd0052033a019c0350066075a1c8c21104690e3e1c88311071d06161ab8184880711041ffc43508050fee19c81a702e50e861d0841683870fec0f841c18382070c01743c9879207c41d7c3af07fd107e13e838c837706e40dd802e883b098414741af835e05e21f0c0eb05de0a9a1ebc0df02d90f4e21f83d2821f03ec08743cb885e110a193c0f702ca05ea186c1b7072d0b16056802e84570ecc1eb4175887e1072058c435083d013e21e822b09420ccc252804f08160d0c0f784a7059e11f42508333094a02c419884a9009e0c241838175064a0d640b684ab058a0a8c17b804900a601441c0847108c2096412780bf048e09e4145838904e3048c208417589420ccc25280b1066212a4027830f060e0dfc1be82eb04120a8c13881f902da11c4128815b02c2057c244800701ea0164230824f017e0604123806507c205d2185c2ef06f908ae0278231094608ac193423184920d12115c07d00aa013c11884c9091201ac02f806108e2001c0af816d06160b1423e84a503020cbc2548345009e0c34183822b06fe02fc1ac80810956139c1e544c982b6108c0b6844981a213a221ec04f06890f8604083e108960f2a214c02703e20efc21c83fa884705dc0bd80b500f10c9e265846084530c9c11482a8882f0d641be440b85960d0a10cc4cf03b1013e02784a9065e1294075821887d30a2c1f2c3f5076b106420b432385160af621e843f0825093610b82448433013c2548331094213b40b640e7899a10aa038c1230851013e0278057874a1262027c071009e086402b846101ce0b3c063847d0306093210cc2190645039e02b8461018e013c1da848902fe039c0cf82bc876b013c0ad83b181d605b2191c197033a12441af816d0316012c162424d86120c1c16582cf094e11f417b81470716075c125c4dd0891015e02b83a50932013c10c8051058a05b210cc15b02ba13242444057874a126402b8071873e12aa02bc057009e0c24183824b068e0b0c16582cf03de129c23e82f70716113c1d883e5084602c4113824500e2122202dc3b307d1015e2518309060e09f41c68449076a104402d84a100ae11c413180c1051502c6195816d009a0b12027c4a5066612841cf83a50956126402783230656085c10c824d0162016c230412388961122058c4a304fa01f406384e50912048c0cb819d02f2124403c80b10315048e2728489061a0c24183838d0892113c1da83b107da102c11a806502f6048c23e81470306075a272c30f06120c1c272404f894a0ccc250805b08c2129419984a1009e0c2c276c16102be13ae0308006861705b402a80e482470c2c184830701de03ec25382f7055e0e2c06cc423086a113a027c3a50932031c1cf84ab08fa051c0c1812303ae065c0cf819d091212440ad835f0312062c0bc816d065a036402784e9802a001a091c4a5074a12641cf84ab066612841868309060e0fb41da84070892048c12484a304fa0e3411a8197033e019424482b982b605e2091c3ed076a112425283a5093211f40c1839f09560c24183834705a213a4244815b02460e340cb819d02ee1244159820786be0cb2091c15b068e0e7c25583a50666128413c827d0946090c120807505720ac40bb832d06b60d741af837506ee07e40e4822f040e04cc09c812289d311241f0830f06120c1c0cf8173071a019403582790486128a15ec14703ae137415e44e784fa0ed42038234886f02f40ec42c581c203b400342bd861e0c2418383e1089205c41c580ef01ea0bcc25382930579039e23e80e7058a0ca40b642c5855205b40b0815f086d0936161830f06120c1c1978333095212841cf83a50956126416482c508fa129c1a3824d0492118425181ed04fa0a5c24484e582fe067c035838d02e6138e22784e1886a0f9214bc15b01f605dc15f82c1052e04fc17e44df85ba0df226ec44b07d9136e10b8240886f005c00343bd84d60dba1dbc027003a0ef421b83b689b3098411244d78496128a26ac1250246034c08a44d1818e1342269c4cf03a513460e9836f099f0fbc266c43f0879132e12683448993066424844c787da131622583e08987001c08184c1809205ea25fc43507e112f60008027075210e41df421b8436091a1fbc3b307ed100621f84008977038c0b640e581ba0394003422781ea05f4157831d02e1088e111830d044d09c6137827103f109961058265051d) (ReplayFast.packedGroup 6 0xbe417a842886470c8c1b7445d8246123a160c2cd0581116627a81788897091412080b7009201da210c2ff001e0d4c1c5423586a608d20d0c1a10286075a1aac217045d08d61aa8428801f0834007406b80d6108418f823488730c7c1898304886f06e417d44098802102221ac3df08670164028800687830f0418140e182be03840b6404780aa0184023442f86b20cb2216c2cf0685107e16a837c883b0e7c1a243f3832210721e0c3c107e50eee12484da822705a408943a981c610f20d7c01500c5028e0b181ae8047025c04c80a300460eec1df41e9815601da0b2c01703d1006600c808282b305940b3800682af055c0ac83a8882b0f3420a441d832a01142374389866e09f41c44375866209ac1ba81c2827b0afc15d8101827a040205ac247048201dc1a080b503b90a860ad82cb030e03b4150806309860cb2207c30f08d90f76198826106ea0daa169c147086d031610680c5083908660c1833104c2086214fc1a702aa0b4c271842081630cc4130836b08820ffc058829e86370bf40c3429f8662061c06d829f063613621edc1b7074607721ecc33104c213421e7c155034e10fc27181f084330d440c880c7028e08641b7437588820ffc11141c386a2064c1de41a582aa06920d6c1c3035a0dd421443af82aa10fa061c145018607621c0c2f507150c160b8842d02e5096e06381d2835b06b40d583be8037006c061808282a30c140a8820d077d07fe0c780c103a507f612d828a814307fc0fe8222812b0254112409f813e02841c64151860a0c0c105815083530d5c0d4837585f20e2a000c00108f90c86022846a804b00940b0830f80ba001a012c16d01d20092000c00109510bf607480df00490a9617b833507110a3614682ff071d0a4616f8291053d09de109825b044908e617a82df060501c60388302800300042504227833a0ff20dac1df03ba06d40a5407580ea0912000c001070107461ab819d025501e60248078806300c423840ef885e0dfa000c0010921015e1da828a80030004077805680eb01d4143824081ff098c11240ef88c2122407f823903a203ba084c13b020503be0a3815b03060e7c1138197033a0ae40bb84b900ca03bc1638108844f051c1cf8009044e0fb4163812309660b4c25c423983a2051c07f815b03060e7c11c8277032e067415c8177096e019407782c9021304241ed83cf097d09de0a3839f02b6060c00483ed07e2048c1ec82a505a609dc25b42d386ae04aa152c15b096209de164810901de0996260842284730b2c0e4c24f068d03fe07f81c8800700140018062844f056c0c1814703c3078400441f186ae04420e4c147073e129c255833505ee0d5c0ce838b0496002207fc1d101fe060c0a3839f074a072416184ab02b6031c0ce81d703c30fc41e683d9021203bc0bd8065097d00260c180088393060c0a384ab094a056c063819d05920d1c0eb83f107b20424077817b02ee01d411f81c9027e0b0207fc183028e03fa0e8c0db030d03fe1658293073e12ac0ad80ff018e06741a3823f0472075c0bd832d07de03f41ba8401054a005c0f08223000e098c0298470830f056c0b6418581d205b20a8c2f5038503fe1658293073e056c19082bf05760cb407e80ff05fa087400382d501da0a9a095c337083d044619a82f70715000600084a881e7077c0ee81510375023e00d80c501050006000808e81e3085411240a7874a0e7c24f408f80ae0e02046c2ed03f1019e19c80f305f205c4271838a80030004254404787be001a000c001008b0174018c3df004b014c003400f841610a2004c0c703ad0006207800108de124c22e80bd07020e7c24b8263033e051c0eb83ed07de0fc42628401079a09dc18784348003103c0aa81990002115c007818f00120e041cf846906720d5c0a381d107da13141d7812307d605c40c3838d014e011c078827d044d00061c0839f081e003c004812b0332055423984af031e0ff419c835707da13141d7812307d600c40b881850716019c01280f105a600041ee81108063069c19c815503020fac2168170801f103c047846708ba118c22b81550332063c1c0839f07be11a4003826301820ce41ab814703a201141f683ef07ea13141d783d308020ed40b881870132088c14780f301e20234018800f0979023e0478491025710cc238408f892612b423981550332063c05e83fd07020fb41fa839f098a0ebc09183b5095e099419c8357030a05c40c3838b02560b4c078808f03e110ce05e819907fa0fc41e6815507da13141f7840104ef020c04080190036098c216827702e10e061bf8381085f0d6c1ae82f103f110b6079842c84ef0c1c13b442d81e21392212c3cd09d9103e0be817f08b10fee19c817082d70d940c4409184aa0d9c0488169031902461b38007012205ac0c640918122001a000c40f00010fe621983f8838710e40e143a988720ea21ddc43907750f06217842c875b10bc21240278782009a000c3ad00010fae0aa83fa873b06fc1ce43df82be0f5a1e2c4e706dd0f0e1e18026844f01b4000822707890e761b2839c87530ea400043af88960faa089c113031107c608881f1075e0f7a27bc07502f113d6192839884a7094c1288398839700ac01481ca884f0d2c1b743c3884e0f0a279c211044906ce0da81b3005d0b6e1cd8399064a0b6c0bb80fb05f5)) (q (ReplayFast.packedGroup 6 0xc60c3801501a500360f88031001902ee063808f028a0f340d9403184c600c202ec3a9007711ac019c2eb00490036063800d007600cc05d80ce80770fc41fa83cd076a0e4c0414027829208341f281d6801b003424880c7004e089c018c47100ba00c2013c3f5076a0282006c0c702ca009c006803b006a0db205dc4150105009e13f80bb04e2104c00ec40102e900360b281710752031c0d0801d0822106c20984c502460ecc2008083044605d4006401d818e07f414781470286108422a844d07661004041833f04450036006838b0252009c1df83b902ae00720b8c16502ba12ec06381710822106c209812307661004041822302ea00341c5814702520eda0b8c187018e07f414780a1028e03ac240817d06020ccc0b840a1851e07f41f683ef0246100405041a1828e11ea0b2c0c703ae00de1f683ef07e20fd40918401079a0ed41478165006e020a0b2c28f03fa02860ba80a102c9055e0ab81f682eb0c24273417183ae06840b88149085211340ba829082e3075c0a481708407080c011420b85fa05b2103c15b057205dc0b68049089107c621a846082cb0e2c0b2838c82fb097c105828e82e306840eb80d904fe0a320b2c27f05f104b61d38230816f04b41dd824d08b202dc14381f304da04de0b2835480db09841988427088a0ed405d844107fe067c21d8123088e0fdc26280cf00da0c7c26c412d852e0d1a036c17100da05ca05dc27f0175033e06481d700760a3a036c225062e01b41c583c7025a0f0a02dc17d033e033c02d411184860e32082c29902d2081a060c0c104ce0d8a07ac1ff049607c206cc2f9046a0e2a036c211042a01b2069c0d3000d033e06780d9063210fa06cc2f7058e044406780d90209033e270844f07ce0eb407a82c7026e044202dc19f05ee0e3c22a845100b60eb4067428981ea0a221c9c037051d0146074805101be001a1b1c19506c50e160cf848886c7134c21342bf82ba0ec2080c2bf05760344080433b85460df218ac15d040d0abe0cf819d090d07f613d81fc826f0c541c282ae812b0254145410982c60e4c084817881af058c0c48177026e035a07dc27d0182065407d41d188ea074423740bb81760a2a097c34b025d03f60ff824b03a1001600280fc861b12ac19b84a2860b12740c1847e859b0d8c14183948113022419c833709150a5e16681ee8483090419a833709650a561308296826b08741964131852a0cb207ec0fd084503e61308304808306dc1ed81db008204d41928177026203e209ac1350619090625c833b0969086e141821a80ef01dc12043c186220c1c278422f802e08ba182c30509b10e76166847c87330bcc1e0439382c605ea1c8c3a506f90cfe00683b6867b0e9c01f42e985d20c0a035c00907da1314203806a860b100c1b542fb833e07aa144c155051106be0d7818685d705a41eb42db8592129216cc39f06b208261be820906fd0a260d383fa82d706c40b5402183de091a008c0110041054e20084cd02a508ce25b819f091907ae12d845d07d906b61d38344825f099c060827d04e104ae0688006821b0ce40d640e78666039a052c363021900e6130833106960dbc21d81230712101c108833704fa08cc22283b5025604bc1c880a505160a2401c802707f20bdc0f542a1859e0a820fbc1810609054e1988152821b07dc086406b867e01aa082c33d020908861988220838f0cc41e240f3874603ca055c1c70155030e0c180c28037060c00d40d781ae040a053c0a706fd0b4e176837c8103110c04041b387e2075a0a6c18305a504fe175837c81f306cc27b802e81ef0e4c21684a5029a03e41c9834506860b0c01f846105ca03dc124837305b212441a880b1094103de2308393029a03dc1b940f988c2053425480f906e5042e1ac8399072a04fc17d40f986b20e4c01f815b01ee03e408582fb0729042e1a2815b068608f40bd810b030d03de0ad834505b6071c03c817b01ee0e740038061049d0e7602a824e85b7056c07c82b905b602dc03c414d8726053217dc41f05f50e6e02a84ea829b05340ed81b7003d0e4e1c9846084431004266822087270e8c1608372857b02fc133828f057a0c0a1b9c49906e305fc24440f981f207140bb42d9837e0b6411e82b885b30d940df8163073a05dc0bc80f904760bec16c832c86c301240bc430386e60c241b840e785ca098418180e706d50c7621e83f280ff0cdc13e807e8387001c029847683770d7c0dc40dd88da014c06e815f081d0376236805302da0374207407f8422070c03f81bb09b10b06071818683870cc413081c2852f0cc427741c38516104c20084f2837710241c8416780aa001a087c331038503ee133832281cb059c2644087859a0d1c01f80fb02b605ec0bb81bb010e08fc1608393052d021e07d815b02f60b341a38423010e039408741bb81f6056c26041b982ba062a0a9c4e706d504d60db81dd03b602ac09a410d84a2094c21b8394820b10fc07a831d055d007e1d1803f029e03cc071816d03b6057c00f81b9020a04320a6c153029a0e8c0dd81dd082e0e641cd8361007e0bea1e2c4cd080209841e24077816e01da21cc1810871124e1da848f818e11ce130828a84e30e34138828a8897085c124844a80e301c41c54459859e0d1a212c2cb068d02ae05580af08b10db6212808285c30b841a6836c85f3) (ReplayFast.packedGroup 6 0x74c18c84c6805b002c00280c704c20f640e9831906220d3c1f683ef07ea131401683b502e6103424780690501002e002800b095500de07b84848017002c00284dd032e00c61cf8030806b093c20e4031872e0dfc129820906fa0b540fc400b801612a200dc35906ca1252006c0050955002e0068491032e081c0cd819903220dc406382190016037423d400d800a00340ca801b06ca00cc23c401b801a05740cb818b0096065c089800701d20c72006c0c70662065c006826b003605fc0c180350062110201ac26b066201bc1a481b90116025c1ea803187fe13cc060401b832e003400d83ef0062049c0ec40318016003200dc26b07a6133404b806f01160d240dc400b84d6002c0ec83ef080213340ba806e801709ac00d844708820ecc11583ff0106026411180350016080a00dc26b00de0c0c0ba8405076608ac0418099006a002c1028022801b00340c1805c801b003409381d9002b071c1f7400d801a02a40e3841308e500361d4803b00360cc40a381d907de133400682e1002a10a200dc01b0886030a016c4cd001a0cc41b7830304420d3410083aa801b0cc4006401584d20ba2006c34f00d900260ad8265005a04ec03c82b8800b0024002800d070602dc0028081039a0ea424884a305820dcc14f8488800b001400a800d0012020403e83830062112c0f782cb05260f82018c24900b610940f7401588fa02040028015001a00c4248818307060024124821700be11c407a81ff094e0fb401b84890672044201bc249042e056c069834704620ac4196837707be04a2018c07d0012085c18a8037042e061c225839b020a07ba002c015001a02040028491006211f4251818301fa0352018c383061a0282002c00500fa057402a848908fa128c0a3827d00d5001603e8383000a0224050400582ba00c40c381bd04ca01e40688109000a072200ac00d00a20052006c4a901ae0324006812a80b7085c12683bb00ea01cc1288257045e001c0ac8130801b003406b8081049207b402d8491032201841b880fb01e20b2c1498101045a0aa2078c383011206440ce825b03d60fb413e84c509160ebc2594061833a018423f812f064101860c8819d03da0184165829305760bcc0788183033a096c1f6812306360742030c183032206741c1824103d609f4251405b849207b4030805b05960a4c15d8101027a0a9c154822902d204da02dc061070a09241c1808906e2016c13e810703d5016e12480610706022402d84b2826f0b54196836703cd03c61a580bd032a04dc0e983ed07de048c26680f107150186124816300c104de0e6812f060904b60c1847c81930e0c0e680c8801b035c15f849103221284006831306960a52088c123098a0d5c08883ea81af12a406b84a482570e0c0e681ac825308bc0b34107832a0352030c07d00ab061c02a842300c204aa07dc383011211fc23d827d02fe0bea06bc00907060734096832f094603541a580fa81ab017c23840d38492085c1dd807503e6094409b400980121282050c00d0941020621a8009008e118a01bc0d50735002601b8009001a0cd4040808708f90206160848280a3065c0ce8128802b065c15781bb02ba0d7c21e8189002a012c0694009801200de0068339091100260288147014200341838313006e12440ce800907de100407f831b08e100de0ad8183028e041c21e80db010200c40cb80d70526038401b40d78306051c16d81e081030d7c06b8197018e0204032810901a205ea050c00d067212241c181cd0142050c19e847c8287003419a84a681930e9c21640a1801a056c18880510142082c23840a1814212a2028c00d067212240288460804f0324013406b82fe01aa097c337025d019e0d58066816f092405b40fd833a03f2078c1950781039e1af839080b711fc02d848a81bf0b5c14d40bb86be02ea002c15b000a00dc159826481770cec21e40a1832a053403fc4cf00df0cc40ca83bc80a301440c3406d84ba0dba01bc315087a0134274400d801a036c0b6816102be0c3c037843500da1244230803708e101be00680db039a07c40c3837280db003406d843c801b073410f800d095210d4230806d04c20d2c1988183018e01bc03f836f0876111c222812307ee0ed41c581d505fe0a3a03fc19500ba0fca037c17f030601fc0cb819d01821242036c1cd043e01b4050819d0922068c0cf806f091e09f40ce8491033e065c05d80c182ba0ea40b6847f08f6005406f817900e6001a05dc14707060674248815d02da005407580df01ce065c1198361000d01be0ae826106960cc420d84130766100426680f1084e0dac0ca816d002a03ac13b84f3097e088c0a1806f04020b8c1e440a1839a087c0368331018209841a583d9032212441d4803b017602840a3800882870bac0e1406d801a10d4233806d032e067c22d815b057205dc0a1803908ca01cc0d7818701a200920a1c1950286115a036c435001a119c19880c108ae0c6c22d806d028700cc1f940e7866209841a582e505920dac0738445070e124a094c4910063056c1af81bb00620622040c08103ad00de131819d018e00dc1fe400d83e200340c18373058211f2067c32105820372018c04b006102861fa83b5018e0282006c435001a065c0cf819d092205740dd80cf0126012c0c28062819f05741af81890376012c0188113081d))) (q (q (ReplayFast.packedGroup 6 0xc00483df004a00c4248835700021284238826300fa01841a182c3068a093c0b08049009a12ec02a847d001a00a404e80af015a0b1412381db0912010c0a0833902aa069c0c0807304e2019c1ae827b04e607ec00882f505be01c2008c429001e023c20a8026801b001414e800100060d0c004816109760154026804707be0094018807d00c201ac1a2824f00160e0c0a580cb03b600ac01e81cb09aa03941bc803f00d90026005800100060d0c1618005008e1284254803906960b94032815307ba02c41898213082610ac22681e30912017c062810d0472015c0a0804e800b129403e80470002000c1a2824f0686002c25080eb0762016415f8033030e0cac0b084a90922006c1a8802104f20a940028008801712ac00580010686003402584a4801b01f4023800100060d142508343002203cc037824f002a02e40e6800d00aa03ac1d8803b065612a40108279050a0a2c0a5841303b60064017400b802e011c2508003039a0034008800a801b0964130800d0951005e000834500fa011c12740118006007c255400b8006000414e834307be011c250800b092212ac23e80f3008202e400a848900aa005c00e84a900220094238401d803a0e8200bc2cd00a2086a008c18105ca064c01a8375021e054c15e831303ca078c22383e3041a10e411581a50045002e001802d0955000e24c8435001500060238435002e004424c80470942000c24483a5008e0f7c03d8435002e056c0c382c1076203a401b80070092028c0004037894a0b94255847d069601a200bc4350746005c005c461008e002a00bc04700fe00dc24d400383e2014c02280e9087a124403b8003002e126201bc0030931005e00b8077074600dc130835105ca00d41ee815309560c4c10981e3082611340d380c500be06a406c40378006018a01ac35105ca019200bc16f00a6011403b84a501d20afc248816d002e03a401b807d06520aa41558341006a0b74177805d09520d440328211094501de02384a080a7011c250805302c20ec425240538006014c031c499074a12a2029c333053a000c029816104c20b940a9849908e2104c22683a302da02fc062847302fa12ac06d80e304fe09ec1a5847d021a0dac16d83cb0521011603e8047008a018a03ac1390266047a035c35b05a5018607784188037006c00a823f047608f405a405786a60e02018c43d01ce00c407482f102360244139404f832e076a01cc4a104c212a2002c0050932114c1da84730172077c0ee836900a601ec1ef814b00ea001a004c34b00960bdc1a0847104ce002426b84cb04fa0e24250844d08a60844198803908020ed404a4009859e002415f8490801311c423080bf000a1264025847d06ae013c02b84a904ce064c2138323087609f426284a300c20924004848880b301ac185405780960e94035837f00ee02ec03c837d041203842448491054605b40b0800700b207e4230805703020f3c255407f886a117a03dc04707be009413a4075816601d203cc35b027d01de035833b030d01d6009809a80e7058409a405d8656058402e40098096061c07082a101da002410e806280df06dc055814b03b5007e160801e805f0494090803d015a04e4017406d82b60cb2035c325076101a616480b080cb0cc407c402d874600b2020c3a3008101860c08288805b10f40d8802d022e076a01bc03700960aa202fc27f013e0a2a02ec07704890026156800880430ab4010405b873a129a02bc2ad0149015615682d080a30ad4253404b8596129a021c2b1094d00fe15984a6806f0a4c2534035855a07ba019c40b094d00c61af83a506fd00b60ae816a804f098c1e8401b809201ea00ac085009207a2004c15b00120992008c005095e000c234400d89ba029a005c4a100070034001807d001605fc0c18371019e063c0ca8491006e006c0df8030801700440138005002a1374001839f06fa0b741bf82d9005a002c248818f06160bb4235847703f2031c0a382c904a2075c1cc83948023001400a84dd0062009c016821f039a01f40ae839f06fa0dfc16c80cd04e609540c681c1023a04641078011008500b600a821f00fa00d400284dd073e0df416c82ed007e07e4141810a804f005400284dd073e0dfc137837d003b0b64046401985ba054a00ac4a9000606442488003032a00cc2384003801a01f400180f70259000e0018015043e01f401a800b017a00742544003802a02f4005801d005a005400280190006021c131800b017a00740ad83430952137423e81470096073c13c82b70729000e00c8015017a024c005821f00fa009c001806500aa12fa013c00b002a02f400e8019000a009c016c39f0951009e0ad8093043e0d1421684a909ba042c141823d046e0c9c21780df05360dec0fa8272803300540168263017a002c027847d004e074c1f683ef07e2131420083cd01fe006421c8488805b0144016803e80ab110c0e94051802a02f4005802d003a12a4085827904c6012e1f481d2805b0e7c244802d0951000e0ad82b902f607140018102803b09ac0e9804b003a0fba025c07f03a5005600a818300fa03dc190401588e200541cf8015000a13741bf826f04b208241be800b03f2031c16a81d3072a0fd413c805680771374185402d807600b200ac015095100260048102802b002c063801503a500ee00580c707b2) (ReplayFast.packedGroup 2 0x42003c00b008e000c00483df004a00c4248835700021284238826300d60d0c161807d068a093c05c800d035e006c003848901d2004c19c8155034e05b41388325065609e413f827b09be008402d818100ce003c0a081db023e01d408a400f80e2054417a800f08620ed4013400d8172002c002829d008e)) (q (ReplayFast.packedGroup 1 0xf7c00283430586002401284710062098c2488357000e02fc0ee81b503be065c2448141029e052c19c815508fa0274138818104f6019c00782df05ce) (ReplayFast.packedGroup 0 0xf7c21984610016011c00084a10006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1688557 : (runProg 5 (evenMask 217) (s1688557,get4 s1688557 0) p1688557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h36 h44 h48 h56 h60 h64 h74 h90 h92 h94 h100 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u86 := (R (R (R Z4005 u22 22) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s1688557 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u37 Z1911 37),Z3708,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R Z569 u10 10) u44 44),(R Z2408 u39 39),Z3993,(R (R Z569 u10 10) u44 44)⟩,⟨(R Z964 u67 67),(R u56 Z2878 56),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1402,(R (R Z3210 u94 94) u122 122),Z1402,Z1402⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),(R Z2138 u44 44),Z3780,(R (R Z191 u67 67) u100 100)⟩,⟨(R u7 Z714 7),Z2571,(R (R Z4105 u36 36) u100 100),(R u7 Z714 7)⟩,⟨(R (R u86 Z1124 86) u94 94),(R u121 Z2939 121),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1562,Z3294,Z1562,Z1562⟩⟩,⟨⟨(R u71 Z368 71),(R Z2217 u123 123),Z3876,(R u71 Z368 71)⟩,⟨(R u48 Z774 48),(R Z2645 u123 123),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1182,(R u124 Z3095 124),Z1182,Z1182⟩,⟨Z1594,Z3385,Z1594,Z1594⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R u48 Z2341 48),(R (R Z3948 u36 36) u100 100),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u90 Z899 90),(R u56 Z2755 56),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z3142 121),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1712,Z3572,Z1712,Z1712⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1939 101),Z3718,Z35⟩,⟨(R u74 Z583 74),(R (R u48 (R Z2456 u44 44) 48) u64 64),(R (R Z4038 u36 36) u100 100),(R u74 Z583 74)⟩,⟨Z992,(R u57 Z2915 57),Z992,Z992⟩,⟨(R Z1495 u94 94),(R Z3232 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),Z2145,Z3826,(R u71 Z320 71)⟩,⟨(R u7 Z725 7),(R Z2591 u122 122),(R (R Z4112 u36 36) u100 100),(R u7 Z725 7)⟩,⟨(R u7 Z1139 7),(R u121 Z2943 121),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1568,Z3319,Z1568,Z1568⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u124 Z2252 124),Z3880,(R u74 (R u65 Z415 65) 74)⟩,⟨(R u48 Z778 48),(R u56 Z2660 56),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u56 Z1202 56),Z3105,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1603,Z3430,Z1603,Z1603⟩⟩,⟨⟨Z499,Z2346,Z3959,Z499⟩,⟨(R u90 (R u86 Z907 86) 90),(R u56 Z2767 56),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R u121 Z1279 121),Z3158,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1761 u97 97) u100 100),Z3579,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u57 Z2067 57),Z3758,(R u74 (R u65 Z63 65) 74)⟩,⟨Z644,(R u57 Z2493 57),(R (R Z4053 u36 36) u100 100),Z644⟩,⟨(R (R Z1046 u5 5) u22 22),(R u57 Z2919 57),(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,⟨Z1504,(R Z3236 u64 64),Z1504,Z1504⟩⟩,⟨⟨(R u7 Z338 7),Z2170,Z3831,(R u7 Z338 7)⟩,⟨(R u71 Z742 71),Z2623,Z4141,(R u71 Z742 71)⟩,⟨(R u71 Z1161 71),(R u57 Z2952 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1583,Z3333,Z1583,Z1583⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R u101 Z2304 101),Z3884,(R u90 (R u74 Z469 74) 90)⟩,⟨(R u65 Z840 65),(R (R Z2696 u100 100) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u86 Z1222 86),(R u57 Z3112 57),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z1628 u64 64),Z3439,(R Z1628 u64 64),(R Z1628 u64 64)⟩⟩,⟨⟨Z529,Z2375,(R (R Z3968 u36 36) u100 100),Z529⟩,⟨Z919,(R u86 Z2799 86),Z919,Z919⟩,⟨Z1363,(R Z3182 u64 64),Z1363,Z1363⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3616,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩,⟨⟨⟨Z155,(R u121 Z2100 121),Z3763,Z155⟩,⟨(R Z678 u10 10),(R u121 Z2529 121),(R (R Z4067 u36 36) u100 100),(R Z678 u10 10)⟩,⟨(R u86 Z1106 86),(R u57 Z2925 57),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1554,(R Z3260 u123 123),Z1554,Z1554⟩⟩,⟨⟨(R u7 Z343 7),Z2198,Z3868,(R u7 Z343 7)⟩,⟨Z758,Z2630,Z4161,Z758⟩,⟨(R u71 Z1169 71),(R u57 Z3012 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1588,Z3353,Z1588,Z1588⟩⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z2329,Z3940,(R u90 (R u74 Z480 74) 90)⟩,⟨(R u65 Z856 65),(R u101 Z2738 101),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z1251 57),(R u121 Z3132 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1632 u64 64),Z3510,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨(R Z541 u67 67),Z2382,Z3979,(R Z541 u67 67)⟩,⟨Z948,(R u56 Z2815 56),Z948,Z948⟩,⟨(R (R Z1390 u92 92) u123 123),Z3192,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3645,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z1912 37),Z3710,(R u65 Z22 65)⟩,⟨(R (R Z572 u10 10) u44 44),Z2420,Z3994,(R (R Z572 u10 10) u44 44)⟩,⟨(R Z966 u67 67),(R (R u56 Z2881 56) u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1411,Z3211,Z1411,Z1411⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z2139 u10 10) u44 44),Z3787,(R (R Z270 u5 5) u22 22)⟩,⟨(R u7 Z719 7),Z2580,(R (R Z4106 u36 36) u100 100),(R u7 Z719 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u121 Z2940 121),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1563,(R u124 Z3297 124),Z1563,Z1563⟩⟩,⟨⟨Z386,(R Z2219 u123 123),Z3877,Z386⟩,⟨Z775,Z2647,Z775,Z775⟩,⟨(R u56 Z1191 56),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1595,Z3386,Z1595,Z1595⟩⟩,⟨⟨(R u74 Z488 74),(R u48 Z2342 48),Z3951,(R u74 Z488 74)⟩,⟨(R u90 (R u86 Z901 86) 90),Z2758,(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R u121 Z1274 121),(R u121 Z3143 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1729,Z3574,Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 (R u48 Z2025 48) 56),Z3719,(R u1 Z36 1)⟩,⟨Z599,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z4042,Z599⟩,⟨Z1000,(R u57 Z2916 57),Z1000,Z1000⟩,⟨(R Z1496 u94 94),(R Z3233 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u74 Z2156 74),Z3827,(R u71 Z321 71)⟩,⟨(R u71 Z736 71),(R Z2592 u122 122),(R (R Z4113 u36 36) u100 100),(R u71 Z736 71)⟩,⟨(R u7 Z1145 7),(R u121 Z2944 121),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1571,Z3324,Z1571,Z1571⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u124 Z2259 124),Z3881,(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z806 u112 112),(R u124 Z2675 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u86 Z1210 86),(R u57 Z3106 57),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1605,Z3432,Z1605,Z1605⟩⟩,⟨⟨Z503,Z2348,Z3960,Z503⟩,⟨(R u90 (R u86 Z908 86) 90),Z2784,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R u121 Z1280 121),(R Z3179 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3589,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u57 Z2070 57),Z3759,(R u74 (R u65 Z66 65) 74)⟩,⟨Z652,(R u121 Z2516 121),Z4056,Z652⟩,⟨(R u86 Z1054 86),(R u57 Z2921 57),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1510,Z3246,Z1510,Z1510⟩⟩,⟨⟨(R u7 Z339 7),(R Z2191 u44 44),Z3854,(R u7 Z339 7)⟩,⟨(R u71 Z745 71),Z2624,Z4142,(R u71 Z745 71)⟩,⟨(R u71 Z1163 71),(R u57 Z2954 57),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1584,Z3339,Z1584,Z1584⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R u101 Z2310 101),Z3885,(R u90 (R u74 Z472 74) 90)⟩,⟨(R u65 Z843 65),(R u37 Z2716 37),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1225,(R u57 Z3116 57),Z1225,Z1225⟩,⟨(R Z1629 u64 64),Z3452,(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩,⟨⟨Z535,(R Z2377 u112 112),Z3971,Z535⟩,⟨Z922,Z2806,Z922,Z922⟩,⟨Z1364,(R Z3184 u64 64),Z1364,Z1364⟩,⟨(R u101 Z1891 101),Z3617,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨Z158,(R u121 Z2102 121),Z3764,Z158⟩,⟨(R Z702 u94 94),(R Z2537 u97 97),Z4070,(R Z702 u94 94)⟩,⟨(R u86 Z1109 86),(R u57 Z2926 57),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1555,(R Z3262 u123 123),Z1555,Z1555⟩⟩,⟨⟨(R u7 Z344 7),Z2200,Z3873,(R u7 Z344 7)⟩,⟨(R u48 Z768 48),(R Z2641 u123 123),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u71 Z1172 71),(R u57 Z3013 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1589,Z3373,Z1589,Z1589⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R u48 Z2330 48),Z3943,(R u90 (R u74 Z482 74) 90)⟩,⟨Z864,(R u101 Z2740 101),Z864,Z864⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z3136 121),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z1654 u92 92) u94 94),Z3514,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩⟩,⟨⟨(R Z543 u67 67),(R u48 Z2385 48),Z3982,(R Z543 u67 67)⟩,⟨Z952,(R (R Z2855 u103 103) u120 120),Z952,Z952⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z3205 u122 122),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z1905,Z3663,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u37 Z1915 37),Z3715,(R u65 Z31 65)⟩,⟨(R u74 Z573 74),Z2427,Z3997,(R u74 Z573 74)⟩,⟨(R Z969 u67 67),(R (R u56 Z2885 56) u64 64),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1469,Z3225,Z1469,Z1469⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z2140 u10 10) u44 44),Z3789,(R u7 Z305 7)⟩,⟨(R u7 Z722 7),(R Z2588 u122 122),(R (R Z4108 u36 36) u100 100),(R u7 Z722 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R u121 Z2941 121),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1564,(R u124 Z3303 124),Z1564,Z1564⟩⟩,⟨⟨Z387,(R Z2220 u123 123),Z3878,Z387⟩,⟨(R u48 Z776 48),(R u56 Z2648 56),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1199,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z1199,Z1199⟩,⟨Z1597,Z3424,Z1597,Z1597⟩⟩,⟨⟨Z493,(R u48 Z2344 48),Z3952,Z493⟩,⟨(R u90 Z904 90),(R u56 Z2764 56),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u121 Z1276 121),(R u121 Z3144 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1732,Z3575,Z1732,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 (R u48 Z2031 48) 56),Z3754,(R u1 Z39 1)⟩,⟨Z602,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z4044,Z602⟩,⟨(R Z1017 u92 92),(R u57 Z2917 57),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1498 u94 94),(R Z3234 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u74 Z2158 74),Z3829,(R u71 Z330 71)⟩,⟨(R u71 Z739 71),Z2594,Z4138,(R u71 Z739 71)⟩,⟨(R u7 Z1148 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1572,Z3325,Z1572,Z1572⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u124 Z2265 124),Z3882,(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z807 u112 112),(R u124 Z2682 124),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1213,(R u57 Z3110 57),Z1213,Z1213⟩,⟨Z1606,Z3434,Z1606,Z1606⟩⟩,⟨⟨(R Z515 u3 3),Z2361,Z3963,(R Z515 u3 3)⟩,⟨(R u90 Z910 90),(R u86 Z2788 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z3180 u64 64),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3614,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u57 Z2074 57),Z3760,(R u74 (R u65 Z69 65) 74)⟩,⟨Z668,(R u121 Z2523 121),Z4063,Z668⟩,⟨(R Z1075 u69 69),(R u57 Z2923 57),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1516,(R Z3258 u123 123),Z1516,Z1516⟩⟩,⟨⟨(R u7 Z340 7),(R Z2193 u44 44),Z3861,(R u7 Z340 7)⟩,⟨(R u71 Z748 71),Z2626,Z4146,(R u71 Z748 71)⟩,⟨(R u71 Z1165 71),(R u57 Z3010 57),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1585,Z3341,Z1585,Z1585⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R u101 Z2311 101),Z3886,(R u90 (R u74 Z476 74) 90)⟩,⟨(R u65 Z847 65),(R u101 Z2729 101),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z1248 57),(R u57 Z3117 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1630 u64 64),Z3454,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨Z538,(R Z2378 u112 112),Z3972,Z538⟩,⟨Z926,(R u56 Z2808 56),Z926,Z926⟩,⟨Z1365,Z3186,Z1365,Z1365⟩,⟨(R u101 Z1892 101),Z3618,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R u121 Z2106 121),Z3776,(R (R Z164 u3 3) u36 36)⟩,⟨Z705,Z2541,Z4071,Z705⟩,⟨(R u86 Z1112 86),(R u57 Z2927 57),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1557,(R Z3263 u123 123),Z1557,Z1557⟩⟩,⟨⟨(R u71 Z362 71),Z2203,Z3874,(R u71 Z362 71)⟩,⟨Z770,(R Z2642 u123 123),Z770,Z770⟩,⟨(R u71 Z1174 71),(R u57 Z3014 57),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1591,Z3382,Z1591,Z1591⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z2335,Z3944,(R u90 (R u74 Z483 74) 90)⟩,⟨(R u90 Z892 90),Z2753,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u121 Z3137 121),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z1655 u92 92) u94 94),Z3524,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩⟩,⟨⟨Z546,(R u48 Z2388 48),(R (R Z3987 u36 36) u100 100),Z546⟩,⟨Z958,(R (R Z2856 u103 103) u120 120),Z958,Z958⟩,⟨Z1399,(R (R Z3206 u94 94) u122 122),Z1399,Z1399⟩,⟨(R u37 Z1906 37),Z3666,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u101 Z1938 101),Z3716,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z581,(R (R Z2432 u103 103) u112 112),Z4034,Z581⟩,⟨Z970,(R u57 Z2914 57),Z970,Z970⟩,⟨Z1470,Z3231,Z1470,Z1470⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z2143 u10 10) u44 44),Z3823,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z723 7),(R Z2589 u122 122),(R (R Z4109 u36 36) u100 100),(R u7 Z723 7)⟩,⟨(R u7 Z1137 7),(R u121 Z2942 121),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1566,(R (R Z3314 u112 112) u120 120),Z1566,Z1566⟩⟩,⟨⟨(R u1 Z398 1),(R Z2222 u123 123),Z3879,(R u1 Z398 1)⟩,⟨(R u48 Z777 48),(R u56 Z2654 56),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u56 Z1200 56),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1598,Z3427,Z1598,Z1598⟩⟩,⟨⟨Z496,(R u48 Z2345 48),Z3958,Z496⟩,⟨(R u90 Z905 90),(R u56 Z2765 56),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u121 Z1277 121),(R u121 Z3150 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1755,Z3577,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3756,(R u1 Z42 1)⟩,⟨Z609,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z4049,Z609⟩,⟨(R Z1020 u92 92),(R u57 Z2918 57),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1503,(R Z3235 u64 64),Z1503,Z1503⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z2164 u122 122),Z3830,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z740 71),Z2616,Z4139,(R u71 Z740 71)⟩,⟨(R u7 Z1149 7),(R u57 Z2951 57),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1580,Z3328,Z1580,Z1580⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z2271 u100 100) u112 112),Z3883,(R u65 Z424 65)⟩,⟨(R Z810 u112 112),(R u124 Z2688 124),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u86 Z1219 86),(R u57 Z3111 57),(R u86 Z1219 86),(R u86 Z1219 86)⟩,⟨Z1627,Z3437,Z1627,Z1627⟩⟩,⟨⟨(R Z519 u3 3),Z2365,Z3964,(R Z519 u3 3)⟩,⟨Z917,(R u86 Z2797 86),Z917,Z917⟩,⟨Z1341,(R Z3181 u64 64),Z1341,Z1341⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3615,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u121 Z2093 121),Z3762,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z675 u10 10),(R u121 Z2525 121),Z4064,(R Z675 u10 10)⟩,⟨(R u86 Z1103 86),(R u57 Z2924 57),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1553,(R Z3259 u123 123),Z1553,Z1553⟩⟩,⟨⟨(R u7 Z341 7),Z2197,Z3866,(R u7 Z341 7)⟩,⟨(R u71 Z749 71),Z2627,Z4157,(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),(R u57 Z3011 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1586,Z3351,Z1586,Z1586⟩⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R u101 Z2316 101),Z3939,(R u90 (R u74 Z478 74) 90)⟩,⟨(R u65 Z849 65),(R u101 Z2732 101),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z1250 57),(R u57 Z3118 57),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z1631 u64 64),Z3458,(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩,⟨⟨(R Z540 u67 67),(R Z2381 u112 112),Z3974,(R Z540 u67 67)⟩,⟨Z945,(R u56 Z2811 56),Z945,Z945⟩,⟨(R (R Z1389 u92 92) u123 123),Z3187,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u101 Z1901 101),Z3619,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z2117,Z3778,(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z713 7),Z2563,Z4078,(R u7 Z713 7)⟩,⟨(R (R u86 Z1123 86) u94 94),(R u57 Z2928 57),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1560,(R u124 Z3291 124),Z1560,Z1560⟩⟩,⟨⟨(R u71 Z365 71),Z2205,Z3875,(R u71 Z365 71)⟩,⟨(R u48 Z771 48),(R Z2644 u123 123),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u71 Z1175 71),(R u57 Z3015 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1592,Z3384,Z1592,Z1592⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R u48 Z2340 48),Z3945,(R u90 (R u74 Z485 74) 90)⟩,⟨(R u90 (R u86 Z895 86) 90),(R u56 Z2754 56),(R u90 (R u86 Z895 86) 90),(R u90 (R u86 Z895 86) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u121 Z3138 121),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z1658 u92 92) u94 94),Z3525,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨Z552,(R u48 Z2392 48),Z3991,Z552⟩,⟨Z961,(R u56 Z2869 56),Z961,Z961⟩,⟨Z1400,(R (R Z3207 u94 94) u122 122),Z1400,Z1400⟩,⟨(R u37 Z1907 37),Z3670,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1688557 ok1688557)
