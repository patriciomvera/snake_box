import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2369356 : Store4 := (node (node (node (node (node (lf 155653) (lf 32438613270563) (lf 51683221266458) (lf 3342661)) (node (lf 385055) (lf 12416508055) (lf 9445746396616225063072) (lf 94568200896536)) (node (lf 14429659287) (lf 8412634141899923931268) (lf 68727060930661) (lf 12080070708)) (node (lf 2885984291) (lf 62128917192777) (lf 68726725247036) (lf 14228774996))) (node (node (lf 4630814725) (lf 95119232770189) (lf 68725718556749) (lf 3244381)) (node (lf 11879587985) (lf 33539064504365) (lf 125909316706469) (lf 92369446043676)) (node (lf 1269787) (lf 8560262142083443769540) (lf 130307900350637) (lf 1597498)) (node (lf 29139809902597) (lf 14430150867) (lf 141304157569248) (lf 15436775508))) (node (node (lf 1237127) (lf 62125695688745) (lf 139103322218653) (lf 10201653272)) (node (lf 29139004465171) (lf 35738221944865) (lf 1071984270166769830) (lf 138548935098396)) (node (lf 121506572181645) (lf 1794255) (lf 1957999) (lf 14227767360)) (node (lf 125905692598437) (lf 121510599237829) (lf 3326221) (lf 16913318012))) (node (node (lf 110512261177481) (lf 131953275011216) (lf 1843297) (lf 14227767303)) (node (lf 99516339658901) (lf 55531042086981) (lf 7315742763) (lf 138549740404776)) (node (lf 35736342732825) (lf 14832738501) (lf 141303419347177) (lf 1884227)) (node (lf 1035920284480454790) (lf 119311441764553) (lf 3326241) (lf 1035920284480454790)))) (node (node (node (lf 1335429) (lf 11544125602) (lf 14967070931) (lf 3195211)) (node (lf 1187975) (lf 12416622745) (lf 15772475619) (lf 10201096216)) (node (lf 18143619768329) (lf 7896134315035445444742) (lf 68727060930605) (lf 109963242962996)) (node (lf 11476967587) (lf 101553901283135817486237712) (lf 17181941980) (lf 15034081376))) (node (node (lf 10000375941) (lf 1062946280693907596) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 1543675923) (lf 68723570860077) (lf 1062977070778040484) (lf 10469507100)) (node (lf 10470252690) (lf 8560262142083443769480) (lf 132507057823917) (lf 14227767354)) (node (lf 55528894275589) (lf 14430134419) (lf 3227907) (lf 15302574180))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 139103053652125) (lf 11275395112)) (node (lf 29138736029701) (lf 4362469408) (lf 128108608659625) (lf 11274813480)) (node (lf 990879889489084556) (lf 1925339) (lf 16175194347) (lf 1884224)) (node (lf 99517413499013) (lf 972894631594852500) (lf 3260687) (lf 99517413499013))) (node (node (lf 1155085) (lf 4026966052) (lf 53332622934096) (lf 15033171975)) (node (lf 117110136316053) (lf 97926681115943859833552900) (lf 15906726115) (lf 11543273516)) (node (lf 53328528744465) (lf 14832738445) (lf 8892402629997261095088) (lf 16912449603)) (node (lf 26391030841380) (lf 119311441666201) (lf 3211559) (lf 26391030841380)))) (node (node (node (lf 1335443) (lf 59926403964965) (lf 68725987057755) (lf 3342667)) (node (lf 3288604689) (lf 4027015210) (lf 1876069) (lf 13892780056)) (node (lf 17593863946248) (lf 44535120437257) (lf 68726792233005) (lf 14362771508)) (node (lf 1351717) (lf 132506252353741) (lf 2105583) (lf 1884367))) (node (node (lf 13221666949) (lf 3288719399) (lf 139103053766869) (lf 3162479)) (node (lf 10134659219) (lf 68723839311925) (lf 131407277777123) (lf 10469629980)) (node (lf 33537319477269) (lf 876621) (lf 139104127590605) (lf 1884218)) (node (lf 95119098552483) (lf 51132995510293) (lf 3293443) (lf 125359358771296))) (node (node (lf 79790579942186610048679940) (lf 62126769446953) (lf 9298154428528259072156) (lf 12080701492)) (node (lf 46732801122309) (lf 1614019) (lf 132506789388489) (lf 11274936360)) (node (lf 2214846487) (lf 6241787981) (lf 1974385) (lf 14227767363)) (node (lf 8412526040113556504708) (lf 119311441748167) (lf 3195157) (lf 8412526040113556504708))) (node (node (lf 95118293082253) (lf 32988905898004) (lf 123710025212121) (lf 1884167)) (node (lf 117110136283269) (lf 125908377215173) (lf 15772442795) (lf 13892943916)) (node (lf 88521223381137) (lf 778319) (lf 1859795) (lf 116561655005256)) (node (lf 6789194545579406164104) (lf 123709622395033) (lf 3309873) (lf 6789194545579406164104)))) (node (node (node (lf 2483101701) (lf 2213825486369090469900) (lf 68725987057749) (lf 3293521)) (node (lf 14026940557) (lf 35738222026805) (lf 59380406452260) (lf 125354526933016)) (node (lf 7969714099905612644488) (lf 43985364615176) (lf 132507057873125) (lf 131953475846196)) (node (lf 55528894275619) (lf 132505178546321) (lf 17249050865) (lf 16913129596))) (node (node (lf 188423) (lf 1450033) (lf 139103322218709) (lf 3252619)) (node (lf 945840594210685075) (lf 68723570810925) (lf 127008828350631) (lf 123155772080156)) (node (lf 86322065875085) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 1597504)) (node (lf 125905692565667) (lf 5704810516) (lf 3211529) (lf 15436906596))) (node (node (lf 110510650499205) (lf 97318390276241) (lf 15101321435) (lf 1105984)) (node (lf 117108257235091) (lf 1613893) (lf 1049465172316979368) (lf 123156577386536)) (node (lf 1318945) (lf 7315496973) (lf 62129789829168) (lf 15033172035)) (node (lf 11342766243) (lf 972895731106496662) (lf 3277079) (lf 11342766243))) (node (node (lf 918828891648401540) (lf 12148048020) (lf 8302034753247350751392) (lf 16912449543)) (node (lf 17044108140563) (lf 117111747289221) (lf 68727060930667) (lf 125355869110316)) (node (lf 88521156264080) (lf 1827023) (lf 8389492828) (lf 15436677192)) (node (lf 8560118009301034123400) (lf 1008925627771322520) (lf 3350935) (lf 8560118009301034123400))))) (node (node (node (node (lf 9518817198302440767492) (lf 32438747488291) (lf 14967087323) (lf 3211591)) (node (lf 647199) (lf 1368215) (lf 15504023779) (lf 98966247473176)) (node (lf 14429642899) (lf 1630279) (lf 62129722662989) (lf 12080119860)) (node (lf 2886000675) (lf 53331750363153) (lf 141304224653533) (lf 1753167))) (node (node (lf 10000343173) (lf 130303739076749) (lf 68725718556701) (lf 3277149)) (node (lf 14027071633) (lf 33539064504349) (lf 130307766132933) (lf 94568469331996)) (node (lf 50031738707987) (lf 7969930299079227113608) (lf 139104127639725) (lf 13422362682)) (node (lf 55528894308389) (lf 14698586323) (lf 3162371) (lf 131955623329876))) (node (node (lf 1368199) (lf 62126769446959) (lf 139103053717709) (lf 10469212167)) (node (lf 46732801122323) (lf 4362567728) (lf 1071983720075411622) (lf 94569274638376)) (node (lf 720662262378037388) (lf 1925327) (lf 62129856929839) (lf 1753152)) (node (lf 99517145063557) (lf 121510330671253) (lf 3162383) (lf 138554572243056))) (node (node (lf 110512261243017) (lf 131953274978448) (lf 53332690051105) (lf 14228185172)) (node (lf 117108525703317) (lf 55531042021381) (lf 7449960491) (lf 98967589650476)) (node (lf 53328528777241) (lf 15906480325) (lf 141303419314353) (lf 1884355)) (node (lf 1384489) (lf 119311441764505) (lf 3178789) (lf 1384489)))) (node (node (node (lf 1597573) (lf 15704883371) (lf 999920078253867162) (lf 3244363)) (node (lf 13825605766) (lf 12416524441) (lf 15504007331) (lf 13087473688)) (node (lf 18143619751945) (lf 8486430125394151096454) (lf 62129722466349) (lf 12080242740)) (node (lf 15235063971) (lf 101553901350691461298487312) (lf 16980476124) (lf 15301640271))) (node (node (lf 11074117765) (lf 1062944631225090188) (lf 123709890978005) (lf 3178861)) (node (lf 1812111379) (lf 68723570860061) (lf 1044961022799544484) (lf 10469531676)) (node (lf 14631010459) (lf 8560262142083443753096) (lf 139104396091597) (lf 1753146)) (node (lf 88253503491431971867082756) (lf 14698569875) (lf 3252619) (lf 1884374))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 9298167940976811344076) (lf 11543085063)) (node (lf 46730922074117) (lf 35738154827808) (lf 132506789404873) (lf 11274838056)) (node (lf 990878240020267148) (lf 1053962173398220994) (lf 16175194343) (lf 16107044928)) (node (lf 125906229502117) (lf 990909030104334484) (lf 3293455) (lf 125906229502117))) (node (node (lf 24740957888517) (lf 4026966036) (lf 53332622934048) (lf 15033491552)) (node (lf 99516339626117) (lf 117111747322053) (lf 15906726059) (lf 13087637548)) (node (lf 53330676293657) (lf 15906480269) (lf 9445818464107209818288) (lf 16913031292)) (node (lf 22542538801160) (lf 123709622493385) (lf 3227943) (lf 22542538801160)))) (node (node (node (lf 1597587) (lf 33538393350181) (lf 68725718605909) (lf 3178833)) (node (lf 5436088337) (lf 4027015194) (lf 59930162274341) (lf 116558433779736)) (node (lf 17593863929864) (lf 43985364631620) (lf 110016382146554406048989228) (lf 123157382692916)) (node (lf 24741763391523) (lf 132505178579089) (lf 2105567) (lf 16107044943))) (node (node (lf 13221798021) (lf 7449485359) (lf 121510733455517) (lf 3285391)) (node (lf 10403094675) (lf 35738221912093) (lf 128108608643271) (lf 13892812828)) (node (lf 51131384602653) (lf 745551) (lf 139104127590573) (lf 16107044922)) (node (lf 99517145063587) (lf 6174711876) (lf 3326211) (lf 15436873824))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 1826911) (lf 475143)) (node (lf 83417800140907063963435012) (lf 1630403) (lf 132506789388457) (lf 13892911144)) (node (lf 2080595991) (lf 7315529805) (lf 62129856716849) (lf 14228676692)) (node (lf 1368103) (lf 122609976533143) (lf 3277077) (lf 1368103))) (node (node (lf 112710479126669) (lf 12349513892) (lf 123710025212113) (lf 1884295)) (node (lf 6641530511650192507012) (lf 117111478853765) (lf 1071986469458690218) (lf 116559775957036)) (node (lf 123705863938201) (lf 909391) (lf 1851602) (lf 14362935368)) (node (lf 8560118009301034123428) (lf 1008925627905638600) (lf 3326257) (lf 8560118009301034123428)))) (node (node (node (lf 4630585349) (lf 3984766962290204688420) (lf 53332555767837) (lf 3342673)) (node (lf 10805715081) (lf 35738222026797) (lf 6778552356) (lf 15436283928)) (node (lf 7969822190145161576596) (lf 114912455614661) (lf 139104396091627) (lf 138550545711156)) (node (lf 29140078370853) (lf 132506252353681) (lf 17249050849) (lf 14363033684))) (node (node (lf 319495) (lf 26941189365801) (lf 123709890928797) (lf 3187075)) (node (lf 1220629) (lf 68723570810909) (lf 1071984270166999238) (lf 125354795368476)) (node (lf 121506572230797) (lf 1695949) (lf 9298240007368016167084) (lf 13422362688)) (node (lf 125906229436579) (lf 50583239688212) (lf 3227913) (lf 131956697071716))) (node (node (lf 110512261111941) (lf 132503030833321) (lf 15101321431) (lf 1597575)) (node (lf 99516339626131) (lf 55531042054213) (lf 1080992018976014504) (lf 125355600674856)) (node (lf 35736342749209) (lf 14027432133) (lf 508967238280806448) (lf 15033983072)) (node (lf 127004935774371) (lf 999917878962077846) (lf 3195163) (lf 127004935774371))) (node (node (lf 253969) (lf 101167217803412) (lf 9445746397716005191840) (lf 16912539772)) (node (lf 1252017190627065862) (lf 125908377182341) (lf 68726792478821) (lf 15436447788)) (node (lf 123156108083344) (lf 1958095) (lf 8389492796) (lf 131954818023496)) (node (lf 8560118009301034107016) (lf 1794139) (lf 3178821) (lf 8560118009301034107016))))) (node (node (node (node (lf 1106053) (lf 58827831861283) (lf 14832853203) (lf 3342663)) (node (lf 647215) (lf 12349390998) (lf 15772459235) (lf 10201022488)) (node (lf 963853893275631750) (lf 1468216364241534982) (lf 62129722662957) (lf 12080144436)) (node (lf 23092294615075) (lf 62128917192721) (lf 140754468831452) (lf 1753295))) (node (node (lf 11074084997) (lf 792728653582860428) (lf 68725718491165) (lf 3211615)) (node (lf 14027202705) (lf 68723570860085) (lf 130307497435301) (lf 98966515908636)) (node (lf 10404368998033204142098) (lf 8560226109437932765320) (lf 139104396091621) (lf 647226)) (node (lf 55528088969221) (lf 14295916691) (lf 3187075) (lf 138552693194836))) (node (node (lf 1630343) (lf 35737416605737) (lf 121510330736797) (lf 10470088732)) (node (lf 29139004497941) (lf 4362567712) (lf 132506789404901) (lf 98967321215016)) (node (lf 8117288054694580748428) (lf 1794243) (lf 1648378493627121710) (lf 15033172032)) (node (lf 125906229469349) (lf 990910679573217476) (lf 3211535) (lf 125906229469349))) (node (node (lf 6198790635083801870468) (lf 1482805) (lf 53332689952801) (lf 1753095)) (node (lf 99516071190661) (lf 97926090784102505085681668) (lf 60480388161578) (lf 11543199788)) (node (lf 53330676293661) (lf 13758931085) (lf 9445818464107210014928) (lf 16107044931)) (node (lf 26940786663433) (lf 123709622509769) (lf 3227941) (lf 26940786663433)))) (node (node (node (lf 1204359) (lf 15704875170) (lf 1810525) (lf 3260747)) (node (lf 1187857) (lf 101716973658265) (lf 15772442787) (lf 109961363914776)) (node (lf 17593863946260) (lf 8486466157489704943750) (lf 68726792429645) (lf 13893009460)) (node (lf 15235113123) (lf 132505178579145) (lf 140754468831452) (lf 15302516836))) (node (node (lf 13221601413) (lf 1062946280693858444) (lf 139103322218715) (lf 3244397)) (node (lf 1812127763) (lf 35738221977645) (lf 1062975421309026468) (lf 13087506460)) (node (lf 14631002258) (lf 647245) (lf 139104396091565) (lf 15033172026)) (node (lf 88255274378863047984037892) (lf 8043744303020015894674) (lf 3260675) (lf 16107880560))) (node (node (lf 40134926016521) (lf 62126769446957) (lf 8265136760400524181660) (lf 11543830572)) (node (lf 46732801155093) (lf 565315) (lf 132506789404841) (lf 13087604776)) (node (lf 990879889489035404) (lf 1679437) (lf 16040943847) (lf 16912449600)) (node (lf 125906229436549) (lf 990910679573102740) (lf 3326223) (lf 125906229436549))) (node (node (lf 9887797112474236461060) (lf 3557064724) (lf 53332622835744) (lf 15301640199)) (node (lf 117108525670533) (lf 125907840344261) (lf 16040943843) (lf 109962706092076)) (node (lf 53330676293649) (lf 663631) (lf 9445818464106941382832) (lf 13422420040)) (node (lf 26391030841352) (lf 123709622493337) (lf 3326247) (lf 26391030841352)))) (node (node (node (lf 1597603) (lf 59927477755949) (lf 68725718605853) (lf 3211601)) (node (lf 5436219409) (lf 32989308600346) (lf 7248584772) (lf 14362542104)) (node (lf 119309428072601) (lf 40136872591368) (lf 110016824881924623630434348) (lf 125356405981236)) (node (lf 29139809902627) (lf 132506252353737) (lf 1958111) (lf 16107823216))) (node (node (lf 7231862348606289805445) (lf 7449468971) (lf 139103053766813) (lf 3309935)) (node (lf 10403111059) (lf 68723839311917) (lf 128108608643239) (lf 116558702215196)) (node (lf 51131384569877) (lf 876623) (lf 130307497500845) (lf 16912449594)) (node (lf 125905424130211) (lf 50583239688212) (lf 3350935) (lf 131956428636256))) (node (node (lf 79791760605864921497911300) (lf 62126769446929) (lf 53332690034719) (lf 1105978)) (node (lf 83418980732527781374738436) (lf 1728707) (lf 128108474212521) (lf 116559507521576)) (node (lf 6375596059) (lf 6241755205) (lf 62129722499121) (lf 1753155)) (node (lf 25841275035683) (lf 999917878962176198) (lf 3211543) (lf 25841275035683))) (node (node (lf 112711552966797) (lf 12349513876) (lf 123709622460577) (lf 16107044871)) (node (lf 7822122132367603810436) (lf 125907571875973) (lf 1941613) (lf 14362705964)) (node (lf 123705863938193) (lf 1712335) (lf 2072701) (lf 123158724870216)) (node (lf 8560081976655523119240) (lf 977398781112287384) (lf 3178813) (lf 8560081976655523119240)))) (node (node (node (lf 2483200005) (lf 3984712917445207425036) (lf 68725987057741) (lf 3178845)) (node (lf 11879456905) (lf 35738222026781) (lf 59380406452260) (lf 131951596797976)) (node (lf 7969822186296669536392) (lf 119310502125765) (lf 132507057873069) (lf 524346)) (node (lf 24741763391493) (lf 8265082710607389065360) (lf 17248952545) (lf 123159530176596))) (node (node (lf 581639) (lf 35737416622125) (lf 139103322218701) (lf 3219847)) (node (lf 29138736029715) (lf 68723570745373) (lf 1071984270166999206) (lf 15436316700)) (node (lf 88521223348365) (lf 1794253) (lf 8855504637150434525356) (lf 647232)) (node (lf 99517413531813) (lf 121510599237843) (lf 3326217) (lf 138553766936676))) (node (node (lf 92919001391241) (lf 132503030833297) (lf 14967070935) (lf 1105999)) (node (lf 117108525670547) (lf 46734143692805) (lf 1925227) (lf 15436415016)) (node (lf 53328528793625) (lf 14832771277) (lf 62129789599792) (lf 15301640259)) (node (lf 15503532199) (lf 999917328870719638) (lf 3178785) (lf 15503532199))) (node (node (lf 647185) (lf 1515687) (lf 9445746397716005126304) (lf 85772107743256)) (node (lf 10268893331) (lf 8412670172896167502018) (lf 59930565189677) (lf 131952938975276)) (node (lf 1335331) (lf 1712209) (lf 8389361724) (lf 138551887888456)) (node (lf 1400875) (lf 6376104027) (lf 3195205) (lf 1400875))))) (node (node (node (node (lf 1204357) (lf 129204227498147) (lf 14832853147) (lf 3162443)) (node (lf 9961593105864873607174) (lf 12416622761) (lf 15369789603) (lf 10201071640)) (node (lf 1253401) (lf 127008023060679) (lf 68727060930637) (lf 13087703092)) (node (lf 11208532131) (lf 101553310987325458780586000) (lf 17181941996) (lf 15033172047))) (node (node (lf 13221568645) (lf 1062946280693907620) (lf 105181121531399715726917660) (lf 3277151)) (node (lf 7674638256168252833928) (lf 33539064438813) (lf 1062977070778040516) (lf 10469457948)) (node (lf 120407060603027) (lf 8560262138234951729288) (lf 132507057823949) (lf 1695802)) (node (lf 55528894341157) (lf 14698602707) (lf 3195139) (lf 15034138720))) (node (node (lf 1122313) (lf 26941055115281) (lf 139103053717661) (lf 11274616839)) (node (lf 46731190542357) (lf 35738154827808) (lf 128108608659657) (lf 11274764328)) (node (lf 990879889489084564) (lf 1925315) (lf 132507192090855) (lf 15301640256)) (node (lf 125905424130181) (lf 990910679573217428) (lf 3244303) (lf 125905424130181))) (node (node (lf 7379382255801213173892) (lf 33538661720085) (lf 53332555735073) (lf 1753223)) (node (lf 117108257235077) (lf 97926681079912863791333380) (lf 16040960235) (lf 11543248940)) (node (lf 35736342700049) (lf 15906611405) (lf 9445818464107210014896) (lf 16107724912)) (node (lf 26940786647049) (lf 123709622509721) (lf 3309861) (lf 26940786647049)))) (node (node (node (lf 1335431) (lf 1417261) (lf 53332555817045) (lf 3293515)) (node (lf 5435957257) (lf 101716906541208) (lf 8634112179769926238370) (lf 10201194520)) (node (lf 13745371906056) (lf 1646665) (lf 68726792429613) (lf 116560312827956)) (node (lf 1017906985415508131) (lf 114912724066449) (lf 17248936159) (lf 1884239))) (node (node (lf 11074183301) (lf 3288719403) (lf 123709890977949) (lf 3309933)) (node (lf 14295127719955) (lf 35738221977629) (lf 1062977070777794724) (lf 109961632350236)) (node (lf 1286173) (lf 745549) (lf 132507057627309) (lf 15301640250)) (node (lf 88255274414894044026257412) (lf 1744981) (lf 3285391) (lf 16913186940))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 9298167940976811278492) (lf 12080021511)) (node (lf 46732801187861) (lf 581699) (lf 128108608430249) (lf 109962437656616)) (node (lf 2214846491) (lf 5436448837) (lf 1080995317913796814) (lf 1597519)) (node (lf 8412490009117514285188) (lf 122610110882003) (lf 3178773) (lf 8412490009117514285188))) (node (node (lf 112709673787525) (lf 32988905898004) (lf 53332488618016) (lf 15301927012)) (node (lf 117110136348821) (lf 112713432342661) (lf 16040943787) (lf 11543371820)) (node (lf 87046201075363972919820304) (lf 647239) (lf 9445818463007429755056) (lf 13893173320)) (node (lf 26391030824968) (lf 119311307448473) (lf 3178801) (lf 26391030824968)))) (node (node (node (lf 873787397950718084) (lf 59927477723173) (lf 53332555767885) (lf 3244369)) (node (lf 10805715085) (lf 3959767066) (lf 7248584740) (lf 123155503644696)) (node (lf 6789122479188201341064) (lf 43985364631560) (lf 110016824868412175078228012) (lf 15436513332)) (node (lf 55528088969251) (lf 123709085524113) (lf 17181819102) (lf 16912449615))) (node (node (lf 73735) (lf 7449468967) (lf 123709890928845) (lf 3342703)) (node (lf 14161240211) (lf 68723839311901) (lf 131407143526599) (lf 14362574876)) (node (lf 121506840682651) (lf 876635) (lf 139104127393965) (lf 548928)) (node (lf 99517413499043) (lf 6174711828) (lf 3178761) (lf 138553498501216))) (node (node (lf 92918464454789) (lf 91882494649641645491191824) (lf 1576312102422429726) (lf 524295)) (node (lf 99516071190675) (lf 1859779) (lf 132506789159081) (lf 14362673192)) (node (lf 6375596055) (lf 7315628109) (lf 62129789829200) (lf 1753283)) (node (lf 1324083581831888902) (lf 999917878962176150) (lf 3227927) (lf 1324083581831888902))) (node (node (lf 918820095555379332) (lf 101167217803412) (lf 9445746397716005191888) (lf 16107233392)) (node (lf 1237015) (lf 125908377247941) (lf 62129722712165) (lf 123156845821996)) (node (lf 123705863905425) (lf 1695943) (lf 68726792364093) (lf 125357748158536)) (node (lf 8560118005452542083208) (lf 1008925627905540248) (lf 3326269) (lf 8560118005452542083208)))) (node (node (node (lf 4630683653) (lf 3984766962290204639244) (lf 68725987057693) (lf 3195229)) (node (lf 14026940553) (lf 68723839311931) (lf 130307497681093) (lf 138548666662936)) (node (lf 7969822190145161576584) (lf 128107668906181) (lf 139104127639781) (lf 548922)) (node (lf 55528357437477) (lf 8855378520966094717072) (lf 141304224686305) (lf 125358553464916))) (node (node (lf 1122439) (lf 35737416622121) (lf 123709890863261) (lf 10200743943)) (node (lf 46730922074131) (lf 95509714830349899516968988) (lf 1044962122311188646) (lf 131951865233436)) (node (lf 121506840682637) (lf 1925325) (lf 9298240007367613317292) (lf 1695808)) (node (lf 95119098552453) (lf 121510330785941) (lf 3178765) (lf 16108011632))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 1008928926708973774) (lf 1695879)) (node (lf 117110136283283) (lf 55530236715013) (lf 7449976939) (lf 131952670539816)) (node (lf 53330676293663) (lf 15906513101) (lf 62129655382064) (lf 15302418532)) (node (lf 15503515811) (lf 123709622509781) (lf 3211553) (lf 15503515811))) (node (node (lf 253959) (lf 1515671) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 118207768879251) (lf 7822338331541218279556) (lf 68726792478765) (lf 138550008840236)) (node (lf 2617548835) (lf 62128917192781) (lf 68726725247036) (lf 14227767375)) (node (lf 32438747504683) (lf 6241869851) (lf 3227973) (lf 32438747504683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf123e2c24d0585 0xd1c00b47c785e2 0x1f2616d83b2868f 0x1f2e26681dd03f1) (w 0x13623e6c1750115 0x136611681bd0396 0x1f3e1cd825f0ad9 0x16123e8c34908a1)) (q (w 0x18e430547d38872 0x1f5600183390b52 0x1f5e21884430695 0x16a23ecc3a707b9) (w 0x17122d4c0030b56 0xc04385a70c7a 0x123e0c5848e8b57 0x1f6e0038011039d))) (q (q (w 0x97c0fd809f0add 0xe6c23e47dd89a6 0x1f760e287dc8fbf 0x8323f0c16b0589) (w 0x1f8e11682290312 0x12a23f2c1a304d1 0xee23f3c5290396 0x69c13447e985b2)) (q (w 0x1fb603880a68fd7 0x17323f7c19b04d1 0x18142dac0870b6a 0x1fc6038822c8b9b) (w 0x16da3f9c0ef04f1 0x21c02a85c30c76 0x1fde0bb808a8feb 0xf523fcc4230af9)))) (q (q (q (w 0x10bc1a547fb8742 0x111c2c547fd887e 0x20060b082ca8fff 0x200e24184c90979) (w 0x11aa402c3a50ae5 0x9d2403c41b02ca 0xe841ec480981be 0x203622385889017)) (q (w 0x161c2c485230fad 0x203e21d83c68faf 0x1822408c1050509 0x21c19c85c50c7a) (w 0x1a7c2cd86969027 0x205e2cd8744902b 0x20663908655002d 0x5a40dc3a50171))) (q (q (w 0x1e04045481d81b2 0x1d4c00b481f8cc6 0x20860de86f88ea7 0x208e1f780d90239) (w 0x9d2412c5330b0d 0x18f42ed482781ae 0xeee20d83ba8bb7 0x15c4243881d0791)) (q (w 0x20a62968586903b 0xa12415c1b304e5 0xbc4255482d83b2 0x20c618383d8905f) (w 0x1612419c1dd03ed 0x9ca41ac36306c2 0xc1c36b4837836e 0x14cc25448398dba))))) (q (q (q (q (w 0x9e241ec1cb1077 0x120c253483f836e 0xab415886fe9083 0x2116158869e9087) (w 0x211e15682990dc9 0x1b04351859b0fad 0x5cc08c47d78d72 0x111c1d083c69093)) (q (w 0x1bda426c0e31097 0x1cd2427c7b7056a 0x182419c48518536 0x214e24384a88c13) (w 0x129a42ac30707b9 0xfc4424485785e2 0x2166066826a9093 0x23e18a808f0625))) (q (q (w 0xc2242dc4df0929 0x157a42ec30d099e 0x9a242fc255070a 0x40441848618532) (w 0x1694303833890c7 0x181e1cc808a8b4b 0x21962a581dd0979 0xb12433c0e70791)) (q (w 0x146c2b2486982b2 0x71c17d84aa90d7 0xbc426384aa90db 0xe8c1e5486f8906) (w 0x168c31d85ce90e3 0x22a06ac00301aa 0x71c0fb40a18142 0x21c621888708b9f)))) (q (q (q (w 0x120c18384c7097d 0x21d6080828490e7 0xbfa43bc381062d 0x12a42558363004e) (w 0x21e643681c703ee 0x432150c2a10fdd 0xbd4255487b81ee 0x21f6027810e85eb)) (q (w 0x183243fc0750459 0xb0a2d7c3390b5e 0x6740f7460d8536 0x220e29b858c9103) (w 0xee2442c1dd10e9 0x13242544887819a 0x222e09681469113 0xed2446c04f0225))) (q (q (w 0x58c446488f85b2 0x224e16d83b49123 0x5ac08648958836 0x22660e981e8912f) (w 0xf6244dc2db0939 0x584162489d8202 0x182e3058338913f 0xa12450c29d113d)) (q (w 0xe0423748a38206 0x22460638890914b 0x12b2453c4c50951 0x72c13c48a986ca) (w 0x22b614382729157 0xeda457c4f5092d 0x6f445648b18836 0x22d60b282ca9167)))))) (q (q (q (q (q (w 0x21c309863b0b85 0x3bc13a48b78712 0x22ee16c849a9173 0x21a45ec2450595) (w 0x93416545c58b8a 0x2306280857a917f 0xa12408c1d91021 0xa9413548c383a6)) (q (w 0x231e20c83b6918b 0x130a464c0cd0225 0xa7c2bd48cb8ae2 0x233e152857c919b) (w 0xf321c1c383062d 0x102a468c43b07d6 0xf841e348d38862 0xa6413548d58742))) (q (q (w 0x236627a858a91af 0xce246dc1a303dd 0x107c2be46118c22 0xf341d083f691bb) (w 0x238622388df8796 0x12ea471c48b0ae5 0x18e42dd48e58a96 0x17fe31c85fe8b77)) (q (w 0x168e31d85a30005 0x239e12f806103f1 0x23a607b845307ad 0x2392475c6550115) (w 0x77414248ed8906 0x173e02d85ce91df 0x157a478c04703d5 0xb641d948f38702)))) (q (q (q (w 0x23de090814291eb 0x15b215cc2b90fd5 0x22a47cc37b06ea 0xcfc3e848fb84be) (w 0x1d0c44287488fa3 0xe5c23f48858516 0xb44169832091fb 0x10c02284c091ff)) (q (w 0xd9c273834a9203 0x45a481c56d0ade 0x3fc1eb490581fa 0x241e023832881ff) (w 0x24262a4851d0ad5 0x242e265854b0ad9 0x1c8639087fd0d4d 0x15aa3fec8ff1205))) (q (q (w 0xe643f6452f8a5e 0x172631985c88fdb 0x23fe37d88730df1 0xf6a481c0470231) (w 0x4ec114490d860e 0xde41ba847e921f 0xaec067826a9223 0x170c31d85dc9227)) (q (w 0xc0c43b45dd810e 0x240e48181ee922b 0x245e38e840d119d 0x1eea48cc0bb04d9) (w 0xd9c2b5491b8346 0x152c260435d86ba 0x19fc0d18698923b 0x248644286c8923f))))) (q (q (q (q (w 0xeda475c72711d5 0x81c0c74923819a 0x1fb602f87ec924b 0x233a493c25d0115) (w 0x121c0c749298832 0x24b610382269257 0xa02bc05703e1 0x172404345a78b4e)) (q (w 0x24be18384ba8b93 0x22a498c45b08f5 0xb4c1854933872e 0xc2616983088617) (w 0x117a186c2d30619 0xb5c247445f86f2 0xc061688300891f 0xeb217ec2d105f9))) (q (q (w 0xdec2a743ad85aa 0x78602181e08a9f 0xe72082c0410209 0xdd41cf439d86ea) (w 0x19e01f8066873f 0xbfa032c03f00c9 0xde405042ff85a2 0x3ee01c80fa926b)) (q (w 0xe1a1c5c36d0715 0xf4182438786da 0x14601b8050860b 0x152029c03700a5) (w 0xb341724055806e 0xba616682e885cb 0x151222bc37108ad 0xb34173454586e6)))) (q (q (q (w 0xe261b6838885cf 0x21720ebc03b03ad 0xe8c469485d85a6 0x1c86393872091a7) (w 0x1fd2473c4d711cd 0xb5c40e47f5806e 0x1f5e35687d6903b 0x1ff243cc00b10f1)) (q (w 0x16cc00147fd91f2 0x16b62d680028b67 0x21a001c5b10005 0x170c04345b18b8e) (w 0x21e2e580868b87 0x18c219cc60f0671 0x18ec2e145c78c76 0x172e31e85d08b87))) (q (q (w 0x187a2e8c63d0bf9 0x18f42d345fd8c7a 0x182631e86088b4f 0x17922ebc6390bad) (w 0x18e42f545e58c72 0x16b631985ac8bd7 0xa307c6290c31 0x18a404340038c52)) (q (w 0xce63148338810f 0x17022dec5f90b79 0x17e42f045c18bf2 0x17b62fc85ec8bc3) (w 0x17da2f9c5f90be5 0x17e42d945f78bf2 0xb5e16b80168b67 0x5a168c2d1002d))))))) (q (q (q (q (q (q (w 0xb4c00b42d585aa 0xd161a2801685a7 0x5a2fcc74f002d 0x1b3400b46198dd6) (w 0x18a63af80168c3f 0x5a318c6ad002d 0x1d5c00b46338ec6 0x18ee38380168c73)) (q (w 0x5a31ec739002d 0x1dac00b468b8d16 0x1b363ad80168d5b 0xd2a00bc767002d) (w 0x2c1a540138026 0x5600a834a8017 0xc121a5c65b0695 0xc2a167c36f059e))) (q (q (w 0xddc184430586ee 0xc2e1bb830c8613 0x17e2169c04505a5 0x197c1a5430d8cba) (w 0x17e61bb885c8697 0x187a30cc64d0c31 0x19bc314461f8c92 0x18c632286308c53)) (q (w 0x18e2319c6730c65 0x198c3a946398cce 0x18ee328863a8c8b 0x1a2a31ec6590c79) (w 0x19ec356464d8c82 0x197633586cc8cb7 0x1f5a00bc677002d 0x14340d6465f8d66)))) (q (q (q (w 0x168c2d485e30c16 0x178e0098644835b 0x19be35081a30d75 0x1a2e36d85010dbd) (w 0x1ab61b383630795 0x11e2366c4850ae5 0x13ca375c4810b26 0x204a383c54d0912)) (q (w 0x16aa39cc24309f2 0x12ea3a7c6d10d96 0xacc37247538a9a 0xd8c17f4757853a) (w 0x1a9a3adc4ab0952 0x1d5e3ab86a30536 0xb3a3afc17d0b4d 0x178a1b7c36f0b9a))) (q (q (w 0x13c43b45cd802a 0x5400986308bc7 0x5400988188ec7 0x1836122860c8ecf) (w 0x11ba3b5c4f50abd 0xe0444683190762 0x15c41ea47d7809e 0x21de18384bb10bb)) (q (w 0x23e600980150c31 0x5340a480db0259 0xea400a82d4926f 0xf6c1eb8045074e) (w 0x24ee1bf88129273 0x12ea49ec0db04e9 0xf6c1ec858f0ae2 0x4c005863c927f))))) (q (q (q (q (w 0x2c31d4941802a 0x23e231dc0150026 0x1bf429588f98016 0x232c1ee49438de2) (w 0x251602781ee9197 0x251e02581690225 0x1d9a4a4c52d0b19 0x62c2b947678016)) (q (w 0x253616d849a9297 0xb644a7c3030625 0x13d42a084a70976 0x2546241855f0aba) (w 0x18424a9c37d08f9 0x23ca4aac40f082e 0x22c24abc2490a0a 0xe042ae4959818e))) (q (q (w 0x25760e4827292b7 0x257e0b581610d71 0x258614280b10209 0x18ea4b1c19f092d) (w 0x1694309463b8e1a 0x13c46d49658712 0xe401b810e91b7 0x1d8e005876292cf)) (q (w 0x17324a0c73f1281 0x147c2c545cd8016 0xbb426384a692d3 0x25ae20783b685db) (w 0x75a4b6c4f7092d 0xe2423645eb8bd6 0x54009861e92df 0x140c30549718016)))) (q (q (q (w 0x25d60e4827a92e7 0x53413c82230b15 0x25c6369897092ef 0x25b424e82e10c11) (w 0x17762ee816e92f3 0xedc1dc835505cd 0x235a4bdc5c30bf6 0xff41db497d819a)) (q (w 0x56c0ab810c92ff 0x93c0b382c89303 0x2616299858a9307 0x9b40d186e70e8e) (w 0x16643a542a18542 0xa861508702930f 0x43a4c4c23f0585 0xb9c000804901f6))) (q (q (w 0x170c2e485fb0bb2 0x56c162400192ce 0x263612882c89317 0x1c4c38c898f82d6) (w 0x235c4c8c59b0b32 0x264438142a18542 0xee2150c2a1019a 0x4cc1db4991859a)) (q (w 0x60c12b81e88267 0xd3c23749938402 0x182409284170776 0x2b407d85d50bb6) (w 0xee2092c96b1322 0x11a21ddc3b706aa 0x7ba2eac37f082e 0x1562010c0490042)))))) (q (q (q (q (q (w 0x15722edc54311b2 0xe040f68995846e 0x11b24cbc241009e 0xb224ccc36d06e2) (w 0x80415f499b847e 0xa5a4cec5f70b66 0x16a4304899f840a 0x26861c486170c2a)) (q (w 0x157c11b849303d1 0xafa4d1c2410aba 0x49414b829303fe 0xb9c4d18467021a) (w 0x17142fb85fb132e 0x264430486110b4a 0x43a092c96712d6 0x138c056855903ce))) (q (q (w 0x169c15f82910526 0x25b427b8197033e 0x178c17342bf92ce 0xdbc2fa85fb057e) (w 0xafe4b385c30b8a 0x49415f82410bb5 0x2092c99104ca 0x8417182dd0482)) (q (w 0xee41db8987024a 0x15ca000c3bb12b2 0x11b2092c2d505ae 0x189c1c482bf88ae) (w 0xb762e185c90c26 0x5ac44685db9336 0x17de2cc86748beb 0x17d24cbc0490225)))) (q (q (q (w 0x40b5898d0bee 0x2662000c3bb12d6 0xb9a2fbc73d02d6 0x13d430b84970bfe) (w 0x79c236858b0712 0xb2444681131302 0x266e0ae898d02ba 0x266a4d1c5330f75)) (q (w 0x15624cdc15d132e 0xb9c271896d03ce 0x267427a86010c22 0x223408980490b16) (w 0x3e40a98293052e 0x5744cd8987021a 0x25641dd800100fe 0x9944c8896b0772))) (q (q (w 0x150c2d740018bee 0x1fe21386230b92 0x21c311c6350a89 0xffc14b82351337) (w 0x13d42ac807f066e 0xeec4c681610b16 0x259c1288991076e 0xd441a783b4846b)) (q (w 0x269e0ad898c934b 0x26a61b683730ab9 0x8d612889a7046a 0x26ae2cd85990f69) (w 0x44d58235102d 0x8d60b381128003 0x40258947102e 0x53435d40018542))))) (q (q (q (q (w 0x1bd24d6c1cb0446 0x125c4d686ed11fe 0x74c47fc19109ea 0x1f5c13c819103d2) (w 0x944165829b0b16 0x166437e49af82d6 0x13c47f49ad935a 0x6440f481ef03a6)) (q (w 0xb2c14d858b04f2 0x26b247fc0c70176 0x162c13c84f5092e 0x26c61c4846e935b) (w 0x91413c81911359 0x31c4d7816b11fe 0x115423548ff8176 0x16a420785b1135b))) (q (q (w 0x138c4ce81830c22 0x1b9c11b821d043e 0x644034822303d2 0x1aa439b8279029a) (w 0xdfc27a82650cae 0x162c27a855f0ab2 0x64413c4183930e 0x60c08581ef043b)) (q (w 0x17dc06580bf0176 0x5320c1c0c711fe 0x1aa413c86e70446 0x157c1c281828bef) (w 0x162c27a85f70492 0x31c05d88ff130e 0xe401b81108307 0x23fe02781ea8bef)))) (q (q (q (w 0x18d41c383310a89 0xdc2e180870c26 0x7bc0f4836d046e 0x6442af8559128a) (w 0xde2c5827909ea 0x1e2198c59b0d71 0x88c1b5802b011a 0x5342c58279006e)) (q (w 0x205c12889a70662 0x42c16440379356 0x72c3d8407983de 0x60c01b43318dee) (w 0xa8400080bb018e 0xedc233898c8003 0x263201bc2510abe 0x236401b418382be))) (q (q (w 0x36c075864c806f 0x18d614e88b48543 0x205e0f4801903d9 0x1a1a2f5c5eb0b61) (w 0xa6c10f4037806e 0x64403482230d02 0x162c13c814d09ea 0x5b42e2499d8d0e)) (q (w 0x262416581950b4e 0xa6443080c301a2 0xdc05d899d0d06 0x9440c186350cfa) (w 0x166434386970d3a 0x1a3c31f86890b36 0x6dc43f8014806f 0xa740b282c48307)))))))) (q (q (q (q (q (q (q (w 0x26760c881e88c6b 0x1cca000c001006d 0x166c2cc872d131e 0x12c11a40378d0a) (w 0x36c0758818846b 0x26ce0cb8496935f 0x600080370e39 0xde12482510dcd)) (q (w 0xb2a4dac1a304d9 0x26e612889b782d6 0x26ee37e85250df1 0x5a4d1c52d1345) (w 0x1e5400a800b0026 0x26fe2928531137b 0x270629685371379 0x11f2461c0f71185))) (q (q (w 0x14ac3a549c38722 0x14942c249c59282 0x60008588938f 0x1d043ce898f0f45) (w 0x17324e4c59b0b32 0x1d449b45cd8f02 0x16224e6c5cd1397 0x600086931392)) (q (w 0x196c0c7827d04e5 0x272613c80eb01b6 0x7240a680db068d 0x13a44e48223036e) (w 0x24da275c67b09d6 0x13ac29c833d06d6 0x14e614e880089d7 0x196a275c55109d5)))) (q (q (q (w 0x1e6400a800b0026 0x269403f83b69393 0x109a03fc5590abe 0x124c2d283b50c3a) (w 0x8d403f850309ee 0x9440c882790176 0x25e411b85c48c3b 0xe1c4ca49a58ab2)) (q (w 0x140c30486150b8a 0x7a40f7804b134a 0x94430e896d128a 0x15642a084f28c3b) (w 0x196c249848d040e 0x2ec07580db0772 0x266a4cac19104f2 0x48c05749a5846e))) (q (q (w 0xb2403c85a90212 0x185c30985c303aa 0x12c4d2855d070e 0x25140f481ef0092) (w 0x48e19b832f04a2 0xcbe03a812d0291 0x196c19789950029 0x64413c80eb01b6)) (q (w 0x13ac30e83fb0246 0x1e643cb87690cf2 0x15442d08461134e 0x1e9412885390d82) (w 0x1244000869f0e6a 0x12b427a807e89d7 0x1fe1fd83b905b2 0x272429087e90959))))) (q (q (q (q (w 0x196c243807f065e 0x2ec07580db046a 0x13ac3de81cb04f2 0x168423085390d82) (w 0x1da433c8251134e 0x1a7c3d287350f2e 0x43203fc5510002 0xa52275c0bf01f2)) (q (w 0x187605f810f015a 0x25b44bc85030c11 0x403f874c8a07 0x25b6282896280ff) (w 0x1fc37f860d0e99 0x1d3203fc0010e6a 0x1cd403f871b12fa 0x1fe000869f0f4a))) (q (q (w 0x19e41dd85f50e99 0x17d64a3896b0f2e 0x17d44bcc59d0f6d 0x5ac16445f58f86) (w 0x25e434f874d132b 0xb8428a49798f86 0x22a4e7c49b040a 0x274e37f89d180e2)) (q (w 0x19ec3cc874d048a 0x31c360814d0d82 0x1a7c4bc85f50176 0x25e60ad82c88beb) (w 0x11b402483511341 0x2234089815308d6 0x25ac44b898109d6 0x16743db874d02ba)))) (q (q (q (w 0x1f0c3cb87690cf2 0x18344e949a180f6 0x1b040a6867b0f32 0x17d44d080bb018e) (w 0x1cd403f874d0d3e 0x7b203fc0010f4a 0x7b22fac1ef02fe 0x1df426f804f134a)) (q (w 0xdf41f2855d0abe 0x1edc22d847d08f6 0x1e5c33c87af131e 0x268611a8251134e) (w 0x69602481a503dd 0x268634f89a10f85 0x19ec3cc896d13a5 0x1f0c12885390d82))) (q (q (w 0x42c14d88be934b 0x6440e581ef0dfe 0x2ec128869f04f2 0x274c4d287bc93a7) (w 0x1c6c4d080bb029a 0x94429c86c112fa 0x268634f87350f86 0x1edc0b5896b0bb5)) (q (w 0x1e5c33c859708b6 0x152c3d782350aa2 0x26963ef808a8bb7 0x5ac3db89d388b6) (w 0x1ebc3e085db111a 0x176e33d87990776 0x11640458071126d 0x8641ac806c93ab)))))) (q (q (q (q (q (w 0x1b60c982010436 0x1a7a0c9c4870959 0x1e9403f89a10bb6 0x181c48543598002) (w 0x19ec3cc87c10bb7 0x275e22d847c8c0f 0x223411c86070ef9 0x1a7c1ac815b12f2)) (q (w 0x43d2807f1342 0xd664e8814c80ff 0x31c360860d0dfe 0x1cd43cc807f0176) (w 0x434f87a50cf6 0x181e024888080ff 0x6000807f0e99 0xafa03fc2431329))) (q (q (w 0x1fd42e483110c4e 0x1d7c09242bf8036 0x15406d80eb0b72 0x11b4361838112ee) (w 0x25e44c084eb049a 0x162c27a885f057e 0xee44ac801b0d42 0x1b2c32386d10c92)) (q (w 0x44c4b5897d0d8a 0x166c36c807f02d6 0x1d3a03fc6df0dc2 0x8640b381ff0402) (w 0x93414d89790596 0x9e436180690322 0x32c3508977029a 0x1fc05d80c7017e)))) (q (q (q (w 0x1b84323897d0d8a 0x166436486df0cfe 0x22fa034c6d50dc2 0x1624370407f82c2) (w 0xe9c2b9406980d2 0xafe1f2847a8433 0x1a600080690d8d 0x1e2c3ae866d1025)) (q (w 0x12b405d87e88623 0x1ba4409475f84f2 0x204a325c6ef0c96 0x6ba374c9671322) (w 0xec0bf85b10bca 0x32c08581ed03de 0x13e420989a90dd2 0x15ec2be85090a0e))) (q (q (w 0x269c16581671312 0x5fe14f82511182 0x6bc0c781d3102d 0x12141a3817d040e) (w 0x9e44e680db01d6 0x1bcc1fd81230396 0x141c27c85e50c12 0x15ec2d885c50a12)) (q (w 0x1e7c35a81671312 0x23044d385390596 0x1d44330829f04a2 0x9940bf877f0cc6) (w 0x120c26384a88247 0x16842308122835f 0x170a2d8c5510aea 0x16a430480f90a86))))) (q (q (q (q (w 0xe1c30b86150c26 0x125a2f2c55f0ab2 0x12c2f286ef83ce 0x223408681130092) (w 0x177c2a186088fd3 0x16a22efc16f0bba 0xe1c42fc617015e 0x177c0a8814f10fa)) (q (w 0x6942af85590126 0x544377810e9103 0x220412082530bba 0x18f40be87e90ddf) (w 0x1cf405d80db01d6 0x1d1c35486570e6e 0x25de0c884969103 0x1084440897984f2))) (q (q (w 0x1d1c28085790826 0xb9c1dc48818556 0x13ac2d9860112fb 0x18062f2824112f6) (w 0x1cf42bc84130842 0x223423086570e6e 0x44c0258049021a 0x15dc44784ac92f7)) (q (w 0x12442f488f89ea 0x53c43e810f070e 0x156404985df02a2 0x24cc23c45df8abe) (w 0x1cec3a1845b07ca 0x94c2ee815110fa 0x104c21085df0482 0x121c447857912f6)))) (q (q (q (w 0x36c075863d02fa 0x12440e582790176 0x168435484611102 0x195c39f86590dce) (w 0x15442ba873d0e6e 0x1fa242fc2ab0552 0x1fa64d985f71322 0x1fa63f483b10929)) (q (w 0x22061b683730aad 0x106420984210fd2 0x1bba3f4c5010af2 0x1bbe4d989671322) (w 0x25f2010c02105cd 0x17dc30042e78bf6 0x12c024810d111a 0x54c14b46018226))) (q (q (w 0x79c0f2818492cf 0x170c30983870abe 0x814272854312ce 0x43444685f70c02) (w 0xb9a300c1130096 0x223430082e78b4a 0xeca2d2c1130092 0x24c2af42cd859a)) (q (w 0x141c2bc460184a6 0x104c37749678842 0x1d1c28087e90af2 0x1692377c9670e7a) (w 0x22044c889670fd2 0x1d1a2d2c5790826 0x121c3af47e9892a 0x36c075863d1103))))))) (q (q (q (q (q (q (w 0x1aa40e5897b84f2 0x3ac32e497d8dce 0xb9a4d0c6b901b6 0x1d1a024c0491322) (w 0x13d4284842312fa 0x217c460857b0afa 0x217e11c855885cf 0x1a42d882e70e81)) (q (w 0x1eec2ce87b085cf 0x134443f82fe8b63 0x121c25684a90ac6 0x1ed413c89a101d6) (w 0x158e35c86f70662 0x36c0758881002d 0x1afc37e81cb04f2 0x13ec2d885630b3a))) (q (q (w 0x1e4a2b1c4f509fe 0xb2a2d8c7870b3a 0x204a43fc24f02ce 0x204a4bec6690eb2) (w 0x25f42ce86750eca 0x158c4c585b110fe 0x108c20c83570826 0xa7c4c4857b0afa)) (q (w 0xec445587e88ac7 0x16743a245b18176 0x15e44c8c4190fd3 0x121c31e49a78e96) (w 0x2ec06d80eb111e 0x115a4e6c1cb04f2 0xe24237846902ba 0x224c30486150c4a)))) (q (q (q (w 0xd62449c96b128e 0x1cdc39e88930176 0x14343f486590e7e 0x15dc4e6874709f6) (w 0xaac37386a9134e 0x15f21acc74b0552 0x158c3a583591322 0x158e243888e86b3)) (q (w 0x144c19cc3390c5d 0x16743f0879c8fd3 0xd643d18741053e 0x1c0a173c06905ce) (w 0x1c0a1acc29f054a 0x251e1ac885902fe 0x1c4a4c8c0fb0221 0x15f438c84190b3a))) (q (q (w 0x251e4a3835910b2 0x17144d3c1950b4d 0x93c11f898b04d2 0x9ac16580bd0192) (w 0x13e42bd49d182d6 0x1e8a4edc2a513b3 0x27443ce89db0b3a 0xa943bf87510cc2)) (q (w 0x3244d349d18e82 0x231413485c5017a 0xa944c4898b10fe 0xffc14949db8e82) (w 0x6541ab85a90c16 0x233c2bd80bd0192 0x274415288c504d2 0x19843a8877f0e1e))))) (q (q (q (q (w 0xb9e03482e7128e 0xa7c4a3c2510585 0x167434e49d18d0e 0x15f420c869713a2) (w 0x9e24e8c687053e 0x9ca4eec4870542 0x274434949df8396 0xee2173c06905ce)) (q (w 0x150c2da49d185b6 0x185430d815b0c12 0x27442f28387021a 0x6942ac855f046a) (w 0x18422f2c9b304a2 0x2fc1d885b310b6 0x15640d289b30bca 0xf4447145e584a2))) (q (q (w 0x131c4ea830908f2 0x121c0ef84c3097a 0x36c07588190e62 0x179439781cb04f2) (w 0x1c7c32987270caa 0x157c1be84610e4a 0x1c7412885590a82 0x15e44b384130d0a)) (q (w 0x1a9c2ba85510b42 0x1c7415a86e5056e 0x77c25e43d18af6 0x186e26585e58916) (w 0x216e20c859d0e59 0x1ca41e887330af2 0x26ba1e8c2e700d2 0x72c13c80bb0ac6)))) (q (q (q (w 0x1b9415b86a70ac7 0x23aa4f0c71d056a 0xedc05d814d00e2 0x15dc35386e513c7) (w 0x1ca403482b7056a 0x27961e882e70e3a 0x1404399885b0af9 0x9e444089ae93cf)) (q (w 0x1b940b081cb0d4e 0x1ccc12885090596 0x27a627a871d0d0a 0x27a42be885b0e51) (w 0x1a44f289e70e5e 0xf461e882e70e52 0x216242dc121028d 0x1a1438e89e58562))) (q (q (w 0x1ca41e889e78e02 0xafa173c06905ce 0x1cec3a182bf88b6 0x9042ee815110fa) (w 0x3ac31e817d0bbe 0x72c300827901b6 0x1cdc39e86ef0b4a 0x1d1415586a90cae)) (q (w 0x1b9c20985b10832 0xa7c2bc84210552 0x272c4a0417d8af6 0xc0c1ee43d188b2) (w 0x21f418b83a701ee 0xfd439d8941009e 0x11ec1be83950722 0x11f21e8c3d108fa)))))) (q (q (q (q (q (w 0x121425645a593aa 0xb6416d87470396 0xe5439d804f0632 0xf4428e85a506fa) (w 0x1d2c1e8c6590e7e 0x1aa43a285b102fa 0xaa415584190dce 0xb9c2bd8579053e)) (q (w 0x25ec354417d80d2 0x1d1c0e584f50846 0x5fc28486e70a02 0x273435445a584ca) (w 0x1b9c2d2857d0556 0x5fc28085090e8e 0x22044d0417f84ca 0x13ec3d8833104f2))) (q (q (w 0x108c27a878712fa 0x169621084130832 0x15dc2d8c4e10521 0xe544eb87828bbb) (w 0x177e1dc82db0eda 0x36c07588810619 0x177c18881cb04f2 0x13d437487930d62)) (q (w 0x180610e849a8bbf 0x1bbe32186ab1025 0xec445586010621 0x5fc2ee85df0176) (w 0x169421084130846 0x15dc43f89891316 0x15dc2d8864a8623 0x262c18884210826)))) (q (q (q (w 0xc462bb887f1312 0x9e43a381910935 0xf4405d83b11156 0x1d2c35487450dce) (w 0x5f40bf82e70622 0xc4603484190846 0x1222d2c03b0bd5 0x16a2024c113111a)) (q (w 0x12405f80cb00da 0x182c2da816f0476 0x5be30885e10b82 0x1240a7c14f0525) (w 0x16a410082908093 0x182c02480bf0196 0x67430e85b28093 0x91c2fa81ef0422))) (q (q (w 0x1844024816f0096 0x183439e87370cae 0x1084188850f09fe 0x15dc21184190826) (w 0x612024c06902fa 0x16a40cb81d50406 0xb341db80bf0196 0x224c1e8874482df)) (q (w 0x6763a5873d059a 0x4840cb8993052d 0x2ec05f81470b52 0x195c12b81a5033a) (w 0x18442f9860b0dce 0x7ba0cec2cd0e7a 0xed408984930122 0x2444c841a58096))))) (q (q (q (q (w 0x2fc06585a90bea 0x67403d804b034a 0xb3430585d702de 0x165a03dc6570e7a) (w 0x5be22980918a92 0x1d409089410802 0xedc05d814d028e 0x13ec286807b07f6)) (q (w 0x1aa437389cd0e8e 0xa7c15482ab0e96 0x5f40bf80490afa 0x1efa024c06905ce) (w 0x1d63bd87ad10e6 0x7a203dc2ab0ff1 0x48a0bec2370466 0x1e6a091c29f1372))) (q (q (w 0x1e74331878113a6 0x13ec409841102ff 0x19843bf83570ea2 0x44c02782dc833b) (w 0x5fc3bf866102d6 0x1e8c43f898b1312 0x5fc05d88aa82ff 0xd5c3798513066e)) (q (w 0x21fc4c480870c5e 0x1d044c586610efe 0x36c322417f8f3e 0x8440f741a581d6) (w 0x2bc14a81090403 0x1b603685a6815f 0x2bc14a810b0401 0x14e41ff860700da)))) (q (q (q (w 0x13fc12288130596 0x17143a8819d02fe 0x16fc2bd857d06ae 0x1dfc43f89890b86) (w 0xa7c3d1898b0cc2 0x1a43a081230e82 0x1d7a024c04905ce 0x1a6434081cb13ba)) (q (w 0x13d434984fb09fe 0x2be0a782c480db 0x204c084c24f0585 0x1a3c34489890c7e) (w 0x19f42bd806d015e 0x15f4210841300f6 0x1b63498687053e 0x48e0a8815708d5))) (q (q (w 0x126034804900d9 0x26244c585b11025 0x1c0c209842110fe 0x15ec32787050e16) (w 0x1b61ac88590afa 0x1d443bf89db0e1d 0x124034806d0cc2 0x13e44e9869c80db)) (q (w 0x16a434b860b0d2a 0x65420c84130842 0x233c2bd80c301a2 0x1a0c15288c504d2) (w 0x1a2431f868f0d22 0x12403686410d26 0x1cba024c2e700d2 0x1caa036c50113c2))))))))) (q (q (q (q (q (q (q (q (w 0x1cb423e872d08b6 0xb9c03485790832 0x1c74128855f06fa 0x1ca403680490e52) (w 0x278a036c04900d2 0x1b9415b86a70832 0x27520a7c71d056a 0x19544d287270caa)) (q (w 0x12435382e70e4e 0x1cb402486e502a3 0xad415b8729029e 0x1b439980690e3a) (w 0x1c40a6406d8092 0x5444a38732829f 0x106439684230e3a 0x1a4394806d0afa))) (q (q (w 0x91416141518092 0x1c740a886e502ff 0x1ca44f3804900da 0xe22024c0690092) (w 0x106423783b3069e 0x120c3f3406d82d6 0x67618388e482a3 0x2002100c3ab0ae5)) (q (w 0x36c13c420384a2 0x40c1d488308423 0x1a8c49e86188477 0xb3605d88c6848f) (w 0x258a16ec5090af5 0x10642be42e78a1e 0xed628088cc8623 0x14ba1e8c45b0ff5)))) (q (q (q (w 0x15a21ffc25d0726 0xa2414244f986fa 0x13f627e89628a27 0xc02297c9330901) (w 0x16c61e385398062 0x16d608688e908d5 0x1c022dfc1bd04e5 0xb122e0c2b1053e)) (q (w 0x12942c545d782be 0x120c25f44a58796 0x177e12889448bbb 0x20422f0c5250b0d) (w 0x1d5c03f45eb850e 0x17ce06689b480ff 0x1562303c4310b11 0xcc17f46118a0a))) (q (q (w 0x18be1c2893a8c3b 0x7c2325c4890ae5 0xf1232ac0470472 0x13dc4b946618742) (w 0x1d460d1872e8cc7 0x1874253475f8e02 0x1db622388d88c3b 0x11b23f3c2db0e5d)) (q (w 0xb6c44348818702 0x231615a82c29127 0x206244ec5711139 0xe843e348cf8392) (w 0x1ce639c857a91d3 0x24ce05d840d078d 0xb2a49dc0c504e1 0x182a4b9c24f02da))))) (q (q (q (q (w 0x15f42bd83570822 0x25f6208857c92f7 0x169a4c8c0e30799 0x12524c9c0bf0196) (w 0x3bc40749a58a02 0x13ec0cb87d49397 0x5ac20c846a832f 0x24fe183893e939b)) (q (w 0x15f24e9c1910955 0x115a499c26b1266 0x15ea2d7c5af0c4e 0x96c2b344ff89fe) (w 0xfc41f5804893ab 0x116c2ce859693af 0x23b626288ec93b7 0x1d9a174c01b05d1))) (q (q (w 0x277639384350892 0x27862a384890979 0x151e2a38489125d 0x5424f1c54b13b5) (w 0x68c24e4151898a 0x27a6262884093cf 0x9aa4f5c1990b51 0xa2c43a40c18182)) (q (w 0x27be39581dd13db 0xabc13549f18d0a 0x27cc06289f093e7 0x27c60d186c70e62) (w 0x27c64f882af04d1 0x9c61e380bb04e1 0x20ca4f9c30707a1 0x27c438e48338516)))) (q (q (q (w 0x105620a857c93e3 0xaec4fac0c504d5 0x4041f1880a93ef 0x27e627d857a9017) (w 0x27ee009800b01e5 0x2ce1d580b30815 0x18e416980410fb1 0x6ec13943ab868a)) (q (w 0x22a61b588a893fb 0x27fe26783070981 0x1d8a500c2b1128d 0xb4c25f47638d66) (w 0x6d624181c7036a 0x71e06780c50d25 0x280e0f9809d03ed 0xa12502c2990589))) (q (q (w 0x5ac4464a0783be 0x60411785aa9413 0x13922d5c16d0522 0x7ea272c62f0aa6) (w 0xde42cb41fb80c2 0x37c168462f86f6 0xc9a505c3c7078a 0x93437a4a0d860e)) (q (w 0x10342c44a0f8e86 0x284e211857e9423 0x41250ac0eb0c79 0x280c13040b5816a) (w 0xaac354410583e6 0x104021828483e7 0xf1c1b0830084c3 0x10cc0054a178792)))))) (q (q (q (q (q (w 0xa0c1ee4a19888a 0x6cc0e182d49437 0x287e217840a943b 0x25ea510c03105fd) (w 0x40c1ee497b93f2 0xcfc1804a238752 0x20460088810944b 0x289e24581db0979)) (q (w 0xb5a44ac0c71129 0xf141e380310162 0x280c03381f69453 0x7de022830880cf) (w 0x161a184c2d90625 0x13242ee4a2b8a3e 0x173e26a85ce8bbb 0x177202bc1bf00ad))) (q (q (w 0x148c2c641bf83ba 0x11dc0ba87d0945b 0x153c182839708fe 0x28be1ad839e8fa3) (w 0x126a272c55509c9 0x52518c2df0352 0x192519c42b086e 0x70c13b4a35813e)) (q (w 0xeca51cc0e5146f 0x6e44964a3b881a 0xc1602283048373 0x17e2185c0450615) (w 0x1c9c3b345f9808a 0x23e637888f88ecf 0x26ea3a9c4890ea5 0x147c4df492d9346)))) (q (q (q (w 0x26ee29189c09347 0x692150c0e10541 0x14944f441a581de 0x151e2658546937f) (w 0xdba4a1c9bb1285 0x120c176403d807a 0xdbe24188a685db 0x6e202bc25900ad)) (q (w 0xaac46e41b98a42 0x20460078810914f 0x218a0dac4c90369 0x173c43c486387d2) (w 0x21e6130808a8b9f 0x1bba3a7c6470e9d 0x442f546ef8d62 0x24ee157893a8bd7))) (q (q (w 0x14ba4e0c5711451 0x4bc03f452f9222 0x244615788b480ff 0x13923e8c0450fa1) (w 0x95439c44e586da 0x14ec19f853e8e73 0xddc1bd84c08a77 0x17ae00785ea8a7f)) (q (w 0x161203fc20f00fd 0x286450b49e98862 0x72432d4a19878e 0xfac3754a29836e) (w 0xf9c23d46eb8876 0x6542d44a3d88b6 0xac41344a3f8342 0x1602521c1a31483))))) (q (q (q (q (w 0x3ea522c50d083a 0x3fa07dc5c90bb2 0x125207fc45b0752 0x291e28785d985b6) (w 0x159a524c1cb0fe5 0x1622525c56d06be 0x17a40eb4a4d8882 0x26cc12082df0b4e)) (q (w 0x13c4a281eb093a 0xb7e05f83b68483 0x16221c1c04d0705 0x12722f4c58706ce) (w 0x6dc3f9449d8a02 0x14dc2918014949f 0x1b6412887b494a3 0x1c6412886c494a7))) (q (q (w 0x1b7c48d871894ab 0x1c5c0d187b89237 0x29661d0857294af 0x1922d1c5a30b6d) (w 0xac44604065813a 0x2976206857894b7 0x1e8c38c89e50d39 0x1e7c066869894bf)) (q (w 0x298e08087aa94c3 0x13962ac84e50aad 0x299622484350029 0x18ba29fc53f0f21) (w 0x7743c84a678b32 0x92e125881294d3 0x1fea533ca670f31 0x29ae1bb837907c6)))) (q (q (q (w 0x1d9a536c2210285 0xd0c19d8a6f853e 0x9144db4a718682 0x29d6078897494e7) (w 0x29ac162816b0d21 0x29c43c283110f02 0x167431747818e7e 0x1e063ca87810f12)) (q (w 0x299a535c5990b0d 0x16323c0c7950f02 0xa2413a47958882 0x14fe534853e94cf) (w 0xa12538c40d028d 0xa2413b4a7781fa 0x29ee280857894f3 0xb5253ec0e504f5))) (q (q (w 0x29fe0dd81cd074a 0x1e2412889950d21 0x3845334a818f02 0x1c9c14c870d1507) (w 0xb2416181650ec6 0xd0c19d87891502 0x2a063c082510682 0x42ef81910fe5)) (q (w 0x275c3b78a830d22 0x1c343b1844108f2 0x5641618299053a 0xdd41bc833b131a) (w 0x9440f183410686 0x1c9c3cc8a810f02 0x4ce098813286eb 0x232a1bac3750e7d))))))) (q (q (q (q (q (q (w 0xdde1bb837906f6 0x80a1bcc2b50af5 0x10942c0437b856e 0x2a0c34844258a0e) (w 0x1e044a3873e8edf 0xd0c19d873f14de 0x160219dc3750682 0x132429f43418a0e)) (q (w 0xd0e3c8833b0da6 0x1e041a188c10f19 0xcee19d86d28687 0xad438688b30de1) (w 0xd0e19d83430562 0xe00185e70355 0x1e443c2810106ed 0x1cfa0d5c33b14d2))) (q (q (w 0x95416543438686 0xab43e2437582da 0x141e0b588be86ef 0x5940b5876f0d65) (w 0xb1c317859b0f12 0x16fc378824d0536 0xcec14383430f32 0x1c32163c7810e7e)) (q (w 0x1e240b582c7140a 0x1c9c348859b0e7e 0xd0c3cc862f0356 0x9b416c89d28357) (w 0x1d8a163c0cd110e 0xcee22384310886 0x1b0422284331391 0xd4423643438f4a)))) (q (q (q (w 0x14cc37a435188d6 0x26143cf453f8f52 0x14a43e145bf8de6 0x80a2f3c92d0dfe) (w 0x17cc3d1462f855e 0xb445482fe8d23 0x1a4634887ba8d67 0x1ea2369c5f30f71)) (q (w 0x162a378c79b0be6 0xf843e3470d881a 0x1cfe48c83c68e4f 0x7e23b7c8d90929) (w 0x19a0fcc09f014a 0x19e24181b50b9e 0xf141e388350a71 0xf1401883c68a73))) (q (q (w 0x1e0616c88e08b9f 0xf32033c4c900cd 0xbe41e6478585b2 0xe3c195478981da) (w 0x4b23c6c05905de 0x50e0a1814d080e 0x16e02d82ef1419 0x1d22203c41914f5)) (q (w 0x1f323c8c7c10562 0x6ac04547998356 0x1f1e0d587f68117 0x249a3e6c1ab10f1) (w 0x6ac05047f78356 0x560d580148143 0x4a43cc1ab1271 0x6ac00540138356))))) (q (q (q (q (w 0x60e0d581828017 0x176a465c1ab11f5 0x6ac4fd45db8356 0x24660d58a3291f7) (w 0x2862493c1ab14a1 0x6ac53249398356 0x10ec1d087268357 0x275e12882ca93a7)) (q (w 0x1e924fdc4f50951 0x26e452f4a0590b2 0x26e60838265140a 0x26e437089e50da9) (w 0x1af4062888c9373 0x20343de47798ef2 0x2502506c1a30cde 0x20943794a198886))) (q (q (w 0x15444dc4a338f4a 0x165c3e8808a94a3 0x12f23e8c04508b6 0x11743ec4a5f8a96) (w 0x27ee0c889fa8fb3 0x12ae24181c10955 0x299621a852312e1 0x29a636a8a430f3d)) (q (w 0x1732537c8590ee1 0x2a062c48523086a 0x2a163ce84410d69 0x14ba543c8590e81) (w 0x2794534452f8f32 0x10402283d894d3 0x14fc15688bc9513 0x1244263848310ae)))) (q (q (q (w 0x111c46c84969517 0x68c4da80c50d6e 0x1e9c0b58a8b0f52 0x23ea545c7ab0e86) (w 0xf2422184470ea6 0xe841788727098e 0x22ea546c30707c2 0x212c1e486bb0cde)) (q (w 0xe8408680bb018a 0x2a4614184c0951f 0x2502549c16b151d 0x68c39f84430c96) (w 0x3141364a958e8e 0x68c39f84470d72 0x2a3454a8a930f62 0x20c43fd80f708ba))) (q (q (w 0xe840838265060e 0x16d2549ca8b07c2 0x1c9c1e4840d0176 0x5ac1f083a105e2) (w 0x111c06286bc8b6b 0x1ee452b873f136a 0x2a4c3a487b30b6a 0x99454583a107c2)) (q (w 0x14ac1c685648b6b 0x11745468a8e8e7f 0xf841ec83d501ee 0x5ac36e86d70742) (w 0x16d436486d91072 0x271a2dac10704ca 0x99c50448398b32 0x1eb412889450596)))))) (q (q (q (q (q (w 0x5ac0fb877311da 0x13d447986ec9517 0x1aba546c58b130a 0x2a342068447114a) (w 0x94431782cb055a 0x29645454a8f82d6 0x29643a14a8b8906 0x1e9a549c4831516)) (q (w 0x2a4e2418a9314b2 0x126c35780bb0f01 0x1ddc31781a3136a 0xb2a3bdc1070ef6) (w 0x2a5612885df04ce 0x246c35f87810935 0x2ec0628a950f76 0x41c132877b1412))) (q (q (w 0x2184391477b82d6 0x11aa3c0c7770346 0x152c2cb84531422 0x28260b5877b0b32) (w 0x2f4354876d0481 0x195c39b89b5018a 0x146c4e242418346 0x11742c3876d8e96)) (q (w 0x261c3a5854b0b2e 0x1d1c3a1873b0482 0x9062da8a931412 0x20324e2ca531289) (w 0x1ae44e28a098b32 0x1d143ba81a31276 0x16d454982410f62 0x271c22387788483)))) (q (q (q (w 0x2a3c0b587bf0b32 0x9042da87490f66 0x166440686bc8ef3 0x1ecc52b877b1276) (w 0x99412087790e92 0x120c2b942418b6a 0x1b5c1d086dd0b6b 0x1dee14c86c68ef3)) (q (w 0x90436486d90fc2 0x24ee27a857a8483 0x2716263848310ae 0xf24529c0bb04d5) (w 0x2a4e14c8734951f 0x9142f34a958562 0x2a544e282cb04a2 0x1244263848310ae))) (q (q (w 0xe841f08a8e952f 0xbc454b87910f56 0xb12545c16b1516 0x2a2e0b58a8b0f22) (w 0x1d0c547c48314b1 0x1e9a545ca8b0e92 0x90454587b3151e 0x676265819c9517)) (q (w 0x1ef2472c4cb11c9 0x2a541624a978fca 0x290c3d84a9982d6 0x2a2c1208a990f6e) (w 0xa96152871c9533 0x1d343a381a304d2 0x2a2e1208a8b1532 0x2f452089eb12f5))))) (q (q (q (q (w 0x1de436d826b0192 0x191c37086d90562 0x2a2c36486d10d96 0xb1c2df42418482) (w 0x1d4c2e647798922 0x1ad41838449086a 0x131c3bc82c70f36 0x1f5c49647798906)) (q (w 0x16fc4c2858b0dda 0x1ca22dfc49102d6 0x1de42df840d1246 0xabc15682990e62) (w 0x1bb618388ec8b7f 0x28ca3bcc79b0f46 0x21643d18599117a 0x15d40b585bf13ae))) (q (q (w 0x3344da872e8b7f 0x1f5e14c82410e52 0x1e7c39481a310c1 0x9042df87d710b2) (w 0x14a427c83168b7f 0x22f416586f30472 0x1de41818771009e 0x1e84476854b098a)) (q (w 0x2a544dc8a5110b2 0x13e62df816b0482 0x29a43de85f30f49 0x13e612085bf09f2) (w 0x3342dfc8d70d8d 0x13e612084f90daa 0x1f5e4c385e10e95 0x66c20689850dcd)))) (q (q (q (w 0x25ee066826d1246 0x3344bd89b50e8d 0x231e463874c92f7 0x1d0436480cd12f6) (w 0x1cb227cc24109f2 0x1e7442c897b8532 0x2946158826a9373 0x13e44dcc9b90e89)) (q (w 0x132c2b242418482 0x9403244f98a96 0x3ca032c86f1216 0xf241eb80230162) (w 0xc2c1d0845b13a6 0x1344195832100ca 0x1b02011c2f1072a 0x1963d287af13a6))) (q (q (w 0x242e3cd880d0d6d 0xf94486828310e5 0x242e2cd890b08b6 0x1e843d589d30d79) (w 0x1f92032c0651216 0x22ba485c7bd152a 0x1e6c3d487d3141a 0x2a142974a0d8b36)) (q (w 0x24343fd80410d6a 0xf9422d8461060e 0xdf4375452f8b36 0x15740ac87a10d7a) (w 0x165c2a0898d0a5e 0x242c2cd8a0d08b6 0x18bc128824100ca 0x1f0454787ae80cb)))))))) (q (q (q (q (q (q (q (w 0x203432f452f8f4a 0x14bc2cd83771466 0x1df2297c62f08c2 0x1ca2375c7bd11b6) (w 0x251414c866f101a 0x1bac2cd8781128e 0x94412080650a5e 0x1f0a032ca010c5e)) (q (w 0x8a297c59b0b3a 0x1bae3cd87ad07d6 0x236e1f2843911d1 0x1f0a3bcc7790f41) (w 0xf943bc802311b6 0x1eb2011c52f0dd6 0x236e0fb87ab11da 0x1e8a474c4390b11))) (q (q (w 0x165c47487a10a96 0xa0c25e490b88b6 0x13142a583d7141b 0x1f0c1d083df0906) (w 0x116c48587a50f82 0x8e297802311b6 0x1bc24f9c3eb13e5 0x1f0a485c90b11d2)) (q (w 0x242c3e087af13c6 0x41c132852f0046 0x1efa011c0650482 0x242e3d687a313e6) (w 0x1bac4f9c7e50f51 0x1bae485859d04ca 0x11dc534c40d0af9 0xe54375845b07ca)))) (q (q (q (w 0x1bae158890b0b3a 0x242e1d083df1265 0x27ca545c7ad0f46 0x13145064a9591b6) (w 0xf5c182854b0906 0x116c1d083df0ff6 0x28344f187a0941b 0x242e158890a941b)) (q (w 0x242c54cc7e50f3d 0x1bac5458a95141a 0x41c03280230562 0xcdc28b40238482) (w 0x18b41c384270abe 0x17442ff86150c42 0x230c0f640218042 0xeec010804f10fa))) (q (q (w 0xab411a8923110e 0x18bc4da826b0562 0x18e2010c0cd04a2 0x116429580130016) (w 0x1794435859709f2 0x1eb4265854b072a 0x19629787af0f56 0x1efc03a82831219)) (q (w 0xf9422d85e1061e 0x1f0437687c280eb 0x9b203ac52f00ea 0x8c01080cd1236) (w 0x41c132828f08c2 0xabc35e42358482 0x152c23b844104d6 0x3342cb8235072a))))) (q (q (q (q (w 0x9041f2845b0046 0x24342a58a90846b 0x1f043e184cb060e 0x116c1f28075046a) (w 0x8c010852f00ca 0x41c132828f08c2 0x236c37840658482 0x33446b873280eb)) (q (w 0x17844f187c0846b 0xebc03a852f046a 0x165c2a586d2846b 0x1d422d82350d22) (w 0x841d7852f00ca 0xa3c12084610046 0x334528810704ca 0x166c47440218046))) (q (q (w 0x10ec3c283148047 0x21f405d80c50d52 0xc1c07b873b009e 0xf7c3fd83d70606) (w 0x1d0c22d87490742 0xa8c52686a880cb 0x166c38e885900eb 0x9aa11ac0650e82)) (q (w 0x33411a874d054a 0x90401080650e82 0xac41d089328043 0xf7c36480230dc2) (w 0x19601082410dae 0x1b5406685bf0d91 0x1e22010c02100ca 0x111c4c24065888a)))) (q (q (q (w 0xe842188726846b 0x26fc42b87ad1346 0x9061788483098e 0x18ca19bc5310b09) (w 0x109e00980150016 0x16fe009801505a1 0xbde17d82f70696 0x248a2e8c66f04d1)) (q (w 0x5432e4621881a 0x18e2317c0130016 0x19be0058013002a 0x1fea19bc43d066d) (w 0x2464005801305a6 0xc4a348c43707be 0xea42b946d3859e 0xa5627082948dd7))) (q (q (w 0x19ba270c2990e55 0x215c438851f0a62 0x21c2376c48305e2 0x148c24a866f05b2) (w 0x1bd42c584f50a6e 0x111c37687a9117e 0x9ac05d80c50d6e 0x5ac3d58021099e)) (q (w 0x237c16c876e8ddb 0x1ea4135840d0176 0x7dc3b985dd114a 0x7740b584e10dda) (w 0x1e9c3d587af0f5a 0x20c2376c021020e 0x1bc61d083e110f6 0xd0a3c2c2990e61)))))) (q (q (q (q (q (w 0xf1c19dc3af0676 0x133c37887530176 0x841f08785060e 0x1bc60b582af0742) (w 0x17f421483550625 0x115c1ee86250606 0x2204229898107fa 0x3dc3918381114a)) (q (w 0xd560b58733021a 0x1abc1fec40d1149 0x126c16c88e111be 0x99c39987350e5e) (w 0x41c2da83550176 0xabc14c83a1075e 0x1cb437686f102d6 0x18ba1aac2990e62))) (q (q (w 0x117424589c10886 0x20c41ea84bf0ea6 0xf8418384cf1512 0x1dbc3d844298742) (w 0x111c47082d90b6a 0x9ac05d80c50d72 0x1f843db81dd0852 0x10a61d08021020e)) (q (w 0xd5421487e10f65 0x16642c443558dda 0x278419d87350853 0xa6439881dd099a) (w 0x232c2ed45fd855e 0x7742cc84c103ee 0x13342a589010f5e 0x2c0e881f48bb7)))) (q (q (q (w 0x159c525809f0a5a 0x165c12f845d0ada 0x1eda0e8c5990116 0x120c0e886258fc2) (w 0x7742f289e1097a 0x152c48085fd04ca 0x1bb601085db099a 0x1af2378c7eb0df5)) (q (w 0x1bc23b7c44713ea 0x271c2c287b90a5a 0x1bb43e085990ede 0xd5601083550bfa) (w 0x11742c785e91281 0x133c4ff83d50ea6 0x163e1d083e1060e 0x111c45281630d51))) (q (q (w 0x7f411245fd881a 0x4a438e8139052e 0x117420580b30242 0x1b9c29b85231282) (w 0xb640c8821311be 0x157c24a84970472 0xe042fe858b09ea 0x774083858f0e76)) (q (w 0x1d0c1d085b50e8e 0x1b4a059c7450e92 0x1cec2d983810c0a 0xf2c1f0819905b2) (w 0x1aa4223884b04d2 0x2ec06480c5017a 0x195c39b80b304d6 0x1d342da87470e8a))))) (q (q (q (q (w 0x843a487430742 0x17940e840b386aa 0x13342a589e11202 0x7742da80b30e96) (w 0x1d243a1874d0742 0x2ce010826506aa 0x3264e281f70bb9 0x4a61e3831d0795)) (q (w 0x74621984450cdd 0x12f40fb85710252 0x152c05d89e10982 0x23043d68a51099a) (w 0x27dc35b80c90f52 0x2cc158802103ba 0x49402d800a8253 0x12fc3a9845d0916))) (q (q (w 0xc1c2678a8907aa 0x7741d083e10476 0x84e15887e080b7 0x1ed446085b50f61) (w 0xe8405982b10426 0x11c18a431d8252 0x15ec0c8849303ea 0xae437b825b04d2)) (q (w 0xc0c10987750f62 0x16c25e84c10906 0x4a405982b103ba 0xc742a58021099a) (w 0x4a410987b28253 0x10440d641298166 0x15f44fc80bd0332 0xa9413582690af6)))) (q (q (q (w 0x16d43a382b91462 0x1d0c1d0805b0e76 0x1cdc32b87450e92 0x78c05981290e7a) (w 0x27ec2bd40b38042 0x13843a140bd84d2 0x7d40c8826c8253 0xb1a0d6c0cd0042)) (q (w 0x84109c4c90906 0x221c3f3872284b7 0x1d1a12dc29904b6 0x96c39d88930426) (w 0xa8c35442138042 0xa64394425b8e3a 0x6b2152c7410547 0x17a42c3853d04b2))) (q (q (w 0x1843a9854b0b22 0x133c183887313fe 0x84c045802103ba 0x18605982a50252) (w 0x3c31e82991031 0x186030800d000a 0x6b63a082b10f49 0x33446389e51525)) (q (w 0x18603080b3035a 0x18603087850e91 0x18405987e10e81 0x1e82030c06110b2) (w 0x1844dc41ad90b2 0xa6435340618166 0x84e12d80b3855e 0x96e030859b149a))))))) (q (q (q (q (q (q (w 0x1c7215cca930e99 0x99415c83590562 0x130a12dc25b0573 0x1562163c54d0912) (w 0xc7627a8537141e 0x1821aac8590f35 0x217425f43598046 0x163e1f284cf060e)) (q (w 0x1ad4149817510b5 0x9ac05d80c5150a 0x184230881f0e52 0x96c1ac885904b6) (w 0x16743e7808a86b3 0x1ea448088c10f5a 0x1eb22c8c4cf0192 0x1ea42c8854b1182))) (q (q (w 0x133448e45918192 0x17f646087ad0b67 0x3243d4859103ee 0x10ac34840c98f5e) (w 0x31440786c08b23 0x9ac1d083df0176 0xf7c1d0893300c2 0x840ee80610192)) (q (w 0x12f2062c35904b6 0x9aa064c4c30bf2 0x1e8a2fcc10714c2 0x17e413588c1019a) (w 0x200c4ed8a050bf3 0x1816010806106aa 0xc4c08585550595 0x13d425782d9062a)))) (q (q (q (w 0x9ac134857b0322 0x12be01084c914de 0xc0c25788590f45 0x17e401081dd0bba) (w 0x163c302854b140a 0x774030835508b6 0xd640628a870042 0x166c2cb40c584b6)) (q (w 0x23ec242886c86ab 0xf2421b842b01e6 0xbc44e984d50e4e 0x1fec1eb83050206) (w 0x9940d683df0742 0x116c12d8021020e 0x3ce06280610f56 0x1ee412d88c10f7d))) (q (q (w 0x18401187c101e6 0x10ac3fe40f3818a 0x135c1ca88cb08ee 0x2a2418280f30b3a) (w 0x841ef83a10ff6 0x31403087ab08b6 0x8612d80c5035a 0x2532030c8450d0d)) (q (w 0x1ef43be80c58346 0xa2c47740f38f4a 0x96e128895a835b 0x22a079c0f30dc1) (w 0x57c2d5435980be 0x7406189a6890b 0xc4200ec26b04d2 0x77c25f44af8562))))) (q (q (q (q (w 0x27644b3860a89ab 0x7dc18d84f88b57 0x13e64768525137e 0x17e62b280a50acd) (w 0x181612e81710fd9 0x1712348c7c711f9 0x4264c480af0212 0x22c1ca817708fd)) (q (w 0xc141eb83a10fa2 0x4041f3845b07b6 0x17c52988488da7 0x1bb6223899080bf) (w 0x1f2a378c28b0f99 0x148c31747279196 0x2994361476f8dee 0x5431447858d42))) (q (q (w 0x126a3c4c00b0026 0x19323e5c3b904ce 0x104c2d547d18026 0x70441d47e78afa) (w 0x20d4052839c8fd7 0x26fc49785650ace 0x165a052c483098a 0x13344ea456788ba)) (q (w 0x1ff610682288fdb 0x1a52407c2fb10cd 0x171241dc021151e 0x26241ba8845803a) (w 0x1a141bac299015e 0x8431f86890d1e 0x2bc4c488449093 0xe0c34288458532)))) (q (q (q (w 0x23b449783030d1a 0x212434e854b098a 0x1a3c34b883b0d26 0x8434a863f0d12) (w 0x166c41243838906 0x1a1c15680610d02 0x251c4f1869c9077 0x1a5434383831076)) (q (w 0x218434248498042 0x212e48f80210d0e 0x2126010884903c6 0x1ebc35b82350de9) (w 0x8d615882af055a 0xbc437689110d6d 0x66c2238a8c8ddb 0x1bb445a82690d6e))) (q (q (w 0x1eba376c2510f4e 0x8d442486ed1402 0x9044e287ae8ddb 0x1e6c11a86ed11b6) (w 0x166429280a4846b 0x2964a387a30a96 0x251c05e84c50f45 0x294120c7a50906)) (q (w 0x29611a8a8f0546 0x2943a18a8f0e81 0x1eb42cc84f8814b 0xc443d74235928e) (w 0x1d0c3d38129046a 0x20942f488f8846b 0x131c49f8753074e 0x13e6080830710c6)))))) (q (q (q (q (w 0x46439181591149 0x2ec13381ef008e 0x944546840d076e 0x1cca376c299055a) (w 0x179c42bc5870b32 0x12444bd84f90dda 0xa6415682b10202 0x212405282350572)) (q (w 0x1bb651d898489f3 0xdbc25686fd05b2 0x9a43f781910bce 0x15d42418491128e) (w 0x22c3c6800a90b3 0xe9c02181df05aa 0x8ec26388730ea6 0x1f0a3c6c30710c6))) (q (q (w 0xc440c885e706de 0x251c24882690fde 0x2f2433c85910bb 0x1edc4a387b5098a) (w 0x120c27c885910ce 0x103447a40bd814a 0x14cc01b855e89f3 0x11c48a485989ea)) (q (w 0x564229811907b6 0xedc45284690176 0xe0442c858b081a 0xae408cc1010fae) (w 0x219e424878d0e76 0x21243c681190e75 0x29411a80bd0e8a 0x464188874c8233)))) (q (q (q (w 0x8d405e874510ce 0x138413440a5814a 0x2f605287a90346 0x2124059884d0549) (w 0x213454c40b3817a 0xf1c206846a8233 0x1e361d083d708a6 0x9a43c681a30f3d)) (q (w 0x17440b2826b0176 0x46608081e30232 0x1174221864b0c5d 0x68c1d083d704e2) (w 0x40408c87b10f3a 0x2f405288490166 0x2ac14a872e8167 0x19b43ae80d50fd2))) (q (q (w 0x654208841d0f16 0x15ec2be81a30342 0x9ac54b82690fde 0x46609789470042) (w 0x4642e888dd152d 0x1f943d8411983c6 0x29405982b90232 0x56416089028167)) (w 0x1f2c05d83b108d6 0x114c39781a3136a 0x46614c8101121a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522243524337041449),(1,1338767792904755849467804898082820),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(14,118780098020900411351048198),(16,434201),(17,16980386005),(27,94565583691817),(30,39035750039568),(36,8117522247922920652841),(40,9740061028098951421956),(41,9740205143287027277828),(42,9740205152083120300036),(43,6789181034780523896965),(45,1040449725718405289),(47,557133771993823531181525139509),(48,1134990673075150872),(50,972894631258988677),(51,571997516532545009258778001554),(52,8117522247922920652924),(54,6815199145690284607920472865316880),(58,77380587521182668838887477),(60,2398292924906759987221),(61,68725181472797),(63,508942495040905241),(67,14942214005766452543494),(69,1179782),(71,40136872591377),(72,140753663516894),(80,11879587974),(82,8523427209528278949929),(87,35738154917919),(89,69823731196913560081309737),(90,117658147291287),(94,69823731196985028337115177),(96,32988905840659),(98,454910296507981865),(100,8781690634858845773990),(106,1703885825068828578298268649308164),(121,76170739305892333002653749),(125,23575750718060684598444038),(127,1013428677843820691),(130,72544109294884852493238436),(132,118477608307076122898931718),(140,2576046443842435970681708520051124894727315497),(145,53332488216599),(146,89070240841860),(148,14361796661),(153,46733338091549),(161,720662261975367820),(167,8117346603139205333137),(168,1085494519158710445),(183,140753663516767),(190,61026049794084),(191,35738154803241),(193,584378428746742609997659922589),(201,1062975419295498403),(203,1393944954803470532306562123364968728857985028),(206,1085494518957662409),(210,815240603533221972),(213,1139539363417579677),(214,127004935659670),(215,1062976521022021796),(218,8523427179288354660498),(220,1058471818326024355),(223,127008962560169),(227,954846687443263509),(232,1053963823202607261),(235,161631296610338),(240,126455112851618),(249,702630265642000443),(251,14362935495),(252,8560230603689764896913),(253,70125113957525223174865041),(256,15168397459),(257,4169256927622238281753),(264,99516809453715),(265,10469482549),(268,15168397527),(270,12147916837),(282,69823915700454563793772585),(285,1040450275608436883),(288,5111739217637195763284590675271721),(291,55617266198335830102474780),(293,144294678971646624732516993322805295824902),(301,4169459609948582846505),(304,1507463),(336,815240603533221912),(337,954809304853487669),(338,116553870188597),(348,16911933493),(351,9445746396616157896864),(355,129208120033446),(358,81922005672021),(359,2670663),(360,887298196832829572),(361,109412279795844),(362,950348591616016516),(363,1022406185653944452),(366,68727060529197),(367,50583239335955),(370,11953868503918762827780),(371,68726255099945),(372,11953940565911115702281),(374,1062976521022054601),(378,8560320698774203957381),(379,1053968221517553861),(382,1026937276964864197),(383,954875284611965060),(384,1026932878649892996),(386,15436677319),(388,108307264643142),(389,15436792007),(390,89070240825423),(392,68725986992188),(398,9335119972070222340206),(407,66498963782553784078803090),(408,8264956587270854148140),(411,1153060608197533901),(412,13466600604851732316226),(413,1053963823134769180),(416,563012082002927676),(417,9298212976966775767068),(418,986377388634980484),(419,1058434982672908420),(421,128657491853447),(424,53332622811168),(426,139104194666718),(428,110511187370118),(430,9445818464106203160752),(439,1085497268072390820),(442,18777313044666874084057513756182519814),(443,62126769479725),(444,68726725025837),(445,4612194960922160373785),(449,69823915700420477591134249),(451,12396644407632368042000),(452,12396716465226405969936),(453,12396716473473078755344),(462,1008921229187940496),(463,1080978823225868432),(469,999919524672323716),(470,981902380739747986),(474,563012082606809147),(477,5704884244),(488,1013428677844312262),(510,995357646566006816),(511,9445818464105129156753),(515,563012082607071317),(522,68725584134173),(530,563012080996155421),(531,128658297274572),(532,16980517084),(555,192420910940190),(559,123160269373654),(578,1081692321194664025585514397167448384488914948),(583,1053968771944571045),(590,563012082606833700),(594,76473007690320084378886292),(597,8560329707622390669481),(599,563003285440045109),(618,1044962122311188643),(620,584378126958095135251296002188),(624,117652106747957),(626,18777576772942706645991899194510786566),(629,382823562593116179),(636,14832672853),(638,58830650449961),(639,68726657876013),(641,973055026759360682935169073188),(643,4169401045560368406553),(649,99516943638678),(663,141302344679536),(668,633901773084911534334780522696),(669,1135039063399366828),(671,1139541012214743084),(674,201218077835310),(675,1085496718316462281),(679,131957436268774),(689,4645119985822288373725173142495290),(691,140753462059223),(711,69823768117495332404011174),(712,8634089658472852021461),(721,9777071615334374490116),(722,2877899262524307783696),(723,14499438098204019703812),(724,14647012050793696116740),(725,980486294215253666241117175868),(726,14794586003383372529668),(727,32040039506528530462162974),(728,564567156804165031984178462917),(729,1085494517078237350),(730,15504023762),(733,3252489),(734,3350793),(735,8634058123378244501636),(736,98964435640381),(737,14351918195407746891782),(738,14462598659850004201478),(739,3187055),(740,14794640053176776130566),(741,3219733),(742,1053962173800874068),(743,990910679573217413),(746,508960090515742797),(747,53330676514847),(748,59380406591561),(749,1085494518151979132),(750,1040457421292904614),(751,4169292959168036372505),(752,140754468872421),(753,4169401049959085973529),(754,130857454854307),(755,8744788083430233243692),(756,17181941965),(757,963869837402333336),(758,3350823),(761,454910295165706265),(762,26391030816776),(763,2147688455),(764,9445818464107210014865),(766,571992982986866922458104766524),(767,3252549),(768,99515735253060),(770,8892235962171398496401),(771,140754468692181),(772,14499618272979467206722),(773,14610298737421724516418),(774,35738087694377),(775,3318097),(776,508967237810782253),(780,774708206148550700),(781,1085498367583789219),(782,584377824689863854081204355237),(783,756693807639068712),(784,121501739556889),(785,222108798763054),(786,9298167887640228495385),(788,1026909785281298532),(791,1053965472738410592),(792,729668911339962396),(793,126454710026372),(794,53330676506653),(796,117658617004164),(797,1053962173263806516),(798,89070240825408),(802,954852191243370580),(805,15772475602),(806,729666712316706840),(810,6789163018732611969033),(813,1134996176338190460),(814,1008895386771816544),(815,7859015605118302519324),(816,990910679707459780),(817,119687825596956837415600194),(823,128657491935436),(837,8855464068462991482920),(840,633893310382795280397169205382),(854,1067470223769706644),(857,69219342056131922356371597),(870,15772459218),(873,77380550650301040578207878),(884,17614096571487847502423012084151386128),(885,15168364691),(886,1139536611416645700),(887,386269332112014665571836854288),(888,11342651536),(899,129758144553130),(902,16980475997),(912,1053966022694354972),(915,8892371076208338731142),(924,170159960631519699615196763131395841441798),(927,77380587593335931865243849),(935,415961757322706005379592093700),(936,1026852604434784293),(937,129208187412678),(939,94568469504061),(941,70126147164364328548991108),(943,1026919674979622949),(945,1053962173263609884),(947,128657491853370),(949,130299711848496),(950,1139541012483276864),(951,76473302856242410617045036),(956,1031440876390187092),(957,756640475620220968),(960,8412616057123810746409),(962,626469296887594293143093444636),(964,1053967671761666148),(968,138553900638261),(970,1153060608667295901),(972,123705863938182),(994,62126769537069),(995,123705863905414),(996,55531511914569),(997,454910296172503093),(998,1507472),(999,77380144857964064948953233),(1000,70730204146695338711875608),(1001,1153060608667295957),(1002,2150158270771006118228631549427716),(1003,139103589761088),(1004,120410953269398),(1005,1026915284316102803),(1006,633898146602641110428921700497),(1007,77380144799411771899379857),(1008,53330676514841),(1009,1062978166732464268),(1011,119688268336820208055894076),(1013,9335097462319832473769),(1014,77380144857966264374894761),(1015,32988905971753),(1016,8707655931444088512657),(1017,117110136406173),(1018,193140408490553001469529890820),(1019,132503030833286),(1020,68725181480989),(1021,999917878962200774),(1022,8707917141872347463820),(1023,139104060350621),(1024,292766964349378585),(1025,1071983720276500646),(1026,15168348307),(1027,436900846606229533),(1028,117110337872019),(1029,118211795796121),(1030,140754468642973),(1031,8449581680390569140357),(1032,963871486669775000),(1033,2150158270771006118235229424582662),(1034,1157508675440214040),(1035,26391030841349),(1036,89070240825402),(1037,959351393092796563),(1038,567045152502920110435027959940),(1039,14228258900),(1040,8412530542063915925548),(1041,64382716314343088936083592),(1042,140754468774061),(1043,101167217713299),(1044,140754468872365),(1045,101167217844387),(1046,101166412488854),(1047,8560320698775009566884),(1048,8523368657784919367830),(1049,8560329674634894188680),(1050,140754468577477),(1051,101167217877155),(1052,139104396026076),(1053,8449622179242110787608),(1054,9335097462319832539309),(1055,99517413482644),(1056,1062977070912282820),(1057,1135001668459929653),(1058,1724197954906194871470882071642118),(1059,94562362564661),(1060,127003793989673),(1061,1026913084218187800),(1062,9335025397028340605081),(1063,9298167914030587977789),(1064,1134975280180863021),(1065,1062977070777532579),(1066,8523395679382683590806),(1067,139104059523130),(1068,9335119980310385262633),(1069,990879889489035291),(1070,5111739217632953016651237105770537),(1071,97314363261036),(1072,35738087759908),(1073,1040449725517078681),(1074,1085495069049110697),(1076,10805059644),(1079,1040457422299799716),(1080,1139531116543770772),(1081,1040457422434017446),(1082,118209849376921),(1083,71939646596774211337511113),(1084,70730351774720264464679044),(1085,83015275585556),(1086,328785314464317460),(1087,292766963879583761),(1088,508960090515644448),(1089,1153060607593390253),(1090,11342651456),(1092,8707903660214080315556),(1093,8117549265122437005458),(1094,328785314934104084),(1095,567044848352607458511412502548),(1096,3579051196402905620505),(1098,3726679198787327729689),(1099,436884899660742676),(1100,91812442480676),(1101,486444290798067748),(1102,1022435877098930329),(1103,35738154672153),(1104,35738087563289),(1105,118209849376915),(1106,508960090381426720),(1107,68725986779165),(1108,1031448573240443021),(1109,125906229502100),(1110,12148088996),(1111,15905628196),(1112,53332018438164),(1113,12148121769),(1114,436884902009765917),(1115,2271830445472209030955562512285702),(1116,117110337872029),(1117,13221273636),(1118,292766964148150304),(1119,508942496047669280),(1120,68727060865084),(1122,68723839205421),(1124,382835107532316680),(1125,132503030800518),(1126,68726725025851),(1127,6678500568138974904378),(1128,8301994210404001357972),(1129,1139532766214004890),(1130,990910129817329812),(1132,16980344941),(1133,125908444315760),(1134,68725986787357),(1135,67707963425188350933532820),(1136,626465367583514641421160349844),(1137,15503868067),(1138,1085494518957547718),(1139,8892235968219517862033),(1140,140754468741333),(1141,1179706),(1142,132506655170758),(1143,127005942423702),(1144,75319298277412),(1145,508966138030923824),(1147,720662261975318555),(1148,1053962173263740972),(1151,328785315336847385),(1152,130857454854279),(1153,534838459649448171789720297508),(1154,6789122479188067115144),(1155,8560262142083443769353),(1156,9445818462456063066285),(1158,8523395679932774949014),(1159,71334777610872354512281755),(1160,436884901540003869),(1161,68725181423645),(1163,121504424001589),(1165,8855464075062946955301),(1168,10268180520),(1170,8670987623278172209315),(1171,1139541012483776675),(1172,563003285439995957),(1173,1031417784297619619),(1174,1139541005369638956),(1176,9445746396616225120416),(1178,122607426084998),(1179,8117549276667510497420),(1180,579424855127228824541048578196),(1181,15905824828),(1182,101167217746067),(1184,128657491853376),(1185,9335119983066211024940),(1186,328789163828871193),(1187,62126769537065),(1188,1153060609002799277),(1189,14094213283),(1190,55531042054180),(1191,109406776270916),(1192,70126220964796988389924912),(1193,9445746397716004733009),(1194,123314344747336099095494722),(1195,4169419077551936348201),(1196,53332018438169),(1198,101167217877125),(1199,1008892082800304153),(1200,963871486468358293),(1201,59380406263849),(1202,2271892346101135253292025345753104),(1204,139103993372892),(1205,53332421550100),(1206,62129185333289),(1207,831929559901816484800003047440),(1208,1053962173263708200),(1209,436884902009708561),(1210,828761848849531013),(1211,11073847397),(1212,99515735310437),(1213,1008859097451700277),(1214,68725987041340),(1215,52232909922324),(1216,427877700808679444),(1217,35736879570961),(1218,139103590645933),(1219,141304223629376),(1220,35738154819625),(1221,35738154688537),(1222,62126769381408),(1223,508960088569225241),(1225,118780098020886115820675078),(1226,53330676416537),(1227,184665178586120197),(1228,6510207008),(1229,33551602555355647738773510),(1230,90712930852902),(1231,58827831795738),(1232,8264956585624875040796),(1234,68727060865092),(1236,7583948848),(1237,141304223629408),(1238,436899747496984607),(1239,815240603533221946),(1240,831929559901807477600748306448),(1241,59380406231075),(1242,55528894308372),(1243,436884902009765913),(1245,1139541012483776624),(1246,1080992568060772464),(1247,1139543212379906244),(1249,77380144799411771899748512),(1250,8523427203479958954044),(1251,1153060609002873052),(1252,1135035763589218428),(1253,8302007727800892956829),(1254,4612122919273994133529),(1255,495471731542720846064767895310596456087587),(1256,55531042054164),(1259,508942496047636512),(1260,68727060914236),(1262,1139539363417530426),(1263,125906430894253),(1265,132506655138007),(1267,486444289657053225),(1268,1153060608667246805),(1269,982954919004746136508650536964),(1270,118208842743961),(1271,127004935659578),(1272,55529229951005),(1273,1026938366811611177),(1276,68726658211900),(1278,125906430894243),(1280,563012080190791721),(1281,8560118005452542083217),(1283,127005942374550),(1284,139104395894941),(1285,544758907139085341769740632196),(1288,17181941853),(1289,563009332753956893),(1290,6678451024144154902592),(1291,68916741670855888258367620),(1292,9335106465120504160320),(1293,999917328870719655),(1294,7785341243557791547526),(1295,8302034752697191866522),(1296,954875284611965077),(1297,122060220711059),(1298,1058471270181019780),(1299,1071984270166532259),(1300,9297974259800998035580),(1301,140754468823269),(1302,1153060608600146093),(1303,1080978822957408400),(1304,55530236583941),(1305,9445764406610513002540),(1306,941344691298836612),(1307,828761848581095557),(1308,828761848581136517),(1310,9445746396616157560985),(1311,119988322805682997972582406),(1312,68723839246372),(1313,563005483121025065),(1314,563005485268705340),(1315,563005484463366189),(1316,1031441424804323485),(1317,9445818464106941358256),(1318,140754468741277),(1319,959366238043398301),(1322,8855247895676850700337),(1323,1035953270700711973),(1324,15168364757),(1325,563012082606809141),(1326,14832083052),(1327,1085495069049110694),(1329,15436292247),(1331,12147957908),(1332,14832083004),(1333,16980517100),(1334,52292351227987830456402068),(1336,720662262378037341),(1337,3578961117263801163801),(1338,959367887847792773),(1339,101166211080339),(1340,99516809420948),(1341,68727060865116),(1342,828761848245592197),(1343,8449568168490229342342),(1344,633901773416916892264778932308),(1345,12147990681),(1346,9335047913369357680668),(1348,118761685926023),(1350,626466878999043531105802518572),(1351,127008962699477),(1356,8412670106916073414697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369356,get4 s2369356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc0d1894d0e45 0xa6439682990232 0x426084872e8233 0x1e2c336875d0b4e) (w 0x30c13481a3032a 0x212408c826b01a2 0x2ce05980bd014a 0x2f63a1884d0425)) (q (w 0x11a40ac85551205 0x1f2c24b83b108d6 0x23943a589b50176 0xc1c486889d08a6) (w 0x68c42487430202 0x2cc3a280a50e8e 0x1cec16d87ca8233 0x212405e87410232))) (q (q (w 0x2f605280b30e8e 0x39c06c88e305a5 0x3661d0880b0792 0x1d1c0d180bd04d1) (w 0x9a205ec0a50166 0x1d1c0d180bd0572 0x1622052c0a50166 0x166c14c82af0e42)) (q (w 0x1cac22d85970a9a 0x1bd2059c59b0532 0x166c134819b104a 0x2ce05280b313e6) (w 0x28f421e800b10f1 0xf6c1d380450f8e 0x2f622d859b07ae 0x116c2cb854d0202)))) (q (q (q (w 0x294424859b0166 0xbec40286388167 0xb1c29081df095a 0x14d425641198906) (w 0x15ca138c2f70cde 0x46413882958746 0x6440cd86f50906 0xac44e281f71482)) (q (w 0x6ba08cc2b113e6 0x16a43f342719276 0x9c446d826b0186 0x29040c881a1032a) (w 0xac43aa87830cca 0xac44f981190f36 0x28043d141198f5e 0x211439941958f4a))) (q (q (w 0x251c3c987650cea 0x278c045808d032a 0x40454783db008a 0x29415c811908b6) (w 0x246a0cac8490166 0x9944f18269128e 0xae40ca811903c6 0x1d2059c0a50166)) (q (w 0x1d638e82b90b36 0x116c1aa854d0179 0x2ec04c8144817b 0x244c13584790d52) (w 0x1d405e874d122e 0x1d043e3808b025a 0xf6c1d083a7008a 0x116c07f810107ae))))) (q (q (q (q (w 0x212405280b30e86 0x14fc3ff86b680eb 0x9a4128819b116a 0x8d43cd83ef11b6) (w 0x4a401086950922 0x27cc03a87430f4e 0x251c46d40a58252 0x8d43cd83ef0167)) (q (w 0xac4010869500ea 0x27cc3a180a50f5e 0x1d0c05287af0562 0x31405987a8814b) (w 0xfc43cd877309c2 0x1d0c34a80a507da 0x1a12052c0750042 0x266a059c2990042))) (q (q (w 0x229426e817d02be 0x1c8c4ee825b009a 0x7bc206803b0426 0x94454689a903d2) (w 0x215a01dc299055a 0x99c1db404d925a 0x944546803b081a 0x1244151897b009a)) (q (w 0xfa41f18299055a 0xee05280750166 0x1e04152894d0e5d 0xfa401d83e30532) (w 0x1d4405280750166 0xee15c803b0532 0x12b41fc83c11309 0x6443408533035e)))) (q (q (q (w 0x1d401082690fde 0x1bf2026c4830076 0xdbc16c87a30dda 0x6444a385e7095a) (w 0x1341f182690fde 0x15d401d80a500ea 0x212a026c4830922 0x422059c1e30042)) (q (w 0x19b43ae879f003a 0xf8c13481a30f16 0xec05280750166 0x3143ba404d809a) (w 0x1ec41f183e90f3a 0x90207fc0210d2e 0xe0c05283e310ba 0x42603a803b009a))) (q (q (w 0xb3c189808f0715 0xd5c20983b10b56 0x15f451f86030c2a 0x30c134801d0af6) (w 0x19a43db877504d6 0x90408487870eb2 0x1d41c183e307d2 0x426026803b014a)) (q (w 0xfa407983111531 0x42407f80b307c6 0x1d40f1803b009a 0x88447b403b814a) (w 0x62438e8209052e 0x11244a0870703fa 0x56435484ad086a 0x229405d813105b2)))))) (q (q (q (q (q (w 0x162c20683b70766 0x120c3eb838110b2 0xb3c18484ac809b 0x1b9c30183810a66) (w 0x1fbc00e87d70322 0x1cdc241804d04d2 0xf8c3a087450cae 0x8434383e90e76)) (q (w 0x7601d80a500ea 0x1d0400e80c50e8d 0x1a1c1f4873b07c6 0xec05280750042) (w 0x1d34494871c803b 0x1d141f18741003a 0x1d4010803b0d0e 0xa644a3401d814a))) (q (q (w 0x1a1c4f1869d0d0a 0x1d4052801d07ce 0x543e8401d8042 0x2ac242403b8016) (w 0xb0c16282691462 0x1a64026c26b0526 0xe8402d85b50d1a 0x1a5431f86890d1e)) (q (w 0xa6400e867f0d2e 0x9a202dc0210d0a 0x30c16182c5090a 0x1d614c826b01a2) (w 0x1a3c342805b0d26 0x8434b863f0d12 0x6b202dc0210d0e 0x1fac08281b501fa)))) (q (q (q (w 0x77414584830992 0x20cc0c88860814b 0x1dca059c063099e 0x2943d480b3009a) (w 0x1b5c2ed872b0532 0x19943c187550f4e 0x16c2ba801d0e86 0x29603a86d4809b)) (q (w 0x191c36586d1151e 0xff429c40c5803a 0x1a84367859302ca 0xe84426886307ae) (w 0x40403a86d507c6 0x31432386cb0da2 0x25c2062c01d0d8e 0xe8406c88350c96))) (q (q (w 0x16642b380a507c6 0x1b1c06286df0a96 0x1b4436586470db2 0x13402d801d0d92) (w 0x16c0268101035a 0x17742fe87a8809b 0xac439580b303ee 0x1ebc01086950e86)) (q (w 0x7436b81dd009a 0x2ac0c080d4814b 0xa4431a82691462 0x1b6c367826b0526) (w 0x1b541d08a8f10c6 0x19fc15886c7095e 0x7432386cb0042 0x7437086d90d92))))) (q (q (q (q (w 0x16a026c0a5009a 0x1340ee80a513da 0x21840c0874e809b 0xb0c12180af0522) (w 0x23413580d10186 0x22c36482b90d8e 0x278c36a86df017a 0xf6c1eb80450742)) (q (w 0x1b5c080845b07ce 0x13400e80210cfe 0x19bc2a0831c80b7 0x14e42b883a30192) (w 0xb1c1f684390fa6 0x27bc05981f70bba 0x7743a180210d2a 0x296026859b00b6))) (q (q (w 0x5cc220885b0525 0x9ac05d80cf0d6e 0x27bc27080a50f36 0x1d0c0108695009a) (w 0x23043d740a580b6 0x7dc2ee87a9014a 0x16c0ee89ef0166 0x1d0c27080210d2a)) (q (w 0x16743e787cc814b 0x2be145854b099a 0x1a5405780a50f59 0x29602d804d0042) (w 0x166c19b82190075 0x774401854d0906 0x16ac2dd8050815f 0xec42098315011e)))) (q (q (q (w 0x1a4c13580d10afa 0xc0c057869f151e 0x1a3c00e883b0bba 0x116c2c7868d0d12) (w 0x16c0ee804d014a 0x564538401d8042 0xb141d9867d0242 0x9ac05d81c70526)) (q (w 0x1a4c16d86850532 0x116c2c7868d0046 0x16c0ee804d014a 0x18446040518042) (w 0x7434c80510d3e 0x8434e80210d0e 0x27b402680a513c6 0x7602d81dd014a))) (q (q (w 0xc14178881d0ae5 0xe84405880f1512 0x8434d87ab07c6 0xdd4398404d803a) (w 0x1b743c787610ce2 0x213435e4051803a 0x1ee452d89110f82 0x1443d083e3009a)) (q (w 0x8434d87ab04a2 0x1782028c01d0dba 0x1e44188405b8b32 0x1343d0805b0f82) (w 0x743a480510f7e 0x295c4308730809b 0x1d2413286dd009a 0x20b4319404d803a))))))) (q (q (q (q (q (q (w 0x18c411811d01ce 0x4041f1880b060a 0x19c403a40518516 0x1cc43a4878f0ec2) (w 0x1a6c02680510f42 0x13600e87ab0042 0x1142cd86910115 0x116c08083e707b6)) (q (w 0x1af402f808a80a3 0xe843d087911226 0xc1402887c107ae 0x40422d83db008a) (w 0x8434d87ab07ce 0x7600e804d0f66 0x8606f80f10249 0x9601280330649))) (q (q (w 0x1f32026c48b09a9 0x191202dc11502e2 0x7240db8a6701ae 0xcc1b7405f84e6) (w 0x1864df852505fe 0x1c6a03ac77b0d89 0x1b8a047c5c10572 0x29642387010536)) (q (w 0x2be36282b10dc1 0x210c38d82b50dc5 0x5400982d68167 0x192c2b9834b0016) (w 0x2f62188443077a 0x1822062c36100c1 0x3462358351081e 0x49206aca3f04d1)))) (q (q (q (w 0x237206cc0d701ca 0x72432e40e7856e 0x35c072863c81e7 0x416109870081ff) (w 0x22d201fc03f06b1 0x4561598109848a 0x1ed428d84350c5d 0x4662c385890bd2)) (q (w 0x45a090c1e10a25 0x18e2094c05d02e2 0x1912098c1b30386 0x18f20a2c1b30386) (w 0x19720cac1b30386 0x1a920d0c1b30386 0x22a0e3c29d0532 0x6c60d881f104b2))) (q (q (w 0x1f320f0c2b31179 0x46e08e811b0136 0xa74082411d8202 0x30606080d4820b) (w 0x20ca06ac4311431 0x6d60ee84c9036a 0x7f650b80330791 0x8860e681bb0c3d)) (q (w 0x25c211ac70d08d5 0x91446242418a36 0xb6016830084cf 0x9ae12282b30585) (w 0x9c626384831079 0x145206cc0d904e9 0x73431942918672 0x72413c42938376))))) (q (q (q (q (w 0xac60e486328547 0x1732029c81700a5 0x3944ba42b98a36 0x20dc15882728613) (w 0xa461a982908563 0xc7637f829f0dc9 0x1fba079c0f304f1 0xacc16242ad855a)) (q (w 0xee21a8c1650673 0x51453e40c38186 0xa3441588270c8a 0xe0e2d8866086b3) (w 0x9da1e0c8270cb9 0x68413d43ef81ae 0x21bc53f83c887fb 0x1954164440f85e2))) (q (q (w 0x3e42d144118226 0x14dc2c5441d80aa 0xea242c44908f3 0x11ba257c449086a) (w 0x26fa1bfc41706fe 0x92a062c9c7018a 0x10d44a0424b89fe 0x14c42c544d58892)) (q (w 0x13fe29b894089c3 0x14560d981c30c99 0x5a292c28704e9 0x7c229cc0db01d6) (w 0x6cc00b453f9196 0x268413a458f8386 0x13822d1c2871056 0x3ac32d44e18892)))) (q (q (q (w 0xea408183d68b57 0x174606589968b63 0x1b8201cc03901f5 0x16ac36040fb850e) (w 0x249c103822a8b57 0x6ae0a084350356 0x187a2edc1bb10a5 0x177636181c9036e)) (q (w 0x6f40d981c30c31 0x71411045dd8bba 0x1a840e186308443 0x179e209857c8bc3) (w 0x196a2fec2b70ff1 0x28e4092461f8366 0x934308463f8916 0x195641385dc8c23))) (q (q (w 0x135c46581fb0115 0x1b0406d85aa83f7 0x19b607586388b57 0x19c6291842d0ec5) (w 0x161a348c43d1105 0x1d5c34885890ce2 0x1bb62fe86be8ce3 0x1c36210850d0af1)) (q (w 0x9560b382550591 0x1ba64c0897f0dd1 0x233a3a7c0410115 0x1d4641b8273104e) (w 0x15642ae8353070d 0x1a0c4598680870f 0xb61b2802c8ebb 0x261219bc59b066d)))))) (q (q (q (q (q (w 0x13242554365886a 0x1d861468a388957 0x1e12082c12f0209 0x3c0d8477b86ce) (w 0x1e0614482728363 0x2002024c1e30091 0xdb41484785855e 0x14fe130853e8523)) (q (w 0x92a068c99901a1 0xa3431f424b856a 0x8f611e824a8c7f 0x92e144865504e5) (w 0x1d5c08282890ea1 0x243232ac12f053a 0x1c4438b87090202 0x84e10986a48ea3))) (q (q (w 0x1e2e00580150249 0x23ba3c6c03104f1 0x2b401c478f850e 0x17b431b40ad82a6) (w 0x187e0e1861e8bdb 0xb4231bc52d0f29 0x143c2bd47918066 0xc523e3c2b50f2b)) (q (w 0x37c00b43158926 0x173c50547cb81e2 0x1f3e51486fe8b9f 0x19723e8c36d08d9) (w 0xe2a3e9c0f101be 0x1e121c5c5c30c26 0x93436f4785849a 0x1f9600e870e8faf)))) (q (q (q (w 0x1f9e2b8848b0b9d 0x1fa600b81b70df9 0x1fae00680050c99 0x1c6a209c4130765) (w 0xc1c38842af855e 0x18dc37147ef8e2e 0x12a231bc59f0d4a 0xad4428461d8c3a)) (q (w 0xaba18ec31d0fff 0x18dc38c42af856e 0x20062cf89488c6f 0x2016025824f03dd) (w 0x1252407c7f70451 0x65e209849b032e 0x1d8a0fdc28703f5 0x110440048178a36))) (q (q (w 0x2076143827a9003 0x208e35e89e30d6d 0x16021a0c4210681 0x27e440984210a1a) (w 0x14442c048358bce 0x199440944218842 0x73413c45118eaa 0x3ac092466581d6)) (q (w 0xa8e07582a28eab 0x158e28085630e5d 0x144241dc15913ad 0xa7c2be45118f06) (w 0x121445e86fc907b 0x6444a248438dbe 0x1fd400d83b8908b 0x25ac08984571102))))) (q (q (q (q (w 0x1b62423c5c90c4e 0x5ec0a1484993ae 0x21360cf81e89097 0x20fa3c5c0130f15) (w 0x1bf41a387e90356 0x2e4278890e8fd3 0x1fa406d83a90ae6 0x1bf44dd82a30b16)) (q (w 0x162a05cc239048a 0x40c4dd82a30fd2 0xb2c12280b90dfa 0x2e642186df0f16) (w 0x1e2a3f4c59b1499 0x1e2e242834b8696 0x17a42c384e70695 0x102620485729087))) (q (q (w 0x25ba428c37d0abd 0x11ba1ddc4570776 0x16644a44385870a 0x10842f3823c88af) (w 0xd042f38738847b 0xd2c21f89c28683 0x1362210c5970a92 0x11f423f836907ca)) (q (w 0x287a1b4c3910ade 0x262c1a0447f874e 0x1cc49b44d98586 0x24f43364073887e) (w 0x15be14385250bd6 0x1b5c2f3ca690091 0x116c33387990ade 0x19b621784208bd7)))) (q (q (q (w 0x1ce604587990fbe 0x98613082870c91 0x3c1d588690841 0x17ac39c800d000a) (w 0x1b5a1d5c3af020e 0x10862b787ad128e 0xa1c292882b0a71 0xcf403945398dbe)) (q (w 0x9f40c7875480e7 0xea42ee827304f2 0x15be27784ed0ae6 0x177417e80eb0069) (w 0x120c16b8099013e 0x238c15f847d024e 0xe9c217847f0432 0x1cc2b7834b0a9e))) (q (q (w 0x116c2cb808b0f32 0xafe29c87c504c2 0x251c33b87990bcd 0xeac21082bf05fb) (w 0x136215fc3af020e 0xeae32386cb0da2 0xa1c49e85dd04e5 0xbf429c87c50756)) (q (w 0xebc08382bf0b3a 0x2424008820c857f 0xa403b809901ea 0x22ac1b48227045a) (w 0x1aec29481510396 0x22cc350823f106a 0xd0435186bf0b3a 0x56c0b38239047a)))))))) (q (q (q (q (q (q (q (w 0x116c16282c302b2 0x1adc35586430d62 0xa61d78107057e 0x22a03bc5a30db1) (w 0x8f6116820d80e2 0x20d43d883310a52 0x56c11c823f0dee 0xb14161887f04ce)) (q (w 0x1ae433487870eb2 0x1dc4a387b50cd6 0x9ca014c7e10052 0x3ec370893d0c3e) (w 0x1e64336804881f7 0x19ec4a387c30a5e 0xebc083862508b6 0x10bc48489c8857f))) (q (q (w 0x3ec15f87ae85fb 0x1592014c0290d82 0x1c5a07dc52709a2 0x278c38842bf803a) (w 0x1c621a0c2bf003a 0x1c2c327870509b2 0xd060148341003a 0x1f841b4c01d0e25)) (q (w 0x1c6a1a0c0290682 0xa41a083ab803a 0x166c52688228053 0x93435143418052) (w 0x251c16186a11166 0x166c52683410d7e 0x141c3bd43418052 0x23642ec44218db2)))) (q (q (q (w 0x11fe0b588a5081a 0x1366317851b0f69 0x19dc0f1816b0171 0xd2c28d853909b2) (w 0x165c22f85870bd2 0x2e62c484351086 0x10841438a1d04e5 0xea405c894704c2)) (q (w 0x13a42cb857308be 0x17a421a834b1086 0x2e601485890b0e 0x1da210c7e11355) (w 0x2e421089470fc2 0xb1205cc3410052 0x2e61a080b912be 0x15043cc89530ab5))) (q (q (w 0xd06220845906aa 0x2e435287e90051 0xa43f087128053 0x1c1a014c01d0172) (w 0x227c01440b98a36 0x10862cc88288053 0x26ec4a1851b0df9 0x52c04b814689b3)) (q (w 0x26bc0ec8410812f 0x6f4143827b0176 0x23ac0ba80488823 0x4bc22d80910e42) (w 0x156e399872b0b3a 0x41c20886c7131a 0xa7c047831d075e 0x11c08744118052))))) (q (q (q (q (w 0x76441680f70362 0xa1c13d80bb135e 0x158c2ad4047837a 0x564024840d0af2) (w 0x1b1c1d781070822 0xa7c047831d008e 0x260401c410f8052 0x27344c18725112e)) (q (w 0x265411f841905be 0xe2208c029053e 0x13ec304455b8246 0x16a42e189b308aa) (w 0x185c30a861305c2 0x2734027806d0766 0x106416f816b131a 0x156c088406d847e))) (q (q (w 0x2ec455872f00da 0x174416f823f0822 0x1cb40b58419132a 0x11c363810f1306) (w 0xa7c329871f0e4a 0x11e014808f063a 0xa404788b30639 0x403982fc80db)) (q (w 0x22c0ba825d0736 0x1ce33d87c30a5e 0x15641c382cf0629 0x180c30a85c5046e) (w 0x17d40f687bd1326 0x2ec08580791156 0x19e43b48797076e 0x59c0ad825108c2)))) (q (q (q (w 0x564000840d131a 0x1b43708073131a 0x23c18e83af020e 0x20b2036c0470052) (w 0x2ec2d5807390f6 0x43e0de828704f6 0x170c31386130775 0x56e4b5888d0b92)) (q (w 0x18542d4899f01a1 0x105c23683890c2e 0x56c27581231302 0x17444c1898d015a) (w 0x43444682c9047e 0x6443f840ad82d6 0x125424d817b09ea 0x156c20683b100d2))) (q (q (w 0x273c0c240d1875e 0x171431585a71366 0xec424d415b8b86 0x16a4102818482cf) (w 0xe2424b86170522 0x11bc1d98455069e 0x13c0ad816708d6 0x56e05f81e703ca)) (q (w 0x1ef40ad80d10221 0x2b405d80bf1156 0x260c2e88239047e 0x43c370898d0592) (w 0x41c03687b702d6 0x23c18e820f025e 0x19e43b487970052 0x1a9a023c0470e6a)))))) (q (q (q (q (q (w 0x1b02036c2b7053e 0x11c0368735053a 0x5bc23540478052 0x211a068c7130c76) (w 0x26ac08c410f8bee 0x5be12682c88233 0x79635088b30d45 0x1bf20f3c01d0dc5)) (q (w 0x2772102c7330536 0x10d428d84d90536 0xa462cc84290b0e 0x137429186e90469) (w 0xa6439942359332 0x83c09786371002 0xa6438942cf814a 0xd3c45b42e18e5a))) (q (q (w 0x11bc1d9811102ae 0x59c3e4815b08d6 0x260c0c887bb047e 0x32c13c88ab0592) (w 0x81414d80ad0176 0x1d943c986750a72 0x15d408c82910e66 0x2b602380290fd2)) (q (w 0x46637288b30d8d 0x149441580eb048d 0x56e09786c3050e 0x169c2818181052d) (w 0x1fd42dc815301f2 0x3e61dc801b00aa 0xd2c1b286db08fe 0x434089896b046a)))) (q (q (q (w 0x191c36586d1090a 0x15544bb415386fe 0x64436d816708de 0x54c05d82791156) (w 0x22cc16482550486 0x5bc03b811902b6 0x1fa409780ad131a 0x87403c40ad808e)) (q (w 0x420683b70176 0x5640b582c100ee 0xebc08387e9015a 0x4bc02385750052) (w 0x166431089488003 0x405287010e66 0x34203bc029008e 0x25242068449086a))) (q (q (w 0x1dc14c87190b32 0x11c00082cf014a 0x7438040778052 0x1e644a9855680f3) (w 0x18ec22c83550a82 0x13d403c82990ca2 0x11043488a2d0b1a 0x107203cc0a50b36)) (q (w 0x9b408780190332 0x261427a872f0bb2 0x263411a89dd0b16 0x434392871f0ca6) (w 0xdfc06688c904aa 0x1c0439682c90486 0x8f200cc029014a 0x2b632885330382))))) (q (q (q (q (w 0x33608680f90225 0x154c2728155052d 0xc235846f0302 0x32c24a84970762) (w 0x18ec1fd80cd017e 0x193c10784f50a46 0x1822001c7050e16 0x1543fa85b908aa)) (q (w 0x8d4065855b0222 0xb7c235863b09ba 0xc2c5840d086a 0x1c2c4c6848508fe) (w 0x90c1bf82550e0a 0xe01482990592 0x1c5202ac20d0fc5 0xb2411c80ad0006))) (q (q (w 0x1e400c82990e26 0x11c03b898d00ea 0xe0148001014a 0x1d9c22c885108f9) (w 0x18ea00cc2c102b2 0x6414c86510682 0xb3c516858d09ea 0x2942cd84410d22)) (q (w 0xc0b582e10582 0x602380290002 0xa7421685230ecd 0x1a4433885890b0e) (w 0x462001c7570b36 0x1d5c1078733131a 0x26340f240198052 0x83c00c829d0d7e)))) (q (q (q (w 0xc4af80290eae 0x43ab80470842 0x41410940038052 0x601480010006) (w 0xf42001c1a913d5 0x143c3cf401987be 0x28c0bc40298f4a 0x1d60ee85b2808f)) (q (w 0x1e7a03bc3df1261 0xe8c1a540798a02 0x12145408586814b 0x13d43ee8028815b) (w 0x22c2bd85090f46 0x1bcc15a828704c2 0x43f280010f4a 0x3362848378817f))) (q (q (w 0x167400086f30f46 0x9dc2ed81a481a3 0x13d401481c509a6 0x1ca4453857b0d6a) (w 0x43d282b5050e 0x1e742d0801d0e1e 0x1bcc3d280bf01a2 0x11c23b40298002)) (q (w 0x11e1ef845b00ee 0x1de1d083df1395 0x22c45188e703ed 0x203203ac1dd00ea) (w 0xe8c09640bf8b36 0xa241fb40d1874a 0x12842b940f984ee 0x1492087c33d0602))))))) (q (q (q (q (q (q (w 0x9fc40d411981de 0x644345849682a7 0xb420aac6db0fe6 0x5ec0448097024e) (w 0xcc175815b8696 0x3bc0e8864b0796 0x192c3f988b90512 0x59c1fb893882cf)) (q (w 0x22e414480ef0c96 0x9f416341678f56 0xb54032800b0f56 0x59c1d183a50112) (w 0x5ec45c83f703ee 0x5be18e82c480cb 0x1114005864b0e92 0x237c47083a10866))) (q (q (w 0xcc0e4879900ca 0x56407780050012 0xb1c3d540658512 0x542b983a103ee) (w 0x1e6446f8433088a 0x3bc0e7800f0316 0x19413e82890232 0x4dc40d81248303)) (q (w 0x3bc0bd88df0112 0x293c032827f0512 0xa7c16241378302 0x23ac33d86590303) (w 0x4dc0ba8799017e 0x1ff40e740bf82b2 0x4b400680110142 0xcfc22283630296)))) (q (q (q (w 0x2fc0168301067a 0x19608c80ef00ca 0x23441e483e102cd 0x5bc3a140bf81de) (w 0x293c15182d2826f 0x6ec0e682d282df 0x132c185419990de 0x26c051832b0646)) (q (w 0x4fc533884b0b42 0x3bc46883cd088e 0x1fcc4a58166827f 0x34404b41a9877a) (w 0x5ec0d483cb012f 0x3bc468813f00b6 0x441d280be80b7 0x4ec407405b80b6))) (q (q (w 0x1fcc2928153039e 0x3400380ef127a 0x15cc27884e90022 0x11142198013074a) (w 0x117c2cb85a1017f 0x10ec22383c907c2 0x10cc009857309da 0x3bc1d283cb088a)) (q (w 0x3bc53383f6827f 0x251434341538876 0x1a120d4c73b0d92 0xa7c0f78723009e) (w 0x3bc29282c302aa 0x6440d487f30322 0x55607785250fe6 0x1a7c3e1816b1149))))) (q (q (q (q (w 0x6a40aa87b70efa 0x73c114823904ba 0x4ec3f985250322 0x54c40581031036) (w 0x13a4278813f060a 0x1114009864b0ae6 0x1034223843b0866 0xe9404583cb0792)) (q (w 0x3bc003800d0022 0xac0328142827f 0x1c07788b90fe6 0x3bc1d083c907c2) (w 0x4da0a9c7f30066 0xac0a9814302b2 0x1fcc22380070392 0x13b42cb402b81de))) (q (q (w 0xe9405f85730b42 0x10cc1a5843b088e 0xac31c40bf888a 0x158425e87aa8057) (w 0x4de27985970a76 0x62c09b854d0f55 0x2fc0158a4f0312 0x11141a587f3088e)) (q (w 0x10cc21d845f04fa 0xe9431c402b9172 0xac33281bb0d9a 0x10cc3f984450696) (w 0x1b340a986328057 0x252c219834b0c96 0x11143f9802b0742 0x1cc414f87bc817f)))) (q (q (q (w 0xb643a482c30936 0x13c41148239027e 0x15cc0e7813b09d2 0x40c32586cd1036) (w 0x252c05f80070026 0x14940c8802b0742 0x10cc22380ef0fe6 0xa1c51b402b888a)) (q (w 0x1ebc3e386f4817f 0x1c7209bc7430f52 0xc743a686e70552 0x2240bd888a8277) (w 0x4dc52782a3024a 0xac07783a50746 0x34045413f8512 0x152c00b4143825a))) (q (q (w 0x18a440c8901076a 0x123c51483450c7a 0x15cc0a18349024e 0x59c0a3814d00e2) (w 0xac0778a4f0fe6 0xfdc179831f026e 0xac07783cb078e 0x53209bc289027e)) (q (w 0xac077813f80ca 0x54e12287d68287 0xf84016814304f1 0xac07783cb078e) (w 0x1ea209bc1370742 0x1ebc03b857b0a1e 0x1bd409d813700ee 0x51a0a1c13700ee)))))) (q (q (q (q (q (w 0xe941d1812d00ca 0x4fa032c02b01de 0x3bc03283cb005a 0xb1c31940658056) (w 0x4941a5816f0086 0xfac4e583a50746 0x72403288d105d6 0x3bc0a18a4f0fe6)) (q (w 0x6ec16a4065826e 0xe943328124826f 0x40c22c80f8827f 0x43c093881b0816) (w 0xbc417d82d105ee 0x4fc1e583c70d9a 0x186207cc02b01de 0x19ec130865904ce))) (q (q (w 0x292407c800d000a 0xb1c10540f980ca 0x21bc0ef81f7031e 0x15cc1d087ab090e) (w 0x292407c84870376 0x294252406580ca 0x1fcc07784e112d2 0x88c0ad814c814b)) (q (w 0x21c429e894b0066 0x10a4077833d0746 0x16242cd858b0fe6 0x53207cc02b014a) (w 0xdac1d088df00b6 0xa2407786ad06c6 0x2942c4859b0b16 0x3e41a5410f8056)))) (q (q (q (w 0x346068814681f3 0x16242cd805b11bd 0x15cc06883a1014a 0x162c14480f909d2) (w 0x16e077802b021e 0x73c00780970115 0x13a42b9805b0066 0x29408780f90a46)) (q (w 0xac07787f30b16 0x194015c289050e 0x16e0e681368067 0xce077803304e9) (w 0x1b9a04bc50f092d 0x2963a3874d0f2a 0x6c2068c4cd10c9 0x92442640f983b2))) (q (q (w 0x4de06f8194821f 0x4fe3a5859f11d1 0x12620a1c3df0cc1 0x1d0c0a1815585b2) (w 0x15fa0a1c7470a1e 0x143c15e8143081a 0x1d1c354813f0e9a 0xa9c287857e827f)) (q (w 0x56e1df85728287 0x50a0b3c4290e95 0x1c740b3874d083e 0x1aa409f874502b6) (w 0x151209fc74701de 0xb940a1c5fb0b8e 0x15642718499069e 0x86c10f81ff00d6))))) (q (q (q (q (w 0x1b2434389450abe 0x1d1c1d782a70a0a 0x1b9c09f86c9006e 0x18f40dd81b70316) (w 0x3bc354802f01be 0x1c740c880e9026e 0x4de2668a5e80d7 0x1ac09fc01d0e05)) (q (w 0x56e22c835480d7 0x59e0b282b30595 0x56a0b7c01d0d05 0xe642b6415b8a9e) (w 0x142415e858082f7 0x1aa428d84d48313 0x116c2ce80908317 0x6c629184fe8353))) (q (q (w 0x19420e8c4830e91 0x6c437341e5803a 0x81600e871083ff 0x83617982eb0b7d) (w 0x222210dc41f0311 0x6743a1421f8906 0xcc381419d8e92 0x2540f74235803a)) (q (w 0x12e0b4804b08de 0x25ac30b810b1361 0x7bc0ea87d50b52 0x25602582df03d2) (w 0x11bc085896b0b5d 0x6142d4416988d2 0x7ac0b483890c2e 0x20404a822f0462)))) (q (q (q (w 0x20620c804b05be 0x170c307815d1361 0x5a204ac5ef0be2 0x26b20aec46f02ba) (w 0x184c4b585c30216 0x7bc0ae838912ca 0x12c040809504ae 0x106416f81970926)) (q (w 0x8442ed8a148097 0x1d1c0e584d104f2 0x1cdc343804b0103 0x1d043a686570e7a) (w 0x1c0c10784f5046a 0x12e3a5873b003a 0x25630286590115 0x12e3a5873b0096))) (q (q (w 0xb8c34380cb0771 0x25611a8741012a 0x13ec04a850d0095 0x1c0c3a6874b0102) (w 0x12e39d84f5003a 0x1d1c0e581af0e91 0x1d3439d804b0a02 0x12e00e870309ea)) (q (w 0x1d340e582cd04f1 0x7438182350e82 0x1d1c20c87c88103 0x8d43a0804b0102) (w 0x85c4a2404b8e9a 0x1064343857d042a 0x12c37382350e82 0x743818a830e9a))))))))) (q (q (q (q (q (q (q (q (w 0x1cec0e8819c8103 0x14243a3874b0102 0x1d3402586e70a1e 0x1d0420c85788097) (w 0x12e025874d046a 0x19cc3d5859d0da5 0x1af403b87aa8103 0x2042ce804680ef)) (q (w 0x1efc03b812f0f56 0x1642023c2bf0aea 0x11c3d5845b0352 0x39c3d940478f7e) (w 0x1ee415b88c1008e 0x11c2fe87a0808f 0x7240db8632808f 0x3f409486f080ef))) (q (q (w 0x94445a40818516 0xafc54186bd0caa 0x1ecc36e87490f7e 0x209c03b86fa812b) (w 0x18ca065c2b304e6 0x1f02085c7610366 0x27f42cc815d808e 0x42c31986bd012a)) (q (w 0x9d44138a83005e 0x1184144874904e6 0x2563a480010d36 0x48600880fd0241) (w 0x1bec17382930f71 0x1cc34d407780ee 0x19cc05d80e90042 0x1af40b28525050e)))) (q (q (q (w 0x1d2404a87a10066 0x5a607387c080e7 0x1efc4eb829d0e61 0x59407387c10b32) (w 0x1cc36e80330d7a 0x1ce3a480950f42 0x1d2204ac2b70af9 0x298c094416982d2)) (q (w 0x4a607082890de2 0x1b74090807704ed 0x1af403bc0e10252 0x4a63e0828902d2) (w 0x1e8407380330d79 0x1f04094869b0002 0x146c3df41298e92 0x17a42188427131a))) (q (q (w 0x5ac36e85870b12 0x1f820b4c0010f42 0x1e8401988b30eae 0x5a634d81690002) (w 0x1bea0c2c0e914cd 0x1b7409082b103c2 0x4861448a830d7a 0x76429f88bf0f7d)) (q (w 0x32c0b2810b0c66 0x1d8454186bd0512 0x22cc37d86f100ba 0x32c00880d88197) (w 0x2a0c35e81650242 0x1cc09481690512 0xbda039c7490ce6 0x1b341e383c90856))))) (q (q (q (q (w 0x36644f869a8197 0xcc35e82b701d2 0xf7c3d5410b8e92 0xa2406c40cb8196) (w 0x32c1d2805b04ee 0x1cc3d986730216 0x1d2401986bd056e 0x56c21340cb8f82)) (q (w 0xcdc41c85850a3e 0x1ecc06584390b36 0x8c3d940cb80e6 0x1af4065815d00e6) (w 0x11a011c7490066 0xa2441382730526 0x8c3d080010d36 0x1dc3e086bd0e92))) (q (q (w 0x434d82890f82 0x11e3a480230f42 0xc1203bc0d71209 0xf9c22d83db00a2) (w 0x1ecc02387ab0202 0x1e84000869b00e6 0x9ea011c7490046 0xaa416e404781e2)) (q (w 0x1ce2cc858480a3 0xf1a065c0e504f1 0xafa06cc3a107c6 0x27408b40238046) (w 0x1094060860a813b 0x1512060c41513b2 0x224475410b8bda 0x19740738630822f)))) (q (q (q (w 0x440f80190066 0x3428987eb0c7a 0x10c00780050082 0x19ec0f28089008a) (w 0x152c01140898cce 0x4a616380228243 0x4320851303c9 0xac31a863082b7)) (q (w 0x18f40448117051e 0xae0078005001a 0x114015880b0ccd 0x9840f2402b83c6) (w 0x56c322402b8056 0x10c020802b0113 0x3c002800d0c7a 0x11400c86668057))) (q (q (w 0x104044802b0cd6 0x14006863d0086 0x10c0208285001e 0x3628c8564800b) (w 0x8a007c4c50045 0x122401140198906 0x10625a80228057 0x8a021c4b10045)) (q (w 0x12cc01140458972 0x45e25d80228113 0x8a0adc4bf0045 0x130c011415d8982) (w 0x65e265802282d3 0x8a0cec4c70045 0x132401141a9899e 0x766266802283a3)))))) (q (q (q (q (q (w 0x8a0eec1dd0045 0x12dc01141e58916 0x7be2a6802283d7 0x8a10ac3070045) (w 0x76c01141df83be 0x8be418802283b7 0x8a11ac8730045 0x238c011423d90de)) (q (w 0x91e4a880228487 0x8a12ac7530045 0x179401142578e0e 0x98630d802284bb) (w 0x8a0d7c1af0045 0x8ec011426d85da 0x9f647680228477 0x8a148c8330045))) (q (q (w 0xdbc0114293937e 0xa662a38022852f 0x8a153c8410045 0x2154011415182a2) (w 0x19e03380228553 0x8a158c90d0045 0x6b401140c98192 0x1360268022835b)) (q (w 0x8a15fc4ab0045 0x1c9c01142c18b6a 0xb363f68022858f 0x8a167c8030045) (w 0x18401142d1940e 0x9c6138802280c3 0x8a0dac1b50045 0x31401140bd817a)))) (q (q (q (w 0xb762078022818b 0x8a0dfc1bf0045 0x18fc01142df8f1e 0xb8e513802285c3) (w 0x8a175c8770045 0x2e401142ed8fce 0xbce52f80228173 0x8a17ec64b0045)) (q (w 0x3440114137826e 0x1d603a802281a3 0x8a0ccc1990045 0xaec1374023843e) (w 0x1409240cf819e 0x87e1f083d4824b 0x1c6203cc0790f45 0x14045426f803a))) (q (q (w 0xaee00289348117 0x282180c0050fed 0x1416a40a1800a 0xc16002834685ab) (w 0xb5a183c0050689 0x1446542d7800a 0xc560028a1c8617 0xb1a010c0050041)) (q (w 0x1416e42c7800a 0xb8600282e085bb 0xbb218fc0050b9d 0x140fd42ed800a) (w 0x156002805483f7 0x1d2195c0050f21 0x141064075800a 0x16002805a841b))))) (q (q (q (q (w 0x22a02dc0e901b1 0x2ec43843378bf2 0x19740d080468683 0x3941e041a19012) (w 0x19721a2c01d0e26 0x1f4c3da80bf00ea 0x1d1434b80010f3a 0x1c4c415801d0e26)) (q (w 0xf841174347803a 0x1c4c143834686ab 0xacc45f4347803a 0x1c4a1b5c6b912be) (w 0x43ce801d0232 0x1a5c1b587450d2e 0x1bda08cc3470e8a 0x7438981191166))) (q (q (w 0x209c1a283fc8233 0x74389828d1056 0xdae08087a6868f 0x165a08cc3470231) (w 0x257c0f043478242 0x43ce436f8d72 0x1c4c54180330d2e 0x22f436c437f803a)) (q (w 0x257c35c82b30232 0x4721ccc37f070f 0x226414243b187c6 0x67c12287a70202) (w 0x1a5c14481190db2 0xe6600e87130732 0xb440028a7d0249 0x1e9c2b981010752)))) (q (q (q (w 0x7438982890032 0x1a5a1ccc3990f62 0xdfe1bf8399070e 0xa2453388370689) (w 0xb0a1a2c01d0e26 0x32a099c2c90266 0xd1434b40cb8392 0xdfc37b879d0002)) (q (w 0xe6616c8600870f 0xdfc37b883f01e5 0x26aa079c01d0e26 0x161a1ddc29d0406) (w 0x162422184310ede 0x1edc07786b90776 0x161a1dec01d0e26 0x10c435c876f0776))) (q (q (w 0xeee3db84470886 0xeec1dfc8bb0795 0x3cc0c88331074a 0x1b6434b83bd04f2) (w 0xe1c00e871306fe 0x1bdc1a2872d0232 0x6ac07a40f386fe 0x3ce079874481eb)) (q (w 0xcc60cc80df05b9 0xd16007801905e5 0x1d1407983790ded 0x3c4ce84a886f3) (w 0x143c3da87b10032 0x3cc1bc84f50a12 0x74c3a286f7048a 0xa121bcc1dd0db2))))))) (q (q (q (q (q (q (w 0x1c4c144837906d6 0x15ec079436b803a 0xdfe0ef818e86f3 0xde21c3c4230af1) (w 0x3cc3da86f70a12 0xde4427874486f3 0x4da1bcc0f30aea 0xdba09bc1e503b6)) (q (w 0x7438986f70066 0x1a5c3a280010f3a 0xa1c0d0436f86d6 0x1e741b786d9026e) (w 0x1a5c1bc87450002 0x68600e871306d6 0x22a058c0b105bd 0x15f4079425984b2))) (q (q (w 0x1e743fc80f286d7 0xdbc155872c86df 0x43a242ab81e6 0xdaa1b7c79d0d2e) (w 0x1f340b8814f081a 0x384396829f0512 0xdbc3a2801d0e26 0x68407982ab0d72)) (q (w 0x30614f80c0829f 0x2122155c185029d 0x1c4c155869712be 0x1d6433486b90182) (w 0xa7c08c86d90f0e 0x53a060c0f30e5a 0x1d1406083690066 0x3cc14f872c8183)))) (q (q (q (w 0x5441b442ab8e8a 0x6860d080c10f6a 0x257c130888d0ee9 0x3bc34b81210e8a) (w 0x7438980e90fa6 0x1ed40a781190db2 0x257a060c0bb0182 0x9d415582c500ca)) (q (w 0x1d1434b80c1029e 0x1c4a032c0f30aea 0x1ec436c80651486 0x1d1408c81a101e6) (w 0x290c533871280cb 0x1b64079874500ca 0x4640d080c10f62 0x30610a815a80cb))) (q (q (w 0x1572079c53104d9 0xfac032411984a2 0x56e2cd8064829f 0x1920d0c59f00c9) (w 0xfb403242618872 0xaae238806484db 0x1921b4c44100c9 0x5cc032417582ea)) (q (w 0xdae21d806482e7 0x1921b7c59d00c9 0x10fc0324379887a 0xef621b80648777) (w 0x1921c8c39100c9 0x116403243c188b6 0xf8e239806487a3 0x1921cac39500c9))))) (q (q (q (q (w 0xe6c0324397872e 0xfae23a80648737 0x1921f6c3f100c9 0xf9c03243e587ca) (w 0xf7e1ef806487cf 0x1921f8c42b00c9 0x10bc03243f7885a 0x5de0bb806487f7)) (q (w 0x1921fec48100c9 0x11ec032440b88ee 0x19623e8064881f 0xe72208c46108bd) (w 0x11842d0439d88c2 0x105e230844a882b 0x113a20ec4610899 0x11841fc442588c2))) (q (q (w 0xfce23083f287f3 0x3ea213c2611509 0xad453940fb871a 0x29609d80a4871b) (w 0x165a215c2610b11 0x1034234442d8782 0x10ce1f08782885f 0x84201820d0791)) (q (w 0x1343fd8255063e 0x1f428882150742 0xccc19680850106 0x472106c433066a) (w 0x20c03e85110512 0xcd4199832d010a 0x1dfc39e80010d1e 0x8540264255841a)))) (q (q (q (w 0x35c072830d0f06 0x8343bf80010d1e 0xfa43c1430d8e7a 0x4347830d04aa) (w 0x83639e820d0efe 0x6a43c981190da1 0xdcc1b6820d032e 0x7438541198e7a)) (q (w 0x434741198232 0x83613982890e7a 0xbc06b82d10249 0x1a3c53381010512) (w 0x1f42106c20d0002 0x7f434783df02c2 0x640108a6704f2 0xcc52c82430dde))) (q (q (w 0x1cf4106877f0742 0x20c03e83710a22 0xcd4199832d010a 0x1f608c801d0e16) (w 0x20e20780a30815 0x28d2042c215043d 0xc840e281cd01d2 0xbc411e82dd064e)) (q (w 0x4660ce814f0662 0x7f61c883bd0815 0xca2106c3a10705 0xfa4045803f072e) (w 0x7160e28820843f 0x8f634080010dcd 0x50445980490cfd 0x6dc1d7822d027a)))))) (q (q (q (q (q (w 0x407580db0c9a 0x5642f3425581c2 0x8e4342829f0596 0x3841d7867f04aa) (w 0x6ac2c542558002 0x95434f42dd836e 0x3ac06d864d05ba 0x956459800101c2)) (q (w 0x38400088cd0d09 0xb2212ac25509ea 0x19fc034825102b2 0x6ac22b869d0eba) (w 0x19340db82550d3e 0x3ac1d782650002 0x956070823d01b6 0xc3607088b30479))) (q (q (w 0x36c07582dd0c79 0x8ac038826285bb 0x2840a4422b840e 0x60a0a4c0151152) (w 0x4b40a441b98372 0x121c0db81b90456 0xfea096c4870432 0x8b411580150096)) (q (w 0x64c096814106c2 0xb743a685010e8e 0x3ac31e81b70aa2 0x4b627a86c901b6) (w 0x3ac31e81e50431 0xc04113414181b6 0xc040c1414989ea 0x1d2c0a08149040e)))) (q (q (q (w 0x3ac31e81b7025a 0x4b63a184f501b6 0x4f609e80a10459 0x1a20a0c2190e85) (w 0x7940a041498aea 0x50606d80eb0c7a 0x22a0a4c1ab0291 0x6c4025418382ea)) (q (w 0x6dc0c186c9027a 0x50406d80eb0c7a 0xebc52e80488283 0x64e19780148307) (w 0x5040a481830e99 0x6dc07083af025a 0x1b2406d80eb0c7a 0x5061e08346825b))) (q (q (w 0x8f412a830d0259 0x774167412d81c2 0x77445181f68293 0xe441fe4183837e) (w 0x6c603e860a8357 0x21a0dcc07d0b85 0x1f42e2408780fa 0x98e03e8812844f)) (q (w 0xe2167c07d12a9 0x1f41c5403980fa 0xc3603e866285bb 0xdd2190c07d0b49) (w 0x150408b407d80fa 0xca616c8340864f 0x1bca196ca830e1d 0x275c3b8829b04e2))))) (q (q (q (q (w 0xcb4349816b114a 0x147c2c385990f46 0x10d422485cd0e52 0xcb6387840d06d2) (w 0x1e92197c40d1079 0x2962196c32f065a 0xdbc04842ed85da 0xe8404240918782)) (q (w 0x362a4800c810b 0x162210fc215043d 0x149c2e6432f884e 0x14ac15c43318a32) (w 0xcce180856a8573 0x21d219ac2b7113d 0x77c322434183ba 0xdc6466874086db))) (q (q (w 0xa2402f43738e52 0x1d0414e820280bf 0x22cc36a805f0d26 0x1ad429687a30e52) (w 0x161c1b987a5015a 0x2b41b887a4815b 0xf041ea40ad8e52 0x6bc35984ac8407)) (q (w 0xe6c04543718032 0x13d409080e70666 0x20ec0324373815a 0xe0e1b0845086eb) (w 0xdd41f583e70091 0xf0410c83830106 0x94445a808b0f36 0x6401184ad0daa)))) (q (q (q (w 0xdcc3d180790396 0xa7c2ba80ad09ea 0x6ba10cc6b50e52 0x65c19b43738396) (w 0x6940a643758242 0x8a41a48207082e 0xffc1cd80a300aa 0xc0404583330132)) (q (w 0x2b427a80790242 0x1563a082190aea 0x4f4196833d0325 0x69436a82ff0456) (w 0x8c10884ad045a 0xdc433283731156 0x1540e581510032 0x1ca413287410432))) (q (q (w 0x1e9202ac0ad09ea 0x2b427a80550b0e 0x1e614d850680ab 0x15437986930e82) (w 0x2040a240998f46 0x206070828d04f6 0x1ad4040860d0da9 0x28e1ac86d48103)) (q (w 0x1d04040816503c2 0x20602a86f30132 0x1a4c1ac826b0da9 0x26602a86f300fe) (w 0x264028832f0f49 0x1e8c02a86f30e82 0x24f40a240818102 0x204394409984e6)))))))) (q (q (q (q (q (q (q (w 0x2b61bc85848103 0xd1c2c384030571 0x4f63d280810852 0x28a0a2c2e70da9) (w 0x4f402a86f305ce 0x78c01440a38f3e 0x28c34981450053 0x1e7c09e85750e82)) (q (w 0x187202ac0550de6 0xdd4153856506b6 0x48402a8019001e 0x4f61e883468147) (w 0x28c0fb85670661 0x28e02a827d0242 0x15405185510ef1 0x129c1ad856480ab))) (q (q (w 0x15602a80808147 0x2060d680fd0369 0x1ca20a2c0550fc9 0x269434f4193853e) (w 0x696000869d0d32 0x18c20d6c2610b09 0x6d641b880914ea 0x24e235809308d1)) (q (w 0xff2025c04b0d51 0x302108c14f072a 0x26f2060c1e503b6 0xb520edc37907ee) (w 0x5dc0454219874a 0xf7c1d082028453 0x8ae20184108407 0x6fa116c05d0de1)))) (q (q (q (w 0x18c04041bf83ee 0x4c41024063837e 0xa2c0ee829114ee 0x18e2098c6f100ba) (w 0x8b4378805701f2 0x3e60ee828b14ee 0x32606485410c21 0x29dc06482e10409)) (q (w 0x18c3d4828b03ba 0x18e07c86f50e86 0x4c403181d90f59 0x326145834080c7) (w 0x18a07cc177023d 0x7435240638192 0x47e0c881548193 0x3e208dc2890235))) (q (q (w 0x3e6141808b007e 0x472098c10105a1 0x1eba0bbc28907ce 0x6fe14480e90762) (w 0x65c116c1f702d1 0xeb2132c2f30242 0xa462b98409079e 0x186215cc15b0b11)) (q (w 0xc7c0f342d581ca 0xbf447c41e78486 0x79e0f384430862 0x61c41382d514cd) (w 0x9cc14486f510ea 0x61e371823d0512 0x299a07cc3ed01f1 0xec437a423d81ca))))) (q (q (q (q (w 0x30216ac28901d2 0xe641e540c18352 0xb0401080bd0df2 0x1bd41d0824303ce) (w 0x3a44088020817b 0xe94143831504ee 0x2f437941e78742 0x1bca05ec6e3030e)) (q (w 0x9de371818705aa 0x1a8c05e83350dfd 0x61c37986e30066 0x2f613b86810dce) (w 0x2f20c3c3df0cc1 0x71401140bd803a 0x127c1938556838b 0x5a213bc4f50946))) (q (q (w 0xda415c42d589de 0x7c00d81128573 0x14c0f6401b85ca 0x44e0b6838480a7) (w 0x7b61d083df078d 0x7dc0ef82d51255 0xbdc17882fb060a 0xe941d18005095a)) (q (w 0xcda16ac5710742 0x282433e42e18242 0xb9634e869f0d26 0x5b60af816d044d) (w 0x89e34983df0d29 0x20242f080470c61 0x1a0a023c1e31056 0x150412d42f18002)))) (q (q (q (w 0x60c0ee806685e7 0xbee18d840a8307 0x1562182c40d03d9 0xaf450943158a12) (w 0x7060e080bc864f 0xcb634a80010f35 0x1a6216bc1e505ad 0x4c169432f8002)) (q (w 0x2f2009c0150016 0xba4189401586ca 0x110c03942e9862e 0xc5e00c80d08627) (w 0x8ce2af82330aad 0x1ae139806b04e9 0x2f2198c5290179 0x20dc05e4335930a))) (q (q (w 0xcf6019867c866f 0x9441a0c5250cfd 0x1a7c05e84210d3a 0xb14164829f0536) (w 0x95c05b8a6c86b3 0x1934257852305fa 0x22cc13c82a300d2 0xa6c34f80bd107e)) (q (w 0x56419e867d053e 0x108434e406986b2 0xd041228947017a 0x1a416183110d3e) (w 0x1a72034c33d0d26 0xb0c33f824d026e 0x954150829b0c1a 0x19f419e869300d2)))))) (q (q (q (q (q (w 0x2de15a831080d3 0x193209bc0690d09 0x7e44518a03004a 0x77406081a90116) (w 0x9ca012c215050e 0x5944c640c184fe 0xa841f2867d02b3 0xe3c17780350646)) (q (w 0x85400e868300de 0x1f6201ac0590d2a 0x22c01a803b0182 0x1a1c09480250cfe) (w 0x1a5410a801d0d06 0x2f43c5867c806b 0x4cc034406f900e 0xd541f286850d26))) (q (q (w 0x94408183a90476 0x1a54012867f0d0e 0x2f2034c01d0d06 0x193401a81c912da) (w 0x9433f82350d32 0x1a400e86830d2a 0x162c52c80f4806b 0x13d4280869f107e)) (q (w 0x156432681b705ae 0x1a64034c611017a 0x1a1c0ce854104a2 0xb5c02681df02d2) (w 0x19fc10a823b0c9a 0x743418695004a 0x9442a08068809b 0x440ef868702d2)))) (q (q (q (w 0x1a0c012867f042a 0x1932008c695003a 0x1a5400880698dd6 0x1a1c087806e8023) (w 0x1f6422984070d3e 0xd40818a2303a6 0x4401581e505ae 0x1a0c012867f042a)) (q (w 0xf941f08693003a 0x1a2008c695009a 0x1a6411a801903be 0xc92008c6950022) (w 0x16f4167404d871e 0x1a1c128805308d2 0xdf41c7803b09ba 0x85418786890646))) (q (q (w 0x1a0c34a80250cfe 0x2401a81d3003a 0x1a60088059011a 0x1a4018832b04f1) (w 0x1a0c0088009000e 0x67417a4031803a 0xa440184069839a 0x11740458a590d26)) (q (w 0x1c34a84530782 0xa0c15840078022 0x22c433e403187ca 0x64413c82a30176) (w 0x94408781e9017a 0x19fc03486990d0e 0x74c00e8683004a 0x2401a80310d26))))) (q (q (q (q (w 0x1a5400380850022 0x9614182a8800f 0x2c02c82ef0099 0x104012845d0116) (w 0xd400385710056 0x1a5410a80110012 0x3c421783ca800f 0x2572004c01d0d06)) (q (w 0x255c1ec80bd0502 0x74341869507f2 0x1a3400c86990ae2 0x77433f8045000e) (w 0x2c17c80088017 0xf041c084530ae2 0x117401d80070d1a 0x206a004c6950056))) (q (q (w 0xfe401980df0256 0x2416b810307b2 0x1c00e8683008a 0x1a5422e83c10ae2) (w 0x251c14e81368013 0xb7c342800b8cfe 0x1a1c34a81030023 0x1a1a012c01d0d06)) (q (w 0x4600e86830022 0x19fc26d82f302b9 0x1c3468551050e 0xc600e86830d0e) (w 0x57426d851504e5 0x441e980310b2a 0x1a541e08009004a 0x1c2a8801d0d06)))) (q (q (q (w 0xfe41ea40098032 0x2fc50180210112 0x79432685710a2a 0x9400386850016) (w 0x1d3c00e86830d0e 0x9fc34a80090022 0x11450d400b8022 0xc7446040118ae2)) (q (w 0x136c0ad80570d3e 0x1a642a8815d0b2e 0x280a012c08b0d0e 0xae433e40318a2a) (w 0x19fc4a381a5053a 0xb6c01280430062 0x1a342a883d5044e 0x6434c8571000e))) (q (q (w 0x2400886870016 0x1a14045801d0d06 0x1a54081864d04fe 0xed434f402583ca) (w 0x940f5859702b6 0x1a1c00580190d32 0x1a1434a80090022 0x165c14f8814804b)) (q (w 0xf7433f81eb128e 0x15c4342802505be 0x2400886870016 0x2600e86830d2a) (w 0xc40e888c10d31 0x19fc14381dd1146 0x1a5400e8683128e 0x1a14343829f0116))))))) (q (q (q (w 0x1a6405d89d08017 0x77428a8067103a 0xae2008c68d050e 0x251c14e867d026e) (w 0x296434980110cfe 0x1a1c005869f0dd6 0x7434186950d0a 0x2f2003c009000e)) (q (w 0x39c34340098396 0x7434180330cfa 0x461b781408017 0x1c34e86950016) (w 0x1a1c41e86848017 0x1c34e80110832 0x2e00586930d2a 0x1a62012c3ff0179))) (w 0xebc18780c50f92 0x18c5991422 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,119989614136321549866778630),(2,1031440325292630162),(3,10201473048),(4,125906229436460),(5,10201571352),(6,9445818462457674113232),(7,16175145189),(8,16174997600),(9,128657491853511),(10,1139536614504243244),(11,1080952980809744496),(12,1876195),(13,97926090784102505085403161),(14,53),(16,117110136389781),(17,129757741392036),(18,9445818464105128927276),(20,9298113870839958478873),(21,1925347),(22,125357748953229),(24,9335137952375817969688),(25,14295670941),(27,94565583691817),(28,207182077077110800),(29,1053962173263577112),(30,39035750039568),(31,13490135177),(35,7859141737248850149404),(36,990908476992716841),(37,1134960436706615324),(40,68727060521005),(41,79791760641907464358526992),(42,140751716917332),(43,6789181034780523896965),(45,990910129817165977),(47,954862638415945812),(48,9335137994715539538120),(49,1384601),(50,9445732885816805687392),(52,1031448572972146821),(53,117110337871936),(54,85770296107069),(57,139104396083420),(58,132503500562579),(59,6789217058628868137096),(60,4169401045560301297689),(61,68725181472797),(62,2292152471272369051474384377946118),(63,508942495040905241),(64,125905424031880),(65,9445732885817342435424),(66,122060220833993),(67,1823983139865886726),(69,144),(71,138550545227837),(72,132506923491424),(73,53332622934033),(74,68725651283997),(75,68726255099940),(76,7822248249101431054420),(78,55617118570335098304102545),(80,1450145),(81,633898146676459638312652259533),(82,138553767329856),(86,1153060608667132000),(87,9297969753445880012840),(88,99517144932499),(89,1135006073687121981),(90,117658147291287),(91,563003285440045101),(92,139104396075178),(94,1409068),(97,46733808017427),(100,12080873500),(101,99517413400709),(102,68727060570157),(103,562996686222557213),(104,16175087785),(106,1139539363417989184),(108,990910129816936596),(115,68725986828317),(121,139103590523081),(124,905324691379658848),(125,9445818464106740031689),(127,815240603264786496),(130,98960409075741),(132,3578961117263801163805),(133,162185415049262),(135,508962286250303526),(137,508960090381361169),(138,436884901003075613),(139,130857454813382),(140,1031441426146566240),(141,972877035583226004),(142,972895729361297556),(143,108312969183333),(144,1974511),(145,53332488216599),(146,10872832132),(148,15772205222),(150,815237854216757292),(152,118209849352345),(157,16912842813),(158,140753663385696),(159,1474624),(160,140753663352928),(161,178678089465902),(162,17181605972),(164,15973785769),(167,119311307448416),(168,132506520559789),(169,1080956273908129837),(170,108309143920676),(172,508960088569225245),(173,17249050720),(179,436884901204434973),(180,130857051930790),(182,14462684238689358585862),(183,12080840728),(185,88521223381088),(186,88521223315552),(187,968373435955839072),(189,77380144857964063338397841),(190,61026049794084),(191,35738154803241),(192,68723839295520),(193,1031434278180036760),(194,14295670937),(195,990910129817288800),(196,563012082002665501),(197,9335137999114188881948),(201,954831846116958269),(202,815244452360765504),(203,16175145161),(204,8449568162993879294098),(206,15638241481),(208,141304224686176),(213,77380144776890474221011040),(214,1153060608667197536),(215,129757741654180),(216,1783483732595408962),(218,7859141737249118584860),(220,1751925545827958790),(223,1135024216233681020),(224,125905424130092),(226,8707894626622720737324),(227,810733699196231739),(232,15638241449),(235,161631296610338),(236,16175145129),(237,9335133493865294463072),(238,1384615),(239,1368227),(240,292758717542432797),(242,1859747),(243,117112149811369),(246,990910129816895584),(247,1958123),(249,702630265642000443),(251,14362935495),(253,1085478023262970020),(254,77380144785897674012991584),(255,1139541012482883628),(256,15168397459),(257,118211795796064),(258,1753268),(262,68916889258322026468835528),(264,77380144776888824685133920),(265,98966515982364),(266,14430052551),(268,117112149655684),(269,563012082338209821),(270,12147916837),(271,1044953324540076128),(272,1031423831544315944),(276,10805780576),(277,122610379309153),(278,1071980970491052198),(279,972895731106521238),(281,62129655382063),(282,125908511432870),(286,12147957893),(288,76473450488741795449864232),(289,1720483),(291,8560320636643676069936),(293,99516070330408),(300,11879686313),(301,4169459609948582846505),(302,15973810339),(304,139103053717600),(305,262470491963644309505084358662),(306,132506319503526),(307,68723839180841),(309,35737148137501),(310,119311307055200),(311,16107602032),(312,1139536613296480429),(315,8744788124117867831376),(318,16175112390),(329,139104396026052),(330,15168397525),(331,132506990715044),(332,132506923491529),(338,116553870188597),(339,129757943210180),(341,122610379333728),(342,35737685041193),(343,1135006066506440733),(349,14966726817),(351,125907236135081),(352,1876178),(355,132503500562568),(358,9445818464107209531561),(360,12349366422),(361,109412279795844),(362,1062975420436734133),(366,277327586008310771481005129734),(368,140753663525096),(369,130857454346403),(370,5608368706339786162200),(371,68726255099945),(372,97926681115946059326627910),(373,8781695136259584483529),(374,990910679707459765),(376,810731501515186228),(379,1053968221517553861),(381,633892403614643593133537402976),(382,1925330),(383,954875284611965060),(384,16174686381),(386,968391027805913181),(387,120407396073604),(388,828761848849571973),(389,16174686377),(390,14610330273066020192322),(392,68725986992188),(393,1139543212715319501),(394,563012083210649645),(395,16175112361),(399,8117540287063797440674),(400,207187025617731600),(403,563009332753834013),(404,1139531116542730261),(405,108312969625746),(406,117661972496449),(407,1026904284635766849),(408,132507057823788),(409,9445818464107209818285),(410,139103590645804),(411,101167217795116),(412,35737148063773),(413,1053963823134769180),(417,9298212976966775767068),(418,16175112358),(419,17181843678),(421,15705260236),(424,53330676391965),(430,9445818464106203160752),(436,139103053258848),(437,121510330343520),(438,954854940022440020),(439,17248952416),(443,62126769479725),(444,139103053652064),(445,4612194960922160373785),(447,124256223789219),(451,68726725189661),(452,12396716465226405969936),(454,4612122903328390979609),(456,132505178579040),(458,132505178546272),(461,132505178087520),(462,941364485729419361),(463,1080978823225868432),(469,16912908412),(470,981902380739747986),(472,968391030222299284),(474,563012082606809147),(477,121509793472608),(478,121510330736736),(479,8117526774611486482468),(480,14967038048),(488,14967070816),(495,119311441764448),(497,122610379268192),(498,119311441666144),(499,119311441272928),(502,119310501748832),(503,828761848245592211),(504,121510733455456),(505,977398781112287329),(507,139103053766752),(509,121510732996704),(510,9445723876418527690848),(516,15168430299),(517,9445732885817342951520),(519,9445732885817342558304),(521,68725584339012),(522,141304157569121),(526,8154442781860312612961),(528,16980517037),(530,9298154428527721807969),(532,16980517084),(533,140754468642912),(534,140753462026336),(572,139102986543277),(590,563012082606833700),(620,1139541012483276844),(624,139103590523037),(636,14832672853),(638,58830650449961),(643,4169401045560368406553),(658,12148088980),(691,140753462059223),(711,8855252399832945541232),(726,14794586003383372529668),(728,122060287959187),(733,3252489),(736,98964435640381),(741,3219733),(746,508960090515742797),(747,53330676514847),(748,59380406591561),(750,815242252061605928),(751,4169292959168036372505),(753,4169401049959085973529),(756,17181941965),(761,454910295165706265),(763,2147688455),(766,68725181521949),(767,3252549),(771,140754468692181),(774,35738087694377),(776,508967237810921517),(782,71335183677961896250147016),(785,222108798763054),(788,1026909785281298532),(792,729668911339962396),(794,53330676506653),(797,1053962173263806516),(798,89070240825408),(813,1134996176338190460),(815,7859015605118302519324),(823,128657491935436),(885,15168364691),(886,8855139785649448198209),(887,386269332112014665571836854288),(902,68726255427661),(927,77380587593335931865243849),(936,8191327245212867690548),(939,94568469504061),(941,70126147164364328548991108),(943,1026919674979622949),(945,1053962173263609884),(949,130299711848496),(950,1139541012483276864),(960,12148048025),(962,4169256923774216019993),(964,1053967671761666148),(965,1139539363216335005),(966,108314043383941),(995,68726255263789),(997,8855396521617889861744),(998,1507472),(999,9297974255401676275756),(1004,120410953269398),(1005,1026915284316102803),(1009,1062978166732464268),(1010,14228553812),(1015,110514274730036),(1020,68725181480989),(1023,138542827675693),(1026,292756518183575569),(1028,117110337872019),(1035,76473450488741795449765916),(1036,89070240825402),(1038,99517145055380),(1042,140754468774061),(1043,101167217713299),(1045,101167217844387),(1047,8560320698775009566884),(1051,101167217877155),(1054,68725651284027),(1055,99517413482644),(1057,140754468856026),(1058,743134073912107033),(1071,97314363261036),(1076,10805059644),(1080,1139531116543770772),(1082,118209849376921),(1086,328785314464317460),(1087,292766963879583761),(1088,508960090515644448),(1090,11342651456),(1094,328785314934104084),(1095,567044848352607458511412502548),(1096,3579051196402905620505),(1098,3726679198787327729689),(1101,486444290798067748),(1104,35738087563289),(1105,118209849376915),(1106,508960090381426720),(1107,68725986779165),(1109,125906229502100),(1110,12148088996),(1111,15905628196),(1113,12148121769),(1114,436884902009765917),(1117,13221273636),(1118,292766964148150304),(1120,68727060865084),(1126,68726725025851),(1129,1139532766214004890),(1130,990910129817329812),(1132,16980344941),(1134,68725986787357),(1144,75319298277412),(1145,508966138030923824),(1151,328785315336847385),(1155,8560262142083443769353),(1168,10268180520),(1170,8670987623278172209315),(1184,128657491853376),(1186,328789163828871193),(1187,62126769537065),(1190,55531042054180),(1191,109406776270916),(1196,53332018438169),(1200,963871486468358293),(1201,59380406263849),(1204,139103993372892),(1205,53332421550100),(1206,62129185333289),(1208,1053962173263708200),(1209,436884902009708561),(1212,99515735310437),(1214,68725987041340),(1219,141304223629376),(1220,35738154819625),(1221,35738154688537),(1222,62126769381408),(1223,508960088569225241),(1226,53330676416537),(1241,59380406231075),(1242,55528894308372),(1243,436884902009765913),(1256,55531042054164),(1259,508942496047636512),(1263,125906430894253),(1267,486444289657053225),(1268,1153060608667246805),(1272,55529229951005),(1276,68726658211900),(1278,125906430894243),(1280,563012080190791721),(1296,954875284611965077),(1298,1058471270181019780),(1301,140754468823269),(1303,1080978822957408400),(1305,9445764406610513002540),(1308,828761848581136517),(1314,563005485268705340),(1315,563005484463366189),(1317,9445818464106941358256),(1322,8855247895676850700337),(1324,15168364757),(1331,12147957908),(1333,16980517100),(1337,3578961117263801163801),(1339,101166211080339),(1340,99516809420948),(1341,68727060865116),(1345,12147990681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa64170852b0075 0x4842cc8567032e 0xec2958312806b 0xc434983a105fa) (w 0x16642b380350d1a 0x1a74090800b0d3e 0x28a003c695000e 0x22a005c00f0a4e)) (q (w 0x15438740318106 0xee11280bc806b 0x5a020c58f04f5 0xa9a021c82b104e) (w 0x1234492404586b6 0xa3451c8042809b 0x20243e580408087 0x43d182871056))) (q (q (w 0x7438c80430d3a 0xf9c20740418e96 0x1e8c000874a8087 0x139c21687ac80ab) (w 0x56c2c3858903b6 0x22d454186be80b3 0x15434e87330536 0x2f4020815300b2)) (q (w 0xc2400b40678e96 0x19c1448827106e 0x2f200bc0550d3a 0x38437640679156) (w 0xc4414f873280df 0x10641d940898f86 0x226044874a811b 0x1d2c03781770f59)))) (q (q (q (w 0x1be04487c30d3a 0x1ba044c0f910e9 0x5e3d18055002e 0x2f202ac1bd0179) (w 0x6dc05e406f8392 0x2fe29980bc8147 0x2f2060c52d0179 0x14dc05e40c58a3a)) (q (w 0x3c629a80bc81bf 0x82a07ac7e30179 0x83c10440f9841e 0x4ae10781ce8207) (w 0x2f2099c20f0a79 0x148c05e41378a42 0x57611180bc82a7 0x2f20b2c2070179))) (q (q (w 0x20fc05e407180e2 0x6a618080bc834b 0xda0dbc20f0ead 0x277c05e4037841e) (w 0x15e02b80bc837b 0x2f2059c20f0165 0x209405e41c99166 0x73e3c580bc8397)) (q (w 0x2920edc4210179 0x83c09d40a5841e 0x13602680bc8277 0x2f20f5c20f0fb5) (w 0x9c405e41f9859a 0x5460a880bc840f 0x2f2104c2bf0179 0xc2405e420b84b2))))) (q (q (q (q (w 0x32e06580bc8447 0x2f2014c20f0051 0x11e405e41b5836a 0x89619980bc841f) (w 0xfba02fc05f0179 0xd9c1e240bd83d6 0x28c19541eb86c6 0x7ce14f81f2844f)) (q (w 0x1ee03d812d0d51 0x862096c32f0e8d 0x8ee0d2827900de 0x15436d42558796) (w 0x4b43cf42578012 0x2405f84ac825b 0x840c8881c84b3 0x9c60f38243092e))) (q (q (w 0x596246816509e5 0x1dc213fc0410dbd 0x1e92140c68d0002 0x22f2146c69f0002) (w 0x3fc13a4291856a 0xa24044429b866e 0x1de14480768113 0x32c41383370c61)) (q (w 0x1aa40db82130512 0x84e00080cb8cfa 0x49416881010d6d 0xa24533882701ca) (w 0x205a150c0010cfa 0x10a42c385e90806 0x1ada151c599068e 0xebc201841d0782)))) (q (q (q (w 0x20409980568553 0x90c02e8a770c62 0x1a8404581dd0516 0x7bc3b18405128e) (w 0x16242f482a90b2e 0xa8c35f80010cfa 0x18c33e40578426 0x1f4352405d8002)) (q (w 0x1a9c35586430542 0x1f402e86a080fb 0x1afc02b807d82b6 0x1f42c340578546) (w 0x1aa415186bf00ae 0x1f6043862280af 0x15c360826702a1 0xf04434840e8103))) (q (q (w 0x1d8a043c36f07ce 0x159c048808706ba 0xc441b781a90d6e 0xb9c09080010cfa) (w 0x7435280810d76 0x1b402b86c10d7e 0x20635480570d82 0x204350805d0d51)) (q (w 0x1b0406686a880bb 0x1a82040c05d00ae 0x13d435d81c5128e 0x17414f88cd1182) (w 0x7435280570d82 0x15e35386a90102 0x11e02b80470d69 0x1a8435481b702fd)))))) (q (q (q (q (q (w 0x25f43774047808e 0x15f446683570bae 0x22c1cd822480bb 0xb0c127805d06de) (w 0x54409086bb13f2 0x17646684f51312 0x15c35a80470369 0x197c4ca80ca808f)) (q (w 0x1aa412880570d6a 0x1aa44a386a703e6 0xa1c35040818d7e 0x2060238081010f) (w 0x79402b8a590d69 0x25b435d40cb8d6e 0x8641604151839a 0x1ad435081510256))) (q (q (w 0x8413c828700ae 0x1ad435f80810196 0x1aea040c04700ae 0x5ac3578119012e) (w 0x9e433e8191128a 0xa8c36082910512 0x11c14386a1048a 0x1ad435480210102)) (q (w 0x1b402e409780ae 0x204354805d8d4e 0x11c04386c1012e 0x1b404b81da80db) (w 0xcec214406d8102 0x77c026805d0d82 0x1aa405182870d42 0x20402380570d6a)))) (q (q (q (w 0xa8c360405780da 0x15c04086a904ce 0x11e0648047010e 0x9da02bc3810631) (w 0x5ea02ec2d9129e 0x42c0eb406d89ae 0x43c0be84fd1366 0x83a040c505033e)) (q (w 0xdac023408786f2 0x3260c881ae812f 0x11a065c0e3008d 0x7fc2c340e382e6) (w 0x33a085c58907ee 0x2a0c02340cf834e 0xce0198046821f 0x19fc00080e70daa))) (q (q (w 0x11a0a8c6e10d92 0x12c36440ef81de 0x91401b874a82e7 0x15ac15d81aa806f) (w 0x5ee0d0852b06f2 0x5fe1fb83790cdd 0x1ca0d3c32d0e85 0x40a0d5c51b07c6)) (q (w 0x894048826503be 0x6842a4851b0356 0x1cea048c0b909e2 0x2442cb40b98502) (w 0x2502048c1a10a92 0xd1a081c3f706f2 0xaac03941ab8342 0x14ac33740738356))))) (q (q (q (q (w 0x6ac1e083d100e6 0xfdc01840738122 0x6ae03981a107a2 0xc603981a10061) (w 0x2460d580910695 0x68636480010da9 0xe44018812102f5 0xc6039809106f2)) (q (w 0x23c2039c01d0d89 0x5dc3a1409183a6 0x6ae146874c82f7 0x11a0d7c01704dd) (w 0x6ec41741b5886a 0xa7c18841b7890e 0x5360a68046838b 0x241a0ebc23b078d))) (q (q (w 0x3dc236811106fa 0x21410a822f08a6 0x7961f083a1032e 0x7ce1a783530931) (w 0x223408880a90071 0x5ac0c04039809e 0x1ca400e803506de 0x6bc1da87288153)) (q (w 0x1c3a054c79f0152 0x263c36a801d0392 0x6bc3d2814502b6 0x84e0ad81448303) (w 0x6040a2c5990289 0x1a4a054c0a90f4a 0x17c3f2418180c6 0x43a02fc0a90d26)))) (q (q (q (w 0x20430840a982ce 0x99602f879f045f 0x99e13280630da9 0x26dc3c2815b0069) (w 0x93415982670d26 0xa1c04c426780be 0x99436a801d0e1e 0x60204cc267008e)) (q (w 0x99436a80990052 0x514014409980be 0x6bc02f80630d26 0xb9c3d240298132) (w 0x6bc01486d5028a 0xa602f879f0132 0x162a02fc527052d 0x105429884ad06c2))) (q (q (w 0x640f4819100be 0x1142b4405f8052 0x9140d78331001e 0x116014823904a2) (w 0xba411b84df0285 0xc0c1c0825b11e6 0x74c1a28169035e 0x26601480190922)) (q (w 0x6bc0a1ca011465 0x7a401a800b0336 0x64022809900be 0x6ba005c34d0052) (w 0x1162a0812104b6 0xa401a82ad0285 0x17e15282c2806b 0x2412c878d05fd))))))) (q (q (q (q (q (q (w 0xa400c805f0e1e 0xd420a82510016 0xd63b88045035e 0x2640f482170585) (w 0x94447980350a16 0xd63b88045035e 0x1e9427a88cd0e51 0xd400780610c3a)) (q (w 0xa400c80450016 0xc5c36a400b8ee2 0x8a01ac0290016 0x9340e0820900ba) (w 0xd40d78381048e 0xa400586d503a2 0x217c0fa400b8ee2 0x8c3ad802709ea))) (q (q (w 0x74400c81c10412 0x60c143870f06ee 0x77403181af0a82 0xa400c80d10292) (w 0x9f400881f68047 0x1b540c989468023 0x2c00881af0046 0x84c3d240118052)) (q (w 0x8d2005c00b0022 0x15cc3cd83a906da 0x64005870f00d2 0xc42005c01d0052) (w 0x12b2008c00b0b82 0x183436240238032 0x1c04000868300c6 0x76c0d740278016)))) (q (q (q (w 0x7c05580d28053 0xd64b583b30802 0x5600a84e10c75 0x1c6c0ed8947035d) (w 0x11636280270022 0x137427b80150e29 0x17e0af82c880bb 0xb6424980230e29)) (q (w 0x13d40be81910766 0x15742af84df00fa 0x193c089898d08ca 0x4438d802900be) (w 0x8e36280270016 0x9c01181db14a9 0x6ba011c0110e36 0x8c23181db131a))) (q (q (w 0x4438d86c5004e 0xa619080528047 0x263423388d90abd 0x73a030c6c5081a) (w 0x1fbc08081290fb2 0x16ec02981d30e22 0x7a203ec7090d06 0x124c05585ad03aa)) (q (w 0xecc200801f0ba6 0xc3200fc96b006a 0x193c382801f00fa 0xd62e58034803f) (w 0x7c04cc16d04c6 0x193c382800100ba 0x24c23585d500be 0xa200fc4690702))))) (q (q (q (q (w 0x17c00081b90b6e 0xa623483810126 0x14c0d880350b71 0xa42a1823700fa) (w 0x400f89b30ab2 0x24c2ea864f0e0a 0x5f200fc4690702 0x404c40298192)) (q (w 0x145c03e862c806b 0x137401a80290ab2 0x7c38a80bf002a 0x24c23483810e12) (w 0x42ea806108d6 0x71c14e864f0e0a 0x295402f871b0d8a 0x11401181db035e))) (q (q (w 0x1c0400580110e36 0x43418063004e 0x1df200ac01d0016 0x4003401f8bbe) (w 0x83a013c00b0047 0x54c0bf40298886 0x16201ac5890b0e 0x46411640458062)) (q (w 0x2c3a040538032 0x36007800c80b3 0x1b202ec01900d1 0xa1c163405f84be) (w 0x1a60ce821e80c3 0x11a036c0630305 0x4e4023407d824e 0x26622480468127)))) (q (q (q (w 0x11a055c0e1008d 0x37402340bf81b6 0x34622380468193 0x11a069c171008d) (w 0x3b402340db81d6 0x1c6038804681bb 0x11a070c3fb008d 0xda402340eb8776)) (q (w 0x44e0ba804681db 0x11a08cc147008d 0x4bc0bc40478296 0x4a60978424824f) (w 0x15b2097c12f0839 0x314112413983b2 0x50e0da8940818b 0x2fe06d80bf0c79))) (q (q (w 0xbc09580b10c79 0x29e03880a6805f 0x832058c0990285 0x35206dc3a103d6) (w 0x32c06c412b8056 0x18f403782788197 0x7bc0b286eb017e 0x6d404c89410056)) (q (w 0xf041eb40998b16 0x15aa06cc3a107be 0x45a0a1c52b0726 0x2ac0bd40138026) (w 0x51e1b78596828b 0x4e1b7813d0025 0x1eba09ec42d0dad 0x58404b4149885a)))))) (q (q (q (q (q (w 0x2e000800a8297 0x484018836f0291 0x57e1e18a208293 0x59613a882b0041) (w 0x126a0b4c02d0299 0x25c0eb401b8036 0x25c46a416d81de 0x6cc13c417181de)) (q (w 0x5e6068858882eb 0x5ee08b842d03ed 0x52a02bc04f00ad 0x52e000805902d6) (w 0x29aa0bec16308d5 0xd2419f81290a36 0x54c0da87888253 0x5fe2c385890bd2))) (q (q (w 0x574023c07d008d 0x4b44388279044e 0x1e240bf858314ce 0x1f63de80df02a6) (w 0x37e05580ef0259 0x162c0688a670259 0x1f63de80df00fa 0x58413c898d04ad)) (q (w 0x76c3dd8a670d32 0x26320bfc07d0f7a 0x1b6a0c0c69902c2 0x1eec07481810392) (w 0x5fc03e87bd03b6 0x18a4144833680fb 0x1f409680e501ae 0x209c314407d82fe)))) (q (q (q (w 0x4b414482230146 0x18a409887a882ff 0x88c0bf827b01ae 0x1ea2098c12d0512) (w 0x4c407482890762 0x15f405d830482ff 0x43606c80f7021a 0xadc0b080e70f52)) (q (w 0x5fc34c813100fa 0x44e089808a8303 0x9540a7802d029a 0x60406f809702da) (w 0x262c01c41838262 0x1cbc11f824f053e 0x5ac36d8777128a 0xf843d441938d32))) (q (q (w 0x9e40c8807d0326 0x60c098818101be 0x20f4397417f82fe 0x1f40bf831f081a) (w 0x60406f81a50476 0x37c13c407d8262 0x15603e80550302 0x1da03ec0d30115)) (q (w 0x37c5334131807e 0x70c0d9862882ff 0x60e0f687a88303 0xa1c0ee88a30f51) (w 0x60606f881d0302 0x16640b5898d0f75 0x1ef4068858902b6 0x1b6c0bf812d0d32))))) (q (q (q (q (w 0x29cc0c141938302 0x5fc34c812d01be 0x15415a81810db6 0x52c45e40df8326) (w 0x1b6c0c982b501be 0x1540bf86990302 0x37c08a805481bf 0x123401085248297)) (q (w 0x110c3c481e70ae6 0x1b6c07387bd0862 0xbf20a5c0df0296 0xef43c487a90742) (w 0x1ea20a5c14b07e2 0x15202dc14b00b6 0x16c34c81610672 0x4240bb405b81be))) (q (q (w 0x2f40ef862901ca 0x1ea403188750db6 0xa2402a80df0566 0x5a202ac05b025a) (w 0x5b404b8255029e 0x1543a3405b81de 0x15400e871480ab 0x2f608080d880ab)) (q (w 0x37e00e81450e05 0x140400e85d90e11 0x140444d40e580aa 0x42628088cd0e46) (w 0x424096c19114f1 0x39602a80e50156 0x7410283c10ea1 0x6bc07283ed061e)))) (q (q (q (w 0x22a072c0df075e 0x1034084c14d00e2 0x6bc07280ab14f6 0x39602a83af01c6) (w 0x9a40a2c8cd0e01 0x5120a5c575011e 0x52e02a814b0346 0x5a600e894d0e11)) (q (w 0x103410283c10085 0x52c0b484930766 0x10e1b7805501c6 0x1544a681770ee5) (w 0x2ac09680430156 0x29c04540438086 0x10c1ca81a9007e 0xfe06f80e301ca))) (q (q (w 0x1b1413480c30005 0x43c32386cb015e 0x104c2ec84fb0362 0x15d436782db0e1a) (w 0xfc36580df00aa 0x9ec09885dc8007 0x38c03980ab0512 0x812001c03f0006)) (q (w 0x9b40b6803f817a 0x37c3e3800300b2 0x4b44a6400380aa 0x10e05580550efa) (w 0x10c044c0890f5d 0x3b42c440438e36 0xc02180a782b6 0x56c2154043803a)))))))) (q (q (q (q (q (q (q (w 0x9b40b6871b015f 0x30c02180588187 0x1b82021c003003a 0x8bc02a40c3814e) (w 0x10c001874d0f86 0x30c0018149014e 0x44c02440038006 0x14041d78579081a)) (q (w 0xb640c8849c8087 0x25c077825504f2 0x74381804300b2 0x10e00180550e96) (w 0xd2c2a4842d0e85 0x1261b780e101d6 0xee405d81130211 0x1d0a061c04905b6))) (q (q (w 0x1241b783fd07ca 0x44c061873b072a 0x16e089805a8093 0x74381804900b2) (w 0x29c02a874d0086 0x9bc28081448087 0x8c02c805b003a 0x12602a80030086)) (q (w 0x9e40a78191003d 0x1f0c38d80ef03ae 0x740038059012e 0x8c02c80af0092) (w 0xa1200fc0030086 0xb41e683df016a 0xb604b8119029a 0x21f407b80d912c1)))) (q (q (q (w 0x1a0c47f81d30176 0x1a0c47f81d3005a 0x25c1b782110e12 0x124c16e8318805b) (w 0x23344c4898b0a1a 0xb4047875f10fe 0x25c1088709009e 0xdbc2a88059015e)) (q (w 0x8c00e86830c9e 0xa3c1d5811300aa 0x164057801f00b6 0x7e00180430046) (w 0xdc3a580810629 0x143c0cf889a805b 0xf941e082ea8087 0x10c39d81970e86))) (q (q (w 0x1d0a021c0590242 0x7438180ef03da 0x7c0168043012e 0x29c3a6402d80aa) (w 0x177c384402d805a 0x1eb2021c01d04de 0x1df2024c19f0bbe 0x3bc0f68049015e)) (q (w 0x16404b819f0086 0x8bc13740438002 0x2bc3d7404980aa 0x164021804902e2) (w 0x7c17380070002 0x10e016800300aa 0x1c6c07781ed0f5d 0x16404b80430062))))) (q (q (q (q (w 0xb9c003801d0002 0xc02a801f005a 0xb605786e0803f 0x25c07781ed0dad) (w 0x19fc00e81a10d8a 0x10b2001c003003e 0x7e081874303de 0xf04021c229081d)) (q (w 0x77c07f404982b6 0xf9c1448875023a 0xeda02dc743027e 0x152040c423018e) (w 0xc6c517409794f6 0xf7c0c3840b0106 0x10343a183c10406 0x20402c874b012e))) (q (q (w 0x2d6001805b0d0e 0x9606280250695 0x49a061c5490859 0xfc4062c40f0106) (w 0xf7c0fe80c30696 0x2d43a180c38782 0x16c343808100b2 0x21439d40b58006)) (q (w 0x3dc05d887d018f 0x1d0c1e080d903da 0xdbc3a58097081a 0x1a1c0408059016a) (w 0x40a02dc00300b6 0xf9c216804903de 0x312040c15b0e86 0x10b41f281ef0206)))) (q (q (q (w 0x226c39d87430782 0x42c282819f0102 0x206018874b02b6 0xf7c0c382fb01b5) (w 0x9843a183c10406 0x56c0408059035a 0x154001805b0e9a 0x2062fe805880b7)) (q (w 0xde41fb81ef0c75 0x7438d8049085a 0xc10283e70102 0x1fe402c408180b6) (w 0x56c1d5815b055e 0x20602d80030102 0x16402d85fd0005 0x9ac01a87ae812f))) (q (q (w 0x165c1fb8842806b 0xf0414e87350092 0xd601a894707ce 0x1140d781410f5d) (w 0x16c0018097006a 0xecc09a89d0806b 0x17f44a3877d05b6 0x5c2fe808900aa)) (q (w 0xc01a815b06de 0x1c040805900b6 0xd602d80590002 0x2624131403f807e) (w 0xd40c2803e8093 0x941e88146807f 0x1a012c08b0736 0x4343d6408186f6)))))) (q (q (q (q (q (w 0x25e0b082b70113 0x1c04b81210049 0x16c01a803f0102 0x58400340258006) (w 0x16c01f802503c2 0x58404440258006 0x204012836f0d3a 0xd401f8003056e)) (q (w 0xa744eb402580b6 0x10ac040c1610e6a 0x1f0c06187ae8113 0xd4001842b0112) (w 0xfc012800700b6 0xdbc04087c2806b 0x16c001803502b6 0x9601f8025000e))) (q (q (w 0xd61fb815312e1 0x17f402c80bd0dad 0xfe01286c90006 0x161c04380350b11) (w 0x9401f86e102b6 0x9fc06186d6806b 0x19fc0d080551182 0x1b2400182b7006a)) (q (w 0x230413f403f804a 0x15415b803f06de 0xb401286c90006 0x9401a867f0342) (w 0x943e386c88007 0x4f2016c0550006 0x161c2f4813309ce 0xb4370803102b6)))) (q (q (q (w 0x7e2001c003004a 0x14041c340258242 0xd60e4813e805b 0x143c2bc403f8006) (w 0x29c052803e80b7 0x7ec2d881948103 0xf04523873b07ca 0x1c0c016874b0e86)) (q (w 0x7c3a6402d819e 0xfc0408059005a 0x7c200fc00300aa 0x1940ca809b0142) (w 0x4cc0ee835f1146 0xa1c00f858509ce 0x10b4045801d0e06 0x1d3401887430782))) (q (q (w 0xc02a8059005a 0x1aa00fc081007e 0xc016c13f050e 0xb402c401f803e) (w 0x56c3a6850f064e 0x15401f8081003e 0x48409c401f8006 0xfe0318006805b)) (q (w 0xc00f80590002 0x1ae143816480cb 0x1404020836f0049 0xc0e4814509ea) (w 0x9600f801d00aa 0x9400f87c700a9 0x7c035871a803f 0x2bc0328003003a))))) (q (q (q (q (w 0x27c4380400380ca 0x7400a8702803f 0x5cc453871c804b 0x206001874d00cb) (w 0x9ec05181311031 0xc4415b82230156 0xa2404682db0e46 0x1a1400a81c505ce)) (q (w 0x24453b4087838a 0xa240c887cf00ee 0x1ffc16140778f02 0x21c0d58077048a) (w 0x1640018055002a 0x2dc12540778102 0x1dc370867f002a 0x1de04080590006))) (q (q (w 0xa243e6809501a5 0x440e286850832 0x54001408780b2 0x1cd431a807c8113) (w 0x1dc00180870356 0xec43a140778102 0x4fc03ec28901d2 0x98a040c0770d0e)) (q (w 0x29144be89890bae 0x193c047897313f2 0xc02a801d0e0a 0x61403b40818102) (w 0xefa040c0070102 0x21e1d782fd0686 0x20434f81850755 0x614039808180ee)))) (q (q (q (w 0x1ce03b80810cfe 0x492032c0650005 0x12203bc0c901ba 0x25f44fc8a451316) (w 0x74382808f10fe 0x952024c16b0bee 0x48c206857702aa 0x8c41278039058a)) (q (w 0x13c47f89450222 0x64402a82e702d6 0x794395408184f2 0x140414f87330e46) (w 0x5ac162816b092e 0x3bc13c81910102 0x16400180550092 0x12603980650002))) (q (q (w 0x19402480e70005 0x95451280f48093 0x48c045840d00e2 0x44411c823f0072) (w 0x5ac187804f128a 0xc037819101de 0x185c2ff801a8073 0x11bc0f9898d0712)) (q (w 0x95200dc16b0002 0xe400d840d1176 0x644001849709ea 0x7438d80ef04f2) (w 0x9e40c8880500aa 0x1c6c08381ab01de 0xb2a00dc74d003a 0x5ac00d82450ffe))))))) (q (q (q (q (q (q (w 0x124039874d0006 0xc31a87348037 0x6e00d80490e9a 0x6c00e81510d89) (w 0x6e0018073020e 0x261c2c4818b0b0d 0x43c09f40398e96 0xa2414d40498d0e)) (q (w 0x272032c13f0d0e 0xb440a180ff0576 0x100c0458101025e 0xa2409085970456) (w 0x14143a589870b0a 0x4fc1d7896309ea 0xc343804900ca 0x8aa024c01b00aa))) (q (q (w 0xae015859714b2 0x4fc024807d00b1 0x11743a140498d0e 0x16240da84d880cb) (w 0x224024406f8b0e 0x43c0034071875e 0x76c0d7815900e2 0x12400d8003075e)) (q (w 0x344065820480e3 0x22d203ec16f00e7 0x2060018251020a 0x22622181290c75) (w 0x16644f48585003a 0x1f4040826f0182 0x1c402c80490006 0x11c1a540818036)))) (q (q (q (w 0x9e40a9815d044e 0x34407782550b16 0x61400340478052 0x1c603880590102) (w 0x20609081970e7d 0x6c001807d0029 0x91400181670092 0x161a03ec04900e2)) (q (w 0x2360d78599115e 0xebc0778a6705c9 0x1242ba822f011a 0x1f402a8071033e) (w 0x12403881150036 0x2fc10e40498006 0x7fc1d38243092e 0x1c0c3a1809909ea))) (q (q (w 0x15402480590be6 0xc02c89590036 0xca44da40718092 0x47c13c407d93ce) (w 0x1f438180ef04aa 0x3442c584f503fe 0x229422980c680fb 0xf2046c16302fa)) (q (w 0x157c119815704a6 0xe042f188810222 0x1d0c042873b009e 0x162c27a81ff08ba) (w 0x58c3a1808d081a 0x15400d807100fa 0xc4c780490006 0x76c3a5403d8092))))) (q (q (q (q (w 0x1614044806e809f 0x9bc060859913d2 0x11c31a873280df 0x402c806f03b6) (w 0xc01e804f003a 0xd1a01ec0490036 0x11741a5404f8806 0x48414c80810b2e)) (q (w 0xe4448873b0e86 0x165a01cc9870e96 0x1d2c3b6812100ca 0x15240154065930e) (w 0x164032858501aa 0xae3a589870072 0x3442c584f512c5 0xac000811500b2))) (q (q (w 0x154024803d12da 0x1b12000c01b0006 0x433f801d0496 0xe612680a88057) (w 0x17a428d804f12e1 0x9fc2cc85870b12 0xe636480150072 0x19fc00e81850d89)) (q (w 0x161c2f48240807b 0xf401c40498c0e 0x6c001867f0056 0x2284363402b8002) (w 0x1b140d0801b008e 0x4364802b003a 0x1b2403c86c68073 0x9fc2cc8048807b)))) (q (q (q (w 0xac0d08039007a 0x6001801b0002 0xfc000401b806a 0x5ac04782c48057) (w 0xac00180010392 0x82c01d402b8036 0x164c46940358126 0x21c403b818d006a)) (q (w 0x125c24a819105b2 0x54c1a583a30ae6 0xa42c5858909ea 0x154031802701a2) (w 0xa600d802b0002 0xa40e48635003d 0x6c000800300aa 0x7e03180008037))) (q (q (w 0x15402c841900b5 0xa407789788053 0x14143a6801d0e06 0xa602a80030036) (w 0xae05985070d05 0x6440e18219010d 0x3bc13c8175006b 0x7401580cd051a)) (q (w 0x4001801f0052 0x1602014c0550036 0x143c02c84190276 0x1d40ca402b8e9a) (w 0xac0778287103a 0xc02a801d0e06 0x401480410036 0x3bc01a82788057)))))) (q (q (q (q (q (w 0x1c6c0ec812105c6 0x7c3e3828d003a 0x15401480410056 0x5200fc01b0002) (w 0x43c001801f00e6 0xa600081e31242 0xae00a859902f1 0x7412689950d05)) (q (w 0x40f1802b04fe 0xc014801f0036 0x7c0358026803f 0xba00fc0290002) (w 0xa1c29288ad1056 0x74381801b0002 0xd4400d401f803e 0x22a013c003003e))) (q (q (w 0x104090859900be 0xaf420f85808053 0xc014874d0a1e 0x9c00f801b0002) (w 0x2564343402980aa 0x4ac2b9402b910a 0x1d0c1d083e105da 0xac02c801d0e06)) (q (w 0xac10d874c8057 0x6c00080030052 0x182014c027003e 0xb4525839d013e) (w 0x4840ec85990616 0xaf446e402b8082 0x74381802b0e9a 0xa400f801b0002)))) (q (q (q (w 0x9c2015c003004e 0x1a1c44a80590a0a 0xac442801d0e06 0x7c01380290e76) (w 0xc02a80010036 0xe1c6804a8003 0x58c20f88a50e75 0x6e073874b01ce)) (q (w 0x15cc0fb83a50331 0x3c090811714b2 0x81200fc0010032 0x9e000801914b2) (w 0xa600088090441 0x2015c4ad0001 0x3c4000402d8a62 0xd60dd8000805f))) (q (q (w 0x201cc1cd0001 0x4dc000403b8a3e 0xfe4478000807b 0x2020c9690001) (w 0x27f400040478526 0x12e03380008093 0x2027c2f70001 0x14000405581f6)) (q (w 0x3e0078000800b 0x202dc2350001 0xa9c000405f833a 0x6600c800080c3) (w 0x2032c0f30001 0x3400040678396 0x1a60348000801b 0x2035c2d50001))))) (q (q (q (q (w 0xb04000406f9456 0x17602e800080e3 0x2036c06d0001 0xcd40004073837a) (w 0x26004800080eb 0x203bc2070001 0x6dc000407984b2 0x6029800080fb)) (q (w 0x174029c21900e1 0x21614381508103 0xa6042802904e5 0x1f602f807d0101) (w 0x13c1a5802f0055 0xf403582fc805f 0x6c001403d805e 0x14a001c07d0052))) (q (q (w 0x6e01082790072 0xba010c0190529 0xa1c0364029809a 0xd407c818e805f) (w 0x201cc1df0032 0xc01c81ef14b2 0xd40ef8029003e 0x6c00380190042)) (q (w 0x2401e4001830a 0x1a7c03f80328007 0x7c01080030f86 0x40df80190e9a) (w 0x1dac0154001804e 0xe0402b824905b2 0x6e03580708007 0x7e016803b0695)))) (q (q (q (w 0x162c020802d0695 0xa600c8a58804f 0x4010801f0035 0x2c2000c029040a) (w 0x57c025401b80de 0x1e403b807506c2 0xe9c03840218032 0xae202812e8053)) (q (w 0x5ea019c2f10e05 0xd600c812106de 0xe5402a800d0025 0x484007836f006a) (w 0x2ec025400d8032 0xb601680ac8027 0x1b1438182b3128d 0xfdc1e88042806b))) (q (q (w 0x68433f403982b6 0x16400e80328077 0x170416140338002 0x4008800d14aa) (w 0x7438d870300c6 0x16c4b040118066 0x7740178525050e 0x9e403d871c805f)) (q (w 0xf600080590012 0x402c802302e5 0x1c72021c011005e 0x164011803d00a2) (w 0x10c0d5800d002e 0x4408780010022 0x1644ac80068047 0x8c021c001007b))))))))) (q (q (q (q (w 0x15e401f87f88097 0x62400480130846 0x108c025800d002e 0x8c000801900b2) (w 0x2600081ab0022 0x209a006c28900e5 0xb4c08b40138512 0x62400b403f84ba)) (q (w 0x484007803e8097 0x34009804b0032 0x402c823d0846 0x4c024865a801b) (w 0x24006823d0512 0x29a004c0110046 0x360048001004a 0x1c0c00a815b00cd))) (q (q (w 0x3e004801d0002 0x1c0c00a80350089 0x3c006801d0002 0x36004803300c6) (w 0x10a2007c063005d 0x1622008c04709f2 0x141bf40138036 0x104100830701f2)) (q (w 0x1dc0388019004e 0xb64030401580ba 0x5420685830766 0x17c003800b0026) (w 0x4004800d00b2 0xc1a009c00d021e 0xa240138049104e 0x1c4000802b0086)))) (q (q (q (w 0x34004805d00ca 0xa0c1ed40138026 0x16c10a83c107ca 0x1200ac001034e) (w 0x6e53c811b01fa 0x6c06b80390759 0x4c00a83ed00d2 0x3400480710002)) (q (w 0xdc42280028027 0x400b80190042 0xec05c8011014e 0x402c810f000e) (w 0x209c0024003801e 0x1bac1f9400f84e6 0x6453c801b000a 0x1c40098003007a))) (q (q (w 0x160008009001a 0x106c00280bb076d 0x4c001800100b2 0xe7a001c009001a) (w 0x10241fa840b0106 0xb42c2801f0052 0x4009803102b6 0x1600180090032)) (q (w 0x40c0f7842d034d 0x1c005815b000a 0x600480030002 0x40388289001d) (w 0x1a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h52 h59 h60 h64 h89 h91 h94 h95 h122 h125 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2369356 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1028,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3641⟩,⟨(R u7 Z314 7),(R u91 Z1375 91),Z2487,Z3941⟩,⟨(R u91 Z529 91),Z1761,Z2764,(R Z4018 u93 93)⟩,⟨(R u1 Z817 1),Z2028,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4115⟩⟩,⟨⟨(R u1 Z45 1),Z1108,Z2346,Z3745⟩,⟨(R u71 Z368 71),Z1505,Z2577,Z3960⟩,⟨Z599,Z1865,Z2786,(R Z4052 u93 93)⟩,⟨Z878,(R u121 Z2093 121),(R (R Z3316 u96 96) u124 124),(R Z4135 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1189,Z2371,Z3896⟩,⟨Z446,Z1620,(R Z2645 u123 123),Z3978⟩,⟨Z696,(R u101 Z1895 101),Z2806,(R Z4070 u96 96)⟩,⟨Z903,Z2154,Z3380,(R Z4160 u51 51)⟩⟩,⟨⟨Z186,(R (R Z1232 u87 87) u96 96),Z2435,Z3921⟩,⟨Z478,Z1729,(R u37 Z2710 37),Z3997⟩,⟨Z770,(R u101 Z1936 101),Z2896,(R Z4093 u51 51)⟩,⟨(R Z966 u87 87),Z2251,Z3475,(R Z966 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1070 u69 69) u87 87) u93 93),(R u101 Z2313 101),Z3663⟩,⟨(R u71 Z319 71),(R u91 Z1423 91),(R u121 Z2525 121),Z3946⟩,⟨Z551,Z1813,Z2768,Z4022⟩,⟨(R u65 Z843 65),Z2034,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4119⟩⟩,⟨⟨(R u65 Z66 65),(R Z1126 u94 94),Z2354,Z3756⟩,⟨(R u1 Z389 1),Z1509,(R Z2589 u122 122),(R Z3965 u96 96)⟩,⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z1869,Z2792,(R Z4056 u93 93)⟩,⟨Z884,(R u121 Z2106 121),Z3321,(R Z4141 u43 43)⟩⟩,⟨⟨Z155,Z1195,Z2375,Z3900⟩,⟨Z454,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2677,(R Z3984 u96 96)⟩,⟨(R Z702 u94 94),(R u101 Z1901 101),(R u127 Z2834 127),(R (R Z4074 u51 51) u96 96)⟩,⟨Z907,(R Z2167 u122 122),Z3386,Z907⟩⟩,⟨⟨Z247,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3925⟩,⟨Z482,Z1737,(R u101 Z2732 101),Z4003⟩,⟨Z776,(R u101 Z1940 101),Z2908,Z4099⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2258,Z3500,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1083,Z2332,Z3670⟩,⟨(R u7 Z342 7),(R (R (R (R Z1469 u25 25) u31 31) u61 61) u157 157),Z2541,Z3950⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1831,Z2773,(R Z4026 u43 43)⟩,⟨Z864,Z2051,(R u127 (R u95 Z3246 95) 127),(R Z4123 u51 51)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1135 7),Z2361,Z3818⟩,⟨(R u65 Z415 65),Z1513,Z2621,Z3969⟩,⟨Z664,(R u37 Z1876 37),Z2796,(R (R Z4060 u51 51) u93 93)⟩,⟨Z891,Z2135,Z3325,Z4147⟩⟩,⟨⟨Z162,Z1200,Z2380,Z3904⟩,⟨Z460,(R u101 (R u65 Z1692 65) 101),Z2685,Z3988⟩,⟨(R u7 Z710 7),(R u37 Z1907 37),Z2859,Z4085⟩,⟨Z915,Z2198,Z3413,Z915⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2462,(R Z3929 u51 51)⟩,⟨Z486,Z1752,(R u101 Z2745 101),Z4007⟩,⟨Z795,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),Z4105⟩,⟨Z1017,Z2267,Z3550,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1097 u150 150),Z2341,Z3694⟩,⟨(R u71 Z364 71),Z1501,(R (R (R Z2564 u49 49) u52 52) u178 178),Z3954⟩,⟨Z594,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2780,Z4030⟩,⟨Z873,Z2056,(R u127 Z3292 127),Z4129⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,Z2367,Z3854⟩,⟨(R Z436 u89 89),Z1518,Z2636,Z3973⟩,⟨Z683,(R u37 (R Z1888 u5 5) 37),Z2800,(R Z4066 u96 96)⟩,⟨Z897,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3352,(R Z4153 u51 51)⟩⟩,⟨⟨Z180,Z1220,(R u127 Z2411 127),(R Z3910 u96 96)⟩,⟨Z470,Z1712,(R Z2697 u124 124),Z3992⟩,⟨Z758,(R u37 Z1915 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4089⟩,⟨(R u91 Z945 91),(R Z2220 u123 123),Z3427,(R u91 Z945 91)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2483,Z3935⟩,⟨Z494,Z1756,Z2755,Z4011⟩,⟨(R (R Z805 u79 79) u96 96),(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4109 u51 51)⟩,⟨Z1021,(R Z2275 u124 124),Z3613,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1034,(R u101 Z2304 101),Z3644⟩,⟨(R u7 Z315 7),(R u95 (R u91 Z1384 91) 95),(R u121 Z2516 121),Z3942⟩,⟨(R u91 Z535 91),Z1765,Z2765,(R Z4019 u96 96)⟩,⟨(R u1 Z823 1),Z2029,Z3198,(R Z4116 u43 43)⟩⟩,⟨⟨(R u65 Z63 65),Z1121,Z2348,Z3746⟩,⟨(R u71 Z369 71),Z1506,Z2579,Z3961⟩,⟨Z618,Z1866,Z2788,(R Z4053 u93 93)⟩,⟨Z879,(R u121 Z2096 121),Z3317,Z4136⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1191,Z2372,Z3897⟩,⟨Z450,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2646 u123 123),Z3980⟩,⟨(R Z699 u94 94),(R u101 Z1896 101),Z2810,(R (R Z4071 u43 43) u96 96)⟩,⟨Z904,Z2161,Z3382,Z4163⟩⟩,⟨⟨Z187,(R (R Z1233 u87 87) u96 96),Z2439,Z3922⟩,⟨Z479,Z1732,(R u37 Z2716 37),Z3999⟩,⟨Z771,(R u101 Z1937 101),Z2903,(R Z4094 u51 51)⟩,⟨Z970,Z2253,Z3488,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z2325 u125 125),Z3665⟩,⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R u91 Z1428 91),(R u121 Z2529 121),Z3947⟩,⟨Z557,Z1814,Z2769,Z4023⟩,⟨(R u65 Z847 65),Z2035,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4120⟩⟩,⟨⟨(R u65 Z67 65),(R Z1127 u94 94),Z2356,Z3810⟩,⟨(R u1 Z392 1),Z1510,(R Z2591 u122 122),Z3966⟩,⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z1870,Z2793,(R (R Z4057 u43 43) u93 93)⟩,⟨Z885,(R u121 Z2109 121),Z3322,(R (R Z4142 u43 43) u51 51)⟩⟩,⟨⟨Z158,Z1196,Z2376,Z3901⟩,⟨Z455,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2679,Z3985⟩,⟨(R Z703 u94 94),(R u101 (R Z1904 u69 69) 101),(R u127 Z2837 127),(R Z4075 u96 96)⟩,⟨Z908,(R Z2168 u122 122),Z3388,Z908⟩⟩,⟨⟨Z264,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩,⟨Z483,Z1749,(R u101 Z2736 101),Z4004⟩,⟨Z777,(R u101 Z1941 101),Z2909,Z4100⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2260,Z3501,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1087,Z2335,Z3689⟩,⟨(R u7 Z343 7),(R (R (R (R Z1470 u25 25) u31 31) u61 61) u157 157),Z2560,Z3951⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2776,Z4027⟩,⟨Z865,Z2053,(R u127 (R u95 Z3247 95) 127),Z4124⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1139 7),Z2362,Z3823⟩,⟨(R u65 Z418 65),Z1514,Z2623,Z3970⟩,⟨Z668,(R u37 Z1879 37),Z2797,(R Z4061 u93 93)⟩,⟨Z892,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3327,(R Z4148 u51 51)⟩⟩,⟨⟨Z163,Z1201,Z2382,(R Z3907 u93 93)⟩,⟨Z461,(R u101 (R u65 Z1698 65) 101),Z2686,Z3989⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),Z2869,Z4086⟩,⟨Z917,Z2214,Z3417,Z917⟩⟩,⟨⟨Z288,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2463,(R Z3930 u51 51)⟩,⟨Z487,Z1753,(R Z2748 u125 125),Z4008⟩,⟨Z797,(R u37 (R u7 Z1974 7) 37),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R Z4106 u43 43)⟩,⟨Z1018,(R Z2270 u124 124),Z3551,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1098 u150 150),Z2342,Z3696⟩,⟨(R u71 Z365 71),Z1502,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),(R Z3955 u51 51)⟩,⟨Z595,Z1845,Z2781,Z4032⟩,⟨Z875,Z2057,(R u127 Z3293 127),(R Z4132 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1183,Z2368,Z3866⟩,⟨Z440,Z1519,(R Z2641 u123 123),Z3974⟩,⟨Z687,(R u101 Z1889 101),Z2801,(R Z4067 u96 96)⟩,⟨Z899,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3353,Z4154⟩⟩,⟨⟨Z183,Z1221,(R u127 Z2414 127),Z3914⟩,⟨Z472,Z1726,(R Z2699 u124 124),Z3993⟩,⟨Z764,(R u101 Z1932 101),(R (R Z2882 u52 52) u184 184),Z4090⟩,⟨Z947,(R Z2221 u123 123),Z3443,Z947⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1340 u94 94) u122 122),Z2484,Z3936⟩,⟨(R (R Z519 u27 27) u43 43),Z1758,Z2758,(R Z4012 u51 51)⟩,⟨(R (R Z809 u79 79) u96 96),(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4110⟩,⟨Z1022,Z2276,Z3632,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1041,(R u101 Z2307 101),Z3651⟩,⟨(R u7 Z316 7),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u121 Z2519 121),(R Z3944 u93 93)⟩,⟨(R Z541 u79 79),(R (R Z1791 u43 43) u51 51),Z2766,Z4020⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),Z2031,(R (R Z3205 u122 122) u125 125),(R Z4117 u43 43)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1123 u94 94),Z2349,Z3752⟩,⟨(R u71 Z370 71),Z1507,Z2586,Z3962⟩,⟨(R Z621 u5 5),Z1867,Z2790,(R Z4054 u93 93)⟩,⟨Z880,(R u121 Z2100 121),Z3318,Z4138⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1193,Z2373,Z3898⟩,⟨Z452,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2674,Z3981⟩,⟨Z700,(R u101 Z1898 101),(R (R Z2832 u51 51) u63 63),(R Z4072 u96 96)⟩,⟨Z905,(R Z2164 u122 122),Z3384,Z905⟩⟩,⟨⟨Z188,Z1288,Z2444,(R Z3923 u43 43)⟩,⟨Z480,Z1734,(R (R (R Z2722 u49 49) u61 61) u181 181),(R Z4001 u93 93)⟩,⟨Z774,(R u101 Z1938 101),Z2906,Z4095⟩,⟨Z976,Z2254,Z3491,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1075 u69 69) u87 87) u93 93),Z2329,Z3666⟩,⟨Z334,Z1434,(R u121 Z2532 121),Z3948⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1817,Z2770,Z4024⟩,⟨(R u65 Z856 65),Z2049,(R (R Z3210 u94 94) u122 122),Z4121⟩⟩,⟨⟨(R u65 Z68 65),(R Z1128 u94 94),Z2358,Z3813⟩,⟨(R u1 Z398 1),Z1511,(R Z2592 u122 122),Z3967⟩,⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R u37 Z1873 37),Z2794,(R Z4058 u93 93)⟩,⟨Z887,Z2112,Z3323,(R Z4143 u43 43)⟩⟩,⟨⟨Z160,Z1197,Z2377,Z3902⟩,⟨Z456,(R u37 (R u1 Z1666 1) 37),Z2680,Z3986⟩,⟨(R Z704 u94 94),Z1905,(R u127 Z2843 127),(R Z4077 u96 96)⟩,⟨Z910,(R Z2169 u122 122),Z3390,Z910⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3927⟩,⟨Z484,Z1750,(R u101 Z2738 101),Z4005⟩,⟨Z778,(R u37 (R u7 Z1962 7) 37),Z2910,Z4103⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2262,Z3506,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1091,Z2339,Z3690⟩,⟨(R u7 Z344 7),(R (R (R Z1472 u25 25) u61 61) u157 157),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),(R Z3952 u43 43)⟩,⟨Z591,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2777,Z4028⟩,⟨Z866,Z2054,(R u127 (R u95 Z3257 95) 127),Z4125⟩⟩,⟨⟨Z87,(R u7 Z1145 7),Z2365,Z3824⟩,⟨(R u65 Z424 65),Z1515,Z2624,Z3971⟩,⟨Z671,(R u37 Z1880 37),Z2798,(R Z4063 u93 93)⟩,⟨Z894,(R (R (R Z2139 u41 41) u44 44) u170 170),Z3328,Z4149⟩⟩,⟨⟨Z164,Z1202,Z2386,(R Z3908 u93 93)⟩,⟨Z462,(R u101 (R u65 Z1703 65) 101),Z2689,Z3990⟩,⟨(R u7 Z720 7),(R u37 Z1910 37),Z2875,(R Z4087 u43 43)⟩,⟨Z918,(R Z2217 u123 123),Z3424,Z918⟩⟩,⟨⟨Z293,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2479,Z3931⟩,⟨Z488,Z1754,Z2753,(R Z4009 u43 43)⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),Z3158,Z4107⟩,⟨Z1019,(R Z2273 u124 124),Z3598,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1099 u150 150),Z2343,Z3742⟩,⟨(R u71 Z366 71),Z1503,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3956⟩,⟨Z596,Z1846,Z2783,(R (R Z4050 u93 93) u96 96)⟩,⟨Z876,Z2059,(R u127 Z3298 127),Z4133⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1184,Z2369,Z3868⟩,⟨Z443,Z1520,(R Z2642 u123 123),(R Z3975 u51 51)⟩,⟨Z689,(R u101 Z1891 101),Z2802,(R Z4068 u96 96)⟩,⟨Z901,Z2144,Z3359,Z4156⟩⟩,⟨⟨Z184,Z1224,(R u127 Z2420 127),Z3919⟩,⟨Z473,Z1727,Z2700,(R Z3994 u51 51)⟩,⟨Z765,(R u101 Z1933 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4091⟩,⟨(R u91 Z952 91),(R Z2222 u123 123),Z3469,(R u91 Z952 91)⟩⟩,⟨⟨(R u7 Z306 7),(R u95 (R u91 Z1372 91) 95),Z2485,Z3939⟩,⟨(R u91 Z522 91),Z1759,Z2760,Z4013⟩,⟨Z811,Z2011,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4112⟩,⟨Z1023,(R u37 Z2278 37),Z3633,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1056,(R u101 Z2311 101),Z3661⟩,⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1422 91),(R u121 Z2523 121),(R Z3945 u96 96)⟩,⟨Z546,Z1799,Z2767,Z4021⟩,⟨(R u65 Z840 65),Z2033,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4118⟩⟩,⟨⟨(R u65 Z65 65),(R Z1124 u94 94),Z2353,Z3754⟩,⟨Z386,Z1508,(R Z2588 u122 122),(R Z3964 u93 93)⟩,⟨Z632,Z1868,Z2791,(R Z4055 u93 93)⟩,⟨Z882,(R u121 Z2102 121),Z3319,(R Z4140 u43 43)⟩⟩,⟨⟨Z141,Z1194,Z2374,Z3899⟩,⟨Z453,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2676,(R Z3983 u93 93)⟩,⟨(R Z701 u94 94),(R u101 Z1899 101),Z2833,(R Z4073 u96 96)⟩,⟨Z906,(R Z2166 u122 122),Z3385,Z906⟩⟩,⟨⟨Z189,Z1305,Z2450,(R Z3924 u43 43)⟩,⟨Z481,Z1735,(R u101 Z2729 101),(R Z4002 u96 96)⟩,⟨Z775,(R u101 Z1939 101),Z2907,Z4096⟩,⟨Z982,Z2256,Z3495,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,Z2330,Z3668⟩,⟨(R u7 Z341 7),(R (R Z1446 u96 96) u124 124),Z2537,Z3949⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1818,Z2771,Z4025⟩,⟨(R Z859 u89 89),Z2050,(R u127 Z3245 127),(R Z4122 u51 51)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1132 7),Z2359,Z3816⟩,⟨(R (R (R Z410 u25 25) u41 41) u137 137),Z1512,(R Z2593 u122 122),Z3968⟩,⟨Z652,(R u37 Z1875 37),Z2795,(R Z4059 u93 93)⟩,⟨Z889,Z2117,Z3324,(R Z4145 u43 43)⟩⟩,⟨⟨Z161,Z1199,Z2379,Z3903⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),Z2683,Z3987⟩,⟨(R u7 Z707 7),(R u37 Z1906 37),(R Z2855 u87 87),Z4083⟩,⟨Z913,Z2197,Z3412,Z913⟩⟩,⟨⟨Z286,(R (R (R Z1313 u25 25) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3928⟩,⟨Z485,Z1751,(R u101 Z2742 101),Z4006⟩,⟨Z782,(R u37 (R u7 Z1971 7) 37),Z2911,Z4104⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2264,Z3545,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1094,Z2340,Z3691⟩,⟨(R u71 Z362 71),(R (R (R (R Z1473 u25 25) u31 31) u61 61) u157 157),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3953⟩,⟨Z593,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2778,(R Z4029 u51 51)⟩,⟨Z868,Z2055,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4128⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1148 7),Z2366,Z3825⟩,⟨(R u65 Z431 65),Z1516,Z2632,(R Z3972 u43 43)⟩,⟨Z682,(R u37 Z1885 37),Z2799,(R Z4065 u96 96)⟩,⟨Z895,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3351,Z4151⟩⟩,⟨⟨Z179,Z1206,(R (R Z2408 u43 43) u63 63),(R Z3909 u96 96)⟩,⟨Z469,(R u101 (R u65 Z1704 65) 101),Z2692,(R Z3991 u43 43)⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4088 u43 43)⟩,⟨(R (R Z943 u27 27) u51 51),(R Z2219 u123 123),Z3425,(R (R Z943 u27 27) u51 51)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1338 u89 89) u122 122),Z2482,Z3932⟩,⟨Z493,Z1755,Z2754,Z4010⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),Z3178,Z4108⟩,⟨Z1020,(R Z2274 u124 124),Z3604,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1102 u150 150),Z2345,Z3743⟩,⟨(R u71 Z367 71),Z1504,Z2573,Z3958⟩,⟨Z597,Z1858,Z2784,(R Z4051 u93 93)⟩,⟨Z877,Z2060,Z3304,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1187,Z2370,Z3895⟩,⟨Z444,Z1526,(R Z2644 u123 123),Z3976⟩,⟨Z693,(R u101 Z1892 101),Z2805,(R Z4069 u96 96)⟩,⟨Z902,Z2150,Z3372,(R Z4158 u51 51)⟩⟩,⟨⟨Z185,Z1227,(R Z2430 u79 79),Z3920⟩,⟨Z476,Z1728,(R u37 Z2703 37),Z3995⟩,⟨Z768,(R u101 Z1934 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4092⟩,⟨(R u91 Z958 91),Z2250,Z3470,(R u91 Z958 91)⟩⟩,⟨⟨(R u7 Z311 7),(R u95 (R u91 Z1373 91) 95),Z2486,Z3940⟩,⟨Z523,Z1760,Z2762,Z4015⟩,⟨(R u1 Z814 1),Z2025,(R (R (R Z3183 u58 58) u61 61) u190 190),Z4114⟩,⟨Z1025,(R u37 Z2285 37),Z3635,Z1025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
