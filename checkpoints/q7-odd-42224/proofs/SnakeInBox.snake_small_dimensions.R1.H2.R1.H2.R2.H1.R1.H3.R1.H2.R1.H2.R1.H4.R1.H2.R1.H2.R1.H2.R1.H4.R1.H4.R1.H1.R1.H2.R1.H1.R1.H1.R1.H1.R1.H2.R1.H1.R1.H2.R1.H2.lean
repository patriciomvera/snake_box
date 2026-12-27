import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1717922 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14228652116) (lf 286725) (lf 286725)) (lf 31338833174565) (lf 1761367) (lf 3522845)) (node (lf 927837191354318982) (lf 106114751766673) (lf 69825498701855) (lf 3359067)) (node (lf 47832446984211) (lf 68723570860085) (lf 59930565189677) (lf 1572871)) (node (lf 14966841503) (lf 180325276237832) (lf 17114816747) (lf 14227767336))) (node (node (node (lf 10000343173) (lf 1597540) (lf 10000343173) (lf 10000343173)) (lf 129205167055019) (lf 8255168603) (lf 3326251)) (node (lf 10134659219) (lf 12550856883) (lf 53332689952801) (lf 3408231)) (node (lf 10330428900450345582600) (lf 11732412989545260630046) (lf 69826438324327) (lf 1106022)) (node (lf 123708011454621) (lf 1679437) (lf 2089087) (lf 117659287601196))) (node (node (node (lf 22541666164741) (lf 1695846) (lf 22541666164741) (lf 22541666164741)) (lf 130304007577765) (lf 53332555767885) (lf 3522871)) (node (lf 46730922074117) (lf 99517749035156) (lf 7181475939) (lf 3252619)) (node (lf 981886983952621714) (lf 140200551833759) (lf 974947) (lf 116558433779736)) (node (lf 1351717) (lf 778319) (lf 3195139) (lf 12080431156))) (node (node (node (lf 918828891648401540) (lf 15033221216) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 123709890863261) (lf 3260747)) (node (lf 117110136316053) (lf 31339772715033) (lf 13208400238163494748198) (lf 3506559)) (node (lf 990879889489035404) (lf 1630403) (lf 8523800663) (lf 116558702215196)) (node (lf 99517413499013) (lf 5704933395) (lf 3244303) (lf 12886425658)))) (node (node (node (node (lf 1335429) (lf 1572966) (lf 1335429) (lf 1335429)) (lf 10920724715757726105608) (lf 12618104422856248573974) (lf 3359011)) (node (lf 3288604689) (lf 1466419) (lf 140202833862871) (lf 3408225)) (node (lf 100615985488019) (lf 33538661785629) (lf 59930162339885) (lf 1695751)) (node (lf 53328528793625) (lf 876623) (lf 16846119099) (lf 835624))) (node (node (node (lf 11074183301) (lf 16913031292) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430763) (lf 16846135515) (lf 3326257)) (node (lf 12013756563) (lf 12550824083) (lf 12987084341976450695248) (lf 3539303)) (node (lf 10805780629) (lf 140200686117051) (lf 13503584176538449985582) (lf 17046757502)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 115457138711704186634616894) (lf 138550008840236))) (node (node (node (lf 1677860873) (lf 117661971955796) (lf 1677860873) (lf 1677860873)) (lf 1062946280693907596) (lf 68725987057693) (lf 3350935)) (node (lf 46732801187861) (lf 30239992635415) (lf 15772442787) (lf 3375485)) (node (lf 85837127663781805736280084) (lf 9371806279240076607646) (lf 1007699) (lf 10201382936)) (node (lf 55528357404707) (lf 1827023) (lf 3285391) (lf 12886392886))) (node (node (node (lf 647199) (lf 16912449636) (lf 647199) (lf 647199)) (lf 12819226795) (lf 139103053717661) (lf 3375445)) (node (lf 117110136283269) (lf 94905178115550791936065562) (lf 7315742763) (lf 10469212167)) (node (lf 2080595991) (lf 6778691653) (lf 7986667575) (lf 10469818396)) (node (lf 98967590576260) (lf 14698602707) (lf 3522835) (lf 13893058618)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 1843415) (lf 3227943)) (node (lf 11879456909) (lf 3557187603) (lf 140202699579551) (lf 3514795)) (node (lf 7895918115861830975622) (lf 1564735) (lf 15906726061) (lf 14228185172)) (node (lf 10625473221738958618640) (lf 1794253) (lf 14020102025499227422780) (lf 100067101294636))) (node (node (node (lf 188423) (lf 14228774996) (lf 188423) (lf 188423)) (lf 90673421238059478307651620) (lf 14698569883) (lf 3473717)) (node (lf 29138736029715) (lf 11363464596172608782356) (lf 12987084341976316379168) (lf 3285391)) (node (lf 32437673631771) (lf 140200686117039) (lf 1144045712696787118) (lf 98966247473176)) (node (lf 87650737709102135901454371) (lf 15906480325) (lf 140204578693311) (lf 12886376500))) (node (node (node (lf 1155085) (lf 138552693194836) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 139103322218715) (lf 3375433)) (node (lf 99516339626131) (lf 93696104730988573316399126) (lf 1603340847750594596) (lf 3473789)) (node (lf 121506840682651) (lf 106115624206496) (lf 679987) (lf 94568469331996)) (node (lf 55528357437477) (lf 6510223377) (lf 3449251) (lf 13893025846))) (node (node (node (lf 1302673) (lf 139654889193596) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 9298167940976811344028) (lf 3490133)) (node (lf 7822230220957885309060) (lf 138001260044443) (lf 16040960235) (lf 11543085063)) (node (lf 10805829783) (lf 112163408068740) (lf 8389615707) (lf 12080021544)) (node (lf 30239724216359) (lf 51132995510293) (lf 3424537) (lf 12483067962)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 1843353) (lf 3457321)) (node (lf 1204243) (lf 12282405043) (lf 1843297) (lf 3457381)) (node (lf 10330320810210796666888) (lf 69823216705583) (lf 15906480301) (lf 15033491552)) (node (lf 123708011454623) (lf 1794243) (lf 139105000063196) (lf 13087637548))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 68725987057755) (lf 3408183)) (node (lf 15944596496389) (lf 99517816152213) (lf 15101304993) (lf 3391859)) (node (lf 102815008792731) (lf 140200551866551) (lf 1941713) (lf 10201096216)) (node (lf 15235063971) (lf 8707854109071898083468) (lf 140204511576254) (lf 116560312827956))) (node (node (node (lf 95118293082253) (lf 14362132566) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 139103053766813) (lf 3490121)) (node (lf 99516339658901) (lf 104465886920854) (lf 61029808136231) (lf 3383707)) (node (lf 720662262378037388) (lf 581699) (lf 1859763) (lf 12886179868)) (node (lf 55528894341157) (lf 15101206673) (lf 3547567) (lf 12214632502))) (node (node (lf 1433735) (lf 1369121227842879504) (lf 53332690034775) (lf 3424599)) (node (lf 30238650343447) (lf 1126004372998013082) (lf 16846250155) (lf 12214255623)) (node (lf 12819095707) (lf 5436399685) (lf 17114833147) (lf 548904)) (node (lf 56628540203047) (lf 12544200348022960848916) (lf 3277083) (lf 1572931))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362869846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 12618104422856248672326) (lf 3440927)) (node (lf 1187857) (lf 12953460909) (lf 69825364451415) (lf 3391835)) (node (lf 47832447049751) (lf 33539064438813) (lf 68726792478765) (lf 1572999)) (node (lf 1318945) (lf 180325276221448) (lf 17114816731) (lf 14362001448))) (node (node (node (lf 11074084997) (lf 835651) (lf 11074084997) (lf 11074084997)) (lf 129205167022243) (lf 104576584825608357357961242) (lf 3457325)) (node (lf 10403094675) (lf 12282388643) (lf 53332555735073) (lf 3424615)) (node (lf 88520954929301) (lf 106115691405495) (lf 61030076833839) (lf 16912449543)) (node (lf 106113677861009) (lf 7315529805) (lf 70927023726687) (lf 123156845821996))) (node (node (node (lf 1677795333) (lf 16912449615) (lf 1677795333) (lf 1677795333)) (lf 130303739076749) (lf 68725987057749) (lf 3359035)) (node (lf 46732801155093) (lf 12148048020) (lf 6778806307) (lf 3449251)) (node (lf 1286173) (lf 7084410014100092207262) (lf 974931) (lf 117657945423896)) (node (lf 24741763391523) (lf 909391) (lf 3227907) (lf 138550545711156))) (node (node (node (lf 139271) (lf 138553498501216) (lf 139271) (lf 139271)) (lf 12819243183) (lf 139103322218653) (lf 3293515)) (node (lf 99516339626117) (lf 31339638497305) (lf 13208400242012120989734) (lf 3539327)) (node (lf 1302559) (lf 1728707) (lf 8523800631) (lf 117658213859356)) (node (lf 98967590576290) (lf 6107619411) (lf 3260687) (lf 12482797626)))) (node (node (node (node (lf 1597573) (lf 16913006716) (lf 1597573) (lf 1597573)) (lf 10920724719606218145800) (lf 14967038103) (lf 3391779)) (node (lf 5436088337) (lf 3691421747) (lf 140202833862815) (lf 3440993)) (node (lf 118209782145171) (lf 68723570810925) (lf 68726792233005) (lf 1105999)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 2072701) (lf 16912449576))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 14832853147) (lf 3375413)) (node (lf 7748434236364146507923) (lf 1482805) (lf 12986944728738600452128) (lf 3539307)) (node (lf 10268876937) (lf 106115691372719) (lf 17114718443) (lf 85772107743256)) (node (lf 8265006124671624741008) (lf 14832771277) (lf 115457101795695841518534718) (lf 139649520484396))) (node (node (node (lf 2751602697) (lf 123159530176596) (lf 2751602697) (lf 2751602697)) (lf 1062944631225090188) (lf 68725718556749) (lf 3547567)) (node (lf 46732801122309) (lf 93696104730989123407855654) (lf 128658095751330) (lf 3391869)) (node (lf 85837127663781805736230924) (lf 106115624206496) (lf 1007667) (lf 138548666662936)) (node (lf 55528894275619) (lf 1958095) (lf 3326211) (lf 12214362166))) (node (node (node (lf 647215) (lf 17046683748) (lf 647215) (lf 647215)) (lf 16040452267) (lf 139103053652125) (lf 3391829)) (node (lf 6641530511650192507012) (lf 105015911211163) (lf 8255299691) (lf 10470088732)) (node (lf 4228112407) (lf 5704818693) (lf 2056315) (lf 138548935098396)) (node (lf 1368103) (lf 14698569875) (lf 3277079) (lf 116560715481146)))) (node (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 1761433) (lf 3309863)) (node (lf 11879587985) (lf 3959873587) (lf 8265145767599913156766) (lf 3375461)) (node (lf 1253401) (lf 34638576148527) (lf 139104127639725) (lf 14362001415)) (node (lf 10625756950164884652048) (lf 1925325) (lf 14020088513050138345532) (lf 102266124582956))) (node (node (node (lf 319495) (lf 14362001487) (lf 319495) (lf 319495)) (lf 90673421238057828838834188) (lf 9224371956933029675162) (lf 3506485)) (node (lf 46730922074131) (lf 11363446580124630417428) (lf 123710025212065) (lf 3342703)) (node (lf 32437539397651) (lf 140200686117023) (lf 1958125) (lf 100065759117336)) (node (lf 11208532131) (lf 15906611405) (lf 140203773386943) (lf 12080144436))) (node (node (node (lf 24740957921293) (lf 139652204838996) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 123709890977949) (lf 3408201)) (node (lf 117108525670547) (lf 104465887019174) (lf 1603336999258325028) (lf 3506557)) (node (lf 121506572230805) (lf 106115624206496) (lf 13651140118577370775602) (lf 98966515908636)) (node (lf 29139809902597) (lf 12396644407632502292496) (lf 3482023) (lf 116560447045686))) (node (node (lf 1433745) (lf 1450033) (lf 9298167940976811278492) (lf 3539285)) (node (lf 1237015) (lf 855786745484361882) (lf 15906726115) (lf 11543830572)) (node (lf 12819112095) (lf 6912925767) (lf 8389615675) (lf 12214255656)) (node (lf 56628003282983) (lf 1531274456545771588) (lf 3473689) (lf 12483084346)))) (node (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 123159665344664) (lf 3506473)) (node (lf 1543675923) (lf 12550840499) (lf 53332690051153) (lf 3506533)) (node (lf 10330428900450345598996) (lf 69823216705567) (lf 139104127393965) (lf 819207)) (node (lf 106113677893785) (lf 1925315) (lf 16980590828) (lf 11543371820))) (node (node (node (lf 1368199) (lf 819279) (lf 1368199) (lf 1368199)) (lf 130304007577771) (lf 53332555816989) (lf 3424567)) (node (lf 29139004497941) (lf 12148162724) (lf 15101206689) (lf 3473779)) (node (lf 102814874558611) (lf 140200551866543) (lf 1941681) (lf 13087473688)) (node (lf 11476983971) (lf 1695823) (lf 140203706269886) (lf 117659824472116))) (node (node (node (lf 112711552868493) (lf 138552827412566) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 139103322218709) (lf 3539273)) (node (lf 117108525703317) (lf 855784546461073558) (lf 65427854647335) (lf 3408255)) (node (lf 990879889489084564) (lf 680003) (lf 1728691) (lf 10469531676)) (node (lf 55528357404677) (lf 1008921229322190992) (lf 3383707) (lf 12214648886))) (node (node (lf 1433759) (lf 106114751783085) (lf 69825498701915) (lf 3473751)) (node (lf 47830836387863) (lf 1126002723126591642) (lf 9224444023324234498218) (lf 12214919222)) (node (lf 14966579355) (lf 4765294601) (lf 16980599019) (lf 1597480)) (node (lf 88859811084653856798556166) (lf 1531274456545656852) (lf 3326235) (lf 1597632))))) (node (node (node (node (node (lf 1106053) (lf 15033958496) (lf 1106053) (lf 1106053)) (lf 10920724719606218145828) (lf 12618104422856248672278) (lf 3178785)) (node (lf 2214731785) (lf 11879686289) (lf 52232909938719) (lf 3318163)) (node (lf 84023517546408279781031942) (lf 68723570860077) (lf 68726792429645) (lf 1105987)) (node (lf 18144022470681) (lf 647245) (lf 17114816699) (lf 15033172008))) (node (node (node (lf 10000375941) (lf 1597542) (lf 10000375941) (lf 10000375941)) (lf 837765199746654370) (lf 14967087323) (lf 3522861)) (node (lf 12013707411) (lf 12282388627) (lf 70925010313249) (lf 3457383)) (node (lf 10268893333) (lf 106115691405487) (lf 69826438291503) (lf 16912539772)) (node (lf 123708011454617) (lf 7315497029) (lf 115457138711704186634747998) (lf 11543543852))) (node (node (node (lf 2751537157) (lf 16913129596) (lf 2751537157) (lf 2751537157)) (lf 792728653582860428) (lf 53332555767837) (lf 3522875)) (node (lf 29139004465157) (lf 1499191) (lf 7181492323) (lf 3187075)) (node (lf 51129505521691) (lf 9371810785588751483038) (lf 974899) (lf 123155503644696)) (node (lf 29139809902627) (lf 1712335) (lf 3252619) (lf 139650057355316))) (node (node (node (lf 647185) (lf 139653010145376) (lf 647185) (lf 647185)) (lf 16040468655) (lf 139103053717709) (lf 3342667)) (node (lf 117108525670533) (lf 94905178124558541550665770) (lf 1925227) (lf 10200743943)) (node (lf 2214846487) (lf 1859779) (lf 7986798679) (lf 123155772080156)) (node (lf 94569074278532) (lf 5839151123) (lf 3293455) (lf 13087752250)))) (node (node (node (node (lf 1204359) (lf 17047224446) (lf 1204359) (lf 1204359)) (lf 10920724719606218129416) (lf 999917328870719638) (lf 3424547)) (node (lf 5436219409) (lf 3959857203) (lf 140202699612375) (lf 3473761)) (node (lf 118209782210711) (lf 68723570810909) (lf 13429720636300764741676) (lf 1695879)) (node (lf 53328528777241) (lf 1695949) (lf 14020102025499227553884) (lf 17046683688))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 16846151899) (lf 3391797)) (node (lf 1220629) (lf 93089501971846011145191444) (lf 12987084341976450695200) (lf 3309933)) (node (lf 720660063086346376) (lf 106115691372703) (lf 16040943791) (lf 10200875032)) (node (lf 1335331) (lf 15906513101) (lf 140204578824415) (lf 100067638165556))) (node (node (node (lf 2751668233) (lf 14227898452) (lf 2751668233) (lf 2751668233)) (lf 1062946280693858444) (lf 51132995575837) (lf 3227975)) (node (lf 86321931657363) (lf 93696104730989123407855638) (lf 59930162520101) (lf 3416479)) (node (lf 88521223397525) (lf 12953567408) (lf 811091) (lf 139648178307096)) (node (lf 29140078370853) (lf 1712209) (lf 3350935) (lf 13087719478))) (node (node (node (lf 9961593105864873607174) (lf 16912449638) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 9298167940976811344076) (lf 3424597)) (node (lf 7822122132367603810436) (lf 138001528610971) (lf 7181459499) (lf 327687)) (node (lf 86441664369572614550798358) (lf 6778560517) (lf 8523849851) (lf 139648446742556)) (node (lf 30239321546787) (lf 1744981) (lf 3375385) (lf 117660227125306)))) (node (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 1843413) (lf 3375401)) (node (lf 14027071633) (lf 3959840803) (lf 9371954918371161129118) (lf 3391845)) (node (lf 13745439023113) (lf 34638576148511) (lf 16980484301) (lf 14362402902)) (node (lf 106113677910173) (lf 1794255) (lf 14020102025498287898684) (lf 12886310956))) (node (node (node (lf 581639) (lf 14362992726) (lf 581639) (lf 581639)) (lf 90673421238059478307602444) (lf 1810525) (lf 3522869)) (node (lf 46731190509587) (lf 11363464594523139899412) (lf 15101321377) (lf 3482023)) (node (lf 50031738724379) (lf 105015911309487) (lf 1958097) (lf 102264782405656)) (node (lf 11476967587) (lf 14832738445) (lf 140204511707358) (lf 13087703092))) (node (node (node (lf 24740957888517) (lf 123159664394326) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 139103053766869) (lf 3424585)) (node (lf 117110136283283) (lf 104465887019158) (lf 13134568224772871192612) (lf 3539325)) (node (lf 88521223348365) (lf 12953452704) (lf 2056403) (lf 100066027552796)) (node (lf 55528894308389) (lf 15101206733) (lf 3514795) (lf 117659958689846))) (node (node (lf 1695889) (lf 26941189365801) (lf 9298167940976408625308) (lf 3359063)) (node (lf 30238247673875) (lf 1126004372998078634) (lf 15906726059) (lf 12080021511)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 8523833403) (lf 12482723880)) (node (lf 56628540153895) (lf 1531274456545771540) (lf 3490073) (lf 138550948364346)))) (node (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 102815948431523) (lf 1794139) (lf 3522857)) (node (lf 1812127763) (lf 12148170915) (lf 53332690051105) (lf 3539301)) (node (lf 10330428896601853558792) (lf 69823216672815) (lf 1135037413930401964) (lf 1106020)) (node (lf 123705863938201) (lf 1925339) (lf 16980590812) (lf 13892943916))) (node (node (node (lf 1630343) (lf 1695844) (lf 1630343) (lf 1630343)) (lf 130303739125925) (lf 68725718605909) (lf 3473719)) (node (lf 46731190542357) (lf 12148162708) (lf 1013431976714698912) (lf 3506547)) (node (lf 120409073885339) (lf 140200551866527) (lf 130857723101360) (lf 10201194520)) (node (lf 12013887651) (lf 663631) (lf 1148555359906676926) (lf 123157382692916))) (node (node (node (lf 95118293049477) (lf 139652339056726) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 123709890928797) (lf 3195211)) (node (lf 99516071190661) (lf 31339772813353) (lf 13208400242012121219142) (lf 3441023)) (node (lf 990879889489084556) (lf 811075) (lf 137454121795762) (lf 13087506460)) (node (lf 55528894275589) (lf 5839167571) (lf 3162383) (lf 138550679928886))) (node (node (lf 1695903) (lf 11879702701) (lf 69825498701911) (lf 3490135)) (node (lf 47832447000599) (lf 33539064504365) (lf 1941613) (lf 12482723847)) (node (lf 12819095703) (lf 180325276237892) (lf 16980599003) (lf 647208)) (node (lf 88859811120685952352403462) (lf 14832803989) (lf 3391773) (lf 1572943))))) (node (node (node (node (node (lf 1204357) (lf 1572964) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 12618104419007622332438) (lf 3277089)) (node (lf 5435957257) (lf 12953460881) (lf 140202833862875) (lf 3375457)) (node (lf 100615985504407) (lf 68723570860061) (lf 68726792429613) (lf 647175)) (node (lf 53328528793629) (lf 745551) (lf 16846250171) (lf 819240))) (node (node (node (lf 11074117765) (lf 16912449603) (lf 11074117765) (lf 11074117765)) (lf 1053937981860438178) (lf 14832853203) (lf 3309873)) (node (lf 10403111059) (lf 12550824099) (lf 70925010214945) (lf 3506535)) (node (lf 10805780631) (lf 106115691405471) (lf 13503516619794991923246) (lf 17046683655)) (node (lf 123708011454609) (lf 5167947789) (lf 115457138711704186634747966) (lf 11543560236))) (node (node (node (lf 22541666230281) (lf 17047347326) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693907620) (lf 68725987057741) (lf 3277119)) (node (lf 46731190509573) (lf 31339772698647) (lf 6913024035) (lf 3219847)) (node (lf 51129237069837) (lf 9371810785588483047582) (lf 1007715) (lf 10201366552)) (node (lf 55528088969251) (lf 1695943) (lf 3260675) (lf 102266795671606))) (node (node (node (lf 385031) (lf 835684) (lf 385031) (lf 385031)) (lf 11745452199) (lf 121510330736797) (lf 3178833)) (node (lf 117110136348821) (lf 94905178124558541550665754) (lf 7449976939) (lf 10201653272)) (node (lf 4228128799) (lf 6778626117) (lf 7986798647) (lf 10469802012)) (node (lf 98967120789636) (lf 14295916691) (lf 3326223) (lf 12482895930)))) (node (node (node (node (lf 1335431) (lf 647235) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 1761493) (lf 3522851)) (node (lf 10805715085) (lf 3557187619) (lf 140202699612319) (lf 3490145)) (node (lf 6715326495144419672198) (lf 68723570745373) (lf 16980484331) (lf 14227767303)) (node (lf 53328528744465) (lf 1679555) (lf 14020102025499227553852) (lf 98967589650476))) (node (node (node (lf 73735) (lf 14227767375) (lf 73735) (lf 73735)) (lf 59926672416811) (lf 14967070875) (lf 3424565)) (node (lf 15944596496403) (lf 11363464596172608782372) (lf 12987084341976450596896) (lf 3211631)) (node (lf 1269787) (lf 140200686117047) (lf 17114718383) (lf 94568200896536)) (node (lf 2617548835) (lf 14027432077) (lf 140204578824383) (lf 102266661453876))) (node (node (node (lf 79174032212100) (lf 14227914836) (lf 79174032212100) (lf 79174032212100)) (lf 1433647) (lf 68725718556701) (lf 3342663)) (node (lf 99516071190675) (lf 93696104703966975552176150) (lf 1603340847750594628) (lf 3441021)) (node (lf 88521223397517) (lf 12953567392) (lf 811059) (lf 10469310492)) (node (lf 24741763391493) (lf 6510223437) (lf 3416479) (lf 12214460470))) (node (node (node (lf 1187975) (lf 17046683750) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 8265136760400524181660) (lf 3473749)) (node (lf 7822230220957885309074) (lf 102816351084699) (lf 109412288176133265261609002) (lf 1105960)) (node (lf 10805829787) (lf 55531042021381) (lf 8389615723) (lf 11543085096)) (node (lf 56627600613411) (lf 46734814781461) (lf 3408153) (lf 123157785346106)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831861283) (lf 1745049) (lf 3408169)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 9371950412022486253726) (lf 3424613)) (node (lf 84626873552489231146975240) (lf 69823216705591) (lf 16980484269) (lf 15033171975)) (node (lf 106113677910169) (lf 1925327) (lf 139105067180253) (lf 11543273516))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 97318390292645) (lf 53332555817045) (lf 3359031)) (node (lf 46732801122323) (lf 11363464596172608667668) (lf 123710025113761) (lf 3359091)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 1958065) (lf 12886147096)) (node (lf 12013838499) (lf 15906480269) (lf 140204511707326) (lf 13893009460))) (node (node (node (lf 95117487743109) (lf 14362116182) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 121510733455517) (lf 3457353)) (node (lf 86321931657349) (lf 100617260679318) (lf 1603340847750348836) (lf 3359103)) (node (lf 121506840682645) (lf 565315) (lf 2056371) (lf 102265050841116)) (node (lf 55528088969221) (lf 14027432081) (lf 3522821) (lf 123157516910646))) (node (node (lf 1302663) (lf 26941055115281) (lf 1826911) (lf 3408215)) (node (lf 47830433718291) (lf 1126004372998078618) (lf 16040943787) (lf 12080701492)) (node (lf 10671579287) (lf 113263053914246) (lf 8255135803) (lf 1572904)) (node (lf 56628540137507) (lf 1531270608053633044) (lf 3522841) (lf 139650460008506)))) (node (node (node (node (lf 78582687194285503361908741) (lf 819267) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167038635) (lf 6241869851) (lf 3309867)) (node (lf 82814444134824463330082835) (lf 12148170899) (lf 70925010329681) (lf 3359079)) (node (lf 10330428900450345598984) (lf 69823216672799) (lf 1957999) (lf 835591)) (node (lf 106113677893777) (lf 1053962173398220994) (lf 16980476124) (lf 116559775957036))) (node (node (node (lf 1122313) (lf 835663) (lf 1122313) (lf 1122313)) (lf 97318390243469) (lf 51133398294557) (lf 3506487)) (node (lf 29138736029701) (lf 99517749035156) (lf 6913040483) (lf 3539315)) (node (lf 981871590655615122) (lf 140200551833775) (lf 1007735) (lf 13892780056)) (node (lf 8338730055520019054755) (lf 647239) (lf 70927023841377) (lf 12080414772))) (node (node (node (lf 112711552966797) (lf 15033204832) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 139103322218701) (lf 3244363)) (node (lf 117108257235077) (lf 31339772813337) (lf 13208400242012121219110) (lf 3473791)) (node (lf 990878240020267148) (lf 1614019) (lf 8523800679) (lf 13892812828)) (node (lf 99517413499043) (lf 6107603027) (lf 3211535) (lf 139650191573046))) (node (node (lf 1695919) (lf 12953460911) (lf 53332690001951) (lf 3539287)) (node (lf 47830836371475) (lf 33539064504349) (lf 68726792478821) (lf 12483354682)) (node (lf 14966579351) (lf 180324605132808) (lf 16980598971) (lf 1695784)) (node (lf 95668720124038) (lf 990909030104334484) (lf 3440925) (lf 1695936))))))
set_option maxRecDepth 524288 in
private def p1717922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247e3f4891e939714ac2db49c98e5a07543a349c787560ecc29e49c5850e0f6429e49bd937a26aa4e1c30d06021d5a4e0c3290b751a56366869509ad26fe1f783f2937b1614194827f124a04e417982f7054e26542db46058c0a01b21bcc4a906f2100a302c5dd0d8a18124ddc07300e20d224cbc30d0192265a494c56d0b21178e494806c85f31ac42f142f385f2155c17949b983aa1e924dbc28b126d23f621589b502b2017447e49b5885210ac17b49b38fde1fdc23e87ec9363146429e49af834e0d524d6c56d0b5126ae1948350935314ac288853c934f186410249339266186415949a584e614f21f7c54d07de134a4d1c3dd07e918be2b6862e93430cb41958080933f07640e68786933b0a2c452499b87ba200a23ac3dd080d11c623a839108e126662a2854312f9265e31782b0923f1bfc040462f8c5e247c2c8499589ee089a4c9c28d06020ad24c8c3e308f2100a4c7c6cf0b1926362b685bf0b51262e079840693130df420189878cea19424c2c5150b31260e43785670fbd260601182c292ff1a7c30a497d856225ee45683f492f311242c84977817625ca332c6650715045e158862d022d25d60618973824218b4158497187a20e024b7c30111e125b62fb84d092d70f741b483f711ce133a4b4c44307e9259e2a483f481eb03e407a85c492cb07544b1c28b0565225e180889692c307ac16b467186d219c24afc2b311c315441fa461991c218624aec593122b24541fa495b81fa15a4166490586e61382477c28104f60202472c18d09611a662c685f791de1a622fac8e50be917c636185f08bb317642fb45df8bbe01b243fc579108e20b448285150af2173c429882d108e21fa156c28d03aa0b8c15689598c5a04824abc0e70579174e2e9861892ab097c114488d8aae0044050888d05ae09b416a495384e20d324a1c5570575233e05e89488b9f15e42e7886a8217042c16b465f8cbe0e2a458c6190d6a17ca335c8b10cd51ade46e86168ce312fc26745cf86d2173c2bc882d108e24142ab82bd057602b40e085150b3e10d44a5866f0ba61a644a145cf8af21f1433885cf0e9a176e171878c8b9f15e443785790f8a104c42e841910ca15fc3fb828d0ad621ac2b2837307ba0da425f88cf0d6e1ae42ed85cf0ca219a433b837d07e6126c20146718af220b442389050a2a19c224ec49d02352546064894c9287134c25f886e90e7134c2a683f68ce315e42bd857f0fee20b442389050f8a250c43588730eda032414682b10c661a44338894d10ca104442e894f86d2235a4a6c44512970da41fd487390e6167a4a4c18d128f0134090494581860fda4a1c847105a0bfc17e876d0f5621cc330c51b0b3d17261c585c90cc1250602f824c927f07c418982ca927b1a442fa493b8b26151c268493985fa0a3445249378ace07d416548a1869a0d5419988a0926b13442a3858e926707d4102493183ea0822497c0c3056d19d636c867483d30a8419182f683c7078c00481e8925b0c2c157492b814610ac09f49298bc61ac4323492781260202492c28704fe0202132c09304ca0202491c56d0b1d24861468301056a22642c7491f8d861b3a48ec3dd0809021e1bf808706f9246e2ba82e4923315142a585a8922f2214157419d8336067440249158d9e19b6361866c9227158c18b82cc9223152c2c84335866a020409c833705ed0cd610d8334921f19741c54335866a0bd219ec7c705fa1e4219dc33b067a0202486c21d05f517362e6866491d30c94474490b88fa16a2484c33905a9241e0cd812c920b15ec2be839e92070cc4199808092030c8c16a48ff915a0fda47ec2a9054e005a47dc1df058123e60ef82ba8bfb1b342fe48f786820b5247ac56d0a0e163a479c89109c123c62b9859091bf08d446f858e91df1ad436848ed865e16da475c88509a523a6193808091cf1a6435a866e91cb1a4436948e384c605cc04048e18ba618c2300c5d90c01237e36886238d6a188a46ec6cd0d29236e14e82ba91b3145c2cd487f8b36167c2bd887e91af0f741fb48d5861a113c2c948d3853e033c15e48d185360aea40ac815002d233e1ee8552919b1c4441880808d2f1b0c34b47e58fca1bfc00b48cb8dae1a1a464c29f0579231e447861482f705ec09f46378c6e1b642f648c580da0e2c2ef86c70cb9230e16982d702fa0442460c4690b3922fe2bc859a8d1f1a4434748bd895a1b2e36586cd0d1122ee14f80d505791a8e36186a28c83176432046d78db21b5a45cc29905a922de23e84ac916b1b7431dc6c30c7522ce36e86798d8619e231ac5d90c6918b631688b18d9a17ba457c32f0b7122b62ea863291571adc2a948a980b20932327c64f0bcf01b42e685e6914f112425648a5839a0aba451c1d9055d22860cf8080913f06640d38080913b0754157489b851a164c15888998ba21b3a2eac5d50ce1225e14682b0912b093412481b50455224e36686ca91231a4c34fc6d90d3d223e36c8636911b005c0ff80a105ad222e003801103c922260a5814900aa04cc09885c5800601b42e086c70bbd170e00185c50b85221e26888858c62220e35a869887d30fa4206488185160ac243fc45508ca0e7a43ec6cd0cd521ee001838b0b861b0432f45d18ba218ba43cc6cd0c590bae175824890ef1fc43f5887586d20fca1cdc39b002d21ce22c846b073d) (ReplayFast.packedGroup 6 0x16944ffc8b3080527ee1b484d293cf10dc220866492170f441e789fa8863158448541b993ce21443a581b90e9621443fa843101860a4c17082b30c62174c4ff4a018ace07d441349ff85c20134498886c893b03f41ee862b0c6619d449e85d50939209e25f84e08be3095407a449d8d7212741fa453586d221ca218c1d510d106e640587c3015217c44388725108a0d541a7890306660a0404887a90a6a05840ae80e301a21ad40a0829d0b0610c415d81b90ab902a605680bd0ed602a40b08027058517c63fa83170aea158c14982e11086209c39185f110c627fc31c863f0c7621f449e86dd13f216a42d3886910da1494290894b088227ea4ffc2e1126e21b22f8c2e10822216c07e85f08d8f002c363481985c220624fec57d0b3927ee23d8481118927e6023818f024127de17081210236011c07a49f584ee014c11a45fd906224842fe49f38f3a145448949f1818624e44dc82b29227002c48949ef8a2e167a4f6c0130cc527ae1f083f493d321fc2ce49e7902a27824f2c7b70b3e167428785150afa278e00a801300161a424f0c7ff0b3e16742bd857d0a2a277e00a801300161a9235fc59f0b3a155c35f835504820aea35fc59d0afa167c28d85130ffe248400a86be93bb205439b49db81860ac2054c15b057a02a414e86b493ab18342f949bd853e034415e49218b3a167c2bd857d0a36002a489c013002a0e7a446c88f126d20b649b88c70409209600a80130d611b1e00a80130fc91a2e00a80130cf917f62ce859f0af615f428d85cf802a1b1a29fc1f1104914d629f85350606173c3b545358bfa14fc29a876a8bfb14fc29a85cf902a1d6229fc7e1102a1fd229ac293017a0b8429f8723104e210c02685cf10c6104442d80fd103a047443885ed111e19d44ad86b9062211dc2dd85350979173e02680bd05c211140c689128a7f02f42e7853e8be3013440e45cf85c2013407e881d0b9e167229fc82d08222234490804d031a111405e82e1024217b42f785f30be2223c32185fd10fa174c345814b07f612b4029805506ae0f04170859d069e21fc18881c3103a14fc07a4921831a111405e82e10e021fe43fe804d122725242f685ef0be6223c32185fd0ba6052c02981c31112243e189853e911b2054402482d902a200a414c2110b8920960f680f4904313f42cf481d823a18dc4894819809a04720e1c1ed03860822327c3bf0c9e0d6240ac59f0a760d52408c1d104191fee2b182ca8a7f0a4c0f88211059614fc17247cd8efa1de42e24621843a188400a46cd85161b3415887b590f218e2219c58908651e6615482a707311dee09e858903d10a3e14782910b850ec61d983b107fd0cde09c833705e51d7615083390e77161417a471184f60a04386c8e9010204e417946eb854e0bea36cc55b07fd1b3614582cc8d8f004c34246c586220ca4423847d13191b0e1af83fe8d8309241228511002a002c0f346bf80261a9235ec00d11191aee2b989208d7315a44ea40178e32005a35ac7250d751ac637386b88d571bec35a46a58e061ac2348c6f70d551a1638888148d071c5435246818e421a4233ec6eb0d09198e38e86828c931ca434043c78dde19f21cfc6f30cc50d8601e836086ef0f1c1bb43758e1a19221acc3bf06b20dd200ac015073d002e005839e8027004c1cf4017903a005a35dc829002d1ae639d80168d6b1f3400b46b18ff6005a355c7b5002d1a9640c80168d23209400b46858eba005a341c821002d1a0641680168cfb1dec00b46638f32005a324c811002d0e661cc801686c30d8400b436386c6005a1c7c38f002d0d7e1af80168b9719242e546298c9218a22fdc6490bf50e2e342838a80db1a1403640038d62000a308c6c10c211936360864c8c971b1c48745c18d8e17022ebc6c50bad06c632581b0813f192c04f401f8c96007a30ec64b0c39189632586248bc31b0c2f046558d861952301c6cd0c0517a636685e88bbb1b342ee46598d2219f232bc6910cb1183e35a86a48c1b1ad432b44238db2108a2f2c6d90bc9154e35d85528c171af42a946098d7e154a301c6b90aa513be35584ee88471a0421145e98d06108a1c5c663071506c630781b08bcb18240d845e18c1a06c22eec60b036105b6301816c813f17a404f406d8bca01b22ebc5dd00d9171e2f0806c803f175c00f40038b8e000a2e5c5cb00052226181888891fb0e6447e4995932a26f2446c013111903d601880f4866b0a8419a49af850226ba293c3c30a4d26ae15082d4932b0a0c4d548fb853a23ea489c293122507f601981fc83f700cc0fd4529878614a21bac03506e90f4e1de83d2820b00c408245bd867216f2132c3cb04c9132e14e88f8809f00dc02743db878a0f6a088c0390221043e01c810e83ff00ec0ff4495879212521b8c35f06e10d961b284ca892f0f2424b44938792124a298c3cb0a610dde1b08376925709ac4ca415382a624aa4ecc4bf09bd275e197835293ab0f7407e840485f30be40364997889e265a2dec5850b79178e2f183208b83170400149d384560912471c36906fd191632586448c871b6432148ab8126238a357c54f0565197636c88aa84fb0a1413e80808c43161c17a45278716149c32e86c70d5d17361c585cd0c41043608682d493a3155c2dc4429885210942dc49cf91c20ac24e6c3b3076a092248ac9150b21)) (q (ReplayFast.packedGroup 6 0x7542694ad9859e18dc08e4ad7888a2b561ee83f51596100a569c37308052b2e43e8676893b030c24e8964822b1fc420887ed082a1fac56581150fe52b2e27e8aca95a3239c1f9411586e615941ee84bf06d225ac26786930d3619d432b840706fe045420c8734959f030c4f84acd87ba0fb443b4acb8fd2166c2cf857d0af6117c3634ac98af61b1a563c0d501d21f92562c59b0b3e15ec55bc7e908aa2ada561c18d02352b0632c86a69417282c45c4abf809a2af610688b1023d1a36306868c957715ec2ce4a9d953a16d255cc57b0b352ad63f7840f15692ade23286c6956b26cc2564ab38f8e15cc3ee42b1915a0ac2558c7e1060e189c1828759141e1e52137c26d04de16da555c3691296239c26b426784ce2aaa557c1dd05652ab6154813b05ed2a364ad8a8d0d712aae0dd8226954b05f40874a3f805203b250dc29905a52406150890093e30b8c0ea8a3f0a9e153447f82b2934b2a9405e886d0f1621a40268369097e27c43ee856703ea0b844d2811d01fa104442d49a5897e17b42f785f30d3e23742e9860d09be133c1058a1b0a3e13f44d249f186d202f455589f1147f075451f4aab85c627c63e1841113e2216c554c4d311ce235a552caa510c5284e50988b8954f0a6454188b905ae06cc19581fe954b111405e878b10da21a425f894b06d228a433782e105c6220c3ee87c3154727c42694aa182e2043a54fc60f0c79010602080b9024129c62808a7093630f8c1f2887a890b101c20483e50b86197c24285c681ef03ec07b85c481ff231432f847f0b8603fc48e43d7850a0f5c4d84a9985c22a62525c2e10ace07d426f851f14960b2a54ec51f09b92a6e14183508da32a5428388830da2163a2d2c56108fa169253cc2e11169290e22185910d9e1a5c33686c906d2252c5488a7907e6141427f85510a860f841f786651486075c2e54a99809a159c0fa893103860b3c10581cf04ee03d254bc28306a92a562838a2095270fdc335811c95230da4547c4cf0a9a0fca2fdc2e7013a0b9417384e9026e17ec3324a7987be10f453c8590951b196431f4a8b90c2104442c4a898f4210443d14a878ea226f41cf4a778ed2038c53b4a858eaa038c3554a7b888629ec2c64a8385320afa540c60d0cdd29fe17087c8916b0c5c1498a09116a256a507c299140e0af401481df141d29f6336869709ae133c0e0854d058602b41fb4313862a0c4c2e345e184261782211c135084529ee367866d07f529e6367866d07e529de3b480d10d0129d614088a894e70f841fb4a7189822882537c34f06aa0a044814a6d81c603443424a6b84ba0954102493f852624fa534c54d09c1291e29585810b6921ce32f84c30b851ab615d82c3053e0a74523462991ba21f41b781d710e5189e18087b08a1b01b413cc62704f1019e286838b0d59018e33286290b9600bc019806300ce09e41054a6787be0fca07cc18901f2047a532c32f05a905a60b482e694c71d9406880e3002d298614f86aa9493130c5244a5f9076207c38d88c494bb16742cf85150a1e296e2be81b894830d54520834e859b0b2c29f82cc94370f340268a1a94b30a6419782d294af211400a800b00261ad22e7c8310b9d20962be857b0e7e002c4124a5584ee0832529c51513bd2946079896093db20f428a8015001627b2527c57b0afa278a526c28d13b5292e18885b69493071c2684a4781c61f92412c73f0af615f44124a4581a2038c358460585320af2211c3df086e11ec21141938c0a064a18dc57509020c6a521c1c709860fbc32e40a98152290c3c541b98efe06e2521c8150eed277636f860f09b917f60f082c289470a642cf8a070b3a0af428b850f0a2a15f4014801503c906e6005801500260f1a054c1b90bfa1f74428874b0fea27743e1880b0e4a2114054886910da27c41b4804d097e134c34e869b0bb2195c2ea838306fe0fec1b9885b0822218c251811901e622e41aa8a41865a24924eec9dd101528ee0618a3a93bb030c4ee86330c6221a42ea88831477075429a4a23865e0d3a4f8c1c1140d27761718725108a24e451e87a88d7f03cc16b431b863616a202dc05b112917f60dc89dd0fd61d043e986bf0f720b8c14688010bfa1e7c0e682fd109a213c157804d097e18ac31886430ba6220c10684d104e613f411783530b320c442b582e48b9f002c2e749dd93ba288c4f78a3b1372030c17189f10fe21fcc1b484bf147f134c34e869b0c6a17541598551128927c651f82e3051a27c431885d3009a083251fc27306a928ee06182e30fc21e5449c81cd0c6618c451d8806947b0d541a7832d11dd28364308a0d10b1277e3ff89de947717544418534947324bc3168946941b0f74506468b80161a2a51bc5d3041926e60e689b8946b183c3184a238372288c4f24a33897e1342514c0bd088a28a44674a238d7e288a518c369145f0dfc2698a2d91ba194a35fc2990d7e167c2ce8a07057a14ec28785150afa00a41aa81e50ffe0052515c69d09a528a62f7887d1295289e2ce850f144b14542be8a18944720543e449e38f6e278a510c1d109a1287e16982d702fa2876050811094370da41c14a198fa2005400580130d55285e2028a158cea17b2509c2d704da28460d981fe941f03443524a0d817a11141fa4a0b84da07fa504c5750861281e14c82ba940b02dc065887a9407) (q (ReplayFast.packedGroup 6 0x6fe134826d037d2ad603e807f06912a8e18182e6953b1e440e687729523259c2c64a81865e0d322b7c1d5052202c415944ad8ade13fc2c7447b87ee1534267443b887611ec2564873898221ca1acc47d06b128ee4b688f48d5f1abc2694a2d8c22171a50bc2af0a9e134a4e8c1cb0b85232e0ea84d690ef11ac4c247f5849a0914288822a8fcb067c0ca80808eeb066c1aa4265865e0d3c1a6897b04c91d5e53484028a9315242c946ad83420d52031c0630ee907c6188834c83a7062423f8a17023d03c60f881ed0b89018e3f980630f8e074c17081f50fce1fb420784110fde03c43fa87ae81e31fac0e9804d00c61f1c17087e501e21d5c30b820903821ab23fac0630f8e074c17081f50fce1fb420787eb117a1fc23f3c56701fa0dcc37e84070aa2153416787e3953e138237ec5670cfe19ec320860f059e153c27045a98aa2101a1f7c5a9119612b2078c0f10fea1fac22187f103a61bf43f187e710fa23744a588771522030405983df07de14144d9c4ff038e21ea46bc56701fa0dcc23a41d383a61dd2453c4cf145a0df235fc5910b1e0ea421c865e8c8f159c0fa893106f613820e9c73503a6104c3f641d383a61fca23cc3691311074e20c87ef082e1fac07887f500c61f1c2b481f506e6110c0e987f0864311fc23c88c483a712fc56684e101ff183c337406381fe1ebc3ba87f10fe61f840318735082e104c20c83210fd61fb41ee83730aca169423a840301e626cc19788b880c71fcc3f88775009a018c3f78411082a1fb43f5837306d2074c1bf8a8111ad018e07f87af0fe21fcc25f877501e21fd403187ed081e1fac1b481d30886252c33788831545018e24c8113097e0a6420083730aca018c20d84e10d42237454a864680c707ac35f80628dff11dc54e46478f26181450381df158d03fe3f087e90dfe191c45386470fd21bfc07f87f7065e0d4c47fc32f124a14dc47bc8ed0b76155c0bf88f68c8f191c3c980ff0fee0cbc4e840ff81fe1fac20a87ef11fe03c43fa856d0b7e1dd43f887f3097e1b424e8c0ff0fd6105420786ff12f60d3413288ed135b16ec2c184928c8f060c07f87eb082a1fbc47f80f10fea1fa437f86a30eae1124323832f069a23bc4bdc17102ea2742323c4150fde03c43fa87f70b7e191a351c19f032a268435148a7947a1e4a07fc3ed01e21fd437e87e30fce229c39a841308321fb43f783dd08861fc443b86690cde19d434f860d11061fcc1b484bf0aca0dcc33884d31322021c26e84e10a0a13fc0ee81cb04ba03fa488c0c312221b5436786350cda273a488c0c3122216444ed854912f5229e45388ff81e21fd43f486ff13860c2c3f08793050628f41a6819f1341235e07887f511ae0fec3f6844308221fba45ec369159d229e3ba87f105c6075449786330c6217544418a3a8d9723fc15b46b3917a1642323c0f10fea1fdc2b68ab50a531b2c2c844a1831a229a24ec2e109390c863f884171591018e0fa87c703d60dcc2b2849908021f8403182e30f5e0a6407882d30fea0c4419787f7136616fc57089ac80c71f8402681f50f8e0dcc2b284990802018c1c086510cb619d42ec8409023e26cc0c18a2280c703c43fa81f50f8e07cc02683730aca1bf43f383d10fe212fc031811f031212842f382f908121acc32386770cf619e419088dd0c1e1b7456f84dd131a139c294406383ea1f1c3f884bf079e03c43fa804d03de0dcc2b287e30fce17b42f785f30cea1a7c46e85d30c1a264420384dd152a2b7c1bf83e509ce0db40314ae19166102256fc4d10382075450387ae93a3274416a4ac19582102256eca23065e0654351c8ef069903c607887e08c7718fc31d86590dba1a8a4b0c28912c12b261b487ea958b0f742014abd86fa137434f8650851f0db41474ab781b20af251cc54d09b9281607e895b0aa210123f2c7e50ee927c62a684d49287030c51c489d8176252240ac1d514651a8e202854908611a5621b84411409169625f85a484a70a2c44e411581fa0b8455e820d0306185430b834f111e237418884d10a9e256a078c0f1022a094c20d87e9158a143c28a8ab713fa1b1a129c7f10fe6105c3f583690eea03c43f683dd0aca0dcc25f82530806169633b867b11ba183430784d306fe080c270425381e21fb41b98565082e1fac1ee811508ee26cc2bc85b50a3e14cc26e85990d4210d443e8876838b137435386a30cb21b7420185490b4903c607884130e6903c60e2840f04a613f407844a39286166a078c1130eea0b8417187c70f5e281c302859b01e200a435e80ec84a7071420787eb0fe21fa43ba82e105c61f1c3d781d3140e07045558435094507160e2877481e31fa42cf859b08b211ac56440ef81de001c07841d3815a030c30287ae838b07143e3840f0fd6094c06181d30f5d094e3f486950eae1fc41b489f10f5e281c12984a28d2b04543f287ee838b04543f781c50f5e103c3f586950eae1f9651487f08d2b074c35681c104a620542cf818309fa251c3f885ef06d21a52129c1c10fd210d422c846b0d8e15ec2cd84fd15561fc20e9c7e9015a02f415e87570aae0a7c14e859d0b361f9422c846b0a1e002a0e2c1c50186103c3f541c5822a1fbc3f987e30fce07144b287f0838b0a2c0fa8567009a2b6431586330c62223c49e85d3126e27e4498820b038a074c12980f495b7) (ReplayFast.packedGroup 6 0x1f2c27e85950da61a3c359890b096122662c08aea88a70d541a78287120508965b2833d0f5a088c2298a9706aa0af42ac855705360a74112853b0a6e13ea27cc17905860564013806088a709fc1aa433d89f21f4c5b48453086a162c37d87d10fb20da41aa834f124a0a0c193879115660cf42838a8e8bd7141c1b48a8e89f3114c5b4843508ba2d943eb84f9113223842df89290bd61b5413982830c3a2a743b984170e660134595820c91c31bec3e887df120616044e5489988a61c3614383548bd7114c1aa44f98df61f44180830b0f8e1e441418a9b0a22087c5ab88e888a72da437d87d10fca065449281a10fae13dc0a8819f0b1610d42298393073a11b411087c712de1b2436b834d0622240c3ef8a09081e1f52110c8e904420bca229cb690df61f443f28195124a06843eb84f703361ccc0c1843516ca1f4c061845309fa13e42f780c30ee62cac4a344f990fa224c548445383421bec3e887e5032a24940cf845312a60f6c29e44538df61f443f28195124a2da45b287d309f21f7c0cd873301860eac29e826b139a114a27cc3310a5e10a429e83ab143113de2df87df066214bc57584290b02271c50c42238df61f440ab8b5f0e1a088c4ca895509ea13e427b859b0fb913de0ab8b5f04461f4437d899516d62382111cb6b0f5a2d7c2f587dd0fbe02b4229839d07261f745b587ad0e1a2d7c3c880ad086a13dc23680e501a61aac11188990f8d13de38684f709ea27145b58b5f02ae1bec3e8834f11d223865b387c688a710d45b287d311c21f5c2298461143123863c8830b0b7e24a436a86cf0c6a19b454e88e10569257e43e895e96d72d7c3c880ad086a2daa4aac22912aa09a41a8470d96be1e4405684350e1a2dae07180e701a21aac2f587dd053a1f4c15d87d903822a162838aaa8e1b2d7c37d87d1150a09fc143870d0f8e2d9c5b4c5eb0fb92d9e3d68791015a10d444cc7d90616141c0ec88988dd7161c37545eb88b211ac2f58ab914312d962338457143117ae1d985ea913315cc4c988990b252d8e18882e496bf0a0c542c15706a9001e5af87dd0012001c0a187c7060a0c043c887ad03c22a141614b5f96be14542878a1916c315f45ae4b5f8b3e2cc422c8a190af62d6a5aec4590b392d6e2ce859b10ee17ae22c82f98a1e2862082c2f90bd604125acc4bf0ee61b443c849238ada12b449185910a0a10e44624b5780b209225aac1df03c21ad25a9c9a50ed5191e16e81d5097e0a2c2b381f5059e18e431e88dd0ba6183c32384d296a3190434e4a35897e159c0fa8965146a138252bc5190a22295a219c13d08652c6e43f84550b31275602489d484a70b741294a398b0a16042c186c686f3110c2df856d0b221b2433a83dd0ac211f4367866d07e61b4c3478378859b0b8416646fd8ad21bf2502c3571635242e1e0890a86430f0419040f1806603c24d8c569140903de01880f692f7159451c4109801a04224a1c2e312850d6e1ad89b08f9b1bb43e64621854e18822b7c2e30add0d061a0897a92cb0b744b244238aee108a35ec0070d792b9e2b18ae68c9f00d432749f38a2e27ca536c0e714d9291606c8a4492271e7448946c78fd21b1a1bbc03d06ed2d3e0b0815b00ba04ec3244057908e002c02b4b4d837607fa30cc95b0c13190430443f78c320aba07fc4bf07ba0dcc1b484e101fe0fda5a5c37d09360fca5a4c61d040927561e8818f0702275408f4b478d3e209a5a2c21f05f52b0e289859a94d303f456146fd859e1bf431e84070c1e29a22fbc5f70b252d0e17081f50fcd171602285c487730db40ee84d280af211c00a80130c91008e02b80070056008c11b823d05ee025c1dc8151027d2d0619282fb036a089a546c47d15192cfe14c82bd05ae02b4599401d809a251c08f801d0136172a51cc6750d3e28e42034b3d86560d3259dc32305420b4a59cc58b01522cde191834e966b10d44a54b3381e604620f4c3230afe07a2461cb07118504364d0810d010107a615081e9014e0b52598c46b0b3d2cbe139834c965b2cac3d682e10ee12cae16f82e30ee52ca620a8800964f02f44a648f591ea1b6a592c67508052c8e09d815e964300ac36c4905897e241258fc4ad0d7d2c7616384e096370d9c1b6887a9633224426e4af58ece038c57a45dd852612fc2b381f70426072427085dd0d412c5e203860b8cb2182a58ac355069a0cc43f24af987262be23f1c6590d350b462b387e305a12c4e2b3837301fa2b0426e4b1180722c3e01d82d8951f164c367866d0d2e2a3a586c30b03b20ad2585c8bb01d21ac2584c00d000a003c3524b07807200ec16b4b05853e034415f4b03897e0da433686971296134c05681c1057d2c06534840695ff05bc1a7417782ee1f0c57ec2fd0f5105de18083050f1d029e053817695f70c5c5044af9873a11ba57bc0bd089e245257ac66301a21d9a579c4350b392bc6224872a95df1f1416f87de95db0c8c1a64aeb866214bc2db4109854a2684084808095d30f2c1e485b48beb17d408c48f5912623d2573c293062e0b42084c10905a905de0bb811095cb1ddc571c2e30e6d2b8616e87c895bf113c4d14acd800e00440f34ac9819202ec3a04a0388921aca4bcc30d10151d7e2b6897882170a94085468b8ebe1a2a0e2c3730ac211f40e285470a9a280a493c16f124d2b1e3fb83070ed9)))) (q (q (ReplayFast.packedGroup 6 0xf1403a87ff0efe20f429e82830f3a210425f8a950d261a7c03f87d10ace07d42708373047501fe41e83cb078a01d43ff8841097e14f4141879d0efe01fc03e83370da216fc42343bb906a0dd61b483dd08fa0dcc2d28402868b073415b4343852613da133c7090776178a114c0e70c0906ee5038a3f0c0901fe1ca8397071a0c3c182868b0d8e066c59b407d87920f2c1334075907a1dfc0dd84fd00fa0e5c1c680750f3a147429d88410496211c1a18375053208a414c807f00fa281c15e802903ca06cc16982d7068a04941aa873f143a060c026840f167e20c42f788dd0ce108a62bf822886eb21042af84bf0f6e2054349869d0c6a0dd4031855906461ffa2acc2a10afe0bd21bac57512720a3432e82e30e7e105c209883107ba20d21a1c343069a1ffa1a1c7d10496210403e8311156a0d0c3db855910290d0e2bf829b0453167411482fa80eb1dfc1ca851714ae210427e8074837b12fc1b988f30ce101d63ff81bd0f6e12fc1a18395072e0e341418a9700ea20e4356841908221054345873f106a20c405e896a80eb15b403e8075093216fc2de8831082e1cfc1ba81a88b7b110c230c6990ce10dd620780e7106a18145a187d0837b0d0c2af856d072a0e5c1c688150d261a5c36b86cf0ffe0a0c0de8301061a018c34586ad107216fc2c684431062103c41a86c5069906f640a86970d9e15b40de858f0b7e20e21a3c2dd136d0d0e1e4838d0796211c2dd8ae9147221041a187b706020d1a1a1c847071a2ba451c85850aae0f241e585bb062201fc03e84bf06ea1f441a181f50ace0a4c15d8a9703820af426881290d261cfc44782e105950dd62ab8a0703c2077c15e86bd06e90d1e14682ed05ba1ffc19787d0837b15b41e283c9102a075434b86cf0b2610d43ff84bd082a060c0de883112861cfa19bc395072e0f241c683cb0ae615b436385bd108d099e19785ba849715e4574422982a60af20ddc39500fe0e5c0dd851713e627b4114822704ce06d43bf857f09fa14ec420824b0abe0d1c19b84bf03a21a4c34e869f0c3a1ffc59d87d103ea24c4270804d06e61cfc11dc413106906ee1cb838d03761472115c2dd133906ee42281bb10821ffc27e823d047608ac3e88461108e15b42b3883d097e1dfc0fa83370d261a5c34f86cf09c20dcc41a840f106218a42c685bf082220e2314c395072e0e3422784430d161ab441c4337902a0cda230c3c9079627021a3c77f04561f4416e833791a21eda115caed0ffd06f61ca8397071a06940cd883908921a2a0ddc20f00fe0e5c3f4822b037a06d40dd8841066e0aec3db4337908a20f427e828d06020cdc176877e866f2114180828d107a15cc27e877f05ba20543e886930c862d8c16942ed83aa245c40a424b87960f242da884682d705ac08d421d909a030c3a341bf801e08740df846104960cdc13ec27d05d9092e230800f043a06fc125871105d9092e3bb821d001e0d1c12582f3027209f21a3c461043a06fc176c5190491092e230821d037e0bb428c824a85db003c4558273037e07040ef8629068e0bb40ac80ad0f6220243e4828b12651186007800908c208740df80150dd604e43fd827d049122660cf83548ff7003c00484610a2200522acc2dd0ab11cee31885d111061b3c49a425584ba0954103462995c21ec2310c8ad12c913ee2bf859a899322f439b41bf801e0024230805f037e18821a3c2a7043a0bd417d8179037e003c004846104fa18a219dc56d0861090e145895a837f0874007800908c20a9c02f8059002a23a419d84c90dd6161c0bc8335068e06fc138824309f51b0628d8513002918a612485190d8115661458b51126d14b62bc84f98b360ecc2ce404b809625c227bc3170ff5139614d82bc896311542328a1888c304f42c487991219117606183f481830304314433d816627aa110c3290e75014619282f2800f1bec3e88051030606840cf87d7067a0c4447489030f8e1f7c2ba84b108c21f742df87db137a157c11087d308860fbc23e87d509ca0c1400387910d56093c47c422189620884073845d058513963e786f90f96103c3e987d914861dca258c7ad0fa201440cf86fb067a23a43e389030fbe15d43f2827104d20c440d087d703361ccc0ca892504421f6c25884fd144e1f742df83010b1e1b2436a86d70c6a10c43ea840f0fa62cb452644b18aea1f5c2cf853d0fba16fc18087d907b62d6402f824888c308842cf8abb144a2d6a22ec2bd1642093a1d7c58515d50cf602886fb0fa20654492834c80a32a5c38680508447110c1fd40518df61f4402887c711d20d3a028c05106a901861468b0c80a31f4437d845d0fbe15d41118791044209cc4928773069e05e40c0815d00a2009403083b7075e2cc425e87dd0fae0c142df87d90a0e074446f42238442056c1118179069d088e37d87d1124a0d52110c6fb0fa2088c19e87ad044211840d084b1124a0a0c14384f9069d12c635682218df61f4411087df08bb2c542298195124908863b987d716d215b42df82210fa60cf43d68b6904461f3c37c87cb057a0a6c127800714861f62127c29d14c108960c78047023d088622e87d716ca0cf43d68b690b16088c21a86fb0fa208940c181950fca067c0a88925049e14b411084f7156622643ef834d057a22ec1348559053a1aac00384b10aae13ea258c4e50df2) (ReplayFast.packedGroup 6 0x1dfc248c4910b75227e15a86330baa25423aec96d0b1d15060d18197010108ee4a189450832250c4a284170a82104c47489270476227c22188e106d221d4337888315b623ca11dc945082608ec3ae8417124e15042bc8af311c20da443a866f1106240c267498f90820d4a4a2c23b128a263c086875d8eba1cea4cac8710ac61f72246c583091a16d24c7c7330ace1d224c1c0130d6123f60058013002a198a219c8fd086525de221898e92eb15e42db45438a86150426788e707f1250e11d8943121525163a185650e91250e209873690eb150c43a4917930624262af85630fb523fe3a685610e851d76209875c8fdb200c2b0880c8ebb25142af856110b11cee3a6855f0e91189e155862684cb15e4132462990b60c043f641ab910a13520afc4650b79056e0ad815f02e2023c0d545db8016004c00a86828b7b004c0058015002d1516009801500161a02214c2a112110f2e39d82ae8793143c529439787961e2a132c26511d908ee1e4823b12860e5c208880510c2159c08687d6872f0f2411d894311d2242c1cb88de879721a445e8850872f0cbc51184b50b7216ec2ab8976847708ec17188f3072e1d743bb43978792176c11dc3cb085208ec20783970b7a043448b8545122116f6405854510010e5e1e488710a8a214a11dc8f311be0f244a2890b0852013411d88ff065e0d341398397039a22ac588883c8a8b030c2218998879716f41e4887f0c520f2c1718b2b0d3223ca1e5c6290a8a0f2a137c26f03fd151621483c9081e23cc026823b12d623fa11dc545047518a61e4887f0852044c572890b081e20040618af3133116f61e48429101a21bc2b385650fbe217420783c910a6030c08985450f1a0b8c026899912ea10d40c184a5167110a61e484290b7a18a44ca475d821a2caa314c3c90b7a18a408689170602018c2c283290b6e14dc1a6410d865e288c1a680930d32155c58382d304c2043234cc32f11da16e4132840b161d18a634c86290d8a0a8419c875d05a616dc1358b4c932b242c44f83010616018c455832912ab0a0c1a645bd8e522034438886f08560c342b3876d0fbe13c6351883088530f2443f859b09f216742de895505c62654595832f11da10a427881b8932b0f243c64955879216f44ca83ca92a719c4473838c87970f2443f859d086a166c4a989550a66267c47683cb122116f62de8698932b0f24089840f12d6242c47f82ff00c607a446f49798a6623b24bbcb0704c925ae43f88c0928721944378411128525562cd859d0a66143c4f984250b69254e1e4878d10de21ac2b2885d081e22f4429494590de250e2b2885c814f029c17b43e9891a0fa2499c5670fad249e42785651091249621a89218af2167248bc86d0ace1f72488c7d30ace213a486c5670fb1237e45088de9217200c2b28808920713f445f48ff8ec615943b448f98b0606e2479c78911df15943c148e990c2159442a48e190ae159443348a18ace228246fc7db0ad2216244fc89f10b522ae3d085650f4d22862b287d4913f159443648878af223020dfc99f13721dba03ac075037d09f603a827c8d8301d4360484780ea2c52229c07508a5211603a8926821301d4084410d80ea0432351c0750d45210603a88fe907b01d456e47e580ea1f9241cc07514dd20d603a8a40906301d451e400b80ea002a009c07500251ffe03a89208ff701d4477471180ea1c4200ac07500291fa603a89a08fa301d445547b780ea240a3cec07513291dfe03a89248e7f01d444f470980ea228219ac07506691bae03a88e8810301d404046c7910e0aba362c2ab0af21614313c0630c4e202a34cc7c90ace202231dc7c90ad2200a215c7ab061621c20a0c15902c210ac0a0462f80be09144e6802902c118b6405830b0f2918a6558880a8bc725e43ac45bd901a15e4296859d0b3616f44ef851309ea1e543ae82fd00c516f62148459067211763ac82ff00c50f262af83c90f110f2e2a280c30796150c22e450d823a04840b280890a190e5605d839512910f261e485610abe1566207885889ef18bc15744db927a047226cc8bd100d0f262af83c887ef212445e8856879722b415943c9909e0f1645e886687771adc26943978a8a0fdc10643958c5a0aca1c6c36912890cde23e863a855b110c488426796820bda12aca2d03f9092e0e080ad058501fe06c82c280fb07a4031407580fa20e403a84190e7d01d61e583c500ea1ffc420807d1072104441a83730efe20f429e82830f3a074425f804d082a28c4418407d87960f1403a87ff0efe20f429e82830f3a074442084bf04e601fc39f804d049620d4207883106d222f426987b70d261a7434d86d70bb2187432b85d5040e0dfc0f581f509b613643e8807d0532181459d884705a60b5c05687e9062203cc4a585750b4e129408c424b80fe1cfc3ff83c500ea0f2c29e82830f3a21043bf883d16861f4403e884704aa092c422425588fa2d0c3e883730aca01340e884bf152a0cdc2df86930d3a1a6c36881c50cea1b5c30e8657060a09542048431009603ec133424b880201fc1e583c500ea1ffc24c877f10821cfc5a187d10836013429e82830f3a20f41ca8397071a07a43f4859b0b3e155c23483fd0d160af40c683030f6e02ec156423b831a25da03fc84100fe211412588470abe1dfc41e84171062104c1dd407f8796)) (q (ReplayFast.packedGroup 6 0x1054402818d07fa04643f089e110160526224888882331cdc4028777023204be4f0880a82331d640c6850708920c3c08c858905f604bc0a485ff0d2e0fac40441198eb20c3c2248507031a1c043fe8a4116c615ac2c289df0b2620341d086d50d9e1b4c2df85d90c021a5c3478149029601540268a950876046404e835c91130c0c28385730b261b54300862513ea2224108827504612d962878ab896c7161c520445b88b627825afc5bf148524d6283893496b7201c3ca81d10eed2d664058795060a1f82088c17102212d5e0d981b705a508360ea820c96a311540dc4b47968e1942055c2a90155029e2c282a10672029c2144b4f90962c4e20788548d7f16dc58985b88ae3197c2b886be969b07645194b1388ee147c58949d183ba2742543c0e301a21922220c0e3150d10de220843707e2299a5a4c50f13e52d161b48a92885b10b424b4b418bde21f456fc0bd15bd0cfe14c88b905ae0cfc0ff8011001206cc0768a8296730ddc2064b3790be22f43c247c785160a343e349ed8a1e27b22d4c5690b51123e24785b896571a7426b426d84da07fa54fc937153e2802591c33905a52c86146897c8b33076442f43f58a6616620b5c3df07e9059e0b3816a963b253c5658a20962b0b6415181fe8e2720cc3894919939607445a4869c885f0efc562883282f710bc0bd4713902e1c4c46243b5876a1f5a2cac919095a231422585050b2924662b8891894cf0d742694295852a084c48d49b38afa004a27ac58709e9133e533835d09a626cc2674b0f8b0e2d12574c01301d92b862bd88fc94cf10f453349d993b2167a50ec00d000a1ac226ac54f09a90cde07e847d066d256e14c89bd1185042e008810a9167287c508826d8532287c03d826d143a22e219bc33712b622cc4d8448581ee121227ac4f505f525663b1875516861da2333c57b0afa167c28a85ce8baf02ec285c959056d140e28585030cc90d7e0ec835e87a7175c33383d295bb03a406a801695b721543eb8b4310c116a607e888f0cea16a256bc23b06691a365aa87a88b5316a44ad44af895e1a341c04a6d8536255a51dc2c305760a74536435f8a0e28ea015c02b06bd2986146806285f3145417c47b584a61ed41a34a2b81a603943584609897e182449b49d98a2a2092055c0ab08ce115c51e49238a0a133a1c8c5bf1245008e1c88022922b02e448a48738b7e21ca4dfc23b137d06f62b281bc80e3159c4ec402380e2008a1abc56514c100761ab801c8c3315a430c491586da28aa3abc5650ead21ce186891483a703ec0e946df8aca1b7a2fdc30d0bf50d761ae8872939f15944e746cd80ea2d3a158c23b0d990a4614882b0876b0a641da475f8b7e1d7a4a2c561128928b62b48a2c81ff159407f4a218aca2882482c56512090cee2df833a92db03644b6415f88b6057a127c299049d13ce28b84fa86cb13cc1b2498b87ba253c334896186e619d44c5896091cf239c33841fd897e07f2568c57b0afa1a2a330c45f0cc12b0623188a895772d0c3dd4ab596861f62082c76b01a20412556c58915592ace026820a947b28f42c38012945701540ed8043003e28aa4b0c69f097e209c4b0865c92db03344b64a2187ba2b4a48cc43d0b210fae25f8a2082b71dbc0f081df078d02ae09d815b164602ac02f855507d628f21daca07117218141698029014206cc00b4105876a1daa018c031020922ce4598918876b038c35a41fb86d207ec2c6426b939a0ed44e3826b1129285623a8a1502392ac65278014811b02343a74a3f8e9e1dbc46c85170b3e15f42bd846b0371286613585309417286451f410b8142282c0854aaf821603b254ec87715232094539c46b149f14542cf445d949e15fc2be857b08ba0f2459889de949f167446c859b0f2a293c1e448a98afe167219ac77713721cdc26c8800850b0cd414288a894df183c2f9487790ee16742cd845914c7143c479495f90f2257a158c0b70562294a530c373097e180c58b86a11639154e25f855294af05d424a49f18826200a456c0750d4907ee36786970cda27c41f941af835e07ea1b7c0cb06de295c45683fa94af032c5574a53816e29ca4c1ca63137a260c16146df8dc21b7c30786590eaf0dcc3ab4a4185ea290417d4a4f88b20c243ac4a31899628c415d4a4182f204fa50cca1913c928fe43b859d0b36116428789e2947b0aa409d8b45002528e606c84e493b307d44ec4a0983ea0d0a0ebc1d7141128c60f0868082bf11540af4a2d83ea2412513c1e1019e28960ef86a4943311ac527408d8b3a13e42cd84590a1e06e2044c089011928261b784d294070da43d249eb83b20ada363c49b06f9151e2a585470d8d273e48283731581272e25f8a94938b11f41f7408d811a12ba4e0c3e50136101a2a9c60f0aa526fe0648ad68d870d8c36149b9901a1ddc40288090826105c401880108fa0f741b984031342201a4dbc4bf06d22b4426945fb889e17ea4d0c3690b49267643c887d139d266623f8408932f11ac02b4141828205e40ac498383c2005a4b6c0d70d21251623e8ac48d2b0da446e887d03aa134c4a185350982130c34a494386d2237443e89bf12951b2e0ea83690d9524562b68a028bf703242b689970aa224520b4c1690bf5249e32485610d05240e23288f284cb0cbc588826491e7002c00a898284ab00cc12a48e986a6) (q (ReplayFast.packedGroup 6 0x1fe43d8818f03aa200c105873715ca013445e8b4310021f2420a880501de09740f581d30aa20abc22e80df013a178c05582a11185074e0ea804d04ba07bc0f980ef0ade0dcc11d84bf03a609bc26e82850d261a6c33a89610cae26442758a0506fd0a161b981d5047612fc40a83b909a6139c2e18a050b8e26444c3804a84df08ec35086a711ba195c32c83b9009603dc203425d920a25fc104420b86e6075411d87010ffa1fe420b8419100220141ee836913421a544db84030ca61b1a0c7c40f031d07f60fe84d90f62283c3ac8a29100d07f63e480090e021ff44038809117a1ec40f181c10585078e02689310c2e04be06088dd10fa250c29a80b3086d03be25f804d06e608ec31586330c6219d434f86571106209c26e804b070228cc1dc81ef03e6139c1e7848481a308ec25f8b191029027622e86268013002405680ef100a0344403809d10020da43bb8809097e04bc39b8ae5083609743d8810b03c504be1b4808708261ec440181d515510276068809d082e1cdc572825d140e1ec2068c80701de02b4097880106d20344401894f0ce619bc31a888303fa1ec43bb81d50d5d07f6043841a81a304bc400836901a203bc4028009015a104c0c78809021612fc0f1c0ed141e2d6c0f184d310161a6c2ea8b3513c1063e209873704de2002097c40f01a2105c39b8777009a03bc40282c5001202b438087fd0ff2200c09787b10672075414282b7031206340c786330c621d6449e85d31106034c08e820d04121a9412881ad0b8e03dc30881fd077104be40180d10eee105c39b80ef100a02b414c80e7143e1d6440481eb129229bc48240d186f61ec406888030eee021c39b87c916862022068c40f10020dec3d88777010e1cdc3e480ef100a00240568a290eb20344352820b129610d4221812e841706b402687fd0ff220240fa84bf0cd219cc337869f0bb21874441807113f2047410581d70be10dee05687c90eee04dc40440ef883203ba09bc9650c62220c2e981d5097e28d4498837b09a503be1e98137082a200440380ad080203bc503829911650f4e20a88010e6e201c137c26f0f610ce6004845d0c4e178c06f80d31159022e1b9804d03aa08ec25f850b056e18ac31986310d3e24f432b85d309ba04741bf838101f60d9c0458a6b07a5037e22e862c8013037c402880700120ce43d843c991d60ad219cc4190e6e1ddc45e8b288013201c06f88050012021c07488010672104408c4339815a03bc09bc411100503be043873704ba1f241b483dd01fa2a4c026877681bf00a440380df010e03a4071873710021d64503825d010e165439b40df900e1ec407780df01ae20043ac84450eee20240ea89b70826266a077c0ef10161ec440384990672039409b8ad70792116449043398eb21ec422e80ad0e6e2b940c68284826f039409b859a81df02b42c580ef100203a407280df0f621d642f1873715ca063440382858eee0754026850a81df02b407781e38f2a110c4038b5b150903be2c585a70f62201c07787c903c61cdc137c8bd0eed078e40380d70eb2178c4a886730c6a094c3bb40ef8052201c2d387b104760fb424c8009015a1ddc0ea84c910060f744b486730c6a264c3f082a101de26e42c2826f164503be3d880ad01de2b9415b8ad70e061b1419c81e30509132620984c88b4f00a40718759100e281c043873704ba16565148776858f2d04075425d94fe1dda08bc2bd013a0aea067c18d10e5021e2fc8807019e10644028117101620242d389f108860da438087fd0ff20f741b983f3136e19a4337866d038219d434f860d0d9e2a0c510890506fa021c3e4847f03f2127c2ca411784ba0da427287e10af2104c40183dd0b9218143e4829315e60fcc334869f0cea0fb4404811706e6241416384748b93181431d425d9372104c3f640cf900e02b406c80cf01ba1d643528419100a2534334866f0d3e183444184cb0f2a0da438087f90826200c404890b097e03fc3388373163a140428484dd010e097419045a78b92234c2d387e1060e1d6403f81e1144917e620b88008b931e542c5830f16b228e43ac45a785360af451382ba8a1b2d0c42444ad88fa102221dc1cd05160b740fa89a712590e2e22a890283f7141c0fd4335851a076417e82ae84db087c388824880a31f9410d805083cf0c0457e41e38b0a14cc2db4137847615e419a4119853209b450f41178cea223c2bc88011012288423b85b9062224dc3bb40eb817a29a204ec09d02321ddc3d8841715c5027608c87b1100e00a40e081e303ce2b3428680eb0876202c0d6822d0eee02b438087fd0ff2050c06d80750e6e1f8431389930c56174432186d70d9e045c2df8929095a1aec1d4809c822f1054402409d847615b4146845b063610e42e4838b0cca17e430f82190bce0ba4023818f026e027408b445b86320b9412c85a681d716843d8823b08b626e430080ea8a1b0464566802903ce078c3bb88070d8204643d8850d0bc601d4313450d82321ec401481c1087602b415b86310ba618cc49e822d0e021ff406d8737009a083410482510a191b0643f88d88bff167c2ff859c8c0311a4460859f0bff15f436040a581460294587443b882e03aa08cc02901aa1a940ef81c1057206d408c8794829706340a44119900e035435281ad0eee039c3ac80e10e6e02b438087fd0ff2) (ReplayFast.packedGroup 6 0xb843c442118aba2ce414f8aa483fb19840f6859d0b361144289854483db15f42bd854482f30cc439f883882a70a6c27288d1064e054c27a8266827f21b406f80a103422b0423183550b3a167c131857d0af615e41a4854502f20edc0ae412591760f4c2658125058504ae2b9856d0fe60ca4437404f8e42037c3a481ed0832218443387a70f1207441888417020e013c3e8819b0346081c3b487b70fe61114181886f0aea250c2f586770d1221b439080df03461edc43787d1040e1fcc2ba80a10fb60a4c48b88d3083221840cd8769088a060c4338369107e1c7c0948413057a21642ab829d08fa0f742ce84f90d02247425583f308de006408083cf0cd210741ae865c809f219c39080a101be07b420c88610f4e1e240e883110fb6208c1aa845304e61dfc143886f122e0c9c0be87f3052615d4209885908fa0f74027812d015a03644a787690cd219cc33783030846190c36b865d0c4a220c17281fd0b5613041088526809f013c095898081bf219c09f87a701be1d240f6c8d309960f4c1ed40df827e1e9c06f814b87761da206fc78901421f6c170813f0f4e037c427834f0e42052c39f8a2910c1052e13d834c827f1e241a7818301421f6c0e8813f0e920b840a58a8b069a03f41398abe82971e2409f874901be213c05087db05c20d3c390834d04fe1f94514876881d7126442c8a0d0cd603aa09fc34f0e421504098c27f0699037e1a780a10fb622ec3c480df05860f4c3d38b2f02620b84202413183061f6c09f861b127a04c4202413f90ce1e24408804d080904c63c4804d05c2047c07e855881c31b2408d8643111e0b8448780e1015e17042e185df062604c4173411b898607b410985e481c30b8436a85d90d9e046c4fb853f0986178206fc789117604fc41f88230e421c7c05680e901ce038434087690e9206b414e84cb0576219c3d381b505ea1fcc163886d01be052c43042c78b3a166c27c825f88aa089e2878544829303a4161413f869e02843ed813f0fe60a4c2ab82bd0aaa048c1a68227029221b443f85790afa0c5c163874908fe1da44ab81950342213c24a825f10c111fe0a1834d027e1fcc0a4886d058e15ec2be8545014221fc2bc87db0aae0aec15e82270aaa1c840a5874901421f6c18b81230526218452b847f1176213c12fca8d04bd11fe01480ed08ca293a163c55702520af20a4c1830aae0aec15e8029015a070441f88230e3e0b1c3a488d301b206941e986810ed2218443387a7035a05243c442c781421f6c2ab82bb057a089c0918029015a155439087890efe060c0e080a10fb620fc411871f032a05d40cc876910c21124163884f11760f4c34088670f4e06b444442c7858e097e59c8858844f1e2417081290e9104fe2ab82bd0576161c09f801101460bcc1a6823704be089a09fc5890aae0aec15e80290d0206d4179813f029a0d3a09fcaff027d052e1a6834f04fe1cfa092c0e90d01037e0e8814a8143202423f829905760af40148125090a050c07680a101bd121614c82bd05761c843b48a7716ae1fa40cf883488ff0a6415d82bd005222ec070868108bb06cc20788c2886f10544274405882e1d22092c29905760af409280de87b70b0c06e868087a707840ef8680877726f42658a770bfa1a021d8c05102b90dc62ab8ab684b706342eb41af91ba224c49d416787ba1b2a042c0fd01860a2c11d86690ce6223c33a86350bb2090c16784750566047408d816704b6021403683730c2606ba16ac23b051a15d432e423586e2272a103c355069a068c3754163846a16ac2a689fe824f15d4173891b026204cc4144107882e21343c081070f720eec429884f02c61064209884b109211f4103885106761b7c0fa83550fa604a40938aa6840f213c2098849069a0d5416a8197034604a41d888cd0c0a0b0c13887d3038214f40fa84fd04dd058e143827f119a065c0b1807705061e7c1398781020e1ee41dd8853106a0d3c3e986eb0fd615d40fa84bf0abe07443878813105e1064209884b10920c7c23e8373145a2b9c11a85dd0d521a9c08085250c3a195c103804b0b890eee20c84131092213c1e987d3145a1a8446e83bb152e0d543cf828704fe14dc4e588cd10a20ccc4ba43bb832e068c466833107750f4e19788b91622049c4c743cb865e104c58884191082275c0cb854107772bac29789ac820f1e0408387d305ba0a2c427832d08262122196c373153d0b56333859c820f041c0d1870c820f041c13f8b3c820f2334083832d162a0b521d8c3ab07b50e9e2df88f506750dee54a83718a0e17da09bc2dd026d0ce619d830d0db6224c3af431f88fa18f431f860f0cb21d5a142c3e507c60d6c502892284df24144488a32846b27742d5420b83b20c241e482b506ce0db4315835b1649048e09180a1154107f62848235074e135a005c4691182167c2aa857d0af60ffc1d8800b06e106be10181ae83a70f2c2a3854f0eb9063e1b986fc82db11f407e804d031a2afc08f82770bda17cc44786750ba626c42028209063e15341f2891501e1027625f8369077624c2043c373145d002640487770e021ff4403809d010e1cdc0b6840f0822200440280090f9229fc0f181fd16b505b604e87771012021c39b880316861f24004c0090c09037e14c8a12815711fc09884090cf205b204ec80710121ddc00487010ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x5b400b803b055604b433e844507e619a434f8155945a0072016c005001e00341e3800f001a0014037807900ee2334352803b05c205b400b870b005a198c45e8a290d2219f400e81e30382074446882c3073e2a5c14181550fe905b601d807900ee01bc0078005001a104420a84190d06233435880fd07ba1a941e3804d05c2198c1b488bd15261a4405680bd0cfa0b0c0d081e5057a1ab41a7829b047e0502020c329008105ae21e816a82d3147c2dd412d833600dc007803912da04b2077c04d126100f605680c9025a066c33e403b801e001400686a5001e001400686fb007619241978b108077003c006800500761a140bc86f701de00f40b688d90dde1c740df801d097e0da445e84d30dce1a4c20982d507ba1c52077c6fb0aae2c1a01dc03b082a1c6201dc00f0df6105c50e803d02da00ec382870b005a00e40bc86f705ae103c14685570e2a236400e86f30dde1c740df82fd05c603bc451403d8df601e403b806f0e4a1c0c0bc86f7007a05ec0b488cd0076003c0028039001a105416c8017065e16fc394417b807600e416c832f0e5216fc0bd4169801e287437788bd0e3900f60b687250e0605e437b8301047600f438a85730df600ec00780050072003416c832f0e5205a434283790e32106450e80c3003a262c38e41698e061bec01c803b05b20cbc394831102da0c04146823b0ae61c14385800f000a003420a8017067210c423e86e30db61b8432288930cb20b9c2c78591083e0ea40b4840906e61c820bdc4190e3100f6392800f000a0034352803d08261b9a01ec1790dee00f417186ee807b003c0068005081e1a140b681790dee0c0411d86fb007a00ec01c8a4d0c561b5c16b82d90ab60c441978411081a1ca400b8477131905e637d8005049e2c1a0b6c6fb00f201dc037803b001e001401c800d123e0a8416d83230d4901062c285b6803b010400e841910c105362c285b70b72053449582f505e60aa40bd414d80220a9c0bd82f6829709c42984041803a218421b874900821f041e28788825715e44574125888623c207cc9d10cbd02c60a6805081330d541a782810dd502261468301055d007602087c110ce1e240ea81250fe60a3400e876905fe022415786330baa24f444e895102561d22044c1250fe601043e0801d0ed20bfc14688670f1207541718749082e213c064889e803b00744368a7303da03e42ce401d803a213c02087c1024a1fcc14688670f1207544048721060215cc2218089055e1744367896f0b2616fc283886f0f4e0a0c4234089803a213c22181250fe615cc02087c106021e244338809107e208c390871f05ba1f6c5af85eb10de20f43d3401d8f1201043e0808910da00741718404811311a404c88c0803b01043e088670f12075409287f3051a0c0415785d10d9e18c44418633127a15cc404801d0f4e0a0c3ba80410f820c042b988670f12075414682af0c6624f431888830ba21b3c00e87a70ba61a3c32b862b0dae08ec41f88230e3e1d24026820d04120944058886f0b7e0c6c58f83910c9a02241ac804a81631d24319893d0c56223c3c4880900821f0441f88230e4220f420787db10b203f4058401d90ce1e2402087c103aa20fc411871f0a0e29c449a88cb1492164c25283670872199420b801d0e9104c609f819f0fca1bac098413f869e04fc1aa412590121c84092814b0dd604c440481250e42052c37587e5069d052e1438898827f0a1c375412b882e213a092c769024a01043e0880905061e9c18487210efe0c9c13f827310ce1e240ea834f108a15040b882f30e9226ac10780bb0fb625943188623046213f428384fb10d904963b480410f82219c3c481d510121c8457682070fb61d2414582dd072903e62cd8459044d03c63f280510436053c12440b181f20a2c11d8225023a0b3c05f80b101e103ae14682e881bf01342eb404180822022039c07300f606a2050c29b0441026652781ec809f16fc53c404190ce01044308437009e01044308a8b01321e9c05087db01be21b4283836907ba03f43c482e103a2013408a8a9304e602f4356876881bf013c020886101421f6c54580fd0b1604fc3b480bd129e19cc2ec88190f110106020886d01321e9c02780a10fb620fc38f878905c2074402680df0802103c427812f0bde185c32980f910220824471827704a2193a06fc1d101421f6c1708499022620fc411885911be106c06f886f02da1da4070c0e70015037e490852d04be22fa020c0990f4e013c06f831101421f6c390812b01d621bc19483310f6e1fcc04183050526141c41f88230e421c7c229878903061f9417081d10ed211242c981af01c217bc02040eb81421f6c48487890b7e0b840e8833710b2103c427844303f50266092884f02960264436844f01be04ac116804f062202843ed883f10461c840758499082205e454588df10de26bc07e83dd15be1bac334866d0fe6223c32186750d9e0a4c1838ae70d72197417285930906130c2608257043214142e640eb817a02843ed8861031a2c9c33985d90f120b844a34099809e0494427814b0286132c08980df01421f6c41f871f03fa21840c680eb06d22c9c33486730cde176444182110aae15fc43f81ed057628c43f983a103821e2404c842314ce0b8402042118b3a166c27c846f06ca1094213821081d7218405087db01d6) (ReplayFast.packedGroup 6 0x13fc1ad896082cf1e140f581f516761f5a053c061082e103c053414d841e0d32078c14d01e20d2a0a6c23703c5037604c8195044e083c192834c80c303740b388050eca0184141814c82cf212c3a28017166e1ef206ec0dd10960bcc064808b061a05f43c2841310aa059c42f417d8f0a005c3de82dd05c61f5c3a2880505ce20141418060829b06741aa414b8b060bda085c1711355018603080dd802e1ef2065c3af01ba0532060c1ff05a501ce12b834d034605b2030c10b00e61f5c045823b0f46105c209859910be212c42a850707ba0184432801d14660b3c34980f312c210a406040618b32105c425808b10be141c2098855001a1d941ee8369061608ec41b87170b4215b44dc81310fde1e1446585eb0d261a7434d843d08960b5431a85d501960182085c7a300e61f5c3a2859901160c2c11d801d10be1e144e58b370a0e0b8c3498b4f0a8e0bb42a8896081bb089c0a840a38192113c4be4073814601ca060c5730fdd028e16e878480e71e8c42f828b00e618c4441808b0f0a272c00e407381160c2c4528784804f078c107823902720a8200bc0730e8a005c15d82c301ba05f200bc0730e8a105c42588d301160704013817d002e2adc15e84cb0eca02b442f87a3089e0c3c283836909ae1a6c34b85d50d9e15241fc402780e61d1420b884b011603740f08027057a217c3d1829b0a0e018c2b9830506d217ac53e8435089e1b3c3b280a302c102961ee85531459028e0458593089e06743b2407390be2014089819f0f46132c1a280a311a20aec161817d004a2a5c14180730fe9028e17888050182067c3d181e102fa0af4265801701460d142d08113152e0a0c039834d02e601e404a810b069202940a583d70a7a16f411e858905f5042e085841a868b132c0a18982833f0bc442588050f0a007404580c10ada272c349888f068a113c3b2813100c6067c1aec2e11411067e3eb8221033e05ec1da435985c20a4c4878a98868b022c11a830f060a1d940dac13100c5030604582f11096201443283370f0a007438b881b106e028403181b506220cbc3eb893305c20a4c304893707c218e443e88dd01820da43388505099d06d604583b5069a0b840fa827312320a0c3d140a191a20ca4050858503690cde2b5857300c6234419480a1036b0d342db81b5046e24aa18cc44f0bd50bc63c2840f02262b6c14c88bb057a0aec46181b315b9045616181c1022905f614e829f002d022e402801d10c6022c209885510be1e141788435066e105c425831907ba1e8c0e889b682bf13f40e084a28117218c04587bd0e8a057c42582f1086a0cdc3b2881b106e1e141a28359057623445038557053e018c3eb859b01da13f400c885f05c2013405e836907f6150c33486730cde223c2ec8883127e29240be43598e8a057c4318785068a0cdc178802901da0c64445435183020d3a1a2c04d1096022c3de860505861f5c0e082e110be027400e415f85e2218c5b2815e85e30bc4431433985760af4014888b03ca11740dd433790c60bc4431846b08b22d942de432785ce0c6e0cb812c86332be428b8283117e166c2be846f139a28644e342f782da123c03c417d824204740c580f4821f043c0be817106a10bd604082f685cf08841a6832b04f5033e18489ea8117022c4258863019e219443f82f511b2217c3d1892505cd0bd604582f31095033e402884b019e0bce59b8744819f033c178c59f0b3a15f42bd85150b79033e42f843505ce1e8c0678063082621541ee836907e619a416a84bf00390bbe17f82b485cf104c42a83dd03b226dc00e408b90c6217c3c2808b02be22a403182e70f460bf4146801d05de208417642ef85c60bae20b874485cf17fc3ff859f0b3a005c28d89b2811715ec56187a311821d941f684170e8a007405d830910be022c171878481171e1438b883701162d3a065ca5301960d7216dc4110f790b3e1b9856508ea1f8c33841638aea0c642928162809301244b842c7861a1d7a154c6750d3e2c02130c32315da024e1a7826102e2024c03c40cf8132081c0cb820e816311f40674005800a02c204cc00501310a9e00284f082630014098413f800a04fa078c00501e10a8600283b084db00141364051800a0142015c0050055081e002820685030014361427d800a10ca13dc0050a81099e00288e884c7001413e425f800a211a12bc00508a5092600286a2846300144204227800a1f92112c005107108860028834843300144184211800a1e62107c0050ff50836002839883fb00141cd41ed800a0d8a0f1c0050e2106be002838e82f700143f44179800a1f420b6c0050f6d0546002879c825b00143bf4127800a1c22040c0050dd501e6002808080ef0c0c093406f86120d12011c00507560ecc02e813902a21fec317824d05d6086c17882ef0046020201dc7c90073001c3aa402d862e0a4c44789370039003e29783310b75003622780c9061a003415a86330ba2175436789670b2500362a5855112b90016007800d000a00b401c800f001a0014016840f0d060f1c01d803d9686007201cc4170d6100b60168b08806f1a843538a2110fa195c5a5402d801e0014006802d0d620f1c331800f000a0034037807900ee23342098683006e04b43484037807600dc00780050072003401e8621129d04b6007800d000a104c34183dd06d2)) (q (ReplayFast.packedGroup 6 0x174c172822f102107fe3a0804d02e20b8c56481ff109221340d081d504b507fe026817105c6204c1b9884d03aa12fc51782b704ba142c1b6863303e607bc0c580f709b505c60ff87eb0f02069442987b9003a157c0b8834d06aa0c440b981070e8208643e989bb168605f442481c1034228ec0d44219865605ec5038605044e069c0148a11155e0c920bec1f505260b8407788c7059505c60ff87eb109a1e043dc801d034a214c1398283025a1e7c0e88171069e088418887d3020e05f43a0417184e605e40cb81710e8222e40be87d283ff1e043dc801d11a20a6c098813f057a070401480ad03fe0a0c096888b032e03b20ffc183040e2bb43a087d305c2251c45880ee834b07fc3cf81a50196095c3f583030ec2089c13f825e834b21343c081ff0f3e074400e8219034a09ec083831106a614dc118826712ea1f4c424885103ea141c13741a5834a1d0419281a5003a1e0442681ff0f3e0864115804d03a212fc1ac87d3122207d417089310c2a223c34f84df1496147c14980410fd50d6610c81a5003a1e0442681ff0f3e1a64115c8130ad616142bc87eb10a2272c11a86930d3a112444786430c3a1d841ac822714461f4a10cc1ff0f3e21343c0801d034a204c03d852f001e0cc457583af12ea155c2c187eb10a20bdc4e5840b08261a4c34e8a650e82223c321861d06b21f4a0ffc781003a0a0c039835515020d343a087d3065205b41988b43012a023c42489a9112a08f41e041a58456160c2c085cf03fe08640d2879f05060efc29e81a70b5e0d4a10cc22b0b060862115caeb04560f4c11b821987820862115c22b07a716e400e8311065e041c3e98741034214343c0422b847204b403c81a7059e14f42d9835284331e7c0d2c1a510a215e445f85330a2a143c2da82370b9d06964268781003a272c2838693034a1a7c3dc81a11092241451681eb14b21f4a0d2c1d114661a7431a82190fd60bf449c822b05c61f4c3a08231034a275a10cc585065216dc10c851f10920dcc06843c58ae6226a1e1c2e30f010efe0b68283077e0d4a1e0c5190a22173a1dfc283033201e4297800f046e0acc4d4853d0a32173a1dec26900f1086610c85b8877702641a681a701010ede40082619676098448043b5833e08821d8c5790b3a2b0c258417582ea0d4a032c0650ae1022e032808a86b301941ac428580ca0a1212ac06504a90216032808480ef019403b412f80ca04ba1d5c065099d0ea603285028737019443d403180ca00c21ccc06513cd0d6e032835a81ef019407b439580ca2a621c8c06514850c4e0328312832701940c942cd80ca0b321c4c0651189019e0328066870f0194325438580ca1992193c0650bcd06ee03285de80db0194036419180ca171a07ac06501e905f6149831703ea0b8441640b7918e03ba053c6050d7a06ea035c327044101a602c808080cb05f441780a710860e241c3838500d601a403283bf077a20ec1b4819106fa1c4c32981a110fa110c43a80b7003906460be882f0322159400e417d882e1cf4207883307221df40be801c872300741c48387070a01ac03480650aca103c389435183c6167a11ec5330919029e00e80a7077e0ef4207883b105e12fc1b480b7114e157c27e80f990fe166a053c01d1066159441d84bf014e1a9c32c823d105e03e43be423d87820efc562420b84161674216817506a1082e178823d06a2125a0c8c3c1077e0ef40c840038006082a16fc56512c1061e2b2898a810b0b7c04240ab830e02aa030c2e300c1058e2b2816281bf0b8c06f41c98aea116a051c30d0145046e0e4811a86bf0c2c1af40cb8652032a1c7c56515a50d96171889c86c71584256410b82e6042a121c2df048506a624c81a8869712642394349893211ba1a2c49908d90c9624c841a85f7126424a42f78932124a179c49908e1005e25e8016834f069c00b41998332005a178c451002d0bae25c8016834b069400b42e7896a005a16ac4bb002d0b3e1ec8016856712dc00b423d8966005a11cc48b002d08de24380168433122400b41ff87aa005a0f1c45f002d068e23180168343104400b419f8342005a0a8c151075e089a001c003003906461ee847880070644001419d8832005a001c0030e7a0b8c3be41918476105c41780b71075000e0ce882f00061df205bc3c3077e0ef425f83691579000e407806900ca1c1c1e083c3077e0ef411d819f106610bc1ee867f0cf619d431a860d0c1e1a1c0be89890702138c053873d06d607bc101854f0566032405b83f10832000c00b8607032212aa0cfc3c3077e0ef411d87fd08261cf4061804d0702194432d869f0c6a176427180a7128e153c0c182b303ea07343e782190f3503e60be80f8833b08ec20b840f0e7a20cc3be817d87820efc1de804d0702194433a869f080615340534167882a005a07cc4170e79029e1df83c309b9022e07c806680c3075418685d6802f00740308785002e1f5c0458b4305d5022e5898060802f018442f8785082e1d140268167002e029c3f740178f0a005c3de81d50476018425f808b07da05f441b87170ae60c04146808905da18ac318850509fe19742e9888304120ee40f7835b169d059e3c2804d10be005c3de81d5047612fc045806102fa20dc38b8865081e15b442a880506e60974517816703de0d9c1b687ef06020a3404482ed0c56) (q (ReplayFast.packedGroup 6 0x743b787a501c61e4414c82ab07da084415d81b3844208645ab40e3806e013408a82e1013a28a40e0875105862c1415d80e3053a0e7a0bbc76f0f3e1e5420781770f1e00744558115006e1e840a387a9009a0dcc5a1879104c206cc3c98449031a0c1c3d28573036e22e450d80f303d6273c15486510d920e0424f8590836f04540a387a906220cbc3d585bf138905de01b840f0f421e5c3b782e3009a05dc07980fd0f221e5400e87a5037e0dcc12e84bf145e07ac0f781f306da0b6407b808302f505de3b787a5081e1e8400e81d5006e0b8c02681470f5208ec15586f106e612fc5a1825d145e1e440f581ef06da0d9c3ca8b3b0f2615cc146817705da2c5c27f835a83671e3c3a880370226281c10881b312b5039e07389bd12ae28ec0db802b0db1051e3ca81470edd057e593866f1106025c0af8670828f080c3a887a5022a00dc00e81470b36167427e8b4908aa1e7c4738b26828f080c0a3878f006e044c2ab85790afe21fc15d8215122e1e4c0e08791062e05f2101c1470f1e1e944de8203015a039c071879f073e0a7415d81c1003a025c34d85d5129610d4105c2130b39080e0a3878f057a155c1014147828e1dbc3d28037117a086a0a3c0370ede0b8c0df81470f221e9408a81130ea2063451480df0f3e0bfc207807c828f051c3a880370f4a04543b7820b0f42127410dc79f118211a4109c57b0afa27cc2cf420b8ede1e9401b88bd081e1e7a0a3c0370f4a045405d876f12ca18cc49e8364822b082c0b3879f03421e8410984fd028e1ea43ca876f006e013408987a5140622f43c7859d022a068c3c8821585320ce2105c1670f3e06841098795028e1ea43b780370226155c2bc857b0afa165c3d28913117a0eb43c782bd0576082c014888b002e067c0764213828e1ea410981470b361ea2109c57b0afa0d444894085810a0e32108c78f0ea2110430241158f1e0f7417080fd152602b405e8751033e0d541398114828f2a243b787a50f2a00dc00e81470f220ed413081670ea21e4c3cf8573017a061a0a3c03d006f051c3c8872f0ede00dc00e42038b3a166c22c8b48828f084410181470f3e1cbc3b7801d0826084c3d582650f29084e3d08373115625144d087a4842306743974203828e1e7c3d4872f0ede067420984430f420f743d28a0307e619a4337869f0c1a00741b98905136e07b610188e283a70dcc0fa856907ba0fcc334866f0cea1a7c154860d13221384080837d06fe131c26283cf008a0e6a0a3c4170e5d00de2b384130f420dcc20b87a5033a1e7c1b48a010b4a0f7401b4079860a15cc26886930d3a1a5c32186250d9e0ba411981470b25014e02a8053052601e20b7c521042a13bc322891a82bb0cbc47685bb02b3160c17b414f85fa07641e4414986d20f2209ec18d0bea1d7a09dc6330c621754441847a8273241435386590d422374354863506e612fc0ec828d169a0ee415a85090a0227041c285cb042606c2009c1e305e2004a078c3670a12229a06bc57707c62c5a066c28d05dd025e25f89fa80f30a5403b4075884a0bda034c3e703d901963a0873514da1caa02fc8a909f626d44f6405d8a1e2d4202cc50f0715015e06a80e9035d009e265802680a30a0c3fa824504d20d32013c8bb0cfa07840a4402383a613fc43c88dd11260abc50b828f00c9008617081d113961adc07740058b160c04186842b0fee1db403a800507260e7451e864900ba144413640058046009c02880050042015c2c4813d0542016402e821105e9008603a805f02ba04ec09c8649005218bc010824d04360eb404b807880a3008c366805102de089c0a7813d0436098c02b40238046014406683b300ae109c21280d704fa01a40ac40d7819a0ecc02b877b004601441158853086a01d40568a8701ae1f143a68aef0ef61f7c145823b105621ac1b78a9b0f1a0c4404081d50106257c31c82cc819b033453a80810506087a066c02300a208ac4298075038203c4040832300b21f7c0ac80ad150e00a43e28649019a1d3457789630c66175421a894b10d5008e09e805700ea04ec01186488457119c22b8056843f01d44a0824d048e017410f8649155a015a102c2e306160ab207cc2050a1e03e2102c9e908b2265a0d4c3dd136d05064dd81a881af035c0668648826b08144bf890481b312fc1428321071d02460998135073501fe0cd80d900fe097c1a7816d0122222c0a041ff8332069c107816d0699073e0d28354829b0cbc1a0814c834b0934123808f0349016e1c9834d0656016c0bd41a582e60ef20bcc225066205e44e9410b80de200204cc32301320d34085820e832f06640d3807881eb07d402680ef1566070c0e7827504ee03d2037c01d00de041c188834d00de041c188812d032e0d3a037c1710e820f0c11583110e8205c40d288530f0207fc3e98317063a1fac09887611592099c145881300de18ac318888f0ba60e520ffc22b062207fc3b0834d069e065409641ff84560c443c0822f03fe214442681711592075418682b70c62220c4e5826792aa1e7a0ffc171034207a40ff82ff0fd508be0b88781109a07543a0818d01be0bfc1db87ea84571e043a08171034a214c42681d5016e1f4c1db87eb0aea08ac3b082ff03fd02de17180b7068d08ae146804d05c608ec0ea817d0fa60a9c3cf82fd12720bb431586310c86) (ReplayFast.packedGroup 6 0x1d1c0f384bf018a15fc41287350a2a2cc439580a70e620a3417f80010e822b240a44001818a15fc39a8737104a1454598872b014e1cc417f828d0e8e0e842bd856b0aae06c403a873b0e9a12fc39686e50e72103c1c5874313de0dcc23e803702560f8c09c81eb03de0b4c00083110a0205ba053c8250a2a2cc430281e307fa029a062c1e70e8e06c446c80c5081e1d040e7869b0baa21dc395821512a21cc2062c73711b200dc0d880750e761d343a384bf0e5a1b9439c8743064a07a41b9847d11821cd439582150aea0c0c398828d02560f8c09c81ef00060004280852101a10006000835a80070f3c078400180020314001412b8c16100a03dc3e306b607bc09c40758af204ac476869900f601d41fa41e7838227245038730836306c40f1c9d90b3906c60d8850f03c620942cd41cf812e1d1a0e3c2130d2506c617881b0829f0a340a741b183c623ca0bdc3d7006d058e265803680bf21a43df829b00bd055e18b8305074d04be097878b0fba103c01e885a825f08b4089878b1016103c0b3885b009a21a409781d10ed6063400e825d03d62cec031830301be006414c88c3143e222c15f412f806e105c3a5804d0e4621a40e8803d0fba08a400c82e3003a04c41b984bf04ba018c51781ef0aea0cd40f3828d06da0d9c31582ed05be14041ad40f7854e00da038c04d0ee5013e54b804f00e20bcc17540718996067c4de815705860784038404f952e132c11683ed082e22ec207828301ee067c1248a6d000e28ec12f806302b607845aa86490d62013c34140f787fa22ec26582c303c206bc106834b02cd01c60d7820d0689006600e801901ee1dc43df812f03a201c2097c7bf06d208bc39880190ee2013425f8a2f06e60892038c0d30f8a1ec401b8283045e1cc400c87710f7e01c405e82db07761eec3d78b430aea061c3d640718f6200dc141801902ee1d4a00cc0190f7608bc39887710f7e12fc06987c50abe1ec437a840f0f7204bc35085ef02f600dc0b1851f00e2137c3d682a70ea6233c59382010cde220c04b417b845e1cc43b887bf01a61f140fd81d104221f0a0b1c7bf00321eec20787b906d21dc41178731009a1bd406987c50f6204bc3298383079a0a0c29e84fd0a2e19c43e186970ada16fc4bb412f91ba04bc33881c103a213f401b8283039e0d32084cb4711c5006611787310ee201343df84bf01a61f142af87b10f661bd423e8b4306e61eb4084838f13220d8c2a883e501e603ec00c8901120a1ebc35486a702c6195c024837f064e06ec1b68367070a170410b81c70361042611784010f621cc43b88b430f5a1efc33d860f120a07ac122828704fe05ec08482d902220d3a122c0d30f8a1ec411787310ee22d0c3d687bf0cf6183c48281eb16761ebc2ba855f06e612fc26e851f003201343068381079a19e436e867711ba19fc2ec853d09fa08e408f8201146508e60c184a706a60c44218422f8ee2034c3e2855f0f7e067420984170f760dd43dc40f782ce1ee200cc0f30f6607ac0f781f305ae0b6415282a302f61a44041801901ed089616d87ba843714a425442138aca0dcc33a869f0dfe28820bfc225006d01ee197807b02fe07b658a8a6482b316ec0ac85b682eb0ccc0ba85ba824f115449040d38f7e1ec409387c3042615e43988aeb0ee2034c0cb821b14461eb2093c7b1003a049c0f68731045e1ee420787710f762d0c3d68231069908be09387b1045e1eec1a68233825a14dc248422f8ee20fb40f68401064a1ec400e83730aca1efc1b48731168616943d68a21144611dc007819683db00743df8417082606743dc87bb08860da41ee856506e626dc1f986690cde1dc434f860d03da209a093c7b1003a1efc188832f06521eb43d785730526049c3988413020e1eec0528770824f1ec419787ad003a049c3dc840f15761dc2093c7b1065e1eb419487af052615cc0b6828706620c4400e87bf045e1eec09381a0845f12fc1ee83570c3108ae1b680f6844f0a0c01b421f809a027210dc1a1007a1eea109c7b10f8615e4575827b04ad034e3e185790ee2034c3dc88d9006e074400e8211812e1a6c2ea8b2714161d4a069c7c30af21ec410880d308ca2612108c01d0af2168458d840f0f762d0c4bc87ac81a7278c20780d2814b159c052420384e607c20fdc5bf0ada110c0e881fa824f0b143b88b2d1452049c3a941818cea0f8c32e8421071d03961b9838f08120f8c07d838881c31404284838681b70f841ef839a81a714ac0c08a46802b0c0c2ba8aa3052a0242005c10b002a00b400580db118215f42bd84690b3e145441282e30371005600a802d88d203844f240158016059c23489e91152018c2cf88c10af615f40168515002900b627e828d006e0bf406980e501b602b451581af0cc60764451862b0c6618c40dc802d127a174c44183eb009a251c4fc8209102229240c4825104a906fe2bf87f0836f16d42db833305ed066622488e4830316dc0c082f682ef067c1aa4147869e051c1a6409381260d320a3c199025904561d283a30705005e0078197002d038e2d68239025a14f201bc76f01c61e3c01b81770f4a280c56740e38ede00dc08981770f2a007408a81470f52110c1f687a5009a038c3c8829904c22c0c3c986cf036e050c0c680bd060e2c9c3af86730f561764599833e836f05dc01b81130f2a)))) (q (q (ReplayFast.packedGroup 6 0x7bc0f9836706da00ac28f804100c60c0412d803a80570dcc25f823b09ba034435086a709fe237432b865900960362013c32f11ee0572012c28d0476190c32e84ed01d5004e0158013025203c4004401380d200ac0b18057148a009c08580ad00261cac01286b1053e0aec0e0894d0cde220c04b801c804b00ac004816302660094468805080d3015c3a38009005604a407840578012015c0898163004e042c01580ad002601a415d8557011e252c337801d044e03c44418671069a13f40d2408f886a110c2ce810480d3070402b802702160da4009811302c600ac056801d012e1a6c2ea894b044610d4105810480af004c013810b022600240b1802b015a2bd40c6801d044e03c43c3834d04321f6402b82e100c6233c46885f30382174c077404f809e21ac00e80090056013c0bf814d0142018c0c180ad00af1e1c3ec804d05c20a4c1138121069a17b4188888c809f044c0138013064a004c01580270012058c089804f044e03c41bb834d0432048c02b825f07d20cc40b68095011e08040bc81cf026605bc574405782e62a1c0a0404f8012009c085801301ba026405087df0f1a036c3b6402b858604cc15e829f03ce0f1c12780570d620b8433180270d0a004c0158a290cf900ae0158069009e0b0c05281e5041e06540b040a58056079c15e829f058604cc1e3824f00ae1ac41708361041a009c342855b051218140098355069a097c0878195062208bc17d8a8d081a1a0a034c2bd0aae084a02bc02b03ce0b0c09982bd053e198c106824f078e155c14484e500c6009c009805700b2166c0cd81e306a9015e34286b50ae6007420980a50d0500ae0f382c3026623243524027804e002409e804e804f009c02b88bb00560b0a02bc6d900d20ffa013c41700ae045c20780d501d2105c013817f02c60f1c0a68b0b0d0600f4355405781aa03a414e824f1616015c10681fd081e0f1c01e85da804f009c09ec2130416155c1fe82bc804f004c0138133027a00240278417117606643468649041a06bc0fe86b112ae103c2b685bf0d161a0c493818d089211f41f781e18622089c1a6402791a20fb4009806311b60aec51d88bb082e0b0c01380e91616063432486b5049e103c2ba85bf0892158c18b83ef08fa1a0a0e5caf10e9501a60f380690581056e3ee815b0e9506f64ac872a83330a7c09982b9050105a61b983dd06d212fc1f986690cea1a7c16f865d08ea2414164873282b72d0c42d40ff8aca180c09586a108ee05a426e4069826601a2022c36903ea28b41b981bd01fe1a8408489a10a0a270443e88dd008a0eaa009c009002607fc0bf41058e962694082415585c2087a009c16702160674108800902c606840aa815b048a07843a1878310b60b8442c804d002602743418227029207040128198802701d40ce8167137a004c0e5415b82c60b0c15e8133053e056c358803d0d050916122856d02ce042c00481a102aa089c0788147047e05dc0cb82d500c609c429e84fd048e1d8c1b4844f060e2a3a123c167033a0782108c1a102ce067410887d503c20af41618133049d08460d082470c090556004816302aa0af4161829f0266198a0aac1a1048a215c3c3819d02ce05520f0c009048a05543c380ad0499072e108859f0b3a03b40e581e11365093600e810b129e19bc4418671012e13f40e0822701e206940a3415582c6068408580ad048e09340d8874b0e662914395844f134619a434f81550e8d09360d0824702c602b4026825105360ae4031824d049e009402842518576070408580ad003a2d0c3ec84bf0491093617080fd103909261b48aa8848f058c08c42458f1a059c0d08853033a21740b1874d045e02b408c804d07ba1f7c17080fd168a21aa117c163057a0b0c14f81330c9108b63a687df003a103c5a1885c80eb15ec117402b827a00aa01bc075006d013e0278036801708b4005407f845a01fa0ffc1ff006d05360a6803684830ec401b417982f200da02dc05b006d08fe1dd8036804f009c01b4099813200da028c051006d06960d2803681bb037401b40cb845a032a10ac22d0429054e1168152845f2b0c01b4225845a222a10bc4f3006d084e46c803684231ffc01b420f841e00da100c9a9006d079e47d803683cb08fc01b41e3848200da0f0c513006d077e116851c83bb08b40f241cf912a00da0e5c51b006d0666126803682df146401b41498a2e00da09ec1df006d04ce0f08036806316fc0268199027a0f4401840db85c228a2066c3730cea1a7c51085a309c5011e0238a54815f15cc22783fb0ce619b431a86cf01b6033204fc297026602bc1f2809f0cfe101a09cc3130156064206dc0db099a235206dc66d0d9e19a40e581dd047615cc14688d50cba13fc28280da800b001440640f1952e00da02fc05f0fe101b6036827881c7065c575800f0566038a062c0c5002a167422a80a6818b005427c8a630b35029e00080150b3616740d888d9153a14ec2998059069a0d54192817302a612340a040598b3a13e41a4405383c601642cd40158af600543a0838b03c500560d88a910e56111405380370afe1cd418180010e660a4c2bc874d062e20941d087470aae1b9439c872d03a20da40628aab07f6140433486730c86014c00a8045003d031605680c9057a1cc2053c57f104a15ec03ac51b050609ac4f74001803a) (ReplayFast.packedGroup 6 0x5c01580d3001e160c575814b050e097c01e80130196018c00e8011064a049c02040178056034c00e800f0b062bac0a58287007a12fc12f8083083a004c06580630ef21e0c376872d0e9e23bc1b9801700221dcc2ee829301fa1afc04f831101560b440fc87cd037602e41b681db00860154070801f1655005e007858315d6023a007c00f00e201642bc802b01a6004c0658063003a005c013803b081e01bc034803d0f0e006c119403b804e00ac06980130196018c02c8579002e0c142c0856b0aae007400883251142255c01d87870ef21e0c37687730e5a06e43a784bf0a0e01441b985dd052603f41d08449122a164c06b809f0d9e0e6c2e186550a46012409c403b8076015e42b8ab50e8d009e02c8579002e16042b5802b01a6004c0658063003a105c209807f00de01a4221881f0e3600f43c388fd10ae23843b38287046214dc1d0837307ba05b43ec85bb0526074c23b80ff06d62b5456284c7098a02d433b839b012217a200bc02b01a6007400988690f16074400b8417082601bc036885a802f1e2c00e874b002e00440ad40178056034c00988690f16074400e840f00de055408687dc801f01642c085790056034c00980cb00c614cc29d853903be00f412f89c7002e003c207841300de01a402b400f8056034c02c853b0a7214cc00985790b02077c4e38017003a00f425f817504be13f42ab80cb00c6009c17b81591142003c188816d0106095c13d805100820aec3c187730e5a1e2c3a781c106e603f405585dd0526245403c809f04b21f32044c1d100d9005e00b85b105ce0d4a02ccaeb011214cc02c81b7011f065c12b40598056034c044853b007a14cc47680130196018c20784130342016403780390e660be403489a4811300ac06980130196018c45f808511da16dc199816d025a00f429e82cf036e103c02c8088810b00ac06988bf0026032c031851f0a6e00f40398085081e068402c8699011301bc03487dc810b097c01e88bf00a201c6071825680a300ac06980130196018c00e801100821e0c3b9872d0f161d3c1b980fd066e141c182844912f61b242c940418026056c182803b8026056c0de8337089208d2015c02b007a0a1c0b6803b0a6e16da01dc03d0f0e089c139801d0af221a4118843b0fb100ae028802b03aa0074020803b082e01bc03683cb0fa901b604b869b0cae1a4c33a836906e60f74510819d06fa126c4db403b80760104028802b003a12fc0ea87430e6600445118167033e01bc39580c9049100ee0208051005600742d08113117a0b8c0378167002200143ea815b007625ac05d81bc80830144015801d03aa0b1416e813700da01c43a180ef017601041fb407180a200ac00e806d026e02b432380f305ba075420b806f013a00fe064803f120e1d8a036c1f505ba0a2c0ea832d040604d2020c617037a21e444381510c52094a01dc1d5009a09740f986f90f9600ec03882410fba010403082b7030a062c318806d146d01c61b981d5097e0134517836704ba07cc11d80cb019e0c243e3862b05da142c0c08501030a062c1c440518556103c00e806f097e104c0868051011201c2028c773117a104c399402b8f060074015877300a21cb40088167144601bc07183dd09fa254a028c02b07961dca015c01d097e1e0c1b9828b00561cb420b807300de0a1c11383dd02da076407f80970ad6071a015c2c5097e0dcc11d82ab165a03f40158311065205b412185a900c618f431f862b0c1e196419a84dd0812147c23b817b148e23e42da402b8dda0214037828b097e0dcc35f856b0af2161407f878b00c60f940158167051603f415582c5165a063c0fc81f7097e0dcc3bc86ed13aa014418a83130f9a274405f836d079102161ee808480b3104c02c408b819202ba02cc2c5081e01bc01e805901a601c400e84bf0113022459680c3051622f41b486ed0ef200ac1488881079218cc09d899f0baa13fc282816b0115022639689c905ba04dc04b80c90d3a1cac31a81510112018a038c0d3081e01bc038872d0e9615e400e88770e56032409b407181a60b14207806f165a030c1cb8579003a084c0ec8097110a258a02cc40f00de004c0d080cb00c601a412f805900af2d4c02b406980260cdc22183050bd501662bc88bf047a016202bc0130e56029c181874b066e0c62027c01303a2055201ec34d0f0e01cc00e801b865e1f64194806305260c443a382e1126e18f42e9863910f207d4486881f0036034c01e889710d215e4109804d01ea2b6200dc32f0fb20ca4031829306221d1c17089370c7e24f431e85d303ea24340b680830e36207c2d0804f168601340be8ab301ea215c08e81c3023e006c13a81a1081e01bc05985c30312064201ec21d0e8e103c01e885680a30dcc14582c504760aac59680fd048618643f382b10c7e0f940fb81f9017e19644cc87cc80570c34180874f02a2018a002c009005600140868027002214bc13d8a2280230cbc013852f002201440888a2280a30cbc0f6401180220a9406040058f1a21ac00e81d5000a1d3420b841300de217422181a8800b075400282e3009a096c3b680f70262141c3fb828d05d900ae3ec87df00120144037840f00561f52028c77303aa007404b869b0baa254401d4041861a00ea015c77303aa1be43e58009082e00743998071097e0b8c1b9825d145e)) (q (ReplayFast.packedGroup 6 0x195c00f80210f061d3c46b83b5000d0086026802106fe00e41b983b50ec5009600080090086051c0318081034e04fa00fc30f063100160048011001e1d34435800502ce01bc1b4801d0f1a12fc02688bd0032004c0d081d1010e2172002c00100120014207806f0886003c43580110e9a00743c688bd0032004c010850703a21f7c55580ad0c090016007800910d600443a6800110ba007c037801d097e1e345a1822d000a0064009822904c21db40318ac7089215cc1bd401f802200561f68324801700241138176800700240098227047e298400c4001802a000c004801102ce0684037801f0002002c3c581b1003a02f43c18773129e2b2c46b400b80021e2c000801f0012000c0b3806f03420054008800f036200740f480bd0f1a1e0c0318575030d000600f80090006059c03780150022009400580010e95002e45e800b0031009600a801f0012000c0b3806f0342004401281b1003a22f405e84bf0032004c0e8815504921f52012c00303420044015401f8012000c0b3806f03420054008801f004a00a4015c15b003900a60048003002a009400881b1003a22f400c804f007100960088025036222f400c8013076a0852012c3b50ed5007e001878b0e9e068c52e40158006002400e8869005a1d9c3c380110e8e0134007886b0abe059c0d0806f10ae015c05e83dd06e6002c0f4801900c60b8c17f828d0aea28545908a4d12e603ec21a844d087e05143158183031600940548a5f03e60332001c0030f0e000c014802b001200b43b380110e8e01bc00e801f006e052400a80190076002c01987d8806f00443a3804d005a1d9c27d859b00c615ec2be88fd006e0c0c01987d9001600640e682e304b500ce170835d0c6e233a016cb6113da166c5988ae0804f00443a382e10012176432088cf06ba009a015c00310d100a60018869000600a42cf89fd13d900a6001846508aa27b455c88fc802b0734015400380060054014800900de00b42328a5c805b00b42bd8a5a805b167402e859a8053000c3c5401580061e2c0018015005a006400e83ed00222974014815f011900a600985570af615f42cb82bd057606e41128029166203b2016c009005a085c10980750afa00dc0dc402d8186007425f800903b20da404b814f0d36018c2ea8131164e1d3a00ac00300221cb2001c0090022000c3a5801510ee0074109872b03a200b43a0801500a500b604b869b0baa03144a880188017050c00980110429000e00880030032004c00e800b006600f401f802d042a06f201fc011064900f60ad876b04520c92019c01900260744004801d009a103c0b88155012e00e434e85d9006500d60d98a068067002400882210306086459f80931171002e0048003003a00640a1800b081e05c40af8b528017050c00180190026004410a800a805f0dcc14c804d0232287c0d681eb120a273c353865706fe012c115400b8012000c00e8019002600440ad815f00de002c2ab857b0afa0af415d80e907fa2ac40ee400b89f2166c2ce850f08aa12c45a185da8007007c004801103aa22f4037840f003a000c113802f0016063406f82ff069a018c191821702b500be004813101ee018c0038317016d002e004822700221dac0de82170426052402d8ad0800712fc20788bd05c60754026812f001600ac0de86e90eb61d8c23e8373000628bc1b6807d06e612fc11d828d0aea0bf4176812b0a0201ea015c18d0612037a00fc0090022003c3a68871003a21fc07c886b0f1a084c3b6804d03a2007c00c82e30612096a00fc00f01f21db443f82130f1a21ac008874d042a057c116806e802300ac162800f033a0024008802f00c600fc0198995003e1e2c4388317020e0dd400e4033801e010c02480190066089c1aa834d03360c4401a81070e4e20ac01e876c8093010c0198012807f21ac4348317020e00fc021c301060a01060098018807f0de42098856807b0da40454035862e16fc08381250daa1b3c31a866d04a625443a740338a0e15cc019836908862a3a017c009005e081c14380808023105c0158009003a159c209819d001e01bc008886b0e36207c3c3885703ea11f41b9831f144219ec306860f0096138427184c7098a149401a803b15ce040c08081bb064e17041cc836b03a500ee00c80130b16018c0df805f1152054c27d4035801e21ac23e82dd137e0d0c013c1b50ecd0046004806f082600740ce802b001e009c00c803503aa0b740088647026e027407980ad007d00d63c1878d08fa0dcc03689bf133e28fa013c01d00de104c00780270f061e3423e8b1d049601b2013c06f003a159c013801303a2104c00e800f012e022434d885d0baa00d42ab8371057a1d8c056894c806b074404b869b0baa1a7431286930c86205c2ce859b09f210d427e850f136e252c2ed8551015a2d74272876300c6031c08d8303062e27d403b402b833a0074004802b00d61dca017c34f0636081a015c02f003200ac0048033882e01ba015c02b0012104c019402b8476003c1b9802b002221aa015c94500122684015402f882e104c0858009005e00ce03587d4805f00240098089005701ac3ec400f801e0022013c035005e00cc084401f8826216a00dc67501c9005e3da805680230754036400f801e160c575814b050e005c2da848d046e01cc0084017801e160c29980848023) (q (ReplayFast.packedGroup 5 0x11d40c382df02d2026c33486930896075c1d54003800e002400e8001000a003425f80030b7e006c00c835f044e002c037840f0abe15b41aa834d03060c4400b804d05c6075405b80610ec61ba43ad875508fa0cec57683ef0db6270c2238022802f001c00d80190012002c037840f00060014000874f01621e0a003c009003a0004002800d097e000c2df801b00320d7c113800b00de103c008813101ee018c5968007008622d40f880170f05006e004800b00de006c21a80e70002000c00d84490012002c037840f001a007400285bf00221d8c23e81c50a4a1d3c3ad8763037a00bc302401b8002003400985070012002c037840f003a001400185bf0ada163436786d30d2e1a3c51989cb03822344031801b031a1e0c3a781570452001a00dc009001601bc20780050002000c2df88b70f05002e00e8001001a001400185bf0ada0024221800b0032004c283846080170da422185bf0ada030c005894b14f6089c33784fd1106025c0e08355034a0d32006c01d0006001400080090022157c00f82c50f0e003442b840f00de008400c82610036018c2408043004a181401a8af4804b110c2df81250d9e19b419e86d30d1e1b2436b86430ada02f457b80310aa20722010c5bf040a0b8c2fd80f70ecd006e00180010012007c0068857081e01bc22180050b7e15b4130806300861acc0c18220801b007c3c3804d0012207c38d80050abe000400185bf08fa07142928521001a1d9c09880f700c6006c021822906f201ba00dc5bf038a1484292837308fa157c00c830b039a0a3417188a509ee18ac31984470cea195c00d400d86e60634250800d095d007e3c380050002000c2df8009003e103c03787d90886009c36a89290086018c0988767058e0c3c020401f8022015a00dc04b01c900361e783d100361a1a001c0090006059c037400b8a0e0da406181d900160e342a8854d03562c32005c1d90a0e19cc337863511061354586400380020094002856d0012004400e855f003e1e1c38d881f009a000c00580190342015c42b83b505320f741b9876715ee113c05e8adf15aa19a42d180cd14a225ea005c0c305c6267c285892f0c6618c449e85d50ba604740b58209008e05940f9832703260ea40064003803e1e1c026881f0002009400280090026089c001800b003208fc3b380c305c6018c22780a3133a276c4b983c507be194c3158183022a019c321835309d20c4448d401f803a0094000800906d2007c45e80c30ef21bb40108227001608fc3a780af00c5008606184bf06d2076428383c90aa2254a00fc369003a0004002856d0012006400981a10a0e19c4349869b0cea) (ReplayFast.packedGroup 3 0x1c0d08003002200240038747081e01bc39c86e5000200142b685bf0e5a0e440fd80430026018c00c8131061a1caa003c011000e005400880030e86001c002847d000216fc396856d0b16002400e800b0e661d1c25f800d0026089c07b80190e56072c163830d10e61b2410d86d7047100362b6835f0da20064021830f00c9002e002801100061d0c00080070b7e1cb423e856d0b1600240fa86df06762bec03181310e56072c0f0830f046a1d1a003c0030022001c0b38740800f000c008872d001e23fc3a18001000a15b400e874706e60f7439c86e506d212fc02289a10e66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717922 : (runProg 6 (evenMask 217) (s1717922,get4 s1717922 0) p1717922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h32 h36 h56 h58 h60 h92 h94 h100 h120 h122 h123 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1717922 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4070 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,Z972,Z2170,Z3458⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,Z2392,Z3733⟩,⟨Z509,Z1507,Z2760,(R Z3909 u32 32)⟩,⟨(R u71 Z751 71),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3142 121),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4092 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1064,(R u37 Z2290 37),Z3525⟩,⟨(R u65 Z415 65),(R u121 Z1274 121),Z2444,Z3786⟩,⟨(R Z572 u44 44),(R Z1574 u32 32),Z2817,(R Z3930 u115 115)⟩,⟨Z800,Z1905,Z3211,Z4009⟩⟩,⟨⟨⟨Z155,(R Z4123 u115 115),Z155,Z155⟩,Z1115,Z2340,Z3579⟩,⟨Z455,(R (R Z1339 u94 94) u122 122),(R u57 Z2493 57),Z3854⟩,⟨(R Z651 u69 69),Z1598,(R u57 Z2920 57),Z3951⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),Z3319,(R Z4029 u115 115)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4148 u115 115),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1161 71),Z2370,Z3666⟩,⟨Z482,Z1402,(R Z2618 u52 52),Z3885⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1698 65) 101),(R u57 Z3011 57),Z3971⟩,⟨Z907,(R u57 Z2074 57),Z3385,(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4074 u32 32) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z994 u52 52),(R Z2195 u44 44),Z3477⟩,⟨(R u7 Z342 7),Z1235,Z2414,Z3759⟩,⟨Z531,Z1517,Z2772,Z3918⟩,⟨Z765,(R u37 Z1880 37),(R u121 Z3150 121),(R (R Z3994 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1073 u69 69),(R u101 Z2310 101),Z3551⟩,⟨(R u65 Z430 65),(R u121 Z1280 121),(R Z2456 u44 44),Z3792⟩,⟨(R u108 Z585 108),Z1583,(R Z2830 u56 56),Z3938⟩,⟨Z806,(R u37 Z1913 37),Z3234,Z4015⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4132,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1126 u94 94),Z2345,Z3613⟩,⟨Z459,Z1355,(R u121 Z2532 121),Z3873⟩,⟨Z675,Z1605,(R u57 Z2924 57),(R Z3955 u115 115)⟩,⟨Z871,(R u101 (R u71 Z1999 71) 101),Z3324,(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4156 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),Z2374,Z3707⟩,⟨Z486,Z1472,(R u37 Z2710 37),Z3897⟩,⟨(R u7 Z716 7),(R u36 Z1726 36),(R u57 Z3015 57),(R Z3975 u115 115)⟩,⟨(R (R Z916 u84 84) u114 114),(R u121 Z2102 121),Z3410,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u124 (R u108 Z2255 108) 124),Z3501⟩,⟨(R u71 Z363 71),(R u57 Z1245 57),Z2427,Z3763⟩,⟨Z541,Z1553,(R u120 Z2783 120),Z3922⟩,⟨(R Z779 u32 32),(R u101 Z1891 101),(R Z3181 u58 58),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1098,(R u101 Z2320 101),Z3568⟩,⟨Z443,(R Z1311 u58 58),(R Z2461 u44 44),Z3823⟩,⟨Z602,Z1588,(R Z2858 u115 115),Z3942⟩,⟨Z833,(R u101 Z1937 101),Z3253,(R Z4019 u32 32)⟩⟩,⟨⟨⟨Z247,Z4138,Z247,Z247⟩,(R u7 Z1135 7),Z2358,Z3652⟩,⟨Z472,Z1367,(R (R Z2563 u52 52) u58 58),Z3877⟩,⟨Z682,(R (R Z1656 u94 94) u128 128),(R u57 Z2928 57),Z3961⟩,⟨Z877,(R u36 Z2029 36),Z3333,Z4040⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4167,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2378,Z3713⟩,⟨Z492,Z1493,(R u101 Z2729 101),Z3901⟩,⟨(R u71 Z736 71),(R (R Z1761 u100 100) u114 114),(R u57 Z3111 57),(R Z3981 u84 84)⟩,⟨Z922,Z2135,Z3434,(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R Z1046 u5 5),(R u124 (R u108 Z2268 108) 124),Z3512⟩,⟨Z387,(R u121 Z1265 121),Z2435,Z3780⟩,⟨(R Z568 u44 44),Z1568,(R u120 Z2795 120),Z3926⟩,⟨Z794,(R u101 Z1898 101),(R (R Z3205 u122 122) u128 128),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2332,Z3574⟩,⟨Z451,Z1322,(R u108 Z2474 108),Z3835⟩,⟨Z628,Z1592,(R u120 (R u116 Z2897 116) 120),Z3946⟩,⟨(R u65 Z847 65),Z1957,(R (R Z3260 u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨Z287,(R Z4142 u115 115),Z287,Z287⟩,(R u7 Z1145 7),Z2365,Z3658⟩,⟨Z478,(R (R Z1392 u92 92) u123 123),Z2613,Z3881⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1672 1) 37),(R u121 Z2943 121),(R Z3965 u32 32)⟩,⟨Z882,(R u120 Z2057 120),Z3339,(R Z4044 u114 114)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1206 u32 32) u56 56),Z2383,Z3719⟩,⟨Z499,(R Z1497 u94 94),(R u101 Z2746 101),Z3905⟩,⟨(R u71 Z745 71),(R u36 Z1819 36),(R u121 Z3132 121),(R Z3985 u84 84)⟩,⟨Z935,(R Z2142 u58 58),Z3446,(R Z4065 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4071 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,(R Z2191 u44 44),Z3463⟩,⟨Z334,(R u120 Z1223 120),Z2394,Z3735⟩,⟨Z512,Z1508,Z2762,(R Z3910 u32 32)⟩,⟨Z758,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z3143 121),(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4093 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1067,Z2299,Z3531⟩,⟨(R u65 Z418 65),(R u121 Z1276 121),Z2450,Z3787⟩,⟨Z573,Z1580,Z2819,Z3935⟩,⟨Z801,(R u37 Z1908 37),Z3219,Z4010⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4128,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1121,Z2341,Z3589⟩,⟨Z456,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2497 57),Z3861⟩,⟨Z652,Z1600,(R u57 Z2921 57),Z3952⟩,⟨Z865,(R u37 (R u7 Z1974 7) 37),Z3321,Z4032⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4151,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1163 71),Z2371,Z3668⟩,⟨Z483,Z1408,(R Z2619 u52 52),Z3886⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R u57 Z3012 57),Z3972⟩,⟨(R (R Z912 u84 84) u114 114),(R u57 Z2076 57),Z3386,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4077 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z995 u52 52),(R u108 Z2203 108),Z3479⟩,⟨(R u7 Z343 7),(R u57 Z1239 57),Z2418,Z3760⟩,⟨Z535,Z1518,Z2773,Z3919⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),Z3158,(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4101,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),(R u101 Z2311 101),Z3563⟩,⟨Z436,Z1288,(R Z2457 u44 44),Z3809⟩,⟨(R u108 Z587 108),Z1584,(R u120 Z2834 120),Z3939⟩,⟨Z809,(R u101 Z1933 101),Z3237,Z4016⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4133,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1127 u94 94),Z2346,Z3620⟩,⟨Z460,Z1363,(R (R Z2537 u114 114) u115 115),Z3874⟩,⟨Z678,(R (R Z1653 u92 92) u94 94),(R u57 Z2925 57),Z3958⟩,⟨Z873,(R u101 (R u71 Z2000 71) 101),Z3327,Z4036⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4157 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),Z2375,Z3708⟩,⟨Z487,Z1487,(R u37 Z2714 37),Z3898⟩,⟨(R u7 Z722 7),(R u36 Z1727 36),Z3105,Z3978⟩,⟨Z917,(R u121 Z2109 121),Z3427,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u124 (R u108 Z2259 108) 124),Z3505⟩,⟨(R u71 Z368 71),(R u57 Z1248 57),Z2430,Z3775⟩,⟨Z546,Z1564,Z2788,Z3923⟩,⟨(R Z782 u32 32),(R u101 Z1892 101),(R Z3183 u58 58),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1101,Z2325,Z3569⟩,⟨Z444,(R Z1312 u58 58),Z2465,Z3825⟩,⟨Z605,Z1589,(R u120 (R u116 Z2886 116) 120),Z3943⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),Z3257,Z4020⟩⟩,⟨⟨⟨Z261,Z4139,Z261,Z261⟩,(R u7 Z1137 7),Z2359,Z3653⟩,⟨Z473,(R (R Z1389 u92 92) u123 123),(R (R Z2565 u52 52) u58 58),Z3878⟩,⟨Z685,(R (R Z1657 u92 92) u128 128),(R (R u57 Z2929 57) u58 58),Z3962⟩,⟨Z878,(R Z2035 u56 56),Z3335,Z4041⟩⟩,⟨⟨(R u71 Z321 71),Z1182,Z2379,Z3715⟩,⟨Z493,(R Z1494 u94 94),(R u101 Z2732 101),Z3902⟩,⟨(R u71 Z739 71),(R u36 Z1773 36),(R u57 Z3112 57),(R Z3982 u84 84)⟩,⟨Z924,(R (R Z2138 u44 44) u58 58),Z3436,(R Z4060 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R u108 (R Z2271 u100 100) 108),Z3514⟩,⟨(R u1 Z389 1),(R u121 Z1268 121),Z2437,Z3782⟩,⟨(R Z569 u44 44),Z1569,Z2799,(R Z3927 u114 114)⟩,⟨Z796,(R u101 Z1899 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4120 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1106,Z2333,Z3575⟩,⟨Z452,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u108 Z2479 108),Z3839⟩,⟨Z631,Z1594,(R u120 (R u116 Z2898 116) 120),Z3947⟩,⟨(R u65 Z849 65),Z1958,(R (R Z3262 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨Z289,Z4145,Z289,Z289⟩,(R u7 Z1146 7),Z2367,Z3660⟩,⟨Z479,(R Z1393 u123 123),Z2614,Z3882⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1677 1) 37),(R u121 Z2944 121),Z3966⟩,⟨Z883,(R Z2059 u100 100),Z3341,(R Z4045 u115 115)⟩⟩,⟨⟨(R u71 Z330 71),Z1210,Z2385,Z3721⟩,⟨Z500,(R Z1498 u94 94),Z2748,Z3906⟩,⟨(R u71 Z746 71),(R u36 Z1822 36),(R u121 Z3136 121),(R Z3986 u84 84)⟩,⟨Z940,(R (R Z2143 u44 44) u58 58),Z3449,(R Z4066 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4072 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z992 u52 52),(R Z2193 u44 44),Z3469⟩,⟨(R u7 Z339 7),(R u120 Z1224 120),Z2395,Z3756⟩,⟨Z519,Z1509,Z2770,Z3913⟩,⟨Z759,(R u37 Z1873 37),(R u121 Z3144 121),(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4094 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1070 u69 69),(R u101 Z2304 101),Z3534⟩,⟨(R u65 Z421 65),(R u121 Z1277 121),Z2451,Z3789⟩,⟨(R u108 Z576 108),Z1581,Z2824,Z3936⟩,⟨Z803,(R u37 Z1911 37),Z3232,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4129,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1123 u94 94),Z2342,Z3596⟩,⟨Z457,Z1341,(R u57 Z2499 57),Z3866⟩,⟨Z656,Z1603,(R u57 Z2922 57),Z3953⟩,⟨Z866,(R u101 (R u71 Z1988 71) 101),Z3322,Z4033⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4152,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1165 71),Z2372,Z3670⟩,⟨Z484,Z1469,Z2700,Z3895⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1704 65) 101),(R u57 Z3013 57),Z3973⟩,⟨(R (R Z913 u84 84) u114 114),(R u57 Z2080 57),Z3388,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4078 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z996 u52 52),(R Z2222 u123 123),Z3481⟩,⟨(R u7 Z344 7),(R u57 Z1242 57),Z2420,Z3761⟩,⟨Z538,Z1519,(R Z2776 u56 56),Z3920⟩,⟨Z771,(R u101 Z1889 101),(R Z3179 u58 58),(R Z3998 u84 84)⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,Z1076,(R u101 Z2316 101),Z3564⟩,⟨Z440,Z1309,(R Z2458 u44 44),Z3816⟩,⟨(R Z593 u92 92),Z1585,(R u120 Z2836 120),(R Z3940 u84 84)⟩,⟨Z811,(R u101 Z1934 101),Z3251,Z4017⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4134 u114 114),(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1128 u94 94),Z2347,Z3645⟩,⟨Z467,Z1364,Z2548,Z3875⟩,⟨Z679,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z2926 57),Z3959⟩,⟨Z875,Z2011,Z3328,Z4037⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4160 u115 115),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2376,Z3710⟩,⟨Z488,Z1489,(R u37 Z2719 37),(R Z3899 u84 84)⟩,⟨Z728,(R u36 Z1728 36),(R u57 Z3106 57),Z3979⟩,⟨Z919,Z2117,Z3432,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u124 (R u108 Z2261 108) 124),Z3508⟩,⟨(R u71 Z369 71),(R u57 Z1253 57),Z2432,Z3776⟩,⟨Z548,Z1565,(R u120 Z2793 120),Z3924⟩,⟨Z787,(R u101 Z1895 101),(R Z3184 u58 58),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1102,Z2329,Z3570⟩,⟨Z447,(R Z1313 u58 58),(R u108 Z2468 108),Z3830⟩,⟨Z609,Z1590,(R u120 (R u116 Z2891 116) 120),Z3944⟩,⟨(R u65 Z843 65),(R u101 Z1940 101),(R (R Z3258 u123 123) u128 128),Z4021⟩⟩,⟨⟨⟨Z264,Z4140,Z264,Z264⟩,(R u7 Z1139 7),Z2361,Z3654⟩,⟨Z476,(R (R Z1390 u92 92) u123 123),(R Z2566 u58 58),Z3879⟩,⟨Z689,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2940 121),Z3963⟩,⟨Z879,(R u120 Z2051 120),Z3337,Z4042⟩⟩,⟨⟨(R u71 Z322 71),Z1183,Z2381,Z3716⟩,⟨Z496,(R Z1495 u94 94),(R u101 Z2736 101),Z3903⟩,⟨(R u71 Z740 71),Z1791,(R u57 Z3118 57),(R Z3983 u84 84)⟩,⟨Z926,(R (R Z2140 u44 44) u58 58),Z3437,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1054,Z2276,Z3515⟩,⟨(R u1 Z398 1),(R u121 Z1270 121),Z2439,Z3783⟩,⟨(R Z570 u44 44),Z1571,(R Z2804 u114 114),(R Z3928 u114 114)⟩,⟨Z797,(R u101 Z1901 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4121 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1109,Z2335,Z3577⟩,⟨Z453,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2485 u128 128),Z3840⟩,⟨Z635,Z1595,(R (R u120 Z2909 120) u128 128),Z3949⟩,⟨(R u65 Z854 65),(R u37 (R u7 Z1962 7) 37),(R Z3263 u123 123),Z4027⟩⟩,⟨⟨⟨Z290,Z4146,Z290,Z290⟩,(R u7 Z1148 7),Z2368,Z3663⟩,⟨Z480,Z1396,(R Z2615 u52 52),Z3883⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1678 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3967⟩,⟨Z884,(R u57 Z2067 57),Z3382,Z4048⟩⟩,⟨⟨(R u71 Z331 71),(R u120 Z1212 120),Z2388,Z3722⟩,⟨Z503,Z1505,Z2753,Z3907⟩,⟨(R u71 Z748 71),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3137 121),(R Z3988 u84 84)⟩,⟨Z943,(R u108 Z2156 108),Z3452,(R Z4068 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4073 u32 32) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z993 u52 52),(R Z2194 u44 44),Z3472⟩,⟨(R u7 Z341 7),(R u120 Z1228 120),Z2411,Z3758⟩,⟨Z525,Z1510,Z2771,Z3917⟩,⟨Z762,(R u37 Z1879 37),(R u121 Z3149 121),(R (R Z3993 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1072 u69 69),(R u101 Z2307 101),Z3550⟩,⟨(R u65 Z424 65),(R u121 Z1279 121),Z2455,Z3791⟩,⟨(R u108 Z579 108),Z1582,(R Z2829 u56 56),Z3937⟩,⟨Z804,(R u37 Z1912 37),Z3233,(R Z4012 u115 115)⟩⟩,⟨⟨⟨Z158,Z4131,Z158,Z158⟩,(R Z1124 u94 94),Z2343,Z3610⟩,⟨Z458,Z1349,(R u57 Z2503 57),Z3868⟩,⟨Z661,Z1604,(R u57 Z2923 57),(R Z3954 u114 114)⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),Z3323,Z4034⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z4153 u114 114) u115 115),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1167 71),Z2373,Z3689⟩,⟨Z485,Z1470,(R u37 Z2703 37),Z3896⟩,⟨(R u7 Z713 7),(R u36 Z1724 36),(R u57 Z3014 57),(R Z3974 u114 114)⟩,⟨(R (R Z914 u84 84) u114 114),(R u121 Z2100 121),Z3390,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u124 (R u108 Z2252 108) 124),Z3486⟩,⟨(R u71 Z362 71),(R u57 Z1244 57),Z2424,Z3762⟩,⟨Z540,Z1520,(R u120 Z2781 120),Z3921⟩,⟨Z776,(R u101 Z1890 101),(R Z3180 u58 58),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1080,(R u101 Z2317 101),Z3566⟩,⟨Z441,(R Z1310 u58 58),(R Z2460 u44 44),Z3820⟩,⟨Z599,Z1586,(R u120 Z2841 120),Z3941⟩,⟨(R u1 Z814 1),(R u101 Z1935 101),Z3252,Z4018⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4135 u115 115),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1129,Z2348,Z3651⟩,⟨Z469,Z1365,(R (R Z2562 u52 52) u58 58),Z3876⟩,⟨Z680,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z2927 57),(R Z3960 u84 84)⟩,⟨Z876,(R u36 Z2022 36),Z3331,Z4039⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4161 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),Z2377,Z3712⟩,⟨Z489,Z1490,Z2722,(R Z3900 u84 84)⟩,⟨(R u71 Z733 71),Z1732,(R u57 Z3110 57),(R Z3980 u84 84)⟩,⟨Z921,Z2126,Z3433,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,(R u124 (R u108 Z2265 108) 124),Z3509⟩,⟨Z386,(R u57 Z1254 57),Z2434,Z3778⟩,⟨Z567,Z1566,(R u120 Z2794 120),Z3925⟩,⟨Z790,(R u101 Z1896 101),Z3192,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1103,Z2330,Z3572⟩,⟨Z450,(R Z1314 u58 58),Z2470,Z3833⟩,⟨(R Z621 u5 5),Z1591,(R u120 (R u116 Z2892 116) 120),(R Z3945 u32 32)⟩,⟨(R u65 Z845 65),(R u101 Z1941 101),(R (R Z3259 u123 123) u128 128),Z4024⟩⟩,⟨⟨⟨Z285,(R Z4141 u114 114),Z285,Z285⟩,(R u7 Z1141 7),Z2362,Z3656⟩,⟨Z477,(R (R Z1391 u92 92) u123 123),(R (R Z2567 u52 52) u58 58),Z3880⟩,⟨Z691,(R u37 (R u1 Z1666 1) 37),(R u121 Z2941 121),Z3964⟩,⟨Z880,(R u120 Z2053 120),Z3338,Z4043⟩⟩,⟨⟨(R u71 Z327 71),Z1194,Z2382,Z3718⟩,⟨Z497,(R Z1496 u94 94),(R u101 Z2742 101),Z3904⟩,⟨(R u71 Z742 71),(R (R Z1814 u100 100) u115 115),(R u57 Z3124 57),(R (R Z3984 u32 32) u84 84)⟩,⟨Z932,(R (R Z2141 u44 44) u58 58),Z3439,Z4064⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4091 u114 114),Z61,Z61⟩,Z1058,(R u37 Z2285 37),Z3524⟩,⟨Z410,(R u121 Z1271 121),Z2443,Z3784⟩,⟨(R Z571 u44 44),Z1572,Z2806,(R Z3929 u115 115)⟩,⟨Z798,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4008⟩⟩,⟨⟨⟨Z141,(R Z4122 u115 115),Z141,Z141⟩,Z1114,Z2336,Z3578⟩,⟨Z454,(R (R Z1338 u92 92) u122 122),(R u57 Z2490 57),Z3841⟩,⟨(R Z647 u69 69),Z1597,(R u57 Z2919 57),Z3950⟩,⟨Z859,(R u37 (R u7 Z1971 7) 37),Z3267,(R Z4028 u114 114)⟩⟩,⟨⟨⟨Z293,(R Z4147 u114 114),Z293,Z293⟩,(R u71 Z1158 71),Z2369,Z3665⟩,⟨Z481,Z1397,(R Z2616 u52 52),Z3884⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1692 65) 101),(R u57 Z3010 57),Z3970⟩,⟨Z895,(R u57 Z2070 57),Z3384,Z4049⟩⟩,⟨⟨(R u71 Z332 71),(R u120 Z1217 120),Z2389,Z3724⟩,⟨Z506,Z1506,Z2758,Z3908⟩,⟨(R u71 Z749 71),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3138 121),(R Z3989 u84 84)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z2168 u122 122),Z3454,(R Z4069 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717922 ok1717922)
