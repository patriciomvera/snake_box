import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (lf 6644080675) (lf 11953868503918561476612) (lf 1071984270166999238)) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034107016) (lf 6510223437) (lf 7315529777)) (node (node (lf 117108525670547) (lf 10469425180) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 15101272279) (lf 141304224768189)) (node (node (lf 121508719730837) (lf 13087801408) (lf 121508719730837) (lf 121508719730837)) (lf 1135012671898730668) (lf 69825498701911) (lf 3473683))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (lf 3020234789) (lf 15637979273) (lf 7315742763)) (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786243596) (lf 14295916691) (lf 679987)) (node (node (lf 118207768879251) (lf 105564391079976) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 14967087323) (lf 14093884496544902398014)) (node (node (lf 6375858207) (lf 15033983072) (lf 6375858207) (lf 6375858207)) (lf 69823216705567) (lf 53332690051153) (lf 3522845))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 1794243) (lf 892973)) (node (node (lf 14027071633) (lf 1695751) (lf 14027071633) (lf 14027071633)) (lf 3154468903) (lf 121510330785989) (lf 17248755897)) (node (node (lf 119307817394325) (lf 11543371820) (lf 119307817394325) (lf 119307817394325)) (lf 11437512780695877238806) (lf 68725987057749) (lf 17249050817)) (node (node (lf 53330676293663) (lf 16913129596) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 8302034753247350751392) (lf 3440941))) (node (node (node (lf 11342520453) (lf 3244399) (lf 11342520453) (lf 11342520453)) (lf 1384489) (lf 14832738501) (lf 8523735087)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 122610110882003) (lf 16980599019)) (node (node (lf 102814874558611) (lf 15033172022) (lf 102814874558611) (lf 102814874558611)) (lf 7010609527555859234970) (lf 123709890928845) (lf 3482023)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595545760) (lf 1603340847951921220) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 117111747289221) (lf 1071983720075411622)) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (lf 10994736881380318601250) (lf 15101206733) (lf 1657385143260282928)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 15101272277) (lf 1153060609606910140)) (node (node (lf 8117414157133615939724) (lf 117660629778496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244527) (lf 69825364418591) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3178841) (lf 4630683653) (lf 4630683653)) (lf 335909) (lf 1044949476048404616) (lf 15906726115)) (node (node (lf 5435957257) (lf 11274616839) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 8043744303020015894674) (lf 2056371)) (node (node (lf 18143619768341) (lf 13892911144) (lf 18143619768341) (lf 18143619768341)) (lf 409636) (lf 14967070931) (lf 141304358887615)) (node (node (lf 14966595743) (lf 16913031292) (lf 14966595743) (lf 14966595743)) (lf 96114251527134608856825886) (lf 53332689952801) (lf 3260711))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (lf 56628540153895) (lf 1679437) (lf 8389501005)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 990910679573217428) (lf 15571026104)) (node (node (lf 7969822190145161576596) (lf 123156845821996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12953526425) (lf 68725987057693) (lf 3162371)) (node (node (lf 35736342732817) (lf 123159530176596) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047604256) (lf 1859683) (lf 3359031))) (node (node (node (lf 11342651529) (lf 3441009) (lf 11342651529) (lf 11342651529)) (lf 10920940888539839889416) (lf 14832738445) (lf 110621361574202983892762670)) (node (node (lf 5704425491) (lf 10201096216) (lf 5704425491) (lf 5704425491)) (lf 4362477615) (lf 999917878962077846) (lf 17114816731)) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224218816401005428890) (lf 123709890863261) (lf 3178761)) (node (lf 106113677893777) (lf 565315) (lf 1603340847549022244) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (lf 15235113123) (lf 12027736546106338197510) (lf 7047274537)) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 5839167571) (lf 974947)) (node (node (lf 30238247673875) (lf 117658213859356) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 1843417) (lf 2089087)) (node (node (lf 2214846491) (lf 139650862661696) (lf 2214846491) (lf 2214846491)) (lf 35738356211743) (lf 140202833862815) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3211615) (lf 10000375941) (lf 10000375941)) (lf 303109) (lf 876635) (lf 9224444023324234498218)) (node (node (lf 82209907429036952849055752) (lf 442375) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486540) (lf 48933972254741) (lf 8523800679)) (node (node (lf 48930482233365) (lf 126455112319016) (lf 48930482233365) (lf 48930482233365)) (lf 294932) (lf 9224371956933029675162) (lf 1153061708313116862)) (node (node (lf 12819095703) (lf 14228774996) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 12986944728738600517664) (lf 3424553))) (node (node (node (lf 22541666164741) (lf 3359079) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 6241755205) (lf 139104127393965)) (node (node (lf 1812127763) (lf 15435874311) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 1761367) (lf 8523849851)) (node (node (lf 1269787) (lf 12482723894) (lf 1269787) (lf 1269787)) (lf 11584834533905444192282) (lf 105180088500219139439820828) (lf 3252619)) (node (node (lf 53330676293657) (lf 123159664394326) (lf 53330676293657) (lf 53330676293657)) (lf 106115691389089) (lf 7181492323) (lf 3506487))) (node (node (node (lf 42334217707533) (lf 3539313) (lf 42334217707533) (lf 42334217707533)) (lf 128105521160359) (lf 647239) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605713) (lf 48934106603545) (lf 2072701)) (node (node (lf 85837127537679366701088780) (lf 13893058618) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139101174472891) (lf 139103053717661) (lf 3195149)) (node (lf 123705863905425) (lf 1614019) (lf 56631493189671) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (lf 2751766563) (lf 13356277897) (lf 15638257833)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 5839151123) (lf 1007699)) (node (node (lf 47832446984211) (lf 139648446742556) (lf 47832446984211) (lf 47832446984211)) (lf 417811) (lf 6241869851) (lf 69826975096895)) (node (node (lf 4228112411) (lf 14228676692) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 8265145767599913156766) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 92370051022980) (lf 1794253) (lf 8389501035)) (node (node (lf 10805715081) (lf 12885426183) (lf 10805715081) (lf 10805715081)) (lf 3288719403) (lf 12544182333624451366932) (lf 7986798647)) (node (node (lf 10330573015638421438472) (lf 102266124582956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 65425170161703) (lf 53332555816989) (lf 141304359002305)) (node (node (lf 18144022470681) (lf 15034081376) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866527) (lf 123710025212121) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3506535) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427555) (lf 100344827939109294114897932) (lf 7449960551)) (node (node (lf 12013707411) (lf 17046683655) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 103367511432038939215151174) (lf 8523833451)) (node (node (lf 10404369013426501156891) (lf 647222) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11585104749883086422042) (lf 123709890977949) (lf 3326211)) (node (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (lf 141300197695665) (lf 15772442787) (lf 3440955))) (node (node (node (lf 95118293082253) (lf 3473779) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 1695943) (lf 1144045712428351662)) (node (node (lf 5704425477) (lf 138548666662936) (lf 5704425477) (lf 5704425477)) (lf 4362477609) (lf 123709622509781) (lf 208915598884956)) (node (node (lf 88521223397517) (lf 126456320278586) (lf 88521223397517) (lf 88521223397517)) (lf 106115557073053) (lf 9298167940976811278492) (lf 3260687)) (node (lf 8265006124671624741008) (lf 1613893) (lf 108203214782563847118569510) (lf 3227975))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 14295867589) (lf 1071984270166999206)) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 1400875) (lf 53331750395921) (lf 7047094321)) (node (node (lf 86321931657349) (lf 102265050841116) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 1777879) (lf 141304224653533)) (node (node (lf 6936696433977169445004) (lf 12885549120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1135012671898730652) (lf 53332690001951) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (lf 24741763391493) (lf 15638077577) (lf 7449960491)) (node (node (lf 3288473613) (lf 10201653272) (lf 3288473613) (lf 3288473613)) (lf 97318390292621) (lf 14698602707) (lf 13651140118577370775602)) (node (node (lf 711652314142883974) (lf 11274838056) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824083) (lf 14832853203) (lf 14093884496544365527102)) (node (node (lf 10805829787) (lf 15435874371) (lf 10805829787) (lf 10805829787)) (lf 69823216672815) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (lf 56627600613411) (lf 1925315) (lf 8389501005)) (node (node (lf 14027202705) (lf 1695879) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 117112149942421) (lf 17181769944)) (node (node (lf 101715094446217) (lf 13892943916) (lf 101715094446217) (lf 101715094446217)) (lf 11437512784544503480342) (lf 53332555767837) (lf 141304224555201)) (node (node (lf 18143888220177) (lf 17046683727) (lf 18143888220177) (lf 18143888220177)) (lf 35738356162593) (lf 9445746397716005191840) (lf 3522861))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663461) (lf 15906480325) (lf 69826438324327)) (node (node (lf 1677893651) (lf 10200989720) (lf 1677893651) (lf 1677893651)) (lf 3288719405) (lf 999917878962176198) (lf 16980599003)) (node (node (lf 120409073885339) (lf 15435874358) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029098) (lf 139103322218709) (lf 3514795)) (node (node (lf 88521223381137) (lf 139654889193596) (lf 88521223381137) (lf 88521223381137)) (lf 9445602264933595480224) (lf 1603340847951921188) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (lf 15235063971) (lf 954875284410613892) (lf 1908841)) (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 15101206673) (lf 1657385142991847472)) (node (node (lf 702645114753925252) (lf 10469629980) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751766673) (lf 1777877) (lf 1153060609606779068)) (node (node (lf 8117414155484147122316) (lf 123158187999296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244511) (lf 105785658223678075989245982) (lf 3375385))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (lf 2751766533) (lf 1044953874094915720) (lf 15906726059)) (node (node (lf 3288604689) (lf 11275395112) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 1744981) (lf 1859795)) (node (node (lf 13745439023113) (lf 116559507521576) (lf 13745439023113) (lf 13745439023113)) (lf 409620) (lf 16846151899) (lf 1153061709118554334)) (node (node (lf 10671579287) (lf 17046683715) (lf 10671579287) (lf 10671579287)) (lf 96114251522628260181950494) (lf 53332555800609) (lf 3309863))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 5436448837) (lf 8389500973)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 972894631594852500) (lf 140753059381432)) (node (node (lf 7969822186296669536392) (lf 126455380754476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416524441) (lf 68725718556749) (lf 3187075)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (lf 175926222913568) (lf 843875) (lf 3408183))) (node (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929608) (lf 15906480269) (lf 140203773485287)) (node (node (lf 1946361877) (lf 13087473688) (lf 1946361877) (lf 1946361877)) (lf 35737416605737) (lf 999917328870719638) (lf 17114816699)) (node (node (lf 981886983952621714) (lf 12482797626) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 139103322218653) (lf 3211529)) (node (lf 123705863938193) (lf 581699) (lf 1603340847951675428) (lf 3506497)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (lf 8338730055520019054755) (lf 15503909063) (lf 860201)) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (lf 102816082649251) (lf 6107603027) (lf 974931)) (node (node (lf 30238650343447) (lf 123155772080156) (lf 30238650343447) (lf 30238650343447)) (lf 450611) (lf 15101272217) (lf 69827243663455)) (node (node (lf 2214846487) (lf 1695811) (lf 2214846487) (lf 2214846487)) (lf 69823350956087) (lf 140202699612375) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (lf 95119098552483) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 9731940489) (lf 1105974) (lf 9731940489) (lf 9731940489)) (lf 8707709974640019669132) (lf 51132995510293) (lf 8523800663)) (node (node (lf 10330573015638421454868) (lf 138549740404776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 34638307680295) (lf 1810525) (lf 1148555359906676926)) (node (node (lf 14966579351) (lf 14362001487) (lf 14966579351) (lf 14966579351)) (lf 140200686117039) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3408231) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 7315497029) (lf 138554371817676)) (node (node (lf 82814444134824463330082835) (lf 15436144742) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 52232775720983) (lf 8389615723)) (node (node (lf 32437539397651) (lf 12885426230) (lf 32437539397651) (lf 32437539397651)) (lf 11585104751532957909034) (lf 105181121517887267174711324) (lf 3260675)) (node (node (lf 53330676293649) (lf 126458199326806) (lf 53330676293649) (lf 53330676293649)) (lf 141300197744801) (lf 6913024035) (lf 3522871))) (node (node (node (lf 9887652997286160605188) (lf 3359091) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 101716168319113) (lf 778319) (lf 1144045712696983758)) (node (node (lf 5704458261) (lf 117657945423896) (lf 5704458261) (lf 5704458261)) (lf 4362477613) (lf 53332287348761) (lf 68727732019293)) (node (node (lf 10478164982626875818004) (lf 116560715481146) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103916399599773) (lf 139103053652125) (lf 3162383)) (node (lf 123708011454617) (lf 1630403) (lf 108203214782563847118798918) (lf 3195205)))) (node (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (lf 2751766563) (lf 15638077639) (lf 1908905)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 47832447049751) (lf 94569274638376) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 6376087579) (lf 69826438225983)) (node (node (lf 6375596059) (lf 14362001475) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 9371954918371161129118) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 94569074278532) (lf 1925325) (lf 68726792478765)) (node (node (lf 11879456905) (lf 12886007872) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 12544200348022960848916) (lf 7986667575)) (node (node (lf 101715094462613) (lf 105564659515436) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579116744491030) (lf 68725718605909) (lf 17249067233)) (node (node (lf 35736342749213) (lf 15435874383) (lf 35736342749213) (lf 35736342749213)) (lf 864796144299262110) (lf 141302345490653) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3539303) (lf 92918464454789) (lf 92918464454789)) (lf 783718705347707014) (lf 14027432133) (lf 8523735147)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 103367511432038939215151126) (lf 8523833435)) (node (node (lf 10404369013426501148690) (lf 1695798) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015911276699) (lf 139103053766869) (lf 3350935)) (node (node (lf 123705863954589) (lf 138553498501216) (lf 123705863954589) (lf 123705863954589)) (lf 141300197695649) (lf 1053968771877191842) (lf 3522875))) (node (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 1827023) (lf 7449976881)) (node (node (lf 83418980732527781374738436) (lf 139648178307096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288670225) (lf 14564384981) (lf 1711436586065690716)) (node (node (lf 121506840682651) (lf 138550948364346) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472877) (lf 1826911) (lf 3293455)) (node (lf 1335331) (lf 5704884293) (lf 108203214782563297027211302) (lf 3293511))))) (node (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (lf 6644097059) (lf 13758931077) (lf 1044962122311188646)) (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (lf 10994520702001000833058) (lf 6510223377) (lf 1657385143260479568)) (node (node (lf 117108525703317) (lf 105563585773596) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 14564384921) (lf 141304224522429)) (node (node (lf 8117288054694580748428) (lf 13893107776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564735) (lf 69825498701855) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (lf 3020234789) (lf 1044953874766020804) (lf 109412288176133265261609002)) (node (node (lf 2214731785) (lf 10469212167) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 14430134419) (lf 2056419)) (node (node (lf 963857191810515078) (lf 13087604776) (lf 963857191810515078) (lf 963857191810515078)) (lf 102266595197074) (lf 16846135515) (lf 14093884494345342271550)) (node (node (lf 10805829783) (lf 15436636262) (lf 10805829783) (lf 10805829783)) (lf 69823216672799) (lf 53332690018385) (lf 3211559))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (lf 30239724216359) (lf 1925339) (lf 8389500973)) (node (node (lf 7674638256168252833928) (lf 14227767303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 121510599237781) (lf 17181769912)) (node (node (lf 6789122479188201341064) (lf 116559775957036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 68725987057741) (lf 17248821441)) (node (node (lf 35736342732825) (lf 17047347326) (lf 35736342732825) (lf 35736342732825)) (lf 175926223028272) (lf 9445746397715736690848) (lf 3178801))) (node (node (node (lf 10268844169) (lf 3375473) (lf 10268844169) (lf 10268844169)) (lf 22542605918217) (lf 13758931085) (lf 69826438324271)) (node (node (lf 46730922074131) (lf 102264782405656) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 999917878962176150) (lf 16980598971)) (node (node (lf 120409073868947) (lf 16912449590) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 123709890928797) (lf 3547567)) (node (lf 106113677893785) (lf 9445602263833815416992) (lf 13134568226422138634276) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 1630279) (lf 860263)) (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (lf 102815948431523) (lf 1008921229322190992) (lf 1657384043480219696)) (node (node (lf 954846693886673028) (lf 13892812828) (lf 954846693886673028) (lf 954846693886673028)) (lf 106114751733905) (lf 14564368537) (lf 1139548160517701820)) (node (node (lf 8117414157133615890572) (lf 126456722931776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956091) (lf 140202833862875) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (lf 3020201989) (lf 1044953874766020744) (lf 16040943787)) (node (node (lf 5436088337) (lf 11543085063) (lf 5436088337) (lf 5436088337)) (lf 6936768500368374268044) (lf 48933972369429) (lf 1728691)) (node (node (lf 48929945346069) (lf 117659019165736) (lf 48929945346069) (lf 48929945346069)) (lf 3355738132) (lf 14967070875) (lf 1153061709118554302)) (node (node (lf 12819095707) (lf 17047249022) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 53332287299617) (lf 3375401))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 6241787981) (lf 68726792233005)) (node (node (lf 3422724115) (lf 15033171975) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 990909030104334484) (lf 140753059381432)) (node (node (lf 7969822190145161576584) (lf 138550008840236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105565532782744) (lf 68725718556701) (lf 3195139)) (node (node (lf 35736342700049) (lf 138552693194836) (lf 35736342700049) (lf 35736342700049)) (lf 106115691421881) (lf 876643) (lf 3424567))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 10920940892388331913224) (lf 1695823) (lf 131407411994799)) (node (node (lf 46731190542357) (lf 10201194520) (lf 46731190542357) (lf 46731190542357)) (lf 26941055115281) (lf 1777753) (lf 16846250171)) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 139103053717709) (lf 3227913)) (node (lf 123708011454621) (lf 680003) (lf 1892455) (lf 3522881)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 8486466157489704943750) (lf 1908967)) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 5704933395) (lf 974899)) (node (node (lf 47830836387863) (lf 126454307012636) (lf 47830836387863) (lf 47830836387863)) (lf 483379) (lf 1777817) (lf 69827243663423)) (node (node (lf 4228128799) (lf 1695939) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 122610245099679) (lf 3162395))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 1695949) (lf 893035)) (node (node (lf 10805715085) (lf 12482723847) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488437388) (lf 12544200349672429731908) (lf 8523800631)) (node (node (lf 10330573011789929414664) (lf 139649252048936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307680279) (lf 53332555817045) (lf 17249067261)) (node (node (lf 14966841503) (lf 14362992726) (lf 14966841503) (lf 14966841503)) (lf 140200686117023) (lf 12986944728738332016672) (lf 3506473))) (node (node (node (lf 9739988966106397196292) (lf 3424615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96218610196643) (lf 5167947789) (lf 130307833036972)) (node (node (lf 10134659219) (lf 16912449543) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 48934106488855) (lf 8389615707)) (node (node (lf 50031738724379) (lf 548918) (lf 50031738724379) (lf 50031738724379)) (lf 11585104751532957909018) (lf 123709890978005) (lf 3285391)) (node (node (lf 87045020344130017658339344) (lf 138552827412566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557171361) (lf 15772475619) (lf 3359035))) (node (node (node (lf 9887797112474236461060) (lf 3391859) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128105521160357) (lf 909391) (lf 1076488969238724782)) (node (node (lf 1946329093) (lf 123155503644696) (lf 1946329093) (lf 1946329093)) (lf 3288702993) (lf 53332287332377) (lf 1711436586065690716)) (node (node (lf 10478164982626875768844) (lf 117660227125306) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139100906021037) (lf 9298167940976811344076) (lf 3211535)) (node (lf 123708011454609) (lf 1728707) (lf 108203214782563847118798886) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (lf 3020202019) (lf 14564253833) (lf 1925227)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068262641749675245580) (lf 14430150867) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 11274731560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 6107586587) (lf 14093884496544902529118)) (node (node (lf 4228112407) (lf 14362894422) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 94569275629700) (lf 1794255) (lf 1024109)) (node (node (lf 14026940553) (lf 1105987) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 12544200349672429617172) (lf 17248887001)) (node (node (lf 101715094462601) (lf 11543273516) (lf 101715094462601) (lf 101715094462601)) (lf 11437512784544503578662) (lf 68725718605853) (lf 17249067201)) (node (node (lf 35736342749209) (lf 15436734566) (lf 35736342749209) (lf 35736342749209)) (lf 1144019871287591070) (lf 123710025212065) (lf 3309867))) (node (node (node (lf 92919001325701) (lf 3359083) (lf 92919001325701) (lf 92919001325701)) (lf 1035923583082487942) (lf 14832771277) (lf 8523735143)) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 103367511405016791359471638) (lf 8523833403)) (node (node (lf 102815008792731) (lf 14227767350) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 121510733455517) (lf 3416479)) (node (node (lf 106113677910169) (lf 139653010145376) (lf 106113677910169) (lf 106113677910169)) (lf 7121298999747529801888) (lf 7046996005) (lf 3277119))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 1958095) (lf 7449944113)) (node (node (lf 86321931657363) (lf 92369446043676) (lf 86321931657363) (lf 86321931657363)) (lf 4362477585) (lf 14564384981) (lf 208915598770268)) (node (node (lf 121506840682637) (lf 139650460008506) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472861) (lf 53332690034775) (lf 3326223)) (node (lf 2617548835) (lf 5167947781) (lf 131407143526599) (lf 3342663))))) (node (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 14295801989) (lf 1071984270166769830)) (node (node (lf 385031) (lf 3391869) (lf 385031) (lf 385031)) (lf 10994736874783114616866) (lf 12396644407632502292496) (lf 1657385143260479536)) (node (node (lf 117108257235077) (lf 10469531676) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 15101272277) (lf 1153060609606910172)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 69825364451415) (lf 3227927))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (lf 2751766533) (lf 972891882010476680) (lf 16040960235)) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 14698569875) (lf 2056403)) (node (node (lf 1253401) (lf 11274936360) (lf 1253401) (lf 1253401)) (lf 3422855189) (lf 14832853147) (lf 141304358887647)) (node (node (lf 12819112095) (lf 16912449603) (lf 12819112095) (lf 12819112095)) (lf 96111964126363120197550110) (lf 53332690018337) (lf 3227943))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (lf 56628003282983) (lf 1053962173398220994) (lf 7315497005)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 990910679573217476) (lf 17181638840)) (node (node (lf 7969714099905612644488) (lf 117659287601196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526441) (lf 53332555702301) (lf 1157564759124213952)) (node (node (lf 53328528777241) (lf 117661971955796) (lf 53328528777241) (lf 53328528777241)) (lf 175926223028256) (lf 9445746396616225063072) (lf 3211569))) (node (node (node (lf 11342585993) (lf 3408241) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331929636) (lf 15906611405) (lf 69826438291503)) (node (node (lf 1946329107) (lf 105563317338136) (lf 1946329107) (lf 1946329107)) (lf 3288719401) (lf 972895731106496662) (lf 17114816747)) (node (node (lf 837756402579759250) (lf 17046683702) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150619963546) (lf 139103322218701) (lf 3383707)) (node (lf 123705863938201) (lf 1597507) (lf 1603338648525766692) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1335431) (lf 1335431)) (lf 15235080355) (lf 12027664488512300269574) (lf 7047274537)) (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 1728595) (lf 1007735)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (lf 864788446912512144) (lf 14564368537) (lf 1153060608667254972)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 140202833862871) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 368677) (lf 1044953874766004360) (lf 15772442795)) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 46734814781461) (lf 137454121795762)) (node (node (lf 18143619751945) (lf 123156577386536) (lf 18143619751945) (lf 18143619751945)) (lf 3355738132) (lf 14698569883) (lf 1153061709118423230)) (node (node (lf 14966579355) (lf 14227767375) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 12986944728738600517712) (lf 3408169))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 7315529805) (lf 139104127639725)) (node (node (lf 5570207763) (lf 15033491552) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 990910679573102740) (lf 2056315)) (node (node (lf 7969822190145161560200) (lf 139649520484396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 68725718491165) (lf 3227907)) (node (node (lf 53328528744465) (lf 139652204838996) (lf 53328528744465) (lf 53328528744465)) (lf 106115691389105) (lf 811043) (lf 3473719))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (lf 101716705222823) (lf 663631) (lf 140203773485231)) (node (node (lf 1677893637) (lf 13892780056) (lf 1677893637) (lf 1677893637)) (lf 3288703017) (lf 53332287348821) (lf 16846119099)) (node (node (lf 51129505521685) (lf 12482895930) (lf 51129505521685) (lf 51129505521685)) (lf 106115557187741) (lf 121510330736797) (lf 3178765)) (node (lf 106113677861009) (lf 811075) (lf 61029942616103) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391523) (lf 15637995717) (lf 15638257833)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 6107619411) (lf 1007715)) (node (node (lf 47832447000599) (lf 138548935098396) (lf 47832447000599) (lf 47832447000599)) (lf 417827) (lf 6376104027) (lf 69827243532351)) (node (node (lf 6375612447) (lf 14227767363) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 94569275629730) (lf 1679555) (lf 8389501035)) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (lf 1433647) (lf 12544200349672429731860) (lf 7986798679)) (node (node (lf 10330573015638421454856) (lf 11543167020) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638307581975) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 1318945) (lf 15033172047) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 12986944727638820388896) (lf 3522857))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127004935774371) (lf 7315628109) (lf 1957999)) (node (node (lf 10403094675) (lf 16912539772) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 47834326425623) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 1597494) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11585104751532957843482) (lf 139103322218715) (lf 3293443)) (node (node (lf 87046200935750735069642768) (lf 139652339056726) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288670369) (lf 15504007331) (lf 3391803))) (node (node (node (lf 95117487743109) (lf 3424627) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 1712335) (lf 1144045712696787118)) (node (node (lf 5704491029) (lf 126454038577176) (lf 5704491029) (lf 5704491029)) (lf 35737416572945) (lf 1549287205854937112) (lf 208915598884972)) (node (node (lf 88521223397525) (lf 123157785346106) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3244303)) (node (lf 8264866511433774596240) (lf 1859779) (lf 108203214755541699262988326) (lf 3211591)))) (node (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (lf 303139) (lf 15638077637) (lf 7449976939)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 11068532859376786292772) (lf 14698586323) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 102265856147496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 104576584825608357357961242) (lf 14093884496544902529086)) (node (node (lf 6375596055) (lf 15033172035) (lf 6375596055) (lf 6375596055)) (lf 69823216705583) (lf 1843297) (lf 3391773))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (lf 1368103) (lf 1925327) (lf 893005)) (node (node (lf 11879587985) (lf 1597575) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 119311307530437) (lf 17248886969)) (node (node (lf 101715631349909) (lf 13087637548) (lf 101715631349909) (lf 101715631349909)) (lf 11437512784544503578646) (lf 53332555767885) (lf 17249050849)) (node (node (lf 53328528793625) (lf 16912449615) (lf 53328528793625) (lf 53328528793625)) (lf 1144019321196232862) (lf 9445746397716005191888) (lf 3391789))) (node (node (node (lf 10268778629) (lf 3391851) (lf 10268778629) (lf 10268778629)) (lf 1035923583015338118) (lf 15906513101) (lf 7449927727)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715651750) (lf 103367511432038939215052822) (lf 17114833147)) (node (node (lf 120407194837147) (lf 14362001462) (lf 120407194837147) (lf 120407194837147)) (lf 138001528610971) (lf 139103053766813) (lf 3449251)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933595545776) (lf 7315431461) (lf 3326271))) (node (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123400) (lf 1712209) (lf 7449747505)) (node (node (lf 117108257235091) (lf 94568469331996) (lf 117108257235091) (lf 117108257235091)) (lf 91880723694654925561987088) (lf 15101272279) (lf 141304224768221)) (node (node (lf 121506572181645) (lf 12885450816) (lf 121506572181645) (lf 121506572181645)) (lf 139100905906333) (lf 69825498701915) (lf 3490065)) (node (lf 2885984291) (lf 5704818693) (lf 131407143297191) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da449a814704520be4309804f04d927b636f89ed0dfe1b944be89ad138a2b6c18a86cf0fae2c9c1958215045e038407b894f16b2246209dc10f0dbe1b944be831516da26444f68b730e7e27743c687e516ee1b2409d88fb16c703cc5ba413b8dca1b8c5a786df0dfe1c044be834b16d204ec49a818705f22d8c48c4b7589ea2dd25bbc4ed0a2a23ec0798b7583a204ca5b9c61b144624d25a7c0db169d2d7628286c893db1b7c37086e512fa26b44e2831516e603dc48c89ed0e1e0dfc5ae4b738dbe1b94510897c96db1b7c37086e512fa26b44e283150e822db448c8b7181ee0caa5b7c3490a2a1b1a5b6c9ed06fa1c3a5b5c2f907952da60db8967070e0f1a5b3c34916cb14143634b638e7e0f2c0e589dc96c30dec3a0870e96bf1b9436f897d062a26b44e28adb0ca22d76514894e96b30dfc5ac4b5b81e612e25acc07d03160acc0a8828306b12d5e1be81e50e1e11ac0c64b558ca21c3a111c22304d92016417875588661d544024b5380fa0ad25a8c6a7080613ec2634b4f835605aa3c8c8410f212d36505878e96971bec34b85e296930dd414882b2968f0c545154a2f83be28ba58bc615162d2d1635c824906792d0e30585e10bd6172c11782291296185c48d4b418dae0e1c37b8a190789221e02080430681211e42388870bc61a5c37b4b3f8c1e09241334a3b8d361a5451d4b3d83a2299c37b4b358ab62cd259dc5630a12133a40ec0f3066108f644a881c846f08dc004823c9673119c3158446966f149c0b443ab81160eac3eec77910c61f723c1c1a9017e027207dc00301f61d244408782966b127c2664b3387260f1251aca350fa92cc624f84c6965f28344424b2d820e132a595c05f080e10aa3ffc0bf05a202723a5c74b0ffe10ca594c65d0b021c8a593c31506512c9619f833d023209341258a089647220c3a64b2185fa12143464b1f8c32105258ec6d10ded2c6e18a832e9633189c33b82dd05ae0d8a58bc413158a1aac3024b158d6a0e4c32e861113e12c4e0d7852d0b351c9624884da8e471c94347872296231b741a94b0f8d2a1a6c3904b0d8d360ca2585c2db05a209fa584c88b102b21fc40a4b078d6a0e7419f4b058d361be2581c34915592c0616c827e95ff19743424a6b8e7229aa400c80108652bf618d838706a92bee39a870a95f30edc1dc809c95ef1cdc57ac58f0e5d2bce1ce899095e30a341b44aef820a2bb62b88aeb893a1322574c6e50dd6278a552c3ad15492b9e2c087208347068c566c36506d2069c5664ae586020272571c3770e152b3e1a5861b159d2b862868105028d0a7614e82a10c420a2256fc6ab09912b7624485c695b71b84371844695b3146c28c85b295af0ecc1da809c95ab09fc103828095a715042db4a798e821b12428ca7910a12b4639a86c2959f14543654acd85aa02723cfc8890f3d2b2e23184610e0d2b2639f86c28d9b144c3664ac78dbe1c1a562c41309cd2b0e3688ac18c961bda55fc20d06d52af636b86f8955f2abc5494abb86962a7a55cc50b0d912ade436888c956b0d2c559c5151563186c3644aaf885a10ac201848c955b1d043634aab802e2aa61f883f308552a9e15682af08d601fa552c3af01392a8e425886d102d2a8616781a701392a7e28a86c8953b11dc23c842c9537145454447a18eca1e8254cc867152f22244234a95893e1322549c42d0856116c205475f8ebe20ea548c54902e92a3e1a486c8951b124425c4a8b8a9a1bea3cbc8830f2d1efe44487be94bb297440947b991061ee24ccc999002d1b3639f86cc95131d043664a87918e26c404e45e58b96190430682a10bca1f04424c87f109125b64b688b7002d2a164e4873b139d1ea643187a8947728ec1e24a8386822a0650687ac94ff17643574a7d835e05a253dc4fd0d8d29e644a886494ef197c32c8a75811610cc3ba8883100129ce222857894e31424537c565099129b62b8870a94d71b7c3844a698ac61322533ca19079529963f5883f908220fa531c50f0d9129862d88a5f910e2976444883894b712742734a59942e219a52bc6870e3a2956528886494771c7c449ca3b1125215643f88548fa71d943e94a53908a294644a8892949f215443f8898949b1b943574a4b8356036c0914a498cba1a1a523c5810b6129162b8870c948722643e6c87f0f99290644c8a3f90fe208251ec49f0d5d28ee44a87e2947312742714a3791121e3251ac895110928ce07f84a1099128c62a686f8945f07c404e487390e61a8a3b4c08b00ae1dcc4408768945b01e415a477d8ffa1d6e045875b0ef928ae1108328945308bc1944a27841a097a512c5df0df9288e1148328903307441e347638ec62062510c3150655287e02780c4943b0ad415882090531286e1e38a198fca285e4448886942b143c3634a13908a284644a8850941f1f8c506c8950f91282e43f87e69413000c045874d11061dd23a8c0030e9f1d443a74a0790da212a502c31306551fb63b287ec9407156c2b684469403222440949ff800610cc3a7887d100527f62b1870693f71b5c37b49f98f920cfa3e2c77311021f124fbc37306ba0ac24fac1eb03b602724f9c37903da0f8a221c443002d27c612485f50d3e0cf24f7c6bb022e13cc26e49ed8abe15cc22349eb849a197c2fa49e98236160c1c884db0d420cfa4f3c4810a8e16da4f2c2f30789) (ReplayFast.packedGroup 6 0x25604a81a290fb1aec5d94017919e005a436c8d710d921ae451886a90c722cc431485f9176217a43dc8c713312176465885c90af234c42b4841914e210241ac8db106920b6455882c900322bc40048798dc62caa43bc479144d111e461844687e701341f943e7917a0f9a43ac2dd16490b4e02582d285af11e416b47e191861f82208c4710821103e238840e88230fac208440f87d6103a223c8bf088d005600a84468017002c22340138026111a00bc9a1002d21b64d4801690d723ac00b486392ae005a42fc981002d21764ce801690af269400b48419212005a41ac9ad002d20b64928016900324fc00b47e1932a005a220c441002d0fce1f9801687cf0f9c00b43f587ea005a21bc437002d0fc61f8801687ef0fdc00b47598fc21d623efc7e10fbd1e763f0879c811720d40454003906a000a3fdc8350ff51d4e43187528f4f21f43d3478790fa1e1a3fcc87d0ff11fce44188008e9b220c3a647ef91061fca3b8c8830ee11dce44087728f2b22043ca47b78fde1eda3e1c7ef0f85202643f88088f0322243c0477f91121dfa3bbc8890eed1f5e44487d68ef721043bd40b1908202c2412c841104920ae436886a901f21b442b4625912a189228fc8950a3d1a8e43c86a2901721ec351480990ee1a8a3c0c8750d45189642e86248eff217c312451f9056147a3bdc82d0a3d126e407849a88b3202c22c477790121162069c78101a502c63bf80b081171dec04547738ee6022a3abc7770115000e3ab80028ea71d4c00147598eb2000a592c7290c4e19da557c6b716492aa65548aae8ef30be43bc4b9f80822e7a4f4c6bb13d12c6623e8b18834702640d14a9395522a4a3b4c03f0ed12ece2788c2696af15cc5ab4a9b86922a6a4f5c6b913d52d261a38b689657127c5d94b178a062c5a58fc50d16552c1e3278b48944f0fcc58f47ff86362c1a129c04304a5093e021824e84a3010c128449b87da126a334c4750cd1162e239858a88030fa42004057807e015a02ac03f00a910460228410881f0114207448788de121a08fc041023d0476020811c8f0711f43ff467988f61e0a035c04700d5123623b848c824b012409241238092048a169c2d3144d0976025825c8ceb11f433a425b8096096a12fc04b04bd166e23d859a89530fd4254467388fa19ca33bc47d0ced176e23e86788b3b0fdc2ed459988f6167220ac47b0b310b5e1f98414852f0b5c14b4b1388f62c4a525c0491495307623d8477183930b632e8c2b8b9617d2614c4130c01309e248811709b50d9e1b3808a9647000c5918784984b12043424c2386320c5c11387508d531aa41d3474d8e9a000a610c0af0f890a6614c82ac983f1f5c4448896983b17044dc4c1b828603123edc7ef0fb51f5644a87d4954302fc5504c198d3e178a60bc69f065921ce44a8872982b0a341b147998dda0d8a147c28f04251d3e0ab80030e9e1e62609c57b09c5149629285210e5d2e5e5cb832a9823119c23482b097272e4c37c4c0f8dda0a441b14c0d8452237a605cc0b0115075604581d518171dcc44087a2877f024404783be981319744bc4c078da21be2602c41309d11f763a587f08ef30b9c17d83a90d531f74045436790c61de21b0c3670d520d82601c6570c0d30061898b4497ff1494293836497fb25dc4be858112e92fee03c818288170fc42054bf980f608d41594bf78d3a12bc2f34bf5824213925f9c491096d2fc623e84790c0d2fb62068bec97df118422e842497db0fe42124beb97560ca25f4c31314552f9e070832a97cb1be434c84b497c7124426e4be1888a15d25efc10f0af6139214bc62d052d2f76119828d05592f6e146821297b31b443904bd780f2078c0c6474991021d2400147f590fa1fd25eac0f301ee07525e9c06904fd1db643e876c97a3145430d8069085d2f3e2eb86ae904316c43afc75f10412ce635383f50e161c242918b38979b0c4c5e5c0eb06552f264f086b912cd2f1e4eb86bb12cd2f1618383de97871fb41e348078a921be2219c80708652f06079832a977f1d1c3634a378452184c136481389ea03cc2a08139146e204a5dec137169a0f2a3aec5cb0c1e2cfc3ae85e2908f22244234bbb8c661c32544c34715112ee61898340976f15c42644bb5893a13ec2644bb38ab614c25d8cba5175f2c2437c4bad81e604e25d5c69b0d3e1bec5d4c84b0bc52e9e28a861b00d210aa5d2c541096d2e8e34c84b697430c4c1944b9f822604445044b9d84522e6e189832c9027204c5ccc32d172f1a8425b4b958df62e4e58484b697231d1428086c6971f1bdc5c6ca590d192e2e08b86bb067d2e26185830301391f1617f87c501152b6e0e385b6956f1bd4425cab710951e4e31e86f68f1f21fc3c747658eca1e4a3bac7750115280e36f813b139e26b44e28adb08061b7c4d689c50276273c3708a030d4e2e1e28584c6970b182c3e4c50b0d851d9e3e4876717071f8c1e34b818b9617ca5bfc34914292df61a58a1496f7041428784c896f306bc0b549f98ece1aec08b89f896ef1f9c3e68b4496db185436147b380fa0aca3b0c7610f652da630d8a789417282c13647b190fe1ec25afc73f13b92d6613683c91417282c3d84803900610ca4f6ca3710251d7654b87ae82772d7c36f86e512fa0c545b6899116e627b43ae87af0fca04ec19580e101e623ec28a86c90696)) (q (ReplayFast.packedGroup 6 0x15542c685c29aeb1a6c38f4d73852a084a6b8c22505de19043ae431d863a0c7c3a6482189ea208443e4a6794ce1bf26b7c6d10cba1ac46b6c71d1ad729543424d698452178a6b3cb1d14b21a1a6b2c61512f1358e503888d0ded358635985810e39357e37b8a590d093576359823d14a21364659871c85b7181430082db04b5356e28086c29ab30d4c1aa862102ae1e7421944ff8e7613fa6abc8250fa1355652a868a9aa7124427885410dea222c40a80f3096d2a362788a8c9a8f13d42a08d470de935462788bf29a9f13d424281cf15a529de3468687090a120453b4d4d873a0c6c64a8a431715352e39e86c49a9313d45d2439b86360e745a28a4319250e661cd83990ead351e44588150979351620989d0945b0c2c5164d438326067c2d84d4187160f1c0c883549a470c6c0898d229a7f200c2e7875089ff163c27f42e585ca0e541e24d3d90061fe453a8589081d34ee3dc87749a730e7438f4d3785ee34d60e683ca9a6706fc0898136900b196c38f4551900a1542698c54b0c861bd2697c46f08e616ba696c3ed07d212d2443c887116134ae23784750d09344e2e78d1289ff13fc2e14d2985e6246a32cc6590be5088e0288222842f085c1208266984f0cf4613833e9a4f07343ab4d2580a208ac13646238c460a1a691c39b067d33c666b8cf10c7e1fca690c63f0c6a177c2198759092a039425c4d1f93820054005801310d934761c68c58911326c44444c3d8dc61b84477800b1879346e37086e318c1068e0d1893a9a330bbc17c893a9a2f0e941d187749a2b23ac4014d138436178a688c2271a1f1d446554c3d91de1b843718c3c99031a3464084850ee934360e583c68ba7174c2fb4d0b88de11d43454d0987ea0fdc3574d0788de11cc2da4d05890214fc2d74d03896e114425c4d01837a0e2c1e34cff85ca0e241e24cfd8b02047a67ac1cf19e9147e24985350afe147a591cb23023d33ee0ca81970e4133e623a84730e3933de1f683ef10e533d602982fb090a02c2667c6dd0b0a333a640c68d0d0e12046404cf38dba0e7c330871e99e3335c2f583fb0fe5339e4948ce699df2f044954ced8cae180a675c80911311ea636e86b5070e0c6c1e387e3141a1f5452887ff067a2c441aa8ce50e421c7c08881130592080c28d815704a21ea43cd4ce98c7e200a673c00b002a004c4164ce5871a324a671c22f065d326664c868a99c3144463e4cdf8cba1ac438e4cdd81ae043266dc5b519b319fc3914cd78c6a17342f14cd5892614d425b4cd38d1616a43914cd18cb618d43434ccf87421c8252bc6110cba295a666c5e304ce172411f86029997025c047830e99932954343488980162222663c4850b6933160758a20998708a459347dd8fba1002660c5e7109a1d8c19686a116b532fe2f186150b9625e265ec9d9197a274a630c98518c132f62488c96986f002c61b4cbb808200fc09a4cb981e632de1148330996b14443614cb3881a195c3004cb18fc629443914caf8d360cb2656c221066132ae1ca83970ead32a62e5860f0bc5329e36e838d15cd329611285e2994707440e289129943256c00a800b0026218a64fc49109ea2dd426d8c9d847a1e2a64dca990d0d326641f886e992f13d40768543096d325636e8ae699271b7463d4c918c02181416d8676991f099c136823f009e181421585c907f2179a646c845161a21ca645c0e901f227fa644c71d190f290426c4c858a061b1a641c6dd071a0f144498c7a9903196c3f94ae78d662b9a63fc50318fb18543644c7b8d62197438f4c798eae1fe42084c7781e6319a63ac31301e60884196496d801625b2639c65718a131c61bd8c3898df15fc2c28a7498db014c0e7813898d704e40998053173d31a60288268986726c41bd8c491865319e114832c98cb125425b4c638e821cd44c84c61802a004c005885e83471c2c371870f0ca2193c4c28c49002a068a62fc6b5048a198419e8a430e3d31760798a20987325c461c4c5b86262f0262cc2f90789314e27484e70e4e314a62bc61518ab140c3614c39989230e2629c6ab0c01314630a8602989f120453a4c4d8c46312e00187bd050d3126385870f0dc21b8c328800a988f11fc3464c4597160cf419f8bff12e9310e17583c498832a041334c3f873a1ad418d87ff184e0cf261ec015002621aa61dc413084d30e6385870f0dc21b8c328896d802a004c4b64c37802a004c4204c35869a1b1a619c70b0e1e1b843718651111300544444c27848a309a618c7410e7e262a617c1171311309e1208b9e981f0bbc3464b4d969a04e25ffc10f047e2c5a5d9c6b506792cae3358600964b15240e581728357249c4918a0881b706ac06d8124944f0dcc03c82ac935b1a9c26449a9843e267c4db88cd14112696174863714e926861b98a2c933b19ac2ea863093330c1c1a283dc932b0a343cc801493030c8c607801292af0c8c5ff856f02c2004c3768364927f122c06249258dde14c2484c32306421102475c31706321d4246dc6eb06c5233e1b683030616232e552809d02ba0d82453c5270dde229c463c32106d122fe35684cc917b0c4c19f48af86260cf2453c6ef08820594191836882cb0594220489593620a34148800b1113004c43d488385160a343f0809c910300d403f46498ea21924401487f930a0a440058985051a0a440d1c01310bd) (ReplayFast.packedGroup 6 0x22dc64782d7081a376c39a897d12ea1acc5648bfd0f9225a44bb88b512d625bc65b8b7b12e6124426c8a3f1c0638125bdc9751592376c39a8bfd116e323c16b8cb7081a25f43e489691c06376c39a897d0d661f244b48ac912ee22d44b5896f1c0a28fc26c848f0d321c8444f87ed0792072c6f18b7a996f376c39a897d0d66045435f87c912d22b244bb84ef09e625cc4728951072638043e688af047e32dc30186571bce1c8a65bc1150696247c6ed86c10baa367465b8ade9c03376c39a897d0f9225a44a883930fce0f12647cddb0e6a25f44ba8ac917fa045436086bf0f9225a44bb88b512d625bc700834b123e254417c8393162a1f9c44c8e0507922ca439184ef039625e432b897312061804082857115bd2c5617c87b10f9a212442a8b1512f208a46474e058fce20ec434889907921c8c57381c103a6198432d86db14ea320462784570b5d3806359897711ca13cc4a88df586260e4c08b8b8b1bbf1f443e688251132377a532ca650b69361651c897294bb29742d84d558ee61dbc03a4cd9906e210c52887ed0e4619f41e44c8985fa0f2a08acddb1bea1af46c28ac90f9225a439a897d12ee380408a81d10a2a23923bec3950cc20ba46aa8722822b22d44b5896f1c0a121424085150a06142c472897512e6124470687e3106e37fc2d885351c22045451f88990efa0e5c66c83c88efb1acc7038a7508221b6432d8c88822b140c4ba86b30a1625cc28a88e5116a25bc7058725082204543be4e11916a25ac4b78e11113a209443e89509c2319745948d61072e1b6453a4e0d8a0625d4359850b12e614544728481090a22d44b5896f047a29447058725022a381c208865d165235841ca8df78db237da703c7fd0ff21d6c65586610e4538162da8837141a08f45288e050cae19744bc8e071c19383e11482669c1b181c2068e0b8a06142c4ba89730d66382624884d89c0f08fc4a886b507262c3c19e4e058b6a20dc52887231c070e4c4a84e019bb637d456487350a062ff26ffc39505d20f22674c63519d137f617c86b10cba172c1ca8397195635fc3fc8a11081e21946e88cd1189d37d66fa8950993312140e982fd193216d26fdc49d098d37e632e8c7b0e461b646374df78db629d26fac6c90c2a376c39a897d0f9225a41c986b50d92182c4bc865d0b96186c48f82490bea216c42a87d311322d1434d8c7a9be7197435a885b10aa1f4c44c8c7b0e461a6c2bd833f021e13a26c2cac90f9225a46ed873512fa25dc27686c912a237cc4bc865d0d6a182c30d891f0b960be41248d850bea16b450888650d1537ce2768c7c9be317543574cb781c232da6f7c55b099137b636d871c9bd725e4305840d170137a620384c6965b101c5964c4f890a313a6f3c89f11361fb441583c90b5a1a2a6f2c11709e62e2c35084da9bc715c44814ca9845232a26f0c4f310321f8c11e8a511bbf136c34c8ae69bbb103426f4ddb9b82247c30d8acf0d862394285897318b625426ecc61b159e1b2c472850b10fa25ca6ebc6170d893746428868a9b730f2450788bc9b6719043434b7b83a2072c4728b7b12053596371855b0e1532fe2858b6c987330e449c4c71940212da535c2291b79295e0e883c88f931f246b287411bae295c6d9893914d6247c6b8895094d7186c3e4485190a217ca52bc7c91b7225cc6eb8b0311ca37444ba87c90e822b244bb861512f21adc6ec83ff07f608a40798a6b1aa214cc638870f0e1624e431986cf02760bbc2c08a5694d72c0c47280f31ba225d435b8dd70f92182c3a08ac912ee22d44b5896f1022205c5288a07065a32fc66b869b11d618cc32088030e1224e42be813b0e3a31c44b886570cba25f409d8a6b0e56193c328852112d937666e88975159225dc58188e509e61f243058cc09baf2c0c472837d120603ac1bd8dc712712c0e28a8b029bab1a646b04dd18e8237445b388e49ba31f246e88db89ba707a418683e49ba325445ce80e101d603cc481897309fa2bb23e4c95106262a6c47287c9123e2a242858bc112e51f2654d88e50e8225443e48dcd12e5373e1a386c49b9b03cc5ce4dcb8a121b0a564c5111591372616e8674959337145644aa38bc22a8c25a4cbf8c1632fa6e3c22f0661371630d8dc3923e37064a88dbf84522e826dec0eb066136ee0708330998303cc6604db98c36247a6dbc0f717392dde17c839316ee2cca6dac5090d8d36ce6d98c390c9e36726d9c7090e1e1b846ce4c9d89b632740994db18c22092432e83411aee17d26d7c73f1ab536b624e86ae9b3b25c42ad8d9c9b57071c0994da9968a283c1e44d858c220be432e8d849b4f1cd43964da58ac61cfc3854da3999235826d0c7350d8d282e50583ca9b3f1ab42644d9d8ada25b26cdc9510dae25926ccc3911b2f07041e34d9590561fa251cc4fd14712d3607783310796007c5a64d9384620cb260ac32118293646191816106c9363e0e881110e9a1dac6c783c90fce1fac3c7883f027216d405480569b1f0aec17e8b9e9b1b2e2c6ab887c9b1703dc5024d7d997235f26c4c31307260cfa6c3c5010b1e138c27486a7094a2bd40d881229b0b1ac41248393079217d440787e8998308a460b8cc09b072e744b24d81881e1fe44014cc1845233026bfc5f50be6091c6bd4d7d8c3624ca6bdc77d081d35e61248b450bf235de40787ce8aab))) (q (q (ReplayFast.packedGroup 6 0x304c4be4dd98c3639b2609c97312ee14246e0891f1b8a39b44b489511b8625cc4bb8aeb182625d408a897b12d625bc1c98550982714246e0891f022a25ec24e86c90c2e392c609888516392bae4a8897312ee14246e0891f1b8604544bd896b12de0d1c4b483930aa225d424e8e2d1409154618986b50da22e2c50287cb0f9a03ac50b8899163a1be45ec871f0a2e115c30f8550837f2bac2858dc31b82247c1a3896912a20c4c0e881bf116a25ac4b78dd912ea1aec08b84f3140a04dc077878b141a2e2c1a08329071e07f417e8e269bb312746ec4e6f97b239ae44988189bb3370c6e0891f068e25a44a8831303a206fc45a896b12de0cac07080ef01c613242998dd90fca0f1c1c782fd0eea1d3410f83289bb32544189811512f622d44b5896f142e38ac37e86d5134b0bf42c4c643134906fe6e0891f1b86254408a897b022606fc4ba858912ee36341a3896907220c4c6cc8bc10fc61f944b98a0d142e127427e88bd0d1e38aa6c6caeb14e225ca575cdc11c26247a538c95106262f046e14589837e25d42808dc312a20c4c1958bcd01c203cc48189730aca2baa0dfc9510626254435d8dc3022637643c58e6b17161f444128589026a04dc07081bf0372065c4bb89031b1a136c4b9848f14e116264a88dc31bb21e2c7358b8b0f9a226435d8dc1123e04544bd84ed09e625dc30d86c30e7625f42c48bd89cdb0d1c3a286ca9cd725446e181131b82247c1c883a5032a25a44be8137068e1cf427686c69bb325446e18dc1123e283411e8b8b07220e940d0896912fa0d1c39e8dd89cd309141208a0884cb099409a4e678366048a715c32b1c561be2732ca0d14220d042fb8e63821e10342734c538826314a2ddc6830b761322730c4f50a8216c272fc765113d397616c825a94b7127427e8a3914b61a0c0d984c90a42166a72dcdc312a21b241e2850909fa1f9c4bb89750f1e074408b81369993332438f4e5981ca03c43a64e578e76142461a4e55863a0d02729cc7b0cba332271ec3130fda1f4c71e83c49c9b1a545114dc39c9a370a728c105099d393e114875c9c9b186c55d88e49c97045431e897a9c9308fc10a82789813185c6044e478c2e1b22722c6d50df1390e2a28e418c861bf271fc6f90dee115c29b88029c771ad41898e3b1c7b0cf413183289c771b443e587cd142e226437c85a317b12e363468b8d171e21c429b85450da61fb471a4e3985f2099a71bc63d0bd538d61e283cb1b320e3c0e98a749c670bdc0e983ca96ef0e4c5bb865d05f228ea718c73d142935a66b485ae8afb160c2be8a749c5f0e5c7134e2d81c203ac53789029c57038429984c89c530cc419480ef11d5389e3ba87570e9a23ac071832a9c4b18f41148a370f5e2a5c711cc190651388628586c6971b2e3437e4e1f8c8a1bf270ec5411bd703cc6f5888b102a2e5a6f5cb051781304e5288a1112f21ac408a897b0da2197438e8deb1825386e11485eb161a358a707c6131c1d386618c874c9c2f0fe42664e1592e6384e30d8ab89c1b18dc7064e1185d2269453a8e0d8da61bda705c63d0d0d380e330865b14e938062488bb18a822ec25d2c49101e62e92530ca610df137ce2ea86769bc712846edc50b099136a630b860698e331c441c4d8f8a062ac2611c32b18460cc266cc63d19b135e652785f894bf1bd452f85ae9ad31d7c26c4b818c1a1ac432e8b80985b1834616448787961a340e6848699b3172c6b44cb7865603842644c458da21e4a620c4c90a661be258acb1d0726286a564c3f90bc11f262a086fc8f2321cc4088885065e12ec2ef86fa8d07139c27181b301aa048a08ac1151bb61cd44be87c912d22b244bb8b151882247c1a588e512a2074435a83930f2225d45fe84f3022e33642da86831b711e4608a8c41123e25441898ddb0e6a25f43e4896907261ad45648977069623940e88b150d8225bc3068979188a104c3e88a0d0f9a379c3c8883f0fc622644b983c91bfe03cc27a82fd19b6364c09c85850ed131063098b159bb61cd44be87c912d2380c58a4b7b81e625ca58ac7c912d2376c5bd8cb7022a1b0435f8735159225dc17c897d116a25bc4a886b50626363c0e081d31af22c5443488991b5225e41148cd30cae181c11f8c41067936a635a84d10cba37cc63d86971afd35e635a840d082625e432e8d789b1f0c4c17c8da9079225e43f38413162932de6ed81150d821cd44be87c912d22b244bb88b512d625bc48f834b11ca25440e886b507260c4c700897309ea03cc65b87e30fce28345088a510f1e22bc45e8de3065a04e408781fd003e13a42bd8d8e996f0e4c0e883c91bfe0bf465b4e019bb61cd44be87c912d204544a88393159225dc1a588e503a21b0424e8de71c0238165e1889e9c03104c4bc865d0d6a378c42d87d30e462f7c45e4de7893a139c51c81b30b36048c2ad80d50991378e206841312f219746c2cc7b0d2e17ca65bc6b5116a25ac4b78cb7108621c444f8cdb0af616142bf8d9d0b6e378c32e865b12f231bc209853f1b09378e38f86850db2115c6374d9d8cfe313c36c871e996f0c4c4b5896f0eca1f4c45788bd188a25e41258b9f01de0cb400f8138991f08f451f88371132336a5bdc1151bb61cd44be87c912d22b244bb897517fa1acc647840d16f60be448f834b11ca25442798117072622f46ab84de96f7) (ReplayFast.packedGroup 6 0x183474d4e6d8a2239b274fc39d19293a7622285769d3718f46b34e9988c6102a74bc94d0e6a253a74ac98705e62512609c63d18263a2a749c3dd05be22d2748c9870e822732747cc3113b53a3639a86c49d1718f47424e898d6a345c3ba8e878b0a1c82742c5cb0c1a178a638cc710b6119fe36885811d0a358433f867b14bd3a1644b889d142e20fc37a86810b5d3a0631e86d11d013a0e3588c2c9d031bd46eac6b11ba939fe23e847b0e55375632e8885142239f242cc5810cba39f442c8855104a22646ea84da9cfb172c30685f494d329a473d89c909e6271a73dc4f509e22742534c8f111ea13bc47943c38c3601a414042b983a60f0c1a981ff05722822286c1050a1a133a27cc4f914d139e62c686e90e5d2cbe59786f89cef1ac4446882b110a2944306865d15fe169438e4e71925624bc277892c9cc303dc07588f09cb7072c2c08c378da2152453048078da2201a486c90d186d392e34c871c9c8b1b943778d1e9c3b0b5416c82129bb300546ec4531894e035c2984e15926e088448e4dd98026002c22383251a11099613283409b8b2e8c37a4dc39b820cb40148c409b8308a418c80e3065936ee34e85e08bbf177c69084930971363629c857f0b61126e401849b0db221ca69fc5cd1a7d14f629e8e449a9f1a6c37b4c17898e13241fc80e1182e179a699c45318831d243f884009813053c0d2814a97fb36ec2644b91857a16dc2d880af03421d5a15fc2bf057617d2575c21f046223ac3a68a7181ce0caa4bac3290d3e179a4b5c21f0ea122de11485ea916b07a40ec809c8153029c054868c8cf302a405285b4889f1d9409a418f8cb61a2208acdc1123e370c4a8818f022a1ad46c6834712d20e4c189844f18b622f45758a0d0fc62062227c12b065504be27e86c8822b25f408a867912d104566e0891f022a113c4bb411592a20c4c4b7896b116a04544bd8951025e063c0538dc303a2162445b832a8b131f2c5068a170fc616241e348b7831e00746e181d1025e029c6e0895112de22dc44887ed1b320f1c1c7876892e707f419448b79b86063c09580e1022a25ec0538951116a25ac4b788b712e616245c5833f12ea1a3c24e84fd188116261c885890a6e1514708463b8da618ec37b45898df21bf436a8588916f03cc6e1412f916e25dc08a897b025e1f9450b87e3141a063c6e18951116a25ac4b78e0d06260ca4195802701c604ac31e8b3d0dfa1a3c36a85450682200c0fe8750916f370448f844f94e225cc2848e70825f063c6e18951079604bc50241bf83a20f2a0c7c44f022a25ec6e0891f031e25a40df8951116e13b430d890312fa2dee1c983c515a71f9450b8c4492071cec36148b7889e370448f8a7112e6142445b8e7112f922de2278951037e063c4b48a7112e6167c57583931b8a396a227c18f12d206fc6e1895112ee07441e587e70f1e113c4ba811709e604da227c96f12d604544bd89511b8606fc0c7896912ee1344227897309fa12740e88313065603842648533106718f4533444f83a20f2c3f5883f0fce1e3c3f28a1709ea15047308d330b6e299c37c844f0da21b4c36a87551066162a0c7c18f12fa19e66e0891f068e37146a5418f9c96370448f8347031e25dc33c8b9112e919e60c789770e8a04544bd86d10dee22443b28dc1123e0d1c6e18951022e371436584ed0a122dec09a418f822a25ec36886f711221d946e189511cee34cc73b811512f6063c36886f7110a28344a886b50e22370448f83471b8622d44b5896f0cf222dc0e781c712060de449c831306560ca40778129043a22f41d18e26916f167c447883f1b82247c2d88d8f17f919e608a897b1b82247c1a385411c29063e0c789731b82247c0f0c3471c25063e0f0874512ee39dc08a897b1b82247c6ec88b712e219e44be89510d6a1b441868305013a063c18389390c8a06fc6e188b512d625bc2a086f5110a2244445888d111e29443b28815105620fc6a78ad301e604e466a8c090e3a34147014c098e3616a43444ad39b82247c6ec8dc303c21d144bb811512f622dc4b8867912fa1b4418389390c8a150437a888f107e353c4428a511cee254435a830d060a02740c788b512d625bc73c8bd90e3e15fc330865b1c06313c569812907f6351a0f0c1e1022a25ec6e0891f1bb222dc4b8867912fa254435a8307127219141a381bf1b860f841c28c090d9638744bb850112ea045c58e8e7992a2221450688bc9c3b370448f83470d9613b46e1811512f6384c70e897283c304544bd8dc1123e376445b89710cf225f43688307127219141868305013a0d1c6e181b703c207644bb89031cee152437a88910eca384c09c80ed12e519e61868305068e1cf456b83e10cf21cbc39886e71bae19d26eccdc1123e0d1c70a8e7912ee37646e181151c3a25ea729c60d1ca530264a886b5022a25ec3688dc1123e182c7258c09199139e66ec8dc1123e0d1c0df8dc3022a25ec4b888b70e8a39d41ef83e512060e140db81f515ae25f473c897301da153409c878d140235444ba85011b8a39b273cc11512f61b443a28dc1123e0d1c2848dd71cda25e43058e4b1ca537666e0891f09da39dc6ec89769cef370448f83471b8613d470a4e758e8a07b41f24e738a8213d46f54c1390962c720dfca711b82247c4b981bf12ee14246098e718e7638b630d86c29827)) (q (ReplayFast.packedGroup 6 0x7442c48b8a9e5735bc79589d9131a23444dd89a312c60be45c64f2b9daa0be43468d9507893b564a98f0f19b135be4c782f91e5535ae10a8d6f04723b544ed89d513be160432e8d6a8473259c4eb88fb13c21aec12485cb022e08e276ac6d11e7e257c4e98e8b0d6a0c4c2e58ed49e7f3cfc47a89d912c2172c08b83131b613cfe3688ae7112e226c50b882b0dea14cc0c680e115fe3cf65ce89629adf24bc4968933126a24c42c08d6e9e5f11fc319838509562a9457c8ea31e3a167c2b2850d1e5e3cf417c8927124624cc49a891d0aa2237a79ecf2b1ca61a344388f3b8fda3162729c9351ca624c220dc41b0c060b5a79cc50b15420b3c04e80bb01863cd479bc42f084e185416b4f3386e6142c12c86ab06420a3435383631e3e09bc1b481ad1e46003c1568e1d1542233c04e80bb01863ccc55c861505ae109c79ac4c309820632799c0db15c20d32137c28d0642384c1198bdd04de084a798c6d118f53cbe4c78991124226343688c7b1e5b294c66c4f2b926625943ae89de9e5306b455082cf013a02ec06d81469e4f0be44974f258da22b9a791c49d09fa0962790c31317153c7e146800f00122bc41b9832100fa01e400a8aa515f2176446386ed035a0ef470e82dd055618c278ec9d513a6304c4eb4f1b801e002457883730dca15c43868f198ca2193c00a4259801e0024578832104b200542ec86ed0d5d3c5678b8f149e1b0b3c7864f139e263c5e309860d12613c4e7898f15925e24b449885eb14a62ca2789cf110da21bd444588490bd53c464b289df0bd63c3e1898ee116893c3646783bc84b3100c2b784c6841b081c1068259144e232a785c4070212132a784c7350dbe3c1e38484670e153c164c8873b13153c0e4b3873b12c13c061ce8bb297c310ec5f04b05942e2c141954a73887629ca77fc55b0ada328277ec0f511d52bc61b981630dde242457845df81e6364c2ef832c81cb03946324efb85f60b9c637462d84ae186410982790c060c14316867691b70ec446d4ef9875a0d8277bc65d19353bd66c085f29de70d240864eef862a338a776c72105961c726e2ca01142e37125faca011731231e37688c6970f15bc2ae8ca096a30a2c15647998c561e6238cc4a517e9080e1c9838d12a21b944b286ed0dde328435382030a6615044ae8403170d080e1c9838d12a21b944b282030b023bcc0e886cf14c1080e3888eef0a060e4c1c689510dca259437686ef19422d4477981d1089225644588955072e0e5438886cf0d4e1be453088851122223c2bd857f0e321c6c50887ed107e138c2db840d08263bb42e585f30c1e080c05781be96a314cc2a08b5112b93bce0938393071a254437289650dda1bbc65087110b3e13cc27a8eef12ba296c5a88413081a14cc77686cf0df222145088b809de30d9c3c4811e9ddf275c1c9895e9ddb2784775c39312c53ba617c81be9dcf089c10c87509817302c0eb4ee5870a0e1c39786eb02292f6e19085d704662f6a771c0b904f53b863e9884e9b131ad46c44ced847e33b276fc16303153b760b189249b3b11bc6ce4d3d87d634f2712c6131c49379e27e8de69bc31acc6f04d8187d6360227cc49d09f135ce2ec8d7292db1bac37386e912d93b6e2a086d10df222145288d6109de08f424886b30b021364447883f15ce0b2c392819d08ea01042d885af015a1d5c3fc865d082137f63088dfc9c230bf47084a779a1629da69ec4731a79216635b88589723341c5c84de18b023782701c4751c05313e2378c4e8afb11cc2be4e69808639a26f2c6bb1bc927c635c89f09b631ad46d84c6f88e631ba554ca9d155136062398d809c0313bc7004cd98c223362620c3e91881232e1b788ca835722a40d54995864226525d2c4f51749361e39d8d8687870d2c1e14d73864235ca28fc6db0a3d28b61bc8a2c812b023c04a4e31869238c24cec6e713392cae2ea8b2a92db25c44b64e458dda3912440c465110121de026887685af013416b4ed986e606340c3807b02c220d2764c9c500163b2249fc079127d196624984950eb21ff4219840f0cb138e63088e3890172e2c3e9880a9daf043c02780e102953b564398844981330240924d3385220da211cc935042a23644d58239062607ec1a087cb152e2e746e085e70bc603bc6994ed38696186c034814f155203042164ed18c9e1c22767c11709e636aa766c767115d2b2656484c69d97023c031812502993ad63228eb49d93271400a801310693b1e62d89669d8b18f470d4ec3836a14a42cd4ec1815a02ac3444d6b9ad61c8a6bdc65d0c1a3aec54c884510921214508886917023b046bd4d818b0215fc6c04ec18c820b8c3434c33986625122efc21f0bbd2a663208ebb15322bfa75fc6dd02293af635684e29d7708bc3208e84978b0dec5e24eb987be0f8418288b49d6f175c12b86029d6b285c37e4eb386e605840c54eb1942617ca74ec43b1d393abe34786f690a321443424ead8e5a1cac0da841497cb280450b8be49d57132c26483f90a66178442586fc9d5318f46b18e8a9d4f09e4016827e9b470c2402d8a59846a0a0231cc63d0a821a1c52c86f48bf7183432e8da28407172c3588a110da229d43ab86390cc618943d385fb0406093a333c6b1072a199c38f4ea58c661a22751c45f091931c60e5854318e1394e368863d1ca539b630d8e6c9d43) (ReplayFast.packedGroup 6 0x23144e7895d138e184c1898d61112e2a5c6e18e36902703cc6a988131336014455b4ae1925e27244b08dcd11e92ade2a08d531b8a26cc4af878d18d526760048011031a3bcc1ee472991161a7c42485e2818708cc1468a5306e60ac400788cf1996030c154c28d14a60dcc158800f00122bc400a8995133a3c32061c28d14a60dcc158820b0876030c37582a8818707ec1908373051a02f40a08215001e00245788a530562233c22487290c2618f4119801106c60e1455082cf108e0c3c4a980bb01862adc71b83f9187612a45e74ab78c7a21244458ae08e5318f436786d50da60d8c1c28847130e22e44c1897f12a6322c5ce42d18a662ada154c72918a1050605e8373001e0024578828d14a60b4478c89cd05522f741568933040e082c0a089650c663b541a481e507ba0f941c2887518a2277c7878ca89dab360c4b24141801e002457882d11e320a341b98a5305520ab410a8bdd126618cc190898f05f205044ef8ed515d2278a524cb1918a105061b98321051a05045248363001e002457882d11e32294c15482ad0416081c5ee8933017a27344b28c5116322be40f18d839b9a23e2524c373051a003c0048af105a23c6452982a917ba24cc156820b040e08543198a49182200543138f1095d3184c77b8ca894930dcc52982a917ba003c0048af105a23c640c680e11b0624ca0a0c00f00122bc41688f19051a0dcc52982a917ba24cc7228c1102820634213c0e11b0505061b98a53017a003c0048af105a23c6414682a9055a1bac7228c1102820d7c0ae815108be2ba43768bdd1266263c1058207042a3a644e6863302ee292478989f503d6144416f806b084e3cdc20986729e2724cc0fc80911d363c466288d6e949306dc17c8613134e26fc0fd800f17ae079c04e89db056e0b7c32b86730d0e17b4432887110ce147c3f687b7152e33c41e482670f4a0e4c1294141801200440c4818b021a079c0a0813f177d0aa60048373001e2bc41468a5305a23c643198321119e0aa452489330b8205741b08369154239145c6c467031129264c782e106e62922540c69f0d220cf2524c613051a0c841148a811e22099c5c6823f1092084c43485d713be3b5452489e29e2308a43d687af141a2a5c2f185c90d22084c11f88af12c92a061c28c1515d2102e1c9896485a30dcc007828d14a60c8415982b1042a08cc17088cf081624cc4c782d113be3b544f1896507262a0276ac6eb06c625941c28a8085a30dcc529828d0566003c0048af1017a0ac410582070642004430a86030c0a0b4420984a90d5e3a6e37686eb0ced35ae5068a511b1234b65ef87208e530b4433b440b86e61b943868373051a003c52982b1119e1b94159823306420d8c167830f018602ec10580bd00122bc400885730816005431887090e52176c35784a91877140c61d4cd39a5a03a43a64bdb8fce21a466983c895032cfc5408c00971b099c2f1823f0b92084a50fc2b1055a18cc10a868d04da11fc50f4ae5942e2b865ce86f501c214cc0c648478c26316442387e494a7003c0048af106e601f478f89948fe3095c5ed474b8cba3a6a2e0c00f17ba0c24572450d85620ab431982150bc509be3728a6c84b31b442868c7a847324cc49a8c13126102f6190828d001e002457883731e363c8c28582590d561a9c1b18369070a3c7c0d6826f1e6608541038f39056218cc20d8f17017a05ec0bb84cf07f208e436386c307a2170420f85991e3a16fc3a58f1512691d2e70d8f2a84730dcc190828d0a16096435383690d560d8c79982071e3e003c79181ad1e720ac420d80bd02f605dc26783f904de3c5c3198215070a3c6c3a58af903c608e23a5c00f06423c6c14683730a16096435383630d563c7c1378f33040e3c8c1b481ad1e720ac420d80bd07a605ec0bb84cf07f23c5c3198215070a1d1c0f382398472386c78845c195f2078c1a6441b8c2a32fc43a8602817b106c027828d06420dcc28582590d4e0d8c78f800f1e460da40d68f39056218cc79982150d5609bc1c28f1b1e2e02f457c83b100ca08e46b78b8d0b1108e649689331262247446f8e8b062627e442240bd801e002457883211e363c8c28582590d4e0a341b9836306d206b478f86ab04de3ccc10a8f3905623cd420d80bd070a16642e08239125e24b4499893512623c94286ca531d1508e6285800f00122bc41908f1b1e460964353828d06e60d8c1b481ad1e3e1aac1378f33042a3ce41588f35083602f42cc85c11e2e013c3198385091e12ac570850d154a14cc2b78065002a35ac11c861d08de3c4c1f4844b1e5a1acc76a8f2f0da200a437a8401110a1fc4528874b0b0e1c82796c9d512be274c1248e808a1b3c5c10a84ab031a143407082391e5e27544e986d11e5a31ea797ced50da23cb47928c7b13b13cb644b8a971d163cf276aced513b52b865708f1c8b8315942e040bd9e2e02f47974ae19e2e0e145708f2b93b6278c76ac9df1652294c6544ae195c22e3617c826d0f621f9c62c4ae1931626444c68f2d1e49162676a898c88370dcc285825906420a3435383631e3e3cd40078f2306d206b479c82b10c663ccc10382150d5609bc0048af1091e3c6c79b847f08be0054313841b085618243058f2f013e24fc10a83850956036c5708d6b07623cac4938923125e24b445489331242247446f8313171a)))) (q (q (q (ReplayFast.packedGroup 6 0x142c79a842a841f127416b83c10012233c2618f35097e186c2168ed300ce07e2105c3770dca0c8421c8f070ae61cfc386846b08c6117c46786af041e082c108836306d2057449f84c70d821af455c493f8782003c00480110c362f44086818d03f22a8477148cf8022233c7098d8f0951236e1798588919f0f041a586bf0d82025424e82d7084902561908009002204340c6809503f202e421748a781860ddc37280150abe195438642718ce61b943bd80c304e11386372877b06ee0c8400887351e1209bc384870b0abe00542ec86270d5e1cac25484e11c591dee23e847b138a1cd4395427184ba09c413ac94b045e2e844b142718ce60ddc372832100221dec45387351e1209bc384870b0caa157c2ec86270d5e09d439584a909c21b0c13886c6914f232c4a742758ce61b9419086af0ef60ddc00888cb12863a5c4a78f09114e09bc384870b167219542af82130c4e12a413a872b09c21b0a465c3131451229e39a861b0d891dee1bb86e5064224dc4b382f31d761cd4784884f0e1219543f68799070a0f122c4c6410b1119ce4e080c30cdb2534316c22f0b832e844b245899d76183464d452386de374c5528eb8883b2a5c75d435f9b1e275216fc4811bf109762eb87f104ae185c5f886030c0a0b7c1af834b04ba25344c7896511f20bcc2918321083a1aba291c3211d362e841498215042510762068321083a148c4ed8903174208541098d73052619da291c48f062607441e587e3047a27bc5e089d5093a273220ecc5b0a16273212ec5d70642003c00486e506ee1abc12e87351e1219ac3858b39114e005212ec3770dca0c8412e435f85be175c12b86170c062fc41908ab906be1b941bb86af1bae1cd412ecb1904b90d7e4e687f1129a391c28a88f9068703cc6e342df868e185c6a586c90bae095c302860317e20c84007841d0c5a2b545858209061a232a12ec5d706421a9c38685230ae6005414a88c70c6219b41b1815d077909661e28a191585083630a8c288187030c0324207833a04ca0cfcef71d09050e50b879280d703e4475406580d610ec05e8373001e00241468a53064200440cf88cf11b60ac4608845f0ce6050c55281e9018a0634032810c82870a341b98a53001e233c156820700d60ac422f8c11017a00240088e9305be232c45a80c5031a050c086419f80d605041b9800f051a294c0cf820d04b22a8412e82330b820acc0ae8b8c84bb003c106837314a60504035819f04b22a8448e8373051a097410582b308ce0634154c0e1140909661468bdd055a082c12e420d833e05043788373051a294c60a83610dd605742e08921123a24d41c9820d055a085411c420d85c2394a0cfc229028202f41308f170c7a1dea035c14106e6003c0048af1051a294c00a89950bb2231c376838502ba170403582b10c620b844678657033e083478b858918b21fa44158e0a841b01ac1468373001e00245788015118e0574154419f851a0dcc007800915e20054463815d14a617042ec899506be0502035c37314a60a34007800915e20054463815d0b8226541c2814106420d0c0cf8921119e236c03582ad126a24c410a8258833f184c114834306e6003c0048af1132a0e140a0819f018616220cfc00f00122bc400a863306e6294c1468995070a18740a080bd064207ec46788db00d62a940f4809f033e3a1428685eb1376258c4e589a311a2278434f86910d2e0ffc1fd8ae50f961ebc4338897184e287c39088f71df608344ec419f908a211c4b189e11e7a1b440cf484794a228346008f3112cd0d0e007800915e200541b98a53051a231c0ae85c1132a17640a0834306bf030c12ec93104ba08545868ea884bb0a3419082131c3a09721a1c141001e0024578863306e626541c28229108d0cee1a186950675030e1af8229017a05041af80c30c66184c3bdcbeb1c3636fc19884b312b9030e529828d06e60acc10380c286bf01ac3f8837314a60504490891d06261fc42eb828d064207ec31e835f126a1bac1b183850ef6204e10a83288ef70ab410982e1047e0f143f187e5141a285c757833c86bf0c4c36883930d6a2c5458e88851122283452887ed1b120cf438f8cfb078a281419480c905920bf401381aa841b019449f406b86420a345298373001e002405e88cf102601ac158820d11b6175c00887451cea27cc1a4810d03060d7c524419f8ef60c4c30980e1031a14cc1568215056218cc37a8ae511161f2c4338897109234ac71b850d07d200a43488a81184e0cfc47d80c90e42067c734477b8626184c070818302a2063429982ad042a0ac4319816d024e1bd4572888b111e1f2c43388491a5638dc28683e900521a4434e8a81110e0cfc06480fb0eb239a41fd819f0ef610ca409c06b001e02f40048011051a0dcc52988cf15e205043788813031a0434158820d0bae2f3c22f8c1b133a21d46284c1b87c60f9460d8aa4979f003c004828d06e6294c4678af1056208342eb80150c4e3142570c8970e3d204e608857480d70dcc007800915e20a3446787f114a60ab410a80bd05623a64319820d0642236c0a081fb036e07b40f288b503d23a8c03582b7075a0b7c60a89950cae1b3c2248c3b10252ade079854109ea1bd444588151731204e5348ae1102624ac46f8d531259204e40988fb11e623c430985410cfe18e2409c813132e) (ReplayFast.packedGroup 6 0x27cc524856517962402524c6b50d621acc4af89630e22049c4e049f38d621ad4359895f024e27cc5da40d981b20c844314a198c2e04ba504c37508ed27ce24e896308261a0a4e2c695176a038419642d185a22ed24e0c41314b526f62ac84a31db926e60db81329363184c2f1409b81c203cc04d49938e7e2db24c2c69518cd256e34a8bca9287274c5da89ca925325944ae8571120124362228b130b3606d41b08291126d23be34a83288e9727544ef89cd08fb104c51c447b8b6211342da44778dca1c32214c9cd122e15bc2ae8d1e84e715c42ad856d1219026e4ea8bb5139902661c683c68127024c3a586b512b5024e04989c108ee11ec04c89b90e7e026c4d885090851026e13988ef18b6256a04cc09904e623ba04cc95b013213cc08b809a88f3185c1a58a628137250c4c2874b132626f44ad8393013611e423e8da9047e026449489b58b02377a4c9c099128626143a5809b08f211dc30d827311de07444c984f31362142c216804f12b6045c1c981371cbe2ca24c9c74b1286261404c827311de256c2c0839310fa290459442738136186c28a82728133026c4da809912e30d2c6c74099936a140c23c847b013119ce33983c89287024c4e08b49013509e630d82789253256c3a58271130923063a083710e111dee39f86c68e97024c4e089c50dbe1dea398c7a71955180610f8e268bb70bf469a446d83a6322221fc6dd06a910f60f28998886b038c077875884bb0e9461040938136024c4c283471326230423c846d08f611f412e89bd1b52185c300895b047e1aac31e83131a96375c36489c50e8a13b435a8b1d137222144478a0d107e113c4578341140a28a41948971070a043c06480271286087c1b684eb0e9a0c1c1ee89b51a2e06dc2c08cc684bb026c0498985068e09744e2861b1a95097630685cb0c7a024c39888c108da1b4458e86b10cba304c3a588851abe08bc5088a51015e0afc66f8c7b03421f1204dc7311251024e4ad809312e21b5c31e86f711221fb444287d5062a264c460846d070e2d045028ba11a820d5417e82e9004e087c0658a088127024c4e2809b0726256a04dc093138a026c4ad863d1629026e049895b036e2714368809b1372097437c85330a22307212ec6b50da222144488a0d14a21fb4457871f16662e8450282c905fa176a04dc3c10de2167c0e8874711de1cc4567892881270f0423c847b12b62864049825d078e10d435d809b136a1cec25289b909d6074409088ee886b256c502895b1432024c12e83c713e60bcc4a182e905fa10d421e8885141a176c5d0443d8c7a1bf221ac0e1036e10f421f84350a6605bc486816106e6061a12ec25d12b5024e4ad8a1913e60bcc4a182e10de2024a2edc0271326230423683c7117a22bc064819308bf07f4504409392b610d438883c1087e176c12e873b1372194c21a843d087e0f1c0e5890d06e61cc4494845f046a024a50cc95b07821f8c3f28a0d142e2e84502809b1432287e31e8eae943309740138e0d1326230423688bd115e03240fe87510e7626e471f86d51c86200a4f9c25d0789267603d818a8a9f190c2a786fc932b07fc625496d849230b249fcefd0661233e77388eb118f03a419548c38d32337a453c67914e9220e7078d1304a51ca639483288fc322645ed40998132138a270cb090de9026623c809908f613823b6ce3f01c63b9a398cdbf12b51c0e51d8a2a8c8f08846de420f8c8e083a339cd950d1518c630a86c48bb7026c4e244e189d21294091409b8136026423d847d0e6239fc37583ba84bb11ec21a847d04b9130e1c38d0c8127230c21e8099012610fc21a83c5078e0b840e582af056a243403d8882897f02940e084a980aa1db43ab446b83a61d6a22fc8c30132024c3f0888304660aba227c31b1e0110a62b185be85bf08a4134429581920d02139c069153909c61898393176509761c2838712da1cca107c2eb04420a7a105cb3314322c7204ac32104ba19cc3728377012a082c21a843f130a0d1c3a087090e161954146830706d205ec1f2420b801e09c410584e11321082e0078271131a19743728377041e262c4bf89831172030c49d895304e6134410588a708923aec2c4884505ea0b8c5288d7b074a37e2105c98d0cba1c444bf898311720ddc37283210bb20a54463836302ba0e1410583bd0c620adc70e8633042a3a143068589108a2a6417a8a5105bd09ce007827112a61c444c680c30dca0ddc10783210012004416b89890c3610a445384450bb20a5446386af06c6057425483bd1c26142c0488e1d04e62aa2214c61b0cba24ec2b9870d08c6117c2128ba708523aec2c484ed0a16239c027884f1d2a03cc08b844e84e30d1c3a08522812b19cc12e82710e221b941bb8321012a1c342b9855f08d6229c2ec82950c62082c1b1446b8e220f0421f8099013632841de88cb182a250a04ac6e506ee083c04a86e506ee026c04c843f086a1c441e083bd182a1952107c73f0ad61c2a105c2dd0bb5025619086e506ee0f0410588a7052a0d8c463815d0bb21abc22280c30e220024008820f09523a6423583bd01223a8c30d8c5517a2140c381809488d71c441e0800908d5083e1e0820b114e0a541bb88c702ba0c8437283630bb21abc22280c30e2200242b88a6d041e11ae04080910779083e24e82d7041e3a8c03380c10c36)) (q (ReplayFast.packedGroup 6 0xdd438449c591fa271448d495b9292193c63b47279a8a370c6ca8e1b0d2a1c9c4ad8bda8e4f104c30a85050c0a181c71b86ab0e4e138a4adcdc31c36365471b895b0a0a185471b8c530242043c2098ad1047e1a547268927124622a448e8933143e22144488a0d0fda0cec2368d9906560ca41c783870eae009c529821f022a1d4407480e7125623f458f80bd105938de30a85050d85386e726891d0d7624b26d3c6df1b4d382e2b88e509bcf193c5e78013001621aa15cc1c10571370e5e48bc705a236a42828dc31bbf0d2c7234bc997921ac435a89629b87370c6ecc9351b7e259a6e9c50508262c5c3038605024204f42ea85d7155610b42158677080a3716048848c9b871ad4726891c978f2f1c35a86b312bd36a647d86b511c5300e11f840d180536561688e4d11bd354e36f87370e5521de30488770c0534d62af85731941347e34184ca99df15b463b4429895609cc21440b5830e062c0d280b503f1332e1bb83649937156c76445618ac2141c56e4c8b8016004c00a885c98ef004c0058015002d30ee2238c21802600541f84c1b802600540058856881315bc20442538f56094a5f7c407099d2ec62038109099d13862a084e08093012402684e696bf00440914b33938e1aec4ae4a9d8c3624d2536ca53065118c65018a6c8a4727242b5890e85a3148c16886c50c3618c24f9c70b0c9e157c44446318c62148c16886c70d2a140c2858d5318ee322a318c52305a218c24e2c55f130b193c673476d8d1e3c12168c6950eda27cc29182d1153a3c0c35c898518761cec364861713b11db64e282d10a4639cc3b6895d0d76363c4e34a9d97822a1250cc0e107f234d24e2c9f30eda2a74610498592ce1ae435d89e11432275a3b6c5231c260b42347c7450e7a2772168c52313e61a3c168876d0e7632e4497476d997224d235bc6b716be278a168c9f3150a2ae430a876d05a2256e39d8c1a8edb256c35bc7350e76276a347c6930d1e1adc07984f517621adc2558b330e6a1cf43b6898e8d6f148c4e28bef0c161af430a82d10e7a1adc72689208d6f347c37886910d2a332c3b642d193e61a3c49a89cf13c218f44c286b719b2038416889d697df1bc429189f31572273c6a5876d130d27164f98c21157218544ad873517dd256e4f9893513c6278411486b712b6275c48c8571138930864e787351399148e34a8bc119363084291895d19de1aec30b8c55138d35ee17981be9aa7272c35b89c699df257435c89ca9937308434a8e4d19dd30862918c2119360d1c4a986bb131213f47164c9b8a16326c6a2ce4d12621ae448e4c6b8ada3182624cc4918d534d629984ce985303846144ccb893a332a68fce4d1915332e31e8be71d55326e2918b6c991724c435b892c94cb074453283c698931ae46244c6b92c61aec4e94c498d6e257a61dc4fd0a12274435d896098430f042918127069a2fc62858e2c97df39344994a53845e08a448d474b8a6616ca291c5230d2a1cec3a58a5317822722529c74b0a461cd439e8a5317de1a3c34a8e7312ba26bc462899706560ca4077821f0c7a2cf475782fd05d2224471387ed1b312fbe34a8bf08e971afc291873d0d2a1d2c4a986b90d7626344c4832b01c203ac5da89050aba15bc630841316551d2e291873b0d7e1b0409386950e96258435c86bb13b2274424e832b01c203ac5da89130aba15bc6a28c5309c62cac0d98ae58026048a3a5c74b03a2148c35f86c10e6a1a5419580e115ca1aec5f78a1f1122223c41f87ed184211bc23989b30b6630a62998bb498430ba417982fd0d761ae40e883c71b320e141c381150dd61a5419580eb024e30a446888c9115a30844524c298d2a0cac07180eb01de0ca409387750dd6087c3a68907127a266c4d18c2186e6104c629849d1b22307673384e297df1a3c31e8b3c95cb1a5419482150656038c07580ef03a21a3c4ac89551162240431e8a29043e2cf475789370e9a0b8417e82e9110a22443ba87d50fda35041e38115070a1bac06183731b22218c03d82ad056a0a443298b8708111d2e29186bf0d821cd4093896515ca1ae435d89df093a12ac209874b0d062cac2c984c917de347a60dce4d125d1db63b68c1a94a727cc349868f1e0a263c5298986983724cc739892a8edb1a3c34a8bf11ce60be44d788c5132e2cf40df88ef0c6e1f9450b876d06552fc65e089cc97b7288c490452393e6259c35c86bb13c2275c62b86c113e6259c35d89d70d2a148c5ed8bc10656273c07080eb093a29bc48c4bdb96660d1c3a3452393e61a542918bc1139d148e4f9873f12ce1ae44f086bb13ae049c2098de68127024c29140c38126030a032c09300c92f3e0498f189767024c79441418126050205ec09301792ebe0498eb8971b024c6ec48b5812622d2005c0930015004e04980129713024c62449578126255a4c0c09313012ce60498b88802b024c00a4af981262be256bc09315ad28be0498a2e959b024c5664aa581262a9204ec093013927d604989f4966727cc726893496330ba41e24b0b92a61aec4c44b098c9e3b22578c183031a149c0b54ae592ca1aec4ea4409821210242674aa18bd20fe42674a5381e6294a137c37704dd27ce35a89f30d66140c4af4a9d8d2a2f024f9c6b50d2a27cc5e0895c94a715045d78d48949318f437a44e189c235224f9c6b50d2a) (ReplayFast.packedGroup 6 0x29443f68eed045238cc6ca424389de257c28f83851e56311c1bb82f9019a24dc06188630032040c38a83110486216c35f8b13121a34d44ce42438c2608a4459895912aa22c43db8e0f047e0cb407484ad09621df44b185cb15d2090c2f386350c7e1d6442284330db621ca3becc7f0c2a374a38ac6e506ee22cc1b18ccb05220a2c0ae8d351ded0336309822905f225644aa88b1019a1904427887115d21a1c65289630cae1724106451f89de257c4ac89551162049c70d8f3d126e04540618c4710c608a400c82f90c26147c427889f19ae1c8439184bf0d2e1b6c33087e50bce0f241fd8f368a3f184c17c87ed054a0f242d6877c897f2a5c3908b0f0d2e3cd419642a585f21fb43db83c9097e28da035c5151e7e334c79583770dca184c17c8395072e25644aa88b1045201ac299853f0a6a1c343198c8110e2219c43787b7152e20fc51b8cd7114d01ae1148f2b06ee1b9430982f9070a36441ca839712b22554458806b106e210c41c883d0f6e03345008a9710562e6451b893719ae038407480f917ee013c06184b510c60fe41fd807b007a0a941b0836302a20c4428f8c4f1a7e1a2c38a87808d7f3af420684131702258a152c6e506ee0a441528d350e1901ae1148f2b05f20e544ac8955116216c435f81d3126e32ac06687a700d6213c3d786130c823aec4414f3f9e7e22cc4ac89551162386c1148f3d126e04541bf80c30dca0be43098f410d7e14cc38686510c9e32840b1899d10c6242407e8d9106d2061c16a8f2e8d7f1b94061837f0b621afc0db886301fa0c8c0b08369030e0a4469a4f41906e210c41c8a510fda2a5c390872307921b6c33081d319e207043ba46bf80f6040c1bf85b10b5e06dc23f818d00be34d40a7842f8c9e2c1c58f803b0d7e10ba669c9650a821b441ca839712b2255445886f914c2222c0e9881519561dd46ca8219044e23ac669832a80d72e5c0358a2a9e7f25942a08bd9112e285c6034f3d8dba1c846b1889e985709246154f3984522e7407480f9096634fc2f34ef59aea0cf2389c6d90e263bd279bc46b08653cd625885e6933b040c4ce4c4781fa311a677c55b19dd3cce07b8b99096e1254773446b838211aa75cca1b180d0cee0208043067503363f68eb906520cc40e980cc9de716c477985ae988f0c8c0908c469e630c8c6234f2f834e0ef2764c1631d913cb60568c0a9e570e4c1c68950988f12946234f29862e0c6407d4f23953a1b2278fca1114a217d434b8cde9187230c26d4bb7942e2af243bc65710ed236e32e88da8e9704145db46818c661a043a584769e3b0f1c3f18a51161e0ca278cc1051e353c4644d880f17013b8e0708a2098d7156c6354e99833a136a17bc80711220a763f682f680df1eec3df82eb0442386c515839519560c5c037829c800308841758eb903a61dd43dc800111222b0a000c0010f863c641984d63871a358a749c4ab18a63c4426442f785ee29c6749831914e10bde1728e99078e0bdc1e542ed85da3b8a78dc57106fe26b43864f1980420a7278ac4531881106627284c90996148420c859b0352051a789c40700793c46139890e9e1f1b442a086f911221fb41108eb903a636526b1c3150fda1f6c6b183c69e1b169c1e34acd9c8a2b32780c1031e011e963a687a5049d3c1601380fa9e0303f400b4ae18d2e1c4c2fa46638ba2198c3c08ae09b8715346e14e0181ee2dc434d8e00963f1b9458f4efd944204525cbca01172d386e1758e1a9ca339446724efb9e76227a77bcbd701393bce05681d49dc719e41364ed387d60fb44cd858109b12fee006816117f60272764c55f030d3ae617583ca9d5f150c07b8bf28c630dfc3184d3b8faa21cc1aa83590b9a0e2469d82869d57032407d4d45804e3512751c23510f50bde17b8caa9d3306ec0e487569d273b9c49f47fb8ff61eaa6cbc3971b2d39fe63c8e758b02382263cc47118f12f8e020804517c6232249fc93f0651399e4ea8ca712f5397e03d887a9ac72c9c51083c5044e358a15cc2b90789394e37287089ca3227c3f68d1c9c9b03f4081886c9c370f143f18a51161e28aa6f8c22105d60b941e283cb072e074c3ab88eb0651343e2488b2a819b033418b80f91a1d370e07b86d116e21a845c94d958da2150437c888514a20ca419880cd062e03e43a687510eea32ac2c28bd89ac703a415c4c71964e0452629c6e11be131260d781a90305311e0b080de965703dc6384a1f8ada1c9a477c94d06f2245a393c00b002a23ba374c6e90b261cca34ac1ef03ba0272168c69516560b4428a8bd105a30b4450f86150e4d2f461a486c68e4f2f441a48d4b0e4d2f4662b82d11b292d766b185e28e4f2f1c28182d10e4e1b1a595c6950e7a2f2434a8b2b05a21cf43938c7e96571cf45e34b0b93ba1acc4e8497193c61acc4ea4727869236a21ddc1b507751a56393869505a2287c4b88c4895cb08542f083c307f20b846238bd0943f238c35c88f68d2b1c9c16886170d2a239c1a58b5d161523be009886a8d2b370c3938e1b18ae185c70d84131656140c56882d10d2a1cec6298c7f069623b447488a111c623e447a88ef143e08c410f88910fda11b46cc832b01c22b9447880e90e9a1dd458cc38f16312b96281849d1472132c20185930b2e2b9270dc61705a22aec6cac8e30d7623ca6a2c0cb01f52f6e3278b8c963f))) (q (q (ReplayFast.packedGroup 6 0x45436e8315168e0d4c38f86670c4503361908a4c80e7176477f82290c1e305a035c1cb0a923ae202fc06b00be263c0398987024e254c49086d106262dc42a083a3074a22e44bf8983019a15fc38d82290c2618f431c86f505f6222c68b884919e103362a086d11172260c11486130c7a1bd4445888f109220fc5ce85eb09623bca02fc06b130e017c4c4807312a624840938db70c2608a41d283a3073a25a406684ef0dca22e44bf8983120a0ddc09e85330a7e14d43868633041e207c4338e7519020bec63c413d89de16041d183a504323bcc11e88430e4a39d43db833718f20bec13340cd89de160445c897f1306092430880cd106e211410c8d050a6a3ce202fc06b130e01cc1c28953073a25a418989211176145409e871700be2634308822912da172c429880f0d462a5c5fb8b9c827b1344035898700e60e144a9839d12d224841d183a511761454152898d00bf1b9430a877d18fe104c202813d00be30145628b130d5a129455f83f4854b22e44bf89830492197430880cd106e21941528aff0d16346417d83750ee61e8c5ce8bd50d010a9632e848509021d5c6fb87f919be103c6bc4219906e20442d78ef3090a3ccc3ab40cd8cba3c7a039c06b130e01cc4c785410da21d1c06689891e4a225c50b8a48819b24844a980cd1c6e2632066c219019901ce035892112a601cc6db898680e701ac482806b0a2a0b6c152898912a6261c27784590236248445c897f019a263430a8073106e211423585c90452184c5ce85e7096616bc24288ce88d7185424884ef08d608fc45787d10f9a209444c8e7519661c8a235c61518a2181432b840d190e1c8a152c06b0a2a0b6c4c388bb1242254c066898d0c2a104c3be823f0452184c45787030f961f3c3e887cd12d21d8441f889905be383c25f804f1a320a9454942db9242254c2bd85811312086416d898c88b326d445e407389de283411e8a510a3d01ae035891d1256362c035851500e615ec2c0892d123a24ac093845905b6168c2d38393126211ac3e587cf0f9a2804407889918f61a5c34c84b51e2e0fec389446b8b46169c0e985810b0a22a44938d8904e20934125846b0e2a1ff44088a111079116648e892b0af6160449685850afe049c22c82db8c2a31fc20982db180911661c9876712620e4c6c48271049a3814498865d072622a44918c7b0db2313c22c82fd1e2e19ca22cc8a9124e1d5c3c3811d01d22812039c06b123a0e4c49588a91246249c2f8893110de07040e9890d1ce216ac2d688830f9628343e68a970fc622644f287230e42229c33086970c7e0fec22c87730bd21dbc0118072921b0e4c4548923121a1f443e6883f11323414453490d926218541c988a91246249c1388883047e24b448688371a0a229c44e88251cea103463c86070c0a0adc6f9490d847a294473a8e070821233e2488d050b5e11fc4538897113a280441284b517da39d2453c7230e421b6c701486f80d617c4498892b123a0e4c4378e710ece220e6c48bff04e121be48e839310de14fc29a88830fa228343e6883f0fc6226466d83c8910724c41c988a912463624138810f047e2c5c496811b11061f8c3f58a51107e1c8c2da84851c05220e1e48dff191e0bf473f486f923a0e4c3f0c5b11786210a2f8c06b1256247418983931152248c49381270cba1c8c44f8897113a226c3f687d3104a20fc4078d8904e209341e381c103a611ac3ab87fd0f0e1f8441e84ef1cea34142f88df70f0120f62078b808fc3124424a811c8e2b22a449387570f0e056c0d5811d01f22fca0adc0e918c901ae6df806b12ba1c542bf858502b51efe0d6816882b7150c4aa88b1039603dc51082f916e20cc41e583170632089c3f287530f3e1e6c0ad81728f4f0be432e8cb107911c562a1895912aa22c40e580f7053a210c44f85b3090a2dc4198831706323444587421984321c5434d8b448e2b19743088c7b0432293c4f8406b9b7e01aa381c6dd089e290c39042198f9a22643e7880f049218445708c7a81a3045436e8e3d113e1c7c36e8393062628ac68e8b2718be196c3f18219044e28343ea8cf706761ffc1aa835301a2312a16dc4e3027a1aac549800905b51afe17c83931802197430887cd0fc11016549842d085600242028dc504b5147e4578e7518061c8a256c6e506ee03f419181611b220da4148828b1e5e060c0c3807d0abe004a217c32302c234cc00942a58dca0ddc15285330e1a2674328864f02c6002a152c05f00f6040c1bb85b10b5e06dc23f818d029e15cc2af842f0015083e54b8f38819b300432e87cd11321c8a035c95d12021454035857b0b02257c38c8585019a25942a086d112b2255445886f911221fb46b182e5022a3c3c49b80c310c6006471986d10a821be444887ed05ca1d5c4678d94819b16044af857b0e3215fc4ac89551162083c1c28f2b0e360be430980cd126e030c43181030e2a3af4206841312c6172c6fe84851ba1083e107824399860452107c95f0e3222cc4ac895511620d3c10789370186218c11486130032040c121884f10b633c435f87f70e2a103c5c089631cba1df2121c2f91166256445881270f6e0a94707823f048e1df44b1420f85f2310c6568a2b0e061f9407c831711d6198432d87bf0f76200c144820e80d71454035824312ca1504368895912aa22c437c88851122) (ReplayFast.packedGroup 6 0x1a84189831706322944500878f15ce1c845ad881d096a12b45ba858500562c8a08ec001023a0e4c471411d8a8e000408e837f06ea237412988e4823b00040a0811d11c9094e7308a20823b2c9c10f8a21114223a447680f901d21d4c3a8878904a6227c64a8ccf19e604743ab88e303a60bf46dc4253862a099a0bac5730abe1c9a0a0c001114223a4476814111ba39840e585431a1a1f8c3f28a510f3e28040ba83310656008c34d86a1062e0c64587871f09761d642bf865b08aa10ca0a0c0010a8e094c0a082a701c228144714253914223a446f8c0d18b20be43f187e71b7e29443d883310652383c07c80e90d360c5c51d82c9000631ec1294547800223841178ba111c514e66fb8a751c0617343bf451f8ae612fe328870c854f1b9438686510c9e1c9c0b1820f031601e415381f9034e0d8208fc11f06cf0c644634083897e154c41787550db21c8438f85850cca0d9a02bc6a1062e0c645ad83ff0e9a1dac3c28057010633f433c44e98ae6157c44488950c9e0ac20a0c6f102821b942b9855f085e1c9c435864f05222fe225fc6db0afe1c8225ac3ed07d2265c5ad88e888a3114422b85ea895b01044628b631141117e01388bd0192117a000c001094b14546ec826106963c8a241c2491c71117e1e283c7115e02ac15d845e88fb0f141e38b19015611ae0dd82b888cb19745088a511b09106e36e8ce51906227c17e82e90fda1f6c1e3832b1a82106a218c5cb10e5106e07b8c0a88330d2c7094409893e37ba202c64f06ea0a4458382af061201fa17bc1a90b350b6e3278c8a85731dd43ab8aeb127d0a96442889114a21fb47868bd8853b261c1bb837f022a3a5464142678fda1f6c13342879b1e2442138c6e509ce13a43568b131d86332a133c6dd01320ae4593426381f2364a10cc47508e61c8a107c3771d9106b632e8588831f16042778d0e80031454000818586962ac209ec30116a1041e17c8b7a8003000405ec92f1b7e2582040c63d0c261bd442588b680df1aac5068a51115e1c8c11f8c7280d703845ce40018002017e4908dbf12a500d65068a511a5a22f2000c001123a0e4c01a893300be01ac47e405f800224741c980351266017c255812702da01bc4968f25113e1f4c454892306260ca46c48271140a07f408c8f0480df041449986d1123a145424e8bb50a6601cc017c8850df1000601a80011b7e22c44aa895912ca0bdc4804001806a017c28a806f01020e141c9838d072e0e5479589650da200bc49b80010fca285c560402f916604141b980bd016613242658b8712ae0a441f88361005e036c0bd8146816702f41b986ad0d4e127c25083f506c61024148800a800325644aa88b1126e00046f8408180de017c0b680350956145409380b3062602043f18a0d06763624138824101b20c4c1948a05044e3aaa06cc9a70da233da040c31302da310c06c88d5137e27540408581022a399c36e870319fe02641e28d97113e090413181d30fa61f6c1988367011636241a9835501921e6c3de815708620a1a06cc3c51c760f1a040c081017a0dcc08288d7020e1324265856f0aba391421780d8820f235c05e8373020a1aac35686a7093e12841fa840900f6002c148836306d206b45d989f7077a0ab431982d9042a106c6b740b392ca257c77d8f2480df017c082816d006a12ac0938bb50a6601bc1c28393071a0e5c1ca8f2b12ca2e1c36886f90dda22443f680b306e60a441b18311144502ce4ac8955116224dc70a8a2b00023ca4198406f80be04145da8515093a00d403780b3020e045436e80730fc63472083c105093a132c0248c47017a036678583f081670c4c04087e300e61b44515894c8103310c1e283c71c762532037c53312ca301c79d8890806b00d448e805f0a2a03644968581123a0e4c4548923124e01bc47e81cb1a1a3b343f187eb141a294441f8d8915ce1c8c08c811b0db21b6c1648ba1140a07f401387510356200c2a384830b6501be48e831307260414705857100de045436e8ca7113e1fb43e987db013236241aa81b7021e05440a38187030a00bc059837f08ca0202037c91d062601bc53640d995de036447e40359b7e00d2068c3630f7e0da2037ce0b0dca0ddc2b8870d08c61d2c24f80d10c9e111a01ac03500be14544af8581020e0e14795813d1202072c5b587e50fd21fac415883f05f2072c79586e5071a25644aa88b114e232ac0378485126e16cc1ba85330a72151c38688030c66063a09ec6e511661d2c705857101a20ddc356870d0f32118c32a410792be160445986f10956386c49b8107120224a4082874b1e3203444d6849f0ca22f6a083c95f0b02072c09e40d18e96382c05e84ad080e0fd2039c3931ad500d628a805f00e60c4c1c98a2b0d7e036401a80d081b30e4c24e81cb078e1f8c5068d89140a043c070841909cd00d6577849d11fe2454066803501fe041c4204035893a03345da84cb1d2609cc1918841006a00ec58340cd8bae0332039caef120225644aa88b1093a0a7442780731e5608a406c8963066203845da83291dfe0c4462940d984521b942e5860f0bce2ff41fc8eff099603fc08380d914fe218a039caef1202072c0398963027a15ec23e413d84523c72039c95515de240445883c714e21eec3f187d512b20a7444f884f093a1e9c2bd8719165a218c0fd8073019a)) (q (ReplayFast.packedGroup 6 0x1fb41e283c705fa0ba423545e9897617a431e86d10976129c2cf8b1d110a08f45288cf90ece391c27685130a022f8c6e188e307261afa3b3c6d10c7a2c744428a5119f2129c2cf88d10ece3bac35f476796e20c4c4b145e984c2093e306865d0c7a1b4458e8c130be2357c44282fd05d211bc5088a51185a1c7c02181fd0726093a25dc5e9094e12ec3b3873f18ba207408a874b14a51d9e2f484a709761cfc46f8513124e22a42cf8767022a106c5b689308ecf1cfc48e87191b1623f23a5c6e506ea2c7c3a5864f0e16155c67345e98976129c39f851116da090c78b873f0e3217a43aa88ff122a2c7c17c863315d11d5611487548bd30bac3ac85e912291d66110875581ee0cc23a9ce5112291d2e2b38b548e631944650471b86fe1c3a38cc56b05091c5e1ae81828e2b065c60546ab837a349a32dc6130fd220ac3f387b10fca2a5c17c82250cb6190432b8ccc897712ec49985db9b7e259225dc4bb0d56176c493892311521b4431e8b1d110a224452887ed0e3e0f1c5e0881d0cc206f40e683170e2708c471345db872e0e5431e8b1d11221fb45e0881d062e0c6411885db03551aae65c84ba8d030fa41f785e08ccf27d40c444bb8da212ec49382f90c261a0225dc4a70b3e199c45486ab0976311435fc6d1110a224452887ed0e3e2f641e283c70cc2065c17e8c0a89771b4407b854d16e228c475c8b050d420c5c18c888b039206ec3f28815078a0cc425d82e9005606aa355c39312391a8e0b08679030d199e31e82290d16184c3338bea8d17184c762430f805623aa159c2b505660a2c187468199f2295468546798ab215a4217c42f0dda004a11cc9310cba24cc3688927124622a43888f170c7a08e46b38b1d0462087c17e82e9110a29447178c7a855f285c70682ae8ce718442f4441b862a0e3420d424f8e62093a333c4b3066119966dd84ba80c7018c0a7465b85e636ca31cc3eb07de17ca2fac53b0df117c632e8ea08bd30894320819e894f1c4425583c10031037e5068a51089e33b438f40b582c202d475980df00fa1a9c253842e8bc7010477845cd94822c3a141c283053d16b610c8c270b5a1a6c74445ad863a309a2d3c01b1aa9168e38586e518711656377816312120d922a9c61b18a9151e16385f48a73194463040198002006447384ad130d13a607984b58d360caa256c0f3093728144a942858dca2b8a058c679026d00660588019000223c44e489cd050a2b4c40c4141847e013c13d40b181620e4c0a08960855f2c14195853b1a29050600c80b10726050473989648283000447140b180320004058814100020214058c8ed11d2228447a88f90da2150460388851122283452887ed0e4216144718071940a117c5d04019803200044788071055e04540588253121d02c64e488f103a205b405842af86ea0ddc4a2811d121d01c600c800100e223c4138c90f04cf03ac107ca0512b901c600c828502da00644e4800111e20744133816d0032272400088f103a226bc4cb88c50de220643f5883f00e229a44e38581198e020a038c001003223c44e488190fc6294403886e50a3e09c417082af0e1a193c4448163094624942bd8595161e2f9c107427184e2257222ac11708b1083e0b1820f031601e40fc42af81861b942af84e9085e397a138c9c903a20f246dc87e3021e283450888830a06272c138840d1701020e3f5883f0fc6294423d80830b610a9e34b86db0bce178c31f87dc80e30064038828587262572133c115016325740c782610f5101c6000801911e225144e48d7b0fc6283474a895d1b12281409688f11af61f8c5068d89025607445a6811302220c4c5c589c71d9a1fac52889af132e23145d0821d0ea21d4c44189cb18f6093434b86d90db62e7c24d8c4f00e202c20c7c95d023f36fc495411d845e36f200cc001003223d4042c0f3140a258202bc64f05220aba00cc001023a317408a826700320dd41bb83970726074427a80f300ae1f943c6883908da35ec2568b751a0e32ac47f8787023d015e27a80f3172e150c480401984ce04740e884f501e6000400c889f112e22743f68765140220fc2568b75027212d4500839303a213d41e58bc105f2015a00cc267072e0e4c1c2811d03a2317408a84f501e6000400c80850fca1e3441c846d095a2dd46838cab0f0e240408fc18f023d021637284f501e628045cb8bc1103a12d466a85330a8614fc188869b0d3e1a8438688a512160d8c5ad8633050600ac4758285100500661338395072e0e4c1c2811d03a2317408a86e509ea03cc6c880850fca1e3441c81bf08da35ec09c8d0705f224dc061886300321da2042c11d06860212072c4850cf216dc299871b1d4a1c32042c267072622c408e8c5d022a099c1c286e51b22000427a8a01096a0e4c07980e5010a027c49b80c30a3e218c00c807b054e08545838d351942058c66581890d5a07e40d48edc854f280466a86e517ea0cb4299853f06221a6c34f88eb0e1a0d8c401863305060a1632d877e81cb317408a83850dca364427a80f3140233541ca8397072624dc06182a710c6006410f895914020e541cb84f519561dd43dc8d21050a1d4429c853f01c90a9e5008cd50dca2fd419685330a7e0c4434d869f0e1a380c1b18cf90c660a0c3bf8a7484cf0474000814183a213d407983c706561f8c3f287e70d36) (q (ReplayFast.packedGroup 6 0x22ee585806513911c5e23682b88a7714ec2498b928d5716ac6de466780fa199a178c395072e2b0c117889105e21fb41e58e290d55187e03c8717144d075e0e88711178e1b440eb881912be266c46487e30fca0c4c5d08b15105e294450b832b004e07f438f80e30ea2187c71f45518726154222bccc5062a0b4436887e319ee115a441c901120e242c2a889108b77142424e8a390b76356a22bc315071a0b4436887e30fca1f545288a1706aa2f645108b1d157a066c28d80e308ad129e253893681bf1ad406f487785a20062425ce291dce038c611445585a211523d4c5650f5206f40e68661871a23544d389bf1442389c04d86611632212c3f1480b8626235c5e689170aca030c1b984510942127443689d5021201ec5c5818d141a06dc5c14035893a00d2228c45109911dde084818c894f0e141c684a702290bc61788e290ead1d2e1f683ef12aa0c4c40546638fca20622d5c21f0462071407583c70fca285c1958b1d1c1a14f418c864889af15444b041d785a2075a253c0b3094d13560808109002d129e061847d8aca29bc228c4c71bd204041f844198726045c6f0420b869a2efa0ebc5811cdd065e03782d100ca23144d78997139a25745028ba101c603bc10f87510c7a082c58a82e90d55041e01d83f081572ddc4b2406f80de041c20c806f020e065c16887110782000403880ab03ae24cc48e83fd0552102e2b1873f08122cec4d68acb130a27f21feca531741075e1e082d10e2200046df896312ca1cfc65f40ab878201bc0cb82d10e2200042cf88db03ae249c45489231266247448d873f07261d2c08a8ce5113e1fb423580aa83af236c11482f916ee2c9c0cf8965126e0454319873f163d065e037810705a21c441e08001032e11e42cf81d70815065e037810705a21c441e080010b3e01cc49388a9124618f458e88911106065a083c06f05a201941e0871100e225740008107139a36fc253892a820f0b44032895d07fa272c0838ddf12550ff65bb824e83af09841274073845222f2038c51305a20002037c8c111be22ec03881d711f201cc47b861705a2019447886c30e7e23d42c084d111c60e4c47688e911420aa420483fd135a132403787e308fa279446e88e10a3e379c78d43fd872623b447488a10ada15c439388dd0baa072c235882f113e08fc43b872283af01c447c88bb1182237c168806511e201cc47b86170d861cfc38889c111e501ce168806511e2238c1c988ed11d2228403988f503ae23cc152c5810b960c4c1c982d10cba1834594889f112e226c3e98a97101e1e145c089eb0236135426b8c990cc61e0441e86db1bee08c46c98021189e18fc22883fd0eed075e4718711093a296c206865d1702216c42a87d311321e145ef872280e71cfc716407191760b4403288f111c60e4c0eb802f11e601c479282a5113e301c3f685aa805f1b4424e88c700e614cc01745ab8b560f1a463c2a91769075e16881d680e30b4447688e91142238c1c984591e4a046c44f87ed0fa601c2460cdbf11c522f63098a230c7a1a7c5d48b1c91770b44032850b11e122be080810910d502d605a856f114f1574217488387262474127847912c5093e358824e88af115c6ac4045808a010c2fb410d82c20d740868037144d21be168806490971ad45068a511aea2e2a420c00b002a3422202ca51141a19841228ef480632c1c01884048ccb0fec31f86648e2b0ddc1ba88fe81570f141e38c5905fa0ba449388a9123e302c05586dd062a1c8460f8d4081570f1c1e280ab0e29196624886588ce70bbc33946638db2198a381c6b50e05169e01f85a68f371ae43cd479989de3aba349c4ef0f31196634986588aa3316c2a84487837e121a037c2d100dd00d6168803480e70b44039483d86762aba3c8c2d10f21202e35d880a833f18340cf46638d62198a417c2d11d991f760228d3c8fb70e8c62f443b88de3cb2202c43b0809119635884648e070e7438145a78142169a3dfc3ef1a7d1eee1b98bfa8f4f030c76c47a38c1a2a62351c3730d451e6e3078c2a8f331acc73a479588ce27123c4c6b112d919e61b986788a3f0dfc28f405786ea015a3c3c04518f110be1b9842e8f0b0b4445e477f85a222ba3bec56319dd1dce37288c08edf0c64195476785fa07260e483ca8d9b0c7419f43c9839a0bf41e4425985e6096235fc34b0d9912ee1178946894f1cfc567406580ca129c25d867d8e7e186c65a45e98c3636ba20dce631701075e368863d163a22145288cf91122228447481d711c5102e368863d163a22145288cf9112223444d1896303af0e4c0cbc46b0d7d0196032811518ba12ec253859f032e23544df88f90a260d2c20d8e4713bd065e1c686dd094e167c31e86f7110a22443ea8a510fda2f641e283c7032e0bf4510831501d203dc1aa81d70a36055c3ca87a280cb019420584b598b62592205c0650c7a1b4458e88851122222c52887ed109233e4205871f078a0f1c330867d05fa06f434080f3103a2814118821f1162389a205c393072a0e5c4588955103a2f04118821f11d6389c3558c8880cb12ec253859f00ca0d2c47c88a111da238c31e839306262c745b886be80cb12ec25385e911aa269c4df88f90a26391c4ef88db129a102c03284b5122d01960328e4d03ce0dcc0a7805d0d4621b225ac0f708d6227c25a8c7a88d7) (ReplayFast.packedGroup 6 0x9842dd8413043200bc5e689170aca11f404d80951df9020e03680730c360f040cb8daf117901ce03980ab0446102c2858711178e01bc041839301ca096446383130ae22e84195822f01c2251c15984c881cb274408b8785141a1f8c1e483c7140a2e8458c81bd01c603bc4d4408380e602ac111840b0de21c445e3806500de257c4ac88b112aa2584279858101ca0a9c0e883c714ca121404140e580e602ac111840b12c22554458895900da142c4af86f10e222f1c032806f070a3cac10180e5120224a46c880951762218a072c395072e13cc4b680e4815701bc039850b0156075c12783930e222f1c1898bcd028627542e089171716087c118822f0aca28344a687e310160f2408a8d010cc1050e18983930da218f43c98143162a221444881bd141a03643f683290676117c50240ab80e6142c0378965015601cc285863d163a22443f689551162256403786ab12020bc41e383c5079206f417482390ead0bc64aa88b112b222cc03782f1094d0b6e2798454856715c4353849f0a3e0b6c38642a58446102c4b083930de2142c036806f119e324c63d88cb0ae20454367894908ee025428f864f09aa102463b41d78e222f1c1c981d713aa096608b84f308b1075e3888bc703ae11cc737424f854a276a055c96112ca22cc4af8959116225540e884f30b021b440eb82f11cb629841c28f2b126e02ac480421992ca093c4b140738e222f1c032806f024e25744e38393022e0964039838314d216042e640738cfa01b603781270e220e041c6821914b61034209806d125e24741c981d11262248c45489271e2e2e0423288550fc6219444c83c91bfe37e4240863f15fd01b610c806f024e0e041c6871114b6104c20680730a16088c1e08419069a04bc20b8dfb0ae201b422b811480db0744036839314d62402036cf170e222f241e082f914ae1f8c3f387e90fd6283452884650f6220ac4d188d112c6349420285ad013e014c67a8b2111ae2d640368633129608541594219871a142c037812707820d3463e8073071a01bc1c084870956088c10c86f107263cac4b182291b7a24a423b82f90c66067a153c0eb08d60cac44f8b0e81cb03ac1ca839703a206fc3f387e90fd61e3c415883f0572039409c42199e2e12ac25d82d100de0be452b87e30fca1f9c3f4823d14a22a5c3d8882b0432135c2798ae71da608a436c8d25054d135e10c899b13a631ec1148d2519a20a9a25dc06f1e4e276446d8ae9045225243198b271b7a045448985711411121e3888bc7125e24b448e84f30b0237d220cc9d916ee25821c6c38d070301cc111806f0b3e144439f8b6d08160e0443789cb0452236c7288dbd0a46168a205c5110ac6369435386e10dc60a766f484c7080630ea105c94b018610bc42b407380e60e34285871100de049c1e0820a8157030c29980b308a101ce037812707820d346708073015508e6714821f0e2501ce0378073047109664ab8258844701bc093871107820a74111840b0a06106430d8c550e021c1445e8bb51bf6127452d80e1080e104c77e83770216004419180d701aa1abc272859d088a18bc2cd81b506d51066205850304460a7403781270e220f0445e834d14b629ec0978705082e37ea205c223053a01bc20584871182106408a837506ee24dc08e8900890f257c4638ba106fe12ea205c9611742281411780eb12920dfc489438d8e220f0443b43838e2222ea1c0c86f12550b963a38c54854b27444cf89b70aa2258212cc711139a25c403242238e220a741e0874700de088c30d82d10032142c65f8c55054a1b440a18259022a3cac44981d70e96135a152c9bf134e23544ed89df13aa0a944b2425985a2050c12c82e503ad02ae49980ab13bd0a7628883810e7e38b414e851107021cfc5b6806f070604541c6837f0816115e1148dbd0ea50e36492890d12950e0e1ba837714a636f438a88db12290a7628883810e7e2db4168806500de0f044e5829d11b6243c4a28cc506ea04521c0c381032e088c2e0822f129a087c11889650726098403785110782202c5e681150f520e0a1c0c6d1032e01bc16885110b3e0f040a18259022a0e04795831508ae340414d83c507920ba43c9838d110a1ef4506888701150e3618a86d105a21e4c44287d514a2188c194425985a2050c17282590719050e3688cf90286225a1c6c38d06e6121c5e68dbd12aa22c42d54487920200bc441438d926e24f42a8802f128d0b961c989591162255435582f112020dcc49b422380de0e344df89a711aa24cc114861305f22c9c6de8115122e0dcc4a686410ce6277c30a865b18b234dc17283970eea1d6c4068223109e21c445b868d0896121a111c2290f6e37041948223062e1d321c6c06f05a20f043688985022a0e041c68315053601cc49388a908ae1e4c68083c50792221417487750faa294419487b90c472c4438f821f0c45261603989271152248c35588fd06e6246c17882588d571b443c988910fda071435583cb1bfe0e5c4b6c2fd0571255e03786d105a201943c9863d110a28344ae83930f0a2c5449fc129140924967288d29190523061c688c0921b08bc59345cd936a2e2c2e68de491af0bac1128b58919f25845e68912912727444e9881911263392463cbcd122122f616888bc918339ac65348bd8e220062205c50914422c9c070840b14a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc20b8ea2841f021410740a3870e1162011c2bd01d61e84198832b15222c9418b802301460664713420185d20bf41d54157862a0b4444288910faa1fb41e5832905fa1dd47138797040207fc4398359092e055a25aca2101de0c5436b82d10fb21f543f18885164e0f1437b82e9134a389c24b820110110e06075854909e62c141c044b3862a1b5c1e387e30fca1f5450b835306aa28845938abd0dee07fc31080cb0a3203bc324406180c23c4a253c0e11c2d0cf628e851b09b5099e1898329043e08c41c78391090e1fa44158b211c4d08765298330838b08740e2891d179a23f20e2c1c5067a099c285844d8c362b42133c08504cd0cf610e84b2838b08740e2833d089a04744a6444d8a9211345e68936867b245c48388a51216129c47f41c58966071408e8936838b071419e44b391fe232c48044a78c8a0bcc6bd8b3d0fca1a6c36a8a17065603bc259421d810a087436f8735094e251449b891b0ae209bc38381150c660e1c2a989471e4228143e58a0d01c22a5c3f184b51032252225acdcb16760fe45a1445783a2115a253c085043a1cd4465895d04de08b64868114843b0874253822c896718ec37b86fd0d361514259422d92ca24dc32582f3045a2cf2259c8030656038c03944a7843a074404288cb128a253418984a7078e11643f2810f022e285c4a38a0509fa127423e812d09ca38ac379838c894f232c4a6821d128224f4456863d090e1f9450b8a05174238343c986fd01de038c251c21f0daa15144ff448787220e3c2368a05174203bc300447d942e281461486fc88af045c22c414186260b443f687650fa60f2c5d0813706820b8410a8140889b35ec75a87e4843b11343368085036e1c4410e895d1e0624dc4b085650a12372c32282f30b8e182c23f8b8f045b08bc586421d8782049c10e831d129108761c9821d127e115a10ec8cd136e267c0e681bd071e2e8410e8ba1045a389a22bc45713c911ee1178ea888cb1cec6da444d810a0f04093844d1256395c497444d8e22021419e895d1e0624dc4b082f31b960f2c30b87e5083a258a19ec71108ca0e4c4ed899f136e23344a4864505a20c4c1798a67079614cc3f187e50fd2283450b882b1742281470686f7043a08b407080e30daa2ed43a889ff13a22184226833d022e1a34344838f068217bc3344465810a232c4a24459878e115e507878488ab08c44b541438a7e14d42598142885f02744fa83090c3d106639a8552882f1bac0b086791b2210bc1db86668817128c2c984e4872b1bd434b89b0807b016c11a803c810b00bc0428ec6856714ac2cc42a58a52166209dc47f0d0902161c982b301da071409d82a51cf602142a183c7172e1f92152c3930782049c15284b50e6a0e521c6c57b0fc10abe15783c685670e3439a82b28793157c4ad42b3871a0acc62d8900856703cc09d8393056614cc1e48e7b172e1f9440c808487930f04093839485670a14159439786260c544a843958a06154c61a43938782049c18e438d896a0f0409382a5063b1cec2888903063a1b1a19ec2f30c8a0f143f187e5141a285c6a78b8a8587286c37b41d78426080c708413b805e3b1c15982c3005e0e140eb813b0e6a1cbc2bd82d101e60cf464f811709e212446d383950c4e0e341c94395805e04ec397857b05a203cc64f811709e21244384837707272cac480438d9a6a0a1219ec1d7067a316c0e2873512c2240438c82b2867b0b0c079849105a213c4017838503ae04ec39a872f0af6327408b83c1024e258473c833d19420e0c1a18936867b369c39a86270e0e16e419e43838ace19445634381907216c2161c2b30782075c1c0802f070a04ec39a872f1b4e03cc62d895f15ee164c4b082c306ee0dd448089370a862e5c3f28d7a8703049c276833d9b422b4418ec61b0699075e0eb84b4861f25dc1c3896085e3147c172c44705c90b0e78382c285cb004c42042c38e12189c65041f983f22bc20ebc02f03ae3b1a159cc5d02290abe58287e4840f065410342a7840627fa0ebcc5d03ae0a9662d8e7312c1075e27481d6840b396418e82050f01075e2cf81150dd60e140178c5b12b225544588f0305a203cc111872f0e5a257c2bd8657092213c46f5853b0a960a9415383ab05860abc401879301e6222c40a8bc103ae2a32157ce0d0c6e2214312869f17810a9e0ca819d19390a966f5854b01e6073417e8b4d07960abc3f2425588e238244d9424f8a5a29f211cc54b0c9a1bf2102c691040a0d02111c73b15e908662c5847a8427152c72042038daa17d20ebc30f1039065e67c86d1137d050e3df85e681cb1b8c00940ab84aa084a04dc6ed1a6502660c5818700fa01e45664083818624da039c75111d60874194406f867a0cfc126824b173d01b62798a46805f01cc037812700da140c0418711005e17a452d8413081a026404d8393103228143f180e101d628445768b811229026e037812700da01cc041802f0bd21c4452d840d0826276478882a4813301bc093806d00e6140c041802f0bd21c4452d840d08261bc424e804904462564458895512c625840e888db170224dc42d87ed013237fc08a86e5015611ac4808095013502ae4aa88b112b20e141cb8c150e2e026e255890112521142017c07300da00bc38883c10c360b92017c06d0c3601cc0418503093a0124268806f024e) (ReplayFast.packedGroup 6 0x111c00a800b00260fc41fa84c689af102417244bb8d6608f452888c2896b167c388850b040912ce1948b0d0d3e2d72123c65f048e17e2135c2fb04d5128e36e8d38892f1cfc39a8204890f03ac767447d8c9e14e2231c3130fa61edc5cd83411dae09a2230c50b0a223a7222bc2d10b96183c7588ca880db20ec036412d825a2412102c877132103c62a086b50da216042488259022e208443e83a50746073c413881f0eea1f4c5008d4901e20812217c1c7186d10666a68952882f0bec1738a748817030c47043ab86620ca4070869f15410a962df81a905490e7e2c084de83370e841aa819b0e410e4e17e82e918150dae1b58dc91cf10e361b88e528717156c50f41bb8a7a0f141e381bb1c210e261b988b505163be21c0c1cb07950dae2c68d52811b030c046810910bd00661688a030dbe00621a9c5710e350cf60768ece861f00bc4e7808511f50abe07980eb130e15c4482427b8a1e3682138c39f06a60b1438f426d81c2085419842678f3619ec59f42238e1e1c2c3718bce8433222c19788490d3e26c2107c439088a1952100c6e50e1507fe26d84d902361e1a0b5c5090ac627f435384c682af30c438441418e3a1c8c15e8df682630424096c10110bd0236080808c825300bc3a0893a816b1b94371816a813f30240a5404d845209b201ec04d038a00f4042892b013e0dd408a83150e221cd43188bcb11f9027e39a86df1e121c24385864f0ab6339a026c03d038a013438887350c62049c20c83c1013e0c741cb8115016a2f2c6518123120102d6463895e813f1cd436f8375163e1c2c3278eff179a09ca026c0850dbe1cd4138804986fe147c4f98708807b008c49988a91246249c01e83c1024e24741a68465125e0744024892d140a03bc07180b480931194497891d1152248c493812f0c1618f423e82670cc5008e0e2829b0046012408a83970726027c4aa88b112b225944b08d9b12be074419584b301d603bc07183890716013204fc387025a1b5c04f8a05037a07340e880ef01c604a44cf89b7119a27443c284b50f9628341a98a170fc60ca47068b19132904b64ed845713a9048e08b80a2813f0e1c22c8041022e26cc4cd84b2809301241a780230e220e4c65188cf013e03ac07780e3122e241c452890b1222240405ac63d0626045c22c84870fca285c1948e0d0f26128c37e409f940a22c44ac890112ca257c2a4863d07020abc53385830401012601e850b009102361b983230169016e2ae8ede809300f40e280c30726012430d805b046a01ec030405b8186023425083f507e6016a046c0c30996132423088a707e60fc402dc047011a2aa2024c10901c204045028862804700f438885530e76008c08a83970092074424e84fd065603840778bb50a66016c4b2838708b2043c096838d09c9016e16886d7157a22144488a0d19ee1fb444383c71a020f2c19483870712256417e860080931adc4b0899f136e233418786d7096628840708129176a1e142998b2e8047049c01e85530e7613f424e81c5013e328c4678049004625945e6891680931bac24e84fd00922ed42658a7308c2101c2bc85930816149c4848a3d1472016c20983b916be1672011c12701c21a0c2098023055e15245028900804704c42a48b050fca0f2c502895511622564011863d024504c648388a51216240448a863d0c1a099a02dc6eb00b61ba204fc49d09fa012406184510ade229c78583f107e6347a02dc6af06d617f41458674809b055c3c9403d841e038404289cd1256265c46289af038a049c4ae804d138e2ccc08b8e6101de038c189890f007a045436b83871e421f2c3e887d7104a2e841a9835503fe016c0de8131067a1d3a02dc387096500f6388808501860dcc01e81b703a22724542805b0d460edc1dc887b000a08d4217403d86e6030c3758085139a271c08b8997118a1c44093809f0e762a1422c8a69070a0e3c6c8887b046a01ec09e803d150e05741b0818b03060a4429981a90e6619d430b8141108622442db85b11c1a1214240857c807b01ec11a83091342289c01e829108c6194a091c8910df9027e04289c7022e027c22c405b8dd6016c397409f86e6030c37583851dca364443d807b00b6027c6248414813f149476f405b81861bac1b98d9110f608d403d813d1cf216441118a86809b02144ae820f139a24ac4cb88c5135e07141688313009a04541c384b3036e074409489c9067e13fc3e58533176d0136042812701c23984487804d00b607444e4405b810a049c070895d1cc2243c18980ef05a2265c4d780c3009a272410c8123070a0edc1dc881908b220bc54387e3021e08fc04f8309141a3cc40378ba110f6272c10a805b0c2e09ea091c37301861bac6c8887b046a01ec09e812307561af43608da3150e165c0ae873306c20d940c582910d5a14cc33a84eb0bfe3a9c17088328247292c09181a503050eae06186eb06e6364443d823500f604f42058223150e165c0ae84e50d5a0d92111c07b046a088a10cc085024e0384730890f009a272407180ef09a2265c46289af0e220eac40c8459105e1f943f58113025a285c41f8ba11c1a07f43a68751106238fc36a821913fd0eae1b980c30dd60e147728d910b26165c43d823500f604f454382238612268401e8a2708c62252026c37301861bac6c3858f044601344de83b70772)) (q (ReplayFast.packedGroup 6 0x2140178021139506fe19e805113b2272c28481bf0ef50cf602889d91cda258c4988dcd11ed0aa65d5832e84eb03e44ef405180a21542138c6dd04e101ce514822f0c823062028c051156a23da028c07304ea272c0288741055101464c6807300a214cc4dd89a311a200bc26c852313c21f9439a8a1713be1bf442586430c6e1be436a88028553277c0f080f884eb14a40394239890a0bec3464203911e21341ca409f8ec62e8a039c073013e277c101834701f1080e093898d09b2075e130834c813f027c03981bf92c60d1c6df893082930dec768409f80a2263404289cb0ae2245401784f91b7901ce028807313be027c0a489cb0ada156c60d84610d8d052604f8915190a0cf44b1409f80e6277c02885710abe15cc4e5851b18360214079898d06fa1c243278dc7129501ce73989cb0a161b2c30d80f880a3027c4ef80f9013e277c03988f700a239cc0f089ca81f318f429f4051813e277c03988f705520b444dd89a311a2263426c80850a460be44a187e5142e212c7068e3f0d3201444b1409f81f2272c285809e81f301cc07c88f6813f01cc47b809f139603e6042898d09be14aa04fc2a90b3e12ac5da8409099e26b426489430d5a027c4f087350291027e03988f7005e263426f89791a9a258a039c2a90b3e0b4403989cb176a143c26789ad09921ab424f809f000203e44ef852502932b2c3838ead0c4e135a07cc07313960aa428784cf07f205241a580f8829301cc4e582a90a1e133c1fc8a630c3603e63458930813f0aa41a480731396143c53184cf14662ed4210809e80e703e44ef807305a2167c29282a90292245426f8979030b0c545b8414996ae0df428d870a81f3258c189854100e60aa46c58a05122a03e40f28185037e301c76d888513a61f543e58329069207942828149021e1ffc4bc836f030e10f40c641bf8692234c4f0873d037e28a44a541bf83ca0de45eb8ad707c106162a082a9142e08e460385610dfa06344f089790c8a080a039c1850b3e0b444dd89a311a22634000802f12c609d44ef854106ce362c48a8a0501f206fc3e68ba103ae01cc3f28a17144a2f92039c2a905a226ec4d188d108da366458c845f07961d5c1c381b700e615544bc41d785f211920dfc7e7111636640eb81be84eb258c168859f00020a7c13a837f0af3362c48a45618a822af20c2c561030a23da2b0c2a909ea13cc4a141858b3e0b440c286330c8218f44a589df0a4a2d8456380008aab252c10183730319152e1688ad1153600020c2c4ed0b3e0b442a580010aaa277c0c2853e8aab1cd45678551926236fc4b1454b89da0aa42cf83490a9614fc55689de8a970d2430d80691b1e053c16b809f03de001c554453f92623c5c11b44f98452119221fc37f14890bc61bf82f10c9e291221ec151045e08a4193894b126201ec03e843d09f20e1421f89788a7708d409e45398eae14e453a438185f20e0211cc9bb134623441be837906ce277c4a58073047114e622a8cd68a6b380c0a086868a5731744bc430b87ca0f841858aa48a5302144c687411ce6277a292c7410e6a0002291cee909b114763a08b7e85530aa44b144df8dca0dc43a0870a89bb0a6c1a7837509be168a122c3450549082e1a386ca8407252c1b988d300f601e403e820b15f216520dfce0d0426080c71a4051822e074427981bf177a1f8c0298051141a08f44f4824509b9101636a85370de903161d18404805b00b4062424588221e1c3fb82451ca906e608981b90265146e37186e118350cf62cf89d3197a27b419e45198a862b6a036c81500d90dae1b58c1a89ff2784017898c86ab0d5451a86f689f3058c10544eb80f61dda274c3730712062226fc7410e7e0a7c00044d9805e00f44f044c79262252c5f4896288cb2784498861b157600f447b443984420e0e194831d8626254a153c0e30edd09961b382a6847318ec11c8203100502962968b78803f045c079831305a2204440d8a0d0eca3c841a0832d026a04cc10382c704ca007c05287688583152470f42a587ca0f7c0f78aa48133058c0c5809900f6242214fc6df15f509c61388027073a1ffc2278b110e3e03240fe8c4c85132e744994237845212ca0e4ce0d0a7a153c53a8e110391059e2038403184104966df88de8043141c501856302ce13e420484c9099e1ab4250840309ae008439b89fd0e160e0c313872b0e5a164409284390a0e158c267840709921284144800f0e6e141c2b184cf09921ab456f8ad1063a0a7c2108147046e3874517429f96fa0c72144c8011196218a10eccc30079008650180210e7e27f2010c5070ac6059c26784070992128441a8a0308061ab426b861d07f2123c319864f043a26444a781fb13562364168802113262782010c22f05e63aec2f28845109e28443e1829f145224346e383190042000c3de82890cbe0b0473e421d929e280c3a1870b05a20dc4117897d062a2db44f085cb191a3aea0b3c73f0a0e280c0b3821d01c2158c4fe82a5088e193c222cdc7129d0a962b1850715962b7424484c71bf60a9221cc50708ca0f541e685610e5a189c223421d81c21cdc4fe850707062b4430d821c87071cdc2b183830c9e111a0efc47d1275059e39f85630a0e127c6f484450872280c4fe870b0caa0dd431884d90b1a155443c85310216077c0b344d992fa372c6618a9c888f) (ReplayFast.packedGroup 6 0x15e2b886f1011a11dc04c847c806706d41de40318dca0814504856d0ab631ac43f803100ae0ac4019807f0122023c05b83230642217a05bc3bd06c500c6102801705a200044c884b51412156c2b68c6b11ce241407580311736254a018c87f0dca08541148b07124202dc440807f0062001c26586ad01a1081e1038e86817b0db41494021873a0082008c0110012042a00bc017017908de31e8613046d07761148c1282d30c24180809c803308541e14017803225dc18a852713160d1c00b89131c262dc44e440198032005c489896102d22f3447a41698a4e262c254836d060e09140ee859503de0f4c145836109520a2c293898b06da0c4c00b8913060e362c50283291392038410a813d154e22040038169166e14bc266410d872a1a0a00cc527131612a41b6801712260c1c1a383dd0aa225846c589c9140a038407588f50a1e018a00bc4a90a4e262c183816d06f200644bb8017068e0f9408683dc802f12a406183790b160e240b081790a76005a00cc4a90a4e262c1bc801904f20d1c2c942798b56149c4c584a906f20064183834707ca162c16c82788b770d1c1f24019803217043ea88850b7627ea2e0c0190b7627ec4428a0d14a22884593831505a212a4293829b133e23343b6827112c116ee31e80188b57085459341918dae2d041aa82c303220e4a293c5ab11ea0d2c30d8a9f11e913a6506878480c707bc03144d585a61b22254c4a912c10eb628a84fe84b70d145e9410d80320ec44ee86d1122615440f483af075a0e141b780c300f2043429984d503061eec1ae89f70a4e005c5138c110c6621d411a800b125e096c31486f509f2211c44244d5821a244c06180190aa2258437884d517c213a451684670ca513a618980e1042a0cb2086c9130aa201e406181e906de06342748f0109aa04322dcc85b0f6e120a2d6c30d147a10ba2d5c02f13ba1676130803c89f706d41f0441d89f6104a1e4c77d0539070e09c813503862e7a0e2c377148903962a8836480eb0dc4122406580aa01d43b8876a80330b444ed80e51392006461880650d6d006607289c913b60b440e283c100ca021400c89dd11ea10741e48913159e1d5449743c992920dfc28f829f07921c2220ec8cb12c10a9628a851a838b03944ed89c913162dbc47a81c512c237345b4892e838b27244c58b6f11ea03cc15240e593b607140178e8f005e262c20e877d01ca252426f822c81cb0dec1118b8916c21c2c00b865101c91076017898b0dc205244a4850b08ca25846b8892f0c362a221a0c34708bd093e20e8852838b276c35b81c5022a277418a850b15a2186c511892e838b2774137859d038a0ec41b8824e838b27742ce894904de244c1a088f51316191c0e2459d86ea2c7c14f864f0ef912a646589488683277413d834b01790a964c5834712c22e7449740a784920c4c16883411802067459f82df057a029c254429386160a940ee857881570c8414980aa885f004414680c301a109d62c0842e800b001413a430b800a0c2a122c005048913a600284e88133001404c4389800a0e220b3c00502cd041e0028106854b00141524451800a1142059c005016516560028694812700140494593800a2eba2c5c0051169059600281648afb00144844579800a2ce21f8c00507e10fde00283f6888300142204561800a2aaa221c00508850fd600283f4886f001421b4555800a1e0a2a8c00515490276002809c8a7f103c2e9408392a2020c480452b8b0a33ec2d844e389f6138a292c0eb1b55111e002808510f6111c436812707ea0fc401788350a4a15c408585298a16132a273c4fd09cd111e042887b0a160014294808510f6049c1fa843707e2110422183f30996111c070810b0a66159400b81d1160a1e34099886309ce045c42e4529800a021443d812707ea10dc1f8844108860fcc27684cb088e042c2b2801709e61a0c42e4525800a10dc22084430a4a217c042887b0a16111a292c0050e6a2b1c14f843708860dec32a44e7983a139a06fc69b0d422e52010c0df0041148e75b80208a372db401044ff9c8e0082066c0cd00410836106802088f311e401044f998a2008226cc5ed1e2d135e3f88020898f32440104465997e008222fcdd7004110f66ae80208843315c0104413958a008212bc25700410e56209802086d719c4010433d8cd60082186c5d700410b5e30c802085a7185401042978bda0b4a13ec5ed0ce9097e2f6825e8477182401041bf8c0e0082025c6030041011e3028020801f1754010400d8bda0b5a002c00f000a00340df88ab0476217c14b88a30c360d2c459804b008e09f410a8ba0852f003c002800d005e00f441a423b837e22ac30d804b008e0d1c13f830704fa003c002823a837f36fc45940f988221fec12840b1839e02c2028c0ef1b25008602889d9037e263407c8743052e2f4401042978042014428989d884eb0d141b882a507c20c3455241bf84ea03e64ef80f9004206fc567424f8dd61cb4397833d052e0d8c1b08323049d0cf60088321049e0d9213ac2750536008402889d90a261dec1a584c684eb00bc4f0805113b21cdc4a582750c9e19441b5427580a2276401789e10e6e1b7c4fe89cb158e258c2b58578804323dc02889d9004224c426c8e6d13190086130802104e906fe02889d90e8a1cec27f402191ee01444ec81bf131a))) (q (q (ReplayFast.packedGroup 6 0xe7e3a0849687131b1c1aac34912a5042e0b6810a86a70e54271434584b2030412a42b3863a1c2c15981a909f50c760fc81eb09f61662011c02302621c2a138c6b504e10c26695853480df1ae403741ff8d7607fa101c63d04050c0636b835483371b740cd40c58d6a031217bc0430f49091e308824685e31acc1cf40078de2001a031c34500c50b3635a84a28047015c01142998b3e1d1a0fbc59f03ed0a4e2cf857684f3167c2ba426f8b3e1232136c59f0b3509762cf8414802f171400b42598b86005a12ac5bf002d09162e3801683e307c400b41f583ea005a0edc1db002d08162ac801683f3155c00b41f383e6005a0f6c48b002d07ae2de801683cf164400b41d18b1a005a0e2c58f002d06962b48016832f159c00b418b8912005a0b7c565002d05ae0f3801682cb07ac00b415f8ad6005a098c563002d0376289801681a31cdc00b40cd8e8a005a05fc501002d02de0f68016816b1cfc00b40a58e76005a04cc743002d015e283801680471a9c37086e3079100261ca804680032564000809911da008c493800908ca37344d7400180ae000405240a38a22005a04cc0090132028c4df82d3000d026604c80a5937e028e0118237124d02661a48983005e270c00487350549008e00482d7004626fc003834b013223b2003ce8d14f21b1439f8006813309841a38983005e00f44e1402384c21bc404c834b068e23b44c1802f0046270a04cc00905a20264476845f00ae005c05289af09ea028a052c2d71571028e02b80170de202142a089831a5e1cf441b89c314a2065a04cc00905ae0b4404c86c88013002423a847108de0b442e5863d0c1a214204cc47308e211bc276850f0a0a144c4d789b3002e15042488d6880af1cec3a280991385004611b803c801326fc23a84710012025449380110002015a008c9bf00120254493801109da11d423882d10e7e256412486c30c1617e442d82290f6e118c24183491305026601789828013004427689bf11da026439f86c30e7e11d423882d10c16186c49385cb08ae08a400486330c82214c4a08a97163e179c4b783f9062a05ac19680f3135d026600889bf08ea11c400b800109e626cc2a9892700af115c11486330c82250458f8b2712dd00464df8011135e015c493809511da316c4ac40958c36145435f854a80af0b44239805704aa208c40784750f36256202bc47500ae260c4ac82290b721e6a02bc74116ce25646e688ec802326fc23a847108de0b4400880170e7e158c02b89c31b962b1c30586330b96214202bc5630a1211cc017898309be25bc4ac87030492249c1a3877a8023004441b8a11137e167c00082d10a161b0c3058056802326fc2cf800108e611bc2d78d070a66004418a8115050a137c48581cb1305015e2e58008802311cc23785af1a0e167c00085330022242c0b7832a802311cc23a846f05a20a144b7890d128218c41a986dd0c6618346b640018e821cd4000400988e211d42f9400180220b44000830f00ae001c378874708c9001e02b801105a20004187846500220b4400080070011016e24e80dd08250026017809511f5001e008802f13c6015c1688001061e23ec00b85710132280c05280070012028c74b837f087e193c03d80b309d6016c0c58b3502be041c0fc8091017e0a62059c43f0a3e2c22052c02f061e278c2b888fb014a378c22340a593c615c450180a50a162a52052c9e30ae223ec0518e97179e10fa051cd7b0fca2a5c11786410a160eaa04cc02f13c603845018109020220d404c86ad093e0bc42224099805e0744066811512ce048c05189d7021e1072046c0c30166114202bc011005e0b44000830f00ae005c47d81d1135623644e18747011a0bf4174896706260a9c5d0805108aa087c3ab8b9f07221162046ca030de2074425588d907961f943f48a9710563aec1538e97011a18cc21f8095923203ac5028966811b18342e5868d0bc23a14240802b043e310202bc011005e0b44000830f00ae23ea03fcf070e16193c64d4057805e142c3618a9d045236f448c80330c6209bc116894e806708dc4f140118022263c11b8011131e18f44c886d10e8e0b44000820511ce00c423289531242005c4c888b91306197430685531312160412c85fb1ada0e8c12e4031863a28a2008c0110dca045448682d100020044372811500621b8c49d837f00fd004600b899105a200041028011022a0c54018803309fa2f9c5764033811a239a018c905198a239a008c017040a264400886ad06460c8442f8033120a142c0528de9127631ac3278030806715c425a845080231bc41688001002e08144c88099002215c41bb84b500ae114449d809508722482008c0b5013208144c882d10002005c48280a51276077c1ba855b096a10246f4801102160594298836506d20b5401940b5840a00c449d81c5120a02961688001023a239a018c20506ea10fc0184099802e26441688001040a239c247849d1312026448280eb038e160447384f305a2327408b89528133005c4c88205093e1284378857104de0bc409484b50872248404a813117de217a047c40710bd01fe1688001040a24ec02b81150ae2005c4c888e703be10fc3538d1b096a01f4264826d02022d4c3d982cd00fe02640c48b4f014a023a04cc01713220bdc0d2808f89ca023620c898880ff02d404e80bf0311) (ReplayFast.packedGroup 6 0x340c2468cd5039e20ac44c85dd06110cce30d89a711aa142c2e0812f0d9627544b280cd09e60b6c08b8581074a0e8c42c84bb04960ccc3c588370162014423e45b98c7a16e22e1cad504bd16f61a38edb1b1e23ca220c03d11bd108e21b844104f1005e06e814d002e108c36545838b063a621d3c58114a2284432e85cb165212ec66f85590a8e067436e84330fbe0e9a011c371004516de2a086f489071ad41d28471090639522dac61b1b9d0db61b680928b1f0cdc029822b07910956368888b10d2226437a86850e3a14cc12a447b8c6619041dfcb1f0125093658c824d0fc503062a483be807310b4549842b018200e21dfc1cb14cd0e863fc844483630f841f283bf03620b3c04e402b8c7a1b5c1e082610b96183423d8793110a22345088a51105600ac32e86b10e3e33cc02283a1015d00ae36b8ea90b961e4c442834705a20c5410f887311b218f430687931116212434085cb0bc222145088ea90056166c2c7457b819a15ea23dc6d708f516ae32e80ae8b4328a4049459f86f6024a2cdc5cb07f6125a2ccc0570d8d09ce385814904e5164e47d86f10e8201fa2bfc36d06f625ea28bc5170b6d15662bf8dec8a2f145c2da41d38382074c22f45478596151a0edc1db0ab1129e04a8920860b160438140218dba0082002c3050009115e2d0868480470264011424d942228344f5824d071e2a0220ac391067d0ae65ce84a7116d09c63f6846b0ece2c641c882b884cb09c4593421384263834132431f833a1052013c6d30daa115a00ec01d004e09a214ac31f052902be34380af0d0915ee05b83e48acb1a1c34282bd015f02bc24543fd8c7a0ff217bc2a705ee0c5c4b94319865225d471183170632159478a44a18af6133a004c2d70011082622a8456825313244d684cf094208241b140938b261664049891b0b3e253449b81290b36384c4a281130b55024e49b80930e7a253c2cf894d0b7a25142df85c18a1613522dfc24919b2284c74145bd8252167c4a6809f0b350ff66e08613152e26c42f58d1318821a7c028411389ea16fa049c59f129a166c094893d115a0ff449d8093068e246c49b82d10b82251c2108a530c1a092466c863d013e1d74422894505ce0bec50885bd044e044a2e0c59f129a24dc2cd812909e6045c2de89450b7f007c5d245bd87fa24ec0498937068e246c2cf894d08ca092466c8ee104d516e6368867f0bf5024e0498e211289024e2cf894d0c7a024c48d859b013e04a2049c3fd1276167c4a6859b0252186c365850b0a0625144a384910b7223fc04989390dae03cc27045b98b3e2534700859a8b5f0924135459f8252049c2cf45ab9b1e251a2cdc59b0b26033405186c68b37164c2ccc93706260d1c511891a8b2724ec1fec1290b36166448d412991c224dc09483fc875b156c59841298c360d2c1d68e8d129e04a456743ad929a0eb42e5834b0b26298c4a2863d0c1a150437e888b111a21244158ae51d090eb61a583ac8b4f124427785810879164e06e86cb014a03342c9459f8b32246c470859b169224ea2cdc02f0b3a253a2cccdbf126d1656051851a8b27253c017893a86af3754622427589e609d201cc039029d0d461a8869b06ad164602e8a588b1f384c4e7458d8a420972127c2d10cba093c73e43f589420fd20f8c1f10b1707b400b457b8942101c1fa4009861a095c004410f847e043c1354499834e027208cc4990232136a2bbc0ad03aa16c2205c8e511ba102c4574305860a1652056c0ad0b6106fe11f83371bba06fa056c0ad0b5d15d63b680dd0d95159e32585668a7f1af43608006844f089c0778b9a8227045c089844507921fe429f41f5819a07d2274c10f09d115ae1ee83e30d5a1b04265456981460b4c06686c2840703cc6578ab6813f13d42a080f3045218f4101809f156d01fe2b589e300fe0df41bd89190c8e253a03fc9e3140615ac384863300fe253c2b489cf18ea259a2b4c56b08ca259c1778e4e80ff278c2b5807f0ad2273a2b5c935153a373a2b4c22916de207447d407f940601fc384422b845631a22b3c22f096509ae1688bb880a7014c1354565805600a41984563820603f441a447f82621c1a22dc42d08b610aa12ac57b08fe09522acc1650139155e2a883628aa707e40cb88888a97065c383453b95fe295464941558c36028c365415382a605542724531834e14c229cc1f90e1514d618982d115060b7a298c2d5013907d61b6830b07be07d42a842098412041a1a9c49d06a514be20087f508ad149e32787308a27015c05a86c28a23015c36145098e82065c61e85078692064606e86c6800300040c841c38002070a053c001014d1406000853881e3000407842658002099200fc001003d0e4e000839289f7000467444178002105a0a0c0010281072600081c8837700040dd41438002050a272c00113fd01be000806e88d7000423542b980020ae2271c0010bc512d600085a6895300043df44a3800234ea24fc0010d51075600081d4892f000432c448d8002177a245c0010f8912260008df889070004734447d8002389a23bc0011afd11d60008d20873300041cc44738002309a238c0011a2d11be00087f288670004219446380021d6a22fc0010ee9022e000808a88af0004401444580021d5a20cc001187d10560008778879300045cf43bd800220f21d5c0010ed1)) (q (ReplayFast.packedGroup 6 0x2644378807e8077073c4e78967062626ac46c82f303861db401d80f1140a0ca4073805d0fca285c706853d0a9e082202ec8d91356259c02e8271112102363f3888b00bb2c642a781c9072206ea01dc1cf139e0bcc02b805d12fa159c01d405d839e273c0b7816d03861db402b808d00ba3b8c264405d839e273c17986d703861db44b383131356236424e83f513ae07ec061805d0fae28141948d4515f9030e1c38313171628140918a0d01de07340de87e3163211f2046c967070e0bcc36b816f02da015c18988d91bd212744eb863d0f2600044fc8884807705bc0618373011a11441fa810900f613ac26781db00760b3a0e1c1cf139e015c0e142f380ae1adc0e1c1c30d8507d6263844681ab0de4078405d81e223ec4b387e50f9601740fa839103261e1202ec16b078203744b383cb078e0be4179838501aa24d44be834b01860dcc2b185c7029e0694102805d0aae20d20fac9670fca2c6443388d9072610ec31e868c839f3b1c47d8967039e278c04a8dbf1269073e76388fb046e2ad449a41c392ce0c4c5b94155868e05520dcc34703e902a60dc82c9038602a41d54139839e02a409c45d79b3211122eac16f01e10a3e11f828e8553153407b82a8816f02dc078441d8a120f8a164c2c90d0e0aec15e877e826f0eac09b42d9893a107212fc2d904bd01ce54b80728ba708a430980851dd20c643f240f192020c4c0788a2311f9174654b8a17065a22dc50c86f481e303c41a5834711ba24142ce802f12310a1e5d0836708aa1112078c0f1120a00bc48c859d156623720c8c0a5032107d618381f481e303c4066815481e3186c2e982870b8224044878d8f1a962acc48c80f111b90a1e2e9863d0c360a1c6a589190da219742e88d6105c2225c44d8a97101e3a147248e828ba7186c53c89168ba31b4431e85fa8b870d2428a84d487fb08a41fe4319952e0c622c8c1491dfd105605186c281e32444452890701e1046e08d8414803b183c00e458784a623e2089c92d11be044c499427f8b8609fa223c015088d01b60368d5089430ffc2cd44478026002c223886a85ab128426442cf85aa0b3c156443d8a1206d400b41498dc2052210dc5870879024e10d809285371644049420f8536083a2bfc57f012509ce13980928a4f149c04944bf897e024a0fac1f5012502f605e80928b5b16b4049442f885e024a059c0b3012510fe21f809282d305a404944d789ae024a0a4c1490125137626e809289d713ac049430b8616024a147c28f0125088e1118092827b04f404940498092024a04dc09b0125173650480928a3f147c04940c38186024a286c50d0125171e3d380928b8b305404945b5978a024a2d0c87f012515e65c480928aaf260404945119332024a284c5790125141e608809289a32f7404944cd96c2024a03cc079012501de03b809285470a8c04943038606024a148c29101250aae1558092898f193c04944998536195203dc07b01250a36146809286ff0dfc0494307860e024a03ec07d012511de3288092856b0ad4049437586ea024a11ac235012508ce119809286f30de4049437386e6024a234c2dd04f90a3e2ec828e87170334283437b89be0452002c9d7005e26243a0800485170a2c04940758a8616042e24005800a01d2182c21f0462312a164c2c905961dfa156c2ad0125053636c8804811b023404940d5870e2bca053c14d01aa053a046c16f01190076124879b0452216c3e987b7173a0074053417582ea024c47186e511ca1b7c47d839d1b521b3c35282530c8210b42da88df0c260bbc3398cc905a611dc32b804b11e608fc1824175987a19441c588df060e2d8461e865106f61b9437082530dfe05d42348c11143a024404b82d503ee0f8a1c5c2530dbe23ec61e86510dca239437086a511c611dc4798e9f113a226c5b08825101e0e2c3c488f105a61a4c20684c688ef1b7c47d86e511ca238c216839b084110b639a874111f600bc473441385de36ca1a2c641181d094e05a842d11ce00bc47d8a0308ee024c05182530e0e193c328872703a21cbc3958259068a0b7424c4253882623940af813104a62372209c477012610b4473802f11f602d41ba8b1f053e193c209448d869a166223bc0b501461654361861b11be35c4471442d814602d421688e308ee137c387870b11ca30f418d86510b4111de05a88e302be04c4209850911ba0524049845b86263984671442d955a0dec04980b511c60d1c46f8d710b29104e0fc81970e4d100e2818e0111e50f5645088e90c7a1bf4448827111c5091e308865d090a12042c0858508ee17446378d81048d0cd608388bf099a1a9c2ab43338dc2189c38442b1819a1442115c17511b9086e1ea83d7056107be00a800b00260fca087c8f3010a271a023c503072a0b4c209810f008d014e30981171336014c115821a81ff184c08b899b049203fc3d68053045607bc10dc3c9043609a40958b9c83df03fc3d6824905ce383a07fc249141a09ac5068c01066a288a031c6b91cc900e6268800d019a1cf44f1861b00c6273407f851500d200e4216845b04dd03fe24688f880c71344031833311f1018e285861b174e01a4201842d04de07bc76580ff00c5171652e87988973172c6758cde891b269c46a8965061303cc2c084910d6613d416d811710fa0c4c00f83a5193a208c51f832d0972) (ReplayFast.packedGroup 6 0x6761358d5705e1066e229844b14bd05be2af80f082d71574078416986260994510413d939a24cc47c8c7512c90006189838713f6000423588908233271c08b895c820b04c42a940df81e613c406f832a807300e44b240a782d208d4156406380c61eb2044c235027900e67278932805708dc48e4017805e2482002c03909560024017802b073e0a9404481150056001405a80dd001224340538105069207cc5b3859f063a06c400b4105805e0412053c009005600140448115121a02d406e802f014e041636380b38696017a053c0b501ba0d240f98b670b3e0acc12c40898056001405a80090d6200e4017808901660a1405340b38072057c053c0f101ee371a044c0b509ba0efc0fc81df010f0d2405e40058012197430685cb0d6200ac01c84ab005e017436c86dd0db604541cf847b016613742998105045208c410f800510a6284442a8a01152e219444c86810bc22bfc34383fb090a11bc3e382ff010e022427281410b4a056a002c009005e00e4255802b00ba1b7408a86d90db60e7c23d86b101661374299810504521a6432e80a70232001449641198d62183432e86390b960114082821f046216042778aa307f613940ad8811047a04641d341058cba18342e586b11d0a067c422884d10922844528883f10d201145c08639057e2bfc627848509021614244846f032a1fdc2d884ef081d02ce32e860d0d623aec12785890f46211402182e305ea120411e8a1114a22e0431c87dd08de313c24487f7033a103c277872480bb19742e586b1095600bc1cf805d112e226c44c8a01152e203c75d80b3092213bc3cc880901e20c541bf81150b4611ec2998e85064e12da059c4ab073e029c4af879b012a24b2053c50516ce2d941c4834b0f36248202ec02f09560e7c32e8d6100ba22e45b388c880bb1974358871f070a1c742ac8d61005e12ac1cf805d0c6a18fc23d8641022a0e7467980a7045202cc4228a111b022e02059c5850cba18342e586b10bce0fa46c08417189e3742053c95306922d9c2da892c80bb1974358871d0b0a1c7c6b080a719520172053c60d0b961ac44228849142221a45c0854715fe103c24283a080bb197430685cb1d763a1434085e10462087c02e88650ac901c615e868680bb18342e586b114222e042cd840f10e638643fb402b8072002401782d100560174368863d0b6e2214445888d14222944424882b00e2172c306865d1d7633640228cdf18f62bfc34385850a8e121424540718a2a0b4c0158a8f00e20a6428d405d8012017428a861b005e2a3c4c7405d801200bc4c7834900ba2a7a00ec65d00390176004893311aa049c169865d003a2592015c009005e037402e80b301ba002408280a7019a1b2c05e811502d600ac16b416b819a02f408a8315001218f44fd88850faa0b44528819b19e6223441580dd0d9607cc01c816b01e20de42bd83e1036210f20b5c60b0c7a00bc154822905a622a42d540a7801202cc082802f12a6002406e8039005e0c4c6df89210c3601a40b58215046608d4197856101ee048c053416b81ba0f0c17085f109fd0416017834b069208dc49040b3801200bc11780b306920e0a059c009016600e411780dd005e041421c892100d2254c189832f01c203dc0a7812382d603c2082c22f1826033416986ca80bb01744c740b3801200bc1c5898e807714ac2bb4039816600e4004803b005e030e6df83550b8100ee004802f024e00e40618953016600ec28e89648187172c189865d1b62010400e40b3807200ec004802f024e23144e6898715360b4c32e801d12b900e601d8039139a025449540ab860e167c1f24039807600240178039094e263a01cc3490a1e2ab41a4803b1266285423c8349007600e41af403b8a2a0024017803b130e0024368863d188a2214445888d14222944424882b046e00bc16888b9124211e432e85cb0c1a337c63d8ebb0a8e01fe0d080ae807700ec02ec0cd17a100ee02e807f08ca00ec004407f80ba00240178bd1130d017637880090532017403f802f12ba098446283490da218f46228885111622345088a51109220ac27f865d0c1a172c66f8ebb13d61614057407f80121bc414c805d125607741a484d480bb1bc414c83490012170401dc65d0d621b4431e85cb0c1a00ec2f088451092294444588690e3a115c37a403b8c1a172c31e865d0d621b441fc83e900761bd47408885111a223c73b804314222944415883f0b7214ac2f9871d18f615643428a77081e16a43fc8b90807714cc2a484cf0067041407840098066182c01d89e31bb200244e784a511f60c3c739899101461db410540099bb200ec019860b12ce0c4c709850b06960d1c36188fb13220a645e680f102de18345d8805d1026002202ec3f508a100266ec80330c16259c4d588d903f60c3412b80090a46275c061897d1ae602ac33b403b806600ec02e80950c2624d202ec60b000e01744c886f1061e142c059405d8692164a01dc8cb12cd00ce0e789cf0a1600ec0e789cf12ce0c4c25288fb00660f0402e8261069a1b1c14c8be900fe319a059c9e311f602cc4b3405d92ce073c4e784a511f601744f18313145202ce502807f940603840758409016603c202ec03b00660f043788299153a1b0a019c1cf139e264401981e1126900ce252805d18c600ca02ec99111f61b1c1a389350066)))) (q (q (q (ReplayFast.packedGroup 6 0x263a061c48f159102d6422805104e61782045c60d004a263c02f856712a6098431e85cb11721b44045807f8cba22144468a1114a220ac4f58cdf00fe31ea045c025163a263a023c12d099100c60e1828d0466058c1b44025852607ec28581710116011c14981fb006208bc4a98025016a26240c8849d018604d41ba896883231a9c372813512d1009602380250c362482061c047052607ec0b88953016a262424e8135018625a209ac65d059a227c44d87d3101e106c3ff40c3816a26241be829303f61274023808b006208bc1aa85cd176a37a40ef81010afa058c42f8a3d04220da205ac047052607ec0b8808b004a24844a9809b11ce00c4117860d0cba22e46a6858105b613cc08b838312d20e941d184bb06aa21942e68633015d022e14981fb008e009449080b517e1011e14981fb05a6144c0b8829303f6030c490809b11ce254c02389691a9a06cc4c440478322030c490895306260a4c0fd809b11ce05c445c86e5008e1e2c41b884500a2075c4c481170b020b6c279848701620e941d1835501161c3410087ab0c6614fc3c383ab033a04d412880e10b9e07f455041d78186248414981fb013605c40d9c4fd0365011e16980c31242254c14981fb0136239c0b88a0d037e262424e810d008e003c63541bf94a208f416881170b0213cc0df84db0cae392a0dfc23d141a045c2c082db037e09aa086c50b02190646061892112a60c4c14981fb01360644473410d893a04345da40c381860b4c0eb800681870a4c06181fa8367127416c8353021a06cc204826c82e305c44908c63052607ec012846483470d54385419197960ec20b8c29303f6318c5f840b38526142c0fd4031806202cc14981fb004a248404d88e712a605c4631829303f60094490809b11ce06444c484f30b02045c6a684bb12d21e2c42286e506f23a141aa8bba83230c4c24e832d01c2064426441719b7a0daa059c0251c5a248204dc34b0439009614981fb0452172c30688b903460e4c3cf8a97048626c475d85e708f61b941ba86330c7e0fe429f80b503b60e841d68c610a6602cc47380eb1b82071c1968311062e026c6208151004a05c2059c29303f602cc10e41a38c1a0e9c654884910d221145288a11052607ec1aa822905a225fc45c83b107420ecc0d181df0a7e02d463184090cba2bfc0708247065a1a6c38e43b387620a4c0fd8355121a19cc4b48c6304010ec61b5834d121a25a21d0c22905260e840fd43a7852607ec1aa82290c6619041b583a18e1a1c3c353853f17f90e4e3e583930cae19746318a03064e0e1460089528727214c3cd895287132f34473438389e6160408b84bb0f16121a1bec37d0166239c5e6895286ff06cc136437d85262ae40fd4379812a254c24388e686ef195c193437382c2026a1b7c39f0a350a4e02f836f0526025425688e686df254c0028c5b11cd0a4e4c78ab51ce6239a0fbc00908d20cba0cec4f312a6045c0ce40a981d602a20b6c16d03ed060e0b6829281e3060c0784189831203c20c3c18701e10dae1bf80f082cb0594078415f82be03c20d2c1a501e1081610280f083b30764078407980f203c20bec17d01e105fe0bf80f080f701ec0784103820603c2084c10901e105de0bb80f08303060407841e983d203c20f1c1e301e107960f280f086ab15c4078434d86ee03c21a2c36f01e10cf61be80f081fb03f40784101820203c203ec07d01e10cee2b780f0867315cc078416382c603c20bdc17b01e105760ae80f082f305e4078416182c203c2136c71104d900263958008865f1cbc00443278e5a00220f3c1e7001102960528008863b0cf4004430f8cde0022186c3b700110c2e1dc8008860b0ed400442ff8766002217ac59700110bce1b5800885e30ec400442cf8e720022162c73d00110afe373800885671bac00442af8452174214fc69d092d0a6604f83fc848f1ac412342858d6212e20dfc339037d066e2a2819a850308bc18241299b3e04a213dc33b0d9901d6277807484ef0c842d6401f89e2007a08dc6bb023509ce1f4852e84d3184c1a242658c26104a12fc59f04e5095e27a8518849f30cc0fd4233864210ba0f8c0dd03e108861b6830a8323004415740058322001210ec27b0009082e2cf88ee8093012474842099c6200120fdc049130d07d665085270a9506461a5819083e70b14626403d9632175a008c02f001200440f9803d0442021402481f50ae21cd41428c7083eb00bc004803d002207cc32380f0802307d40178011001107d601788d5001200f42e986b70782049c0178009007a0984042848d009107460e8800883e7021402481270dbe073e0178009039e156c0f9811506ea0a7a0f9c1f3005e087400441f3839e238c50280e10a1610220e7c1cf088e11dc2b681f30e0d073e0fa81cf022a03c4263802f0012331439a870711c636fc2208461089907d61ba81db088e131c1df81f3805e077639a800883b715b425f41cf887e147c0fa41cd80121cd438440d181a200220e4c0f501ce13920e2c041008609ac45841c386e603c2024c049031f232c4ae4049809223c40c78237156a24aa0c7c9cd012a063a0dec28104ee097c16b4049805e002446281270b3a110411482370ba6273435b86df009236f407841bb85a21b5c18a8cf6836300fc021826883430714004418d831a03c20cfc36d06c5) (ReplayFast.packedGroup 6 0x6c1a180048037017c002896512ba247430982ef0c9608bc3948e2501f22c3469887c10542028400d806480bf0c4c5148005800a000405b80d50baa1a3c02b8259048a079c28481ed03390016000805f01aa02dc48e80050485017e02f8001016e0354002811518ba047a042c23718ba24aa02fc00101aa02dc02f8c0d000a31c202fc2010001001634782b303ad0006000805f014a2fc2000c02100be037400281fb010a161c31e80bf014a228447481a111c600046c5811501a60232002c00500bd03760528005021e07ec04288e3114223a42c3863d00020454159818880ef070c03b81810139034e0b2858a811b068415980d304160cba02fc11701a2045c490805f014a004446f80dd042607ec2cc86c3123a182c0468933140604c423f84c708ee339c0e8813f0811023645489230c7a023407c8271043e2244502854f1c1a14f40e44213822e017c108c0f7140a24720aac4c719cd048e44882711239045e0108613022e08dc6df82f9045225940528a0308fe18cc07c87e710d231640aa8686822f07ec3aa805f80be045c490801111bd040e081809c822f017c01081170022094a08bc021002208dc47c40d19196247202fc05f01a218b408b822c81a3017c091893314060344108412380be048c1148b270426070c08a421384520cc46df8b270652038408a8311030201dc04e8079031a057c4b2421182be0dac38541f1856600c202fc02100be07ec0f8802a80bf0374052812300bd07c60528127046e18f449188a90002247c1598189125a0684069832f03e2082e16e830b013906265d08231043e18f4189836708aa084c4428891111a28343f6882b02362c6422282fd07960f147608155870a0dda0a7c2c516dd0516066815481b70b141f040bb85e20d141b1402d838601e401680f10176053c0a2850501b505de1ac8ad90e9d058e04e828b06c205ec0bc8177055a04a6285812882070acc2e2828b03020d84191817b02f205dc45f8107055900b603c818d01e2058c0b082790a0e00b410540fd83ca03541ee850902ba0d8414682a301e2062408180fd0845082e146842284030b1406a81e506920f940efc3e1060a1422013c15d004d017e2ea805f048a107c36141d785e20cbc1f181e70a11045e0af80d11406045a09fc13f04b100c6190803083670bc4193401f81e6007a0cec0b307c50666178832e803f007c6a8404b82be012a0c8c33b00fa063203bc2b3061601da0c0c2b3061a060203bc1c302ba0d92016c07708ce117401682b483030a2c1b141719d360c8c0b0836482cf26e41ee40e5841601e403d85510b8a21b4191816101c905660b0886c825b0c4c4b24117869a1c2a07cc8491c45034e0d08008816b002c0f7801500260fdc11d40b3860a0bfc04e408f888e3182045c2d906fe0d4a02dc33d06721c3a025c33d0e1d009626f8024808f01e40c4402783120a8c1b04021852607ec01080b30096132c24e8989091e011c2998027004a263c31e82370dfa24844428479141a08f447389531e420c4c5e6811706521754135821f13de0b1c07c4047852607ec01080b30096133a010c29303f600840b380b3008e2a54025c0e10935011e012898f052607ec013802102ce05ac11b892112a611e41c44021804214cc01380b3004a263c14981fb08ca0b4c2038237124211e44738953021a262408b804b1116311418e876d0a461524023404b86261f345148329196e09ac10a86ad051e0fd2010c025131e18f41fc808b004e003c14981fb00b625a402586d70d5e1bec4428021063a0b4c20383f51986148c490405b80b600944c783f90116009c059829303f6101c11b892108f2239c4a98bcd062632dc51486ad00620fd2023c3f5008d016e14981fb004e003c1fc808b09821abc02583210646023a025c025131e18f4013800f12d21b5c37d8885141a008418e8311004e02cc14981fb065208a4490847905ae148c473895300960c9411f805b185e09aa010c025131e1b5c01380208117009c0078025131e02cc14981fb0d4e1b3c37682bf12d20c543c98885196e14cc010c08112420b5c010895280cf05ac54a405f806617542674027804a263c059829303f618342e5863d00be2ad430d88e712a6159c04586c30eda009c445888d109220ac5e68e8b0bc208541fc80b508921204033868d001a0b8424e8dfb099605ac0bf818118c2143431582b4816b00944c7863d0b961834013888b10921784745821f0526017c4a98313156a239c02888b9054e3102013c08b00be186c14980b30d861db44a98025131e2ad4473863d0b961834168897f117227ec202812d0d321b4c0b8865f016a283411e8a110322009c2fb824b01a63a2c2f0823104e5034e21984350f3a0c4c5038bcd00a2139408880d30f0a06640ac4191804a263c059805f0c36022c3618e430ed902d6012898f025a1b4c14981fb00be186c31e89fb12d2022c05986c30eda10144a983130c1a2ad42b388e70b96211443280b5179a3a2c2f084490902070c10a83f90d1a0b84033800d093a37ec265816b02fe168415641718da60c4c31e85cb0c1a05c44328c25016905c631e85cb0c1a0b44506823d142227ac2f9840d004e1124240868510ce2a5c2f083f900cf10ac212806704dd009e369869905a2009c21987f90fbe103c2798f210b060ea2096c0250f26)) (q (ReplayFast.packedGroup 6 0x2222046c0090402000a01ec003058a002404682c501aa00f4499408d94060354026803d860e0d1c0394033856606ca004c001007a0024019808d0c26190411787290582047447c4033807a090c0018a03059e0dc406f81b2801300f4019800300120234162823704c2119409e408d8066030201ec033007a025c06080dd11bd00f601e822f0066000c04b8933058a026c0468c708183170c001409b8002000c162834911be39cc232892a812f00cc00182c5068100f601e800900060b3c0198341023a237a004c0330006280c1678001067a019c06f820f00120c9c182842104b901661a38002807b000c01986f1007a0162047c31b073201ba039c3df07ca07a40594033800600cc1628ebb109221a44868115056606cc32b8264806708bc03986410c1a00cc2598932806701cc00182c50066237c1178a03011e049406f408f836631c2039c22f0066000c0008073011e3aec424888b058236f447c408f858a0d1c116808d85660bc41a281b3065e0f841ef81a90aa901ce5a4800280b32c0c4994033829e000a00dc2c5159d000e001802080232c0413f4003800608bc0198ba10022238a001c0210036000c02c8011012a238a030cb35117e0b9202cc02100b2006c5018061039e362c0fd406180b2006c0018d8b013607ea02cc01b00b201cc1b58a0300c101ce001801b06d600040398a0303ba0d2c0fb870b16ca163404b81b504fa0c9a039c36b098e019e50181cc80b3006c1b58a0300b201860ee8f070e121c2c263816f011d016600d8003007b0d2c002401b80420044001801b156a23e200dc0210006000400d860d006601840fd803d0a920f5201ec8e300c22284474863d00b2238c28588a111d20b4431e834f09ae102c03382d50a660cec37e8447110a2244007831d141a1fb427c846d007a2e84502823f052a1152030c8a111d2238c31e87c911220d9c3f6846d00c1016608a8059174101865d084550079006e00080030042006c2a483d50c7a030417080190965006e01080010c7a12cc10f8231042a000c00d84ab006623a445080c9022a102c0f888e30a1601cc44887ed08da00f422a80c710d601ec0304073914223a431e84050dfa390c70684e50a66031c267840710d500ce55a8002803718f40fd87c9111a20ac590888b10921a0444887ed09660d9c55a88a108aa00f4471400786260b240ea819503260cfa001c0331242004401980d10066248400080071406077402681cb11be01cc0fd891d011a0dd408a8387105e116449188a904e2210c189850f0d86182c26187e3141a1f541958b2701c2039c07a821f08121d2400188290f56032c38385330ada339c30e801b049a0a041a8815313ce13dc08d84d3077a12142d9401b84a20c7400d82b707760022065c47702a902360ed87091aca0552039ca0303ba0844026c36b0e121e543854033804200cc02680010eb2032a026c0210066000411282eb0c26190407c87e710d21f0462183cb04d2099415081c109020b2c25a804d00e61eba019c007006607ec010808d0002032e11481cb0c260be41c08a0b0fca00fc18c408d94060dac1aa81dd0e1500ce3aa800703ba0dac50187090e1605bc6df8526800f001c0088020800f001c0108001126622a4491863d0066152409186fc8067001c068808d000e237c49980330041032625980598462087c16883150dae27ec44288910faa1fb46a0846d065603ec06780cb094500ce31e8001123a016448f81c30065016616888a912461b5c1c38b41174227ec16182e905fa08c410f88850382074c50681ab04f6032450240338a1e00cc033863d03e2016435683230996101c416405983e20acc019811700ee064403c8ce7031a0a441b984430a660d8c02c86fd070a051c2748884822f078c03b408d800207ec0108007126618f448e808d0a821bf41898885112228343f6877f08da2c646cc8ba104c60d9c0fe81aa811b248c45489330c7a24743e4838f072222443f6846d050d001e11b85da800b0b5c00340018002023400280a31559043e0238cdd0319037e0878708811b001450180010d1e037c046832e821f3c1c08b408d83a2047c00280010d1e280c06f808d04a60c9c0878001000a04961b8833d022a03ac777410f87821c2c0cb810f02ae189c5c6411f800a00043478a0301be167c385832f0d1e079c0f5841c822f189c24c410f86660e34783849881bf000400282f1045a0f341788a030d1e14e40a480d39e0e2e32002c005028a000205fc0b701aa0f8a00dc2bf063a0c9a002c01b000a02fc06980dd979a2472069ca6b017f0004104812511c5006e000868f0036273404685871afa1052046c38b0001006e00d8005011a02fc323891c817f001400d808d0c9608bc000895d0552017c05dc4d9014b170c46f408d979a0232050c42112590236325822f00020f046df892b11be0aa41a4860b0ae9006e002801b139a259400280f70511006e00d891d12ba017e11486130c7a0aa200dc0010d1e0c4c6df8923115224ac31e854d01ee006c46f80df144224b408a81a10566066200dc0f70a9a0b4434783c10692021c2ba81150c161b5c58d8a8b043e08c4442888b14222054424866505a60a7c2184005800a08bc00d80010562182c02f891d12ca192c51182ef01f20c441cb87c105660a0c05d406585e60c9a00dc05f12ba) (ReplayFast.packedGroup 6 0xa6c5498215001a000401780210692186c0348001005e008401183070536004412d8a9315aa0a5c1f981210296035c58d81150afe0d82019c02100460c1c06a81e50a2201a430d801080571ad42388bd88047000401780210066008c368802a8047008c01c802300660004017802108ca1d045f48964807319cc0004023806600040178021007205144998023045900e6000802f004200cc02a8076806700e4032803317d22572019c0330eb201960198001005e00840328145125608bc07b8b9b12390196000802f00420154169806500b229e44b24065800200bc01080550b86116c019405580021ac430685cb0cba08bc75d87a3035a2114242848105c628445288045170218e42ac8065081e2c346b04033800200cc368802f00420154015c22f1d5217041a38ba100550156019803980021b441178ea9005e00842e18ba10662257407988e280670004017802100660154000802f004205142b4893305de190401c40558146033405b833d02be012c122870b03161b8424c403380660004017802100aa19cc23287410c5901560198001005e008410482d100ee1e8c32e85cb0c1a06b475d848509020b841718845047a28445288045170218e42ac848900ca103c2c08d6102821a6436e83a50b06045402c84f3068a015400440778b8211941a387411265015621688f88067063c0478001006608bc168864109ea03cc02a8cc107d20fec196869b0d3e26c4422884f109a212452887650ec621a41038c6d19763354701826480ab00cc000808f00aa03cc117802f0042016403b8092811f000401780210c26183404780cf1399023e000802f00661834309822f004203cc0478093923a0324096832c811f00cc02ac0f3045e2e6a019c001005e0084019803d011e029404988a111d223e4478839f06de108427688e300aa23ca049c001005e0084019803d011e170a02ac0010b020bbc117831304c62e740748093146e085c3a687f70ed6104402a86930ebe0bb2049c491000216043d687af0f6a08f40628a97107e07fc0a180ac811f000401780210ce6037403b403d8c2602ea019c001005e008413080dd006601dc01e8261000200bc01080dd0066170c03bc22f05a2000401780210c821e8c32e85cb1d0a06b42428481108a0b84171823d142229445c080450c7215642448065081e16046b081410d321b742c1811509de0d14024800880cb1fdc3fe846f08c61b642c28cde8067000401780210c1a00cc01ec0c911f100ce306801b800200bc2e1802080130f941ef81e90aa1000e045835302d614b40c34001803600f40048003000200cc07581c70a9218f437e88910f4205cc0a88a210656045418882b305e20db41b24059868e2472019c0090006016400d8033007a00240018001013e184c31e8cc30166045415982c500e6037c0ec81e907ae0274073806512ba231405040738c7a184c114886510ce283405e81c50a8a0a62019c009000600cc02cc0d500b2036c0ec8509058a0f7a02cc0d5060a142416280728067002400180d50036049c01e86f1000218f4059808f022a07c402c81d903d20f6c1eb809d00ee039c145832306c200cc0bc830f01260ab43298215086e080c11a892a80b300240f882b30006035401e86f10002016448e82c507c60cbc019850906060bd40d7817102260d84416892b05460424078408f807a0c54000863d13f60ca410f82a700a2223c41f888d105622140dd87d5141a1b5c001800905a20f040e2874d011e06dc0ec81e907b6027415b8347010a2474691845f090a2e1405781f302ed023e01e80010c7a27ec44281bb054e0c541948a0d038a115402886d70006002405980d500b2021448e82c507c60b84232860d011e12145c740b381aa0e1417880b307a204541cb8079060205445f380f0817b285c54b8b4a8037006c11b803c814308a41248e4f01a21dfc18f826a8037028400180bd003623c446f82c517e1006e05e800300360824495401b8036000a05ec00301ba00f400080bd11be0b1430d84030d9502f600480030182045416280bc818303dc01e80010a92002400186d7062a18f43e48b1b110a222c10f8a110376212407a88a90182172c30687910942178207ac30701ee006458d40e785e203540ec81e90205037e17880d507c60b84343865700650286004800301ba0b1406a80a100e60c1c46f40dd86920d1c46f40a180e607940ef4067826604441e487510272121428b84fa807b00f40338003041223e405082c512ca1194031c3130c2608a42e58249173a03442d7812b01fe0b7c24e84fd00c503462e587cb0f9e2a5c3b0880f04ce26c2050c2c517e224ca033c00900060b3c501859f0292097c0ed8d650016004c033810b059e280c0a4859f1aca076c00a801300160fc41fa852880cf0824001403d800600f40a789cd0006019c76a8932813737344b2406791f235f41628dce807b026c0048003007a0004050800304523984004859f14060b3c000806708ee1c2c0c18521065e0bc4063cb1b0229028606380a1019f032449540a18a860b3c064891d11be007c05040c9868e0012063c2cf0b3e2d245018067098e032c385852103ed026e00182cf16dd02360b78888807b002400182c5007a02344e689650402360a046ca030012000c046809781aa05243848f070e1605bc29387271b9a))) (q (q (ReplayFast.packedGroup 6 0x764e6820911f1006e30980230626045400082d101aa0f0400280170da218f43ed85c311e2170420584650a160f6c01882af0a6620e444b803a800b005c255801b000a08a40008613003e150c07b801d09ea33040e38bf507d20ffc03687cb0f1a20e444b8c6d0a4a350c01b8021004900de1688cf308320d9c2714021800212ac01780210e82005c00e84f5003600143098cc107f6007c0e382290a8603dc5fa88391b1a0fa43c68c6d197614946a18e0304ae225c43382d1022a11ec34382e71b3a2e7424f401d803e03dc00b84ab0036001411480c7000212ac0178021003a1d04011801f01ee005c00d8005010e2e74471401f802e12ac00d80050452007c09380f3004a2c6c000802f00421d0401181150dca025a012c0170956006c04d8004803f00940008023005e008400e801f0dba1d0400b88e300ba0a92012c023000212ac0178021003a007c1a787410292035400b801b000a0e6c01282a502e90096385816f01a5007e3a0814901aa04542d180870455007600b84ab00360014000802f004223544b288f9003a170a00dc0170036027c00d8229002e150400086d100be007c309863d010216dc05e83f9110a222c433884919b226c416985c90b4e23cc281820d072a195c09d8424803f0004255802f004207941a4801b004608a400b85410de22c9c08a80fd0aa200b4070804a803712ac00680178046000400b802f0042006c066801f139a093c0a48104803f006c00b8001005e008411b81451255006e000802f00420e2c0008017005e0084011802501aa02dc00d80cd00ce01a401b8533003e08a4023881d11c5011e0008017005e006c01080cd0046009406a80b700ce01a401b8533003e08140d2831304520b4400086d10c7a020402585bf0dea0fec1ff80f301d212c4257888511421c9c439842105a6003c254821b11e5007e01180010da2247431e88df1152007c37a892d0842172c26c807e806f02dc11080d500e20f3c2a88079008e043c0c6835d006e0ab2038c0b7004e02fa034c0230002005c0178021004a035405b80cd00ce006c08a83971446021446f404b80021b4431e82190de9009e06a80270a11006e0118001005e008401280d5003603344b2815f00961c2c37185268037161c0118001005e00840798025016e03540668067173a006c4994067860e16ea012c001005e00840118067004a362c0dc805f12390096000802f0042008c0338069019a259401286e5029207e40fa40698b0e019c03480ed173901a6000802f0042008c03481b91266032c0fc802480d300040178021004606e43b9893280cf061408a403d80fa00f2032c00109ca1d340a68cd105f611c200bc001002e015202dc6ed00cd005e1048017046e008c02d80cd0b0e005c031859480b725942cf813112ca033402bc4cd1aca149a027c6ed0465005e000805b002e082402b4031935a00c4027405780b6008c03289330c7a000436888df00ae03342ca891d05a22e142e5865d06262f3412a85d51092030c40440678d4e1bbc14e40658b3e02640988d6501961c3a02dc001028a01560178020809f0634267818700f605841f8404d831a064401ece4501c900ce080810910d90046080810910c50036000800d000a1b440088923115224ac46f863d0b6e13d407982d1110a224444682031a8e13845288765105608c410f85dd07f6124c24a8207027213940d5814d057a3342008c005001a00040178021002225740008023001a00bc0108005002223c41a383070c3600cc01e8d8f0232271c026827505b616040df80ef01aa0e141d283a30f1620dc1ee80b1036e04da026c023000204644e3827505b606fc06a83850f16059a01ec4ed09fd00ce0008023118a18f4368802f0b96183400c401185a218f400086d10b7a16dc27a80f3110a2244445888d0406351c2708a510eca212441585dd07d20fec24984951976081c09c8e030a0201c438f4005801a000401780210046001449188a9126624ac46f87410036071c03a892d190a108400880588037052402686e30196016c6734005800200340178021068e006c00288f9139a269c46a8033068e00144b2401b800200bc006801b139a23e401089650002269c46a834700670c241af401b800200bc010834700461d042da80ab0292069c00d824f006600e619c808c803700040178021068e008c3a085b50156069c00d803382da0d1c0118741015602e404883070c3609fa00dc34700461d0405581b70b6a0e142cf860d0b960004183800903d204542988c93113e225c3b28a970a1a05f403e84cd04461c2c15581bd187a013c27a8bac802303b40e3860d09ea0c4c5cd8263043e150c0088c97097a335423a84a110b628443b287d310ca02a2008c60d0b96204440d8817102a28443b2882b107627ac033400d800200bc0108127001a1b440088923115224ac31e85410b6e2214445888d111e00f42e18a51102a2124415883f15fe197473b8c7b19be3a2c34385a902b611545c84011800200bc01085c3001a18f4000802f00461b442e5860d002223144ae801980fe2c72008c63d0042008c18380010da216dc445884900323a2a006c001005e0084011800d126624ac3a080110b850036019800d003500ce04a89cc802301740438ebe801b14540348001005e00840118307069200cc07b861b0786) (ReplayFast.packedGroup 5 0x1c01b800f0002000c02c85c1182600461ab85f104620aec17b4003801e0b441e080030b96183400881c51aee0112008c0010c1a18f42e586d100460062001c007004600dc00780010c7a000c08a89fb110a28343ea8a51038a05a2001c02301aa000c0ec81e90a1215440b14003800e049c011800302120404008801b021a24b426b885c8037008c06a801700020b6c1c2802707ba0f8c1a386c1105a016c13b401181c2008c06a833b02d613140bf8b9b042a0b4c36186c907b20d1c156829119cd000e31e8007002e0004368802301aa00c429986f5110a0b4c0df800303c224b2001c02301aa005c0018000801f001c01b801112ca018c11486130002005c4b2800f0dba0e746a689d509fa127401a8845182e05ac045400f92ca008c06a8115007a109c00781d903d214242a8809d05160ab41b0817b0251003e011803d01aa005c000804d032203c40b584291c8a05740b0800f0522013c28482ad020e006c1c2835b05b636b44ea401b8ad6067a008c007006e001c00b80010da2008c06a8cc3022a00b445880830022006c4af84f30b0200e4299803103b207a4284809d0aa20a2c1b0817902c20cd415640398c2618f4114801700021b44002804b01021bd407180ef0336222c62088491a2500b600b80010c7a184c03982390da22e74070801b005a010401f80430a6900b66e08227002e00b42a280010da20c4c3ed82d105321f2c3d7847309060cdc02940318046142c018402d8c2618f4114802d017a1ebc0d84037800a005c00088c512ba273400686b50c7a184c1898073047200b429b85450532089c5ce8dc10f961ebc44b806508e6120c120812b05bd00b600086d106261f6c30982290c7a1ad402586f5017a038c077888b0f961ebc42484730906344c2c74007805a001c1e08037007223e4471801700021b4445085cb00460c4c2df863d0c1a01fc37a89fb0a66102c5da88f30b020a142478dda8073001c1048037800a25744e68017000216fc0064007800e00b601180d5005200b42168175034500b610480288057184c15c40298de200140118049049e052401c4007800e005c006802581ba1702003c005000e007e46282091141001e002801d04522c9c00385c300021b44011800511e223cc205801b89fa12745da84cb0a660fe404040078046001400e8017004200041148b27022a0c4c36882d101aa0f042c0801b09da007c478840b08ca184c31e85c1055e0f6c3e5883910ce225c01882390a6600ac003804b01021fbc2d9802909021002010c95d0412238a00dc005003a005c0008229164e160400d401f8412079400b8023069203f42a8806b0059)) (q (ReplayFast.packedGroup 4 0x760008055004611dc2b684cc8037183400080170b9601540178003000a008c00d801d003e1b44403863d00fd009600080170706000a00cc00100aa000c0028019004229ac002800100aa00840018017123a016416b80c9025e259413a895e80372f340014019800636fc5e68001004a0152001c00100aa00140118003132e082400380d506aa1d042668d65044615e40a48477001f004c1f3400792aa0c4c16888e90002005c002899707de0fa41f683eb134e0364368863d108a22143c086f50bc2207c299860d13de04344cd40038006008c06a802906aa001c004c74100ad001e0008003000e008c014800906aa03541cd800f0c6611dc26380270c2621145ce802b116e038435383f900c1003e01184cc800f000c014802301aa003c003801b0a4d001e00380030052002400c800f0c6600b4000839d062a005c649853b113e12143e9805100dd00b600180290de201da013ca0d14a2113c166823f0cae02d400dc7411ac90066378860d00ed003e001802300520d54266400986aa0dea001c007002e000401b800f000625944998077001204546a689d509fa127409a4009868e008c18380d5007a00242688033003207640f483d3013a0a2c044815906c10066011830701aa13441a3803107ba03c421483af02c20d7405384428007) (q (ReplayFast.packedGroup 2 0x54005800e800f000c002899700020154104800680070014001895d002e36fc0064003800201540028019002600840048965046e000a004c00100aa008c3a0859f0b220022001c003000200446de4013803236fc00080550412008c00d87410b3e35940a4801d002a1c9c00581ef002600941fa84e710b9) (ReplayFast.packedGroup 0 0x4011800500aa000c4cb80070e82167c00e8d650292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h50 h56 h58 h64 h90 h91 h100 h122 h123 h124 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z821 1),(R Z1734 u36 36),(R Z2641 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,(R u56 Z2025 56),(R u56 Z2875 56)⟩,⟨⟨Z473,(R Z3963 u91 91),Z473,Z473⟩,Z1209,(R u124 Z2255 124),Z3188⟩,⟨⟨Z697,Z4066,Z697,Z697⟩,(R Z1548 u90 90),Z2388,Z3407⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z875 26),(R u100 Z1860 100),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1102 u30 30),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z523,Z3984,Z523,Z523⟩,(R u121 Z1279 121),(R u101 Z2304 101),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4090,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1569,Z2437,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,(R u101 Z1898 101),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨(R u71 Z369 71),Z3918,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1141 7),Z2148,(R u124 Z3097 124)⟩,⟨⟨Z585,Z4006,Z585,Z585⟩,(R Z1365 u28 28),Z2341,(R u124 Z3303 124)⟩,⟨⟨Z768,Z4129,Z768,Z768⟩,Z1606,Z2483,Z3530⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3821,(R u100 Z183 100),(R u100 Z183 100)⟩,Z970,(R u101 Z1936 101),(R u56 Z2815 56)⟩,⟨⟨Z440,Z3941,Z440,Z440⟩,Z1182,Z2197,(R u121 Z3136 121)⟩,⟨⟨Z631,(R Z4043 u91 91),Z631,Z631⟩,Z1494,Z2366,Z3335⟩,⟨⟨Z794,Z4161,Z794,Z794⟩,Z1655,(R (R u50 Z2562 50) u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),Z1756,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1049 u5 5),(R u100 Z2048 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z484,Z3967,Z484,Z484⟩,Z1220,(R u124 Z2261 124),(R Z3206 u122 122)⟩,⟨⟨Z702,Z4071,Z702,Z702⟩,Z1555,Z2401,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 (R u26 Z879 26) 50),(R u100 Z1867 100),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z341 7),Z3899,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,Z2112,(R u121 Z2941 121)⟩,⟨⟨Z547,Z3989,Z547,Z547⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2313 101),Z3246⟩,⟨⟨(R u71 Z740 71),Z4100,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1577,Z2444,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z926,Z1905,(R u50 Z2770 50)⟩,⟨⟨(R u1 Z389 1),Z3923,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1148 7),(R Z2166 u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z595,Z4010,Z595,Z595⟩,(R u124 Z1439 124),Z2345,Z3317⟩,⟨⟨Z772,Z4133,Z772,Z772⟩,(R (R Z1631 u28 28) u64 64),Z2488,Z3572⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3828,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z994 u28 28),(R u101 Z1940 101),Z2832⟩,⟨⟨(R u26 Z450 26),Z3946,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u56 Z1191 56),(R Z2221 u123 123),(R u121 Z3143 121)⟩,⟨⟨(R Z647 u69 69),Z4050,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1498,Z2370,Z3351⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),(R (R u50 Z2566 50) u58 58),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z856 65),(R Z1788 u36 36),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,Z1235,(R u124 (R u100 Z2266 100) 124),Z3211⟩,⟨⟨(R u7 Z707 7),Z4078,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1559,Z2418,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u50 (R u26 Z884 26) 50),(R u37 Z1885 37),Z2748⟩,⟨⟨Z360,(R Z3905 u91 91),Z360,Z360⟩,Z1126,Z2132,(R u57 Z3010 57)⟩,⟨⟨Z559,Z3994,Z559,Z559⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2325,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z748 71),Z4115,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1583,(R Z2458 u64 64),Z3510⟩⟩,⟨⟨⟨Z155,Z3784,Z155,Z155⟩,Z940,(R u37 Z1910 37),Z2799⟩,⟨⟨(R u1 Z398 1),Z3929,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1165 71),Z2170,(R u57 Z3106 57)⟩,⟨⟨Z599,(R Z4034 u91 91),Z599,Z599⟩,(R Z1468 u30 30),Z2351,Z3322⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,Z1638,(R u57 Z2499 57),Z3578⟩⟩,⟨⟨⟨Z263,Z3832,Z263,Z263⟩,Z1005,(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨Z455,Z3951,Z455,Z455⟩,Z1196,Z2227,Z3158⟩,⟨⟨Z674,Z4055,Z674,Z674⟩,Z1530,Z2374,Z3373⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),Z2610,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,(R u26 Z866 26),(R u100 Z1848 100),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z509,Z3979,Z509,Z509⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2285 37),Z3230⟩,⟨⟨(R u7 Z719 7),Z4086,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1564,Z2430,Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z914 u90 90) u114 114),(R u101 Z1891 101),(R u50 Z2758 50)⟩,⟨⟨(R u71 Z365 71),Z3909,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1132 7),(R Z2141 u58 58),(R u57 Z3014 57)⟩,⟨⟨(R Z572 u28 28),Z4001,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1359,Z2333,Z3294⟩,⟨⟨Z759,Z4119,Z759,Z759⟩,Z1595,Z2462,Z3519⟩⟩,⟨⟨⟨Z178,Z3791,Z178,Z178⟩,Z956,Z1931,(R u56 Z2807 56)⟩,⟨⟨(R u65 Z421 65),Z3937,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1172 71),Z2191,(R u57 Z3116 57)⟩,⟨⟨(R Z623 u5 5),(R Z4039 u91 91),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1472 u30 30),Z2359,Z3327⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,Z1650,(R u121 Z2532 121),Z3593⟩⟩,⟨⟨⟨Z287,Z3839,Z287,Z287⟩,Z1018,(R u101 (R u71 Z1997 71) 101),(R Z2857 u120 120)⟩,⟨⟨(R u26 Z460 26),Z3958,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u56 Z1200 56),Z2250,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z680,Z4060,Z680,Z680⟩,Z1540,Z2379,Z3386⟩,⟨Z809,Z1712,Z2619,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),(R u100 Z1749 100),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,Z2026,(R u56 Z2878 56)⟩,⟨⟨Z477,Z3964,Z477,Z477⟩,Z1210,(R u124 (R u100 Z2257 100) 124),Z3198⟩,⟨⟨Z699,Z4068,Z699,Z699⟩,(R Z1549 u90 90),Z2389,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,Z876,(R u100 Z1863 100),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z337 7),Z3896,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1105,(R u121 Z2102 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z540 u91 91),Z3985,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z733 71),Z4093,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1571,Z2439,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,(R u101 Z1899 101),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z370 71),Z3920,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),Z2152,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z586,Z4007,Z586,Z586⟩,(R Z1366 u28 28),Z2342,Z3306⟩,⟨⟨Z769,Z4130,Z769,Z769⟩,Z1614,Z2484,Z3534⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,Z971,(R u101 Z1937 101),Z2817⟩,⟨⟨(R u26 Z443 26),(R Z3943 u91 91),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u56 Z1186 56),(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨⟨Z635,(R Z4045 u91 91),Z635,Z635⟩,Z1495,Z2367,Z3337⟩,⟨⟨Z795,Z4167,Z795,Z795⟩,Z1656,(R (R u50 Z2563 50) u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z847 65),(R Z1763 u114 114),Z2647⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1051,(R u100 Z2055 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z487 u90 90),Z3969,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1222,(R u124 (R u100 Z2263 100) 124),(R Z3207 u122 122)⟩,⟨⟨Z703,Z4072,Z703,Z703⟩,Z1556,Z2408,Z3432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 Z880 50),(R u100 Z1868 100),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z342 7),Z3900,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,Z2117,(R u121 Z2942 121)⟩,⟨⟨Z548,Z3990,Z548,Z548⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2316 101),(R Z3258 u123 123)⟩,⟨⟨(R u71 Z742 71),Z4101,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1579,Z2448,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,(R u37 Z1906 37),(R u50 Z2771 50)⟩,⟨⟨(R u1 Z392 1),Z3924,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1149 7),(R Z2167 u122 122),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,(R u124 Z1440 124),Z2346,Z3318⟩,⟨⟨Z774,Z4135,Z774,Z774⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 (R u50 Z2490 50) 57),Z3574⟩⟩,⟨⟨⟨Z188,Z3829,Z188,Z188⟩,(R Z995 u28 28),(R u101 Z1941 101),Z2843⟩,⟨⟨(R u26 Z452 26),Z3947,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1193,(R Z2222 u123 123),(R u121 Z3144 121)⟩,⟨⟨(R Z651 u69 69),Z4051,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2371,Z3352⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),(R (R u50 Z2567 50) u58 58),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,Z859,(R u100 Z1799 100),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨(R u71 Z322 71),Z3880,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1060,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z499,Z3973,Z499,Z499⟩,(R u57 (R u26 Z1239 26) 57),(R u124 Z2268 124),Z3225⟩,⟨⟨(R u7 Z710 7),Z4082,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1560,Z2420,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,Z891,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R u71 Z361 71),(R Z3906 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1127,Z2135,(R u57 Z3011 57)⟩,⟨⟨(R Z569 u28 28),Z3997,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1352,Z2329,(R Z3263 u123 123)⟩,⟨⟨(R u71 Z749 71),Z4116,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1588,(R Z2459 u64 64),Z3512⟩⟩,⟨⟨⟨Z158,Z3786,Z158,Z158⟩,Z943,(R u37 Z1911 37),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z410,Z3930,Z410,Z410⟩,(R u71 Z1167 71),Z2177,(R u57 Z3110 57)⟩,⟨⟨Z605,(R Z4035 u91 91),Z605,Z605⟩,(R Z1469 u30 30),Z2354,Z3323⟩,⟨⟨Z778,Z4142,Z778,Z778⟩,Z1642,(R u57 Z2503 57),Z3579⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3833,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1010,(R u37 (R u7 Z1973 7) 37),(R Z2853 u120 120)⟩,⟨⟨(R u26 Z456 26),Z3952,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u56 Z1197 56),Z2230,Z3166⟩,⟨⟨(R Z675 u30 30),Z4056,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1534,Z2375,Z3382⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),Z2615,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z868 50),(R u100 Z1850 100),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,Z2086,(R u57 Z2925 57)⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z3231⟩,⟨⟨(R u7 Z720 7),Z4087,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1565,Z2432,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z915 u90 90) u114 114),(R u101 Z1892 101),Z2762⟩,⟨⟨(R u71 Z366 71),Z3910,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),(R Z2142 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z575,Z4002,Z575,Z575⟩,(R Z1362 u28 28),Z2335,(R u124 Z3296 124)⟩,⟨⟨Z761,Z4122,Z761,Z761⟩,(R Z1600 u91 91),Z2464,Z3521⟩⟩,⟨⟨⟨Z179,Z3792,Z179,Z179⟩,(R Z964 u91 91),(R u101 Z1932 101),(R u56 Z2808 56)⟩,⟨⟨(R u65 Z424 65),Z3938,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1174 71),Z2193,(R u57 Z3117 57)⟩,⟨⟨(R Z625 u5 5),(R Z4040 u91 91),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1485,Z2361,Z3328⟩,⟨⟨Z788,Z4151,Z788,Z788⟩,Z1651,(R Z2537 u114 114),Z3596⟩⟩,⟨⟨⟨Z290,Z3841,Z290,Z290⟩,Z1019,(R u101 (R u71 Z1999 71) 101),(R u56 Z2863 56)⟩,⟨⟨Z462,Z3959,Z462,Z462⟩,(R u56 Z1201 56),(R u100 Z2251 100),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z682,Z4063,Z682,Z682⟩,Z1541,Z2382,Z3388⟩,⟨Z811,(R u50 Z1729 50),Z2620,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z827 1),(R u100 Z1751 100),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1044 u5 5),(R u56 Z2031 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z479,Z3965,Z479,Z479⟩,Z1213,(R u124 Z2259 124),Z3200⟩,⟨⟨Z700,Z4069,Z700,Z700⟩,Z1553,Z2392,Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 Z877 50),(R u100 Z1865 100),Z2722⟩,⟨⟨(R u7 Z339 7),Z3897,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨(R Z545 u91 91),Z3986,(R Z545 u91 91),(R Z545 u91 91)⟩,(R (R Z1282 u90 90) u91 91),(R u101 Z2310 101),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4094,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1572,Z2440,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z922,(R u101 Z1901 101),(R u56 Z2768 56)⟩,⟨⟨Z386,Z3921,Z386,Z386⟩,(R u7 Z1145 7),Z2156,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z593,Z4008,Z593,Z593⟩,Z1437,Z2343,(R u124 Z3309 124)⟩,⟨⟨Z770,Z4131,Z770,Z770⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2486,Z3545⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3826,(R u100 Z185 100),(R u100 Z185 100)⟩,Z973,(R u101 Z1938 101),Z2821⟩,⟨⟨Z444,Z3944,Z444,Z444⟩,Z1187,(R Z2219 u123 123),(R u121 Z3138 121)⟩,⟨⟨Z644,(R Z4048 u91 91),Z644,Z644⟩,Z1496,Z2368,Z3339⟩,⟨Z796,Z1658,(R u50 Z2564 50),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),Z1765,(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨(R u71 Z319 71),Z3877,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1054,(R Z2061 u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z490 u90 90),Z3970,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1225,(R u100 Z2264 100),(R Z3209 u122 122)⟩,⟨⟨Z704,Z4074,Z704,Z704⟩,Z1557,Z2411,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z881 26),(R u100 Z1869 100),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z343 7),Z3901,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1123,Z2121,(R u121 Z2944 121)⟩,⟨⟨Z550,Z3991,Z550,Z550⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2317 101),(R Z3259 u123 123)⟩,⟨⟨(R u71 Z745 71),Z4102,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1581,Z2453,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,(R u37 Z1907 37),Z2773⟩,⟨⟨(R u1 Z395 1),Z3925,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1158 71),(R Z2168 u122 122),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z597,Z4015,Z597,Z597⟩,(R (R Z1441 u90 90) u91 91),Z2348,Z3319⟩,⟨⟨Z775,Z4138,Z775,Z775⟩,Z1633,(R u57 (R u50 Z2493 50) 57),Z3575⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,(R Z996 u28 28),Z1958,Z2845⟩,⟨⟨Z453,Z3949,Z453,Z453⟩,Z1194,Z2223,(R u121 Z3149 121)⟩,⟨⟨Z652,Z4052,Z652,Z652⟩,Z1528,Z2372,Z3353⟩,⟨Z800,(R u37 (R u1 Z1677 1) 37),Z2594,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,Z1817,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,(R u57 (R u26 Z1242 26) 57),(R u124 (R u100 Z2269 100) 124),Z3226⟩,⟨⟨(R u7 Z713 7),Z4084,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1562,Z2421,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R u101 Z1889 101),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R u71 Z362 71),Z3907,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1128,(R Z2138 u58 58),(R u57 Z3012 57)⟩,⟨⟨(R Z570 u28 28),Z3998,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1353,Z2330,(R u124 Z3291 124)⟩,⟨⟨(R u71 Z751 71),Z4117,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1589,(R Z2460 u64 64),Z3514⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3787,(R Z163 u36 36),(R Z163 u36 36)⟩,Z944,(R u37 Z1912 37),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u65 Z415 65),Z3935,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),Z2179,(R u57 Z3111 57)⟩,⟨⟨Z609,(R Z4036 u91 91),Z609,Z609⟩,(R Z1470 u30 30),Z2356,Z3324⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,Z1644,(R u121 Z2525 121),Z3589⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3835,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1011,(R u37 (R u7 Z1974 7) 37),(R Z2855 u120 120)⟩,⟨⟨(R u26 Z457 26),Z3953,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u56 Z1198 56),Z2236,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4057,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1535,Z2376,Z3384⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),Z2616,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z869 26),(R u100 Z1853 100),Z2700⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3885,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1097 u30 30),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z515,(R Z3982 u91 91),Z515,Z515⟩,(R u57 Z1250 57),(R u37 Z2294 37),(R Z3232 u64 64)⟩,⟨⟨(R u7 Z722 7),Z4088,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1566,Z2434,Z3449⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,(R (R Z916 u90 90) u114 114),(R u101 Z1895 101),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u71 Z367 71),Z3913,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),(R Z2143 u58 58),(R u124 Z3095 124)⟩,⟨⟨Z580,Z4003,Z580,Z580⟩,(R Z1363 u28 28),Z2339,(R u124 Z3297 124)⟩,⟨⟨Z764,Z4123,Z764,Z764⟩,(R Z1604 u91 91),Z2465,Z3524⟩⟩,⟨⟨⟨Z181,Z3801,Z181,Z181⟩,(R Z968 u91 91),(R u101 Z1933 101),(R u56 Z2811 56)⟩,⟨⟨(R u65 Z427 65),Z3939,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1175 71),Z2194,(R u57 Z3118 57)⟩,⟨⟨Z628,(R Z4041 u91 91),Z628,Z628⟩,Z1487,Z2362,Z3331⟩,⟨⟨Z790,Z4152,Z790,Z790⟩,Z1653,(R u50 Z2557 50),Z3610⟩⟩,⟨⟨⟨Z293,Z3854,Z293,Z293⟩,Z1020,(R u101 (R u71 Z2000 71) 101),(R u56 Z2866 56)⟩,⟨⟨Z467,Z3960,Z467,Z467⟩,(R u56 Z1202 56),(R u124 Z2252 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z693,Z4064,Z693,Z693⟩,Z1542,Z2383,Z3390⟩,⟨(R u1 Z814 1),(R u50 Z1731 50),Z2632,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R u100 Z1753 100),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z312 7),Z3874,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1046 u5 5),(R Z2033 u36 36),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z481,Z3966,Z481,Z481⟩,Z1219,(R u100 Z2260 100),(R Z3205 u122 122)⟩,⟨⟨Z701,Z4070,Z701,Z701⟩,Z1554,Z2394,Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z878 26),(R u100 Z1866 100),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z340 7),Z3898,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z546,Z3988,Z546,Z546⟩,(R u26 Z1296 26),(R u101 Z2311 101),Z3245⟩,⟨⟨(R u71 Z739 71),Z4099,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1574,Z2442,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z924,(R u101 (R Z1904 u69 69) 101),(R u56 Z2769 56)⟩,⟨⟨Z387,Z3922,Z387,Z387⟩,(R u7 Z1146 7),(R Z2164 u122 122),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z594,Z4009,Z594,Z594⟩,(R u124 Z1438 124),Z2344,(R Z3314 u120 120)⟩,⟨⟨Z771,Z4132,Z771,Z771⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2487,Z3546⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3827,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z992 u28 28),(R u101 Z1939 101),Z2824⟩,⟨⟨(R u26 Z446 26),Z3945,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u56 Z1189 56),(R Z2220 u123 123),(R u121 Z3142 121)⟩,⟨⟨(R Z646 u69 69),(R Z4049 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1497,Z2369,Z3341⟩,⟨Z797,Z1659,(R (R u50 Z2565 50) u58 58),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z853 65),(R Z1787 u36 36),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z320 71),Z3878,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,Z2064,(R u57 Z2919 57)⟩,⟨⟨Z493,Z3971,Z493,Z493⟩,(R Z1233 u120 120),(R u124 Z2265 124),(R Z3210 u122 122)⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,Z1558,Z2414,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 (R u26 Z882 26) 50),(R u100 Z1870 100),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z344 7),Z3902,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,Z2126,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z557,Z3992,Z557,Z557⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u101 Z2320 101),(R Z3260 u123 123)⟩,⟨⟨(R u71 Z746 71),Z4114,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1582,(R Z2456 u64 64),Z3509⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,Z938,(R u37 Z1908 37),Z2788⟩,⟨⟨(R u1 Z396 1),Z3926,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1163 71),(R Z2169 u122 122),Z3105⟩,⟨⟨Z598,Z4016,Z598,Z598⟩,Z1447,Z2349,Z3321⟩,⟨⟨Z776,Z4139,Z776,Z776⟩,Z1637,(R u57 (R u50 Z2497 50) 57),Z3577⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,Z1001,(R u37 (R u7 Z1962 7) 37),Z2847⟩,⟨⟨(R u26 Z454 26),Z3950,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u56 Z1195 56),Z2224,(R u121 Z3150 121)⟩,⟨⟨Z665,Z4054,Z665,Z665⟩,Z1529,Z2373,Z3372⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),Z2601,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z865,(R u100 Z1847 100),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z503,Z3978,Z503,Z503⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2278 37),Z3227⟩,⟨⟨(R u7 Z714 7),Z4085,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1563,Z2427,Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z912 u90 90) u114 114),(R u101 Z1890 101),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z363 71),Z3908,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1129,(R Z2140 u58 58),(R u57 Z3013 57)⟩,⟨⟨(R Z571 u28 28),(R Z4000 u91 91),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1358,Z2332,Z3293⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,Z1594,(R Z2461 u64 64),Z3515⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3789,(R Z164 u36 36),(R Z164 u36 36)⟩,Z947,(R u37 Z1913 37),Z2806⟩,⟨⟨(R u65 Z418 65),Z3936,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),Z2185,(R u57 Z3112 57)⟩,⟨⟨(R Z621 u5 5),(R Z4037 u91 91),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1471 u30 30),Z2358,Z3325⟩,⟨⟨Z780,Z4146,Z780,Z780⟩,Z1649,(R u121 Z2529 121),Z3591⟩⟩,⟨⟨⟨Z285,Z3837,Z285,Z285⟩,Z1017,(R u101 (R u71 Z1988 71) 101),(R Z2856 u120 120)⟩,⟨⟨(R u26 Z459 26),Z3955,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1199,(R (R Z2247 u36 36) u60 60),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z679,Z4058,Z679,Z679⟩,Z1536,Z2377,Z3385⟩,⟨Z806,(R u101 (R u65 Z1704 65) 101),Z2618,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 (R u26 Z873 26) 50),(R u100 Z1856 100),(R u37 Z2703 37)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,(R Z1098 u30 30),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,(R u57 Z1251 57),Z2299,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4089,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1568,Z2435,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u101 Z1896 101),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R u71 Z368 71),Z3914,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),Z2145,(R u124 Z3096 124)⟩,⟨⟨Z584,Z4004,Z584,Z584⟩,(R Z1364 u28 28),Z2340,(R u124 Z3302 124)⟩,⟨⟨Z765,Z4128,Z765,Z765⟩,(R Z1605 u91 91),Z2482,Z3528⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3803,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z969 u91 91),(R u101 Z1934 101),(R u56 Z2813 56)⟩,⟨⟨Z436,Z3940,Z436,Z436⟩,Z1177,Z2195,(R u121 Z3132 121)⟩,⟨⟨Z629,(R Z4042 u91 91),Z629,Z629⟩,Z1489,Z2365,Z3333⟩,⟨⟨Z791,Z4160,Z791,Z791⟩,Z1654,(R u50 Z2560 50),Z3612⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1021,Z2011,(R u56 Z2869 56)⟩,⟨⟨Z470,Z3961,Z470,Z470⟩,Z1203,(R u100 Z2254 100),Z3187⟩,⟨⟨Z696,Z4065,Z696,Z696⟩,Z1546,Z2385,Z3397⟩,⟨(R u1 Z817 1),(R u50 Z1732 50),Z2639,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
