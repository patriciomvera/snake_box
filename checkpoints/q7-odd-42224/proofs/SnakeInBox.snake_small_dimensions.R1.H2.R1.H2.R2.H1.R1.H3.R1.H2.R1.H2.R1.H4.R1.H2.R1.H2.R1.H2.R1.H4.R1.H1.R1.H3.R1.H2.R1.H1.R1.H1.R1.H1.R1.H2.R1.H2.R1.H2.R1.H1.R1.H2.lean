import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2261709 : Store4 := (node (node (node (node (node (lf 286739) (lf 16040468655) (lf 123710025195735) (lf 3285391)) (node (lf 15944596496403) (lf 1414162721943142426) (lf 1144045712696983758) (lf 15033630744)) (node (lf 121506572230805) (lf 1477220814650114056) (lf 3514795) (lf 12482895930)) (node (lf 3557138469) (lf 52232641372183) (lf 3522871) (lf 16913465468))) (node (node (lf 1122313) (lf 3288670225) (lf 195720318058532) (lf 3391869)) (node (lf 99516339658901) (lf 139100906021021) (lf 8389615723) (lf 126454307012636)) (node (lf 12819095707) (lf 6241787981) (lf 3227927) (lf 16644571200)) (node (lf 127004935774371) (lf 136903762043081) (lf 3342663) (lf 127004935774371))) (node (node (lf 95118293082253) (lf 417811) (lf 7449960491) (lf 11543085063)) (node (lf 117658348609670) (lf 175926222913568) (lf 1720444884832075870) (lf 16644374568)) (node (lf 123708011454623) (lf 778319) (lf 3244321) (lf 16644636744)) (node (lf 32438747504683) (lf 8255135771) (lf 3375445) (lf 32438747504683))) (node (node (lf 5436088337) (lf 20804157462) (lf 8389500973) (lf 2031623)) (node (lf 32437673631771) (lf 5704884293) (lf 139654889996480) (lf 102266661453876)) (node (lf 11476967587) (lf 6107619411) (lf 3244331) (lf 126458065109076)) (node (lf 11068532859376786292772) (lf 139103053766869) (lf 3277151) (lf 11068532859376786292772)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 15101321425) (lf 3457393)) (node (lf 46731190509587) (lf 855787295844155546) (lf 202317522370640) (lf 139648178307096)) (node (lf 8117414157133615939732) (lf 8560262138234951729288) (lf 3326217) (lf 15033909306)) (node (lf 95119098552483) (lf 122060287959238) (lf 3522875) (lf 95119098552483))) (node (node (lf 40133852274697) (lf 106114751783081) (lf 196819964190790) (lf 3539325)) (node (lf 116558702772373) (lf 106115557073053) (lf 8523833435) (lf 94569274638376)) (node (lf 18144022470681) (lf 5167947789) (lf 3408153) (lf 1695811)) (node (lf 26940786663461) (lf 123709622493337) (lf 3457353) (lf 26940786663461))) (node (node (lf 9961593105864873607174) (lf 169328347856932) (lf 1941613) (lf 12482723847)) (node (lf 18143619768329) (lf 175926222913568) (lf 17114718431) (lf 102266124582956)) (node (lf 123708011454621) (lf 1827023) (lf 3309861) (lf 14362001487)) (node (lf 10994736874783114616866) (lf 1810525) (lf 3490133) (lf 10994736874783114616866))) (node (node (lf 11879456905) (lf 106115288703145) (lf 139104127393965) (lf 17046683655)) (node (lf 10404369013426501148690) (lf 13691846853) (lf 3187075) (lf 12080242740)) (node (lf 1351717) (lf 51132995510293) (lf 3522861) (lf 15034138710)) (node (lf 130303739076749) (lf 123709890928797) (lf 3514795) (lf 130303739076749)))) (node (node (node (lf 73735) (lf 35737416605737) (lf 8302034753247350751392) (lf 3391859)) (node (lf 46731190542357) (lf 106115557187765) (lf 1007699) (lf 102265050841116)) (node (lf 2214846487) (lf 1695949) (lf 3244303) (lf 139650460008506)) (node (lf 1368103) (lf 999917878962077846) (lf 3440961) (lf 1368103))) (node (node (lf 110511187435657) (lf 864788446912544912) (lf 136904835915977) (lf 3441023)) (node (lf 1677910035) (lf 139100905906333) (lf 1711436586065690716) (lf 11274838056)) (node (lf 35736342732825) (lf 15906480325) (lf 3162395) (lf 15435874371)) (node (lf 101716168335497) (lf 123709622395033) (lf 3244363) (lf 101716168335497))) (node (node (lf 1695903) (lf 169328347742228) (lf 7315742765) (lf 14227767303)) (node (lf 1261025489527668744) (lf 581699) (lf 17114833121) (lf 13892943916)) (node (lf 8265006124671624773776) (lf 5436448785) (lf 3309863) (lf 2031695)) (node (lf 129204227498147) (lf 68725718556749) (lf 3424599) (lf 129204227498147))) (node (node (lf 14027202705) (lf 136901614280873) (lf 8523735147) (lf 94568200896536)) (node (lf 119859250970779) (lf 98531217785703672605851654) (lf 3285391) (lf 15033860148)) (node (lf 29140078338083) (lf 12544200348022960848916) (lf 3473717) (lf 139652339056726)) (node (lf 8707709974640019669132) (lf 139103053717661) (lf 3457381) (lf 8707709974640019669132)))) (node (node (node (lf 1122439) (lf 4362477613) (lf 15705358498) (lf 3449251)) (node (lf 29139004465157) (lf 103916399665309) (lf 16712016089) (lf 10469629980)) (node (lf 6375596055) (lf 1925339) (lf 3358995) (lf 116561118134336)) (node (lf 6912532515) (lf 136903762043093) (lf 3178821) (lf 6912532515))) (node (node (lf 1155085) (lf 3557187619) (lf 136355079848104) (lf 10201653272)) (node (lf 5838659603) (lf 140200551866543) (lf 208915598770268) (lf 116559507521576)) (node (lf 10625612834976808796176) (lf 15906480269) (lf 3326235) (lf 13422420040)) (node (lf 8560118005452542083208) (lf 6241869907) (lf 3178833) (lf 8560118005452542083208))) (node (node (lf 2214731785) (lf 101167217803412) (lf 892973) (lf 1835015)) (node (lf 7969822186296669536392) (lf 5167980613) (lf 16980582625) (lf 126455380754476)) (node (lf 2885984291) (lf 1008921229322190992) (lf 3457321) (lf 17046683727)) (node (lf 1417261) (lf 12839352759550854397980) (lf 3178845) (lf 1417261))) (node (node (lf 1812127763) (lf 136902151184537) (lf 8523735087) (lf 10201096216)) (node (lf 10478164982626875818004) (lf 1035941177416278150) (lf 3350935) (lf 139650057355316)) (node (lf 29139809902597) (lf 120960776315028) (lf 3408183) (lf 17047486590)) (node (lf 3154468903) (lf 69825364451359) (lf 3424615) (lf 3154468903))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452267) (lf 140202833862871) (lf 3375473)) (node (lf 29138736029715) (lf 1414197357163462698) (lf 1144045712696787118) (lf 126454038577176)) (node (lf 88521223348365) (lf 1477224663142154248) (lf 3547567) (lf 13893058618)) (node (lf 3020201989) (lf 1540282755446358086) (lf 3359035) (lf 17047683198))) (node (node (lf 22541666164741) (lf 4362477585) (lf 23891312676) (lf 3416479)) (node (lf 117108525703317) (lf 106115557138605) (lf 8389615707) (lf 16644276252)) (node (lf 14966579355) (lf 5436448781) (lf 3277079) (lf 138551351017536)) (node (lf 127005338443943) (lf 136903762043033) (lf 3375433) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 3959840803) (lf 16040960235) (lf 11543830572)) (node (lf 1253401) (lf 21475369008) (lf 210015244730478) (lf 138549740404776)) (node (lf 123705863938201) (lf 909391) (lf 3326241) (lf 138551887888456)) (node (lf 58827026571307) (lf 14832853147) (lf 3391829) (lf 58827026571307))) (node (node (lf 10805715085) (lf 170427658059798) (lf 7315497005) (lf 2031751)) (node (lf 32437539397651) (lf 5704818693) (lf 139654621561024) (lf 105565196386356)) (node (lf 1351843) (lf 1744981) (lf 3309867) (lf 16644735060)) (node (lf 11068532859376786292748) (lf 139103053766813) (lf 3293535) (lf 11068532859376786292748)))) (node (node (node (lf 2483134469) (lf 35737416622125) (lf 15101321377) (lf 3482023)) (node (lf 46732801122323) (lf 104466222637226) (lf 202317522370608) (lf 92369446043676)) (node (lf 8117414157133615939724) (lf 8560262142083443769480) (lf 3326221) (lf 126456320278586)) (node (lf 99517145063587) (lf 999917878962077846) (lf 3350935) (lf 99517145063587))) (node (node (lf 40134926082057) (lf 106114751766697) (lf 196819964190758) (lf 3359103)) (node (lf 116560313385109) (lf 103915996946589) (lf 8523833403) (lf 98967321215016)) (node (lf 35736342749213) (lf 7315628109) (lf 3424537) (lf 14227767363)) (node (lf 1333091880732508196) (lf 136903762026697) (lf 3539273) (lf 1333091880732508196))) (node (node (lf 1302673) (lf 169328347856916) (lf 893035) (lf 12886007872)) (node (lf 1261025489527685140) (lf 175926222913568) (lf 17114587327) (lf 105564659515436)) (node (lf 106113677861009) (lf 1958095) (lf 3211559) (lf 1835087)) (node (lf 96218878664867) (lf 68725718605909) (lf 3539285) (lf 96218878664867))) (node (node (lf 14026940553) (lf 106115288703129) (lf 138554371817676) (lf 17046757502)) (node (lf 102815008792731) (lf 1630279) (lf 3195139) (lf 13893009460)) (node (lf 24741763391523) (lf 1531274456545771588) (lf 3375413) (lf 126458199326806)) (node (lf 6936768500368374268044) (lf 123709890863261) (lf 3375461) (lf 6936768500368374268044)))) (node (node (node (lf 188423) (lf 26941055115281) (lf 1925351) (lf 3424627)) (node (lf 29138736029701) (lf 106115557187757) (lf 1007667) (lf 105563585773596)) (node (lf 6375612447) (lf 1794253) (lf 3260687) (lf 109964048269376)) (node (lf 2751782947) (lf 122060220711062) (lf 3473729) (lf 2751782947))) (node (node (lf 110512261177481) (lf 864788446912512144) (lf 136904835915945) (lf 3473791)) (node (lf 47830433718291) (lf 106115691405487) (lf 208915598884972) (lf 109962437656616)) (node (lf 35736342732817) (lf 13758931085) (lf 3195163) (lf 2031683)) (node (lf 6789194545579406164104) (lf 136904298930329) (lf 3260747) (lf 6789194545579406164104))) (node (node (lf 1695919) (lf 846777897163456660) (lf 68726792478765) (lf 14228185172)) (node (lf 101715094446217) (lf 680003) (lf 17114800353) (lf 116559775957036)) (node (lf 8265006124671624741008) (lf 5436416017) (lf 3375401) (lf 2031823)) (node (lf 102816082649251) (lf 51132995575837) (lf 3473751) (lf 102816082649251))) (node (node (lf 7674638256168252833928) (lf 136901614280857) (lf 7449960495) (lf 98966247473176)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 3293443) (lf 126455917625396)) (node (lf 3557072931) (lf 1531274456545656852) (lf 3506485) (lf 15436873830)) (node (lf 1433647) (lf 139103053652125) (lf 3506533) (lf 1433647)))) (node (node (node (lf 1237127) (lf 3288702993) (lf 7315431461) (lf 3187075)) (node (lf 46731190509573) (lf 139100906021045) (lf 16711884985) (lf 116558702215196)) (node (lf 10805829783) (lf 128657491869900) (lf 3424531) (lf 117660629778496)) (node (lf 6912598055) (lf 123709622509769) (lf 3227973) (lf 6912598055))) (node (node (lf 24740957921293) (lf 3557187603) (lf 1925227) (lf 10469212167)) (node (lf 5838725143) (lf 140200551866527) (lf 139104060407996) (lf 117659019165736)) (node (lf 106113677910173) (lf 1695823) (lf 3391773) (lf 116561655005256)) (node (lf 8560118009301034123400) (lf 6241869851) (lf 3211601) (lf 8560118009301034123400))) (node (node (lf 3288473609) (lf 103366241058964) (lf 8389501005) (lf 1835143)) (node (lf 7969822190145161576584) (lf 5704851525) (lf 16980582593) (lf 16644407340)) (node (lf 2886000675) (lf 5839167571) (lf 3506473) (lf 17047347326)) (node (lf 26941055131685) (lf 12839492372788972978204) (lf 3195229) (lf 26941055131685))) (node (node (lf 5570256915) (lf 136901614182553) (lf 69826438324327) (lf 109961363914776)) (node (lf 10478164982626875768844) (lf 1035945575865442438) (lf 3416479) (lf 105565599039546)) (node (lf 3557105701) (lf 118761551593620) (lf 3424567) (lf 16644882534)) (node (lf 7449468971) (lf 69825364418591) (lf 3457383) (lf 7449468971))))) (node (node (node (node (lf 1335431) (lf 16040583343) (lf 9371954918371161129118) (lf 3408241)) (node (lf 46730922074131) (lf 1414197357163462682) (lf 7449976913) (lf 16644243480)) (node (lf 121506840682645) (lf 1477224663142137864) (lf 3178761) (lf 116560715481146)) (node (lf 3557072901) (lf 1540282755446358038) (lf 3391803) (lf 139654889193596))) (node (node (lf 40133852209157) (lf 97318524526761) (lf 195720318058532) (lf 3441021)) (node (lf 117110136316053) (lf 106115557138589) (lf 8389615675) (lf 138548935098396)) (node (lf 14966579351) (lf 6241755205) (lf 3293463) (lf 139650862661696)) (node (lf 1035923583015338118) (lf 123709622493385) (lf 3408201) (lf 1035923583015338118))) (node (node (lf 112160656195725) (lf 3959840787) (lf 15906726059) (lf 12080021511)) (node (lf 18143619768341) (lf 21475368992) (lf 210015244730462) (lf 139649252048936)) (node (lf 106113677893777) (lf 1712335) (lf 3391779) (lf 139651399532616)) (node (lf 32438613270563) (lf 14967070875) (lf 3424597) (lf 32438613270563))) (node (node (lf 11879456909) (lf 20804059158) (lf 68726792233005) (lf 16912449543)) (node (lf 50031738724379) (lf 97926090784102505085681668) (lf 138555109933248) (lf 12080144436)) (node (lf 1368227) (lf 51132995625029) (lf 3326251) (lf 138552693194836)) (node (lf 11068532859376786243596) (lf 123709890928845) (lf 3318163) (lf 11068532859376786243596)))) (node (node (node (lf 2483200005) (lf 35737416622121) (lf 15101304993) (lf 3539313)) (node (lf 15944596496389) (lf 104466222637210) (lf 202317522141232) (lf 94568469331996)) (node (lf 8117414157133615890572) (lf 8560262142083443753096) (lf 3162383) (lf 16644522042)) (node (lf 99517413499043) (lf 122060287959190) (lf 3375425) (lf 99517413499043))) (node (node (lf 79791760533807327459983364) (lf 97318390276241) (lf 196819494158374) (lf 3383707)) (node (lf 116560313417877) (lf 139100905971885) (lf 8255266875) (lf 102265856147496)) (node (lf 35736342749209) (lf 15906513101) (lf 3490073) (lf 14362001475)) (node (lf 1333091880732508168) (lf 136903762026649) (lf 3162443) (lf 1333091880732508168))) (node (node (lf 1433745) (lf 1387137825643986964) (lf 8389501035) (lf 13422878792)) (node (lf 1261021641035644936) (lf 7121298999747529801888) (lf 140203706269886) (lf 109962706092076)) (node (lf 123705863905425) (lf 1712209) (lf 3227943) (lf 1835215)) (node (lf 102816082665643) (lf 51133398294557) (lf 3359063) (lf 102816082665643))) (node (node (lf 11879587985) (lf 136902151184565) (lf 130307833036972) (lf 85772107743256)) (node (lf 120409073885339) (lf 56630687899719) (lf 3227907) (lf 116560312827956)) (node (lf 29139809902627) (lf 1531274456545771540) (lf 3391797) (lf 16644751446)) (node (lf 8707709976289488486564) (lf 139103322218653) (lf 3391845) (lf 8707709976289488486564)))) (node (node (node (lf 319495) (lf 3288703017) (lf 1892515) (lf 3539315)) (node (lf 46730922074117) (lf 106115557187741) (lf 679987) (lf 10469531676)) (node (lf 2080595991) (lf 1925325) (lf 3293455) (lf 12885549120)) (node (lf 3154452519) (lf 123709622509781) (lf 3522881) (lf 3154452519))) (node (node (lf 110512261243017) (lf 434227) (lf 128108608430249) (lf 3539327)) (node (lf 2080579607) (lf 106115691405471) (lf 208915598884956) (lf 11274936360)) (node (lf 35736342700049) (lf 15906611405) (lf 3244315) (lf 16912449603)) (node (lf 8560118009301034123428) (lf 136903761928345) (lf 3293515) (lf 8560118009301034123428))) (node (node (lf 927837191354318982) (lf 103366442524836) (lf 1024109) (lf 14362001415)) (node (lf 7969714099905612644488) (lf 1613893) (lf 17114800321) (lf 117659287601196)) (node (lf 1335331) (lf 12396576851988690042896) (lf 3408169) (lf 16912449615)) (node (lf 129205167055019) (lf 68725718556701) (lf 3490135) (lf 129205167055019))) (node (node (lf 1543675923) (lf 106115288604825) (lf 8523735143) (lf 102264782405656)) (node (lf 51129505521685) (lf 127008023060679) (lf 3318163) (lf 16644472884)) (node (lf 29140078370853) (lf 120960776315076) (lf 3522869) (lf 2031840)) (node (lf 3288719399) (lf 1826911) (lf 3539301) (lf 3288719399)))) (node (node (node (lf 1368199) (lf 35737416572945) (lf 23891640388) (lf 3219847)) (node (lf 46732801187861) (lf 103916399599773) (lf 136904768684216) (lf 117658213859356)) (node (lf 12819112095) (lf 1679437) (lf 3490067) (lf 15033958464)) (node (lf 88859811084653856798556166) (lf 136904298930391) (lf 3211591) (lf 88859811084653856798556166))) (node (node (lf 24740957888517) (lf 483379) (lf 7449976939) (lf 11274616839)) (node (lf 84023517438318590189256710) (lf 1144019871287591070) (lf 2089087) (lf 15033761832)) (node (lf 123705863954589) (lf 663631) (lf 3522845) (lf 15034024008)) (node (lf 8560118009301034107016) (lf 6376087635) (lf 3244369) (lf 8560118009301034107016))) (node (node (lf 5435957257) (lf 170427658059798) (lf 8389500973) (lf 15435874311)) (node (lf 7969822190145161560200) (lf 46734143692805) (lf 16980385985) (lf 138550008840236)) (node (lf 10699336765825203077155) (lf 6107603027) (lf 3522857) (lf 117661971955796)) (node (lf 59926672416811) (lf 123709890978005) (lf 3277149) (lf 59926672416811))) (node (node (lf 82814444134824463330082835) (lf 864792845361676440) (lf 69826438291503) (lf 10201194520)) (node (lf 88521223397525) (lf 1646665) (lf 3449251) (lf 12482797626)) (node (lf 2751766533) (lf 120960574849172) (lf 3473719) (lf 138553901154406)) (node (lf 7449468967) (lf 12913148743045081579550) (lf 3506535) (lf 7449468967))))) (node (node (node (node (lf 1327238) (lf 8781505959783715651750) (lf 15101321437) (lf 3441009)) (node (lf 29139004465171) (lf 11585104749883086422042) (lf 7449976881) (lf 138548666662936)) (node (lf 121506572181645) (lf 7969930299079227113608) (lf 3227913) (lf 117660227125306)) (node (lf 88253503491431971867082756) (lf 1540278906820018198) (lf 3440955) (lf 88253503491431971867082756))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 1892455) (lf 3473789)) (node (lf 117110136348821) (lf 139101174472885) (lf 8523833451) (lf 139648446742556)) (node (lf 1318945) (lf 7315497029) (lf 3375385) (lf 13422362691)) (node (lf 1384489) (lf 136904298930389) (lf 3424585) (lf 1384489))) (node (node (lf 112161729937549) (lf 1482805) (lf 1925291) (lf 12080701492)) (node (lf 13745439023113) (lf 175926222913568) (lf 210015244632158) (lf 98967589650476)) (node (lf 123705863938193) (lf 1695943) (lf 3424547) (lf 14227767375)) (node (lf 58827831877675) (lf 122060556427418) (lf 3473749) (lf 58827831877675))) (node (node (lf 10805715081) (lf 170427658059798) (lf 139104127639725) (lf 16912539772)) (node (lf 10404368998033204142098) (lf 117111747322053) (lf 3162371) (lf 109963242962996)) (node (lf 1400995) (lf 51132995624981) (lf 3391789) (lf 139652204838996)) (node (lf 130304007577765) (lf 139103322218709) (lf 3342687) (lf 130304007577765)))) (node (node (node (lf 4630814725) (lf 4362477615) (lf 15101206689) (lf 3359091)) (node (lf 29139004497941) (lf 103366643761306) (lf 202317387923504) (lf 98966515908636)) (node (lf 2214846491) (lf 12175328519692063703106) (lf 3211535) (lf 138550948364346)) (node (lf 99517413531813) (lf 118761685827734) (lf 3408193) (lf 99517413531813))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 1071984270166769830) (lf 3408255)) (node (lf 1237015) (lf 139100905971869) (lf 2072701) (lf 105564391079976)) (node (lf 18143888220177) (lf 14832738501) (lf 3522841) (lf 1835075)) (node (lf 1333091880732491784) (lf 136904298930377) (lf 3195211) (lf 1333091880732491784))) (node (node (lf 1433759) (lf 1387137825643986964) (lf 8389501035) (lf 1695751)) (node (lf 1261025489527685128) (lf 565315) (lf 17114833145) (lf 11543371820)) (node (lf 123708011454609) (lf 5436448841) (lf 3260711) (lf 15435874383)) (node (lf 102815948431523) (lf 68725718605853) (lf 3408215) (lf 102815948431523))) (node (node (lf 14027071633) (lf 101716973658265) (lf 1957999) (lf 92369177608216)) (node (lf 119857371906203) (lf 98530627489893313900199942) (lf 3252619) (lf 117659824472116)) (node (lf 2751766563) (lf 1531270608053633044) (lf 3424565) (lf 138552827412566)) (node (lf 8707709976289488486540) (lf 121510330736797) (lf 3424613) (lf 8707709976289488486540)))) (node (node (node (lf 581639) (lf 35737416605713) (lf 1925283) (lf 3252619)) (node (lf 46732801155093) (lf 103916399665325) (lf 203417839091762) (lf 109961632350236)) (node (lf 6375596059) (lf 1925327) (lf 3326223) (lf 13893107776)) (node (lf 6912548903) (lf 119311441764553) (lf 3547567) (lf 6912548903))) (node (node (lf 900803498022609030) (lf 3959857203) (lf 136904835670185) (lf 10200743943)) (node (lf 5838675991) (lf 140200686117051) (lf 1711436586065690716) (lf 13892911144)) (node (lf 10625473221738958618640) (lf 14832738445) (lf 3277083) (lf 17046683715)) (node (lf 8560081976655523119240) (lf 6376104027) (lf 3342667) (lf 8560081976655523119240))) (node (node (lf 1187857) (lf 103366442524820) (lf 893005) (lf 14362402902)) (node (lf 7969822190145161576596) (lf 46734412161093) (lf 17114603713) (lf 15033794604)) (node (lf 2617548835) (lf 123709085524113) (lf 3424553) (lf 16913129596)) (node (lf 1053937981860438178) (lf 68725718491165) (lf 3539287) (lf 1053937981860438178))) (node (node (lf 1812111379) (lf 136902151184553) (lf 7449927727) (lf 105563317338136)) (node (lf 85837127537679366701088780) (lf 963883583378350214) (lf 3326211) (lf 138550545711156)) (node (lf 3020234789) (lf 990910679573102740) (lf 3359031) (lf 16913268860)) (node (lf 7449485359) (lf 69825364451415) (lf 3359079) (lf 7449485359)))) (node (node (node (lf 1630343) (lf 4362477609) (lf 23891640356) (lf 3375485)) (node (lf 46732801122309) (lf 139100906021037) (lf 8523849851) (lf 15033663516)) (node (lf 10671579287) (lf 5436448837) (lf 3211543) (lf 126456722931776)) (node (lf 96218610196643) (lf 123709622509721) (lf 3227975) (lf 96218610196643))) (node (node (lf 9887797112474236461060) (lf 417827) (lf 7315742763) (lf 11275395112)) (node (lf 86871620378758) (lf 1581121) (lf 69827243663455) (lf 126455112319016)) (node (lf 123705863954585) (lf 647239) (lf 3178785) (lf 126457259802696)) (node (lf 1400875) (lf 6376087579) (lf 3342673) (lf 1400875))) (node (node (lf 3288604689) (lf 20804157478) (lf 8389501005) (lf 15436144742)) (node (lf 1269787) (lf 4899512325) (lf 16711950529) (lf 139649520484396)) (node (lf 11208532131) (lf 5704933395) (lf 3195179) (lf 15034122324)) (node (lf 24741897609229) (lf 123709890977949) (lf 3211615) (lf 24741897609229))) (node (node (lf 1220629) (lf 1116998273120665752) (lf 131407411994799) (lf 116558433779736)) (node (lf 86322065875085) (lf 44535120437257) (lf 3482023) (lf 109963645616186)) (node (lf 29140078338053) (lf 1761367) (lf 3506487) (lf 139653412798566)) (node (lf 12819243183) (lf 12913288357382577569822) (lf 3539303) (lf 12819243183))))))
set_option maxRecDepth 524288 in
private def p2261709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1596189831908d50476316858280db01b408e455f8c5a1f7a29ac38d0e3513b6073800309da14d227cc1c9061e13e42b2453387ea0e22000c61d0a66157c073800103910cde19a833703dd23fe20184cc917f22fc25a45f78c5a17dc21448fd806a037247dc169083d0ade15b828a91f30fec1fb880491ef0bac1c7450d8a1a012206ac07f01a91436286861b0a7d23ae04e88ea8c03127c25a439185ea0e42289c6010a2523d60c8846f085d1f3611a88868c1f18b430787cc8fdf18b43f748f3892212c2478c35b06d9197e32f80068887127c22147d5846a1f52477c181083d23b61ad838691d7110c125456f815e0e32221c56f088612d2474c0af11cf0fd41c648e58312073c0f548e3893e1312273c61b09ce000a2cdc6170b3523860fa848a91bf02dc06645078c2e141a186c3b5086e00d418648dd873a0e3246dc7bb0c3d1f8e12587e306d916de2db830e91b322e43da82c491af0a5c12d48899112033a44fc87d113e107a2abc5910c32155c46ac17b035d234e03f80d091a317c420f48cf86b60b6c1b7883308390c261da8437006a0c22466c23d05821ed445c48cb89220db2464c0b501621eba463c17b0f55231616d841c91870aac12a48c1896e22fe2e2836c917b12cc45dc7f7091d22e605b8260851303ac14448b7845e089c02a48b5896622ce2f8841c907312c42f8c8390be114be22a84b28a57186429545038a0614ba287c50f009122c629480d0915f0bb421448ad814a095a091c0a704ad03c609180f0915716442bd88869153010c0f8455988b213ee27d858e89ff13fc2ac45ed809216e430d850c89f713ec2f648a78c32155a452c4d90ef1228e0d787b185921ec42ab45b18b620c3a450c1310589227e4178554913b0b6c212489b804206ba44cc459083d225e01580d0912b037c093810a9127025c1b745b38bba13c618784f10b652246057883e911f065412f488d832e10b2296c5e90a59222e0658889858205363d8852a827f04fc0a64887832e097a442c21908ba220a429c4a510a612ca441c4a5110312cc3df82c290ff004c00a82628bdb17b420f487d832e06aa404c493101121ee04b82508b9b18b42e643c3878603ba3f2c7e50b0521e63d9861e90ef105400345ad85ea0e22100c06d04020152274c4e90b5a0c3a17dc2fb086a0bda241c49f0965110e30c8624840b110c241820504060a2a43ac4750f1d21ce255828290e3124c262486f82f61bd2436c4a50ff612d22e2c62502a318642e2411b82360542430c22b10c121ae0e7828a90d3124c25a486789b61aba432c44909750e4e17a83928b5f16bc1874863847a0a12425c0a710950aee14b828c85730ae415d805490c306240d9485f81d60a3a42ec1cf051d216e051884a89f313e42db42b585660ad2112c22500a92166050825690af118425c4791886e0ebc3c84855886e1e42429c4c510a31fc430f45c98376057c0de450186de172428085730f55213e3f1836e909b073c0f6484b87e20de2424c4170635211e1568845831a096a409c18d102514ee311853a9087205c128484189b21b0a3d6c18f102515b612887ad0ad91f063e08422907f0bd41c7483d893e1184259483b87aa103e25284b482a3103c0a848398c16189a41bc3ab0939067e0c48225033e06da40cc235103120d60f581ed0672011215ac2b500a920ce2f8860b0b8d04760ff811d00a914f6281853c90631814417c6230bd920b60c58254905708f412f482984de0ed4292c437093913d627a8524904f0ed424e482586b60dba411c403071920861ea84b6903f187429945678c46159a40ec663000d206e115818f04d206ca3e0c7c10bd9206640c824c8c8f191c00348198ae213fc2f88422902f1e542c746438c86001a40ac61d0abd204e1568254902309ec13786f4901f192c00345ef8c3217ba27ec4fd0b8a0dca406c75f0ece134c3b1480b84e609bc360454f8c02153a404c7e70585201e3d98552865f0cbc17445778aee18b4293480580920c3c28788038c3a16ba400c3a70fff0fa41bc47fd87ce0de23fdc7bf05951fe61d6849c8fef188430247f58fe2180a3f3c4c30c571f9c31545818a0616023f9c0df05091fc6316862a8bf317e430c86308fdf17dc215411f823e02fa3f6c13105951fae318857b8c3215ea3f4c6310ba318642e847e78c5a16322bac5030ae914a62b686230a511f96316861e8fc71f1c2b947e187aa12d20a6c14d00a91f7e30784968fbb029c12d47db8532096a3ecc23d04c51f5e2d08517809213e428b417582ea09223eac18104911f4e14184b303ba0b0a3e8c2370f9f05ec12447cd86b6125a3e5c237096e092c3e4c7990c491f1e28085c88f8b08dc12547c38f7e0b123e0c6230b1d1efe2c786218c4618823dec177032e107c21585eb0f7718b42fb47b984221ede0cb82c104be1ed62c687b38c5a15da3d8c6190b211ebe001804909d6187428747ad89f6163c16047ab846a093a277c00309db13bc27647a984921e9e20f85710f4b182c2f847a3846e09223d0c23504911e7e11a824a8b2b140c2ca45c38c46170a3cec07f04b51e6e001830f09da185c2d8479989fa15ba3cbc4a5096513de00184f909ed1e56311856c8f27062c003479184e212723c7c19708551e3605b83868f170f8c1f9831a88ef066c23b842a8f131b6c3c3c2190585) (ReplayFast.packedGroup 6 0x199425584c3098a0fd43bb8411069a087c23c847508e20b2409681350092144c28b85630bc2168449383550b6e0d6c05b838705e200ac16b830482d705ac483865709b2248424d86f11253204c2f24921899e13640ec89210af215f42bf87b30af6151c27f85190a8a1634318875f0ef212ac26184c5068612ac32c872f043e11e423a8471059204b409a80490a26145c2b185e10b42249c1aa85b706b602dc1c382f100560b5c1a78304924f08f41df82870392064c0ac81aa9243133c26c8779047a22e426c84ab06b202bc3af8921124b08f412f819506b202d4057887f0956221c45c872f0e961da43b9811b043e1cf4164802b0b4704d4062869b0a26114416e85e10602168c2d287f10b8613141b983b706a924862c687f1098a0fd4490492380561622490c4d9071a1da248fc2eb0715247622089198006158c0e4416b82d6241c32b84d9099e24642c687b30fe21de436b891b847a22e42558359098a02c405a84ab01e6245c40fc3bf01ce207c2ef83549233245436b42f985e6105417c491784220b0c14285470b1d1fce3f981088f3b05a43ce491584220b0a489c7f109851a6e11e869b06b1244613f890f90262072486c6570d0d241e26c870891330bd418348679122032a34dc88f04bd18b626c875e82d705ac31686ad0d161b0c36088670cde08f4450858d0f6622e435d839d0d7918b60b5862d11321b6c36e8671120e1a3434d83af0dad22660b587390c5a1a7431f488f832a223a34ec2110d3a1ccc3a8870d0d46024409882c30b1a164429580d11132032a34ec69d075e0e8434f8211012204c416585910a56032c485c0b70ed11a76108869b0d2208f4161858d0f6622e434e839d0d3d24261df84ec82d705ac31f490789b61b2a464c1c10f5d22660138023047a1ecc12f8639111f064c1a547bd88ea11643de47d782ee107a31fc63f0f731c84336c7810ca713743ba463f895a13ce39184df0eed12b626d84d90e39114619f87d705a105ae0b5862c879b05dc44c43c187ea100c3c18281895613120b5c3c102d61a3434886a30cda1a2c108823d058616343d988b9110e1a7432986a082d705ac0e1c6c30d82136435e416b8e720244098816b0d9208f4450858d0b221ecc29588b9110e032c36a88910db105ae098809104220b2c2c8852b019602bc05b815d0e1a1db42f4883f0ef50576098809104220b2c2c8852b01a2009c01180110196163c2e1858d023a057439a87550e1e0a0411e84f282bb024409882110596164429580cb01a2009c01180110b1e170c2b3858d0f6605740b5823f0326097a0b5c7010dfa02c41088091069613bc0ca825f092a0db41e983cd0b6205dc0e1845103c10576098809104220b2c2c8852b01a2009c01180cb0b1a1ecc11e8639095a064c0b581c502b912b605a80b109b2186a1e0c3c10d1a19b43458697042200ac1618591114e18fa1e0c7b90d521ab435a863d0d621acc33788a1012204c42c6858f0b2204742e1852b019603440128029050205542c542818162024411e84f706960704140828307821244256836d07a616da3dcc69b0e731a1c393c6570d091a6e04881310cd70b142c6858f0b221ecc29580cb01a2008c01580270e4e1ce436686ff0c7208f41a584f3832605ac0e284f28caf1364340462d8e0a1bb43b2862d0ec5194e1ac864d815e046a31fc177035d18b636986b90d3619fc11e80a90baa18b438c81310f7210543b04639847a223a316c2a704da095a311c6b50d621eba30ec1730c371cbc3a586590f5d1866107844d1009185e28b85e681ab02bc06a44cb8996104230ac2350c16092c3ca85788c2708e411d84ee844f0a4c113822f05130ad414480548c2312e425983cf07ae12842d8460b846a0982304c23504bd17ee277845f0b6115660bb85588bd308f43dc45e58cb6001a2f1c667000d176e31c80068bab194c00345b58cae001a2d7c66b000d162e31f8006868f193400342fb868e0bea17cc01f000d0bde1a382f685e70d1c17c42d1867e0b42178c33f05e10bbe19f82ee85a30b4417942f185a20bc2177c2d105dd150e2c585428a73162c29c450b8b16142a284c58b0a110c3e2f2830e8093179402440038bca000a2d4c5e50bc5153630b854c8a43185c290459f8c2e167a2d3c61d0b5d13ae30e84ea8b2f18742ed45318c3614c22aec5970ab915a62cb85688a2b186428a415d8c320572202c6190809161630c85a68a23188c28844f38c4613ca2a3c6230b090ffe2f483fe8a8b17a42ea451d8c16182228dc60b0bf5146630585a880fb18b403e44978c2a125a28ac613092d14463088496861f16d4187415d8a8e0572279c54502b901f628c807c880b146c03e43ff8a3a01f2024c51500910ff62888048800713cc001434b80262322102c34b0409046e1d0883e80df01bc08d4359847a09820cec01503390d561a083fc868b0d041ff42e5859e0b92016c01100590bce00b82f285e3005c17842ef802e0bba100c33d06a902f600980bc806f0d2c1004019803200da0d2c34506b1030600d80c0817f006c05f401d803a06921a4c349080912061a58480878704041e1411f8036047a482c35b016e0e12289c513009123ae1ea88ea920708ec11c817909dd240604b87c490070c3c40185de89d713ac00147df8b0a188c317458985b60c022c1c5970b11)) (q (ReplayFast.packedGroup 6 0x1c1250bc18f1185281613d89070e1e1c4424f8a0513d2120c30f87f10986127450ac43308ea1c2a509c4330939284625184b4941f116c25c4a0d8b1e18842c687f1093e238c2618483096a0edc21e832b0b6d282e10f8a069413097c0d48248940f0b0c2c787950f9d27964f28708940b0ecc38449e589be134c37d89e50e21220624f8455043e2202501c47708ea087c4044a018a3610b2458c08f026222c412849ff84a20924049861293fb05ec45149fb80fe023c3ff869093ef143c1fe84eb0c26020c12549cd88aa24ba45dc8bb097113063f887bb0e16241c387849f08ea13044e6853291b7241c387843311b520de21b8836889b11344fb49f9841e186440289f7894212ca4fac47908e22012481c2511206092a4f9c57504910536162814d019d27c6219842e917b115445e4525874214924f2c21f13ca0b0a4f7c48313db17c446249eb893e262246dc70b08aa22bc46d848293d3241c22a870e915f11d4457482784e6209a4f3c4df0e1127962c78621120e1c3c4f1c455090527860b48259014a029c33a8691083604c4483870f13b6277e38889dd89a61c224edc7c3090527660528258860f0c1c4ebc2d5083902fe1c78389024a02fa214c4750851275611182ca93a7129c254880493a302bc1c549cf87c20de24e6c70b05d610a24e5c49512dd1ed63da860a9393163c3ca879e938f116424547cf846a1f3a4e2c605105e23124e1c0970c2927060c08250937f0b541ba492588ce0c6a455c5f50aba207a23bc21f11560b0a1c2c385124a032a034c477069500660b2849d036a06e41d58069003117f62a285fc937b087c40f432f865e0de24ddc5150c4926e61cc8388936f09c44d649b589d626ce2ce82ee93630614126498d9172263448249af813a18524d6c18f052e09524d5c51b0af926a61748374934f124c26149a582ee085422c889e934708fc12084ea934312c425084a30b6d1fee3fd84b8933f1e9431384b88fef120c3fb848a8b8b12d42e288f0933b1f5c230899b8f4a189c259499989661fdc244499788aa05ec25987c904911f5e23087d6932b06342f24993850a01e44c8c283050a10fc07385398a7216da4c7c0910262225a4c6c5450afd13f627e84b08fdb087c3f6498b831a203a4c4c45505b622d24c3c23d110e1fac3f444fd89fa18924c2c73d05ea1da2181c2d10605260e1fa88e293030b14087828492ff20bc4bec2e302fa108a4bdc43d100925e611e888692ef0d741b549758d3e0aac36b45b38c4214ba1ecc5b307b1045608a828492e70f4422d84b084430884030c061091d16e62dc820091f723ec12d497188e2130a4b7c25f111e09824b6c13507f925ae011817d035d25a60d781570359259e05a83588897115c225841b0b6e13dc1af808506dd17b6245848f03fa17b410045d98bb20f6a4b2c16f083d258e013813501a10916122835f0a2125464a8836d09e317742784009835600240d6447389d613bc28784730b61123611e8948867b0cf41a1848c92c30ab4157868c8bbb0db4192836e89e313c42ee83da92bf13ac2a5495d92a20d524adc2d3059e0dba4acc12d0589083610682c292af12ac4a6894f0195255610e8953826a0b224a8c35d076e0db24a7c4ab023213124a6c113098904e6286813892970d0c1a084c092930b4c2af4947895611e426141c3927e070c211454f86be157a0e1c2e10b4d05760ae81c28a6f12ac11e82c50b1a1ecc08e87f106b2097c43982850fd2131426180b1016a07f40ad83bf01ce06742a78536928b025c49849438aea06041274941875e194a49fc44b083d24f6238844b091524ee027804b046524e623a87e9126f1fd42454935882a2072499c717063524c649687c4925f05ec20f492d902e0b12495c2b10975249e098869e924b173429348319062122a432c865083d1fa625583c0870713043f483828c5712ac161862b0781194e218849c878311d4261415d82ba0f04329491b87fa167c178465389e61e021e0c15d0782194c39042878092144c2b185370392039c143481f805606ba34ec4150ef519ae06880cb004e0d2a1e0c15d095901f61af80b100f9084e109803b03c905ae0ca847904be1fac261415d82ba1d8c342870d103e0574386823d0d0a1d8c3c0816b0db624542c685910f661fc429588b9110e1db43bd891b0d3a1a8c09880910cd6032c17a80af0eea0f041c5491b922a16343f887b312361e0c488c4d10ee905ae0ae87810dea0afc488415d82ba05ac3b286870e1e207e04b881f0f8905ae0b5890682eb24542c7879502e9248604b824a903f1e5432bc58f05af087c161416b8cae1364267875f046a025c125856b0f2a1ecc2c789250ef105760b587650d0e1c3c37b82d70dba207c0ae86a4903f03cc40f8686922f116444e481f847a24542c687b311721fc43bb84d30f0a12ac1ac8917098a02c405a881e85af0b5c3b24867882a178a16bc23d0d0e0b5c3528131012222842c685910f6614ac45c8887112e1dbc3be87430742219a16bc2ab05ae126c2f0c5e30b47063412a42d783b21a1c16b8519047a221c3be88b90ede1d5439a866509560d6412f80af032a046c3a1821f0bc200ac05a84ab0b451786164858d0fe2239c26242d785ae14663c284ff89a61dda16bc57b0c621ecc2c6857f0a8a15f428c84ff0af2151c34387550e6a) (ReplayFast.packedGroup 6 0x4840ff8055045a073c113820914ee2a12543c1cf053a0a3a542c6bd0de2281c38e4a83846a22e2540ca79039e0a7453fc16303d529e62e28a7894fb048402a492588d2249253dc21f113d29e6021884894ef06344614a698b8a0404534884894e707fc5394a75846a1e744434a73844e0af2080c1cf053a0cbc539837502020a3a539c1cf053a0ba41988163115129c614e886a94df11542124a6985ce0fbc1ba456d811e04c42b64a158e4a223e269871c90bb1be426986f0903f1e5431088690495026604c86128b8b0a74076885c8897025c4d8844b04990db604b836c8b5711d4418455b804e033a296c3d50b8914360508a14860705e40b684ee8603143409b42dd8e861ddc10f802b0eaa199439a84d30f0a0c0c0968135026229a453781950a2e143c2d0888f05ba065c3a1802b02fa207c2ae855b0b5614b418080cd016e0b42447c88f134603342bbc57704c129be0d685530aaa1ecc3f885c304be124c24a887114db130c535c47112a129a60428095018a29a2181c21f00560b243d88591032e06540c9852b0b0a03440678095145202dc1a5859d06a60c0a534ca411455256e43888868f631ec40d6406780ce06da3cec5810be90dbe2e585f506de1e7421145ed802a17b24a8c95b12a101f6042807c93f3088c4fc45ed867a17b24a8c34112a111ce1a184728033058c00c4a3b802228ea52bc2cf14ad27d61a189f49483005452049cb85a6272a47cc34111f116661678598852b069c0ae4289852a0a22311c63d0c4501f6120807c93bf09ec4ef4451802e114217dc7530635007e00f82fa85e7007c1794a67843e06aa51dc0271475258e06689631477008c51d4a659172298e2c0849680df00d406e830b00de03623d3c4550f4d277625289dc94c306342d7404b809600bc06080da94bf20b42d74a5d926a1dea52dc28b039e207252cc01b003e0e3a225c17308950bde00f82f694af0b6416f879a94870a645214a5585b60f545274a5386b60f5404888c094a320b42f14a4f916612da526c3df078d290e52184b286f70dec1bc82d507922812197c32f06f5292e0b482588bfb17f41c34a4989220e1a523c455148b266c2e44a1d893e2872521c4a5018d28461ad8a10946320b42f24a1b84aa190e0c58642942b0a6412b4a1181220f5445f4a0d831616ba500c18b0bc91b5638d82190da927ee38c82190da527be38f82190db123463e3862511a117c622a85f10b9127a616682070275279e256877683af11140eb45c988aa107a00ec5c900392796155825293c311d43f7c7ef0c3d277e21b80350379277611e888713af21e425a492d87aa23c2483c01b10ed23be24f8455146211c423c84b3117a187c1a783530fe223e426248dd872a0f9c4d448db886a0bd421745d3832e174a468c8cb0961230e15587dc8897106c225835d06dd20664eb837490031164477470f91a220f21e7c3cf14211666273859905c91c361f3870b86f20dd403f82d510311c1e0b981850c2613ac043824a8dff05cc27746e182f6109209dc1450276015202ec3970711016e02d805d091d1ab6063870c898320bc3eb40c793ca1ab44ee84c113be1bfc13b82710df61b8411a80c713862372063c0c7019224b412546ff920e1c3c4ef849f097a279435686ff08661c2c4f384e110a2278237fc9070e1e115437f47058732127237fc9df120e1c3c24f84c10042279435689dd0966187c3d986ff041206ec0c889e70df6276c380c0c904c91bfe483870f13be127c25986290b2a0b0c50046918aea27da324c39906f1114e2508453096513064ee88c313ce1bec38486490e0e130438286ff0dc208d449087991435130632487070e120d8c269871111ba1302324c9dd016e1c244f386fb11862224098869111b6033403f88010e12241c38789e70df6230c4ee86490dfa1c04042809509a61c441618a0d0b1a13dc3d9823f1171236e4f386fb118614ac50d48c38e12236c4ee88c30dc208d449087990c4a2786483870f09a6278c38846ff93ca1ab413885250dfe241c38784d313d227bc38845f18be2120a461c8c30e0e27943568271120e1c3c4f386fb13c218bc384839d093a134c388849f142a130a4f0c9e50d5a09c429286ff105e2782461ca0111b6277405b89e50d5a086436489c30dc209c40c788c30d2204c40a648db8e12134c38887050e1223742608707074e12744f286ad086e236c37f44c1874e279435689070e1e127421989e90982187c24148dd8e0a1c241d389e50d5a2774483870f0dfa1c0413886e1046a10f438389fb0c2a092c057856b11ba260e3f88982887b08d424f80b7117218542bc857b011e18843188483096a238c26183b7065610f41ec46198446116c30c480190021c12520c19503261eba500c9e70df5174e05b82ed0ba60e1c24a8263135610b22e9ca010ba528fe22a87fa8f1b0d6c3c64a3d88aa107251dc9a30a1d28e624a8386946f0e6405f4a35889e05bc3cd4a3389861fac1324a31926e130a517c62f145b20bc20e4a2b835a201c1324a29810a02542754a2787962012512c4551189288e05387fe9443124c2594a1f878211d449b4a1d878211d422a8936941308d42ca85750b0228241614a1b8b220b0a50cc6210965214642883c093bb19d44f289dd0d59281645984b893bb277450249e193d2231420e841f13c2))) (q (q (ReplayFast.packedGroup 6 0x1202256c4150bc912663c08777073a1dba209c41305f512063b786490ec90c5616d889280f71d4c03d831488db10cc13d87f8880b20bc40043ff853e12ea18bc19110550c462618487083901ee03d8752861b00d419742b7816e270a0c3c455093e2144241407b80f60adc38b407b8ea601ec3688219062101ee1ff830d0ea626dc38184a5047a1154259861f023a0a0c14286250bde076412383170e52193c2e4841d0abe003c0ac807b0007000c2a4818681ff03fc0f843ff862e1ada14ec21905390cee1dd8618861b1bac186875b093e14bc24f861f0c521ecc3f885950aea182426182c30f421e7c0fe8223001a1ca4327833b058a182c304807502220fce0ab87ae861b0c343a94317862e1d4a1a8c351091d0dbe22d83d709710cde0ac891881330264128431d846a127c4cb4315862a1d5a18bc2b70e2e087c18a83110ead0c5626c874c86231154028875b061b134c3a642b789be1d3214ec45d0fed0a261578858844f13dc22b85b6844b0f2438541ff8536095a0b2c0a70fb5058e0c788c282a7065c1324145833213aa09dc217100902ae09888cc80cf06043d44053853601ca028c2c30f7e120a00cc1ff095a07fc20a82250542051400c84bb07e6019c25e82bf00a2014c37582bd02be21ac368401980320a840298051062e0c4425e82bf057a21ac23640198032019e20b8226803301a4150814507e6136425d844906720cc4196816502c6059c145828f01d6019c1ba849b09320eb400c4067857e04ec0028437061a02ac086815300da019a09dc77308ea04ec10c86d68277122c302882f051204ec36988c50d990a2637688c50dcd097610c813a844f0a8418d80ed02ce0a3a112c1ff044e01a41124227899e1d6a112c1ff028a133c37c815f0dbd04ee22c813a83ff051437b875700d21b740afc8010bea15d43ea4145853201ca09dc831100104061d7839d05ed034e16187bf107901ce138882c80d3105400840318b56107a008c4cb062a0084080829d000a073c53c8011044e0adc47281ef03d60cdc224832d02d2063424080d3056a0514039810d00fe02ac018806902761bcc37c8475083e127c48985ea8277231c2b585710f661e943e684250ec20b6c39f40d3839e0a7453c8005044e07ac0c6815f099607bc1968337020227a41038289027601cc08680d3015501a636286b90d56127c20f82350bd617d42f7855f0aea189425883670f550046265829d000a073c53c8a71044a01b4008818903fe07c4075806880230014538829d14f200842658011044a01b4357829d044a08240e78a8102c607c419a810d00fe097435580a104aa09fc17fc4d30d7909764e482c2844b073c53f4011834e132c18e8021053a00140e78a7902aa03cc112818d03d607c4104893b0892235c12a828b051e01fc0508a730572037c13f8057111e004420f85f50bde16542ae8607059206ac12e889f0d0509764de812d0bd9004600884d30ee500460be8197058616342c785910b261ecc4178621114e14744438265083a06b419e848f0482004c17f82cf0b3213dc00889a0844b008400281cf14f208941ff836f043e05ec12e8a1d0df1097614e8005039e29e411283ff02f60404265816903e20cb419a81a703d624ec10f828b051e01b408686f504ba2a12112c29d039e29e4010822503de112427d89cc844b0a740028a79004221ac104840500da273416b858f0f2a18841248251044a21a2265c5c5109110163798455113d0ffe14e816903d6089c0bd86e287870284129436f82f61bca12ec3c301560ecc265401187a2115410f80110bd617d42f787b30aba181c0d68009091e0974100401187960f4422a821f05ba00443d881ad0aa6229c3d9860704ca123c24580130222080423985bf00fa150c09b42dd82fa0b8c537401180220b74306848f040216f42dd825d0a0e13bc4d1857f005a0d7c05883fe85bb00442ca8581059210741b2825d0402123c301860705ba139c282870100590b76120807d080a00b408885070a8204da12ec0110b7a16ec28384ef134600b4058825c8467127c3f382d6845b18bc26141f38a52032a010c29d039e29e40108a7e83cf1ecc057860a819316ac4974021853a00142e281cf14f2040453489250f02112411381e70042217a034c335021500861048765053a201c37b88d701421a1c20a877d032e1c8c16e89b3041206b4116817d02aa00842be851b082a1df421584750a31008601380210dee069c39182090e6a1d544e58265069602dc06481f30ede08cc03882c10b1a16543dd836f00d20b5444c877c93670824116817d05fa1cd433285530f661eec20a877d032e221c2168265134602dc4d9422d913e08b2403c17b082a201c3be4a7d8f661fc43058a7b91d2131244cc3a1113121f604b8684900f21f440387cc94d3073c53c829d151116e627485b890bf1b0c42f81fe845b10543be422580fe0f240864101882a0a74080886a83ff0014472822d0449040653c829d039e29fc0ff829d000a073c53c810114ee089c0b181f1089229ec53441ff94f20a7400288e5045a07fc53e8a8694f721bc3604a7588aa1e02534c7210ef629ec36044fb89f60b5a080c101075629a24e6c71f0dc629d44e64a818d8a287435f410195020e9c0804a81853a2a044354a8b843e1af2544c16303e12a060028a81150e) (ReplayFast.packedGroup 6 0x157e53082548a2702844f244058f3e0f0e006860b00ea0f0a00ec01d0ef10fce1378a5e87c3065c53343c385860b14304805f03ea0fca1dac46113b508b61ea869e803b007427041b7893e08d411680ad0ad6187c3d0879f09061804006808b079617ec0ab84970b021822056c2350abd007602c80ad003a1bc41378775075a006a00ec0ad0e3a1964397874b00b21dd41d6827b08da22dc0928773003a1da439e82ed0bee15ac2c6875701330b0c162851900be04ac04c40bb831206840db40ad8e3a016405d877504f6284c3b980ad0de2014c1858709055a12ac44d86d6815b016405d877504f6284c3b9875f0e3a19643a580c3046a02b438481a589561fa431586350446083c2ca85750b060b141258981034902b638e875f048e016405d877504f60ed434f89af118e02bc09380ad01ad0ed625783a380321792188c7f70d3d02ee38e80590eea0e8c3b480bb0de2014c384830b055a0c4436b43498bd61072188c75f06b6086416185130b1d0c2e03985e480a7014c2f240bb8e3a1dd418580bb0e110c2e25582350ebe0e8c3b4835b076a1cf416d85110abe163c31785eb06220b0a05dc71d046a1d7c3ba83a30ed20d6c32c872f0e960c2c34f809d135e231c3f1824b017604cc1e9856b0f321ecc2c88609058607d4403430b8e3a1f9c36b83098f0e10142c741a5813a0c0200ec27b075a00d421b830906160b9c00e4125916e14944dc838f024a0d2418983e11351026628783fd0e0e0262038c23511d501ae408875b0de9013640886a30dea063c1e1401d834a0134038801d00d5226e10c884f88b2287a423c09f05c6213c416c09f13611756137882d0ba91bae15780a104a71e2c12941ff895e1baa06cc3430682131a02cc4e1114a24ac37880a50e3a1af402c877503fe1c2442386d7042209cc48a81770b1a16443d988a706b202bc44d80d8914b2294270493b932a0952452c75f0eea1af402c892b0de209cc45282730e3a26943b9849d086224ea495c92b0e39256e29080bc92771f0439e492b8d7a2a2c5034847908e1792494c61f0969249639a849f129107fe05281fe81df0a2c077828e91d329dc40e464d8f661fc413088e911c50af602682bc8adf15e42b7435f93ea274c26142ef898e131425489f482f31934305417585de10a2090c35b06be02f2077c12101dd05b6255823502ea0b5c3d8816b08e216340b681790f6604744a4851f06b20a1414180791231193e213864e8adf15bc30548278862209a323c0690c8d247e050827304ad246e17589d09227065c0a980af123e10b2483c9a704bd21360c6884c918f0274448c9c90589216e10b82c8872312ac53d835881131fc43d982f5072202bc044452d8dea1b6c11a81748a030bd4448808984c214cc438405980b20eb43ba405980b21c7434f877507461da435e875f0cb21cbc3a585010eee0f5429186010a5a04cc095861f0c52026c04487b30b2a231c42d823f09dd14061da875f07461da41ad85010de209cc39e86bd0cb61f0436b8813000d140639e86bd0a021d7a473c1330591235e4c586ca83ff09cc0ff479d813a1e7a291c7c30c01147e009801504c9016602c83ad09c5016607985230d7a1c743af877507461da41ad80590eee147c37880a104ae25d4144c21101a501661da83a30ed2030c02c82890de101663af873d0d7a19643a580f3151605ec16d84230bd617d43d985950aba182c30482c911aa02ec0ca80588f1f10bc0c8841d0f3a18222ccc5990d51148e24d87748a3f08d424f8a09092d109619584248a2708f4255851088fb1eec3d98197110e1e4c0a9878f047e090408c847d017a147c291851309d52336365898b04b5011e08684bb0672011a463c25f04c202e452047c185b608440bb87c10585230e0c6881c8f271ecc3f8895a8a27144c10e80088037006c01a88928037029406c825900361e4a45bc7170939097623a825c914b24a436b489989261ea2449c0a5065d223e14f86c690d318cc28d842890bf0a5c36e40118022197a42dc20d10020b1242cc4fb0db521261f8892a9063239c3b648178f5e0b122fbc4750bed062e0c585d483a7074c40e447b83ba107a116c47b0a2208b23d3c3d50f4d178e00885e2900f274c2af405980b20c02400c12b02660ff23fcc7e70e111fde36b87e780d217923edc33f12351f56009801711da195204cc0990491140604e85008a5b127c296450182f60b6c28047cd8a521b5a3d8c2d70f5f205c3d145078a0e1b723d3c09d093e23ac24a88be8f17062c40e4115822a264a3adc82d1039008601085e48eaf216c34f47538d5a1d3636d84fb0d45132626483888e5309ec5094717886610dc179470b8e3e1054407470381160c0a380c4ad0ee51bae010881c8da329d425946b794b2001a327c2f3071106c60d8830a8c1b28542e2c4df09aa1de22ddc5bb114a1e122ddc4cf09fd16ae0fc88048b3301a42c5457d86ea11a4174454982f61e9c3e7407b80f61e2a034c07b00d1004603d80108a8701ec492402180f600822a0c07b116d0c6e03d831a80db01ec03642b980f60ae209fc07b027d0ad603d82b480ab01ec02a452980f601a40034519841e0b0a283c07b00d2178a0ddc45f07b101ae03580710375141621984310d65110e221824889f701ec034881c89cf05ec38544cb920e046a240c07f012e)) (q (ReplayFast.packedGroup 6 0x1894099812b0b1e15d40a882c304a20dc4107800f0c450776010849f0d5609cc24e845500a21aac10c81dd0d2e1a2a0dbc3f90d8d004635483c300221afc19e86ab0d6a1ac431e849f036e0f0431a862f0aea18843cf836709690cf635a86b10c7a127c139866f078218d431785950c4208ce24f89730586146416284b5089a088c0968a2680230f0c0088232822b252c3fa833c8023127c1398a030d061fdc398874f043e127c16180510b1a163c22d845d0f66047431086d9096a0f2c0088115018d004600886a087870f0c354c6c314061df21e1c49f110218f435886b50d7e0f0431a862f0b2a15d42c08621107a1f8434581dd0d561e8430582c50f3e04441e141dd8d520aac0ee82548467127c10f8a030cba1d3c39886f3046a282416b823300a218a42c7847108b612d43ca83cb0f42092c38185b088fb16342c887b30f761e4c4538153111a0e0423e4029826a00a444447e382621f8a3fbc7ed0f7f1efc3f041a5846e06923d6c5290d491a5e22a8a548c870b6c24f845511de0fdc1fd8a4f04460f444fa461b907a11844f645e98bbe11644e2402f805e03722efc219138d14164a084d90e8512763608505076612721a3c415068d162e16d8455133629ba2a1c13310b50ef622c8938864f1a5c41e82950d990136155804c852b063c2894289879612d210bc0a104b1082e14d885e83bb07740efc18f0c8507762c586a8838f230c36d4021804212f415f836306221bc40ee877705361c24255801d0d020abc493869f064e0a5436b872f0e960a242c6858f0f6604743f8853b098a0244255823d12ce0a1445c887301ca0d540e381df0bbe03ec1e985a68277082c09d41dd897a0afc1b183110de2008400e8681100e0a6438480f3093e1cbc3a5823d03ba16342c787b3023a18841ac8967050a12d425980b107760f444c841dd897a0afc1b183110de2008400e8681100e0a64384823d093e0a5436b86590e960b0c16289590416085c28b85e703ba15e431788b911c6186c1aa83bd079622fa0eec49f0a8e188443981dd09650a2649382c480431dd425e82bf06c60c44378802101570c2c35e40218eea0afc25e801d0d020d8c18886f100420a5436b821105121ddc14d82af018e1a7c49382c10b1a16443d9852b131e1cf41ac80ab0bd202bc4658768851312f415f836306221bc400e868100420a5414486d687c704d42874295855a0aac403877680431dd41f18177004105be40485b6804312f415f836306221bc41f1816904b6150c3bb86d7097a0afc1f1801d0d02069c397874b00fe0a5401087ad124e2a2c1e482c9097616442c984490a5614740be816f0f6f122c23c866a852b01fc2a187770dae12f415f836307c605a400e8681034e031c11e87b70bca2a2c501877300f60a5409382c90b1a16443d9852b06b222e444b80af0fee1da23dbc23d034e1a7c4938a8b114202ac3db858d0b221da43b987b30a560d644c780af0fef046c39e47ad8a861b5c0d38a8b14061dcc010807f097a0afc00e86810d3e249c164858f0b22170c29588f1131e1da439e8985074202fa2a1c5e5057e12f400e8681100e03cc24f86d707c605a439786590e9601a4063823d0a861eb21f1c4bd057e0d8c193877705120f8a08ac23d02290f8e1f185e48a87187c2a187b3032620aa1f1c6d7097a0afc1b183270eee0f8c063801d0d02201c079849f06221bc439786590e9605540c6823d0a861eb630084b307a20f2c3d6858d0f66047408ac11506b11eb622482c304121a3e0b381ec8a8708f424f861f0c521ecc08e87f10b2a0d6431c896710e60a1447184c312aa01e4143c441077e0a1a1f1c2bf097a0d8c1938777051212f415f8363003a1a0419387770fee201a0e8c4a712e1041e15f84bd09c501ee08383e300f6150c0e881f08c8f0a64528458b831a162a2d4c9ad143507de0fa81f71465121e04a848687f3191c3474327913622943ba83f9064e1eb410c8131058a16343f8811d0f6609c40d38a31053616a24b7c0b7111516a638484ab047a20ac4b3887301561fa44a38285098a0714072819d06aa16a42a847ad84e21eb436b43278d7a04c4545832687f31dd4452869f055e0c2c1fc889a9197046c3b943f98d7a2a2c397874b064e04d409682c30b1a163c2c887b3114e25fc0d581af12de065451d43278cb21cbc3a582c90b1a163c2c887b30fe220bc29588a712fe06ac0d7893f032a064c013866b145225bc042850f10e213bc1fc841f08460c9c2d846178c2e0d5230dc095010a03141308265092608fc26181fd0c3513c627888ca8b33166434549958b86232a4c9c9a312dd262e0aa881c9257228435148b78f16096a452c3110de1226e00e8680904b280c20a86828b7f116c4fa45098a1216fa188c3110e39202605884f686230c443af413b88a604ea403c69f124e1f8e1ea8522890f008c06843118622007434080970eee127c3cf856b0f321fc42c8862509860b0c243848286230c443af47578b360b92383c1810ad9160e48087990b221e1a188c01d0d02025c32c872f0e96160c18887091202251425582370ad615cc09a812d023a1fc43e38285128e13141df851706be179c1aa82e11049160e34f8927118d0c4607984af0622025c10c87870b1a163c3f887950b86248424a887114d62022212c491094e2542192c3250849) (q (ReplayFast.packedGroup 6 0x8e200ac9830add004600a8151018e12ac00880890dee24042b587f10fd204043be40118022008407386650eaa1a1c37b83b304f60694509877c81cf12ac008802108aa061c259861f0c5204743f885950aea238c16182c50226088c0bc87c5046e022c04e8285026e0efc07385310a7d05e633986f307661ca20a8c015002200840a883830cca1cd43aa86f703ce1df421982350202124425384a9036a1d0c1d789410362089c4c684c70ede18d42c08178844f0fd41fc85ad0edd06c623784bf131a1dbc17a85ad11b610240d841b5846a025c16d8315108e17042e585c70f6615d43d28261049a10740588173044d040611a8011086600840808743075e06d431a8581117205e43b741b5846a025c26184c508e20fd42d6876f06b602dc45c89af0af2170c4a84101846a1d5439a866505fa0b6c1e184c3098a11bc1fa8101036a0f8c2bc856f11721dba1f1c7950b86112a0dac1b5093104063c7810105ee28b42b741e7812e1d5439a8665004211d411a83e303ce263426386350c660f0c2ba85810a3609344d88261085205cc05889b483cf12a42538491046a11d421380970eaa1cd433283f507f212643b781e705fa0e2c2b5858d0b8217ac301824d084a026422b841b09d217641b84425883a122c24482e1044616e21c5c7b30bee246c13041e78e860bcc18a838b03ce17021fcc235012e02dc45c89af0af2170c21243e3846a1d5439a8665078218d431983c30b02146c3a18261117210a41d780af11ee1dba1e1c2db0c6a18bc2ba85c3105e0c5420e849508950e0e0448150867f04b41f14089830e115424f80210906187c31487f10b2a15d44a584c311c60b0c162847907ea088c0968989067e0d1c2e686450dce1f6c1d780890f1a1bba1a3c23512410cfe32e87310de60c9e43d8921030a05cc30989f7009227520a8c01102a209ec34386370cfa19cc24f8455046a120c475823882a3004401081510cca1cd43aa86870dee0ecc509877d04ba1b742f186a5013a09142e586350782124c24884a70952092c3cc859105860b14111820f0256201417083d306e109162ca8575013105460c38455093e004401084830c3e17343f8894b02a2284c1d9839d0faa19cc3d3823882a3127c22a84830c3e1fc44a5865d0de601c411c4015802a00440108245018e12ac0088271053a05443be8a1309320c5e11e81b586b629920a8c0c709560044138802108aa14bc30f86290c4a1ecc3f885950bde252c26188e3058608240a88327031e262419f8437062e06d219fc3470e7d0c9e10c82bf13de19044a08a130d9a0e7432186d4853b031c255827108ea1fa431a862f0c661654310851d1142177c29786dd0d4a0aac5284245936e09c415f8245053a250422d429d936e09c414e86470dba1df43528219142604c4048896f09310a764db849f08aa2624366821900a109164db827108ea09141fc8525053a1b743b786a5043204c4048896e853b11d415f849f143a0a7436a8a110d190916138864705320a742d44015802200841c180c7002a12ac0088271004209141d9885514261cfc3be874f0cba1154241869704710916255801104e2008434386370cfa0f0c341823912821a5c33d4015802200843c887e90c66146c317862108ea12ac00882710856091400a83c3067e1d0c41d8326867f09c425587e90c5e18841e186330a3610a419f851d08ea177c41786350b02165416d8213118a108c22a81690dba144c352862b058a083c095835912b620021e1c52f0d0d0e0e3c889b704e20e0c1e1850d14260afc1fc845b8efa27bc22a845a87f30fe43a186cd043228721fcc3f90d4a186c346445b80a21df21fcc4750bd21b7424f869687871a1c33d861b0ce10e0e1d9868713d619ea191c5811171084e1e085f9115d00b60bb821108b224542c785910b26159c453851d042607940d7848f007a0c8c01685090401004601084d900210d9e30f86290fe216544718955041a0fec1fe434394fa15aa1a0c33f06860d041c1433d847a2992167c3fd0f66153445c8265047e0672105c7eb06b104560898300809304b44b64011809200443618115043e0b0c2c888a70b1a1fc408e87b30e6a19944b5820b059e031c255823d12ce20ac1ac8285098a064c0588908859f082c35285590a0d082e2c9851d043e24f42c888a712d614ac2c687b30eaa1cd43328021026202444c78743075e082c22b82cf092612a4130825f0b6202c40c984ee859f1644295858d0fe21ecc3aa87350cca130c262847907ea02243b780b711720fec4b1420b8b22229c4b585930a3a14ac2c7882f0eaa1cd44b287b6822b012436186871416008402487550e6a199436180110dee09cc2828115018e05f611e84ab043e0b0c2c6858f0b261ecc08e87f1105e147449e882b0c720d641418285098613140c9894f077e01e40be845708b213e20bec89d091e05f41a9834f08e5045613987c10dba082c2f040498022045444084270fc61ad431e849f08aa12cc30f86290f6604743f8859509860b0c16284790432088c09680490aa21664063882b047a094614181dd82b606720a8c2cf0839045624f81510d6a087c08a41518022220431e866f03ba05444f18239893e187c31487f10b2a130c47182c3058a11e408982230601054624f809d07aa23ac3f08523103e125411c823b0c52) (ReplayFast.packedGroup 6 0x741d9816d0d7217545098761030e1d9414d82ad0d5a1b4c4fd83bc82db12f415f801d1102059e26c876482c3000433f8685121a05840b3866f1426061c3414167910224320b0c3a70d01051625e83a900b104de4a0832e805b0cac4c84017893e2672000c0170022051401686ad0cc21d4448089450956160c11b856b026204b408e87f110e60a144a384c3098a0efc19f84710001005e00b8136828b051400b802d00221bd4351809709f6082c36d4145805a024400b8137002205142c6858f0fe21e54125849306290516450802c826f004437a41138dfa12ac24640958f0e2582026c44702ce1062023c2af0975009602487b3023a00862a6809a802f005c0088934802f013400880170ef600b43a887330cc212bc01086ad047a12ac3f486350c5e16542c085c3044e0d644b3882b0332066c1a5850f012a165c1718511052a0dcc1ae845707b5008602680110042005c35183ed055e1dec23a84bb08921d3410c893708921a8c15787510e660f0423a848b006218140b485c3008e096a00bc011002e0dfc016809102621dec23a87510e6619840898223041e058431a86330a06146c09b80d1016a02c428785170b4205d43bd87330cc200940a2842a82c311d401683c1098e124c2548161016a185a0b0c577026d044e0168091026211d40d882c9016a16342c787f10b860f042638491094e12a44ae85dd1005005e0088021005a044c36087510e661984026876d016e0584213816d0d460fb40be86ad047a0d644c685790afe1ecc2bd83f707f620bc2a2858d0c6223b411389470666005c22b88c482fb1a8c15784af097a12ec2248205116e1db405b835b0ea21ccc03f881d034205f421a842f05d60e1c2e785d10b8618c41268a6d098905f63b688cf0e8105b601680b706b604c404881b1026e0e14111820f0a4e0fec1674161802200b43b680b70ef605840f386ac82c301340088021005a02dc3bd84750242149c09b86a307da0abc2f584bb089223ec0268011004200b405b877b08ea048429381370d460fb415784bb089217043a8873300fe1d341268219143d04863d987f1134e22e2089c0110785011e03f824c805b01340168047022604842c6858f023a1fc43ca80110d0a1a8c36082e906be1bd2090c04d008e0044016811300d503ee07d830080d71a8c3c3812100d60b14161851900be0452090c2b105860b1436786c90c82088c107823d09560c041c183548227011c016804d00221a8c150806b09f60c2436d4047808e00b4026801100421ab434286a3047a12ac0a183ed05ae163408e87f1098605b415780a10fe5011e0168021009a004425e804681f704444a680bd89260982023c2bf0d0a1a8c02384fb0a59011e15083ed02860284023828b0976096c27d81d302c2075a023c2a1014212ec086825b021207a407582bd008d01e611e84ab06b2251c04d894f0aa213d41428079017903663d9811d0fe2147c06c88010a9a1fa404dc23d09560944415402d8242004435686610e661d4411e84ab005a044c2c6858f0f6604743f8853b10560d641418285128e1fa4261815b00f21104072819d0a96153440a84eb0b4e20040e4803d07a6026c07d4113805a0044026878905860b1408986f5055a01aa0b6c01102da1bd2016c1210d5a12ac10f82c30b1a1fc42618011047a04741418441050a1ecc1ac80791056064c2c7816b0ea21ccc330817d005a07242b0897f09dd0486090858f0f2a1e74008804d0dea0a6c03583c3940629720e1c7f10f6611e40ca890682430f0c16182c505ae044e095820f0446027400886610ea208d44d7879f1002143c28b856b0ae215d4290854d0bce1ecc3d281210c121fc43a88733022606740ab81c30952125a1e1c04d00220b0c10f8219046601aa089c7b308ea044c1e0406b8d8201ac342435f8116004435686610e6612ac11b87c50f4613141418285013e05641af435581b21b243208354822b0b1435686610ea204521aac4ab06a904561808115095608dc26283838fbe26021afc11712110d562628115858a0b0c02f811486870adc21e433381b20d7a126c49f049904961cc812480f70ac403d42e984de1baa00bc0170fb50a1e14b884c84770ccc17442338536223a105c7870b1e1e544e0408b811608ec125413782620244065404d809a082a089c4c70bee124c254826107020d52026c011009a0a1c1198011093e187c31487f10b2a238c26182c5022611e409b42878022013411987510cc21ccc044c0890c5108ce53a8482826f1d443308733026e18a2113c13513a9013602687e301a6089c0d380110e6619843a883430d5a08f429b812d026a08cc3d9811d050e20ac0ad88728467163430f8232850f08f424f87b3023a1fc41ac828510e6238c261894701620a1a1a1c0d300220134193c7e30e990a5651783c0809b089c0088327009908e6137829481a70864069404d8cc21d443428239009a20f436d404d8d46013437a4327893e00443f0861f0fe20c561e08a5c849b129c254849109e1089e105801111021b02105c0110f01079e10587e8836b21e41ac40118042136400841b18262024444541a586861e7a0a8c7b30fe20994261819108de27c209bc5950aea0c9a080c49f08aa120c30f87f1129618a431b86790111039e24f84550906187c3f8894b0c5219743988089848a))))) (q (q (q (ReplayFast.packedGroup 6 0x1640b086f5068608d43b680010ec60e54326856b0b1a1e843cf82c5058606140b980c5025a04d40fb89f682c301643c0819903361d8c0b0819f94ea276a0cdc059064e1e020ccc059076a04c43518299107a18942f784610c36107c3b181690fb902660c0809881b305dc06c41618db604c40b0402d82ea08dc24f858d129200b20bec3a7017d05d6098808f126100b611b849f0b1a163c08e87f10f2a188414288e30f8a120c2078117077e020c01640bb816e02ea0a6c2c3058a086409881b681771ecc2e680ba815b27fc1818083120500960568777015a05343618025002a0164014818502e605d435687350eaa054435283e90a6e04b409a81790ad61ecc3f8860b128e0d2a0bcc6650e6a1d543e289f7090211e428c81210b1905d60568025002a0534361802903021b7402c81678cce1eb40a8c131011e2242014c3a700b200a435684ab046e1e8c2b587b3117229f43b740298cce00a43528019000d053601280ad0e86005425e82bf09c20164015817b11621a941f483a709cd04fe3e286ac815b0054056839914b20164061811585f228da056c115004a005405680588173127c3a5876901720d0a056c49f015a02e41a1894b0c6a08d419140b985a608d453240ad815a06140b982f7093e1aec3a4872d0caa11540c3804909061dac277861f01620542056c49f005202b409f823506861e844a4856a815b127c1b187490e5a08d43d084430ad615c405687a5064a02e209fc94b0e920d0431a849513e5045618e8024805304c404788430589009602c80c3002a00a40128a3710ce0bca07dc7f10f660e42014c0250e861bdc00a80590ede00a436182710eee0e9c509877d05da10a410985ff09260c8a014c02500b21d0c3b780b70cca1cd43aa821f0051039e11d8376805300ac515819505860534014858d0b220cfc3d988a712d6264a06cc211114502ee51c88b880a30e6403486b6804b005402c84bd057e220401284e1018628dc17983990176284c13884550c8a1b9437486e7090601444ed861f0c4a083c32685ef067e268c16f841c804b220400a805905ee061c01280d5857e12f42704025893e034c01286ef0de602dc0a8861f0a5d00961d38271142611544ed81310049034e1d380bb8d5611544ed813114461a2a012ca230d41005602c84bd057e009418880110ca21d1c395876506861d741ce80150f3e1e84041809302e613bc024c45500a2276c1078048802b15ac3ca8014817312543d48443089e0ee41ec409b80221bb204cc4610e1d009603c81a700b2004437686510e8e1d9424f845501a61b4c4db86ad053a14bc02889db0c3e083c0124089816e1ecc09088f504c901e6008876500df220435c406b815e20c202cc06b00de1a1402c86f5097a0afc00e80e70752198c03c8089103a21bc360803503021b6c04c86ad01361dec21a80bb033e082409f82c30b1a163c3d9879506b203543cf409b80b201bc37a84bd0d0a039c044806b03021b6c04c86ad0ea2198439987e90c5618d4111820f0b2a091408a4099857e00741d483e70ea2198439981ff07fe1a8c22482450bea206203cc06b00de1a1402c86f5097a0afc00e80e707521d44330873310de06040c281730db602241f3857d10921a8c1ff86ad048a18d43f4894701321ecc08e835900f2026c05c895e813315ac2c68098811301bc02c86f50ea21984399878114ea0222035c05900de1bd40b381a701f605d435687a3102e15ac3cc87f10b22251c06c806a82eb03ec02c806f0dea039c25e82bf0d0a00741f387a10ae21e643d285910f0e1b6c14f886482cf01bc40e86c100de280c34e414590ee1dea07dc05900de1bd43a886610e661e0424f82350f42110c2b587990f2a1ecc3f885910c4a03ec30484c3058a120c099812b079e0f5c0fe897a81f7163c2bc862f05860b14304805f03ea03ea073c06f01bb00043b1406f81ce016406e816702ea12f415f801d028a05f423684d90efa12f415f801d02f20afc23a86650e6a1d5413d86a5048a17fc31a8429098e0bac1fa89b90ede22bc1c087430c2a10dc03f806e82fb016406e817501ce12f415f801d141621020bcc0a30ffd039e02c80dd02ce05d40bc846d030e039a0bcc05901ba05d40bc86b50c7a1ac422a80898112120a0bcc31d02eb0afc25e801d02ea136437b417582da061c0bc416d91021aaa0b3c0dd00220afc25e8145003a059c00881870ec2220439486b8828b0ecc00e40dd80b2037448641018e2e02fa06bc49f01ae29f41e4892881bb040433940d7893e192403f81a480b30afc000805901ae1d8c342826f1016051406e416191d21a8a09bca63110d037625e82bf003a029444080dc81af09cc138866f104a176a02cc001097a0afc0b080590ec6029400e83a901ae03763fe878081af058400080590ec6035c25e82bf003a0ea405280dd0d81035e02c82bf02c200043b180a5097a00741d487510cc21ccc06b877b06f20f741f2841281af127c23e820d05860b1410e812701ae02bc0a985790af61884318844d096612d4471894d08be0edc402405982c212f415f816d00b204dc00e83ad014a136406e86c2826f12f415f801d026e0eb405280dd86f20c3420680dc826f061c05283ad026e1afa02cc16102da12f415f81a7110201641d680a509b2280c09b877c82db00040b084bd057e) (ReplayFast.packedGroup 6 0x8612d802104ad01ae31280190cc21d442c8862500d5025600c879a80df1644312806e80f302dc0f9406f803201ae2268049100a27e44a9405384e2285a01fc3d100a5002e0f181e1001600fa02cc77511fe1db2029c465097101261e88a0e8033128c14440158486071443940118022108c51a841c80230f2c4bb40018022006400a800107ce041a014c23d10e5000600887750052004402c8019002a00041d284bb00a61bd411a81510d460c2436d846708d213ec17d86ad139e12ac03f824b0c2a15ac05b87b30fe201240dd4053803200a400a8001002212ec1d280590cc6014c36d846708d20bec51180070d4604c4162858d0f661fc4035876d009210043bd83c109260e2a035c12108ea1a72029c0110cc6086416185930a3a04540a240498a021db2014c01100921bd402c802902a21a8a024c0110eea000400a83a50022006414d86ad047a12ac15786a300b222842c687b30fe20d6445c806b098900a600c801105420ac4356819b0db5006600880190ee900860c7827e803300443c080590032014c37a401980221e040008015074a016451186a30262067a00ac0dd0023016400080c3009200441d08855002a006426c8a3705d60bd4378877310d201e200cc0d50002012400880150742296442a837f00b2030c0be82eb05ea008406b81510efa1a941f480070bee120400c856b027d008637b81870de50056024801100020e8442a82bf036e0052008c0010022008426c80490756215402c87690de202dc30587b30b1a089c2bc8795058a18543d08519025a020c049861c80430164000804900220eac42a806f004208d40a880530ede00a435288b902e606140c083e90af21ecc36e87950b1a059c11386ad12b205e2029c235093e1154297805313b6187c314812d0f6624942ca85750f52147c20240218092000400883ab10aa008203cc4d9095e012402c81250fd20e8c356406f8eee02e43784011836202540cc80110eba1cac3a38049000201641d7834310aa026a024c06f0d7a00040248059018601bc03c8a3705ea02b2024c00100f20eac02c80c3057e034c13e8653009201e4069806f0d7a016454587730de20974064817b0dae11243d8856d0d5a1a7c1f883fe81a701bc35e800100f20eac024884b00b201bc49387690cb21cbc3a58a8b02ea0b22056ca030ee501e60cc806f89b2012603780010092132c354406f81aa00040248059018601bc0a682f502f90126069877701a61af403c800101a602b41d586f102f6016402482250c01034e02c80790002030c15f827d128205b203cc4bd057e138402c8079048e069406986c2834b016444087550e6a19943b7821f058605d62c685910b261ecc3f881210386229c28e88b908e225ac11f8871048213bc1fb83fb07fa16c422b835082db1aa40a6c881030e1afa037c01100dd045623a85de815b12f415f83110135012624f861f0fe2252c31485750d7a1da432c872f00910256008876480a7127c4a585b30c5d0126056836680431bdc24f86450dd20164297861f0c521ecc08e859502da069c0c3814d0a32012401086ac804b16cc2c74001897a014c15f8025012a000408a81d709c5000602980010dea06940ba86ac834b014c00086f500b2009415086a3053e069436d400180a6041c02981d3004a00043b1809503af0e541f3837511ba0cc425d41d380a6198c0038053004a0abc351829b0d5a0164450858d0fe21fa434e41bb87821dea0bac23709560164029802502ea1a8c15886db03021e8c2b585710f3204743d28591050611ec161419b83021ebc3c3409580a61d0402c876d016e025452e41658d4604d63c58164812b084c2488094822b0374029c059018606ec08a8052824b054434f405380a601640cd84ad0e7a1da405b86f10ee6182c4d588ae812b0bb42fe88ae80a706ec09a8025097a09c426c8125004a04d426c805900a61ab439e84d905ee09c40e984330ed202242c688a1012a0c2a0e9c4ab03a6204c2da82130cbd074e25586d70432213c3b9405389b2014a0dbc01109b206da0ddc19b033106be222828e826b016409a819b018606bc08ac39914b204520d7c0010ebd066e26c8024826b009402c81350d5a066c00881af0d661b9c39d817b0e7a0e9c38641b7897a0c4437641af8336136435e802b0de2087c2ab82d68337066c26c873c8337136435e84d9036200ac0cd81b702d2087c0d785530ed21ecc11e88b8836f029c157825a833700ac493821f121622220ccc0110ebd04d60d881b709b21cf40cc86bd043e00ac0cd83f10976112437881bb025a04d43b486590e5e05ec46a85530aaa229c3f8882f0c0e1b8449f848b05b211e447c82ee837700ac10f89fc8337066c37841998542249c0cc819b0d7906660cc8232836f136439e829b0362136435e8a8b0ed200ac05b8889024e249c1f880a70246043424d80e68363004431641a584321c1a0cdc21f0056249c4fe41998d5600ac06c4161912e121c04284f6805b0f2c1ae88be804b00943ba80250f021d44330873300b2058435680010ec600b437a823d033622e43b6839501f606620cdc49f0af21ecc2bd85470c4216343188285089a120c30088a111c60efc0dd402d805a0b144ac82c3026a11542f8820f090606140b986910c510666511858d125505860128781093e1d043a886610e66)) (q (ReplayFast.packedGroup 6 0x18842c68249089a146419b409589a60162009c095002602dc3a4872d0179035e30a8013016e02d43b787490e5a037203cc05301ae014402c84d30d3e023c03c40f988aa0dea03cc92700f21da206bc0ab00b2134c3f3405180a6016406b84bd09a6014435685bb0e5e1d2c32c84a5017a04b406e807f018a192430583c913ad014602c80d709a6014c0558051024902ee1cc80ba80a7016427f805901ae02ac07c84d30de2014c493876902030b1405b806e81f3030c1cc84d30de202ee13881010e09016648887810d8202ac05d80090ec61ccc3a88661026204b4351877500b213ec35684a5047a058c37a80dd0c16024c04185790f2a151c31087a1050a0a0c2078159077613b205dc781057e139400480bb058903a611b84a50b0e04742c6861f058612cc30c83610a29037611b84a50f8a02c42b58799023a1644312828505860cec25940bd846e1294162858d0b1e04743ca862105060a143e287a3081e12cc0ac843f00ee0eec04985fa8173023c3cf40b1881e1f243e240ab81560bfc36040ab8156133c48880ab815602f406e84ff01d204c405c827101ae117409882190596163c310858d0b9a20dc26980b10e0a1da405b80ac81631cf40618717086628dc3b9852f0ed20bb405840d7897a035a06ec4d30d3d02f605586db0d461e04098800904320b2c3ba80bb80b201ba056c2c50b1a163c3d98621017a12ca055c0ab099e2444055c0ab01760bfc06e80ad01d3134c36b40ad801202b426986f101d21e1c06289c881771dd43c086db01761ab411e800900b2098425285790f66151c310858d0fa502ee360878101761b6a074c7b50f0d02ee0048763026a1bd4033c23500cd02ae05586ad0176037635684d30eee221436b40d78012203205dc0090ec61dd411e805907d20b1404a858d0dea1ecc05388b90eda0e541bc40ab81560bfc00480ad0173134c3bb86f10e5e1d2c32c86d708ba08643fd82cb0b1e164c3ca86210a3a1e843cf844d096605c40bf808309461e6c190848e816302dc52440ad853209c412a81230315019e230806680f301e43cf40ab8d8200243ba80590ec604d437a80958f6a0b1202cc763015e02dc3b68395104500b60c286fe80130004004877900020024016877100b20adc37c4059801200043c185bb0012000402c86c5005a1dc439b875905ae16342c785910c4214ac4538019009211342d385b70b3a1ecc05b80bb0156054c1784059801200043c185bb001200043c18271005a1dc40048001017202b438889ad0dbd00b602c800900021be43c1802d09b21e12016c3470f3216444e180b50012000439b87590cd200b202cc00900021e0c39b87590cd216ec02c80b1012a1b12055c21f00021cdc3ac8669005625a405581ac81630e7442a8a250e89025600480010e6e1d6433482d708aa01642c7806f12ca10744be862101620b8422680948157065419f816080b317d42f785950c4a0162037c58d0b1e1ecc3108261092614ba035c0010b750026055806f0012024409884cf00d61dda06ac091125902ae269806e80d70f54162806b132a163a037c06f0011026e0ac828280df244409887510e661e041ea82c500d616342c784930942128c25287b30a761884130809b009202d4058853901d101ae3df82c48017133c48840098012002c267877480171344004c0090eee134c3c040098012002c26986f10e5e1d2c32c89c3068e02d43cc8591005b1464037400b8dea00b44e18799016a1644005402d868e1bd2005c6f50e660d1c28c879900d5002600484ff001500260558009005a1a5431d8699016e0b5c2c6858f0b221ecc310852b1172099422680490032090411f81950b62169c277833f090d00b6004800b005a02e432d80c7015a1f32069c45511050026055800b005a1da40d3872f0e962a2c00482c3084e16342c785910f6618842c2844d009200642d8859f05a2248c39e8985074210c41c780af04ca0644264842e8013069c397874b0cb22a2c3b982c3032e16342c785910f6618844538887089a012400c8009048208fc3cd40c9910e26ac44640ab815600b434f40b9894a0c5a056c21908ba0b0c2c6858f0f66188451088b8815702ac14c86ad005a22144ba40ab801602ac016c4d30017002c0168780807f1f0c259402d8d460a6415586db110a1ab2005c78100160d6c01684a5067900b633087330ea21ab401f8905015a00b424988b90af21ecc310858d00b100b601684b2815b11743a9402d8c5200b42ca8226805b02dc000861f0c521ecc2ca88b904ca0b14161823f025a07d419f85171452179c0168344807f198439987510bae173c2ca8621058a0b0c09680ad0e99002e3c0800b094a1d4439986610d461db43ba823d0806221436d803f01720474142828301be293417d843b0192163c31086d0819319843a882c50a320cfc40a898b039102e62c6861f00b30b0c4ac8058807f12941f580430da2187c314811d0b2a0a1444a82c480171ab401f87810cc61d4439986610572015c3a6821908ba0b0c2c6858f0f66159c31080190092113425985b70926142c130825f001602d42d5403f8d460a34075828b14b600fc3c44059809200644fc403f8b1e159c31087810ea21ccc36d803f0032114c2db850b0cc606fc02c82030432117402a8057001502b601f80190275026e098809101f1) (q (ReplayFast.packedGroup 6 0x786200800c83af0f7c00641d387ba00320e2c3950019070e1cf800c836f0e6c00641b1876200320d6c3570019068e205800c833f100c006419b880e00320c7c3eb001906161f4800c8287050c0064147828e00320b7c3a90019052e26f800c8293135c0064145873a0032090c3a7001904660a4800c822b134c006410f89ba0032063c3a5001901de03b800c811f0ecc00640778ea2134c26f875900021c52037c4d9001b00340a240638f7621d40c0400d801a1af42a4819e80af00943f6402f906628f2006c775001a031c25e860c801b1de40cf802f0e1201dc0ec872f0cb2015c378800d13c6067a006c237094a187c006862880af01dc063871d0bca09a415185a2805f1dd403b80c70e3a0a4c2f2819b021e062411581cf106a018c03786f1018e1c7403b8293021e1a7c115819f0e5e196413b82cd0c1a065424f805700e21d7c08a807f011e1a041d6802e822b127c3cf86150ad61e643f88625098a130c1e784b3023216fa087c07701e6068c03b80c70e3a0aa408786f104d224ea087c19f021e047430f81210f2d043e0cf81210f2e187c31487b30fe215d43e287a30eea08dc03b80c703b21cbc32c80750c19031e087814b0eea1a7c0b780c70de206c4340819f0e961cbc32c83ad08aa04540c28173031e0914314418f833e11543a5872f0cb211341e7836f096612e43cd84930792021c12585710f4a26fc51e416f818e1bc40cf875f024205bc34f818f0c5215d43ce416f8296043a090c455033d043e384877500de1bc40cf81b10e961cbc32c8120807f1294441813b007e043c055412188aa0482016c24b0492021c016414b8fce01de03b8144818b0c7c17280c5040100be0a5802e828b1bc4063c06f0ee901de36b8067033d01be037868104e6031c12a806f0d02031c083875f061609cc0cf81690bca247c12b85a30d3e01fc36b83d508c205bc39e81450be201da0b7c2db084217cc2f787c70c4a23cc1b8410784e622b2063c5e502c601bc3408273018e1af45008259014a1d7c0cf80a10d3e0f543af806f0d02067c41484550e7a03564cf88c4818f01bc3408273018e1d7c05280d504b1031e0cf8455020e18942f787d70dae0a5c0b780c6820f067c08384b882df067c4ba83d513b9041e521822c81ab067c0b485f1140201de0cf85c90bea157435e83e10c1901be037875f00121c7413680d5033e041c24f807702de24ec36b416f81aa067c00b810680ef01dc0cf410780de1d7c00485c50e3901de15282a30d3e1b5c1ea807681ab1af40838779033e127c037875f00121c740d6869f04da05bc292876901aa171c3d281b70546294c23086d6836f1c74136819f04aa05a42e441ad854a0c2a0b7c7790ebe067c4f5873c820f01bc3af800909aa1c72037c70100de1de4000871d04da041c3de81b70dad041e23a819f08aa000438e86bd06160a4424180c70c3e1fc4083406f8e02135438e81ad00de1af20aac21f08aa1fb43fd858f0b220f5c4178621114e1074308896b0ead01be4d286d70e3a179410f819f0cb21cbc3a5815514ee1a7c49382c50b1e164431088a7079e11341b7806f12d605ba0ddc271031506de151893a836300040d68778833f067c3ba41ad834e01420d4c177122d02fe0b680be825b005409641a591c218220d1c7f90d3d06861a98450833f16ec00089e6816702cc066419b84562392077c1cf00d203ba002c0050a5106060028180833300142a0406d800a01b20cbc005057100de0028036832b001415a4055800a01520c7c3d50971001e002800682af0f5404e8157049e15cc3cc88d082af124c24a88c0800b00140ab85e4809b109c0264145904e0512044c0890289062e5098144830321dc0a2417f88da05120bec3930289046e08d814482f320fc0a24175834605120b8c1a1028905b617a814482cf11fc0a24163882a05120b0c43502890566198833506e9055e331815709be192a0abc0050cc6000426985ae81eb03d4067400d823a1fc42ba800c828b1dec3b984df09a6051203ac4ab00e9054e11b84ab001b0924006824a82a300b42d8414d928618a203ec0e300f904be097855a828b1dfc000871e827f0b6c22a8a0482770a143f284b2803b136c00e40f1878a03c209ac5c10f662a0a096c4ab050a21cc07080e3119101de3eb846110710036041800d10e60a14261844102b201dc48c4075810600341ac882b10e6130c03a8157123904962a486ae824711341e7836f100a27e44734121846a1294441852f0c3e18a408e8595048a260405582c4822f118c0f283290841045644c8a44820f12ac26140f9832e03e2074c4d9099e03a207cc4970b02098a074c3110e49037606e8719014a0eb400e80f90e45037606e88290d5e0074391871d104e1c7c26987250be2287423a89e303521fba00ec4cf09b2007206ec71d01ba136439140dd8e26037438e84d30e4a09cc24f8a4b0b15037638e80a10d260b6c269872509b21c8c1ea80d78c02115445940c58b3616f205ec285022e1312055c223041e0c0204ac3cf05860b1409589f8812700043b380090d11020e14181fb098501e62f783cc80b30d3c1a9833280a708d443f405180b2133c009c01305fe0162009c0530156076402880790d5a08d404a8777094a004c06b812d0126020c062872f0e9619643b4860b01d215e43d982830f2a) (ReplayFast.packedGroup 6 0x11341e7836f00ed0066334873701661be400c8073820a18a2030c5910c4a00661b78094800b02cc37c804900321c440338004803300643b381850f06183405986f90092048439b8669094a0de403f80a301621e7c30a86890ad61e6405a811d0b22189443182c30f2e0eec03940498b761e0a00cc7830b761e0c30680b30df2063c39b86690032163c0558519023204ac463401981661be411a87370cd21e54310879f0492022c0248019089a027c03040ab81661be42c78579058a02ac088860a8157163c33480ab058504663ce87c90245041e0c2808081ab046404040cb83a603ba05dc005010102ce3c1860d0f0602ec362802500de1e14054c4c10cad02963e886ac812707f40d240818d46052c3498001022a1a9a031c081016500f613f803c80af1a1c0048764807b08cc0034037843e28fa012c11500de052c01286ad007a1c94391849f006e1c64090845500ae12c41e4837503020b5414a405784161abc031861e806f01bc0a5803d0e460094356822300ae126c4668725041607fc06e80370d260f5424f86af08aa294c258871b0c3e18943dd85ef10ea289405f871280af052c01e8363004a1ab406e822304ae00dc054403d804a1ab41118001007a0d8c0498273019500f601286ad04160004362806f0f0a1cdc01e82230ece048406a81070d4e1a243f685910a56115409c837b0056234a012c06f004a046c000878501761b1425281450ece029406a868900ae1a9a0a2c14b023601bc000878501761b1410f803d004a00dc35383d510d9046e037814b0e461c9424f852f029608f439281ff0c3e18943d987f10b0a0d6445c8967128e1fa4057871b0236051438981d703761c6435781a185b60682012c14b004a235c12c849b00de052c01287230e4a127c0ff84550a5e214c0da83f5015e02dc29a402580de000401e878501761b14252821f004a0b020ebc0fb0e4903560c280a703ad00f606a803c828f051c01e40ef81de00f2119c5a3007908c6487803c845f21ac01e422d857600f20ccc199007908ae430803c844f206c01e4041808200f20e7c1cf00790896115803c83b3076411841f183e200f20f7c1ef0079010e021803c83db07b401e4223852e00f20c4c189007906360c6803c843b08bc01e4217855600f2109c2a30079083e4d6803c841b0a1c01e420b936e00f20e6c1cd007907f60fe860883d707ac01e4205855a00f2101c5790f2a1e72010c02100790016002803c8403183c3b641ff81ba19da0fdc1f30de9035e16d80d683ef20bc51241a1805616240d0830483eb0a4c01e402f86b60b6c017836a83e7052c371800110b907a63cc86250f2d03ee0e280fa82f305b4299411f823e05e2074c54d01d101d603a87a280c305cc085405f80be0182006c3f5001904b6120854e807b1b6c08a814b0dbe0004365403b807a00ec11e812c83c71b04134875a83c327844f141cb88c2294a0d1c5710f4a10720b1c455094a22d206dc0350362036a09ec1b111f9035609e8689012604c406a86a6827b09cc2dd855f052e1c4425282ab0d4e16bc0c68259014a1d9c3f086290b2a02ec16b86c481ab29dc00340cb8abe1b7a05dc16301aa1a240e581a30ece1e0c05d877103c21c444db80cb027a0b2a065c0d50d12068c3b380bb0ee202dc13888370396164429580cb00fe048419741e1847a23620e5c1a30ece072c35380a7030a1e0c0ebc12106f1072e06a86890262058a0d1c0d50d12063e00481638e4a052c3c1413f869a121418340d58f06058c3b388290e8a0fcc06a86df04720ab4353878507aa04fa06ac82904de03520b1ca0d03c5057628e87a5084203142474155847a11da0a7c141029e01520a8c4a50f9503563a285bb011e0354449876681ab03540a886a702d214342c584a50e21054606a82170d4d035622c85bb07aa03520a3c0a5108904f6000821f0432014436f407780ee054201fc077007d04e603b8154825b01dc09640ab80ee02aa091c0770245025603b8094802301dc008410b80ee1e6a082c0770489040e03b844a81ff01dc52b40fd80ee290207cc077027103c603b830e81d301dc1fe40d380ee19aa03dc0770d3501ce03b861880db01dc308406980ee0d2a026c87d0ec5011e26d80e8806f02840f482ab008e203c0c6807304aa0aac407818d006e0134390806d00f601a420b831b06720cb408580f109360032036c18f082e24ca01bc1030d5e203c03486fb031a0aac09e814700aa072c0f5806d006e058c06981a30999034e4c38724809b034c38d804d020a03f40f083c6809b034c1b1880f00d202840eb80f90e3607840eb83190626203c0c682ab02c601341e3846b01fd03e6257815c81a7203c03486fb01a61c8c252835b0d5e028433b823d016e03e40b140d380de1c8203dc163009a105c454831a80e7028402381e90556203c0398720808f02840f4800900021a240238687099e1a12023c047014200242ed80690cea0aac03d866f094a11240698a190af1034e11e888702c501ee00480730d09011e05080090bb601a433a81f3008e1a1c10480d2808f063403d804683e7028400485db031a0aac34741e98ce2002436541e7833e070c1c441e384de27620dcc171037101760b6805c8277129409d40838956020a05ec4ab01790036208800c829f053c006413d827a00320a0c1410019)))) (q (q (ReplayFast.packedGroup 6 0xc452e40658f020014000806f008e0a9c0f1401d800a0004037814b0039013e002800100de09a40274051836e02fa00ec005009a005c0268005000201bc01b801c809f02640fd404d800a000431f404b8296001400087b8808f057c0fd403d8fe21ecc140810506b100de06e81e2805f118404e814d104100b6109802503c5008611e802104cd00260fd804d0f5500160028008804f1db40fd810d0ec5008e04883d505b613f2010c283050a070402880e101d1007e10981e2803b019c0fd401b816e03d446f401382f611540ab400b804a000c3424009811e002c009800900de008c0af81fb003a1a143c08461003e0424057801a803f004c011800900de002c0af81fb003a1e04342876d016e118400dc8850d5a059409880ac8017004c004806f00360424057801d0d0a1e0400581fb003e04c453a80ac8037004c004806f003607ec01280270d0a1db400f81310201007e07580a30041006e00e802c80270024011816f003200b40fd881100350026047806f008e00240238013003e070c011801900de1e0401681fb102200bc3a08181006a00dc1ea84610432215c45d861f0c52189431387bb0b2a17bc28e841d0bbe0b8409f82eb085a0b1c2a1812b0bd900de03b80a1027900be03281c305fa193c0c0401f803e00643c0401f80de008c10c815f03f6204400c876d006e0f5442b802f0c3e18a431287410f7616542f7801f024e0b1a00fc03503620064230803d103a012c3c5804f03b206cc0de819102e2007c215813f117500f606080da806f0d6c00c8461014200dc356823d00e900de0558252802701bc00980470013002408b40138032000c3c0801303f500b600987808047008c00e86c0804f00940884023815201bc01b80f30e7204c4016807906c600f422c821102ee036416580270056008c0ae8592807b009401e82050f0103ce054806f006e115410f807911061ab407984c10b1e1fb408bc01d0d0903ce111803c80f3046c39c800b03f500de08c806f0236000c108800308c205dc44f8180805b01bc0548047006e002439c8727005a0f5442b80790c4900de079804700de02a4047801900061e04230821102ee0f5401b8857098204cc09586290c4a155430285690bde06ac08b81a90bd903ce00e808f02361e02054c08b011e02a400e8780815301bc05480f3011e01bc09081fb001615243434121805a011c083806f014603ac012837904b60df43428a75018e05a416a821f084222ac3a0402d80de0d8c004802d0d0a009408dc54903f503ce079811980320446047878081e703cc0fd800300321c8405486c081e700742a486c080eb129403a405d8f761ecc1cb891300b9032605180f3020e0df40638110808703240218072822b0ce402240e7820e071406a80e700e503ce05180f2822308ec03940ef8aca03ba086c35b026a0db2037c06f0e4104260e28065071904161fa80af02f901be037870a81e7041c1bc406f8c1a01bc3918455093e214403784830e4503c60ac89a880d301a430540b18c3e18a42ba80b081db1ecc132404581e60112040c109010103ae10b80808083010404040dd854a0202050c0a10101010e021808081930fbc04040c381da020205ac0eb010100160a48004807b009401e4021804a0082059c49f1421003e0ef800e80d700943a64019822a0062028c1f903b9000e0128002808f011c38c400b801601ac00080050a920142035c06b0f01002e0058001000902c63f8811d02a502ae14c8080808f011c3b1409b894a08dc4a44075937612ca032c19f0009003e109822503d5000e001880b04d61c8400780650ec6051c40e4065800609ac0538005001601d4356822300ca1594077881c80eb1e04001826b014e0014405807503010196001826b0e42202c032800f8446081400786ac80cb071c032400f843e003a032c00304d6029c002809b103a073c117820d03e201940cb409b800609ac053800510161ab452e807500161e0203ac23d094a01d2007c78114ea220a001c2470e661984118878114ba02ac10b808104261c8411186ad047a0554252845502c6291c297813b001e187c071811d0136000a055c1c704a901d609b80c906b60bac0f3876c80e70434040406d840620aa030c1e90f89015e11a80750f8900fe0cd8388805b015c3914013895e198439980a70e42001453a8549002600fc3568309005900fe11a879700e600fa016c721095e29d411a86610e6602ac3148859010201840368799005902ae3308733020a1d32043c283050a07240728086814f000439040a3814e020204fc0010d5d02560a586c0811f002c002408b8d82022c0a586ae81171b04023c001003b0454002401980320d8c0028001003a011c26d80dd03e5021e0788562803b0014000801d09e5012621f8918803b052c0028049010e00740f9800513c618a42ba80010f9e1abc045808f0312001a047c08f13be082450e818a8117001400089e30c4a17bc00c8a250e25021e00e81f3000209ec13c812480930014024801d013207ca03bc14301010126002800109e5007600080c3029607fa00cc019000a00040a5801d0e450066002800102961c64002800101ba1b8c24f845513c6187c31287f10bde24bc00086af078205fa002c78301661be411a87370cd201243068005010201843cc879f0492021c00c858f0c42) (ReplayFast.packedGroup 5 0x1ecc00a806d10fe01f431c80290326012200bc1fb004a19b2007c04d07aa003c0fd809d0f8a05442b5844f08be047404d8016801f0f5400284ab000201bc00a80250016022c0ef8213044a115425b80230c3e1d043d9811d105600a40c881bf044e003c0f680330229005e11b800509560054036802903f2005a00fc09300d2016c02f80d0803709a4107401982e600bc0024007800a001c020401782b6021a003c007003200b40fd40078036012c00b8015000a115401681fb004a002c00386ad047a1e5c429861f07ea1ecc02e801e800f005401681fb004a012c00d80c7095e07d4015801503ea001c1ba818d039e0b9c01a820d03e208740224035802a03ba00dc04b002a00b40fd82130032001422a80150016009400d86ad047a1e5c30f87b301f6007e45c876c8037005400580250036007c015c0cb1039006e00b8005034e10e43a0802b0e66071417b876d016e00d406680cf0036018c097808d0252180407e80ed0c3d00d62e980050112149a016c0170a92012a00fc015000e06340e7801506ea03c411d81f08033005410980d50191005e0028017013e025400bc005005a007c00c80a7006a006400a800504ea19b440e8017045606440f0401f800a007c020c00100dd007e00a800502961a143998661003e07ec3368455006202ec356803b81621e5a018c00501721f244f1402d805a00c400c80a7000900c60168019000a043c3c089e30c3e1fc4002810f00321e0424f8314805b0014000863f002a01bc01681fb002a00144f1861f0c521eec2ba8031029607d434287410f3e02e403f810701aa01cc02180e7010201043b680c3016a065402a88af00760bea018c1fb0f66014c3f8811d000a0054356811300ad00be0e8810a803b18d431785750b8620bc081841c802f05c41154015805e00140188017000a00c424f801d0e821984399800100de116402381e3006e0a4424186ad0c3e189411e811d0fe217bc09d8283002a074405e808301c6039402c80ff117a076c537403b845205d40ea8167040d007600e802f800a0004010c14b00dd00760028031002e00bc1b18031000a127c00e852f0c5215a430f87f1023a1ecc330873305fa000403784590d82013c0638065008e078c03382910d0a1ab411e8285128e00ec00a807501c61db405b80210fb2086c0ce81e50a96060c2754065800a127c29786250bde116423a8a47143a266420e818304360312017c031000a005c00e80310ec6001424f852f0c3e1fc4360804f005e07ec03280670d0a072c3b681b700eb05e4471406782c200d440e878b037101960c38004805f08d40174031800a01940bb8459042a)) (q (ReplayFast.packedGroup 4 0x4b400c400d809a12bc53a86850d5a00340fd809700c10036356804d095e001453a8685093e00340078741062e1db401585270b8217ac301861f096225cc0028001009a0b742578a7512ca08f424f816b0cc21ccc342800b002602141b480108027034c110807b01f215ec3188956801f001411e849f02d6261c0fb85790b4a259c45c81a0801b0014000806f006e002e002800100de052c007804d0026003c026800b08aa005c342800507aa127c257800100de00540fa80b309621db430f86250fe217bc5128741036e006c0d7822d08d60acc19a814f0019005e005804d001e1a1422a8091000a0f5424f800100de005452984b10eda187c31486250f761fc429e85ef10ea289400b8741036e05b400d822d007e003200dc0050f7621d408f400d832a238c0d6800c802f0014000806f002a07d40938141029e066415981cd045a07bc06f803901ed003e002804d093e002c00a800f004a01c40f9400f800a000403780150d82003c00d81fa801f00c4342400b8d5a003c00b800b0027004c0fd400b8d5a005c1ea800f000a12ac00a8025001600a452984b700461db430f874100571ecc0028979007900a622a80178d5a003c002800100de005439c801702f602942b585710f4a107c00a8005000201bc00b897d046e00142558949023a) (q (ReplayFast.packedGroup 3 0xe002800100de052c00a8009000607ec002800100de002c11a810f0f02127c475874c80171ab43308733002a002400181fb000a0004037810f0f0229d401d4009800a0004010804d095e001c00a8005001600340358a750d0a127c0078009004e12c44288050801300540058005000e003403581fb046a1a1402684af14ea1ccc24f80110a4e15ac2f58603001220b40b98235012e107400f836514c50046002804d093e1fc41e0800f002a002c002800d00d607ec11a804d093e0144100400f802a0014003800b001a01ac0fd82350d0a01342578a750cc21ccc24f874105b6007406b81a307960f44004882d0692) (ReplayFast.packedGroup 0 0x28007000201bc001814b0ec5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261709 : (runProg 6 (evenMask 217) (s2261709,get4 s2261709 0) p2261709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h48 h50 h52 h56 h58 h59 h60 h64 h66 h73 h113 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2261709 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1165 71),Z2409,Z3823⟩,⟨Z441,(R (R Z1468 u30 30) u31 31),(R Z2853 u120 120),(R Z3953 u48 48)⟩,⟨Z685,(R (R Z1842 u44 44) u52 52),Z3337,Z4054⟩,⟨(R u50 Z882 50),Z2188,Z3579,(R Z4165 u60 60)⟩⟩,⟨⟨Z141,(R u56 Z1201 56),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3874⟩,⟨Z478,Z1536,(R u57 Z3110 57),Z3975⟩,⟨(R u71 Z745 71),(R u37 Z1907 37),Z3425,(R Z4076 u60 60)⟩,⟨Z947,Z2257,Z3651,Z947⟩⟩,⟨⟨Z287,(R u57 (R u27 Z1251 27) 57),(R u37 Z2716 37),Z3901⟩,⟨(R (R Z545 u73 73) u91 91),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z3232 u59 59) u64 64),(R Z3996 u60 60)⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),Z3471,(R Z4111 u60 60)⟩,⟨Z1025,(R u37 Z2296 37),Z3707,Z1025⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u50 Z2771 50),(R Z3933 u60 60)⟩,⟨Z602,(R u50 Z1729 50),(R u128 (R Z3314 u120 120) 128),Z4018⟩,⟨(R u65 Z843 65),(R u57 Z2076 57),Z3521,Z4135⟩,⟨(R Z1098 u30 30),Z2361,Z3754,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R u128 Z2469 128),Z3829⟩,⟨Z447,(R Z1494 u89 89),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3959⟩,⟨Z701,Z1868,Z3359,(R Z4058 u48 48)⟩,⟨Z891,(R (R Z2217 u105 105) u123 123),Z3596,Z891⟩⟩,⟨⟨Z159,Z1213,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3879⟩,⟨(R (R Z488 u66 66) u73 73),Z1540,(R u57 Z3117 57),Z3980⟩,⟨Z759,(R u37 Z1912 37),Z3433,Z4082⟩,⟨Z971,Z2262,Z3656,Z971⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2753,Z3907⟩,⟨Z551,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u128 Z3245 128),Z4001⟩,⟨Z800,(R u101 (R u71 Z1999 71) 101),Z3495,Z4116⟩,⟨(R Z1046 u5 5),Z2329,Z3713,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z366 71),Z1431,Z2799,Z3937⟩,⟨(R Z625 u5 5),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3318,Z4023⟩,⟨Z864,Z2135,Z3534,(R Z4140 u48 48)⟩,⟨Z1121,Z2368,Z3763,Z1121⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1193,Z2483,Z3835⟩,⟨Z453,Z1527,(R u57 Z2924 57),Z3964⟩,⟨(R u7 Z710 7),(R u101 Z1889 101),Z3385,Z4064⟩,⟨Z917,(R Z2221 u123 123),Z3616,Z917⟩⟩,⟨⟨Z185,(R Z1232 u120 120),Z2681,Z3883⟩,⟨(R u27 Z496 27),Z1546,(R (R Z3179 u58 58) u64 64),Z3985⟩,⟨Z770,(R u101 Z1937 101),Z3441,Z4093⟩,⟨Z1004,Z2267,Z3665,Z1004⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u50 Z2760 50),Z3921⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R u128 Z3293 128),Z4007⟩,⟨Z808,(R u56 Z2027 56),Z3505,(R Z4126 u60 60)⟩,⟨Z1056,Z2346,Z3719,Z1056⟩⟩,⟨⟨(R u71 Z370 71),Z1435,(R u56 Z2808 56),Z3941⟩,⟨(R (R Z651 u69 69) u73 73),Z1788,Z3324,(R Z4027 u48 48)⟩,⟨Z869,(R Z2142 u58 58),Z3568,Z4146⟩,⟨Z1127,Z2374,Z3780,Z1127⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1197 56),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3861⟩,⟨Z457,Z1532,(R u128 Z3095 128),Z3969⟩,⟨(R u7 Z723 7),(R u101 Z1901 101),Z3401,Z4070⟩,⟨(R u27 Z932 27),Z2252,Z3632,(R u27 Z932 27)⟩⟩,⟨⟨Z247,(R u57 Z1244 57),(R (R Z2699 u114 114) u120 120),Z3896⟩,⟨(R u27 Z509 27),Z1594,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3990⟩,⟨(R Z782 u48 48),(R u101 Z1941 101),Z3449,Z4103⟩,⟨Z1020,(R u37 Z2281 37),Z3689,Z1020⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1338 u89 89) u122 122),(R u56 (R u50 Z2766 50) 56),(R Z3925 u48 48)⟩,⟨Z596,(R u50 Z1724 50),(R u128 Z3302 128),Z4012⟩,⟨(R u1 Z817 1),(R Z2061 u120 120),Z3512,Z4130⟩,⟨Z1076,(R Z2351 u48 48),Z3742,Z1076⟩⟩,⟨⟨(R u1 Z398 1),Z1439,(R u56 Z2815 56),Z3946⟩,⟨(R Z675 u30 30),(R Z1814 u97 97),Z3328,Z4033⟩,⟨Z878,(R (R Z2166 u105 105) u122 122),Z3574,(R Z4152 u48 48)⟩,⟨(R u7 Z1141 7),Z2398,Z3787,(R u7 Z1141 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1171 71),Z2414,Z3826⟩,⟨Z443,(R (R Z1469 u30 30) u31 31),(R Z2856 u120 120),Z3955⟩,⟨Z689,(R (R Z1843 u44 44) u52 52),Z3339,Z4055⟩,⟨(R u50 Z883 50),(R (R Z2191 u44 44) u59 59),Z3589,(R Z4166 u60 60)⟩⟩,⟨⟨Z155,(R u56 Z1202 56),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3875⟩,⟨Z479,Z1537,(R u57 Z3111 57),(R Z3977 u60 60)⟩,⟨(R u71 Z746 71),(R u37 Z1909 37),Z3427,Z4077⟩,⟨Z950,Z2259,Z3652,Z950⟩⟩,⟨⟨Z293,(R u57 Z1253 57),(R u101 Z2729 101),Z3902⟩,⟨Z546,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64),Z3997⟩,⟨Z797,(R u37 (R u7 Z1974 7) 37),Z3475,Z4112⟩,⟨Z1027,(R u101 Z2311 101),Z3708,Z1027⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u50 Z2772 50),(R Z3934 u60 60)⟩,⟨Z605,(R u50 Z1732 50),(R u128 (R Z3315 u120 120) 128),Z4019⟩,⟨(R u113 (R u65 Z847 65) 113),Z2117,Z3524,(R Z4137 u60 60)⟩,⟨(R Z1100 u30 30),Z2365,Z3755,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1184,(R u128 Z2471 128),Z3830⟩,⟨Z450,(R (R Z1495 u89 89) u125 125),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3960⟩,⟨Z702,Z1869,Z3380,Z4060⟩,⟨Z892,(R Z2218 u105 105),Z3613,Z892⟩⟩,⟨⟨Z161,Z1219,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3880⟩,⟨(R (R Z490 u66 66) u73 73),Z1543,(R u57 Z3118 57),Z3981⟩,⟨Z761,(R u37 Z1913 37),Z3434,Z4085⟩,⟨(R (R Z992 u28 28) u52 52),Z2263,Z3660,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u56 (R u50 Z2754 50) 56),Z3910⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u128 Z3247 128),Z4002⟩,⟨Z801,(R u101 (R u71 Z2000 71) 101),Z3500,(R Z4118 u48 48)⟩,⟨Z1050,Z2335,Z3715,Z1050⟩⟩,⟨⟨(R u71 Z367 71),Z1432,(R (R Z2800 u114 114) u120 120),Z3938⟩,⟨Z628,Z1765,Z3319,Z4024⟩,⟨Z865,(R (R Z2138 u44 44) u58 58),Z3563,Z4142⟩,⟨Z1123,Z2370,Z3775,Z1123⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1194,(R u121 (R u113 Z2525 113) 121),Z3837⟩,⟨Z454,Z1528,(R u57 Z2925 57),Z3965⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),Z3386,Z4067⟩,⟨(R u27 Z919 27),(R (R Z2222 u105 105) u123 123),Z3617,(R u27 Z919 27)⟩⟩,⟨⟨Z186,(R Z1233 u120 120),Z2682,Z3884⟩,⟨Z497,Z1581,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3987⟩,⟨Z772,(R u101 Z1938 101),Z3443,(R Z4097 u60 60)⟩,⟨Z1017,Z2268,Z3666,Z1017⟩⟩,⟨⟨(R u71 Z332 71),(R Z1335 u89 89),Z2762,Z3922⟩,⟨Z586,(R u37 (R u1 Z1677 1) 37),(R u128 Z3296 128),Z4008⟩,⟨Z809,(R u56 Z2030 56),Z3508,(R Z4127 u60 60)⟩,⟨Z1060,Z2347,Z3721,Z1060⟩⟩,⟨⟨Z386,Z1436,(R u56 Z2810 56),Z3942⟩,⟨Z652,Z1791,Z3325,Z4029⟩,⟨(R u50 Z873 50),(R (R Z2143 u44 44) u58 58),Z3569,(R Z4148 u48 48)⟩,⟨Z1129,Z2375,Z3782,Z1129⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1198 56),(R u50 Z2560 50),Z3866⟩,⟨Z458,Z1533,(R u128 Z3097 128),Z3971⟩,⟨(R u71 Z736 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3405,Z4071⟩,⟨(R u27 Z935 27),Z2254,Z3635,(R u27 Z935 27)⟩⟩,⟨⟨Z261,(R u57 Z1245 57),Z2700,Z3897⟩,⟨(R u27 Z512 27),Z1595,(R (R Z3209 u122 122) u125 125),Z3991⟩,⟨Z787,Z1958,Z3452,Z4105⟩,⟨Z1021,(R u37 Z2285 37),Z3690,Z1021⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1339 u89 89) u122 122),(R u56 Z2767 56),(R Z3926 u48 48)⟩,⟨Z597,(R u50 Z1726 50),(R u128 Z3303 128),(R Z4014 u60 60)⟩,⟨(R u1 Z823 1),(R u57 Z2067 57),Z3514,Z4131⟩,⟨Z1077,(R Z2353 u48 48),Z3743,Z1077⟩⟩,⟨⟨(R u1 Z405 1),Z1440,Z2817,Z3948⟩,⟨(R Z678 u30 30),(R Z1817 u97 97),Z3331,Z4050⟩,⟨(R u50 Z879 50),(R (R Z2167 u105 105) u122 122),Z3575,(R Z4159 u60 60)⟩,⟨(R u7 Z1145 7),Z2401,Z3789,(R u7 Z1145 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u71 Z1175 71),Z2432,Z3827⟩,⟨Z444,(R (R Z1470 u30 30) u31 31),(R u56 Z2862 56),(R Z3957 u60 60)⟩,⟨Z691,(R (R Z1844 u44 44) u52 52),Z3351,Z4056⟩,⟨(R u50 Z884 50),(R (R Z2193 u44 44) u59 59),Z3591,Z4167⟩⟩,⟨⟨Z156,Z1209,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3876⟩,⟨Z482,Z1538,(R u57 Z3112 57),Z3978⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),Z3428,Z4078⟩,⟨(R Z969 u91 91),Z2260,Z3653,(R Z969 u91 91)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u57 Z1254 57),(R u101 Z2736 101),Z3903⟩,⟨Z547,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64),Z3998⟩,⟨Z798,(R u101 (R u71 Z1988 71) 101),Z3479,Z4113⟩,⟨Z1028,(R u101 Z2317 101),Z3710,Z1028⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2773,Z3935⟩,⟨Z609,Z1734,(R u128 (R Z3316 u120 120) 128),Z4020⟩,⟨(R u113 (R u65 Z853 65) 113),Z2122,Z3525,Z4138⟩,⟨(R Z1102 u30 30),Z2366,Z3756,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1187,(R u128 Z2477 128),Z3832⟩,⟨Z451,(R (R Z1496 u89 89) u125 125),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3961⟩,⟨Z704,Z1870,Z3382,(R Z4062 u60 60)⟩,⟨Z895,(R (R Z2219 u105 105) u123 123),Z3614,Z895⟩⟩,⟨⟨Z163,Z1220,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3881⟩,⟨(R (R Z491 u66 66) u73 73),Z1544,(R u57 Z3123 57),Z3983⟩,⟨Z764,(R u101 Z1934 101),Z3437,Z4087⟩,⟨(R (R Z995 u28 28) u52 52),Z2265,Z3661,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1312 u28 28) u58 58),(R u56 Z2755 56),Z3916⟩,⟨(R (R Z570 u28 28) u44 44),Z1653,(R (R Z3263 u123 123) u125 125),Z4005⟩,⟨Z802,Z2011,Z3501,(R Z4119 u48 48)⟩,⟨Z1051,Z2336,Z3716,Z1051⟩⟩,⟨⟨(R u71 Z368 71),Z1433,(R (R Z2802 u114 114) u120 120),Z3939⟩,⟨Z635,Z1773,Z3321,Z4025⟩,⟨Z866,(R (R Z2140 u44 44) u58 58),Z3564,(R Z4144 u60 60)⟩,⟨Z1124,Z2371,Z3776,Z1124⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z1195 56),(R u121 (R u113 Z2529 113) 121),Z3841⟩,⟨Z455,Z1529,(R u57 Z2928 57),Z3966⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),Z3388,Z4068⟩,⟨(R u27 Z922 27),Z2250,Z3619,(R u27 Z922 27)⟩⟩,⟨⟨Z187,(R u57 (R u27 Z1239 27) 57),Z2683,Z3886⟩,⟨(R u27 Z499 27),Z1582,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3988⟩,⟨Z775,(R u101 Z1939 101),Z3445,Z4099⟩,⟨Z1018,Z2269,Z3668,Z1018⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1336 u89 89) u122 122),(R u56 (R u50 Z2764 50) 56),Z3923⟩,⟨Z594,Z1712,(R u128 Z3297 128),Z4009⟩,⟨Z811,(R Z2033 u48 48),Z3509,Z4128⟩,⟨Z1064,Z2348,Z3722,Z1064⟩⟩,⟨⟨(R u1 Z389 1),Z1437,(R u56 Z2811 56),Z3944⟩,⟨Z665,Z1799,Z3326,(R Z4031 u60 60)⟩,⟨Z875,(R (R Z2164 u105 105) u122 122),Z3570,(R (R Z4150 u48 48) u60 60)⟩,⟨(R u7 Z1135 7),Z2382,Z3783,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1199,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3868⟩,⟨Z459,Z1534,(R (R Z3102 u122 122) u123 123),Z3972⟩,⟨(R u71 Z739 71),Z1905,Z3408,(R Z4072 u48 48)⟩,⟨Z940,Z2255,Z3644,Z940⟩⟩,⟨⟨Z264,(R u57 (R u27 Z1248 27) 57),(R u37 Z2703 37),Z3899⟩,⟨Z515,(R Z1604 u91 91),Z3211,(R Z3992 u48 48)⟩,⟨Z788,(R u37 (R u7 Z1962 7) 37),Z3458,(R Z4107 u48 48)⟩,⟨Z1022,(R u37 Z2287 37),Z3691,Z1022⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R u27 Z1362 27) u28 28) u31 31),(R u56 Z2768 56),Z3929⟩,⟨Z598,Z1727,(R u128 Z3306 128),Z4015⟩,⟨(R Z833 u49 49),(R u57 Z2070 57),Z3515,Z4132⟩,⟨Z1080,Z2356,Z3746,Z1080⟩⟩,⟨⟨Z410,(R Z1441 u91 91),Z2824,Z3949⟩,⟨Z679,Z1818,Z3333,Z4051⟩,⟨(R u50 Z880 50),(R (R Z2168 u105 105) u122 122),Z3577,Z4160⟩,⟨(R u7 Z1148 7),(R Z2404 u48 48),Z3791,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1177,(R u128 Z2464 128),Z3828⟩,⟨Z446,(R Z1473 u31 31),(R u56 Z2863 56),Z3958⟩,⟨Z696,Z1866,Z3353,Z4057⟩,⟨Z885,(R (R Z2194 u44 44) u59 59),Z3593,Z885⟩⟩,⟨⟨Z158,Z1210,Z2594,Z3877⟩,⟨Z485,Z1539,(R u57 Z3116 57),Z3979⟩,⟨Z758,(R u37 Z1911 37),Z3432,Z4079⟩,⟨Z970,Z2261,Z3654,Z970⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1288,(R u113 (R u101 Z2745 101) 113),Z3904⟩,⟨Z548,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z3236 u31 31) u59 59) u64 64),Z3999⟩,⟨Z799,(R u101 (R u71 Z1997 71) 101),Z3481,Z4114⟩,⟨Z1032,(R (R Z2325 u105 105) u125 125),Z3712,Z1032⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2788,Z3936⟩,⟨(R Z621 u5 5),Z1749,Z3317,Z4022⟩,⟨(R u113 (R u65 Z856 65) 113),Z2124,Z3528,Z4139⟩,⟨Z1115,Z2367,Z3757,Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1191 56),(R u128 Z2481 128),Z3833⟩,⟨Z452,(R (R Z1498 u89 89) u125 125),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3962⟩,⟨(R u7 Z707 7),(R u37 (R Z1888 u5 5) 37),Z3384,Z4063⟩,⟨Z901,(R (R Z2220 u105 105) u123 123),Z3615,Z901⟩⟩,⟨⟨Z184,Z1222,(R Z2645 u123 123),Z3882⟩,⟨Z493,Z1545,Z3158,Z3984⟩,⟨Z769,(R u101 Z1936 101),Z3439,(R Z4089 u48 48)⟩,⟨(R (R Z996 u28 28) u52 52),Z2266,Z3663,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1313 u30 30) u58 58),(R u50 Z2758 50),Z3918⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u128 Z3291 128),Z4006⟩,⟨Z804,(R u56 Z2023 56),Z3503,Z4122⟩,⟨Z1054,Z2339,Z3718,Z1054⟩⟩,⟨⟨(R u71 Z369 71),Z1434,Z2806,Z3940⟩,⟨(R (R Z647 u69 69) u73 73),Z1787,Z3322,Z4026⟩,⟨(R u50 Z868 50),(R (R Z2141 u44 44) u58 58),Z3566,Z4145⟩,⟨Z1126,Z2373,Z3778,Z1126⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1196,(R u121 (R u113 Z2532 113) 121),Z3854⟩,⟨Z456,Z1531,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3968⟩,⟨(R u7 Z720 7),(R u101 Z1896 101),Z3390,Z4069⟩,⟨(R u27 Z926 27),Z2251,Z3620,(R u27 Z926 27)⟩⟩,⟨⟨(R Z189 u66 66),(R u57 Z1242 57),Z2693,Z3895⟩,⟨(R u27 Z503 27),Z1583,(R (R Z3183 u30 30) u58 58),Z3989⟩,⟨(R Z780 u48 48),(R u101 Z1940 101),Z3446,Z4101⟩,⟨Z1019,(R u37 Z2278 37),Z3670,Z1019⟩⟩,⟨⟨Z334,(R (R Z1337 u89 89) u122 122),(R u56 (R u50 Z2765 50) 56),Z3924⟩,⟨Z595,Z1723,(R u128 Z3300 128),(R Z4010 u48 48)⟩,⟨(R u1 Z814 1),Z2055,Z3510,Z4129⟩,⟨(R Z1072 u69 69),Z2349,Z3724,(R Z1072 u69 69)⟩⟩,⟨⟨(R u1 Z392 1),Z1438,(R u56 Z2813 56),Z3945⟩,⟨Z674,(R Z1813 u97 97),Z3327,Z4032⟩,⟨(R u50 Z877 50),(R Z2165 u105 105),Z3572,(R Z4151 u48 48)⟩,⟨(R u7 Z1139 7),Z2394,Z3784,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 Z1200 56),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3873⟩,⟨Z460,Z1535,(R u57 Z3106 57),(R Z3973 u48 48)⟩,⟨(R u71 Z742 71),(R u37 Z1906 37),Z3424,Z4074⟩,⟨Z944,Z2256,Z3645,Z944⟩⟩,⟨⟨(R Z269 u5 5),(R u57 (R u27 Z1250 27) 57),(R u37 Z2710 37),Z3900⟩,⟨(R (R Z540 u73 73) u91 91),Z1606,Z3225,Z3994⟩,⟨Z791,(R u37 (R u7 Z1971 7) 37),Z3469,Z4109⟩,⟨Z1023,(R u37 Z2291 37),Z3696,Z1023⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u50 Z2770 50),Z3930⟩,⟨Z599,(R u50 Z1728 50),(R u128 Z3309 128),Z4016⟩,⟨(R u65 Z840 65),(R u57 Z2074 57),Z3519,(R Z4133 u48 48)⟩,⟨Z1082,Z2359,Z3752,Z1082⟩⟩,⟨⟨Z440,(R Z1445 u91 91),Z2845,Z3951⟩,⟨Z683,Z1831,Z3335,Z4053⟩,⟨Z881,Z2170,Z3578,Z4161⟩,⟨(R u71 Z1163 71),(R Z2406 u48 48),Z3792,(R u71 Z1163 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261709 ok2261709)
