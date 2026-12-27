import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13892812828) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 140200686117039) (lf 68726792233005)) (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 4899528713) (lf 3187075)) (node (node (lf 702645114753925252) (lf 15033172052) (lf 702645114753925252) (lf 702645114753925252)) (lf 4362477613) (lf 51132995624981) (lf 3440961)) (node (lf 8117414155484147122316) (lf 106115288719529) (lf 123709823778976) (lf 10200743943))) (node (node (node (lf 2483101701) (lf 11274936360) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 1441187619047604256) (lf 7449976913)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 11068532859376786292748) (lf 876623) (lf 3326221)) (node (node (lf 118209782210711) (lf 17047519332) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 712777) (lf 3178833)) (node (lf 35736342749209) (lf 11585104749883086422042) (lf 1603336999258325028) (lf 1597447))) (node (node (node (lf 188423) (lf 11543371820) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 581699) (lf 1859763)) (node (node (lf 14027202705) (lf 1597519) (lf 14027202705) (lf 14027202705)) (lf 8707655931444491223180) (lf 14027432133) (lf 3227941)) (node (lf 720660063086346376) (lf 6863008549520194945170) (lf 120960977617050) (lf 3539303)) (node (lf 106113677893785) (lf 139100906021045) (lf 128108608413863) (lf 16912539772))) (node (node (node (lf 110512261111941) (lf 12080283700) (lf 110512261111941) (lf 110512261111941)) (lf 1333091880732508196) (lf 125907571875973) (lf 208915598884972)) (node (node (lf 29139004465171) (lf 117661166649416) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 1712209) (lf 3424565)) (node (lf 981886983952621714) (lf 11437260579116744491030) (lf 123709890863261) (lf 3375481)) (node (lf 12013838499) (lf 9298010295745849426076) (lf 8255299691) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 140200551866551) (lf 139104127393965)) (node (node (lf 918828892453707908) (lf 17047142454) (lf 918828892453707908) (lf 918828892453707908)) (lf 1400875) (lf 12101424440460528091144) (lf 3285391)) (node (node (lf 30238247673875) (lf 2080852) (lf 30238247673875) (lf 30238247673875)) (lf 4362477585) (lf 1761367) (lf 3178821)) (node (lf 4228128799) (lf 106115288703129) (lf 6913040483) (lf 11274616839))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 106115691421857) (lf 1657385143260282928)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 97318390292621) (lf 1679555) (lf 3260687)) (node (lf 1253401) (lf 3959873587) (lf 6510256153) (lf 3490133)) (node (lf 53330676293661) (lf 102816351084699) (lf 1062977070778040484) (lf 13422878792))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 1630403) (lf 974935)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 15906480325) (lf 3309863)) (node (lf 828750302635262088) (lf 1387137825643986964) (lf 68725718605853) (lf 3285391)) (node (lf 123708011454621) (lf 106115557138605) (lf 1044962122311188646) (lf 92369177608216))) (node (node (node (lf 110512261243017) (lf 126455917625396) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 1026932878448541828) (lf 16980476124)) (node (node (lf 46732801155093) (lf 17047289928) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 5436416017) (lf 3359031)) (node (lf 88521223397525) (lf 11437512784544503480342) (lf 1008927827197264028) (lf 3473785)) (node (lf 15235113123) (lf 35738356244511) (lf 8389501035) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 94569274638376) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 140200551833759) (lf 1957999)) (node (node (lf 647199) (lf 109963645616186) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 128107132035269) (lf 3449251)) (node (node (lf 84023517438318590189256710) (lf 138552827412566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 14430126230) (lf 3342663)) (node (lf 10805829783) (lf 833265998702641304) (lf 106993846205060452603936802) (lf 12080021511))) (node (node (node (lf 11074117765) (lf 17047027752) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855906) (lf 7121298999747529801888) (lf 974947)) (node (node (lf 9731940489) (lf 117660629778496) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 119860593524930) (lf 3277079)) (node (lf 10330320810210796666888) (lf 12550840499) (lf 794697) (lf 3309923)) (node (lf 87046200935750735069642768) (lf 846779546229620890) (lf 1062977070777794724) (lf 1106004))) (node (node (node (lf 22541666230281) (lf 100067638165556) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 55530505183301) (lf 3080310)) (node (node (lf 12013707411) (lf 15302418532) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 15906480269) (lf 3457321)) (node (lf 10404368998033204142098) (lf 103915996995733) (lf 68725718556749) (lf 3408241)) (node (lf 123708011454609) (lf 139101174472877) (lf 128108608659625) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 105565330604086) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 127008023060679) (lf 139104060407996)) (node (node (lf 83418980732527781374738436) (lf 15033172047) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 123709085524113) (lf 3359035)) (node (lf 121508719730843) (lf 855785096552530086) (lf 1843297) (lf 3219847)) (node (lf 55528088969251) (lf 11732412989545260630046) (lf 68726792478765) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 105564391079976) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 1441187619047604256) (lf 140203773452463)) (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 1044949476249747592) (lf 3211529)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 797232803100295312) (lf 5839167561) (lf 3244363)) (node (lf 12819095703) (lf 11584834533905444192282) (lf 1876069) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 869299194036617376) (lf 1007667)) (node (node (lf 11879456905) (lf 138551351017536) (lf 11879456905) (lf 11879456905)) (lf 130304812916909) (lf 7315529805) (lf 3178785)) (node (lf 88520954929289) (lf 12282388643) (lf 6241869851) (lf 3424613)) (node (lf 106113677910169) (lf 106115557187741) (lf 13208400238163494748198) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 13087703092) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707362447494) (lf 55531042021381) (lf 8255135803)) (node (node (lf 14161240211) (lf 2080963) (lf 14161240211) (lf 14161240211)) (lf 7449600047) (lf 909391) (lf 3457325)) (node (lf 102815008776339) (lf 828761849185206420) (lf 139103322218715) (lf 3359091)) (node (lf 2885984291) (lf 139100905971869) (lf 128108407095464) (lf 109961363914776))) (node (node (node (lf 86321394720901) (lf 12214460470) (lf 86321394720901) (lf 86321394720901)) (lf 128104447385737) (lf 1646665) (lf 17114710206)) (node (node (lf 86321931657349) (lf 16913129596) (lf 86321931657349) (lf 86321931657349)) (lf 4362477615) (lf 14430134419) (lf 3277119)) (node (lf 6936696433977169445004) (lf 855784546461073558) (lf 123709890896033) (lf 3441021)) (node (lf 29140078370853) (lf 140200686117051) (lf 8389500973) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 10469670940) (lf 286725) (lf 286725)) (lf 29140078338053) (lf 140200686117023) (lf 139104127590605)) (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (lf 8560118005452542083208) (lf 5436416069) (lf 3195139)) (node (node (lf 810731505810817156) (lf 15301640276) (lf 810731505810817156) (lf 810731505810817156)) (lf 35737416572945) (lf 6241820741) (lf 3473729)) (node (lf 8117414157133615890572) (lf 106115288719513) (lf 15101198496) (lf 10201653272))) (node (node (node (lf 4630585349) (lf 13892911144) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 175926222913568) (lf 7449976881)) (node (node (lf 1140957193) (lf 17047175226) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786243596) (lf 745539) (lf 3162383)) (node (node (lf 6715326495144419672198) (lf 17047535718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 712729) (lf 3211601)) (node (lf 53330676293663) (lf 105016045559987) (lf 1603340847750348836) (lf 1105987))) (node (node (node (lf 319495) (lf 13892943916) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 680003) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 688195) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 14832771277) (lf 3326245)) (node (lf 828750302635278484) (lf 1482805) (lf 1810525) (lf 3162479)) (node (lf 123705863938201) (lf 103916399599773) (lf 131407143297191) (lf 2080775))) (node (node (node (lf 92919001391241) (lf 117659824472116) (lf 92919001391241) (lf 92919001391241)) (lf 1333088032240467976) (lf 125907840311429) (lf 208915598884956)) (node (node (lf 46732801122323) (lf 123158724870216) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 5436448841) (lf 3473717)) (node (lf 1286173) (lf 11437512784544503578662) (lf 139103322218653) (lf 3408249)) (node (lf 15235063971) (lf 1564735) (lf 7449960491) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (lf 88253503491431971867082756) (lf 140200551866543) (lf 138554371768524)) (node (node (lf 385041) (lf 105565599039546) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 114912455614661) (lf 3293443)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 5839052823) (lf 3227973)) (node (lf 2080595991) (lf 101716973658265) (lf 7181475939) (lf 11275395112))) (node (node (node (lf 10000343173) (lf 125355600674856) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 106115691389105) (lf 202317522141232)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 130304007577771) (lf 1794253) (lf 3326223)) (node (lf 18143619768341) (lf 3691405331) (lf 696393) (lf 3277149)) (node (lf 35736342700049) (lf 855787295844221098) (lf 8707908163813707907236) (lf 1105999))) (node (node (node (lf 1368199) (lf 125355869110316) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 1728707) (lf 974903)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 13758931085) (lf 3326247)) (node (lf 1269787) (lf 1387137825643986964) (lf 68725987057749) (lf 3309935)) (node (lf 106113677861009) (lf 106115557138589) (lf 1071984270166769830) (lf 94568200896536))) (node (node (node (lf 6198790635083801870468) (lf 138550545711156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 1630279) (lf 16980476092)) (node (node (lf 29139004465157) (lf 688207) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 101553310987325458780586000) (lf 3408183)) (node (lf 88521223397517) (lf 105015777091751) (lf 1135030266232520860) (lf 3506553)) (node (lf 8338730055520019054755) (lf 35738356211759) (lf 7315742765) (lf 17046896664)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 7084410014100092207262) (lf 7449960495)) (node (node (lf 647215) (lf 12482895930) (lf 647215) (lf 647215)) (lf 95669055742114) (lf 936859236700815496) (lf 3482023)) (node (node (lf 87421443301523) (lf 17047404630) (lf 87421443301523) (lf 87421443301523)) (lf 97318390276241) (lf 118211594469526) (lf 3490121)) (node (lf 12819112095) (lf 864792845495894168) (lf 15504023779) (lf 12080701492))) (node (node (node (lf 13221601413) (lf 98967589650476) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 869299194305118384) (lf 974899)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (lf 130304812884139) (lf 1679437) (lf 3522841)) (node (lf 88520954929301) (lf 12148170915) (lf 794649) (lf 3342691)) (node (lf 88521357631641) (lf 855786745484361882) (lf 1892455) (lf 14362001415))) (node (node (node (lf 40134926016521) (lf 102266661453876) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 55531042054213) (lf 8389615723)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (lf 4228243499) (lf 8707854109071898083468) (lf 3522857)) (node (lf 102815008792731) (lf 99517816152213) (lf 68725718556701) (lf 3441009)) (node (lf 7084274890716363292816) (lf 139101174472861) (lf 128108608430249) (lf 105563317338136))) (node (node (node (lf 24740957888517) (lf 12214362166) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289447) (lf 7896134315035445444742) (lf 2089198)) (node (node (lf 86321931657363) (lf 15034081376) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622125) (lf 941365585509941392) (lf 3440955)) (node (lf 88521223348365) (lf 855785096552530070) (lf 6510321745) (lf 3375485)) (node (lf 29140078338083) (lf 106115691405495) (lf 8389501029) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 175926223028272) (lf 139654017630414)) (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 59926403964965) (lf 1044949476249731208) (lf 3227913)) (node (node (lf 118208171548823) (lf 17047486560) (lf 118208171548823) (lf 118208171548823)) (lf 864788446912544912) (lf 712789) (lf 3260747)) (node (lf 855771900802187414) (lf 11585104751532957909034) (lf 59930162274341) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 11543273516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 869298094524989600) (lf 811059)) (node (node (lf 14026940553) (lf 17047224384) (lf 14026940553) (lf 14026940553)) (lf 130304007577741) (lf 5436448781) (lf 3244321)) (node (lf 101715631349909) (lf 12282388627) (lf 14832853203) (lf 3457381)) (node (lf 123705863954585) (lf 139101174472891) (lf 13208400242012120989734) (lf 15301640199))) (node (node (node (lf 110510650499205) (lf 109963242962996) (lf 110510650499205) (lf 110510650499205)) (lf 8486322024707295297670) (lf 97926090784102505085681668) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 13422420040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 1712335) (lf 3522861)) (node (lf 120409073868947) (lf 846776247694688404) (lf 123709890977949) (lf 3391859)) (node (lf 6644080675) (lf 139100905906333) (lf 7315742819) (lf 10201194520))) (node (node (node (lf 95117487743109) (lf 13893025846) (lf 95117487743109) (lf 95117487743109)) (lf 128105521225897) (lf 44535120453701) (lf 17114710206)) (node (node (lf 99516339658901) (lf 2080847) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 14698569875) (lf 3350935)) (node (lf 8117288054694580748428) (lf 106115288719541) (lf 15101296848) (lf 3473789)) (node (lf 55528357437477) (lf 106115691372719) (lf 7315497005) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 105015911309487) (lf 139104127590573)) (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 44535120437257) (lf 3227907)) (node (node (lf 810733704834072708) (lf 15435874388) (lf 810733704834072708) (lf 810733704834072708)) (lf 4362477609) (lf 6241820693) (lf 3522881)) (node (lf 2214846491) (lf 101717107875993) (lf 123709823778976) (lf 10469212167))) (node (node (node (lf 2483200005) (lf 11274977320) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 106115691421881) (lf 202317522370640)) (node (node (lf 2214731789) (lf 12885450816) (lf 2214731789) (lf 2214731789)) (lf 97318390292645) (lf 12175328519692063703106) (lf 3211535)) (node (node (lf 7895918115861830975622) (lf 17047715964) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 6510256201) (lf 3244369)) (node (lf 35736342732825) (lf 105015911276699) (lf 130307766132963) (lf 1597575))) (node (node (node (lf 581639) (lf 11543412780) (lf 581639) (lf 581639)) (lf 88859811120685952352403462) (lf 811075) (lf 15168323762)) (node (node (lf 1204243) (lf 1597524) (lf 1204243) (lf 1204243)) (lf 8707709974640019669132) (lf 15906513101) (lf 3211559)) (node (lf 828746454143238280) (lf 169328347856932) (lf 68725987057755) (lf 3211631)) (node (lf 106113677893777) (lf 139100906021037) (lf 1071984270166999238) (lf 2080903))) (node (node (node (lf 110511187435657) (lf 123157382692916) (lf 110511187435657) (lf 110511187435657)) (lf 1333091880732508168) (lf 1026932878649893058) (lf 1711436586065690716)) (node (node (lf 29139004497941) (lf 125357748158536) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 6510223437) (lf 3506485)) (node (lf 18143888236565) (lf 11437512784544503578646) (lf 139103053652125) (lf 3424633)) (node (lf 11476983971) (lf 35738356244535) (lf 1941613) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 140200551866527) (lf 130307430383788)) (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 110514274869385) (lf 3350935)) (node (node (lf 47832447000599) (lf 125358687682646) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 118211661586583) (lf 3211591)) (node (lf 4228112407) (lf 106115288604825) (lf 6778806307) (lf 11543085063))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 106115691389089) (lf 202317387923504)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 103915460059301) (lf 1794255) (lf 3178773)) (node (lf 18143619751945) (lf 3959840787) (lf 5704851481) (lf 3318163)) (node (lf 53330676293657) (lf 855787295844221082) (lf 1044961022799544484) (lf 1695879))) (node (node (node (lf 1630343) (lf 138550008840236) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 1859779) (lf 7986798647)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 15906611405) (lf 3408169)) (node (lf 32437539397651) (lf 169328347742228) (lf 68725987057741) (lf 3342703)) (node (lf 123705863905425) (lf 139101174472885) (lf 1071983720075411622) (lf 98966247473176))) (node (node (node (lf 7379382255801213173892) (lf 17047126068) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447402149) (lf 56630687899719) (lf 16980345020)) (node (node (lf 46732801187861) (lf 1695828) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 123709085556937) (lf 3424567)) (node (lf 121506840682651) (lf 105015642841255) (lf 1135028616763637916) (lf 3539321)) (node (lf 1351717) (lf 35738356211743) (lf 68726792478821) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 9371810785588483047582) (lf 7449927727)) (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102266259734699) (lf 8560226109437932765320) (lf 3514795)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 14430027926) (lf 3162443)) (node (lf 10671579287) (lf 864792845361676440) (lf 15369789603) (lf 12214255623))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 869299194305118368) (lf 1007715)) (node (node (lf 14026940557) (lf 125357211287616) (lf 14026940557) (lf 14026940557)) (lf 130303739125901) (lf 5436448837) (lf 3244315)) (node (lf 84122774184073) (lf 12148170899) (lf 598041) (lf 3375461)) (node (lf 106113677910173) (lf 106115557187765) (lf 13208400242012121219142) (lf 14362402902))) (node (node (node (lf 40134926082057) (lf 105565196386356) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 55530236715013) (lf 8389615707)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 663631) (lf 3309867)) (node (lf 102814874558611) (lf 846777897163571364) (lf 68725718491165) (lf 3457393)) (node (lf 1335331) (lf 103915996946589) (lf 128108474212521) (lf 10201096216))) (node (node (node (lf 42334217805837) (lf 13087719478) (lf 42334217805837) (lf 42334217805837)) (lf 101716168335497) (lf 8486430125394151096454) (lf 17114710206)) (node (node (lf 99516071190675) (lf 15301640271) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 5704933395) (lf 3522875)) (node (lf 121506572181645) (lf 828762948696850582) (lf 53332555735073) (lf 3391869)) (node (lf 55528357404707) (lf 106115691405487) (lf 7315693613) (lf 102265050841116)))) (node (node (node (node (lf 872488965) (lf 13087604776) (lf 872488965) (lf 872488965)) (lf 99517413531813) (lf 175926223028256) (lf 131407076245678)) (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 11068262641749675245580) (lf 647245) (lf 3326217)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 864788446912512144) (lf 5839167513) (lf 3293515)) (node (lf 1318945) (lf 11585104751532957909018) (lf 1603340847750594628) (lf 12885426183))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 1597507) (lf 13651140118577370775602)) (node (node (lf 11879587985) (lf 13422362691) (lf 11879587985) (lf 11879587985)) (lf 6936768500368374268044) (lf 6241755205) (lf 3277089)) (node (lf 101715094446217) (lf 12550824099) (lf 14832853147) (lf 3539301)) (node (lf 123708011454623) (lf 103916399665325) (lf 131407277777095) (lf 15301927012))) (node (node (node (lf 92919001325701) (lf 12080242740) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 125907840344261) (lf 68727732019293)) (node (node (lf 1220629) (lf 13893173320) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1695943) (lf 3375413)) (node (lf 837756402579759250) (lf 846777897163456660) (lf 139103053766813) (lf 3424627)) (node (lf 11208532131) (lf 7084401006900703232156) (lf 7315742763) (lf 13892780056))) (node (node (node (lf 95118293082253) (lf 12214501430) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 4899528773) (lf 17114710206)) (node (node (lf 99516071190661) (lf 2080975) (lf 99516071190661) (lf 99516071190661)) (lf 3288703017) (lf 981902380672499858) (lf 3375425)) (node (lf 8117414157133615939732) (lf 101717107974313) (lf 123709823778976) (lf 3539325)) (node (lf 29139809902597) (lf 106115691372703) (lf 68726792429645) (lf 109961632350236))))) (node (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 105015911309471) (lf 130307497500845)) (node (node (lf 918820095555379332) (lf 138550679928886) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034107016) (lf 5436416009) (lf 3252619)) (node (node (lf 1237015) (lf 16912449620) (lf 1237015) (lf 1237015)) (lf 3288670225) (lf 12544200348022960848916) (lf 3547567)) (node (lf 2214846487) (lf 106115288703145) (lf 1859683) (lf 10470088732))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 106115691421873) (lf 202317522370608)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 103915728511147) (lf 1695949) (lf 3244303)) (node (lf 7896026205551422750854) (lf 3557187603) (lf 794709) (lf 3342673)) (node (lf 35736342732817) (lf 105015911211163) (lf 1062977070778040516) (lf 13422362631))) (node (node (node (lf 1122439) (lf 117659287601196) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 1614019) (lf 974951)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 14832738501) (lf 3227943)) (node (lf 828750302635278472) (lf 169328347856916) (lf 68725718605909) (lf 3244399)) (node (lf 123705863938193) (lf 139100906021021) (lf 1071984270166999206) (lf 85772107743256))) (node (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 1333091880732491784) (lf 918844288368394372) (lf 208915598770268)) (node (node (lf 29138736029701) (lf 138551887888456) (lf 29138736029701) (lf 29138736029701)) (lf 16040452267) (lf 6510223433) (lf 3522869)) (node (lf 51129505521691) (lf 11437512780695877238806) (lf 1135030266232520908) (lf 3449251)) (node (lf 12013854883) (lf 35738356244527) (lf 7315742821) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 17046929436) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 140200551833775) (lf 138554371571884)) (node (node (lf 385055) (lf 13087752250) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 114912455614601) (lf 3416479)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 14430126278) (lf 3227975)) (node (lf 10805829787) (lf 864792845495992488) (lf 6913024035) (lf 11543830572))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 106115691323553) (lf 1007735)) (node (node (lf 5436088337) (lf 12885590080) (lf 5436088337) (lf 5436088337)) (lf 95119232770189) (lf 1794243) (lf 3227927)) (node (lf 2214797321) (lf 12282405043) (lf 696345) (lf 3514795)) (node (lf 53330676293649) (lf 855787295844155546) (lf 1062975421309026468) (lf 688135))) (node (node (node (lf 1122313) (lf 17047060524) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 1613893) (lf 7986667575)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 14832738445) (lf 3424553)) (node (lf 50031738724379) (lf 103915996995749) (lf 68725987057693) (lf 3375473)) (node (lf 123708011454617) (lf 106115557073053) (lf 128108608659657) (lf 100065759117336))) (node (node (node (lf 7379454313395251101828) (lf 102266795671606) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716705222823) (lf 98530627489893313900199942) (lf 139104060407996)) (node (node (lf 46732801122309) (lf 14362001487) (lf 46732801122309) (lf 46732801122309)) (lf 8781505959783715651750) (lf 114912724066449) (lf 3522871)) (node (lf 121506572230805) (lf 105015642742935) (lf 1135030266232406172) (lf 3187075)) (node (lf 29139809902627) (lf 34638576148527) (lf 59930565189677) (lf 94568469331996)))) (node (node (node (node (lf 1597603) (lf 102265856147496) (lf 1597603) (lf 1597603)) (lf 99517413499043) (lf 1581121) (lf 13503516619794991923246)) (node (node (lf 1187975) (lf 12482936890) (lf 1187975) (lf 1187975)) (lf 102266259726498) (lf 1044945627757707400) (lf 3547567)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 118211594469526) (lf 3195211)) (node (lf 12819095707) (lf 1531963) (lf 15504007331) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855876) (lf 869299194305052832) (lf 1007699)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (lf 130304007577765) (lf 6241787981) (lf 3326235)) (node (lf 101715094462613) (lf 12550856883) (lf 1794139) (lf 3391845)) (node (lf 123705863954589) (lf 106115557187757) (lf 13208400242012121219110) (lf 15033171975))) (node (node (node (lf 79791760533807327459983364) (lf 12080144436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486285992611741450374) (lf 55531042086981) (lf 8389615675)) (node (node (lf 12013756563) (lf 2080835) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 647239) (lf 3391789)) (node (lf 120409073885339) (lf 846777897163571348) (lf 105180088500219139439820828) (lf 3482023)) (node (lf 2617548835) (lf 139100905971885) (lf 128108541542600) (lf 13087473688))) (node (node (node (lf 9887797112474236461060) (lf 109963377180726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121808009) (lf 8486466157489704943750) (lf 2089150)) (node (node (lf 99516339626131) (lf 16912449615) (lf 99516339626131) (lf 99516339626131)) (lf 3288719401) (lf 14698602707) (lf 3211583)) (node (lf 121508719730837) (lf 855785096552431766) (lf 6510223393) (lf 3416479)) (node (lf 55528894275619) (lf 106115691405471) (lf 8389501005) (lf 105563585773596)))) (node (node (node (node (lf 1409359877) (lf 109962437656616) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 1441187619047604256) (lf 139654017433774)) (node (node (lf 927837191354318982) (lf 126456320278586) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786292772) (lf 745551) (lf 3178765)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 794711) (lf 3342667)) (node (lf 35736342749213) (lf 11585104751532957843482) (lf 1603340847750594596) (lf 12886007872))) (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 565315) (lf 1859795)) (node (node (lf 14027071633) (lf 13423370312) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486564) (lf 7315628109) (lf 3178789)) (node (lf 6789122479188201341064) (lf 12550824083) (lf 14698569883) (lf 3359079)) (node (lf 88521223381137) (lf 103916399665309) (lf 131407277777063) (lf 16912449543))) (node (node (node (lf 110511187370117) (lf 13893009460) (lf 110511187370117) (lf 110511187370117)) (lf 26940786647049) (lf 112713432342661) (lf 1711436586065690716)) (node (node (lf 29138736029715) (lf 13422461000) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 1958095) (lf 3391797)) (node (lf 981871590655615122) (lf 1499191) (lf 139103322218701) (lf 3252619)) (node (lf 11476967587) (lf 9298023808194401632412) (lf 7449960547) (lf 10201235480))) (node (node (node (lf 112711552868493) (lf 117659958689846) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123428) (lf 44535120453641) (lf 3162371)) (node (node (lf 99516339626117) (lf 14362001492) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605713) (lf 5704933445) (lf 3408193)) (node (lf 8117414157133615939724) (lf 101717107974297) (lf 15101296800) (lf 3383707)) (node (lf 55528894308389) (lf 140200686117047) (lf 68726792429613) (lf 10469629980))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf94493c3010835 0x23fc28f89009253 0x147c29987e09257 0x147c29888e0925b) (w 0x8fc30a85b6925f 0xf3c0e484369263 0x71c0db809e9267 0xf0c1d382c2926b)) (q (w 0x1b7e3bb86de926f 0x1ddc3b149398ec6 0x194449ec7751277 0x19824a0c661127f) (w 0x1a4437049438cae 0x251e1e6866a928b 0x1294342875f0e31 0x26c2094949800a))) (q (q (w 0x1a5c382494b8132 0x253e1908346929b 0x1cea4a8c3230689 0x255637189538eae) (w 0x1a1c34249578b3e 0x1dc43524685800a 0x1a1e00280950d06 0x25663b287670e01)) (q (w 0x256e00480130465 0x1bf44aec77f0dd1 0x1cfe3bf873e92bf 0x10ca4b0c4fb0c89) (w 0x25743b04963870e 0x259e3bb877492cb 0x25ae33189698dfe 0x30a4b6c9690839)))) (q (q (q (w 0xc8c1a3496f809e 0x25ce4a2877892e3 0x1db24bac1ff0689 0x74404f49778d2e) (w 0x79412d4979837a 0x25f6102834492f7 0x1aaa4bfc1f90689 0xb1a346c0950d1a)) (q (w 0x150c32f46ab80fa 0x16dc31d83669303 0xefc1ad49838c9a 0x1d663ac863c930b) (w 0x23824c3c1cd013d 0x1dfc3b949898a36 0x26361ff86769317 0x12c24c7c6970dcd))) (q (q (w 0x16da4c8c5610ab6 0x1d9c3764993847a 0x265e19d8018932b 0x171a4ccc1a50845) (w 0x1d924cdc5930ba2 0x1a5c377499d8ece 0x267e08a83728ddf 0x108a4d0c9670ea1)) (q (w 0xf8c33b49a392d2 0x269e2ca8644934b 0x129435287710e2d 0x89414149a9812a) (w 0x20624d5c5d50716 0x20a24d6c3890716 0x51a4d7c819039e 0xf3433649b1839e))))) (q (q (q (q (w 0x22d40e789149367 0x223c3cd8018936b 0x1ce63b38738936f 0x26e63d888ed013d) (w 0x212a462c8c50031 0x181433849bb843a 0x26fe36f86fe937b 0x270611085d50501)) (q (w 0x19424e1c6050cd5 0x1cdc34789c58ec6 0x8741c3827c8d1f 0x3d41ab49c78622) (w 0x1b5a4e5c3351393 0x11c42e446d78eee 0x1c144bb8650939b 0x199a4bbc4210e0b))) (q (q (w 0xf4433549cf8aa6 0x11a24e9c60513a3 0x275624c84970982 0xd524ebc3f90ced) (w 0x84c1aa49d98666 0x27763bb873693b7 0xc3c04f49df8ea2 0x24ee49d873693c3)) (q (w 0x1dec36cc7570db1 0x279634986e293c7 0x279e123833906e9 0xb7c4f4c193013d) (w 0x27b61fd837693d7 0xfdc04f49ef8496 0x27c6190836287ef 0x125a4f9c9550b41)))) (q (q (q (w 0x644fac4470892 0x27e6323865093ef 0x1cec34986e30695 0x27ee2c485a08697) (w 0x27ea4fec3210691 0x1d5c3bd49fb8d1e 0xa8c4f1866093ff 0x28062e1867c93c7)) (q (w 0x141e28386370cc5 0x154c31bc6570cc5 0x28161f183b29407 0x144a503c7050845) (w 0x19dc48d4a0988e2 0x28361eb83549417 0x19a2507c24f0505 0xdca508c4c9098e))) (q (q (w 0x164c2d64a138822 0x285e10b8a0c942b 0x8ac50cc6050b51 0x287610b835a9437) (w 0x24e44fe4a1f87ae 0x164c2d34a218ca2 0x289649c86509447 0xa0a510c64b1441)) (q (w 0xb9404f4a27842a 0xcfc19e80189453 0x28b6125809e9457 0x28be14281dd050d) (w 0x28c62008403013d 0xf4c3364a33886a 0x28de1ec866c946b 0x27a51cc40906e5)))))) (q (q (q (q (q (w 0x64c5144a3b8616 0x10ca514c3ad0762 0xfd41fb4a3d861e 0x137c33c88fc87ef) (w 0x28fe14883b08cf3 0x27a520c21104f9 0xce44cb4a4382a6 0x291633b88ba932f)) (q (w 0x27a523c4091175 0x282a524c40b081a 0xd62505c1bb0326 0x10141d54a4b844a) (w 0x293e1de83ac949b 0x294619483e50739 0x16a238bc7170949 0x17943384a538b2a))) (q (q (w 0x290e1478a4294ab 0xeb2526c28f1499 0x293404f8153080e 0x296631c866294af) (w 0x290252dc2910755 0x1ca42834a418622 0x1b9434886950ef2 0xb8414245078dc2)) (q (w 0x70c459469585d6 0x25541a246e58382 0x18e452ec5a10e53 0xb9c1d54a5f8c6a) (w 0x572530c61f05da 0x1d9c3bc415d832e 0x11dc2e9847294c7 0x299e2c4859e94cb)))) (q (q (q (w 0x1292534c11d1411 0x27a340c6810e2a 0x200a170c0bd05c2 0x14ac3fe47158a5e) (w 0x1454238880314d7 0x1fcc38a87c7023a 0x1924325880b100a 0x1bc2405c6510c8e)) (q (w 0x67420e498b9316 0x29be08c809e94db 0x62538c4f70a1d 0x1ab2539c22d0432) (w 0x14078867f0ede 0x1ab605e809e81e3 0x198253ac2270505 0x1d2437c493d927a))) (q (q (w 0x1be604a83f10d52 0x29de1da833106a9 0x72c18b838d0871 0x29ee29e815e94f3) (w 0x2c11b4a7d819e 0xfcc1d642318462 0x24e41a24237866e 0x2a0611e826094ff)) (q (w 0x2a0e2cf86350cc1 0xd9a542c7370eea 0x106a543c0410086 0xf944b4c66112d2) (w 0x24e41a34a898cae 0xc042fc8a889517 0x193411e8362951b 0x11c42e785c8951f))))) (q (q (q (q (w 0x4741ba4a918b26 0x6ee0dd89869527 0x16b4264802f08cd 0x261e11382830b52) (w 0x167a54ac32312fd 0x1cec54bc6650c6a 0x1b8c34886930ef2 0x11842d646918dc2)) (q (w 0x2a6e0ca81609533 0xa5e17181e5052d 0x1c6a54ec085058d 0x1cac344c4a50d12) (w 0x1cae12383708e37 0x60a54fc13904f9 0xf4c0e0866f09a2 0x27ce4f989509543))) (q (q (w 0xdca551c5d10b51 0x248a552c11d070a 0x24e44a84aa78c8e 0x2aae1f183709553) (w 0x108a556c11d06e5 0xc142114aaf8602 0x16242fa859e9563 0x2a6e06a8a9a9567)) (q (w 0x144a55ac4530b45 0x16242ce4ab7823a 0x2aee4ee86cc9573 0x129255ec1a50839) (w 0x192c44447198e32 0x2b0608f8374957f 0xd6a561c4cb0b5d 0xe1c1aa4ac58456)))) (q (q (q (w 0x1d9c3674ac7844a 0x2b2649d8a668d9f 0xa52565c24f06e1 0x1dbc35142db85b6) (w 0x1b42566c0950e42 0x192c32846938d26 0x2b462c485b4959f 0x1aca352c6a50129)) (q (w 0x17cc33046978d2e 0x2b4e1e483548d67 0x167439dc9ff0e75 0xc3404f49ff8cc2) (w 0x193c1b24ad5862a 0x2684316410d821a 0x1b4256cc66115af 0x114c55c46d193ca))) (q (q (w 0x2ae60ff89fc93cb 0x2b6e08581090d0d 0x222256ec3210689 0x1a424b4adf959e) (w 0x199439d859e95c3 0x6239dc6390c76 0xd72571c0f901e6 0x18dc4514ae58796)) (q (w 0xdcc17489e895cf 0x3941a349e986ea 0x2bae190836695d3 0x167a542c7771509) (w 0x2aee2c48a811576 0x99a576c23906f1 0xef41ad4aef83fe 0x14cc48d4af18662))))))) (q (q (q (q (q (q (w 0x1c7e38f84a495e7 0x198a57ac38706b9 0x10ca57bc6570a9e 0xe044f74af98622) (w 0x2bee2cb864493df 0x1a6a57ec0690935 0x1d9c3a9469b8ebe 0xa1257fc62b0eca)) (q (w 0x152c3334b0180d2 0x1c2e3af870a9607 0x2c163b7867f0009 0x2c1e03e81bf0305) (w 0xaf2584c29103d5 0x19da585c2110522 0x298c3314b0d8812 0x2c3e1a386e18dc2))) (q (q (w 0xdda53ac06114e9 0x12ac2b54b11849e 0x146c485456b8ade 0x27c0cd811b0adf) (w 0x10e421a830f02e2 0x70447987b914f2 0x5c61c6865b0ad6 0xe6c332829b15b9)) (q (w 0x1dfc37987790dba 0xd9437686e90ece 0x10ec0bb813f020e 0x27c32b831700c6) (w 0xfe420084031136 0x192c190817107c6 0x150c1c6898d1102 0x15ac0e088f30f72)))) (q (q (q (w 0x1b8454a41718cb6 0x199644d819b8cae 0xee433246e187f2 0x196c2b581c1086a) (w 0x150c0b888290dc2 0x192c5128adc8ccb 0x19941c188810dc3 0x1f8c0b8882903f2)) (q (w 0x171a0b8c52f1166 0x18b2332c24d0c32 0x12bc2b346ed89ce 0x17e43334b138952) (w 0x5c62938170962b 0x5dc0248047027d 0x100420183e1013e 0xe3421c843b07f2))) (q (q (w 0x2c6603180c2962f 0x199a58dc1cf0b05 0x17e43258b1d927e 0x19da590c871163f) (w 0x2c6c5904b239462 0x202a58dc1710a86 0xd1c2c180ed0392 0x1ddc38387630dce)) (q (w 0xc8433387750efa 0x2c6c3e987cf0bf2 0x2c6e0b8852f0a86 0x1f64590c4f11645) (w 0x2c9626d87d30f06 0x26c4024811b013d 0x2c5c279830f00d2 0xe34261857909b6))))) (q (q (q (q (w 0xfe40bb83e0962f 0x18c53c843b0292 0x15e41c68b17062e 0x50406e8346962f) (w 0x27c383811b0dce 0x19cc33382ed0efa 0xc8403484f10cee 0x1e7c43888a90bf2)) (q (w 0x150c32d8343162e 0x15e62bc84db0532 0x22c43da8b2111c1 0x14ac28d8b250af2) (w 0x2c6c0b884db0a5e 0x2c5e08e81468af3 0x14440e6864313d1 0x22c4034811d028e))) (q (q (w 0xe14295851b1152 0x160a58dc79f115a 0x104404f4b2589e2 0x190c1ba4b27881e) (w 0x263458d4b298a22 0x278618b89e09637 0x15e458d898d0fa5 0x222a2bcc1710a5e)) (q (w 0x150c33b84090336 0x66e2bc898d1032 0x1b9c328863312fd 0x1df43bb87070ec6) (w 0x2c6e2fc86670eea 0x21c4595c1f90dc1 0x2cb60cd85791032 0xd12597c32112fd)))) (q (q (q (w 0x2052348c73b0d22 0x2c842c14b1b9636 0x2cc6512897e9643 0x26bc2958b21103d) (w 0x2cac41187c90f16 0x15e40cd8b2d1636 0x14bc2a181710ae2 0x1ddc3b18ace82e3)) (q (w 0x150c58f419b8eea 0x7e41f988168af3 0x265c4b8834d06e6 0x51c0a1805f01ba) (w 0x15e458d8383023a 0x199c3be87070dce 0x15e60e785430bf2 0x265e1fe83fb013d))) (q (q (w 0x1a44d8811d1111 0x52406e894f071a 0x5c42bc8069071a 0x199c3be87070dce) (w 0x23640e785430bf2 0x244a2bcc1710f8a 0x5c42bc89af8a36 0x5c429787eb1176)) (q (w 0x2c6e29d850e8af3 0x15e458fc5271235 0x66404f457982e2 0x2cce29588e8965b) (w 0x4120b8c1710af2 0x73c2b54579806a 0x45409f4b358382 0xdc408c8a2c966f)))))) (q (q (q (q (q (w 0x164c2d54a2d86e6 0x88450a45ab8442 0x2ce608b8510942b 0x1fda59dc5271165) (w 0x1b9c4a74b3d9322 0x192c328876d0e0e 0x2cfc0768b3c967f 0x21c445688a71676)) (q (w 0x2d062f98b1c967b 0x10ea5a1c4710a1d 0x26443fa4b45871a 0xfe421b488f911e) (w 0xf8c21b4b47876e 0x11a622384689693 0x30c267807d0ad9 0x1f141fb88a29697))) (q (q (w 0x2d3e29787ea969b 0x21fa5a8c07d02f1 0x159a5a9c6490c96 0xeb25aac4a7095a) (w 0x2045154b578a7a 0x2d6629e8b5702f2 0x18da521ca430585 0x149c2b74a6394c6)) (q (w 0x2d6e1908a8e8adf 0x2d76293852f0fc5 0x290415e85d312f5 0x28be1c68211145e) (w 0x2a3c0f28a91122d 0x7fc37482bd122a 0x1d84510877f03da 0x220441483210ca2)))) (q (q (q (w 0x1ba606e85270ade 0x191c5a98b431109 0x6451786e90c96 0x14f40bc80f301f2) (w 0x30c26185670a76 0x26c18a806500fa 0xf3c59a8b13012e 0x2d3204bc65b0ad6)) (q (w 0x1d943b387790c6e 0x150c5188abf0ca2 0x1ee2374c65b16aa 0x25c37489178a4e) (w 0xc5421b409787c6 0x196c2b583cf166a 0x149c44046e9812e 0x1aa63a486a8945f))) (q (q (w 0xf3c3a4cb35086d 0x2cf432d80970ad6 0xaa457181789483 0x2b8e0a983af0522) (w 0x2b8c3b28a631135 0x149c3dc809f0ca2 0x2d54589856b0a86 0x192c5174a638cb6)) (q (w 0x1ba4520830d14c6 0x2cd42b583cf012e 0x212204bc65b167a 0x25e0b880970a4e) (w 0x2d72374ca311145 0x2cd45924097812e 0x298e26d85829483 0x129e25384ad0ad9))))) (q (q (q (q (w 0x12b61fc88fd07ed 0x1452589c65b1482 0x22543744b4388e2 0x2c4c2a1893f0c6e) (w 0x12c2589c65b1482 0x2c4c5a6c7a50f5a 0x2b9a589c5610ab6 0xc844374ae78a86)) (q (w 0x202c076834712e2 0x1ddc38387630dce 0xfdc57387750efa 0x2d7e32d84a71462) (w 0x1c02381050281 0x2c4c5af800f0092 0x196c59a83431482 0x26425b0c9331627))) (q (q (w 0x19423d6c7a50f5a 0x203c0768a8b9516 0x1d2632d874896c7 0x25c2573c93f15cd) (w 0x1d8c373880b01da 0x1dd43be87770e0e 0x1e6c5904b658c6e 0xedc5738b6516cf)) (q (w 0x2c4c5b084a70e92 0x1d2632d8b350a86 0x26c602480471361 0x1d9c3bc8637111d) (w 0xfdc32885430eca 0x2cd421589b114c6 0x236457147658cb6 0x1e944c8488f813e)))) (q (q (q (w 0x2b8e08d85148f4b 0x2cd43d28677111d 0x58c3b283cf0cb6 0x1d963a4830d062a) (w 0x1ddc3ba863716cd 0x298c3b28ae7138a 0x1d962a1865b166a 0x10ae21589b116bd)) (q (w 0x2d8a3bac0ed161d 0x19dc447c8890642 0x1d2418a87650856 0x1e5c43d8b208857) (w 0x2cd4215864b157e 0x2c84427442b8cb6 0x2cd4215878f1086 0x19c5a5442b8cb6))) (q (q (w 0x14bc3ee474989e2 0x26c65188b4e8ecb 0x196c3a487651266 0x10ea3a4c1c90ab6) (w 0x7241a187490722 0x40a3a4c7ad079e 0x26440bc8015001a 0xfdc0a983af0552)) (q (w 0xc341e781c9013e 0x26c421a47ad862a 0x1d9418a83cf0392 0xc441c887650f4a) (w 0x26423a4c3430e92 0x2d3a3b2c87510f6 0x14bc3e889b193ae 0x1d262a1874916ca)))))))) (q (q (q (q (q (q (q (w 0x1d243e5c52f0f95 0x5c459e80970856 0x1a8c3b786b8812f 0x1d2633d88ba8857) (w 0x298e295852711c5 0x252573c5150f69 0x14f40bc442b8856 0x2c4e308867c961f)) (q (w 0x25c5314b218c56 0x2d2e29588a8967b 0x275c4074b5f812e 0x14ac4eb88e896c3) (w 0x22444c88b6496c7 0x14ac46e88bf16c6 0x2d7c59e80970a86 0x23762958876812f))) (q (q (w 0x19ea59ec52b1121 0x79c3224b5f87f2 0x2d8e295883e83cf 0x295a5b4c2910031) (w 0x265a52bc3c3066e 0xe0c218814700ca 0x2d74531811d0dca 0x2d5404b85270ade)) (q (w 0x245c59d83cf0cb6 0x1f240ff87e496d7 0x2dbe1c1843496db 0x27c4cb81b516ba) (w 0xc341e7865b16aa 0x2cec5b58917062a 0x1a40a44917812e 0x2d5659388ba9677)))) (q (q (q (w 0x245c45388ad1321 0xfcc1ff88a29323 0x2dc61c1843a96d7 0x2dc43ee8783132d) (w 0x374074817900fa 0x1b9c1ce89710296 0x1df43bf87070de2 0xc8c32b86370ee6)) (q (w 0xf3c0e4854316d6 0x265a3eec93307c6 0x24ce1ff87c511fa 0x7243ee8315086a) (w 0x19dc4514b6b879e 0x2dac1c183430f5a 0x1e943ee83151266 0x1eb608e85148f4b))) (q (q (w 0xc5449986790f49 0x7245b746798fba 0x3a433b87ea8f4b 0x1df438386e712e2) (w 0x19e42a187a50c6e 0xf3c3ee83151266 0x19e604b89171322 0x1dd23d2ca47012d)) (q (w 0x1e9444583230cae 0x291433c87f70a86 0x15ac5208b328f4b 0x4fa3eec3ff0cb6) (w 0x1240038047020a 0x1f744cb4917801e 0x2cd41c18917094e 0x4123eec3430cb6))))) (q (q (q (q (w 0x2d944514917822a 0xe0c3ee84389323 0x26423eec65b166a 0x29062a183ff07e6) (w 0x2916024804b06f1 0xa3c5228979086d 0x15b426684cf0586 0x15ac1db833716ae)) (q (w 0x129e520865b094e 0x2d942b5c52f0fa1 0x1f742a184a71483 0x133426782c2894f) (w 0x1f760058104899f 0x29161c183b70869 0x291433b85431321 0x129c59a83151266))) (q (q (w 0x26464d884a78cb6 0x1f824d8c12106e5 0x2902522c51b0a5e 0x19e43d284a71322) (w 0x213a253c0970a86 0x25c2538839131a 0xe9c15e409782e2 0x27f20b8c3c302fe)) (q (w 0x2c1c0b880dd03da 0x15fa253c3c300fa 0x25c29388b30dca 0x44c27d80da8cf3) (w 0x64258815301e6 0xa3c1488a2b013e 0xb1c15f8a9d0102 0xf0c163807d0786)))) (q (q (q (w 0x1e9651583aa81b7 0x2da215ac081056a 0x2c1c16180f301f2 0x5fa4c8c3c300fa) (w 0x1e92520c3c31486 0x26445208081055e 0x296a06dc3c301b6 0x3cc07c80191456)) (q (w 0x13c445442af8786 0x25c24c8c52b0b0a 0x29062828a2b944a 0xd9a521c93f0c6d) (w 0x60a59ac1070472 0x2043d242af855e 0x1d623d2c3c30552 0x5541d647598efe))) (q (q (w 0xad61e182b496d3 0x19e45b5c52f0fa5 0x2dbe0768b3e8cf3 0x19e643886790fee) (w 0x36e06d82b5055d 0x25c06d8a470cf1 0xf0c3cf88ad114e 0x101c4c8809e81b7)) (q (w 0x22cc3cf88ad080a 0x1f740a042b58a4e 0x11c424782eb04ae 0x144428a867d09f2) (w 0xde41c288bb0afa 0x22c408e82b506e6 0x149c28d88a91166 0x1e7c04b83430a56)))))) (q (q (q (q (q (w 0x19e406d82b5866e 0xde4175874881b7 0x22c40dd811d080a 0x22b4293851b1166) (w 0x36c33c83370f3e 0x25c4c88b5481b7 0x22cc33c879f115a 0x28041bc47498a4e)) (q (w 0x144428a86430fbb 0x22ec45888b7023a 0x290a4c8c6490c8e 0x1d244c8c9911482) (w 0x280606d888b0cf2 0x29063fb855316c9 0x83433f876f0d7d 0x1b94520467f800a))) (q (q (w 0x222c5008a418a4e 0x167a06dcb6b01b6 0x186433e4a018c76 0x291e2ca81ea9487) (w 0x229c3a487a5055d 0x1e7c06d80970786 0x134c15583aa855f 0x40c01b8a570182)) (q (w 0x60c19b8343055e 0x5fc0ab84b102aa 0xf0c3cf80db0f4a 0x19e43a488ad012e) (w 0x26445b542ab914e 0xaac44587490cf2 0x2d9415a888a8557 0x1fdc29787d30aa6)))) (q (q (q (w 0x222a155c6790556 0x1e7c4568a4114ae 0x36c15580bd0cf2 0xad605e89ea855f) (w 0xde2157c2af16d5 0xcdc0dd811d05ba 0x146c44588b31162 0x1e7c15a8b650a4e)) (q (w 0x14bc3e98553115a 0x19e415582af0fee 0x167c44140db81b6 0xd2443a863b14e6) (w 0x1ddc3738737094e 0x7b43b687630e0e 0x1794328807d02e2 0x5fc06e80f3126e))) (q (q (w 0xfdc55f807d160e 0x1bc20b8c3cf07f2 0xe7436e82ab8efe 0x226c190865712e2) (w 0x52c293857f1102 0x1f4583817f01ba 0xabe0b883e3079e 0x1bd2253c96506c5)) (q (w 0x1df41ce86798e0e 0x5f40a5c6370296 0x1ba2378c0dd0a0a 0x28aa0b8c171055e) (w 0x5c419186570de2 0xf8c1578a31157e 0x5c606d83cf012e 0x10da157c13d0185))))) (q (q (q (q (w 0x2dc406d83cf02e2 0x23ca0b8c0db079e 0x5c426d85270afa 0x16413e4171812e) (w 0x5c60b88b5c8dd3 0x15fa341c6830009 0x10da0b8c171012e 0x7f434246f187e6)) (q (w 0x223a37ac327064a 0x1cde06d8171168e 0x1fcc3a4c5530ee9 0x1dd6319862f0c96) (w 0x1ac4354c6a90129 0x1e962388ae08eff 0x1cde0b887750e6d 0x1cda3bac4710b89))) (q (q (w 0x36e06d83b70de2 0x1c1c28286e712e1 0x202c3fa876d16ca 0x2d942bf889a8dcf) (w 0x1b9e29386e70aa6 0x1b9a378c5890b6d 0x36e04b817101b6 0x11d20b7c16f14f9)) (q (w 0x112423941718892 0x11d6224847688e7 0x186a23bc4df0c3d 0x111c232461b89be) (w 0x13f622584fc88cb 0x96a30fc56f1255 0x12c12a425b8096 0x187626f861c84ab)))) (q (q (q (w 0x96212bc04b04ad 0xb8c4bd42598096 0x48e02481228dcf 0x492093c049024d) (w 0x136c27941258092 0x1b6023806c89b7 0x1ba035c04700d5 0x111c233406f808e)) (q (w 0x13ce1998a1688cf 0x19f2170c4df05c1 0x10408847378812 0x13ae26a84ea8223) (w 0x15a237c04508dd 0x10fc22d4057807e 0x185e26c861688b7 0x90a2c8c4450b21))) (q (q (w 0x10c12042438086 0x91602182448483 0x287a447c0691355 0xcdc52648f38666) (w 0x25ee2248a649257 0x24c22d5c5d10b55 0xcdc1b949318c9a 0x26ae2b28aa09323)) (q (w 0x27524f5c4110ced 0x137c53049d593ea 0x261e006898693eb 0x28b250bc04115b5) (w 0x12bc5ac4a1f870a 0x1634580049457 0x252345c6a70129 0x1c7425240958d46))))))) (q (q (q (q (q (q (w 0x1a8e3998590894b 0x18f22c8c7310b21 0x1d7431e46a78eb6 0x1c763ab87548c7b) (w 0x1a9a389c72f0e25 0x1d9c31e46a78eee 0x1b6e38386da8c7b 0x1d0a369c7070da5)) (q (w 0x1dbc04a47078ede 0x1a0e3b88682812b 0x1c3a38bc7710e2d 0x1d7c357470f8ebe) (w 0x1b063af86c08d5f 0x12363c75f0d8d 0x1cb425240058e5a 0x1a7637d869c894b))) (q (q (w 0x1ada350c6fb0d41 0x1bec36146b78df6 0x1b2e37d86ca8d87 0x62226c44d0031) (w 0x12a400c4447888e 0x112e22580188953 0x6221ec43d0031 0x12bc00c44498892)) (q (w 0x1bee3d08018895f 0x62396c8c10031 0x20f400c472f917e 0x1cce40e80188e63) (w 0x623a1c8d90031 0x1fec00c475591a2 0x1d6e46480188eaf 0x623aec8590031)))) (q (q (q (w 0x21d400c475f914e 0x1dbe3eb80188ecf 0x623b8c8d50031 0x542584019919a) (w 0x3600684b0802b 0x11ba00bc0170961 0x5c2237c4d70882 0x1374239417189ba)) (q (w 0x11d626e847488e7 0x10f2258c04b0dcd 0x134224443d8f46 0xf601e86fa8893) (w 0x25ea26bc7ab0e59 0x1ea439744dd89ba 0x1bee3c787308dcf 0x1d0a396c78b0e65))) (q (q (w 0x1ef43aa472f8f8a 0x1cce3c387568e63 0x23123a1c7b50eb5 0x1e4c3ae47558f62) (w 0x1d6e3cf875e8eaf 0x1dba3aec7970ecd 0x1f043b8475f8f06 0x663dc80188ecf)) (q (w 0x28aa3b7c89516cd 0x17f410647718786 0x2c1434286bf0e32 0x21e01980868d7f) (w 0x343bbc0150ea9 0x12ba3c1c8ed0522 0xcfc1d8415b82b6 0xd923c3c4af02b6))))) (q (q (q (q (w 0xcf41d8478b8642 0x1c623c3c53d0f0e 0x19842a485550ca6 0x54c1d7478f8cce) (w 0x20aa3c9c3f7013e 0xc543c9479f8be6 0x30a3d0c3b7061a 0x10241d547a380b2)) (q (w 0x101c1d747a9866e 0x944397440782a6 0xc9c34247ab954e 0xcf425747b1864a) (w 0x14c43ec47b5867e 0x14d447147b98a66 0x1baa3dcc7b90fc6 0xc843c583470dbe))) (q (q (w 0x242c29187e28f7b 0x4644c847c1925a 0xe0c2188ad50f8b 0x50a3ebc3f3076e) (w 0xd9c083814104ea 0x17a44d442758472 0x1edc34347fb85f2 0x24540fb88cb11e2)) (q (w 0x16a42648466903b 0xbf4316483d8b5a 0x1dde00b877690b3 0x21d600b80150e65) (w 0x229e00b8015136d 0x106a45fc4710925 0x18fc28748c185f6 0x232623885c5118b)))) (q (q (q (w 0x233600a80170df5 0xa2e00286d50515 0x112a36ac46b0a29 0x13427b84f9002e) (w 0xd5a468c5150a22 0xd5246ac33501ee 0x106a46cc333042e 0x3a41a3492d860a)) (q (w 0x54006875a92f7 0x343ab4991802e 0x2332515c017002a 0x19dc42748cd801a) (w 0x290602a8266945b 0x28ce21d83151465 0x16e2453c00d114d 0x13842c04a4d8b12))) (q (q (w 0x299622985a094c3 0x29ce07180ef1291 0x171453ec2eb08ed 0x2a8623885931522) (w 0x29f62e28a7d0b91 0x167c4efc9df0c4d 0x3400a875c95b7 0x19ca570c87b002e)) (q (w 0x2d563138b478c22 0xdd40cc80cd0249 0x7ec2cf412586e2 0x217e42f8a2a96b3) (w 0x106a43ac00d10e9 0x22b44c84a2b937e 0x10d41fe8ad4915b 0x5840bd49918876)))))) (q (q (q (q (q (w 0x2d9633b890882f7 0xf8c5894b6787c6 0x106c5b8c6271627 0x1dde006877696e7) (w 0xc725bac9bf0689 0x169a5bbc09d0132 0x167a5bcc45d0b9e 0x17322f3c5e70b16)) (q (w 0x1c743714b7b88e2 0x26461e8899096fb 0x1cb25b9c30116e5 0x2dfe0068017002a) (w 0x20a25c0c22906b9 0x2e0e3e4857f0a52 0x1d62411c82316fd 0x106a221c443088a))) (q (q (w 0x10725bfc2f507ce 0x9825c2c1a107d2 0x173c5504b8785e2 0x9842cd86269543) (w 0x166e17b82d505b2 0x2e26225844d0c89 0x2e2e1eb83d90fdd 0x2e3626a84d90c55)) (q (w 0xd6c1ae832f0725 0xcbc1bd8356971f 0xf341ec87f69723 0x110c19488729727) (w 0x212411589148887 0x1a943098718972b 0x992309c6830d0a 0x5a5cbc2610042)))) (q (q (q (w 0x10725ccc217153a 0xf8c5764b9b8352 0xdec1aa4aed84c2 0x7c42cf4b9d865e) (w 0xbf4182883883e3 0x2e863258850973f 0x19425aac71d16a9 0x2d725d1c59f0c62)) (q (w 0x23b43bb4ba58afe 0x14cc2bf89008eef 0x1d9a476cba50fbe 0x23e400b800d002a) (w 0xb5c56684ea91f3 0x1a12566c6270c5a 0xffc1b9432d865a 0xdec1ff8370974b))) (q (q (w 0x1d1430b4ba7865e 0x2eae12282649753 0x2eb613381d704c9 0x1fa25d7c0810075) (w 0x11bc2dc4bb18a5e 0x2ed60d5868a9767 0x19125d8cbb1120d 0x256420d4bb789ee)) (q (w 0x164c2e785a89773 0x7c62c681f09777 0x1d72543ca870f29 0x17dc32f4bbd866a) (w 0x3fc00c4bbf8aa2 0xe725e0c80701ee 0x1c6c2ab4bc38316 0x1c6e29a88de8aaf))))) (q (q (q (q (w 0x108a5e2c2f10c4d 0x26a25e3c3030356 0x1a0a5e4c7b71196 0x2b4a5e5c6a503de) (w 0x9442e34ad38456 0x1fe44d44bcd8b2e 0x16343424bcf8f0a 0x6141ce4bd18e32)) (q (w 0xb5c167826097a7 0x3fc07b875497ab 0xfa45e9841c97af 0x2f662c58b5897a7) (w 0x2f22355c3150d55 0xcd43224bc991e2 0x177c3ac4bdb89f6 0x266618289988bbf))) (q (q (w 0x2f761ea80f706b5 0x2f7e08f84f91411 0x2f863f980ff0eb9 0x2b62519c3c91465) (w 0x1c7a5f1c5f905fa 0xe742ee81510d6e 0xe7406585dd8736 0x95617582548d6f)) (q (w 0x2d625f2c5c90b8a 0x25cc31b4be78bfe 0x19844b9834497d3 0x19825f5c5f303fe) (w 0x17fc5f6c9530ef6 0x1c743164be797ce 0x2fc611e826497df 0x189a530ca6115b1)))) (q (q (q (w 0xf2c3fa49a19342 0x268e4d1866697e7 0x197c32986550e3d 0xbf42fa8aba97eb) (w 0xcec2234bf783f6 0xdfc1ba4bf98672 0x17bc5ec4bfb865e 0xdcc1298a6e8bdf)) (q (w 0x29be1c1899706e2 0x2aaa5ecc98f0699 0x7f45e54aab8472 0xcc41de83549797) (w 0x277c2ce4bfd843a 0x2ffe201867693bf 0x2da2600c1e50525 0xcf452d4b69867e))) (q (q (w 0x300e104834894b7 0x11ba600c2e31801 0x19d2386c6830e1a 0x1c0a602c2e905d6) (w 0x68c20e4c078e3a 0x195c4434c0987da 0x89457a4c0b90de 0x303e2c985c8981b)) (q (w 0x1502453c895114d 0x131c2d840d781ae 0x304e1e68ac69823 0x2a3a60ac9a506c9) (w 0x290260bc95d134a 0xbb430e4a418da2 0x10ea60cc6770ce6 0x187260dc1c5062e))))))))) (q (q (q (q (q (q (q (q (w 0x307633b86730802 0x19cc33b840f0c39 0x308616c86f8983f 0x1834611c4cd0cd9) (w 0x25d2613c66b184b 0x17d431349758642 0x30ae4df83469853 0x2272616c1ff14cd)) (q (w 0x1da617c85303fe 0x283204ac0950d3e 0x131c234469f843a 0x16a430184669863) (w 0x10ca619c5950b5a 0x7b41ad4c3595aa 0xce41288378986f 0x30ee1e48b9c9873))) (q (q (w 0x124c61ec44f0b39 0x310631f8ab6987f 0x310e01580350505 0x1bd61a686f5068d) (w 0x26a4622c6530cc1 0x3112623c2f90ff6 0x7fc1304c458bd2 0x2fb2625c3051893)) (q (w 0x297e0ff85a314be 0x197a626c5ed0e31 0x199a627c59d0c6a 0x265c61a4ad795ae) (w 0x30b261ac1c5036a 0x28041a24c2d8be6 0x1ec406f834698a3 0x314e352868b0d06)))) (q (q (q (w 0xd341a280e70f61 0x315e31a859c98ab 0x108a62cc5430afd 0x168a62dc303035e) (w 0x6bc4d44c5d8be6 0x106c2118c0907d6 0x3186182826098bf 0x19543314c63847a)) (q (w 0x199a633c54518cb 0x18e43304c698a8a 0x31b61f1841a98d7 0x277a637c6110cf6) (w 0x253420d49df8be6 0xccc19a89b698e3 0x48c0cc867698e7 0x31d6287851509f2))) (q (q (w 0x1fea63bc4c108cd 0x22723fdc3090bee 0x108a63cc8370bfe 0x17c43304c7b835a) (w 0x18ec2db4c7d8ca6 0x1eb263fca8f047a 0x7045a24c8188e2 0x2a4055862c968b)) (q (w 0x2a4412a87748153 0x6d404f4c838b26 0x321e1358494990b 0x168a642c1c51909) (w 0x7dc3424c8983fe 0x323607083469917 0x7dc10487b10d06 0x32464ce8650991f))))) (q (q (q (q (w 0x263c1a380ed112d 0x18c431d86510eda 0x7fc53f86509927 0x225a53fc6310c76) (w 0x190c2884c958a56 0xe1408e8b28992f 0x2264437824f1653 0xdc264cc6490c96)) (q (w 0xc84437824f070a 0xb2c2db4c9b863e 0x1ec464642cf859e 0x69c167868b0d0a) (w 0x25344c7841d033e 0x19443b0876d0e7e 0x1b1c3454c9d8c8e 0x328664a8890993f))) (q (q (w 0x93c14282b50291 0xc8464d886f070a 0x5123cdc8950f36 0x51a44ac1490322) (w 0x108a64dc3850232 0x32960d38ca38612 0x1db44a68c9d0835 0x283a64ec6470ca2)) (q (w 0x310c48b4a0f870a 0x21bc1c2824f06ea 0x2a2c18f83210f36 0x225c07681630686) (w 0x1e6e65080690ba6 0x11c41278c410b91 0x1924325889910de 0x15ac65085d30f36)))) (q (q (q (w 0x1eb4437456b912e 0x22643e884711442 0x205c0ff851b0a5e 0x225c0768ca10ad6) (w 0x226455287d08ad7 0x21bc1f1851b0a5e 0xc7c1908817193a 0xd1c0ff81f70412)) (q (w 0x19443b6898f069a 0x324c3cc888d1126 0x15ac44f864701da 0x1dbc451456b912e) (w 0x186420086748edf 0x224e49d859e8f37 0x1dba44fca590689 0x15ae2b5888b039e))) (q (q (w 0x1dbe582870908b5 0x15ac44d8527112d 0x2f643b6456b9942 0x1f442978896922f) (w 0x31ac1a2456b8ad6 0x313249dc2050bfe 0x1a1433085490aaa 0x3ac31c832514b2)) (q (w 0x2f661a6834501c2 0x1a422a4c54918c9 0x4641bb4691840a 0xc3c4cb809f1883) (w 0x2f42626c38d062e 0x8e413e4bd18b16 0x194c2f6866098cb 0x324e26f867298d7)))))) (q (q (q (q (q (w 0x345a683411711 0x7e440a4341802a 0x5c1a04c9d906a 0x112428787428683) (w 0x2d3400a80170896 0xcd41c489c89943 0x276610d89d89393 0x7aa268c4d11585)) (q (w 0x172a561c2e505d2 0x1ab22e5c5d308e2 0x200443a418f831e 0x20061988a4e8d5b) (w 0x89c10a84490b91 0xcec56048758b26 0x3b407287de949f 0x9fc05c82829583))) (q (q (w 0x32a619c8448994f 0x51a2e0c5c102e1 0x51a655c1430056 0x9441ba406f80de) (w 0xf541ae4cad8672 0x32c62f98a66995f 0x10ca659c5f30fc9 0x26344074cb587e6)) (q (w 0x11c0258284996f 0x10c41778c849973 0x32f61e58b909977 0x32fe45783011089) (w 0x33064588301108d 0x2f82661c4c908d1 0x23541aa83570426 0xf041d64cc58fe6)))) (q (q (q (w 0xefc1ab4cc78662 0x276e19989da9993 0x88c3974ccb8e86 0x89c1434ccd8426) (w 0x265a668c061199f 0x32e41b8828500ce 0x334e0f986849973 0x125266ac24f06e9)) (q (w 0x1caa66bc06108c2 0x87c143472b8672 0x336e189805919b3 0x337613f802d0509) (w 0x2fb62f98bed1961 0x337e125840f06e1 0x3386024804b06e9 0xdda03cc07902f1))) (q (q (w 0x299a671c0490096 0xd2e2fa82050696 0x9f2672c61d0ce5 0xf5c335402f805e) (w 0x10cc2008c8499cf 0x6641b84ce98876 0x11544a44ceb86ea 0x9242e3445188a2)) (q (w 0x164c12d44558b2e 0xdc14385ad05ba 0x33b6005802b1886 0x3212677c2b90c1d) (w 0x33c62198435061e 0x16618b8059050d 0x2aca57cc3d115f1 0x190c2874ab3840a))))) (q (q (q (q (w 0x33d62b2866e99e7 0xcdc125840506e1 0x329c0368282880b 0x265c4d8809e80db) (w 0x11ce026847299ef 0x247a67bc64119ed 0x17446074cf98bf2 0x33c460d8996981f)) (q (w 0x93c2e98cb8932f 0xcec3ab4c1b8c82 0x175453a4cb98672 0x174c60d89cc94eb) (w 0xc3c67b49cd849e 0x11c44e685c9062e 0x30f24e6c5d3049e 0x87c3744c1b8bca))) (q (q (w 0x30f619b83708dd3 0x93c6074cf787e6 0xeb453d867099f7 0x2b43144a7b8776) (w 0x5b40af4cfd815e 0xac41d680c309a6 0xe401682ad054a 0x297a156c07b0012)) (q (w 0x5439744d38be6 0x1ef252fc8fd002e 0x88c1ac4cff87ca 0xd12681c0fd1a03) (w 0x3452f46d18da2 0x5543974a5f91fa 0xf0c0c1817d0102 0x5c602681709a0b)))) (q (q (q (w 0x137223ac04d08e9 0x132c04344dd809a 0x132e1988c72810f 0x23322e0c04b0b81) (w 0x1eac55f48439086 0x1aae1e786aa8f57 0x2f72466c59316f1 0x17546684b79866a)) (q (w 0x31ce2ea8cd697bb 0x2ba2374c3130dd1 0x173c6414ae98646 0x21d62e888749907) (w 0x27a24c3ca75130d 0xee43c949e999c2 0x1ffe3ff8bce8f27 0x1dba53ac00b1865))) (q (q (w 0xe044cb476f887e 0x27361c089cc932f 0x31fa5ccc3d51731 0xf3c61a4bcf8c9a) (w 0x114621f84509867 0x184a591cc931645 0x2e34566461389b2 0x2e361848c46959b)) (q (w 0x2b3261ac09b0c39 0x18c09f4acd8086 0x18fc2d34c47871a 0x31fe0ab85408c7f) (w 0xeb2377c6ef0e79 0x8445844c938786 0x1612584c33d0b2e 0x10ac0d84cd182de))))))) (q (q (q (q (q (q (w 0x335e1c183728857 0x341e0fe81ef0d09 0x199a664c0fb1991 0x7fc35f4d098a9a) (w 0x2ce627c8b388d7f 0x10d416f80b91659 0xeb2596c0470876 0xa3c15e4d0b82ae)) (q (w 0x3dc10b875c9a1b 0x2ef61998bbc9a1f 0xd6a688c081058d 0x7ec4f14d138436) (w 0x55c0bf49e38bfe 0x345e14682bc9a2b 0xd741aa833317c1 0x100c0b0817897c3))) (q (q (w 0x6d41704d19885e 0x60a68dc675086a 0x346c2178d19161e 0x1e5c43d888919d2) (w 0x2ef4018833106a6 0xd4e0b188d517c2 0x10be07d85290f9d 0x10bc44087650b01)) (q (w 0x10d416f83190182 0x331407f8d0f0876 0x23545f0835306ae 0x10bc440431982c6) (w 0xd4c1ab83190392 0xd4e1fa83ae8633 0x21f2217c3f90755 0x26745d143198632)))) (q (q (q (w 0x1ed451f47658e72 0x26f243dc3c302ae 0x3ac3d84a3f87b6 0x2e8e1988356961f) (w 0x1b7c4b38a59068d 0x3316317866097c3 0x25d2611cc230cd5 0x296a674c41b137e)) (q (w 0x1e8420a4d0f8786 0xc843778a8e9a33 0x346616f8d188ddf 0x5a68dc607002d) (w 0x21ec00b4d1d8c12 0x5a68fc0110016 0x44005887b010a 0x348e190810c9a43))) (q (q (w 0x21944408ce91165 0x20a2674c9151052 0xc144094d25860a 0xc8439d88829a4f) (w 0x199c3be898f068a 0x277461689208e77 0xb12694c92d0dfe 0x30b2695c2191a36)) (q (w 0x215445a88710dde 0x301e603841a8ddf 0x27e2377c6ef116d 0x34a44364ac99592) (w 0x1c02696c8bb185b 0x247445b892d0eca 0x253449648b79a5a 0x7b42cf4d2f8eda))))) (q (q (q (q (w 0x2c2c1898a3a9a63 0x2ee45674a3b8022 0x2c261248b089773 0x2a164968a850dfd) (w 0x34ce06e85430305 0x24b44acc959159d 0x34de68e89249a6b 0x34dc1624d398586)) (q (w 0x2c43d82911a42 0x5a69bc3c30022 0x34dc15b892519ea 0xf0c008800b10f6) (w 0x21ec1488d211a72 0x34de1e180110016 0x18b413384e112dd 0xb0c15e85e503da))) (q (q (w 0x8e42c381ea92df 0x221a69cc2610b3e 0x34d645c882f1a6a 0x1612638c3e318e1) (w 0x21f429388810ac6 0x31c6638876d159e 0x37407481490fa5 0x22bc43888551442)) (q (w 0x2e4060838f18e2 0x7b410b82f1056a 0x34d468e82c50586 0x1ea4217800b10f6) (w 0x34842068a3b07c6 0xa441e183ab1492 0x31c60088d37067a 0x1f9448185291229)))) (q (q (q (w 0x34de1f18a5a9a6b 0x34ee31d863106c5 0x5a69ec4cd02fd 0x85c4364d3f899e) (w 0x21c45398ab89a83 0x22bc3ce88ab114a 0xf8c39e8a85131e 0x195432983ab0b3e)) (q (w 0x2a12539c5f30c6a 0xcf457d4d439a6e 0x2c43d801309fa 0xfd452d4d458022) (w 0xfd61e18011190a 0x10dc21d82af07ed 0x37469f8182855f 0x2c43d87a107ea))) (q (q (w 0xa4469083c30022 0x351e29688769a7f 0x10bc4368a211111 0x1e8415e821703da) (w 0xa4469083c30022 0x60a69fcd3f067a 0x1f5c00b8103099e 0xaf410b83f51a7e)) (q (w 0x21ec1e180130f42 0x348414880110016 0x30e409b837087eb 0x27d42e647d784a2) (w 0x9443d48d4508e2 0xf0c148833d0b2e 0x17644fa8bcc9a7f 0x21ec6908d2b1a7e)))))) (q (q (q (q (q (w 0x1ea458480110016 0x176619e82910786 0x25744b38cc506c5 0x8e420d86fd0dfe) (w 0x27d615e81eb05e2 0x15443c581871351 0x311466282f90caa 0x106c20e86610cce)) (q (w 0x25144ae87010ef2 0x27d40f683450dba 0xeac1f18a490142 0xcf4008879f1062) (w 0x206c41085970522 0x20541908b090f12 0x34ac63888251032 0x2c43d82911a42))) (q (q (w 0x2c242ec83c30022 0x25c4574d3f87ea 0x179c5ea8ba89a8b 0x19825d4c6270d06) (w 0x1d9425e877914e6 0x220c26985f30e76 0xfd42ec8d3f0dc2 0x21ec6908d2b18e2)) (q (w 0xf0c14880110016 0x27d2269c1d5067a 0x220c2f283211a6e 0x7b40ff82c5116a) (w 0x34ac19e8d3f09a6 0x2c43d82911a42 0x165c63883c30022 0x2b3a269c5d907ea)))) (q (q (q (w 0x34d2253c64b094e 0x2bc407d816f0afe 0xa441e183b1042e 0x151c309473b867a) (w 0xc7405e873a8c27 0xaf40f582dd16ee 0x34ac19e8867042e 0x2c43d82911a42)) (q (w 0x2c242cb83c30022 0x296a39dc4d307ea 0xfd404d8099082a 0xc7220ac3c30bb2) (w 0x27d615e81eb05ba 0xf0c19e84151a82 0x2c242cb8d210522 0x351a20ac4d307ea))) (q (q (w 0x1f3c57d84fd117e 0x4c266818301f6 0x2e4060801710fa 0x214410b82bd017a) (w 0x34ac66184d30bb2 0x2924005887b1a42 0xcf414883c30756 0x184c3b748bf8022)) (q (w 0x197c21f84b5090a 0xcac2ce8041030e 0x34ec1b482650c72 0x34e411c8201094e) (w 0x18b431382b703d6 0x27744b3871d12de 0x1da40ce895d0da6 0x25dc3b0876d0ec6))))) (q (q (q (q (w 0xc140ea864b159e 0xd8215bc0a10be6 0x31721b0c3690c66 0x5a1b4c20108b2) (w 0x129e6688183099a 0x2184253852510c9 0x184e2e18672894f 0x27d420a82b7117d)) (q (w 0x348419e8217058a 0x2c242cb83c30522 0x22fe638873b07ea 0x105c6968a851239) (w 0x24740ff886892df 0x20c2539cc2d13eb 0x7ac56182590f52 0xd1212cc291067a))) (q (q (w 0x1cf44c78bed0c72 0x7b410b8cb11026 0x966415882d04b2 0x2e0a542c5471291) (w 0x5be412816f01f6 0x1e8445a81ff10a9 0x2b0e1e181ed057a 0x259c32f863906c5)) (q (w 0x1d843b1854312ba 0x192c07d86510306 0x2aea5c1c8710726 0x219c43488510be6) (w 0xd346998a589577 0x1bfc36f8967068a 0xf8c15a86ef125a 0x2472616c2f11576)))) (q (q (q (w 0x25be694896f0be6 0x34ac6388c2d14b5 0x2c43d82911a42 0x1bba616c3c30022) (w 0x1b4463046ef9a6e 0x220c48e823d0642 0x1bbc1828abb1a86 0x31c461682c30bca)) (q (w 0x21ec1488d211a56 0x1bbe1e180110016 0xf8c496895f16b5 0x247643388830756) (w 0x1d3c21085770c59 0x16e43a0873f129a 0x129c42d849308d6 0x60c05c8cd119d2))) (q (q (w 0xec41f182b51492 0xaf45bb83050756 0x133466185e504ba 0x347c0f682c5098a) (w 0x2144326823d0b12 0xcf4561891d03fe 0x348469586ef13ea 0x44005887b0522)) (q (w 0x24740ff886d0786 0xcf43778ac313ea 0x21ec1488d211a56 0x129e1e180110016) (w 0xeac16f8ce51a31 0x129c10b82bd16ee 0x441488d21067a 0x962253c25d0786)))))))) (q (q (q (q (q (q (q (w 0xa4458582bd03c6 0x1bbe4df894e8aef 0x152c5fa47418836 0x82c2c286c31052) (w 0x259c533859d0052 0x162440d882113ba 0x6b42bf88288417 0x1f2410586ff0842)) (q (w 0x3743a0881301f6 0x78c16284cd0306 0x1e7c18e82590182 0x12cc148829903aa) (w 0x15dc16f82f107c6 0x20b440a88190786 0x15dc15a88251056 0x34ac6388d1f094e))) (q (q (w 0x3484005887b0522 0x6b60088d0f0786 0x28ec16281531a79 0x15dc15a81ad0422) (w 0x348469584a71a1e 0x44005887b0522 0x6b668f8c710786 0x30c0c1813d0205)) (q (w 0x32ec1778793190a 0x1314267800b0026 0x85c0ee8d1f0586 0x348400887a1057a) (w 0x40a09ec2910786 0xfdc0e28183055e 0x131410b861b027a 0x10bc16182bd099e)))) (q (q (q (w 0xcf400981ad0f42 0x4400582911a42 0x4f2081cd1f0786 0x22dc418413d87e6) (w 0x20c45398ac2835b 0x17cc4b7886683ab 0x75441881ad1176 0x160407d8b5c835b)) (q (w 0x2a9c4bb819d0306 0x133426288bb1212 0x85c15e82c505e2 0x34ac30d813d035a) (w 0x31c4008800b10f6 0x101c51d87a91a3e 0xf0c69082910206 0x1054081c3c31a6e))) (q (q (w 0x13340b78182827b 0x85c15e82c5056a 0xd520b7c0111026 0x7ac15a82391706) (w 0x165c10b88bf057a 0xec4206816f07c6 0x1764269813d0756 0x347c0818b0907ea)) (q (w 0xf0c00882911a42 0x6b663885f3067a 0x2ad43088b7b10b5 0x1c740f681dd0c4e) (w 0x1da416284fd13ba 0x349c15b8afb0ec6 0x21444308855159e 0x165c00985f3035a))))) (q (q (q (q (w 0x2924206816f07c6 0x134c09e83ab0762 0x40c58483f50bb2 0x21ec1488d211a3e) (w 0xcf41e180110016 0x1cec081413d98e2 0x101404f4103827a 0x814394413d99d6)) (q (w 0x19cc47e416f9566 0x157400b41ad89be 0x191c3478ab283ab 0x9661c389da8417) (w 0x752157c23919ed 0x24f44fc41d58aca 0xb7e4aa8950856f 0x426195810906cd))) (q (q (w 0xd9a177c37d06a9 0xb2c131431d818e 0xfde10e8af487eb 0x1a32203c21f1a21) (w 0x8ac5784415835e 0x15c34d868a894f 0x137e1e0835689a7 0xd5a2bbc3e51735)) (q (w 0xd322c0c32f06fe 0x4541ba45d983f2 0xcbc1bf83588c37 0x1b0e07d8ae48d1f) (w 0x15a394c0fd06b9 0xca41b1473b8d36 0x1d3e07d85808e83 0xd323c9cc9f0489)))) (q (q (q (w 0x70421847a9961e 0x21ee2fc8660905b 0x199a145c2d30515 0x2522169c5f70aaa) (w 0xf543a748b783de 0x23f601982c0917f 0x342248ec5f70ccd 0x75c34349558bee)) (q (w 0x198c29c8b8c8d0f 0x259c1ce841b17a6 0x36a4b7c2ab129a 0x48c28b49bf8622) (w 0x27d60d78ca28247 0x2a9251dc0ab0c55 0xf143354a73866e 0x2ad61e0866a954b))) (q (q (w 0x1d3a55dc3e50835 0xf04336474f87b2 0x243430288469587 0x18bc3198bea95f7) (w 0x2c3e5ba84229617 0x30ac4cc4b758c66 0x99a5bdc63301ca 0x2d62368c6330da2)) (q (w 0x13442334b598bea 0x18c45ac40338066 0x2ec060828489a3 0x21d44c3806c96b3) (w 0x297a036c5d10b26 0x16c25c1cc230aba 0x126a5f5c22d08c6 0x2fd602d845f09de)))))) (q (q (q (q (q (w 0x60a5f5c60717d5 0x21415e84cf006a 0x2e0e5c1866c899f 0x30ae3fb855d1159) (w 0x297a4abc9570689 0x24d2616c55f0ab2 0x6b404f4935835a 0x295e0d68a56813f)) (q (w 0x25e2514c1ad1451 0x6b40dd4979835a 0x27a60d689e88377 0x28c250fc1ad143d) (w 0x6b45244a31835a 0x2c9e0d68b269493 0x5a15ac1ad0569 0x6b43d04017835a))) (q (q (w 0x23460d688d08f43 0x5256ac1ad15a9 0x6b40064015835a 0x26460d68990801b) (w 0x29ba5ccc1ad1731 0x6b45194a6f835a 0x31860d68c849467 0x265a619c1ad1865)) (q (w 0x6b41a04997835a 0x31c60d68ca08683 0x3132642c1ad19e1 0x6b40c74c4d835a) (w 0x327e0d68d1a831f 0x2782650c1ad1a39 0x6b44e649e1835a 0x2cb60d68b2c939b)))) (q (q (q (w 0x4f2081c1ad0205 0x6b40ea413d835a 0x7562948908835b 0x18aa651c0170e85) (w 0x251438e870118de 0xf6c4e14c6f8dc6 0x241c42288031963 0x19cc61a8b269977)) (q (w 0x1d5261ac04d0cee 0x15744114cc38676 0x33962ae877699a3 0x33a61ed8c230cda) (w 0x33c648d8563101d 0x33de48085631005 0x15fa687c98d1101 0x18bc3594935926a))) (q (q (w 0x346629789089a23 0x1c6268dc0170dcd 0x339268ecd07188a 0x347e4018ce58aca) (w 0x2402625c2391895 0x349e2998d218a5e 0x103c4018cf71269 0x11c45a18c750092)) (q (w 0x28e249ac6770ae2 0x24d44824a39866e 0x4a45bd890711fe 0x237c29786490c8e) (w 0x243249ac5350a5e 0x192447f4b7b9616 0x26e45fa8b8898eb 0x2a4412982510eee))))) (q (q (q (q (w 0x190c27c81210b9e 0x29c4024887d1206 0x24142388b430a1e 0x192c3238c751616) (w 0x346469389350a5e 0x22bc29a852f11be 0x14bc41249058a5e 0x19a2482c905126b)) (q (w 0x14cc6874bf58c06 0x2bce579864b120a 0x13142d6802d0929 0x112c3bb8461119a) (w 0x173c2c984f709f2 0x12e548804b08e2 0x5400680170031 0x3400a8ca29a1f))) (q (q (w 0x2fd62af8bf49947 0x25e404f8b2510ed 0x100443e87970a5a 0x192c33b83ff0806) (w 0x14b657989051a32 0x2a442788253013d 0x241619d8ca88f2f 0xeb24bcc4f90c89)) (q (w 0x92c04f4af3878e 0x93c4828c0e9953 0x102419b83789a4f 0x34ae30887369a53) (w 0x93c2e48cdd1209 0x19244874cdd8c82 0x41c36a490f8c8e 0x34b629788fe8dab)))) (q (q (q (w 0x23142e44d338c92 0x1c6a462c5d308e2 0x34cc4628d358a5e 0x173426e85c69a67) (w 0x14b41278d329a6f 0x192c297887c8a5b 0x307c553452d8a5a 0x14b4323864b110a)) (q (w 0x307e5838a568a5b 0x16ba532c63114c9 0x2b6426d85e50982 0x2ee31784e10176) (w 0x51415a803504f9 0x261a699c05d1956 0xad409f4d398ba2 0xddc1ba8cdd1886))) (q (q (w 0x310e02e8385049e 0x52269ec9a10cc1 0x19404f4d3f837e 0x34fe0328d3e9a83) (w 0xdcc1298119013d 0x350e6708b2706e2 0x2976318863314b9 0x287a513c247144d)) (q (w 0x172250fcce1164e 0xf0c60f4d4784a2 0x1af42a481b0983f 0x6242fb86a91352) (w 0x24b43308c4505aa 0x1a4c380877904c2 0x2dd4371894500a6 0x18bc31983450da2))))))) (q (q (q (q (q (q (w 0x134a029c3050a5a 0x24b405381890b36 0x1c74349852d16ea 0xd144a287010dc6) (w 0xc143688a5d0c66 0x166e0dd8b2489a7 0x1b4608e8c350a29 0x190461ac6191a6d)) (q (w 0x93c1c28a1f013e 0x334666887ec9a93 0x31fa638c00d18e1 0x5c39847718ee2) (w 0x25aa63fc00d002a 0x6fc04f496b8a86 0xfac17c841a9a97 0x46c031809e9a9b))) (q (q (w 0x1d7a6a7c1430292 0x88450c4d51802a 0x2ebe07c8bae9433 0x6e60e581b9013d) (w 0x159a6a9c22d0b5d 0x31341424567898e 0x93c6264d55849e 0x284e08c8a129aaf)) (q (w 0x24226acc53111d1 0x14ac4844d5b8a4e 0x244c6408abe9abb 0x357e29687eb0c92) (w 0x357c6b0cd5d11d1 0x2c461c28b109abf 0x310c607890506e9 0x18da621c385049e)))) (q (q (q (w 0x94c4f64d638a96 0x1f7a4f6c3830372 0x359e2968d6596ba 0xdd26b4c52d0fbd) (w 0x144428a86430c26 0x1f846af864b0f9e 0x1d7a309c52d0c92 0x94424c809f00b6)) (q (w 0x173c548879704a6 0x48408f804908e2 0x35ae29587d88f2f 0x19243f086130f2e) (w 0x359c296864b0f9e 0x9741a183951ad2 0xcdc62583708c27 0x1b4c4a887d10812))) (q (q (w 0xe543e98d5f131e 0x192c3e7825d0686 0x116426943958a5a 0x1e043ed8a6509a7) (w 0xe5439e85a10fa6 0x184c3f2825d16da 0x14b43ef852d0c62 0x2a44128804a872b)) (q (w 0x14c446f461394d2 0x192c43e86130e7b 0x184e1ca8c751202 0x298a3c9c0430f25) (w 0x184c2b783951902 0x15be309864b145e 0x1cf2309c5650019 0x192c43e89011902))))) (q (q (q (q (w 0x134a3cbc61f072a 0x134e0ff8a5d08a6 0x149c47887b7122a 0x22ba2b7c7970ade) (w 0x15be2b788b30a4e 0x31bc0ce84e10b05 0x357c319834516ea 0x14ac4704797860a)) (q (w 0x7e457d8bbb145f 0x19242cc879703da 0x1e5c269890c8f2f 0x19243d988ef11fe) (w 0x3446844d38ade 0x1340dd857f0abe 0x1e5e288851509ee 0x15fc2ac855f15c1))) (q (q (w 0x12408e81bb11a3 0x134c33986190f2e 0x15bc1ca8d5f0c96 0x1de462c866289a7) (w 0x18bc3198345128a 0x18bc2f28a608f2f 0x29760e183051776 0x29742ad85611945)) (q (w 0x1e5c0f68a2f0c92 0x23fc3a488050386 0x2dec324862f0c66 0x24b23a4c6491222) (w 0x1a4c380830515da 0x18cc1a286e3128a 0x3e463b85ae8f2f 0x2ec56c81410bca)))) (q (q (q (w 0x18bc0e1857d09c2 0x41401b85ae945f 0x2ec56c81410bca 0x28bc317857d09c2) (w 0x1864207867c8177 0x24b44b580ba820b 0xd0c3178907060a 0x14ac33188e68177)) (q (w 0x1b7c4b383470a0a 0x24b431786330dfe 0x6ec3ee83e30176 0x1343cb81ed020a) (w 0x320428885150c86 0x357c3a48b39023a 0x117457040bb8b26 0x173c538850f0c7e))) (q (q (w 0x14c43b410588e2 0x1de433085e5020a 0x18bc3198345128a 0x21e443987950ae2) (w 0x29c464f40538c96 0x4162388c83020a 0x15f643b852b10f9 0x221c0298c9d020a)) (q (w 0x15bc3a4825d0176 0x14e325839509a6 0x240c05dc52b11c9 0x2d0c321879703fe) (w 0x4163a4811d0a22 0x4144438b0b1105 0xe5432584d300a6 0x14ac45740538ade)))))) (q (q (q (q (q (w 0x4745a181059152 0xe5402988b110e2 0x3542029c64b0c92 0x14a1cac00d002e) (w 0x16b2269cd5f131a 0x32ac482456f806e 0x335c4f6811d0f5a 0xe0c671861f023a)) (q (w 0x359c0298d5f07fe 0x18fe293887c8c67 0x18ce32586331102 0x134c3e781cf11a1) (w 0x14c319864b0a5a 0x15fc04b887c8e93 0x14b43e78887039e 0x14c31984170c96))) (q (q (w 0x2b6a029c4d30e92 0x330442385f5040a 0x34e43748611121a 0x19043a18d491a6e) (w 0xdc439581150232 0x357c3188b1119c6 0x14c413824f070a 0x28ac4a844d38c92)) (q (w 0x283c14281ed05e2 0x93c1c280690ba6 0x1d2629388248c67 0x19041278d391a4d) (w 0x13045388ae08f2f 0x1a42e987a50932 0x134c3f047dd88e2 0x2092269c52d0c92)))) (q (q (q (w 0x4745a1881f0a56 0x192429687c9104e 0x14ac47f48d180a6 0x102464c863311c2) (w 0x1f8426983e31abe 0x192446888b10a5a 0x338c08c8d4889a7 0x134c1ff8b1114f2)) (q (w 0x192429687e1070a 0x1f7a269c8d11abe 0x134c46287d90a56 0x2ca429688d1049e) (w 0x134e468824f09a6 0x14c40a87dd0af9 0x134c5a9852d0f9e 0x166c59340538c96))) (q (q (w 0x134339867705da 0x2212269c11d0a2a 0x243c55387e70da2 0x14b4323864b00a6) (w 0xb401c849480a7 0x14b62cb8d46892b 0x47e27c811f0a21 0xea2becbc30d6d)) (q (w 0x3e43aa446388c6 0x3e43a1459b81e6 0x3d43aa463381e6 0x8a410b85810d6f) (w 0x20c0c146d1941a 0x2043aa47dd8aca 0x1ea63d483448fcf 0x1ea2442c3c51379))))) (q (q (q (q (w 0x69c34548c59a0e 0x31c07848d1833e 0x3d407e8b88921f 0x27b617d842292d7) (w 0x1c7c0cf81a70d19 0x28362a48c7d13da 0x1d6a515c2290031 0x95a517c0f501fa)) (q (w 0x95e1bc83ab05c6 0xeaa171c55d02f9 0x27a0f2c37903ca 0x2976007815516a2) (w 0x95a023c0471a81 0x159452f41e583ca 0x29c21542578aba 0x184e2ae861294c3))) (q (q (w 0x10aa532c1b302f1 0x29a620d841d0606 0xdda553c55d1a1d 0x352a56dcce31952) (w 0x6fc09f4aed8366 0x6cc04f4b0b80c6 0x17407c8b0b027e 0x2ca607e83588367)) (q (w 0x2dd607a80fd0e85 0x2dee07a80fd0ea9 0x2f0e10982230e85 0x312e10982230ea9) (w 0x316607c80f30031 0x31be10982230031 0x27a63ac24b04f9 0x84413e830b0626)))) (q (q (q (w 0x24164828ab698ef 0xcdc0f24ab78c86 0xc0c34541e5878a 0x32760ff89509933) (w 0x5140a180b713d1 0xd52693c11d1953 0xc9c6464d418782 0x54c53248c5918a)) (q (w 0x32361de884c94cb 0x20ca6a3c53f09f9 0x18d44ab4d49878a 0x2fc4f449578c72) (w 0x27dc5fc8115028e 0x289c24c849708c2 0x352e03483850baa 0x283a236c46d11bd))) (q (q (w 0x354612785d110ea 0x51607a81150289 0x2ebe230822d175d 0xd325e5cb7f1795) (w 0x2c7c4844d5f840a 0x8bc10d872c963f 0xec29e85669acf 0x159e040818302f2)) (q (w 0x2a926b4c4590b41 0xcc43224d6d8c0a 0x35c6057842a9adf 0x17242e281dd04a9) (w 0xb8e0ab82e284ab 0x137a6b9c94d1181 0x18d44494d758662 0x35e64608b8a9aef)))))))))) (q (q (q (q (q (q (w 0x253a20ac1a30829 0x164c50d4d7b81da 0x25ac26f4a1b8b9e 0x17c5d7496b8662) (w 0x35f616b8362975f 0x1db26bfcb9700ad 0x8046b44d739ae6 0x35a617f84208403)) (q (w 0x260a6c0c23d0de1 0x1b5611e85bb0daa 0x184e1e386131379 0x2582664c3311991) (w 0x3f45c04961867e 0x65e0cb815e9703 0x19141d583b109ee 0x25ac1aa81e303be))) (q (q (w 0xea0f1c3310782 0x4c4b54d8380be 0x11842d841e383c6 0xeac0cb83b092d7) (w 0x27e44b28b5a832f 0x28ae515835c9b0b 0xd126c3c6af0221 0x1d726c4c7b103e6)) (q (w 0x1d726c5c2130446 0x276c26f8d0301ea 0x137e1c583c10662 0x1d72686c30b1a19) (w 0xb8a3aec21f0422 0x312c39442e3878e 0xe2c4ed89cb0eaa 0x363e0778c029b1b)))) (q (q (q (w 0xd723bfc77f0221 0x323c3d44d91843a 0x16b2647c6a50d16 0x272c00c4d938ba2) (w 0xcd407a83589b2b 0xd726ccc0191b2f 0x67c6474d9b98de 0x108c4628c989b3b)) (q (w 0x19ba64cc94d131e 0x36862b28d9f8c12 0x27c405682cb0d0d 0xea343c41b083a) (w 0x2b3a6d1c06908be 0x1ca43974da5933a 0xe2c4ed89cb199a 0x3336117835c8e53))) (q (q (w 0x27643978da781fa 0x1e2c06386869b53 0x1d843284687804a 0x32ba6d6c95d1b57) (w 0x14cc6b24caf81f6 0x36be3d883449acb 0x116a68ac55d1a29 0x342c3bb4db18e16)) (q (w 0x1a7634e87269b67 0x16da6dac6030ce1 0x88c3af4db785aa 0xdf434f4db98426) (w 0x7404a4dbb865e 0x36d62b28db4812b 0x36f61de822b06a9 0x1a9a6a0c3311a81))))) (q (q (q (q (w 0x86c52946a783b6 0x36fe0d586a494a7 0x1cb24cfc32f133d 0x1cb64088229042e) (w 0x87410982230df5 0xf04646472d8e5a 0x22841eb8836991b 0x8946b34c8d991a)) (q (w 0x1fb411187329acf 0x205c1df87ec9b83 0x37162a386629b87 0x16d622084450b69) (w 0x23826e3c21d195d 0x35a26e4c1710f5a 0x84c3b34d69834e 0x35044e58d669b97))) (q (q (w 0x340c5c44dcd8782 0x14fc1d84dcf8b2e 0x374e05781b09ba3 0x522614c3011851) (w 0x28442344dd580c6 0x376602a82649baf 0x376e21f84450b39 0x2ed25d5cbad1755)) (q (w 0x37443224bb58342 0x540068d1a9ba3 0x377630188429a37 0x36726efc2990c19) (w 0x106c20e830905f2 0x25ea6cec94d131e 0x6846df4de18642 0x20f4303800c9b7f)))) (q (q (q (w 0xfc5304de38b52 0x371e1c58dc694c3 0x108a6f2c30b013d 0x48404f4de7834e) (w 0x1f140af41218092 0x350407e81df095e 0x16041d5899f19c6 0xcdc1e08cc706fe)) (q (w 0x18ac25c84ea8f8b 0xc1413244b98c4e 0x331e01f80430f12 0xd1a3a7c74f0f89) (w 0x338e07187c5864e 0x9f26a4c3c11a91 0x164c50c4de980c6 0x2ef61978bbc9433))) (q (q (w 0xfda361c3890d85 0xf3412c43f78792 0x35962b88d6484b3 0x27c26f5c0530ca1) (w 0x14c3c549f180a6 0x311e0e58c468f17 0x28fa18cc3cb0631 0xce43eb4a3f8aba)) (q (w 0x28562e88a148faf 0x512681c38b1a05 0x164c6c9414586fe 0x267e1bf899e9b27) (w 0x368268ac3c71a29 0x7345924da187b6 0x33fe0298cfe9bdb 0x334269cc5931a71)))))) (q (q (w 0xe1450f4cd1899a 0x31de0088c76943f 0x1ef20d9c0070365 0x89c67647bd80a6) (w 0x34160818d0499db 0x310a09ecce10279 0x1c6994c438ba2 0x29761e18a5c99c3)) (w 0x2525e8c44517a1 0x13546b840958146 0x1a67 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,14631403653),(10,14631403667),(11,14631403683),(12,1008895386771816544),(23,59546385810566066260443269),(25,8449626709239144939661),(30,89070240825351),(35,905319193217540233),(37,69823915659920525665517652),(41,974901),(43,9740205143287027277828),(44,70124818809616195195641989),(53,756688309946753156),(54,571997516532545009258778001554),(55,495231632500681051731181830276),(60,56825417187140972093513861),(67,108312365498509),(74,193141617416327579002717937670),(75,995364242830393397),(79,95668115996806),(84,202317387407369),(93,125357748158549),(107,990912328639078547),(109,435807185773713844138603446325),(120,1703885825068828578298268649308164),(129,102815948365981),(130,13423345728),(132,11437512780695071825939),(134,11437373172956055093273),(136,10256777031044749778962),(143,14429905043),(144,968374536876777616),(145,64987511328610068534067346),(146,64684320575458385446764693),(147,963870386419851410),(158,56524071293059638718939280),(162,824258247879975048),(165,46850487745575044143079474),(173,8080516166485946712196),(174,860289793879400594),(183,463926290513543213),(184,15436677319),(189,4462669910881450200907157702066316),(199,797232802361991302),(203,65893393987040003075834002),(205,3121207),(214,139103053308061),(217,55617007930405251917725829),(220,869290396399902854),(221,1013405584475758726),(234,17046446105),(241,626462646541117750832178339974),(242,626467180123635282033375510678),(243,124258908168355),(248,1603340847750127651),(256,13134536697925339521029),(261,56631627259949),(280,1026919682631073957),(283,869298094726373530),(288,10846928735012546469922),(289,10847144907794660253730),(290,10847144912193109418018),(298,70126220951332925597876389),(299,139654957080733),(300,1139516820744904867),(301,1035927981531652258),(314,6287965451343852906103033670590514),(325,2150098845114467901217068145491972),(331,12483649703),(341,3383611),(342,2431064375634437656085536154981390103377748101),(343,869297544769232935),(346,105015240040582),(347,68727664902247),(359,13208400238163494576175),(361,208915598516253),(365,102266461061291),(367,196266785415204),(368,1076457628526428294),(369,9335038892430503157908),(375,6936800029964349284516),(396,7121271974851029213238),(398,93696104699460626340290579),(406,119988322832710093093519364),(416,981896881436541108),(421,3800484171886946000916),(425,7121289991997915218074),(432,1396149973036613654),(436,13134644785965663854597),(458,119860458881048),(506,10920693193859070722056),(507,869294245496037524),(514,842274297670394025),(515,71333560125763489614766213),(522,123616244075262640916799494),(533,1947304454500553425822304321011718),(535,9408708775686597656746),(542,89070240825411),(545,15237830327094399754299),(547,887298196832829572),(548,109412279795844),(549,950348591616016516),(550,1022406185653944452),(552,2150185509078721673959301611405318),(554,1071984270166532259),(557,11953868503918762827780),(561,69218567076679453313663109),(562,125358017413317),(563,112163609419908),(564,125358017388676),(566,900776556162089031),(567,179226167279687),(569,14362935495),(570,15436792007),(571,17047609518),(586,8560226109437932511365),(594,14942340130748496445506),(595,1031427131153162388),(596,923326993851793540),(598,869299743993495686),(599,986377388634980484),(600,126456052408487),(604,111233572112012157292773392),(613,99517815881786),(615,507612242114560930430376452229),(616,1603346895064113193),(617,9408852905719020052633),(619,89070240825423),(621,114912656949392),(622,128107467563177),(623,76471457992663511998865462),(629,12396644407632368042000),(633,1139511872942612643),(638,119861130453138),(643,11400650838089163898900),(662,1044962120432017571),(676,208915598630941),(683,2150173130585465956269840052797468),(691,41875225592493814834898921095703888005),(693,837725059920863261),(695,8560320698771720806533),(699,11806353092076055748637),(700,810738653106184338),(702,3501383072076922303766703468608220092350824471),(704,846777347407552660),(712,14905446649199623692322),(717,729669461565677652),(725,8707903660212067082409),(730,1612353545167495235),(736,128106528039079),(741,8781690628810659405990),(748,1387137825308483604),(750,28683330126454147512456834814838538996538088325138),(751,124826092412250233525387314),(755,195720251220004),(759,1603340297994346537),(777,9335083928427649278085),(779,1648378493627318318),(781,6789226075724599992467),(782,16040902830),(783,1835222),(793,7895936133009253769302),(795,208915598639163),(798,15532708014095745040434),(799,12214607926),(818,9408884439714182324393),(828,3547451),(831,2028404381750012634529708617285636),(832,14352044320389790793794),(833,14499438098204019703812),(834,14647012050793696116740),(835,29233489522750069109102477161628479718023365828614),(836,14794766178158820032578),(837,14610172612439680614406),(838,15089787958356128956422),(839,824258248618221716),(840,4612172462718655569965),(841,3481897),(842,8818588603513530818696),(843,3547417),(845,3252489),(846,2760969),(847,9334881263146218397865),(848,3350797),(849,15053020601789300105250),(850,14462598659850004201478),(851,126035018231848915955916835),(852,14794640053176776130566),(853,8707732492637753811089),(854,119860458913820),(855,3252503),(857,208915598884965),(859,6678451021945131532372),(863,93546062451159088094922321490890741448934485527674884),(864,3252517),(865,869294244891959449),(867,3252519),(869,3350823),(871,3449129),(872,5131915150795983946095337078464596),(873,3547433),(874,886458767811983847520001777705),(875,3416365),(876,3481901),(877,3547437),(879,3416373),(880,3691421732),(882,725165861937872960),(883,900808995714924616),(884,6789181034780523896965),(886,1657384043010400304),(887,176475307679764),(888,13208400242012121243686),(890,119997251088368065889599494),(892,193137688850243785514731831302),(893,774708206148550700),(898,2629750),(899,3187055),(901,3252549),(902,212947450041573385342862540804),(903,3252551),(905,3514697),(906,10469212185),(907,14499618272979467206722),(908,14610298737421724516418),(909,13422460953),(910,3481969),(911,15053020595190753755202),(916,1144017671593205913),(917,855785096552456355),(918,815242252061605928),(919,139648849559684),(920,1026909785281298532),(921,729668911339962396),(923,140203705983159),(924,3449189),(925,14647039066893768007684),(926,13422567508),(927,3383655),(928,11437512784544772055078),(929,963859390498111574),(932,11275083816),(935,9334908288042853114009),(938,89070240825428),(939,810737003167514676),(940,15237560108916392214578),(941,864780198695960640),(942,6715394058485618589750),(943,729666712316706840),(946,231454446231588),(947,1134996176338190460),(951,207996898847158477818741964804),(952,4442367695447091975749065837281414),(954,8781695141208057897161),(955,14631403604),(959,1744480358463926014094042604896262),(961,8043699253277296517204),(963,66801232054392092378579076),(965,1396149973036736534),(967,119697676230353639839383581),(969,252563344060155608334577418256),(971,8523427187535832834217),(973,140203236270255),(975,1026913082406707240),(976,58337570675921678262050950),(977,62870636635070970534658181),(978,70126220901794979903774873),(980,119997251088368065554128902),(981,1144006124372000887),(982,118210789040281),(984,14647012061241271173124),(986,986391134744920196),(988,15034024088),(990,279253417023684628),(992,15034138776),(994,169328347611155),(997,94568201232428),(1003,8523251546599267180693),(1006,76472122102460217629507717),(1011,6383303118964600709204),(1021,2535571098588731946571302363709446),(1023,386269332112014665571836854288),(1024,855786745685713050),(1029,25234210844),(1038,37887541377321827859103476480848560132),(1041,119860459012136),(1046,58337681405931764137042073),(1054,8560320698774136848516),(1057,119860459044908),(1068,1657384041869320233),(1071,119860459110452),(1082,8523427179288354660498),(1085,208915598884909),(1090,1139536614571597997),(1095,8449514108801221181593),(1097,1697916439925375012),(1098,828749752879448200),(1103,14020912673430140526628),(1107,119860459159610),(1110,119860459208768),(1115,144294678971646624732074235431289633161220),(1119,824258249222234265),(1120,1441187619047579689),(1122,119997251088368065889673222),(1124,1071984270166909129),(1126,1062976521022054601),(1128,119686534126683053747314694),(1130,846777897163399315),(1132,846777897163530403),(1134,109963377287222),(1142,14765260952),(1145,1139510223138218132),(1148,138553096503420),(1150,71333892167156816453861509),(1154,7933045808234182680708),(1159,1703885825068828578299368362262532),(1163,207261498900500),(1166,208915598639181),(1171,175926223028269),(1172,1441187618846335021),(1173,846779546565206189),(1174,175926223028265),(1175,14362935393),(1176,1612345298024587311),(1177,106115691372688),(1178,11274616857),(1179,584365431650461100515561529484),(1180,3088693),(1181,14020912673430744506413),(1182,207266331443308),(1183,3121270),(1184,68727664984172),(1185,208915598770235),(1186,3449141),(1187,139104060186805),(1188,2150158270771006118228631549427716),(1189,864796144299327633),(1190,3547457),(1191,169328482099220),(1192,169328750534692),(1193,3481957),(1194,208915598680141),(1195,554002134572900388),(1196,2629687),(1197,1026915284316102803),(1198,3383607),(1199,2629943),(1200,124259512311955),(1201,7121298999747328475305),(1202,3088695),(1203,3416445),(1204,4612235516959917588528),(1205,8707908163812029923461),(1206,209461327675424),(1207,39556538327808695674283825198311376573608136949766),(1208,169328750534676),(1209,3121461),(1210,1387164214258737193),(1211,531460494318764064),(1212,124259243802771),(1213,1387155418031472665),(1214,1387164214124494893),(1215,1387137825644060713),(1216,1711489362825265260),(1217,108210298332287598609088534),(1218,6899897532967468376212),(1219,70126147164348933305843845),(1220,117661166641224),(1221,3121467),(1222,17114341559),(1223,3547445),(1224,76471679362600695548346502),(1225,108203214782563297027088425),(1226,3449143),(1227,7121289989798489202822),(1228,1441187617638162457),(1229,1071983720276500646),(1230,3449209),(1231,855784546662293651),(1232,209464347951152),(1233,4612172457769041264672),(1234,2089023),(1235,125908175700131),(1236,2150158270771006118235229424582662),(1237,9334975845334053494932),(1238,833265447134036008),(1239,17047404629),(1240,7932955736791659724959),(1241,139102986444981),(1242,8412440461270913384512),(1243,837758600931737658),(1244,95668115996756),(1245,8412530542063915925548),(1246,1139536614571606189),(1247,3914933431841384573769679532195893),(1248,69218419556783805007446152),(1249,139103590383789),(1250,3407990),(1251,7121258459103539544200),(1252,869298094323474579),(1253,846777897163366547),(1254,69823399088026170202333318),(1255,1711436585125978141),(1256,139104060186797),(1257,139103590424749),(1258,8560316181430479683716),(1259,17114341563),(1260,1031427681110368419),(1261,846777897163497635),(1262,3416421),(1263,4612181469918313087024),(1264,869292046204256390),(1265,37783433323401100503883788),(1266,13134568225872584286281),(1267,828762948092846230),(1268,6789226075724264423568),(1269,17114259615),(1270,1441187617906696224),(1271,869295345141883030),(1272,1396149973036736550),(1273,3726683693040166936612),(1274,175928370536465),(1275,70125113858429536483459204),(1276,3080295),(1277,531481387657101348),(1278,1387138925356941332),(1279,4612235516962333802564),(1280,1603340847750209572),(1281,1711436583582261277),(1282,842270998262923327),(1283,64875548508192),(1284,1040449725517078678),(1285,88521357598816),(1286,4237577169921246848400250581401117624841248774),(1287,70126220757662197494259848),(1288,16980222149),(1289,9408668240540568117401),(1290,1040457421158719657),(1291,1582191373794443236556237485244420),(1292,9335097463419545428137),(1293,9335092958718527447213),(1294,6936791021115491508372),(1295,9408663734191557648528),(1296,30240126828564),(1297,1062977070912282820),(1298,2531446),(1299,70126146975197199200444552),(1300,56826413405900393277423750),(1301,4543725272290011680786977163198560),(1302,12752093228),(1303,7084364964907732607040),(1304,1148524020670529670),(1305,77076142272406910624071814),(1306,139102986444957),(1307,139102986346653),(1308,1148520721666203798),(1309,1657385139233234953),(1310,7121298999747529793705),(1311,1139536614504374429),(1312,11400416626716331769881),(1313,140203236245679),(1314,14362542165),(1315,8449410519962276364451),(1316,1148522920890466438),(1317,8449437547608159887508),(1318,13208400238163696074790),(1319,968375087236694163),(1320,11585104753182225391642),(1321,1062977070777671843),(1322,139102986403949),(1323,6899906537417474179206),(1324,208915598639155),(1325,855787295844180131),(1326,463042169349179571497212215443),(1327,17047437516),(1328,237708063293524588113074257929),(1329,15034024021),(1330,56826413320329801267052684),(1331,1603340847884836900),(1332,435577381976939552253579224846621923803142),(1333,109961632456732),(1334,175932665503806),(1335,69822587350213885338714246),(1336,14698602694),(1337,7932955738440927092889),(1338,9335097462318087569571),(1339,869297544769216676),(1340,869299193029795985),(1341,5132033995760096718173271728816274),(1342,1144041864204927174),(1343,55531981414441),(1344,10920936392637465042980),(1345,14021128846213328445476),(1346,170158797617887948390144828074001111760900),(1347,1396215947962236935),(1348,4612172442925231693872),(1349,64874743218196),(1350,562985691509088301),(1351,11437445230550093021225),(1352,1040457422434017446),(1353,7932928714643804045465),(1354,1387141124380270633),(1355,114861087508179586625798180),(1356,8560320698774203957381),(1357,119859250946199),(1358,71334187369106840803901597),(1359,455615133428830169469295992983),(1360,1144041314314805449),(1361,8707903660214080315556),(1362,139104060137645),(1363,9335061429123290472544),(1364,207261901692964),(1365,828762948696006695),(1366,7932955736791659724953),(1367,175926222888992),(1368,175926222856224),(1369,1603338098971156525),(1370,139104060137653),(1371,968374537212338308),(1372,11363649243207575085076),(1373,1441187618846335024),(1374,1441187619047448601),(1375,17047142519),(1376,83566440718357),(1377,139102986395829),(1378,8449455562006669402260),(1379,8449478083853298319529),(1380,59380540940324),(1381,8523251547150365376681),(1382,7464194158209324258287834796113936),(1383,3080247),(1384,13208400242012121243718),(1385,8449478081654275063981),(1386,869292046472691846),(1387,563009333223882800),(1388,563017030879019056),(1389,57430765657765662059315344),(1390,169328482099236),(1391,25235013814),(1392,119860459126838),(1393,118210788843673),(1394,7121271974300132548756),(1395,108861718585430),(1396,1387141124380139545),(1397,11437512780696078565398),(1398,783714856385847430),(1399,10920927384338698674184),(1400,842272647731773588),(1401,9334908288042517373082),(1402,7121289988698977632404),(1403,1711436584387567645),(1404,9334921800491069710505),(1405,9335119972063175688236),(1406,8560226109437798326425),(1407,207265324466224),(1408,70125113957525223174881433),(1409,1711436585126076501),(1410,14351864145614343290884),(1411,66497856833785376866992273),(1412,1040434329870999715),(1413,55616823408919120069165201),(1414,17114292407),(1415,2398315447853504561184),(1416,8523251546599669833878),(1417,17113669695),(1418,208915598639149),(1419,7932928714642595979400),(1420,62870636635070971071570060),(1421,121510733471942),(1422,68727396466780),(1423,2080992),(1424,1657464863356223536),(1425,140200685731974),(1426,123708548317329),(1427,1148522920622030982),(1428,6789217068525211033733),(1429,30240126902313),(1430,7121289990347640987785),(1431,1387138925357015081),(1432,531453896443666473),(1433,17047289941),(1434,11437733509858740068402),(1435,55617339931263982684496008),(1436,14429659283),(1437,7416419872882147139732),(1438,109963645722682),(1439,3691421716),(1440,68727396409436),(1441,127008023060630),(1442,7121289985950198505625),(1443,2089071),(1444,869298093987987519),(1445,109964048375872),(1446,14631403655),(1447,17046896725),(1448,56825896815999337094086801),(1449,14362787959),(1450,233663334547504),(1451,8154447273364238590130),(1452,8560230603689764896913),(1453,11437445230550093045801),(1454,15033630805),(1455,140203706032315),(1456,106115422715932),(1457,109962706198572),(1458,1556564),(1459,688191),(1460,855787295844049043),(1461,105563317510208),(1462,8412471985915394564120),(1463,46732935602205),(1464,1657464857853157424),(1465,13578244930325969379373),(1466,7896021704150952878166),(1467,105564995911839),(1468,815246651317002387),(1469,815240603264786516),(1470,3023157),(1471,1441187618846269481),(1472,6936804533563640979589),(1473,139654956810397),(1474,1441187618846138393),(1475,1333162799232499748),(1476,801729803912790148),(1477,1139514621720625180),(1478,63140865323836744350787136037151031302),(1479,58035376132517817715196052),(1480,869298094457921684),(1481,1139514621720789020),(1482,8264956587270854148140),(1483,1333091880732508165),(1484,71334666952927559860641949),(1485,1441205211435089949),(1486,869298094457921700),(1487,105564659392553),(1488,100067638698036),(1489,846779546632364180),(1490,9408708773487305965718),(1491,1148524020133961894),(1492,275402814211427325140943216842341607448140408678301700),(1493,732949363068065809792615391240),(1494,1333091880732483592),(1495,8449514104402369257605),(1496,16912679036),(1497,886463599936526395144426553382),(1498,119686534126683053747281926),(1499,124259512541362),(1500,35738289102896),(1501,1062976521022021796),(1502,99517815881782),(1503,1711436586065502285),(1504,8264956585624875040796),(1505,7896021708000048857174),(1506,202322018680940),(1507,1441187617638129681),(1508,554629177676250378731163729936),(1509,3568225410830828503389053222119651370225238022),(1510,1071984270166646947),(1511,108210298332287599078989865),(1512,250093812170447533423001124868),(1513,96725650673923516201844767),(1514,1333126515751460900),(1515,815240603533221972),(1516,63144577091456966753701091441725644806),(1517,124259512262803),(1518,8449514110450958409861),(1519,1040449724912951443),(1520,1878069770264682516),(1521,563017028999684137),(1522,70126220951332925597876386),(1523,4612235513113841344553),(1524,169882935853115),(1525,1044961021390069893),(1526,563017030543646756),(1527,233653469315120),(1528,10920936392637465042952),(1529,7121294495048188510236),(1530,139103590686925),(1531,463926290647719977),(1532,887309743919513732),(1533,824258248752439446),(1534,842274297536159913),(1535,17114341535),(1536,11544125607),(1537,11363649242107861958661),(1538,17114194087),(1539,202864257908784),(1540,1441205211435032607),(1541,1135009372893569078),(1542,8449478083853298245780),(1543,1040457421292904614),(1544,8707908163813372436644),(1545,9335083931726721204393),(1546,11438129808479778914326),(1547,15238159079417609338921),(1548,2089190),(1549,1603411772693061730),(1550,17114644673),(1551,544750141319921844904694808710),(1552,274846265099387898051130687494),(1553,16980222140),(1554,1139541013154988204),(1555,139103523274924),(1556,1657385142790397997),(1557,9335047908977753456668),(1558,139654957113565),(1559,8412553066102185599013),(1560,125359158239364),(1561,58337460022478833164984454),(1562,77077544414125838975705254),(1563,846776247694557221),(1564,1040435979809480854),(1565,869295345544568996),(1566,855786745887121574),(1567,881476179530293621576759550050),(1568,7010591510957521100953),(1569,69823915515782244624154758),(1570,25502392427),(1571,7121204404911619604625),(1572,10920927384338698674214),(1573,815244452360765524),(1574,58337423101966889293914246),(1575,114861087508179586625798212),(1576,13135468948546837192740),(1577,419240837358325359305714266051415610802180),(1578,119997251088368065554096134),(1579,1603349094557589572),(1580,8264871014483444801632),(1581,1441205211434917905),(1582,1603350193599184932),(1583,435579043897361967706576557386363226685446),(1584,869290396399935622),(1585,10920936398135492943908),(1586,6789194545579271716903),(1587,208915598680155),(1588,1711436585126076507),(1589,208915598762085),(1590,175934678769712),(1591,8264956589474239889504),(1592,14631403606),(1593,8449545644995675234437),(1594,55617340003333672759754888),(1595,55616971036922052972101768),(1596,8412553061708635938874),(1597,1441205211434975257),(1598,208915598762029),(1599,125358956970084),(1600,1040449724912951449),(1601,69823915659915026832359586),(1602,58337681405931763667280006),(1603,574467049787519346391219757221),(1604,13134568224770857803817),(1605,982954919004746136508650536964),(1606,851279843697311788),(1607,51177326554227825285614408649511403526),(1608,3448950),(1609,7010605019008093888666),(1610,12482846778),(1611,14429872278),(1612,589382020818824303714407374620712511971334),(1613,6752269527286323290248),(1614,1387164214527172649),(1615,1067479020399337635),(1616,1139541012483776675),(1617,119861130395734),(1618,175926222757905),(1619,8560118005452542083217),(1620,6789226075723727552660),(1621,828750302635278469),(1622,1040432681274597526),(1623,6789217065776431997081),(1624,139103590260893),(1625,1026904286313685016),(1626,7121289991998519304368),(1627,106115154280476),(1628,824257699868868660),(1629,1031392490026270748),(1630,869295345544437908),(1631,105564659679281),(1632,963875884916981809),(1633,824257148972204116),(1634,208915598860396),(1635,162738995732487),(1636,842274297536028825),(1637,529895163116881708804236935254),(1638,8449455563656137965701),(1639,70126146975193350909526149),(1640,9335119975916029411356),(1641,982944340424173133789904551940),(1642,8523224525002509721750),(1643,7121298996998347890838),(1644,70124486732196270763475077),(1645,8560118007651766509701),(1646,70126220762173494709846185),(1647,9408668240540568248489),(1648,57732997049617274966818949),(1649,169330495365139),(1650,139103053258836),(1651,139104060088493),(1652,139099832033364),(1653,828762948696850591),(1654,70126146975196649444515973),(1655,1135037411917013169),(1656,1144053408404865052),(1657,14430027955),(1658,1139540461855670429),(1659,1139532208202743836),(1660,1135032457738616877),(1661,1040457421293019305),(1662,1657385143259897873),(1663,2398342472200383283220),(1664,6789217068525546537093),(1665,815249400431583365),(1666,76774906955189633609343124),(1667,119988322805682997972582406),(1668,1711436585126076493),(1669,8080529691580627828893),(1670,56826413392396192471875724),(1671,123159933714528),(1672,208915598860389),(1673,8449455562006669320340),(1674,9335038892430503157900),(1675,56826007564026570526187660),(1676,2080793),(1677,119860459274312),(1678,517249968732870609721648164368748143329286),(1679,139103052660764),(1680,15033171993),(1681,11437373172956055117849),(1682,1008898681950707761),(1683,7932928714643803938964),(1684,1148520721598955670),(1685,140200283398255),(1686,14362001433),(1687,207262304419881),(1688,1603372184301772898),(1689,237708969987889299084955287558),(1690,1638425),(1691,8781690634858845773990),(1692,8523427187534893203589),(1693,1396170314471628838),(1694,563017031013466160),(1695,7416419866284607570065),(1696,1139513522411446436),(1697,77077544224957612397109392),(1698,995401079154278453),(1699,117661905412242),(1700,1139514622123343916),(1701,69218419655868494367629446),(1702,175926222970927),(1703,532369833900643925107808567430),(1704,69823915515782244624121992),(1705,8707894651363544899717),(1706,4706091014682797406519399298433158),(1707,69822587350213336656715910),(1708,17047289953),(1709,2080865),(1710,2080841),(1711,1387164214124453908),(1712,2080968),(1713,1711436584387780667),(1714,1245281),(1715,1031423831544315944),(1716,11806208975237772714001),(1717,109961364021272),(1718,139103590375597),(1719,124258908332213),(1721,1697892797807697961),(1722,1139513522411446420),(1723,1697924686732369956),(1724,792358096674418448363793227804),(1725,1387155418165714973),(1726,93696104951668803683893295),(1727,6004246896784072951436411433779209),(1728,108203214782563297228415017),(1729,60755754297986471634763909),(1730,463904850171043881),(1731,14647102120587623063570),(1732,983017480915911197967628943364),(1733,6715430087282637553718),(1734,846776247090618452),(1735,11363649259700249575429),(1736,6936804533563641110676),(1737,1040457421158686884),(1738,554653963902589310454398484576),(1739,828761848245592211),(1740,554652754866012670189301170272),(1741,554653963902589314302353752160),(1742,8782533445845597685855752194072582),(1743,1139531665762648237),(1744,139101979648157),(1745,507616170865179719199959908485),(1746,3448887),(1747,8449455563656138006661),(1748,76775239001092608731848850),(1749,3375222),(1750,2547830),(1751,119997251088368065553940484),(1752,14647093138680357363716),(1753,61662227409873643769143380),(1754,1139536613564973213),(1755,108203214782563297027153967),(1756,6678482553739794333720),(1757,1139511323186798761),(1758,8449451060056510841005),(1759,118477608307068424572575750),(1760,54709981492775205646696476),(1761,6973684503757633945628),(1762,1711436586065551445),(1763,815246651652546713),(1764,8486403094447450144840),(1765,76169005118275377398055036),(1766,76473007541685351810801704),(1767,4685798698838637655937896816984198),(1768,8338914713001755295914),(1769,87046201151925166585118744),(1770,6789163015433339699345),(1771,139103523348612),(1772,10920801280799883444249),(1773,195720318328899),(1774,9335119980317432447020),(1775,130307430383661),(1776,1387155418165714969),(1777,70126147164367627083948196),(1778,6530926617748053295238),(1779,1441187618107924497),(1780,55617081717386495296479377),(1781,3080245),(1782,123708548259985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab26aac3811aa9 0xcc46de42ad8132 0x1e962e987a49ae3 0x4f26c0c64d1b01) (w 0xfc04a413d866e 0x2562f98764807f 0x1b523b2c38b1b9d 0x12ac156464d8c9a)) (q (w 0x21a4640885a855b 0xf143f746d590c6 0x34cc3154dbd878e 0x28662e88a189b9f) (w 0x1bea26fc4df10a1 0x340c5fe89cb13b6 0x18b237dc3310716 0x15bc41e4bfd9a66))) (q (q (w 0x2e226f7c35b0adf 0x351a6f8c00d002e 0xdf466a40d981b2 0x351e1be8aca99ab) (w 0x10fc22285a1119d 0x1686365874c888b 0x23026e5c2231b95 0x2aac1304df387c6)) (q (w 0x3f411783589557 0x177625f85dc9beb 0x2f5a01cc039088d 0xccc5eb4df78206) (w 0x1c7a6fcc35d06aa 0x15142f8c6010be2 0xefc1de87ee9bf7 0x1fc41e188329bfb)))) (q (q (q (w 0xf544084dfd9bfa 0xc943414dff8fda 0xcbc1bf8aac9c03 0x21a423888629c07) (w 0x38161ec8d8c90d3 0xd326c4cd890d09 0x3624703c0ef0406 0x371632a8dc49c13)) (q (w 0x28b248ec5511239 0x180433348019002 0x28b616c86268c03 0x1c9a4d0c5f91341) (w 0x154430046a18d42 0x231c3d989a89c17 0x383e117835a9c1b 0xb9c33e4e1181fe))) (q (q (w 0x23bc7064e138756 0x38566e289489c1b 0x385e40685611231 0x37c270cc1fb04c1) (w 0xf5c4e14e1b802a 0x2d365a68e1a9c3b 0x30a2173c2e70c39 0xf944404e1b8ea6)) (q (w 0x180c5114e1f9136 0xf643384a119422 0x30b6616891a9c43 0xbbe197821d05dd) (w 0x7aa4b6c96d0cc1 0x10241b84e23852a 0x389e37e892c9c4b 0x14ac42d4e2992ba))))) (q (q (q (q (w 0x2d565aa870290b7 0x21ba715c1930825 0x104a437c3210646 0x2a9c3364e2d85da) (w 0x27c5938a429c5f 0xad405b82849487 0x38ce2f989a29c63 0x2a5a30ec5b30c39)) (q (w 0x384a54bc9dd12ce 0x2cc0be4e138816 0x157451b41818302 0x15962b28aa69c6b) (w 0x38de07f80f70e5d 0x322a6c8c37d1b21 0x257c3c54c8b8412 0x30a467c862692bf))) (q (q (w 0x257c4934cf98602 0x249c09586ee92bf 0x195c43d412b92be 0x21ee0eb867e8ddf) (w 0x155a4afc20515b9 0xb7c55944b7896e 0x25cc4b842df840a 0x379413f49738c6e)) (q (w 0x7643424de5994e 0x38ee2f989029c73 0x93c56586410b91 0x21f44ac84229c7b) (w 0x2c9469a4e3f8a5e 0x19dc709840d1372 0x69440183bf0a5e 0x225c1988e3f033a)))) (q (q (q (w 0x14cc4808cbf151a 0x241c422841710fa 0x269409549b98a5e 0x211420b8cbf1c7e) (w 0x26e4430852f10fa 0xf8c4b4412b8a5e 0x105c33b8cbf0bf2 0x2c3444b8657108a)) (q (w 0x4ae095852f120e 0x25a61f582f30835 0x19443b6894d155d 0xcbc1bd83709373) (w 0x2c960e68b1e955f 0x7860ee81e106e1 0x1d843b6896f0ec5 0x31e24b7c6570ca2))) (q (q (w 0x31e633186670cae 0x3406197837d1a01 0x112a6bbcd771281 0x30d271fc22f0436) (w 0x7ec40c4c35849a 0x2a0a720c8b51072 0x17fc4a14e438bfe 0x391e32589409c8b)) (q (w 0x3862724c24718ed 0x33143284e1985fa 0x267426886509c97 0x1c1c30b44d18e72) (w 0x1832383c45b0e12 0x245c6f547098956 0x14c4ab8940922f 0x39363118a8092af)))))) (q (q (q (q (q (w 0x255a727c6070029 0x32841634e518be6 0x37c2729c3d7042e 0x37c65db85af0c06) (w 0x292e197837d1495 0xd4a72ac1a90845 0xd4e1e18c61051e 0x2e3272bc32312f9)) (q (w 0x152420d841d033e 0x18b430a8d329cb3 0xbe42154e5b8c4e 0x6245304e5d8612) (w 0xeac17386749cbf 0x398e2d98c189cc3 0x197a732c70b0e49 0x1fda2f6c6530bda))) (q (q (w 0x33c1d64e67877e 0x28761998a1c9cd3 0xa9e1d682a70765 0x9921d9c1f904c1) (w 0x77469b4e6b860e 0x192443141dd8462 0x8e44f8423180a6 0x26a45c68de69cdb)) (q (w 0x379e622854905a6 0xb4c6f383ed1cb1 0x7fc4ab4e6f9a9a 0x6340884e718be6) (w 0x2a2a088c36706c6 0x39ce191836780a6 0x12b2037ccab00dd 0x39d621d84330396)))) (q (q (q (w 0x380a73bc54f1629 0x45c2894e7987fe 0xc1c354411789f2 0x89c02c451385ee) (w 0x1aa62ea896a80b3 0x31f47058dc50e31 0x2a8e2c98aa292d7 0x382e03485d30505)) (q (w 0x17e41a286391281 0x38566718e149cf7 0xe7206fc0df0f89 0x155c29c83a10516) (w 0x311406f89410bee 0x18dc32b832300a6 0x14c0fc8e7a8517 0x1d623e2c76d131e))) (q (q (w 0xf8c3c545db8bb6 0x1cee39d87469cf7 0x195c4a085f712dd 0x390a73ec32300a6) (w 0x390e4b389dd03f6 0x99c0c482d514c1 0x1b4c4a6841b04c2 0x198c6fd86609cff)) (q (w 0x19542ba84b69bf7 0x31144a086670c5a 0x1c743b189670bf2 0x176a25bc6510ed2) (w 0x1d840298e150a02 0x1d8c4b38663097e 0x1db44c789710646 0xf0c1a9817e8aeb))))) (q (q (q (q (w 0xe744c586608bb7 0x2b7434383469317 0xaac4a6898f17a6 0xca43b0876d12ba) (w 0x14e40b385dc9d03 0x10744a086630196 0x259c1b2839d17a6 0x1d8c4ae82ab129a)) (q (w 0xca432587610eda 0x287a0b3c65707ca 0xe1408a833b1616 0x91c6f48a1e873b) (w 0x248a2eec3850672 0x269420d49239832 0x2cde07a8b369617 0x306607e8dd70925))) (q (q (w 0x10ec21a83fd13c1 0x37a61988ac69baf 0xd741aa86410add 0x3a0e2fc88588adf) (w 0x39ba742c3e306c9 0x1d8c4b3876d129a 0x3a1e25b89ec9cdf 0xd6a506c9691419)) (q (w 0x316c5e54e8981fa 0x3a2e19183a09797 0xd4c147816b0585 0x1746674e8d98c2) (w 0x3a3e1dd8cb4999f 0x39d2748c3d31689 0xeec3364e93871a 0x31ee1828c7a9d2b)))) (q (q (q (w 0xa1a0b4c16906a5 0x25aa74bc069071a 0xc1472a4e999b12 0x12940ed85909d37) (w 0x15342a28c450eb2 0xc8c31b865712a2 0x87c686459180a6 0xd141f48bca9d3b)) (q (w 0x25344c7892d19c6 0xcdc1d54bcb8646 0x195438c4e9f87e6 0x8142fa8a009d43) (w 0x27bc0dc497d92fa 0x3a8e034811d162e 0x395a752c8c50e31 0x27744be4ea7944a))) (q (q (w 0x3aa63b68763131e 0x311416986df1d49 0xb646994ea58a92 0x3aae313862d0312) (w 0x1db44a68e7f0845 0x17cc4a04ead8ca2 0x16862d086169d5f 0x254433081ef0ae9)) (q (w 0x259c3b6898f0cae 0x338c74c4eb18ec6 0x10d418b84ac9d33 0x39d61c683bb1cea) (w 0x3ac44c781fd0689 0x37aa758cdeb0eda 0x195c4a047c58f8a 0x3ad6382841c9d67))))))) (q (q (q (q (q (q (w 0x2b9a28bc6430a2d 0x12400787550a36 0x1e0268011000e 0x1892007c0dd06cd) (w 0x39c60140118be6 0x1360c3841c8093 0x3052573c4e90c55 0x16cc0b84c0392ba)) (q (w 0x175e2d985d682e3 0x248a23ac5b308e9 0x171449145938b26 0x17262e489228b8b) (w 0x248a2e3c5c71245 0x16cc12d45cd8b9a 0x12c62d984b084b7 0x248a2e7c5cf1245))) (q (q (w 0x174449145d38ba6 0x16f62de89228ba3 0x248a127c24f1245 0x186449145978b2e) (w 0x16fe2df89228c33 0x248a238c4711245 0x924491425184a2 0x170e2e189228493)) (q (w 0x248a126c24d1245 0x2824491425384a6 0x2a4654889229413 0x248a2d5c5ab1245) (w 0x2a8449146658cca 0x2f365e689229543 0x248a5ddcbbb1245 0x2f7c49148cd919a)))) (q (q (q (w 0x29be537892297bf 0x248a5f2cbe51245 0x320c4914a0f941e 0x30e661c8922982b) (w 0x248a511ca231245 0x1dd44914a7d94fa 0x30762d98c1c8eeb 0x248a3cdc79b1245)) (q (w 0x303c491487590ea 0x172e2e58922981f 0x248a584cb091245 0x1b449149cd939a) (w 0x2d0e5a1892280db 0x248a3ebc7d71245 0x34e44914c839a6e 0x310e62189229a6f))) (q (q (w 0x248a69ccd551245 0x14b449147a58f4a 0x285650a89228a5b 0x248a025c04b1245) (w 0x33744914b119622 0x1e5e3cb892299bb 0x248a4cdc99b1245 0x350c4914c819902)) (q (w 0x35566ab89229a87 0x248a656ccad1245 0x9544914a1b9436 0x35466a8892284ab) (w 0x248a0f2c5b303c9 0x16cc6e44d579b26 0x286650c89229b27 0x248a67dccfb1245))))) (q (q (q (q (w 0x351c4914acb9596 0x335666a89229a8f 0x248a3b2c7651245 0x2324491445588aa) (w 0x284650889229193 0x248a6e4ce3d1245 0x382c4914a439486 0x38f62d98e609c17)) (q (w 0x248a551caa31245 0x30d449141dd83ba 0xb9e2d982e69247 0x31c22d9c24f0b91) (w 0x12a425787550a3a 0x2e22254c0070ebe 0x7dc35f451d977a 0x199c1a280490caa))) (q (q (w 0x37c49d8a590cc6 0x1c28e404998d6 0x14c32587570a3b 0xea4156809e8d7f) (w 0x133c1638937051e 0x2040a9816d15aa 0x1c1e184c3099a 0x80c0708d8882db)) (q (w 0x259c56e894f0f1e 0xab63b68763131e 0x12b204fc007013d 0x1c52b44ad800e) (w 0x24ee0038a28926f 0xb820ddc0070375 0x1c51842e1800e 0x28c60038a489453)))) (q (q (q (w 0xad2524c007164d 0x1c06d42b5800e 0x1e8600387a081b7 0x112a3c3c0070f0d) (w 0x1c4fb444b800e 0x12be00384ae93ef 0x111a226c0070899 0x1c56a4447800e)) (q (w 0x1ed600387b494af 0x26420adc00702b5 0x1c5c44991800e 0x29be0038a6e95ab) (w 0x2fe2519c0071465 0x1c6304b27800e 0x2fe60038c329713 0x2c8a4cbc007132d))) (q (q (w 0x1c6424b23800e 0x30d60038c4c9867 0x27820c7c007031d 0x1c4e649e1800e) (w 0x310e0038c42939b 0x353a626c0071a71 0x1c0dc4c61800e 0x1dc600387708373)) (q (w 0x355260fc007183d 0x1c6a54c85800e 0x78e00381e29a73 0x290a3b2c0070ec9) (w 0x1c6f24a43800e 0x353e0038e309a97 0x37c24dfc007137d 0x1c01c4d55800e)))))) (q (q (q (q (q (w 0x2bb60038aec8073 0x38fa1a9c00706a5 0x1c2ed4de5800e 0x37c60038e8c8bb7) (w 0x5a2718c0071d25 0x1c7514169800e 0x39860038e749c7f 0x2b22003c0071bad)) (q (w 0x40c0cb4dd7840a 0x27a73ac0130522 0x10d416e8191017a 0x3a364c78e5685bb) (w 0x263c64c88c511a1 0x3a8e30e87369d27 0x343a0f2c40903c9 0x201c6d0cda1147e))) (q (q (w 0x226c73980ed1d6f 0x1f8c30f811d03ca 0x974480891b0a5e 0xfac7498eb683cb) (w 0x7944408b5b07da 0x25743db88cb11e2 0x14c328876d0ec2 0x136026868683cb)) (q (w 0x263c4408d7b1d6d 0x1a1e02986510eda 0x39cc44d84051d45 0xe146d0880701da) (w 0x1f8c0f288290d0e 0x796480891b0a5e 0x18ec202c6151b6d 0x69c73983670df2)))) (q (q (q (w 0x1d8439f80ed1af6 0x108c4938189131e 0x19443b6894d0602 0x36d4553461580a6) (w 0x179440383c70ce2 0x14bc47886151cb6 0x108c49381891202 0x1da438e876d129a)) (q (w 0x1edc18080530ca2 0x643548a628d0f 0x20a41ce83850e56 0x254454a80dd03da) (w 0x1a1c44d8e1f1ce6 0x18544038e5b0bca 0x249c21183e30312 0x23c40f288490602))) (q (q (w 0x246c29787e30f6e 0x1db44c7894d1202 0x14c32887690e3a 0x1a1e08c809e83cb) (w 0x7e473f4aa78366 0x2b2a6d0c94d0846 0x28404f4acb870a 0x3534579842b02a6)) (q (w 0x199456588811c3e 0x58c6d088290ba2 0x164c3f187b711e2 0xc04211818907c6) (w 0x20a2579c94d124e 0x35ec2ec88811596 0x1f8c579880701da 0xf8c4c7891b0a5e))))) (q (q (q (q (w 0x18b2579c94d124e 0x179435c8db79ba6 0x7b40f98aa3160a 0xd1441480ef01da) (w 0x2bcc18f897f06ce 0x249c2118ce30312 0x1da44a6898f0e3a 0x1edc46586510eda)) (q (w 0x1ae6180852f00a6 0xeca579c3e31cd9 0x1c8c25c43b385fa 0x374e08c8a56960b) (w 0x1b944d582e31a1d 0x27f406e80ed100e 0xb8e20b898d1102 0x263c17189511135))) (q (q (w 0x1b966da8e2e85c7 0x14c4d5c76d0ca1 0x246c3f1890105c6 0x274c42442e39232) (w 0xb8c0ff81f9122a 0x38fc53142e39232 0x10e2736c38d0c3e 0xeec7184eb79266)) (q (w 0x39b673689009d73 0x28a40dc8063028d 0xf8c3de81070802 0x1a5433a47bd871a) (w 0x245447180690baa 0x6e43cd8ab30a56 0x1ef457c84391092 0x35ec37189531236)))) (q (q (q (w 0x201c0768e6d1102 0x1a561c689011d22 0x1a544f08bff1235 0x24643f182e31052) (w 0x12b41d642e39a42 0x35b4739889a8d2b 0x7fc0fc89151092 0x21223cdc919122e)) (q (w 0x1ef60298cb11662 0x1ef448a8a251939 0x3b440380530646 0x159433747bd9202) (w 0x7c45d44917878e 0x1da436989dd0e3a 0x1944564876d0ec6 0x9743db88cb1a4a))) (q (q (w 0x24540ff89170bca 0xf1c37280531166 0x38c40387bd1136 0x24043cd80ef01da) (w 0x1ae2372c91905c6 0x2404658884903ca 0xf6c3048e2e83cb 0x1e9430f46b99232)) (q (w 0x14bc3f184c91592 0x1794102852b11c6 0x1ae4424860d1202 0x22cc48c81e5122a) (w 0x201c372882905c6 0x19a20f2c90101da 0x240407688070aca 0x29ca0f2c91903ca)))))))) (q (q (q (q (q (q (q (w 0x220444d82e38812 0x1f8c54583210646 0x2404029891b0a5e 0x1b9441481e50c3e) (w 0x15961f3881c83cb 0x18361f4819f0839 0x18440eb81db0b6d 0x18342b283448d73)) (q (w 0x367407080eb194a 0x1db4739894d131e 0x232c47889150ca2 0x159619180530f6e) (w 0x323c1f382cf0835 0x1cfc4a6898f0c1a 0x14c32887610eda 0x28946af42cf8b12))) (q (q (w 0x5c43d646e580a6 0x1ef60dc81468f37 0x63a017c039005d 0xfcc11b8435061e) (w 0x63e1c083bb1d1e 0x1f8a11bc0e506cd 0xcd4637481d9a42 0x24641e6835706ba)) (q (w 0x245e0f28865070e 0x79443280fd1b29 0x96448b881d12a7 0x79443283cd070e) (w 0x254c6cd49179232 0x21941c589db1396 0x1c1449449db83ca 0x2204539c64b0e0b)))) (q (q (q (w 0x245c459832f1517 0xf5c42483c11136 0x219440e891913b6 0x2a2c44d4ab383ca) (w 0x276c1eb88490782 0x219448c89171166 0x187a598c81d03ca 0x2cc44f38ba9823a)) (q (w 0x365c5598d030032 0x794432881d0716 0x287c03181449567 0x276c1a78c6f163e) (w 0x7944328ab3103a 0xf5c44d88491516 0x22cc40e89db0782 0x7944328919122e))) (q (q (w 0x245e2688700869f 0xd3c41489db9252 0x24641e08c269517 0x166414c81e510ca) (w 0x2302545ca8b1136 0x1db44a686d31556 0x2fea555c2fb0ca2 0x2ace3f182391752)) (q (w 0x1064023819d162d 0x2ab41f1840f0822 0x1b3c30f8a630e02 0x7ec17d8ab304c2) (w 0x24043f1837f065e 0x2a2c440891b1a42 0xd3c41481e510ca 0x379459486be8833))))) (q (q (q (q (w 0x191408e84f9195a 0x191c32485931216 0x794432837f065e 0x2ace6b986509517) (w 0xd3c4148aad07c6 0x794432837f065e 0x245429787e31516 0xcbc6fa4a8b8832)) (q (w 0x2a2c30f4b3186fe 0x29cc44d4a8b9202 0x298c22e8d0e97ff 0x35bc27c8de51aaa) (w 0x219448c8331176e 0x3f47074c6f83ca 0x343c59c80189a1f 0xf0430f8c6f0b2a))) (q (q (w 0x24640f288650662 0x14bc3f18419122a 0x2a2c4408bff1202 0x2a2e2c986448833) (w 0x2a3c4ae86fd1251 0x3f435f4bff8652 0x45c1bf8581195a 0x242c2388881023a)) (q (w 0x194428d89f90c96 0x21241eb881d1202 0x79443289190832 0x160446c89528d7f) (w 0x219448c83d706fe 0x144430f4c6f83ca 0xa4473a83b10a7e 0x13cc09b8abb1136)))) (q (q (q (w 0x3f407a80190666 0x79443283d71a4a 0x31bc440834f1232 0x2124480852f0fc6) (w 0x11c408b41378832 0x318c00c861f022f 0x20a457881ed0452 0x31bc44086d3069e)) (q (w 0x2874480852f0fc6 0x1afc3b6894d026e 0x246420c884907ae 0x226a09bc1e510ca) (w 0x1db44a681371576 0x22041a78d250d7e 0x240429787e318de 0x3a2209bc4191092))) (q (q (w 0x14ac48042298452 0x4de09b834f91c6 0x333220cc9531455 0x27244ec801912a6) (w 0x79443283cd0712 0xa6461346bf9232 0x2194515c3cd12a7 0x22cc35f891903ca)) (q (w 0x13cc20c46bf826e 0xe244e486bf1092 0x219409b88b3079a 0x40209bc91903ca) (w 0x4dc5ae41e5835a 0xcd400c41379202 0x1afe67684198666 0x1ba48cc3e31c05)))))) (q (q (q (q (q (w 0x54c2ed406f8232 0x309e3d08a570552 0x2c02637c7c51051 0x14c49f4b01871a) (w 0x80c74c8900999b 0x23c446587b715ba 0x333451281371092 0x8147284d5580a6)) (q (w 0x4dc2fc89569abf 0xcdc7124d73840a 0x287c53c88b29b2b 0x1c7419b840916e6) (w 0x1db43b4889b129a 0x17e415b8deb0cae 0x212409b87c51052 0x366e40e8d551102))) (q (q (w 0x24546facc4318dd 0x383e09b811d1ae6 0x4da717c7c5026d 0x355444088491bea) (w 0x20a26facd9b103a 0x6cc4034e2f9c5e 0xcec45980190aca 0xdd41ff840f1136)) (q (w 0x93c4f38b111472 0x21246fa8e2f070a 0x366c6aa8881103a 0x354403484728acb) (w 0x383c6b9891519f6 0x366c2b2811518de 0x355444081371092 0x1a46264565903a)))) (q (q (q (w 0x159448d4c4d8ba6 0x311c49983728acb 0x246a637c32f06fe 0x21941bf832f174a) (w 0x226a6aacba90aca 0x4dc32b8b1f161a 0x246648c88c09ae7 0x1df4324894d1216)) (q (w 0x4dc42486611282 0x22cc2b288651ae6 0x212409b85f91aaa 0x8946cc4d559052) (w 0x2c5a6ccc37f1662 0x238c249861f017e 0x1674235844f08fa 0x191c031837f0b72))) (q (q (w 0x1de439f87390b12 0x24542ff86610ee6 0x93c50f82471b32 0x212419782391aaa) (w 0x35cc2b28865026e 0x11f45d4837488fb 0x1594432832f06fe 0xa24217447d9236)) (q (w 0x1b6c44d829f0662 0x19444a0876d0cae 0x1b0c0f685f905fa 0x192c42481370796) (w 0x219423e88811236 0x7b4756442f8aca 0x58c41488f106ba 0x35564ac8aba9753))))) (q (q (q (q (w 0xbec23e88811136 0x30dc14e4d739092 0x10ac1d580a50512 0x27b44b483e307da) (w 0x1db44a686db1182 0x35cc19883bf159e 0x58c21788b305f6 0x4a442488f10f6e)) (q (w 0x219423e88811052 0x1554300429d8aca 0x1d8c4a68967141a 0x232c3db8acf0eda) (w 0x20a4424813711e2 0xd5a217c47d1102 0x195c44d8331076a 0x259c2fc81370cc2))) (q (q (w 0xe2409b88490ec6 0xa74403842f1166 0x192c328856510ca 0x57214ec47d1102) (w 0x19dc59c85410662 0x28a20aec4f7176e 0x34c41ac442f8396 0x195c44d83310c6a)) (q (w 0x27141c589dd026e 0x24fc09b864b0cc2 0xa7423e88810c96 0x37522a0c56510ca) (w 0x175454c46018396 0x190420c834f141b 0xa741c5822506b2 0x150214ec56510ca)))) (q (q (q (w 0x4dc14e89150bfe 0x924705429d9092 0x10662fc8b1c869f 0x3ec40389010aa6) (w 0x11f4440864b053a 0x4dc2b288651092 0x9440f5429d903a 0x1506238850e88fb)) (q (w 0x1e3c01485531b61 0x16742cf866705a6 0x1d8c31a89dd12ce 0x3a1a2b2c6511282) (w 0x1db44a682fd0a5e 0x195c723478f8ca2 0x116c73284ea9093 0x9445d344b5896a))) (q (q (w 0xcbc1bd8358974f 0xcbc1be8358986f 0x35ce0b38ace9a63 0x366e29c81d91d15) (w 0x37c02484bd0edd 0x263c4ee89670b3a 0x1d8c10481f70c6a 0x37ac72889410eda)) (q (w 0x1262f9852f00a6 0x186a6d8c6b3026d 0x1de46d8461b8676 0x219448a8951128a) (w 0xa740f6821d0442 0x375609b889b0cae 0x96a160c2970581 0x165458f8a1f180a))))))) (q (q (q (q (q (q (w 0x301655185a90c82 0x37d613f828700c6 0x226c4408e1f0e81 0x6417388fc8e83) (w 0x190419d86750b5e 0x177414e8a1f1492 0xe740bd42e7963e 0x201c29b8aed00fa)) (q (w 0x3741f38de71792 0xc8c7398e7d17a6 0x3664050809910ca 0x1d042ee824b05ce) (w 0x23c446587b70472 0x12fc2f28dd5053a 0x311433185430cc2 0x226c32b8db1122a))) (q (q (w 0x257469087e3163e 0x1db44a687610556 0x5ee32381370ca2 0x220470f832912dd) (w 0x5ec13e806305ce 0x1edc6fa85d10c8e 0x17946ea88f11196 0x24543318661097e)) (q (w 0x1f8c44d86571b62 0x30120bdc1371a42 0xf8c08c837704e6 0x253455d841b1102) (w 0x1f8c44d86510eda 0x27c1788dd51a42 0x9ce14e83130616 0x5ea173c6471545)))) (q (q (q (w 0x36c448a82e704e6 0x226c32b86610bca 0x33520bdcdd5026e 0x242c440832f023a) (w 0x191c324864b10ca 0x1f8c328827380a6 0x387c74042e79a42 0xe2c1c288651102)) (q (w 0xb9c3b1896702f6 0x23c446587b704e6 0x226c32b8d210fc6 0x61472e417b826e) (w 0x195c544898b12da 0x1d0608a8a3885cf 0x25744a6804d06c9 0x1b841b387610eda))) (q (q (w 0x13619080530ca2 0x245247ec3850e81 0x35c413985531682 0x371c1c58901100e) (w 0x5ec69087e3053a 0x322c4ab4a39826e 0x343457649578be6 0x6402e80810ace)) (q (w 0x31645838a3116d2 0x150c40381030786 0x4dc32d8667139e 0x8322b3c901053a) (w 0x2b7407785010d4e 0x307c4408321129e 0x4dc14c85430cba 0xa740818c5900a6))))) (q (q (q (q (w 0x44417188808cbb 0x25240eb851b1216 0x2f8452c80ef068a 0x34843f18b1f02f6) (w 0x247438c86af00a6 0x23c44b38c451b8a 0x4dc51c886519c6 0x201a171c7b71196)) (q (w 0x159c17185530cba 0x1b044ab89150442 0x31146e2891d0e32 0x25744c7896719c6) (w 0x19443b0876d0ec6 0xa7447888cb0f6e 0x2c7c09b817b04ba 0x21940298d210fc6))) (q (q (w 0x38f20bdc9011472 0x5f2171c3370812 0x52a0c0c1811276 0x195c0c181790a86) (w 0x28a448d414b8646 0xf3c0a5856780fa 0x52e09b83e3053a 0x22cc1e783111689)) (q (w 0x345a32ec29d02f6 0x1a9e1e78b8902e6 0x10c42b3c5670579 0xfdc0b18bc10d4e) (w 0xf3c1888387043a 0x10c614e817b1166 0x25144b880dd0295 0xe1c432839b0de6)))) (q (q (q (w 0xa241728b890876 0xca409b86570622 0xa741e789971102 0x52e1f1817b1166) (w 0xa741e783110acd 0x159e0a5817b1166 0x7b41108e511229 0x4dc0a5843110ca)) (q (w 0x1f020a5c29d0ace 0x366c2ab44318cba 0x39c4a886370516 0x17a44c7896701d2) (w 0x1db43b183670bee 0x39e32b8deb056e 0x93430c85cb0f71 0x39c33c876c8517))) (q (q (w 0x246c218828b1bd6 0x10dc1c38b8910ca 0x2204194814b1866 0x23c446587b7132e) (w 0x58c1888299026e 0xa740bd88b3079e 0x2402073c65d0fc6 0xa74459831101b6)) (q (w 0x3a7400c414b826e 0x2e241a9815502d6 0x5ae14e8103079e 0xa2e14e8bc107ed) (w 0x5ac145814b10c9 0x58c073889b0206 0x39e14e817b1166 0x201c3f180e5167d)))))) (q (q (q (q (q (w 0xc44718888101ce 0x5ec459829d076e 0x10cc1fc891a8297 0xe041888cb482d7) (w 0x5ec459829d076e 0xe1c0b5414b8296 0xc441db814b10ca 0x52e0bd88b3053a)) (q (w 0x5ae18883c912c5 0x1d8c4b38a031201 0x52c44d82730ca2 0x9ce09b80e7100e) (w 0x30ec35f428b8f72 0x8841fb838715a6 0xc8c11b43f7853a 0x3a5c3f183f710ca))) (q (q (w 0x22cc18882210baa 0x52c44d829d02f6 0x8de14580e7100e 0x1f0432589cd1101) (w 0x17cc15b856504e6 0xa2c23c8237122a 0x5ec45988f11196 0x4dc0a5889b0cae)) (q (w 0x27ba073c0e7100e 0x52e0dc824b153e 0x27a0bdc0631d6d 0x10ca11bc3130616) (w 0xf2421d81cb1266 0x3202139c8b3053a 0x242c3b18a6313f2 0x4dc2a9851b17c2)))) (q (q (q (w 0xc8c758428b81da 0x23c44658d7287ef 0x349c4854431826e 0xf5407d8ba90c92) (w 0x1f8c1bf80e7053a 0x187a2b3c32f0a5e 0x253449683e31c06 0x159c4038a030efa)) (q (w 0x349421887e31102 0x20a409b89010a5e 0x374c139443181ce 0x2d74459837b053a) (w 0x24041bd832f174a 0x197a139c4311166 0xda406281f1150a 0x2e542f380190be6))) (q (q (w 0x2e0465781ed042e 0x280c403881d0712 0x1d8c4ee8967177e 0x9cc440864b0ca2) (w 0x1edc21888b30792 0xa7414c88f11196 0x20a409b86571202 0x1edc1fb427381ce)) (q (w 0x39c41488f11196 0x9cc43281371202 0xa943d042739236 0x226c4eb891a854b) (w 0xe245c0443184e6 0x197c3428ea08acf 0x259c0f883690bda 0x189a2e5c5f313ba))))) (q (q (q (q (w 0x1c7420d8acf1842 0x1de43bd894d133a 0x199c057819f0efa 0x35c22f4cad71346) (w 0x2194440861f86fe 0x226c14e8deb159e 0x240429787e304e6 0xa2c30f88648cbb)) (q (w 0x245432e8e6f1102 0x232c3db85e90be6 0x9cc44d829d11e2 0x14bc3f18d25026e) (w 0x39c48084311166 0x3ab407788b68517 0x338c48e8c451b8a 0x263c4b3805317c2))) (q (q (w 0x129c3b6876310ca 0x23c446587b70cba 0x39c4148d25026e 0xa2c403810318b2) (w 0x1f8c14e82731136 0x240421888b30a5e 0x640408d828bd3 0x115c47185cb018a)) (q (w 0x16740f6844f08a6 0x259c32f86350b3e 0x23c446587b713ba 0x40c62c80e71052) (w 0x1f8c14e82731136 0x4dc2f989010a5e 0x184439b88808b97 0x1d443b18627159e)))) (q (q (q (w 0x17a448a85f30b96 0x9cc44d828b100e 0x39c4598d251236 0x108a145c1370862) (w 0x2044a68183033a 0x2da456780190eda 0x2c1c60f8a311102 0x201c08183c318b2)) (q (w 0xa7414585430aa6 0x4dc139889b1236 0x14bc3f180e71a4a 0x6648084311166) (w 0x1bd468380ef1b5d 0x371448e8d1c81cf 0x1b7c4b38ce315ba 0x9ce4b38ea4826f))) (q (q (w 0x1834749877d1bcd 0x9ce13986ff16fe 0x832145c1571925 0xa764a78345004a) (w 0x23aa218ce6311f5 0x28c41a045cb8a56 0x29c44ea845f1bda 0x11c43d2867709a6)) (q (w 0x23ec21885d30686 0x23ac29787db00d2 0x146c47785cb11b6 0x11c42e444d391d6) (w 0x187e29388ea8bd3 0x134e269865d8032 0x5c00a800d09ad 0x156428d8c708cf3))))))))) (q (q (q (q (q (q (q (q (w 0x14bc3ed81bb0afe 0x174c5fa866511d6 0x10c42c985cb11b6 0x6ee32e88fb09a6) (w 0x62269c6031199 0x18aa32ec5590a4e 0x1da438e86a7860a 0x136426a80530ca2)) (q (w 0x3042357c1bb1042 0x72400c46bf899a 0x158e2b180188393 0x620e3c1c70031) (w 0x13b400c41c38386 0x157e2af801889db 0x622b0c5610031 0x73c00c44f189e2))) (q (q (w 0x15662ac8018839f 0x622adc55b0031 0x6dc00c41bd837a 0x7460e88018836f) (w 0x620e6c1cd0031 0x15ec00c45858b0a 0x15fe2bf80188af7 0x15a200cc5830031)) (q (w 0xe0400345698ae2 0xe061c18e3e800f 0x52a2b8c38d0c01 0x105c4df414b871a) (w 0x180632b898a8b07 0x1592166c2cd1459 0xe0c43c45658be6 0x73c076843b13fa)))) (q (q (q (w 0x14bc2b187db0ffe 0x19bc47a81ff0a4e 0xbf442083d11386 0x189431585e505e2) (w 0x1db43b4898f0e3a 0x23426c84d50ca2 0x127c24e80930122 0x208447580530942)) (q (w 0x156433c41bb8376 0x217430f89b30abe 0xe2c34f41bb8376 0x1a9c61488211082) (w 0x349a30fc4d909aa 0x2674567887906fe 0x134c47a861f0ea6 0x146c70684f70cf2))) (q (q (w 0x24c048808d0c86 0x1f6c250849f093a 0x187e0dd88ab0a5e 0x23428d85411c19) (w 0x127c24e80930122 0x1506475861f0942 0x20841828aff159d 0x17a4296824910f2)) (q (w 0x22ac26c84d508e2 0x23ba30fc5970376 0x3f426b861f0a36 0x23ac29787db01ea) (w 0x1eb43ed44d78a82 0x383423888eb0a5e 0x1944567864910f2 0x20843538753133a))))) (q (q (q (q (w 0x136426a84d70ba6 0x12740498091011a 0x6ec45584a1093e 0x135c357885c89af) (w 0x236a0ddc1bb1156 0x10c40dd84d78b96 0x1506176861c8377 0x2fe2bf80bf0af5)) (q (w 0x23dc26c84d50021 0x149c27840118376 0x46c04f80470932 0xbac23888eb1686) (w 0x173c54885930eea 0xbae1128d968377 0x6ec477851b11d5 0x1f6c29788ea8377))) (q (q (w 0x21e20ddc4d70376 0x236c23887ad159e 0x14bc2958e0d0fb6 0x24c048808d0a36) (w 0x23ac250849f093a 0x23d40088753133a 0x62008c4310376 0x2782046c4f103a2)) (q (w 0x73c0a384390236 0x187433d409180d2 0xe1c1e68433061e 0x46e11289ba8127) (w 0x6ee1cd82ab1c4d 0xb1c0b9817511d9 0x3dc3af821707aa 0x10c607d852f01fe)))) (q (q (q (w 0xca41f282890375 0x6b451b41bb8cae 0xe4c1aa449d8fd2 0x27a24fc333042e) (w 0x2f40db84a1851a 0x165c12888ed03d6 0x198c6b189f90a86 0x1bfc3808967133a)) (q (w 0x14bc08187d10cae 0xe546b2856089ab 0x7a428d87e1176e 0x6744768175058a) (w 0x85c1ea84d50846 0x3fc07b875f0666 0x14bc07d843105e2 0x6b60d68e2082eb))) (q (q (w 0x1fa41ea8175093d 0x3fc07b875f035a 0x2a220bac52f01f6 0x9ec3e78a531966) (w 0x5d417888d905de 0xf5421881ad0fd2 0x3dc3af81030fa2 0x5d607d852f01fe)) (q (w 0x2f4c05682cb0855 0x2aec293836312da 0x1f3c32583e50652 0x2574155894d05de) (w 0x1e0433087730efa 0x2b600886570a5e 0x32c18182f50efd 0xf943008a890316)))))) (q (q (q (q (q (w 0xd8432780110652 0x165c0f5823906c6 0xca41f28781151e 0xf940dd8e290f9e) (w 0x179419982170f9e 0x149c534418b8f92 0x14bc4b6839f030a 0x25345bf87730556)) (q (w 0x4432b86610efa 0xc1402b8baa830b 0x1a6c363852b0402 0x327c05087e50d16) (w 0x19243f08bb70242 0xfa41bc86510c62 0xa345bf818507c6 0x1b4c39c899d0512))) (q (q (w 0x1df43bc81eb129a 0xadc330859704a2 0x2b43e4818b06be 0x1e041ea81630cae) (w 0x40c3e88333042e 0x14bc07f80f70ebe 0x440ba85e501f6 0x3fc297875f093a)) (q (w 0x2b607d87cb01ee 0xb145bb80bd0941 0x19120b9c173058e 0x5840bf41758a7e) (w 0x5c5cc808516ee 0x295a0c2c10307aa 0x2fe421a843b07fa 0x6b603e84ac8317)))) (q (q (q (w 0x17620ddc4f10925 0x7a617e81f91482 0x9ee401897b0f8d 0xa3644b80ed0fe9) (w 0x2b04405893904f5 0xbd61e68b9c8597 0x33ec1278a4f08e5 0xde60e7857e86c3)) (q (w 0xd141a683230519 0x10c600886f8851b 0x1fea24ec011142d 0x44345449f8022) (w 0x135600887188943 0x1a3226bc0110d49 0x4438f44d98022 0x172e00887168a7f))) (q (q (w 0x1a0230fc0110d11 0x44252464f8022 0x155e0088556894b 0x15f233cc0111351) (w 0x4462f457d8022 0x1a260088c528d03 0x2f62345c0111719 0x44228468d8022)) (q (w 0x10ae008842a88a3 0x105234fc01111a1 0x445e844158022 0x1abe0088c988d4b) (w 0x323a01fc011007d 0x4453046f58022 0x1c5e0088bb48df3 0x367238cc0111b7d))))) (q (q (q (q (w 0x444a4471f8022 0x17c600885f08eff 0x39623d0c01112dd 0x446f347b78022) (w 0x1f060088e5e8f73 0x39723edc01112d5 0x4428947e38022 0x1fee0088e148a27)) (q (w 0x3ab23c9c0110f25 0x4415647ff8022 0x12de00884b6855b 0x59a2bac0110ae9) (w 0x442c841678022 0x201e0088e7e8b23 0x39ba40ec0111795 0x446fd48218022))) (q (q (w 0x185600886149053 0xb3a420c0111b41 0x442b242cf8022 0x1e3e008878e8acb) (w 0xb9a024c0110091 0x4402642e78022 0xfde00883f6809b 0x9ca09bc011026d)) (q (w 0x4545fd40118022 0x21762af88ac84e7 0x2b3a432c19d0afd 0x220643e887982ce) (w 0x1dda44dc8c306fe 0x50a455c5610ab6 0x1f7c44d811d15da 0x9441298bd718f6)))) (q (q (q (w 0x14c447f88df1522 0x21f43be894d0a3e 0x198c3bc899d159e 0x21842a188ab0cae) (w 0x226c67289069137 0x22ce3b486509137 0x12ec01f48b78c92 0x1c7413382a30c5a)) (q (w 0xfa445b86930db2 0xfe17d8b7f0836 0x147c03b86a109d5 0x28c00e84bb0a42) (w 0x1c7415182670c5a 0x1c0438186d70d9e 0x7617d803f0dfe 0x1ee201fce7310c1))) (q (q (w 0x331431384b705b2 0x1d8c3b489670e3a 0x1de21181890bf2 0x1912051c3cd15e9) (w 0x13ec5a644bb865e 0x7a607281e88d43 0x2afc08e86471685 0x32ac07a87aa8d9f)) (q (w 0xdfc549811d1a4e 0x356236bcabf065e 0x1fac32489130d9e 0x1942367c6511a32) (w 0x1b5c48947ab8c92 0x1b5e029864910da 0x27a2037c09900dd 0x734197837f023a))))))) (q (q (q (q (q (q (w 0x192436b886d1226 0x1b3c56f865100a6 0x1dd2367cd190fd6 0x1dda36bc8ff0c22) (w 0x55c0c048b78ab2 0x232e67b866c8303 0x23fa468c3d91005 0x91c52348db8a46)) (q (w 0x60c0aa87e691c7 0x2bda3f3c10302fa 0xf3448348eb927e 0x223c4c3883c91df) (w 0x23c62c982250ba2 0xcc41978881112d 0x35dc56748819186 0x308c45b48f58c96))) (q (q (w 0x102448448f78cda 0x2406518867691f7 0x242e4838c230eed 0x194248ac821159d) (w 0x197c31786351126 0x224e2f980950ef2 0x27a485c3bd1215 0x2d4248dc1bd03a2)) (q (w 0x245443e493997ae 0x230c1fc8409115e 0x1bec6b2493b8f5e 0x6a44bb8305104a) (w 0x241c485866d0ab2 0x192c1f182991276 0x102443e83f9115e 0xaf2485c3bd0cee)))) (q (q (q (w 0x24e452e83a70e5a 0x106c0ce82f1060a 0x40c03e8df7083a 0x1db44a6890b1006) (w 0x1024457887d159e 0x10342058a3107f2 0xef414c867707c6 0x242e2ac866c874f)) (q (w 0x2c6a1d3c3a71211 0x12ac305493988e2 0x252632d87770c17 0x1d54128861d0ce5) (w 0x380c17480f501fa 0xcbc1bf8a931a4e 0x258c6b2857a92c7 0x2b3c43e87ab11fe))) (q (q (w 0x26744a484cd098a 0x225c32b86610ef2 0x1d524a4c909074e 0x258e1e485671392) (w 0x19dc339840f0c39 0x28343aa496b9212 0x25b632083350666 0xe9c4b7ceb3112d)) (q (w 0xe1c45749778c96 0x24245898d3c92f7 0x1df44a68305125a 0x23fa4c3c6570cc2) (w 0x175446f8521176e 0x16962d28987104a 0xae413f82b7049d 0x9fe115837d05de))))) (q (q (q (q (w 0x9fc4c3c9871049 0xcbc61d88af0b4a 0x181c3bb897710fa 0x225c32b89490456) (w 0xdfc368427f874e 0x3594197890707ae 0xe2427989628b4b 0x1db44a68577115e)) (q (w 0x21f46b2864b0ca2 0x33a42ac88030b4a 0xf5c30487770cda 0xe9c44b827f120e) (w 0x1f7a2bbcce704ff 0x148469a88ff1526 0x33ac6a585d311be 0xcbc10e837d049e))) (q (q (w 0x1944325887c8b4b 0x24224a4c37b0da3 0xf943d0496393d6 0x192c19487af1186) (w 0x240c500839a92ef 0xb0c0f6822b0512 0x28a448442c3858e 0xaac39c82c30166)) (q (w 0x195c33087730ef2 0x241c1e483a7112e 0x10ec1f1827f0aee 0xb0e4a483c90866) (w 0x295c567896310f9 0x19d448442c38586 0x195c49e82c29293 0x15dc48383a7112e)))) (q (q (q (w 0xadc2d289868587 0x1de44ce8acf10fa 0x195c16188af0cc2 0xe9c44b8577120e) (w 0x2eec01985ae8587 0x17941638e3b0b26 0xc5459140338586 0x38ea019c3c90066)) (q (w 0x242401985778456 0x225c4618879115e 0xb0a019c2c3074e 0x190456345778aee) (w 0x21c41085af115e 0x21e3d788c31006 0x16964bb897b1bf1 0x12c404380b1138d))) (q (q (w 0x208445782bf058e 0x19443d788c31006 0x22bc188887d0c96 0x19442d288031042) (w 0x21f432587af1186 0xafe60b8760810f 0x21c41286511212 0xb0c2f28e3b0bee)) (q (w 0x192c1d388970652 0xce43e85770066 0x22bc043c8210ca1 0xcc1ea83c91006) (w 0x1ebc461887d0c96 0x1ee41f387b68067 0x1d8c4a689670c1a 0x12c632386510eda)))))) (q (q (q (q (q (w 0xb0c3d788c30bee 0xf5440183a7112e 0xbbe17780328aef 0x67440188bf11d9) (w 0x1ebc4618ab10962 0x12fc2a1876d129a 0x19443b189670cc6 0x209444b86570c8e)) (q (w 0xe9c01982c305de 0x292433b42ef8aee 0x131e263856c8963 0x148447f8bb7017e) (w 0x16bc48485310962 0x237c71d822b0b26 0xcbc32d82c30bca 0x2eea258c2ef0066))) (q (q (w 0x12c471d856d8456 0x12c617782c30bca 0x6122bbce3b0585 0x119c0b9889b0956) (w 0x2de42d78bd7104a 0x38442b68ac51546 0xf542bb822b0b26 0xd0c45782ef0962)) (q (w 0xb0c2f283a7112e 0x38ea0b9c033065e 0xcbc0b9837b15a6 0x241a019c2c30066) (w 0xb0c2f2803319ce 0xcc61289468067 0x39e447f4173920e 0x195c723851f10fa)))) (q (q (q (w 0x21142fa890902e6 0x5ce6b289030066 0x312c47a839d10f9 0xe2c483835d03da) (w 0x24620c2c0fb1c0a 0x134447f887d0e02 0x20940fd801d13b6 0x6162fa8803030a)) (q (w 0x2092161c91713d9 0x6140d482c31b1a 0x35940b988af1212 0x5ce4818033108a) (w 0x1c746148b471211 0xb0e0d284230e06 0xf8c177ce0311fd 0xdfc55588c10c92))) (q (q (w 0x134443e8701065e 0x363441281fb13b6 0xcc42282c30fbe 0x61448443a79206) (w 0x232c09541859206 0x6143ef80331212 0x21144578cbf074e 0x12d20c2c1730066)) (q (w 0x18b40548023090a 0x7ec17e82670b46 0x6f44f043a78bea 0x12161c38433086a) (w 0x1d4c36989dd074d 0xe9e268876d0ec6 0x1de2255c8f7120d 0x7ec25586ef012a))))) (q (q (q (q (w 0xcc4228485104a 0xe9e1d38650890b 0x53e0a6814f0efd 0xffc43e88490955) (w 0x211424285f51212 0x240c0b981850066 0xffc723887c82e7 0x241c48486570bea)) (q (w 0x6160198845079a 0x211416188d10255 0x2a4c47f42c38066 0x191c324832f049e) (w 0x2674567865110fa 0x12161c5841b0e02 0x29342eb8239194d 0x81c25a847b08f2))) (q (q (w 0x299c2ce862d03da 0x1da439f89dd0e3a 0x2842fa87610ec6 0x1f7a103c5890c8e) (w 0x32fc48482c3090a 0xcc1f18185115e 0x61641281731206 0x287c32382070ca1)) (q (w 0xf9443e832f1a8e 0xb0c3ef838b090a 0x21144578cbf1212 0x20940b989030066) (w 0x18444a44207830a 0x337c48442c39a7a 0x10e40de81d1013e 0x21f419782c305e2)))) (q (q (q (w 0xe1c48386571092 0x17d40c28207079a 0x5cc4818033108a 0x147c1774185904a) (w 0x279c5bd42079aca 0xcbc6b2811d1a4e 0x209428f88ff06fa 0x23bc4574185830a)) (q (w 0x259c49486ef0587 0x19443b68763129a 0x21140c2887d0c96 0xb0a0c2c1730066) (w 0xb0e2fa89db1092 0x120c1f182070969 0x1ce40a785a30c02 0x1cc31d858b0b1a))) (q (q (w 0x2f8c3bc807500e2 0x195c37789e317ce 0xf2c1e68803120e 0x7ec2fa87af1186) (w 0x1c6161887d05fa 0x1c043a98b711181 0x1c445784d11212 0x17d40b9818505fa)) (q (w 0x1c64818033108a 0x1c444b88fb16c9 0x1394011870680e7 0x2f542f785a309ce) (w 0x2774316862704ce 0x1db43b187530da6 0x17d456784d1074e 0x2fdc17e81fb0c96)))))))) (q (q (q (q (q (q (q (w 0x1db44a68b0a8047 0xcc4228301159e 0x275c457407590fa 0x225c039890900ea) (w 0x157c334407180e2 0x15fc261801880e7 0x5ce60c814880eb 0x1dda0c2c32f1425)) (q (w 0x3592103c5590abe 0x70c0a442c38252 0x365c124875485df 0x8941c58a0d1c16) (w 0x17c468443a78b26 0x32f44ec8bd688f7 0x369c3aa44838796 0xf945ff44859396))) (q (q (w 0x7b42f28bba8957 0x1b4c38e82610c4e 0x1212258c76d0ed2 0xe9c6b2448593b2) (w 0x12d6038853111be 0x130e41084b7140d 0x22bc43e8acf0c96 0x1ebc461838906fe)) (q (w 0x1ddc58d815c89cb 0x11c42e784d314fa 0x14c43ef88ff11be 0x164c1ec82c30a3e) (w 0x24e446f415d80e2 0x1ddc28f853111fe 0x5760ae866d1846 0x2422241c37b0905)))) (q (q (q (w 0x21f4424889713ae 0x57448385f90906 0x120e0388033108a 0x225c6a1884910f9) (w 0x139407d8cc91a7e 0x220416187df1212 0x17e417e8483115e 0x574483853111be)) (q (w 0xcc42284b5104a 0x147c36b86268907 0x200c73b877b0e3a 0x14c446f85cf0906) (w 0xbf40ae89070bf2 0xcc42284b5104a 0x23fa0aec0710b26 0x164c2e787750f56))) (q (q (w 0x13ac04586168907 0x193c25287210e96 0x259c2a48c4505a6 0x189c30884830ec6) (w 0xbf423c88c31d06 0x259c4ce8e4a8907 0x211424187510ea6 0x120e0ae80710066)) (q (w 0x13f225acbb70eed 0x7340a285850ab2 0xdfc6a1806509e2 0x12d447f85230fbe) (w 0x5742c9832f0976 0x38b2273c07109a6 0x19dc33983c11416 0x156447b89b30afe))))) (q (q (q (q (w 0x2fc0c981d28aef 0x15642bb88ed0cee 0x139c47b8777079a 0x1c448384d302ba) (w 0x74e40184831212 0x233448388b70cd1 0x5740e985e50bf2 0x74e019884500e2)) (q (w 0x1f7c4b684b511b5 0x173c2d684c9074e 0x20941128aa30b26 0x1ada0e9c07103a6) (w 0x2cc45498d2704a2 0x24ec33b43a7865e 0x21142fc8849112e 0x180c03944838066))) (q (q (w 0x241c2bb8777096b 0x2424401887d0906 0xe9a241c07102ba 0xe9e038848306fe) (w 0xe9c241c52111fd 0x1f7a1d3c1d311be 0x237c1d384e78a6a 0x33dc51b41d383a6)) (q (w 0x7447f43a782c6 0x8946f2882509f2 0x33241ac889703da 0x32fc44084e50c8a) (w 0x17e40b18593115e 0x121200ec0fb108a 0x741e585778712 0x5740e4857e803b)))) (q (q (q (w 0x4ac457458b83a6 0xcc00e87df0b16 0x5740e983a7120e 0x71c04f401d80e2) (w 0x22ac00e89088b17 0x307400ec15d03a6 0x6a4503415d9212 0x81c3bb8e351006)) (q (w 0x74323866d1846 0x5744578033197e 0x241c261865083a7 0x21143d788c303a6) (w 0xcc65f801d0c8e 0x281a0e9c15d115e 0x16363c784c3834a 0x19b4103c533040d))) (q (q (w 0x20943ef858d120e 0x74c43e837d06fe 0x7432388451186 0xcc0ae8cbf115e) (w 0x6945aa842283a7 0x57465f88af1212 0x12ac43e458d8066 0x16961c5837f104a)) (q (w 0x200c44b858d0fbe 0xcc42283d90782 0x74c0ae88af003a 0x1f7c0d284b683a7) (w 0x74c48384e5140e 0x7432388451186 0x5744578033197e 0x19a410387de83a7)))))) (q (q (q (q (q (w 0x179442285f9120e 0x225c2d2803303a6 0x17e4483866b0782 0xcc42281d30bca) (w 0x74e0ae88af003a 0x2094255896b10f9 0x22bc00e8033108a 0x12141e0889702ba)) (q (w 0x2b6a103c07103a6 0x26c04e82e5026a 0x291c16d829504fa 0x292c5988755048e) (w 0x365c24283c1065e 0x145447f409d844a 0x223c46f81710a42 0xd8c1b28239020e))) (q (q (w 0xca41f286fd12ba 0x81c04e887d1576 0x1c424283c1112e 0xcc65f801d0c8e) (w 0x1c60e9815d115e 0xb0c1d384c31005 0xcc65f801d0c8e 0x57445780710fbe)) (q (w 0x253403b841a80e3 0x241c04ec6510eda 0x5744578cbf00e2 0xcc422801d0c8e) (w 0x1e8200ec7af1186 0x250c31b84bf16ce 0x230c328876312ce 0x74430832300a6)))) (q (q (q (w 0x2112019c8970f5e 0x19a42f2860516e6 0x4d6674880280e3 0x241c3d788c3059e) (w 0x254410288450066 0x14c328876d131e 0x57600e8861112e 0x21140ae8ca50269)) (q (w 0x263c4a8894d040a 0x194401989070eda 0x225c00e886100a6 0x241c68f8070826b) (w 0x1a0c35c867480e3 0x230c1f183e709ae 0x7443080530f5e 0x1a7c71c839882bb))) (q (q (w 0x106c20e82f902ca 0x32940ae4165804a 0x1c4070860d02ca 0x9401981351206) (w 0x263c38e89511212 0x1da4155873f129a 0x19441b387610eda 0xc8c02987af1186)) (q (w 0xce00e8861112e 0x3542038c3e50099 0x1a1209acc43022a 0xb240ec8717004a) (w 0x10744a8897101be 0x25344c7839b0836 0xc8c3b0876d0556 0x1c5c645890282bb))))) (q (q (q (q (w 0x2af44938cbb05f2 0x57432b841b083a 0x25444a687af1186 0x21843b6898f01be) (w 0x21846f589a5003a 0x230c026415d803a 0x330c50f41658f5e 0x177413e806300ba)) (q (w 0x59443e824f070a 0x106c4a882f103da 0x37ac3b6894d131e 0x74e746876c82cb) (w 0x290c3748651108a 0x1e5c08c87551206 0x2b2c588872b0676 0xf9443e824f070a))) (q (q (w 0x5743ef816507c6 0x57600e886100a6 0x32465d85910855 0x230c2508d07118a) (w 0x240c00e88610f5e 0x1b2c351875882cb 0x2eac32b8c450192 0x32940538cbb01e2)) (q (w 0x281c3d788c302ca 0x259c3698761007e 0x25fc55d8b7f0ec6 0x253420d83e90646) (w 0x25440f781fd060a 0x1db44c78c9d1206 0x57441280530ca2 0x1a2201fc01d10c2)))) (q (q (q (w 0x7f40f7803f0356 0x2dfc20d895107d2 0x19443b6894d131e 0x5744128305140e) (w 0x1ebc46180331212 0x7444b886100a6 0x126426084968067 0x3e4079872e807f)) (q (w 0x5766718e088193 0xd320b2c38b05d5 0x31ba014c029004e 0x1c120ecc0f5022a) (w 0x22ec1eb884f157e 0x228c4448729079a 0x81e12e838b1b9a 0x1cbc53a8069144d))) (q (q (w 0x8941c582071662 0x1754599420782ca 0x203c48a88ba8587 0x235c3e18dc70792) (w 0x24448942c99112 0x22ec21385270a36 0x1a44a682871252 0x14ac37788e90efa)) (q (w 0x1ca411282c9109e 0xb261c588890586 0xb6e40780871175 0xb244518cc914ee) (w 0x222411288d70f86 0x81a164c38b157e 0x1a441e42078586 0x2cc43978595144e))))))) (q (w 0xb0c10389250592 0x24240b282250716 0xb0e1998358840f 0x93c489832f1525) (w 0xe2c3238649157e 0x593 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(3,869298094457823392),(6,14631403653),(7,9999654962),(8,309504959495711181206230114310),(10,14631403667),(11,14631403683),(12,13959954528),(14,1482836),(17,454909745544142889),(20,169329421623301),(23,487803992560157214805417148549),(25,12482936897),(28,108312969625746),(30,89070240825351),(31,1044947826982305928),(35,905319193217540233),(36,37782658429555511650361350),(37,69218936223259248525361236),(38,2435262985793991778310),(41,974901),(43,9740205143287027277828),(44,70126147015730145602445445),(53,756688309946753156),(54,567036991072847916094341660774),(55,60453080206801685374558361),(56,2435262984144724336646),(57,139104060285024),(58,13758627936),(59,62646359981947728743947533116850413574),(60,56825417187140972093513861),(67,37783285591831870389329926),(70,110513871790176),(72,532374972536448150870152126560),(73,77078355922233100755869799),(74,231455587082276),(75,995364242830393397),(78,309520676232373977981395509254),(79,11678236816),(81,9334921795542260678804),(84,202317387407369),(86,58035117770003944061804588),(93,125357748158549),(95,14765138016),(100,1144003376331301013),(107,990912328639078547),(108,14363025563),(109,53199119357137852752724021),(111,169328347652115),(115,983017481616946023962196983814),(120,1703885825068828578298268649308164),(129,102815948365981),(130,13423345728),(132,11437512780695071825939),(134,11437373172956055093273),(136,6288235307460345269194200354848786),(139,968384431072108646),(141,815244452360388652),(143,14429905043),(144,968374536876777616),(145,64987511328610068534067346),(146,64684320575458385446764693),(147,963870386419851410),(149,1148556454987833369),(154,8449433037409784758374),(155,1032479774832113866773736267782),(158,6899911046515465175184),(162,824258247879975048),(165,58337423097463289532391577),(167,2150123604822501335320604474130436),(173,986391133604241540),(174,119997251173943606440730630),(178,1031423831812808851),(179,13909408017818669506615),(180,7121285480700766822549),(181,869299193835266217),(182,547231461933678811951114969221),(183,463926290513543213),(184,13423403111),(185,42041460271131409232332802765683368072),(186,124259512238235),(189,477900472504160116484682752137),(192,66499000599488435621961876),(194,9408668240540769443993),(197,7121289990349184671901),(199,1139516821147672745),(203,65893393987040003075834002),(205,3121207),(214,7121303502796663005325),(217,55617007930405251917725829),(219,88521357631584),(220,106114550341785),(221,7416482938119330529376),(222,106113677910112),(225,88521223381088),(227,88521223315552),(228,106113677893728),(230,88520954880096),(231,106113677860960),(232,106113677795424),(233,1697912588815736877),(234,17046446105),(236,7121267470700840689811),(238,4827778054639216519737397866684518),(240,855785096552423587),(241,76472491032851287943381145),(242,76472712285676187067498628),(243,124258908168355),(244,2693463350283608498201),(248,1603340847750127651),(256,13134536697925339521029),(259,1144040211581575321),(261,56631627259949),(276,6936791021115491426437),(280,14362771575),(283,97318390276254),(288,10846928735012546469922),(289,10847144907794660253730),(290,10847144912193109418018),(292,92919941062758),(294,96218610196582),(295,100616656707686),(296,100616522457190),(297,100617059360870),(298,70126036357782601903415398),(299,139654957080733),(300,1139516820744904867),(301,819750800901554279),(313,824258248752439443),(314,6287965451343852906103033670590514),(317,11363896994513394483228),(319,1067452629099839572),(325,8080529691030267994269),(326,1387210950280912932),(331,12483649703),(334,6247705145132832023588402897420322),(338,7121285482900595450013),(339,7010605019008362455194),(341,3383611),(342,7646777938229933442436675477413894),(343,869297544769232935),(346,12819243169),(347,68727664902247),(351,13909993506110521622569),(352,71333486338787194642399372),(353,828761848245674132),(356,1144013822497071223),(357,702645108310687765),(358,202317387784239),(359,2089338273013732066594577149198342),(361,208915598516253),(365,628931574152261847675558092806),(366,58337681405931764204232855),(367,463926290916220973),(368,131403519107230),(369,1148521271623344231),(371,170159129985684600992166132798790010339334),(375,6789108968389184913504),(378,1139516820879220900),(396,7121271974851029213238),(398,93696104699460626340290579),(406,119988322832710093093519364),(416,981896881436541108),(421,3800484171886946000916),(423,60755311598652749063069798),(425,7121285480700766822554),(432,69218382699329952165290086),(435,3557179412),(436,13134644785965663854597),(444,120959232319584),(448,7933005281335363051673),(458,119860458881048),(462,77075773269958246540673171),(473,1333094629780037670),(506,10920693193859070722056),(507,37782068106719706889920518),(514,13208400238163494690863),(515,71333560125763489614766213),(522,15089873537195483340806),(524,68727396335661),(533,237698391407338813264566026246),(535,1148524020670668953),(536,19042721724462630468452358),(542,89070240825411),(545,15237830327094399754299),(546,195728371114020),(547,108312768168068),(548,109412279795844),(549,116009349562500),(550,124805442584708),(552,262473817026188621641226010630),(554,1071984266005733478),(557,11953868503918762827780),(561,69218567076679453313663109),(562,125358017413317),(563,112163609419908),(564,125358017388676),(566,900776556162089031),(567,179226167279687),(568,118210990497894),(569,14362935495),(570,14362927207),(571,17047609518),(573,1010273924621856611163716468781),(574,68311061118291729234288742),(577,14361985097),(586,8560226109437932511365),(590,163424709612943488351884935172),(591,309517956370640773950334025734),(592,1783450743219552262),(594,1824016129241743426),(595,1031427131153162388),(596,89070643593348),(598,106115691405456),(599,120407396073604),(600,933476008040436234462756675622),(602,139103590522976),(604,111233572112012157292773392),(605,124258908299445),(611,1135028616763580572),(613,99517815881786),(615,507612242114560930430376452229),(616,231453976010793),(617,1139536613565079654),(618,1783483732595408962),(619,1765436344710070278),(620,1841997538375368710),(621,114912656949392),(622,128107467563177),(623,76471457992656913854545972),(627,10201235529),(629,12396644407632368042000),(630,114912724066400),(632,114912455172192),(633,1139511872942612643),(638,119861130453138),(643,11400650838089163898900),(649,1805970391362158598),(651,118210789007510),(654,815240602794885174),(662,1044943977483362406),(671,1837526928123854914),(672,16040583271),(676,208915598630941),(683,262472305979671137239836409884),(684,139103053766752),(685,121510732996704),(687,139103053652064),(688,121509793472608),(689,139103053258848),(690,4612217498713587204125),(691,7121289988699245977733),(692,995415378107793505),(693,837725059920863261),(694,8707894637618642919526),(695,70126147047257543024222372),(696,869287647083921553),(698,513166580978933210479459937384032987299844),(699,8449478083853298114644),(700,810738653106184338),(701,14765654112),(702,427414925790639929054189556803002207272983),(703,14765260896),(704,846777347407552660),(705,58337054131051667529572405),(706,120960239009888),(709,783714856452989024),(713,15369789542),(715,15235047526),(717,729669461565677652),(720,1328622920084013102),(725,8707894634869326946406),(729,8560307172580951138406),(730,1612353545167495235),(734,131407277514854),(735,131407277252710),(736,128106528039079),(737,131404995551334),(738,1071984269831225446),(739,1071984269830963302),(740,1044959371652808806),(741,1769972933713297474),(742,1071980969417031782),(743,128108474212454),(744,128108473950310),(745,128106594902118),(747,128108407095399),(748,1387137825308483604),(749,66498041364285305107202188),(750,77075773301490041740353689),(751,124826092412250233525387314),(755,195720251220004),(756,8560307181928007909478),(758,1711436585059000412),(759,1603340297994346537),(773,138554371768539),(774,1441187618846138397),(777,9335083928427649278085),(778,31132976094332347729813510),(779,1648378493627318318),(780,140203772993638),(781,828762947891437715),(782,16040444007),(783,1806001730732261442),(793,7895936133009253769302),(795,208915598639163),(798,15532708014095745040434),(799,12214607926),(806,108210298805169410995052585),(814,139103053766741),(818,9408884436961980653670),(828,262470491963644309505084358662),(831,2028404381750012634529708617285636),(832,53171270007002193249724695823788670982),(833,14499438098204019703812),(834,14647012050793696116740),(835,824254399589310608),(836,51176616607988650182734148460234194948),(837,7707625161601091249870353375412230),(838,7708078258234492957876059268947974),(839,824258248618221716),(840,4612172462718655569965),(841,3481897),(842,7121289991998116413584),(843,3547417),(845,3252489),(846,2760969),(847,14610114065644726231046),(848,116012168396947),(850,30529029805961730265759748),(851,1657385141381111849),(852,8707894637617837539461),(853,8707732492637753811089),(854,119860458913820),(855,71945804071840637702660987189910020102),(857,208915598884965),(863,1044961022464073892),(864,3252517),(865,869294244891959449),(867,3252519),(871,3080446),(872,25234423892),(873,3547433),(874,55314997764342644034043956),(876,3481901),(877,3547437),(879,3416373),(880,3691421732),(882,55528894341140),(883,900808995714924616),(884,6789181034780523896965),(886,1657384043010400304),(887,208915598368813),(888,13208400242012121243686),(890,6247232241761881723086555094056966),(892,29015916919841163728584713),(893,6936818044362254655532),(898,531460494117494829),(900,130307430506668),(901,3252549),(902,212947450041573385342862540804),(903,3252551),(905,3514697),(906,10469212185),(908,14462540113055049785350),(909,13422460953),(910,3481969),(911,1072086601833347573243160272902),(916,1144017671593205913),(917,855785096552456355),(918,815242252061605928),(919,139648849559684),(920,1026909785281298532),(921,729668911339962396),(923,140203705983159),(924,3449189),(925,13540234422471194910724),(926,13422567508),(927,3383655),(928,9408681751889541537939),(929,963859390498111574),(932,11275083816),(935,9334908288042853114009),(938,89070240825428),(939,810737003167514676),(940,15237560108916392214578),(941,864780198695960640),(942,6715394058485618589750),(943,729666712316706840),(946,68613218786218541195608166),(947,1134996176338190460),(951,207996898847158477818741964804),(952,542281212823131344695930888340),(954,8781695138458540515430),(955,14631403604),(959,262470491963644302907209203716),(961,8043699253277296517204),(963,8154447272264659714180),(965,1396149973036736534),(967,309520675568286676732638101529),(969,30829600855720030204313616),(973,968383883329609831),(975,1026913082406707240),(976,2535593377277755988402031183675398),(977,62870636635070970534658181),(978,7933005282983690838118),(980,119997251088368065554128902),(982,118210789040281),(984,14647012061241271173124),(986,120409074065540),(987,7708107968794513469805570184945670),(988,7708107968794144530410048858595334),(990,7121271970451103596680),(992,29016544167688114276597769),(994,68723033874473),(997,94568201232428),(1003,7010586996361904955494),(1005,14611532742961547198509),(1006,76472122102460217629507717),(1009,237704134395291305010513772550),(1011,544750443698950702801200775252),(1021,517280375533227853162701372656582060457988),(1023,292182865889313420883146276888),(1024,855786745685557292),(1027,8782521062515531727418118790938648),(1029,25234210844),(1038,8782523544440903587137504789471238),(1040,113945870481970540329541638),(1041,119860459012136),(1044,123324453689205225219964973),(1046,58337681405931764137042073),(1054,8560320698774136848516),(1056,8782521062515716226389001617244184),(1057,119860459044908),(1060,68726724976695),(1068,1657384041869320233),(1069,109963243069492),(1070,9335047916674335113280),(1071,119860459110452),(1074,14764736545),(1076,7416487432919978786868),(1079,102266795630643),(1082,8449369985366539518054),(1084,562986241667588151),(1085,2028404381750012643538557139468292),(1090,1139536614571597997),(1097,68726255484964),(1098,828749752879448200),(1103,14020912673430140526628),(1107,119860459159610),(1109,121506571747412),(1110,119860459208768),(1113,3473526),(1120,1441187619047579689),(1122,119997251088368065889673222),(1124,1071984269093052518),(1125,1139514066260885532),(1126,1062975419899781222),(1130,846777897163399315),(1132,846777897163530403),(1133,14361985049),(1134,109963377287222),(1137,69217755483002701450870947),(1141,563014831117393949),(1142,14765260952),(1144,69217792390001097794855014),(1145,1139510223138218132),(1146,563009333827657764),(1148,138553096503420),(1150,9408681751338846199955),(1152,17114292368),(1154,7933045808234182680708),(1157,139102919295072),(1159,1703885825068828578299368362262532),(1162,4611983291740613484550),(1165,106114550341728),(1166,208915598581837),(1169,9408857408767146664038),(1171,175926223028269),(1172,1441187618846335021),(1173,846779546565206189),(1174,175926223028265),(1175,14362935393),(1176,1612345298024587311),(1177,106115691372688),(1178,11274616857),(1179,842273747243344016),(1180,995415928602173542),(1183,3121270),(1184,68727664984172),(1185,208915598770235),(1186,3449141),(1187,139104060186805),(1188,15973466196),(1189,864796144299327633),(1190,3547457),(1191,169328482099220),(1192,169328750534692),(1193,139103523274797),(1194,208915598680141),(1195,119990499737670222782545926),(1196,2629687),(1197,1026915284316102803),(1198,3383607),(1199,1387164214258737197),(1200,124259512311955),(1202,3088695),(1203,3416445),(1204,1441187618577834029),(1207,837738258087379028),(1208,169328750534676),(1209,563000534916046868),(1210,1387164214258737193),(1212,124259243802771),(1214,1603450798913003565),(1215,1387137825644060713),(1216,1711489362825265260),(1217,108210298332287598609088534),(1218,6899897532967468376212),(1220,117661166641224),(1222,17114341559),(1223,3547445),(1224,9334921797192467718304),(1225,108203214782563297027088425),(1226,3449143),(1228,1441187617638162457),(1229,1071982616738316390),(1230,3449209),(1231,855784546662293651),(1232,1715940184887263277),(1234,2089023),(1235,125908175700131),(1237,3539062),(1238,833265447134036008),(1239,17047404629),(1240,7932955736791659724959),(1241,139102986444981),(1242,8412440461270913384512),(1243,837758600931737658),(1244,64875548483616),(1246,1139536614571606189),(1248,69218419556783805007446152),(1250,3407990),(1251,7121258459103539544200),(1252,869298094323474579),(1253,846777897163366547),(1255,1711436585125978141),(1256,139104060186797),(1257,139103590424749),(1259,17114341563),(1260,1031427681110368419),(1262,3416421),(1263,4612181469918313087024),(1264,106114751733918),(1266,13134568225872584286281),(1267,828762948092846230),(1268,6789226075724264423568),(1270,1441187617906696224),(1271,869295345141883030),(1272,1396149973036736550),(1273,3726683693040166936612),(1274,175928370536465),(1275,8560194562796574277764),(1276,3080295),(1277,531481387657101348),(1278,1387138925356941332),(1279,4612235516962333802564),(1281,1711436583582261277),(1282,842270998262923327),(1283,64875548508192),(1284,968389382095683686),(1285,88521357598816),(1286,8449626709787021705349),(1287,70124449807177977076711526),(1288,1139538264443166822),(1290,1031432078418583654),(1292,1139536611417333862),(1293,9335083936124767674470),(1294,846776247359135892),(1295,9408663734191557648528),(1296,30240126828564),(1297,1062977070777794662),(1298,2531446),(1300,140200686117008),(1301,1139536063003795501),(1303,7084364964907732607040),(1304,140200551866512),(1305,9408708773487171707040),(1306,139102986444957),(1309,1657385139233234953),(1310,7121298999747529793705),(1311,1139536614504374429),(1314,14362542165),(1315,8449410519962276364451),(1316,140200551833744),(1317,1031424932129874068),(1319,968375087236694163),(1320,11585104753182225391642),(1322,139102986403949),(1323,106114751766686),(1325,855787295844180131),(1326,463042169349179571497212215443),(1327,17047437516),(1330,56826413320329801267052684),(1331,1603340847884836900),(1333,109961632456732),(1334,175932665503806),(1335,7121267469050499432550),(1336,14698602694),(1337,35738087776301),(1338,9335097462318087569571),(1340,869299193029795985),(1341,5132033995760096718173271728816274),(1343,55531981414441),(1344,10920936392637465042980),(1345,14021128846213328445476),(1347,1396215947962236935),(1348,4612172442925231693872),(1349,125908175700070),(1350,562985691509088301),(1351,11437445230550093021225),(1352,1031442525658071142),(1353,7932928714643804045465),(1354,1387141124380270633),(1355,15385147566807594008612),(1356,8560320698774203957381),(1357,119859250946199),(1358,71334187369106840803901597),(1360,1144040213863538790),(1361,1062975417483559014),(1362,139104060137645),(1363,455617249233495442757501714565),(1364,207261901692964),(1366,7932955736791659724953),(1367,869299193969549478),(1368,175926222856224),(1369,531460494318739497),(1370,139104060137653),(1371,968374537212338308),(1372,11363649243207575085076),(1373,1441187618846335024),(1376,83566440718357),(1377,139102986395829),(1378,8449455562006669402260),(1380,59380540940324),(1381,7010587004609315938406),(1382,7464194158209324258287834796113936),(1383,3080247),(1384,13208400242012121243718),(1386,97867407704196),(1387,563009333223882800),(1388,563017030879019056),(1390,169328482099236),(1391,25235013814),(1392,119860459126838),(1393,118210788843673),(1394,7121271974300132548756),(1395,1657385140911210513),(1396,1387141124380139545),(1397,11437512780696078565398),(1398,95668317429913),(1399,10920927384338698674184),(1400,842272647731773588),(1401,1396220899052937269),(1404,9334921800491069710505),(1405,9335119972063175688236),(1406,8560226109437798326425),(1408,70125113998057619821215897),(1409,1711436585126076501),(1410,118488307621320649752313872),(1412,842268249416818790),(1414,17114292407),(1415,2398315447853504561184),(1416,7010586999660439847014),(1417,17113669695),(1418,208915598639149),(1419,7932928714642595979400),(1420,62870636635070971071570060),(1422,68727396466780),(1424,1657464863356223536),(1425,17114341520),(1426,139648782508177),(1427,108314177724548),(1428,6789217068525211033733),(1429,30240126902313),(1430,7121289990347640987785),(1431,1387138925357015081),(1432,1031424932129742981),(1433,17047289941),(1434,11437733509858740068402),(1435,55617340025843423485517960),(1436,14429659283),(1437,7416419872882147139732),(1438,109963645722682),(1439,3691421716),(1440,68727396409436),(1441,118210990096486),(1444,869298093987987519),(1445,109964048375872),(1446,14631403698),(1447,17046896725),(1449,14362787959),(1451,8154447273364238590130),(1452,8560230603689764896913),(1453,11437445230550093045801),(1455,140203706032315),(1456,106115422715932),(1457,109962706198572),(1460,855787295844049043),(1461,105563317510208),(1462,8412471985915394564120),(1463,46732935602205),(1466,7896021704150952878166),(1470,3023157),(1471,1441187618846269481),(1472,6936804533563640979589),(1473,139654956810397),(1474,1441187618846138393),(1475,1333162799232499748),(1477,1139514621720625180),(1479,58035376132517817715196052),(1480,869298094457921684),(1481,1139514621720789020),(1483,1333091880732508165),(1485,1441205211435089949),(1487,105564659392553),(1488,100067638698036),(1489,846779546632364180),(1491,9408708772937415811174),(1493,732949363068065809792615391240),(1494,1333091880732483592),(1495,8449514104402369257605),(1496,16912679036),(1497,886463599936526395144426553382),(1499,124259512541362),(1500,35738289102896),(1501,1062975419631042662),(1502,99517815881782),(1503,1711436586065502285),(1505,7896021708000048857174),(1506,202322018680940),(1507,1441187617638129681),(1510,1071984266945257574),(1511,108210298332287599078989865),(1513,96725650673923516201844767),(1514,1333126515751460900),(1517,124259512262803),(1518,8449514110450958409861),(1519,968384433085374566),(1520,1878069770264682516),(1522,70126036357782601903390822),(1524,169882935853115),(1525,1044961021390069893),(1526,563017030543646756),(1527,233653469315120),(1528,10920936392637465042952),(1529,7121294495048188510236),(1531,463926290647719977),(1534,61146678544042320883858389470298701830),(1536,11544125607),(1537,15238159087663946547222),(1539,202864257908784),(1540,1441205211435032607),(1541,1135009372893569078),(1542,8449478083853298245780),(1543,1031433177661751398),(1545,9335083931726721204393),(1546,69218936178212807294337126),(1549,1603411772693061730),(1553,16980222140),(1555,8117436689976502100125),(1556,1657385142790397997),(1557,9335047908977753456668),(1558,139654957080672),(1559,8412553066102185599013),(1560,125359158239364),(1562,7121267468501817540761),(1563,869295345544495252),(1564,855784545454309478),(1566,855786745887121574),(1567,881476179530293621576759550050),(1568,7010591510957521100953),(1570,25502392427),(1571,7121204404911619604625),(1572,10920927384338698674214),(1574,7416460412975978848358),(1575,114861087508179586625798212),(1576,13135468948546837192740),(1578,119997251088368065554096134),(1579,1603349094557589572),(1581,1441205211434917905),(1582,1603350193599184932),(1584,64986551989824697889136788),(1585,10920936398135492943908),(1586,6789194545579271716903),(1587,208915598680155),(1588,1711436585126076507),(1589,208915598762085),(1590,175934678769712),(1593,8449545644995675234437),(1594,55617340003333672759754888),(1595,55616971036922052972101768),(1596,14020552419000424833116),(1597,1441205211434917913),(1598,208915598762029),(1599,125358956970084),(1600,968384433085423718),(1601,8781668110260619231334),(1602,7121267468501817434214),(1603,574467049787519346391219757221),(1604,13134568224770857803817),(1605,119989614136321549866778630),(1606,851279843697311788),(1608,3448950),(1609,7010605019008093888666),(1610,12482846778),(1611,14429872278),(1613,6752269527286323290248),(1614,1387164214527172649),(1615,1067479020399337635),(1616,1139541012483776675),(1617,119861130395734),(1618,175926222757905),(1619,8560118005452542083217),(1620,6789226075723727552660),(1621,828750302635278469),(1622,828762947690086502),(1624,139103590260893),(1627,106115154280476),(1628,824257699868868660),(1631,105564659679281),(1632,963875884916981809),(1634,208915598860396),(1635,162738995732487),(1637,529895163116881708804236935254),(1638,3121205),(1639,70126146975193350909665413),(1640,9335119975916029411356),(1641,982944340424173133789904551940),(1642,6752323580378127450214),(1643,7121298996998347890838),(1644,70124486732196270763475077),(1645,8560118007651766509701),(1646,70124486763724767159984230),(1647,9408668240540568248489),(1648,57732997049617274966818949),(1649,169330495365139),(1651,139104060088493),(1653,828762948696850591),(1654,70126146975196649444515973),(1655,1135037411917013169),(1656,1144053408404865052),(1657,14430027955),(1658,1139540461855670429),(1660,13577938670708035428397),(1661,1031433178601300070),(1662,1657385143259897873),(1663,2398342472200383283220),(1664,824258248953725061),(1665,815249400431583365),(1666,76774906955189633609343124),(1667,119988322805682997972582406),(1669,8080529691580627828893),(1670,56826413392396192471875724),(1671,8449455562006669238405),(1672,208915598860389),(1673,8449455562006669320340),(1674,9335038892430503157900),(1676,2080793),(1677,119860459274312),(1679,139103052660764),(1681,11437373172956055117849),(1683,7932928714643803938964),(1684,1148520721598955670),(1685,140200283398255),(1686,14362001433),(1687,207262304419881),(1688,824258248953856148),(1689,237708969987889299084955287558),(1690,1638425),(1691,8449437541010284519526),(1692,8449514118148009566361),(1693,1396170314471628838),(1694,563017031013466160),(1696,1139513522411446436),(1697,77075810226508333615022182),(1698,995401079154278453),(1699,7010587006259187490918),(1700,1139514622123343916),(1702,175926222970927),(1703,70124745022639900491784337),(1705,8707894651363544899717),(1706,35738087776304),(1707,1031432078150107238),(1709,2080865),(1710,2080841),(1711,68726255165485),(1712,2080968),(1714,1245281),(1715,1031423831544315944),(1716,11806208975237772714001),(1717,109961364021272),(1718,139103590375597),(1719,124258908332213),(1720,1031427131354554541),(1722,1139513522411446420),(1724,792358096674418448363793227804),(1725,1387155418165714973),(1726,93696104951668803683893295),(1727,6004246896784072951436411433779209),(1728,13208364209366676987945),(1729,60755754297986471634763909),(1730,463904850171043881),(1731,14647102120587623063570),(1732,983017480915911197966488092676),(1733,6715430087282637553718),(1735,11363649259700249575429),(1736,6936800029964013740180),(1737,7379521872335181889608),(1738,1148520721666203814),(1739,828761848245592211),(1743,1139531665762648237),(1745,507616170865179719199959908485),(1746,3448887),(1748,76775239001092608731848850),(1749,3375222),(1750,2547830),(1753,61662227409873643769143380),(1754,1139536613564973213),(1755,7464639820250982215698996388921368),(1756,6678482553739794333720),(1757,1139511323186798761),(1758,1139514622123278364),(1760,54709981492775205646696476),(1761,6973684503757633945628),(1762,208915598630997),(1763,815246651652546713),(1764,70125003304086777667854438),(1765,9297974257601974780028),(1767,61146719108861528187199237364801273862),(1768,8338914713001755295914),(1771,486445391383273517),(1772,10920801280799883444249),(1773,195720318328899),(1774,9335119980317432447020),(1775,130307430383661),(1776,1387155418165714969),(1777,70126147164367627083948196),(1778,1031440325292630162),(1780,8449478083853700997289),(1781,3080245),(1783,574473397570418529681878171812),(1784,584366036150313937223810293917),(1785,1441256888481456169),(1790,851283137400242204),(1791,6973684503756694421532),(1792,118779396986073865080848388),(1793,968378385771700377),(1795,1387155418031431685),(1797,60755311598653848641806438),(1801,1148521271623303343),(1803,9298154421375527026716),(1804,1333121018059104294),(1805,1891572323413663789),(1806,139103590326445),(1809,559605119375428575655932231843),(1810,9408681751889541742758),(1813,7084410014100092207265),(1817,4612140932571649671200),(1819,1144013822027341973),(1824,8412580083309285474341),(1825,1878069770868596777),(1826,1711436584656003117),(1827,68727664902199),(1828,55617339989819574940057736),(1830,89464606319615910372253732),(1831,1067479020399337619),(1832,68726255165476),(1833,76472601686289733853143180),(1834,1441205211434975261),(1835,1387164214527172653),(1837,61146678561387988617476065163821121542),(1840,9334921798840795529369),(1843,7084401007450525270044),(1844,7010609527555859062931),(1845,1333088032240312328),(1848,68726255165481),(1849,3959857172),(1850,8043627195683594150051),(1852,9408807857626910466201),(1853,1396220891536728086),(1857,1657393387718156329),(1858,11437841578103627202582),(1864,9334921792793481552025),(1866,139102986444987),(1869,1441205211434917917),(1871,869298094726373546),(1873,1148520721599021159),(1875,531480285326778413),(1876,207264720265261),(1877,7464194158208844534847280215425030),(1879,68727664984165),(1881,68727396466747),(1882,64875548622880),(1883,7121271975400449507472),(1884,9334921798841265365145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a2172c3cd0e51 0xbae58b811d164a 0x24fa177c0fb05dd 0x203c2a986670592) (w 0x23a4034852705de 0x17cc484838b1aba 0x281a103c2071242 0xb240a482f9833a)) (q (w 0x23a4180838b00d2 0x1ca41eb884f1aba 0x81c49282e51176 0xbac6aa88888593) (w 0x213c18082c906a2 0x1ca445d88a307ae 0x81c49282e503c6 0x149c177851b1226))) (q (q (w 0x357447480691212 0x188461f41e38716 0x156452f420789c2 0xf344d98c230593) (w 0x78e0f18b4e85cb 0xbbe46b87c31041 0x1faa0f1c1e31211 0x259c34643519a32)) (q (w 0xe9e3b68763131e 0x38425e84510edd 0xd9c2ce8667139e 0x194c32a89dd12ce) (w 0x25043b186390c6a 0x1612228c0530ca2 0x14473544858386 0x12660298aea80a3)))) (q (q (q (w 0x272c5c088d90e5d 0x2045b4872e8957 0x1cba25bc103058e 0x5b6081815502da) (w 0xedc1528df1086d 0x55c0b68a5e854b 0x348c288891282db 0x1fac4fe86dd12ba)) (q (w 0x1cbc07980d3019a 0x37471b803510da 0xfcc03e888902f2 0x7b415283e3095a) (w 0x5b41a98103076e 0x12fe2948560854b 0x12fc52f85290ab5 0xaa40bc80c90fd6))) (q (q (w 0x1aac25684b7075e 0x242408183b7054a 0x1faa152c16d06a6 0x242408180c90a52) (w 0xa942668a5f0ab6 0x1dc40d681788553 0x133452f853b0552 0xedc0b68353054a)) (q (w 0x6b60ea87ea82db 0x5b468281c10392 0x1314061809e83ab 0x133c01582c7051e) (w 0x5540a9872f006a 0xae081808502fe 0x1f404087b50d29 0xac52f81570bb6))))) (q (q (q (q (w 0x5b461381d502d2 0x115c3bf402b876e 0x18d42ce8201010b 0x5a62f681f10cbe) (w 0x38dc397822f15c9 0x25e20b6c9d911aa 0x114c48441d5866a 0x214418c87f2854b)) (q (w 0xc0e1818bf08553 0x283218cc5930b51 0xe1c3e44227844e 0x39a21a9c9ad0fa6) (w 0xc3c0dc40d181a2 0xebe5f9888a861f 0xebe1d783b51ccd 0x28a229c3891059))) (q (q (w 0x9643998dc101fa 0xe241e689cb0fda 0x12b6342869e8147 0x126225bc193013d) (w 0x17a45a18239020e 0x165c12485e8897f 0x10340df8a5c8983 0x3cc5b48a310816)) (q (w 0x17cc22844c38786 0x133e34f86ae88a3 0xbce17f82f30941 0x6217fc4f10b09) (w 0x38aa272c1cd09e2 0x19dc5248a3105da 0x145605f857f0ce6 0x1f6a1eec29907b9)))) (q (q (q (w 0x263c0aec96702ba 0x1612294c76d0ec6 0x7dc228458d8a86 0x1db44c7868d0412) (w 0x27a228c0530ca2 0x5ea2c8c1cd1416 0x16561c2827d0296 0xe1421c892f039d)) (q (w 0x2c4408e8c85189a 0x1b9c29087428b4b 0x212a2edc149006a 0x17a648f889d0dde) (w 0x11da2f8c9330b49 0x93c64185a507fe 0x169632085f10136 0x47409f80351209))) (q (q (w 0x72c1c286430b4a 0x11dc64145a58be2 0xe140a44601889a 0x26c30080350396) (w 0xffc1ba81150be2 0xe142d28a931596 0x11dc0ee41cb849e 0xffc0e582110b2e)) (q (w 0xe142d28acb1526 0x17c404d8135049e 0x2a4c1ff86008397 0x351c0ec82130446) (w 0x17c404d81cb065e 0x29ba0e5c24f070a 0x72c031827919ba 0x32142ca8c85070a)))))) (q (q (q (q (q (w 0x52c21c41cb849e 0x7660318933070a 0x7660ec82711869 0xe1421c8c9b13c1) (w 0x52e187814a83bb 0x4641b78a79013d 0x27842138c4084e3 0x52c00383850b2a)) (q (w 0x9e4125827084f3 0x9e6034814684e3 0xe140a58271028d 0x24cc1bb414b83b2) (w 0x52c1c2826b00c6 0x9ae4f787bc83b3 0x2422138c1cf0291 0xc8c1a54375931a))) (q (q (w 0x9ae1c2826a8697 0x1ef21fec3fd1881 0x10e2213c3850496 0x9a40dc842706de) (w 0x9a60a583850496 0x243442380ed0695 0xd2e4318899100a 0x1b9c24984f11d6d)) (q (w 0xdd401c87430a32 0x11d413483fd13c2 0xd413581150396 0x52c1c281cf0292) (w 0x24cc0bb82fe806b 0x73c0a481dd000e 0xd41098579070a 0x73c0a4826b022a)))) (q (q (q (w 0x8542eb83850296 0xa140a581cb006a 0x9a41c283fd13c2 0x145a003c3750a4e) (w 0xe0408e8a9302e2 0x72c1c28269000e 0x76409c817a800f 0x52c0038277070a)) (q (w 0xd602e8cd8800f 0x4e612382130505 0x52e6c9851b11bd 0x31d20bbc339143d) (w 0x3f4680417b8616 0xf8c536813e8397 0x45419d838506e6 0x3744b88c9483b3))) (q (q (w 0x1db44a6898f03b2 0x18c1c287410ca2 0x764592814683b3 0x191c0318115070a) (w 0x35740a541d98296 0x76619d81d9143e 0x281c04f817b1981 0xe140a4819d039a)) (q (w 0x5dc3a141dd800e 0x7740bbc05d00c6 0x9ae39f8daa84d3 0x389411c8d2b0b6e) (w 0xc7c31d83231132 0x9a213bc647070a 0x14c40bb8385112a 0x1db44c7834503da))))) (q (q (q (q (w 0x191c1b380dd0ca2 0x1eb413b81d90296 0x2bb40a4426982e2 0x1c13488b084ef) (w 0x72c43182ff9226 0x2f740608c7286eb 0x1cac23a874306ea 0x102447e8a1f1596)) (q (w 0xdd64898385066e 0x218c23982ff19f5 0xe1455341cb8396 0xe06319839c85ff) (w 0x5941cec1d910c5 0x1c45881cb0e86 0xa520e5c47319f6 0x337c6758a4718ee))) (q (q (w 0xce4123821502ee 0x244c1c281cb0026 0x11d469c41cb86ea 0x72c1bac069026a) (w 0x109e23a84968397 0x2d6424d447780d2 0x1a41c28477049e 0x337410f831a88ef)) (q (w 0xe1412786651c16 0x109c50f8641000e 0x287c19d83390e86 0x109e489806908ee) (w 0xc7c0e5816f1219 0x37220b7c32f10c6 0x22c41c28a4904d2 0x109c2398913000e)))) (q (q (q (w 0x16ca134c32f10c6 0x9a466d884702de 0x190419d83390e86 0x5be2138473070a) (w 0x14b430d8d4f0bb5 0xe141278acb141e 0x244c50f806308e6 0x3f4372886284d3)) (q (w 0x7340a4447781ba 0x126e23b8531092f 0x145e43182df1131 0xe1412381391c4a) (w 0x287c03181cb121a 0x3d443145199226 0x73408a81d9027e 0xe1424d85310e86))) (q (q (w 0x18c47080071162 0x244c50f890d108e 0x9a40e588470a32 0x1d0c10e839c83b3) (w 0x39241898cdb050e 0x264031826903b2 0xe14213816f143e 0x5be48980071162)) (q (w 0x23fa134c3811225 0x22540ee43818a4e 0xd9c1a280dd03da 0x124c2788a1f063e) (w 0x1a426e8913070a 0x1db44c7816f0bae 0x191c00388b10ca2 0xd620eec3810396))))))) (q (q (q (q (q (q (w 0x2dd41978385043a 0x77443181851c92 0x244c1c285d700d2 0x1d0a0eec16f0396) (w 0x287c67586e91c92 0x244c1c2861b02ee 0x27c08c8b10873b 0x248c3a186e91492)) (q (w 0x186c1ce86410672 0x244c1c281dd049e 0x395c5be8c2883bb 0x320c43188990c22) (w 0x93c320832f066e 0x18446038c28884f 0x3a9a24dc3e31906 0x126c3b288630462))) (q (q (w 0x109c5658e251132 0x244c1c2824f0c36 0x211c45881cb121a 0x8c600381dd1982) (w 0x2f0c13e80c10925 0x389444c82df10c6 0x211c26e890d143e 0x8c42eb806903ba)) (q (w 0x244c30d816f0396 0xcdc28b40c1870a 0x11dc01d4517865e 0x5142498743016a) (w 0x91c1368dd710c6 0x1a428b8a1f0182 0x211c2fa82310bae 0x5bc26e891303ba)))) (q (q (q (w 0x147205ac1cb121a 0x218c1978d971652 0x3061af81ed040a 0x14c16781a7140d) (w 0x36ec43182cf0612 0x1c45888c70f66 0x27fa0b7c1cb121a 0x7762c485f30cae)) (q (w 0x22640ee816f1221 0x2d422781cb121a 0x34ac378416f849e 0x17cc2ce87350e7e) (w 0xf14431891100a6 0x113c0b782e3077a 0x93c2c48239016a 0x72c48688471226))) (q (q (w 0x5bc13b880482df 0x2d401b838502f6 0x5be423891302ee 0x1ba411b8a491881) (w 0xe4223816f04fa 0x2d4489838502ee 0x1fc160416f908e 0x24234407f8992)) (q (w 0x8744f988628463 0x1624118807f03da 0x287c44c824f0626 0x5bc19d87410c36) (w 0x24344898385108e 0x1fe05a844f0396 0x1fc14c81450469 0xcec50f80630012))))) (q (q (q (q (w 0xd2a004c1cb1226 0x9a400488ff1b2e 0x72c48983850e82 0x26127807f0532) (w 0x243468182df10c5 0x218c02989fa828b 0xe1448880c11aea 0x1fc22781cb121a)) (q (w 0x242238037049e 0x1c3c5d940c1816a 0x226406087db198a 0x1ce439f8779028a) (w 0x23fc2fa859d0e6a 0x1fc22788c708f2 0x243412785890472 0x2d400484470396))) (q (q (w 0x242eb81d88013 0x93c03f82990396 0x30610289f28013 0xcbc19b88631132) (w 0x243412785890012 0x1fc05a844f0396 0xad428b83708013 0x1fc0e5890d0292)) (q (w 0xdc0bb803904fa 0x244c004861b088e 0x218a01bc0b5070a 0x126c2c387650182) (w 0x109c71283711132 0xe413e82f1006e 0x1fc004861b02ee 0x244c00388b1070a)))) (q (q (q (w 0x2d422781cb121a 0x165c180849a8013 0x72c48680071162 0xe7442383850e56) (w 0xde0048339048e 0x175c099849102e5 0x218c09c82131a62 0x113c0ee82df1222)) (q (w 0x11d41ce884713ce 0x5dc19c8e251132 0x2d400482470026 0x243401b83851226) (w 0x13e428840098396 0x73201bc009023a 0x64c125809f0a4e 0x2ab203fc38519c2))) (q (q (w 0x47403f80b5992e 0x17458b8007115e 0x279c01b875b070a 0x1c0048385023a) (w 0x4741c280b4806f 0xdb44f4407f8012 0xe146558ce1039a 0x2d6004807f023a)) (q (w 0x18c060c1cd028d 0x27a413c879a8267 0x2adc549824f0266 0x2408e8385016a) (w 0x2a4c3cd824e816b 0x51c6558069156e 0x4ce004811d070a 0xe141b68ce1156d)))))) (q (q (q (q (q (w 0x4e603f8009023a 0xf8c01b86471d69 0x93c099807f033a 0x241c281391526) (w 0xe6431c839e8013 0x1fe28f8008806f 0x52a099c51b0011 0x248c34341398a42)) (q (w 0x287c524864106ee 0x93c0048509070a 0x1a40048139028b 0x27a4037413980c6) (w 0xdfc08c832f0132 0x1eb4247801880df 0x2424293851b1226 0xcbc4f4806f028e))) (q (q (w 0xdfc0c281190132 0xdfc1978ca880df 0xbac17480468233 0xdfc1978e031526) (w 0x27c02380c08297 0x26ba060c36f05d2 0x1bc29588e90296 0x5be2c984ba8297)) (q (w 0x5ce1bf832f1a4d 0x20320a5c14b1211 0x15642c241779716 0x72e30180148327) (w 0x15fa0e6c1150231 0x165c71141d98a86 0x15642af8842840b 0x126211ac6690463)))) (q (q (q (w 0x1bc0604269847a 0x20fc136caad1526 0x146c29588470012 0x149c19787cb06fe) (w 0x174c26042779066 0x9de13b8844856b 0x204442281330f95 0x4f443a8ca68583)) (q (w 0xe142e8824f0c36 0x15c29887c0827b 0x341c09680e10d36 0x254473984a103fa) (w 0x24b40c4898f16fe 0x1db44a68ab1014e 0x9dc16080530ca2 0x4b63c6883b1072))) (q (q (w 0x1c7416c84870c55 0x1e3409684310ed2 0x2ac4053818906be 0x1db45cf894d125a) (w 0xb0441c80530ca2 0x338c42242df84ee 0x15c34c868305d3 0x2e5c4c7883b05be)) (q (w 0x1b4c16a826103de 0xd7c3c6812d0862 0x24b455880a70312 0x19445cf876d129a) (w 0x9dc41c80530582 0x1543418b0485bf 0x7bc16f80df18f6 0xb5416c8261172e))))) (q (q (q (q (w 0x20ec3c6812d0862 0x1b4c4c78b9f06be 0x24b40c487690e3a 0x1db44a68ab1014e) (w 0x9dc41c80530ca2 0x158c33440558582 0x21341fb83f0825b 0x338c341812d0dee)) (q (w 0x18b43f785e5108a 0x1e340d780af034e 0x1da438e898f1076 0x25344968ab10312) (w 0x4b602986510eda 0x4b425082e91a0d 0x263c1af883b0f1a 0xb545d68ab10312))) (q (q (w 0x7f44a6892d04ca 0x1b4c5cf805504ce 0x20e402986510eda 0x1a2202ac2770582) (w 0x263402a412d978e 0x231462284d480ab 0x213a13bc2d30a92 0x64404f405580aa)) (q (w 0xb0616e84328323 0x264a08dc11b1545 0x2cd414142dd8c96 0xa0e2ea806904f2) (w 0x98a16fc32b0639 0x135200fc01f004a 0x1d8a174c6530caa 0x1d62175c651026e)))) (q (q (q (w 0x14ac42243098a02 0xcee6f2835a863b 0x8f44fc89650931 0xf94432841c8697) (w 0x8c61188055106a 0x8c41b6c5271089 0x8c443c884c8463 0x8c641d8055106a)) (q (w 0x192c4a085f70f41 0xdbe32b83e50652 0x15441a89590461 0x15456788348463) (w 0x35341f686f48733 0x263c4a6871f194a 0x35246bd8dbc873b 0xfc66bf8264873f))) (q (q (w 0x24c411f83eb1a75 0x2f1211fc73f12ba 0xdb411a44278c22 0x11a64858ddc846b) (w 0x1db44c7839f1845 0x8c441b88450732 0x1c244218055106a 0x263c1cf823508d2)) (q (w 0x20dc42283990eda 0x8d602a88350462 0x8d21ccc3eb1af9 0x177a11ac8450a4e) (w 0x1394518439f8bc2 0x1e3404387ee88d3 0x15441a864b1076 0x210a02ac235109a)))))))) (q (q (q (q (q (q (q (w 0x13c42c2855b0ac2 0x20dc518836d038e 0xc7441f80550462 0x277462b40558cee) (w 0x19442f987631282 0x15602a884e8463 0x8d633b808d1451 0x15441c88450a4e)) (q (w 0x156427884516c6 0x398218ec24d1601 0x2c017430f861e 0xbe21384368017) (w 0x162a1b6c7b50c89 0x156442e41b7836e 0x90616a824088eb 0x6be0d181af09ad))) (q (q (w 0x11de1db83d11141 0xc4457c842f0875 0x28c3f88e5700aa 0x1f1a051c25d071a) (w 0x263c40780a30e2a 0x2782051c80b0eda 0x10be21a843b0806 0x152051c0a31011)) (q (w 0x2e4c1e887f11cae 0x202c3b6898f0146 0x202a051c809082e 0x20243598779133a) (w 0x28e051880d0cae 0x10d2243c3d100a9 0x123e1e68389039e 0x10bc0dc84011479)))) (q (q (q (w 0x19540b4442f871a 0x1c3c25041698cbe 0x11a623486768937 0xdc2260c40b0755) (w 0x8fc37e44dd9492 0x2a9402a45019a9a 0x145e2f285f50a23 0x217a28cc4e10b09)) (q (w 0xedc02a451d8ab2 0x15e629787cc876f 0x1b61b0824f00d9 0x1521b0c99100a9) (w 0x28c433e45879aa6 0x165629788608b17 0x33f22d2c761159d 0xfb433e86790c22))) (q (q (w 0x31f448e8dc507c6 0x1c744b4841b0846 0x1d8c3b4894d12ce 0x16ce18085f90eda) (w 0x2ff22edcd8705e5 0xc0441084230dda 0x25a43b4871d0bf2 0x1da2efc76d129a)) (q (w 0x27203bc8c105f6 0x1e4443683010b66 0x2154567864b10ae 0x17860e784388b67) (w 0x158e47c85630d59 0x158e2b1855f1c2d 0x1522f8c9a11629 0x34b43f042218442))))) (q (q (q (q (w 0x195423d86808c03 0x165c226447b9052 0x11ee63e847a889b 0x2542310c52f0fc9) (w 0x54224463397d2 0x152320c017001a 0x15b402a42198432 0x193e51f80548adb)) (q (w 0x31fa340c55b0ac5 0x191c56846898ab2 0x27c416880368d1b 0xde1f7895d0556) (w 0x1521f7c9bd00a9 0x12543af44f389e6 0x13745ac8a4f194e 0xdf412782b50ba6))) (q (q (w 0x124a24ac471065e 0x1f8423884ef08be 0x16e02d86470c92 0x292402d8a710729) (w 0x19243f084710cee 0x386a02dc6470fd6 0x35940dd445f89a2 0xe5226ec4711492)) (q (w 0x30e409084ef176e 0x1f34197849309ba 0x9442e6861900a6 0x191c32487e108e2) (w 0x30c433841218fd6 0x16743f485e507ae 0x124e3f2844f13be 0x34443f48bb71ca5)))) (q (q (q (w 0x48403580b10172 0x18c44ee89670926 0x117c02a832f060a 0x184429685cf0fca) (w 0x11c4128844d0b9a 0x2f7c3af8ba70fa6 0x19243f084950f92 0x191c02987cd0fd6)) (q (w 0xf5c0f2867080d7 0x17942f987e911e6 0x1ac3a840b18ebe 0x117c02a80b10c4e) (w 0x173c30883050fca 0x14b412885cd0fa6 0x2f7c3af844d174e 0x1f8424a87c908e2))) (q (q (w 0x14c3e687eb0c92 0x173c54c406b8c8e 0x16c03540b1845e 0x15202dc7df1ad6) (w 0x157c1ca406b8456 0x174c65341218ab2 0x65469441e5849e 0x10241378237054e)) (q (w 0xbb425b4195866e 0x19dc339857f017e 0x3594090c7eb0242 0x9be29387de8457) (w 0x2bba153c5f510b1 0x1a6402b84d707ea 0xfd64e9805480af 0x1521ebc3d700a9)))))) (q (q (q (q (q (w 0x9ac6c0444d85fa 0x19343f0426b8c96 0x1cfc4c185bb0a16 0x192c328876112ba) (w 0xccc6894493847a 0x13ac26c8726892b 0x7c16f80f0896f 0x3c64b38276803f)) (q (w 0x9de3b68763131e 0xb7e6ec8b970e19 0x16920afc15b02bd 0x1cfc32644d78e7e) (w 0x42c17b849a89bb 0x163c02282df08de 0x16d416e85bb1306 0x192c4ae873f0212))) (q (q (w 0x1db4369823d00a2 0x124c29a8acf0ec2 0x2e1a028c4930a46 0xf2c361845303da) (w 0x181422686268213 0x192c6d6410b8bca 0x113634d84a085bf 0x114e16f84d7179d)) (q (w 0x1cfc326851f0701 0x21821c0c2df0b4a 0x11341f84493803a 0x18ac13280ab08fe) (w 0x2ae02283eb060a 0x22c4226c51b115d 0x260c0c680ab0937 0x1d8439f85bb05be)))) (q (q (q (w 0x1db436987690e3a 0x4a4229864b0ca2 0x15da055c23d00a2 0x178226bc8610792) (w 0x135e26b88670712 0x1440878d070a36 0x16d41f1826b0702 0x15417882630156)) (q (w 0x63418384a105fa 0xbdc22982df1306 0x1143b686d304ca 0x19443b0873f0b76) (w 0x83a055c64b047a 0x44400080c7129e 0x128435886c10156 0xbf4183851305ee))) (q (q (w 0x263c135826304ca 0x11416e858f0c76 0x16ec16f8983031a 0x1db436987610e7e) (w 0x4a4229864b0ca2 0x28ea000c051047a 0x1a741f840ab860e 0x18ac2fb847f09d6)) (q (w 0x11ba088c0ab0c4e 0xbdc26c87110a16 0xe043b686d30222 0x16ec02280510252) (w 0x6343b4871d0156 0x19443b0873f1306 0x114c16f823d0c96 0x1cfc2dd80010902))))) (q (q (q (q (w 0x8f432586510ec2 0x22c457d89d08003 0x114a088c0551222 0xe040e782f11692) (w 0x2aa4567420f80a2 0xf441e4847710d6 0xbf402a8001041e 0xbf412f8111089a)) (q (w 0x83e1358001060a 0x97e32586931165 0x11fc1f8869d0971 0x1c742dd80ab0c56) (w 0x2b3c3b087690e7e 0x4a411e864b041e 0x2ae12f838100a2 0x341c28d84d7115d))) (q (q (w 0x1140c6810f0942 0x1cfc2da85bb1306 0xb7c028864b0ec2 0xbc4131845307c6) (w 0x44402a82f7060e 0x2ac13282fd060a 0x4135825f047a 0x632586510702)) (q (w 0x522022c3891465 0x1d82028c147019a 0x416f8acf09ba 0x2ae1f288ba8003) (w 0x203c08483f710d9 0x8f43b686d30156 0x257454783e3150e 0x195c3b084430652)))) (q (q (q (w 0x259c501864b06be 0x2a3c1f1867b0ec6 0x1844194876112ba 0x19ec5a740cd8002) (w 0xf8c0008611019a 0x1d84194895d151e 0x25745898a8e819b 0x448487610652)) (q (w 0x53c1d040cd819a 0xafa084c29b0bf6 0x123c436410f8652 0xf8c08780ab124a) (w 0xca43b0895d151e 0xf8c4a44111819a 0x430881111af6 0x2574547876d131e))) (q (q (w 0x2aa088c3290ec2 0x28d20a7c3e30cf6 0x43c492880f19e2 0x43088111029e) (w 0xca43b0895d151e 0x724476410f819a 0x19ec492880f19e2 0xf8c33b80aa8223)) (q (w 0x2ba4172886c8157 0x44433d87eb124a 0x1844066810f0156 0xf8c3b6898f0002) (w 0xca43b0895d151e 0x43e4e487668157 0x155a088c5950f99 0x12f432a81f70ff6))))))) (q (q (q (q (q (q (w 0x2a0c3e1886d0052 0x8c435985650cce 0x2062014c5f318d6 0x1520a7c8710012) (w 0xc3c75c418d857a 0x97e1478054841f 0x1942131c58300a9 0x136c00c426b855a)) (q (w 0xa6e70e8054851f 0x26120c0c55d0301 0x66c50142ad8662 0x24e426381ba8337) (w 0xf2402a42bd88e2 0xb761ea8054857f 0x15216fc3c300a9 0xc5402a42e5879e))) (q (q (w 0x87610e805485ef 0x152183c31300a9 0x85c02a422d845a 0x8461088054842f) (w 0x15210fc21f00a9 0xf1402a430f877a 0xc5630280548627 0xf7a1c0c29907c1)) (q (w 0xb1c02a43a18532 0xef63048054858f 0x1521e1c60700a9 0xa6414a42c5858a) (w 0xa4e14c8292852b 0x8ca18dc2990635 0xc4402a42338532 0xf161ed80548623)))) (q (q (q (w 0x152148c29100a9 0xac402a40818102 0xae615c80548563 0x183a159c2b300a9) (w 0xa6404443c98532 0xc2e18580548113 0x152186c30d00a9 0x1ec02a42bb8576)) (q (w 0x1f603e805480f7 0x1521e7c9c700a9 0x24dc02a43d19382 0xf6e479805487ab) (w 0x1521efc92b00a9 0x2a7402a43e195e2 0x36e06d80548887 0x152226ca5700a9))) (q (q (w 0xa645cf44538f06 0x11de519805488df 0x15223fc2991801 0x1ba402a448199b6) (w 0x12f652d8054891f 0x152263cd0500a9 0x328402a44d7993e 0x13be5f5805489bb)) (q (w 0x152285cac500a9 0x40c02a44a7894e 0x144e65880548207 0x152291c61300a9) (w 0x1d7402a452d975e 0x160e6b880548aef 0x1522c7ca1900a9 0x35b402a45959bc6))))) (q (q (q (q (w 0x16d644280548b4b 0x152203c40700a9 0x343402a45bb9b8e 0x17866c880548b9b) (w 0x1522fdc2991c81 0x393c02a4605943a 0x182672480548c0f 0x256a307c29918f1)) (q (w 0x324c02a46138532 0x19ee50d80548c9b 0x152349cb0900a9 0x16ac02a469991b2) (w 0x1a7650a80548b57 0x1520b5c16b00a9 0x8dc02a418b8316 0x1a8e14c8cbe846f))) (q (q (w 0x152145c28b00a9 0x159c02a46ab9cea 0x1ac65c080548acf 0x4aa114c22900a9) (w 0x9fc02a412b8532 0x12ae255805484ff 0x15235bc7e700a9 0x130c02a46b99b3e)) (q (w 0x1b0e67380548987 0x17a2015c02b00a9 0x5ec02a45e98532 0x81614c820482f7) (w 0x15214cc2990e11 0x65402a4035806a 0x1160228054832b 0x16a202ac6131b2d)))) (q (q (q (w 0xa440cb44d789ae 0xc147194197861e 0x5400684a88c27 0x1ac10e882a8d97) (w 0x188631089028daf 0x18144e586b10e61 0xcc418783548dcb 0x21f429787ce8dd3)) (q (w 0xc3c15f888a8de3 0x1b2e00b86ca8deb 0x237a09dc13b0b09 0x1d5237bc7d90a5e) (w 0x2443f4707845a 0x11ee20a847a8e13 0x1c3617d89ed12d2 0x1b2a2b1c5590ac5))) (q (q (w 0x228a387c2df1a16 0xd344b881f90056 0x85412482808057 0x76c352867e8503) (w 0x1a965b087f4869b 0x1fca388c2ed0b21 0xc342194715931a 0x121c1b081b907f6)) (q (w 0x393453343618706 0x197435643fb8002 0x1b0c4d983bd0cbb 0x27741fd81ff0fe2) (w 0x202c3b687630da6 0x202465b87f317ee 0x24c6f087f087f7 0x202c3b6898f07f2)))))) (q (q (q (q (q (w 0x63c3f9820f0f8e 0x28c3f6880f0fea 0x1fca049c3fb0fda 0x25741f183f316b6) (w 0x9ea051c80b0ec2 0x202c3b6898f041e 0x63e0c787f30642 0x1aa42b487b516ad)) (q (w 0x1fc21fdc5d50d7e 0xeec0498de9031e 0x8f419b87f2831f 0x308c35683b316ae) (w 0x1db436983f51d2a 0xeec04980a31016 0x203a051c18f0fda 0x308c3568b5707f2))) (q (q (w 0x1fc419883bb1d2a 0x308c32e40a38146 0x105c5c9818f8cda 0x73c1418a6a8cbb) (w 0x7b44ae86470a4e 0x2a543f6838d0ec2 0x1db44c7834504f6 0x24c1fa83231016)) (q (w 0x28c3fa865d0fe2 0x2a5400387ec8507 0x202c3b6898f04f6 0xfd404946a98646) (w 0x1aa414187f28127 0x1fd432e87f10126 0x10bc40740938146 0xe5c54a83810fda)))) (q (q (q (w 0x1db44c7834304f6 0x1fb2051c3231016 0x250c131857503de 0x1d8c4b387f90f0a) (w 0x25c407789510cae 0x28c405876d131e 0xc8c13d8527039e 0x1db44c78093101a)) (q (w 0x10d2051c6a51016 0x21243fa83af07f2 0x105c0e784770bf2 0x28c3f88093101a) (w 0xe0629787c68507 0x2d7a141c7150506 0x33400087f50c22 0xdec40587ed0fe6))) (q (q (w 0x24c4068283070e 0x203c29380a30fe2 0x1ac40c2815e8003 0xdfc400899f097a) (w 0x24e20487f11bfa 0x28e1828d070ffd 0x149c29584690ff9 0x33629787c7101e)) (q (w 0x259c4b885050c6d 0x202c3b68763131e 0xdfc004826c82bf 0xdbc3f94185865e) (w 0x1fd40af87f1030a 0x14ac40287fd019a 0x1fe43c285270a36 0x43fb852f0f8e))))) (q (q (q (q (w 0xf8c33e880e819b 0x9b628d880482bf 0x2cda141c4ed0b09 0x158c56143af86fe) (w 0x158c4064477901a 0x44078515019a 0x196c2b140018a4e 0x12ec0698de4819b)) (q (w 0x34e2c982f51722 0xbd64058c030ec1 0x4e609c830704f9 0xb440a886590735) (w 0xd8c121808f006e 0x2574191805307ca 0x4e40a240378556 0xdc3f9824f070a))) (q (q (w 0x322c00286b50d92 0x338c3f681ed03ee 0x263c64e8d8f12a2 0x203c40587610eda) (w 0x1fdc1ee852f0f8e 0xd0c00087f90f0a 0x202a01bc7f50646 0x1fd401b848703a6)) (q (w 0x311c5914037831e 0x1fb406e82f5020e 0x2cbc13d8347101e 0x1aa43b687f3131e) (w 0x14c0c784871016 0x2eaa047c7f50646 0x24b40388b7f0f82 0x1b2440e8ab1060a)))) (q (q (q (w 0x338c07781ef000a 0x263c369897112a2 0x202c3f6876d129a 0x1fdc1ee852f0b1e) (w 0xd0c01b8809011e 0x1fd400087f90f0a 0xf8c6bc4005831e 0x2ca46cb87330fae)) (q (w 0x25345c981ed0d1e 0xdfc197880b0eda 0x8e4549826c806f 0x5dc17d803704c2) (w 0x1db436980010cb6 0x1f1c1bf832f1016 0x1fc40c78b930a5e 0x84c1024037800a))) (q (q (w 0x93c68181150e66 0x26c01b87ed19aa 0x4197837f1a86 0x14bc3e3865b02ee) (w 0x63c00287f1101e 0xdc49487f2806f 0x1fd4405876d129a 0x1fc45c9865b02ee)) (q (w 0x1ab2002c18f000a 0x1a42388a71007e 0x14ac40287fd0ba6 0x1fb43e380010a36) (w 0x14ec35640378a5e 0x35bc1e08ac31846 0x263c0028b2f0fe2 0x164c01b880b0eda))))))))) (q (q (q (q (q (q (q (q (w 0x202400285a50002 0x196c2938476807f 0x25d401f408f800a 0x202c3b6898f006e) (w 0x203a01bc08f0fe2 0xdc3f98005161a 0x3f402e8148800b 0x1ccc07a835c806f)) (q (w 0x941a68308807f 0x195c4b883230c6e 0x1d8402987f5051a 0x338c3c287f90a52) (w 0x24746e2876d131e 0x2034405876312ce 0x2bc315408f800a 0xfb434586790846))) (q (q (w 0xa7430b81d713e2 0x1fcc1908add1a9a 0x43f6808f027a 0x25343b0895d0a52) (w 0x1d2c36087690e3a 0x13544ab8809094a 0x259c6e28c45123a 0x263c67187850ec6)) (q (w 0x20343fc880b0eda 0xb5420a408f800a 0x2ac468380a304c2 0x14fc047892d060a) (w 0x371448e8c4509aa 0x263c369896719c6 0x202c3b68763129a 0x1440687f90f0a)))) (q (q (q (w 0x1352047c12900a6 0x371448e8c4501ce 0x275c3fa409b99c6 0x1fe43c283f70147) (w 0x23c3fb8005101a 0x73c2948262815f 0x202c05787ed0a4e 0x1fe43c2808f0fee)) (q (w 0x203c1c08005101a 0xad408b89f6811f 0x28a057c5d300d2 0x1440689670dde) (w 0x22c30b8cfc8147 0x62435e874b0362 0x108c293861f094a 0x371448e8c450836))) (q (q (w 0x1fda073c5f90602 0x1fe440780e70146 0x2534002880d0002 0x1c743b189670eda) (w 0x28e297880b0ed2 0xe04022c1cf0089 0x28c04787f10a4e 0x2dfc1f484d8822f)) (q (w 0x350c3f680a1125a 0x202408d837f065e 0x1acc2f287f30a7e 0x59c5df8dc5188a) (w 0x1fe43c286571286 0x1fc4002880d0002 0x259c3b6894d011e 0x1f1c051880b0ec6))))) (q (q (q (q (w 0x46e08b87f70a5e 0x51c02882bd024d 0x164420680650b0a 0x1384709867d0b16) (w 0xc14313862d0c22 0xcc400087690e3a 0x20342f9852b0ffa 0x1f1c04787f1000a)) (q (w 0x1a4c01f41278a5e 0x202409387ed043a 0x202c00085830d62 0x1fd404987f1061e) (w 0x1fdc29787c70236 0xfe04780a3022e 0x14ac27580a10b15 0x5a434285510e4a))) (q (q (w 0x7c44b387f90f0a 0x18b43b189dd06d2 0x1c742f986270c22 0x1440683050ed2) (w 0xd940c384d8824f 0x162c0af80a10842 0x25343b0895d0f0a 0x1d34325880b0eda)) (q (w 0x13d41cc839f0c2e 0x189c30881270656 0x2574002880d0be6 0x202c3b4871d0ec2) (w 0x24c3f9864b0002 0xc14051811b0fea 0x1fc401f838b0fda 0x1fdc29787c7011e)))) (q (q (q (w 0x65a01fc80f022e 0x3d439982911ba2 0x42c984a71a1e 0x23c3f8830f0662) (w 0x17cc581803e8003 0x46c3fa80011012 0x2034407852f0f8e 0x202c3b18967000a)) (q (w 0x13241e440018146 0x1db44a68076800b 0x1de3768eaa807f 0x23e32383010139) (w 0x1272049c9f50cf1 0x7bc0fe801f178e 0x8f4026826907d6 0x7e323894f15ba))) (q (q (w 0x7bc5bf8b850259 0x269a051c95103fa 0x440141178666 0xe344d688128003) (w 0x32742b5411b882e 0x7c42d08244824f 0x277470c8bd50bde 0x7ec3b687630da6)) (q (w 0x1d4c31386cf0bea 0x17d417e84d11592 0x8c418412d83f6 0x185c22c873a8047) (w 0x17d422f85a30152 0x8ec2f781fb0a5e 0x1c741308a8104ce 0x1d8c3b486d313ba)))))) (q (q (q (q (q (w 0x222423c8adf0eda 0x242429787eb0296 0x78c41882fb03f6 0x52c56f41399242) (w 0x4f60f1852f0fd6 0xb240a3c55f0d71 0x56c15883b082a3 0x4ec19883db07c2)) (q (w 0x17943168a5f09c2 0x1c740a381510ce2 0x228c19882290ed2 0x2aec64689250956) (w 0x20843b6894d060a 0x222446b87c3027a 0x1fac0f188310296 0x149c09c89090a5e))) (q (q (w 0xb745c1413b9212 0x1fac293848482bf 0x360a0bbc4e10a5e 0x113c062872f0102) (w 0x224c627816903da 0x228c08181770a86 0x24942f9836f0c5a 0x4ec00080ad02be)) (q (w 0x27744b3871d060a 0x4e409e87630ed2 0x14bc3f5814b1112 0x235c3e184171212) (w 0x2b60f188311242 0x12aa062c1c90001 0xd4409cc2bf0712 0x2cb40a1413b9176)))) (q (q (q (w 0xe2407d813d84e2 0x149c5a781c90796 0x78c011415f9176 0x4ec444815f0047) (w 0x4b20afc0ad1242 0x78c418815f06be 0x57e49080ad0276 0x1b3c2a98a970ec5)) (q (w 0x78c41881fb0bfe 0x5a4515892482d3 0x22ec09d815f0002 0x4b20afc921015a) (w 0x4ec0f188310046 0x2ccc0af8921015a 0x27246d440239212 0xd4401183cd0712))) (q (q (w 0x8c4e58da8815b 0x8c0a885b4825b 0x1a6c1f8413b8782 0x44f68ca50d3e) (w 0x4ec0f6835b01f6 0xf04182823f18c6 0x228c4a686d30662 0x2ac11e87610eda)) (q (w 0x23a44898aa113f2 0x1f0c293852b0a36 0x222441881290046 0x78c05688bb0296) (w 0x52a055c90906a2 0x201a056c35103c6 0xab44f682fb03da 0x235c0b388a3094e))))) (q (q (q (q (w 0x1b3c3b6894d0046 0x4a46ad80ab124a 0x2224000835101f6 0x2b60f18831015a) (w 0x22ec1e5838902d9 0x8c0008351015a 0x1d8c4b386ee8047 0x228c05589250d9e)) (q (w 0x4e41c4812d076a 0xbbc36740ad86a2 0x2ac49280ad1176 0x26643f540ab8046) (w 0x22ec05588890296 0x1db44a68023015a 0x8e0f188310d9e 0x235c3e182770d9d))) (q (q (w 0x2492055c02310da 0x297a056c0ab07ea 0x16d41898b57028e 0xb5445183b3066e) (w 0x2ac41f1869f16fe 0x1b4c4a68e9b125a 0x263c46b87c3118a 0x21b402986510eda)) (q (w 0x4b605589250046 0xff42f2811514f5 0xa241c1829f06ee 0xeec1f98e9f0fd6) (w 0x228c072831f0472 0x7e42ec897f0766 0x58c0568a9505fa 0x1db436986db131e)))) (q (q (q (w 0x8c43680530ca2 0x22ea056c0ab124a 0x3142056c0ad025a 0x24840ff81270a2e) (w 0x22240558925015a 0x1d8c4ee876d131e 0x8c43680530ca2 0x2b636f80f08157)) (q (w 0x2422078c2e50315 0x1db44c7802b01d2 0x4011886d0d9e 0xe0c3e280f08057) (w 0x21b4000802b0fd6 0xd8445d402b8046 0xecc15788a281d3 0xd441c180e9152a))) (q (q (w 0x19443b6898f0da6 0x14c45d802b124a 0x2ac444802310da 0xb5470081ae8057) (w 0x25fc6718e0704c2 0x263c369892d0846 0x26ac17d81f9129a 0x21b402988d70f86)) (q (w 0x33c433640e98046 0x28944a840e981d2 0x14c07483c71146 0x8c436800103f2) (w 0x3a648480ab0056 0x8c43687c51249 0x1a0c02b40e981d2 0x316c0d18201064a))))))) (q (q (q (q (q (q (w 0x27741a28ce30a4a 0x25344c786d3100e 0x29fc503876d0ec6 0x7fc18280530ca2) (w 0x4a446b87c31212 0x2ac011886d0056 0x15e04d89088057 0x263c4b38513124a)) (q (w 0x1f0c328876d0ec6 0x8c436805311ae 0x259c04d40f18002 0xac07889208137) (w 0xae1a880ab01d2 0x2ae05a850906e9 0x222405a851b1211 0x3a61a8802b1062))) (q (q (w 0x2ac30d88751079 0x164c12785d11a6e 0x1fc44440f1870a 0xae074802b1062) (w 0xae01581ad01d1 0x2074c35f15bd 0xc44748812d9af6 0x21b410788a31cae)) (q (w 0x30b209cc02b0046 0x52e334813b9ab6 0x8c43681ed0dc1 0xfb472d41518056) (w 0xc0430a804d140e 0x27e43b4871d00a6 0x19b41e9812c82bf 0x1db44c7815f1176)))) (q (q (q (w 0x21b446b87c313f2 0x26ba096c02b0046 0x5446ab8467015e 0xc54484812d0c06) (w 0x356c09d814b0bca 0x89c59941518252 0x4a4096859302a2 0xc542f2813b1ab6)) (q (w 0x2096c9090296 0xe744af813b8206 0x1c43b688a3131e 0x21b446b87c3159e) (w 0x2420a5c02b0046 0x9e448981071cf6 0x257429588e90a36 0x73c1c681390dba))) (q (q (w 0xac011886d1176 0x242409689211ab6 0x70c06484c68123 0xe744af800119e2) (w 0x52c3b688a3131e 0x1f0c0488acf00e2 0xac011886d11ae 0x24609689211ab6)) (q (w 0x1f0c0e181cf05b5 0x8c436805311ae 0x2444928d5b0056 0x8dc089872e8193) (w 0x14b41e881030282 0x429480dd04ea 0x24241b3895d1146 0x37ac3b0836f1042))))) (q (q (q (q (w 0xc8402988d70f86 0x2494011886d0056 0x1e92089c0c90122 0x23a2096c0af08c2) (w 0x3c13841138226 0xc8408988bb071a 0x8c4368d5b0056 0x19fc0718908801f)) (q (w 0x12641f681d70bbe 0x41c01288bb06ca 0x5240a08345071a 0x1db406e895d131e) (w 0x3c32883670ec2 0xc8402988d70f86 0x8c43681290056 0x3242cc8091124a))) (q (q (w 0x1a46b0400f84ba 0x259c014400f801e 0x1d8c152898f13ba 0x248432882310eda) (w 0x356c02988d7001e 0x8c4368091124a 0x235c3e18056801f 0x1db44c7876312ce)) (q (w 0x20c4015835f15be 0xa6011886d001e 0xd1436f876301d1 0x20c40fc802b0642) (w 0x15e011886d001e 0x179c0f880851911 0x3bc071876313ba 0x235c3e18a2115be)))) (q (q (q (w 0x7fc484802b06be 0x3c418802310da 0x17941de8a5f0a6e 0x144c12b89210cde) (w 0x15c0148925078a 0x2462ac857e810b 0x20c401581ff1441 0x21400080ed001e)) (q (w 0x3e484802310da 0xfd445180711175 0x21b446b87c30b4a 0xa4492802b0046) (w 0x3c490402380ae 0x2007c3510046 0xfb43db402385ca 0xa66a682d30f72))) (q (q (w 0x19b2015c7010ef2 0x15e24381470d12 0x207a042c1c30001 0x2064007852b046a) (w 0x154c58a40c98a4e 0x614567881481d3 0x2674293852b103e 0xc3c40b8a030ef2)) (q (w 0x146c413852f0f92 0x14ac234881e8227 0x4e629787c90a4e 0xe820a5c4091c05) (w 0x105c41781130272 0x44e0b180c9001e 0x14542ac855f1045 0x3c20b81130a4e)))))) (q (q (q (q (q (w 0x5cc40a41138192 0xf6407d882f151a 0x44c0008dff1b86 0x14bc3e4851b104e) (w 0x192c2b240c98192 0x32606488248227 0x208a09cc4c51bbd 0x87c2e641518ab2)) (q (w 0x59e0298ba082bf 0x5a642885b310d5 0x5b600781bf1201 0x118a0bbc3c30eed) (w 0x240400740838106 0x8dc10f818c8317 0xb14266800c831f 0x60c0bc853d0752))) (q (q (w 0xb7c04080f902da 0x68e33a800e832f 0x1e20d6c677001d 0x19dc51883a3074a) (w 0x1e607c816d001e 0x22e20b6c1630d01 0x1d0a0d7c8551a8a 0x1d54224851b19e6)) (q (w 0x70e19e8079067e 0x36da0aec6df02b9 0x273c30f854b0d7a 0x3114333891d1b8a) (w 0x108c0c487510bf2 0x1f540ae86ff0836 0x185a0e4c3010f02 0x29415085e313f2)))) (q (q (q (w 0x14a42fc808b19fa 0x57437f84230ea2 0x36243a386db0602 0x381c3ea878119c6) (w 0x74e0e4877d131e 0x17e40e982cd0941 0x106c21181890ea2 0x3624180815d0dfe)) (q (w 0x381c3ea878119c6 0x1fa40e4877d131e 0x15642af8ca28393 0x78e01988ae83a7) (w 0x7c63bb852b1a35 0x3182100c51b10fd 0x94c0c842058b22 0x7aa0c8c37106e6))) (q (q (w 0x14bc46d41eb8492 0xe241da8434841f 0x8ee2308586846b 0xd9c09880210f61) (w 0x13540d280e518aa 0x8629785330aae 0x3a098c2530b8d 0x186400741a5934a)) (q (w 0xc4414b818c847b 0x5b4000418d879e 0x90e2ae800082db 0x95e076855317c1) (w 0x32b2134c22d0b59 0x19424b426d823a 0x60e0c1800080cb 0x213ac409001d))))) (q (q (q (q (w 0x114007427b8986 0xa2614883b0808b 0x28c404f81591001 0xa363c38ac282b3) (w 0xbec72186ff0835 0x1c043bc870c852f 0xac3c78d32853b 0x106c4b483ed1d06)) (q (w 0x3694380875313da 0xbec32587bb119e 0x324414e429f923e 0x1eec467891f053e) (w 0xf044a9429d8c96 0xa7614e8b2b10ce 0x192c14e87051139 0xa7e2af8688853b))) (q (q (w 0x15fa150cb6f10cd 0x19dc33982ed036e 0x240c1508001053e 0xab628d890c854b) (w 0xbaa152c2a5001d 0xabe02987bb119e 0x3a15ecb5f001d 0x39e444142c593ae)) (q (w 0x192c433800f121a 0x3a164c0530c92 0x3acc44e42cd885e 0x233c13542d18772) (w 0xb6e2fc80530f76 0x220c16d82d10001 0x219c2fc8053000e 0x8dc2034007859a)))) (q (q (q (w 0x1f8c2a2849e85a3 0x107420d86631286 0xb9632b86fd0ee6 0x1b2a175c1290c41) (w 0x175411085b108ba 0x19842f285f9104a 0x14dc2978129199a 0x1282177cd350caa)) (q (w 0x331c68382f585aa 0x99c132892d01be 0x4bc4a6898f0da6 0x281c3b681ab0342) (w 0xbbc12e83051bd6 0x1ada06fc4a300a6 0x37c17541a185be 0x37e32a80531d5e))) (q (q (w 0x1220d5c43f0461 0x6ac29a852f0f5e 0xef467a404980a6 0x1c3c16f84428357) (w 0x1242494265866e 0x34543bb40499206 0x40d581c700fa 0x6b41f18a310e3e)) (q (w 0x14cc2498deb0eda 0x230c3d780330626 0x240c0248907001e 0x6ae339800e8093) (w 0x63c0bc815708a5 0x57c5328da315da 0xb7c3aa8081043e 0x4349859b0986)))))))) (q (q (q (q (q (q (w 0x1ebc038839d112e 0x2b3c3b6800f1186 0x225c64686fa831f 0x417889151576) (w 0xe2c10e85bb050e 0x1db44a6818f10c2 0x1a446187af159e 0xc1c142418f8ba6)) (q (w 0x21f41c2824f028a 0x3c03485d3031e 0x123c3048754831f 0x51430d809900c6) (w 0x21820a2c385049e 0x9f40f6821d0dc2 0x225a177c307050b 0x1ebc038839d04f6))) (q (q (w 0x2b3c3b6800f1186 0x56455d889684f7 0x1db44a6827b10c2 0xa14178830b159e) (w 0x3c0a2887d05de 0xf5c48a890682b3 0x1ebc2dd86b10002 0x65c32642859186)) (q (w 0x225c000840d02a6 0xa144308071073a 0x9f411b8acf0eda 0x21f446187af043e) (w 0x21820cbc00f028a 0xdbc038890709e6 0xbbe3aa8693112e 0x230c3d78159032e)))) (q (q (q (w 0x566007814510fa 0x3c0a2828510f9 0x408381b2832f 0x1db44ae839d0932) (w 0x65c4308acf0ec2 0x51443e88c30f5e 0x5641268239001e 0x6ce10e8d96832f)) (q (w 0x51443e827b10c2 0x65c3aa8309801e 0xbba0acc1590492 0x1ebc0ac805d0612) (w 0x3c0a2887d1186 0xb44264846482b3 0x17410f8a650076 0x1d542cd82df0102))) (q (q (w 0x225c1ce86930002 0x1ebc56780710eda 0x51443e818f1186 0x5641c58861001e) (w 0x9ec02487df1206 0x21f40ac838b10c2 0x1f7c481800f028a 0x23f40f141458092)) (q (w 0x6ca0acc417001e 0x21f413d88610716 0x13cc483415982b2 0xa140008755122a) (w 0x63e46187af0b76 0xec12d82370015 0x87c040815f14ca 0x40c3aa859b00ba))))) (q (q (q (q (w 0xe7444b800105be 0x1ebc0c7886100e2 0x1db41af81591186 0x306c168400b959e) (w 0x87c0408a650076 0x40c3aa859b00ba 0xe7444b800105be 0x2c1c5886100e2)) (q (w 0x2b3c3b6876313ba 0x5642c488c30f5e 0x1e8c24885d68017 0xbfc57683070902) (w 0x87c040817b0076 0xe143aa859b00ba 0x177467582368077 0xe141088339048e))) (q (q (w 0x225c18982e280bb 0x11444838ca5059e 0x1db43b1894d12ce 0x3c46187af0ca2) (w 0xec24980010c8e 0x3c005887d00ba 0x1243ef814502b2 0xb54624400b9206)) (q (w 0x67c369871f0862 0x1b84503876d034e 0x218402981ff0ca2 0x230c3d78397003a) (w 0x105c48181e3060a 0x130201dc00b104a 0x1f743bb405d84be 0x166c0c0805d15da)))) (q (q (q (w 0x130c08181c30eaa 0x1f7c00783c50066 0x241c7388492828b 0x209401d8001028a) (w 0x2e48180490016 0xee0298ea90ca1 0x1924325800910f9 0x1ebc095809d0fbe)) (q (w 0x241c180800f1186 0x240c01d84928093 0x3c4273400b8016 0x276005873d11be) (w 0x3c625a80910eed 0x20f40008079176d 0x88441088970b2a 0x241c024865106de))) (q (q (w 0x192c46187af01e2 0x1f7c2c8809d10fa 0x164c332873d0e36 0x120c007800b0ba2) (w 0x231417a404991be 0x23041308ca5033e 0x25344c786d31082 0x194450385350eda)) (q (w 0x1e6182805303f2 0x27646187af0926 0x1f7c47f87ad0da1 0x373a078c5350a42) (w 0x19f46a680290c22 0x230c3d787ad10fa 0xc1424187df001e 0x1d8c4b387690e3a)))))) (q (q (q (q (w 0x2ac4496818907c6 0x2094078876d129a 0x14d446f873d0092 0x1444019402991be) (w 0x2740148907062a 0x2094005873d11be 0x1e42d240298092 0x230c3d784930066)) (q (w 0x179418c409d8016 0x16f43aa8627045a 0xb7c33e8b690c22 0x24b400083e30206) (w 0x1da44a680ad0e3a 0x1ebc6f5876d0ec6 0x241c01483051186 0x2c0248825013a))) (q (q (w 0x2b646f873d001e 0x170469480fd0725 0x1aac6f7850d0eaa 0xcc41878645176e) (w 0x1ac0ea84a70dd2 0x3c20b80ad10c2 0x11cc024800b0b26 0x52c43e40ad8052)) (q (w 0x218429a8acf0fbe 0x1ebc0568079007e 0x241c01484731186 0x3c0248825013a) (w 0x1d5201fc8df0e7a 0x1f7c1bf8b31195a 0x75425d850d1a6a 0x21f401484730b26)))) (q (q (w 0x230c01f889710f2 0x124412809d120e 0xa646f800b0e7a 0x28c1f18d331641) (w 0x1c743d08bd316fe 0x17dc155894d131e 0x25043b0876d0ed2 0x37ac1918011140e)) (q (w 0x195c014886100a6 0x274483803f112e 0x1cf40248825060a 0x3c46187af11be) (w 0x23 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1277980),(2,138554371514413),(3,564558995226518870205173366829),(4,100616656592982),(5,15301509185),(6,14631403653),(7,254),(8,109958008569921),(10,14631403667),(11,14631403683),(12,13959954528),(14,1482836),(15,29233489781400890182397046617229223757153761984518),(16,3434695894438824845971033612077150175739691014),(17,106115556016156),(21,126941823042827803957633030),(23,111229993817512311543562348),(25,12482936897),(26,70124486732194070666453036),(27,6789217063577140273285),(28,108312969625746),(29,6778429485),(30,89070240825351),(34,869294244153262124),(35,905319193217540233),(37,69218936223259248525361236),(38,2435262985793991778310),(40,828750302635253896),(41,974901),(42,68915560935096889872900141),(43,9335079428121657344044),(44,70126147015730145602445445),(45,100615515463704),(46,9408686257138100985900),(50,7416419864085248745568),(53,125906229436460),(54,69218382699329952165331046),(55,824258248886706329),(56,2435262984144724336646),(57,139104060285024),(58,13758627936),(59,7464194151257521072063162460864518),(61,79724056453164),(62,86321394720812),(63,100616656592993),(64,86321126219820),(65,69218567076684401652859013),(66,88520954478620),(67,37783285591831870389329926),(68,918820095353978925),(70,110513871790176),(71,37782732270575002822483974),(72,139102919065696),(73,53171270007002193249724695823184543750),(74,231455587082276),(75,995364242830393397),(77,1032535084664186336395477196806),(79,11678236816),(84,202317387407369),(85,8449514109900732702816),(87,7933005268139209949286),(88,8449626709787826757734),(90,824251650809790550),(93,125357748158549),(95,14765138016),(96,497709628789835538729289326688),(98,106113677393948),(100,103915996905512),(102,139103052759068),(104,855787295843983507),(105,76473007568709148732727398),(107,990912328639078547),(108,14363025563),(109,53198639584143957704482860),(111,562999985562886169),(115,517290348698313159603583503091792903110680),(116,1711436583582146589),(129,102815277228076),(130,13423345728),(132,28683330126456805725017394605098031748934277316612),(133,13577943179263451447337),(134,11437373172956055093273),(135,623980117407419076724894236796),(136,12080840756),(137,4612140921576600559645),(139,125908175724707),(140,824258247879999636),(141,869296443176157224),(143,14429905043),(144,139098422247448),(145,64987511328610068534067346),(146,64684320575458385446764693),(147,11364032074464669016093),(149,1148556447807021081),(150,8449577170191120539750),(152,8781695138456392818790),(153,100616656592981),(154,8449433037409784758374),(155,1032479774832113866773736267782),(156,130307430424621),(157,102815276302364),(158,58337607600927875106242656),(163,1139523418283835436),(167,7084238822330750910504),(168,9335047908976143106088),(173,986391133604241540),(174,126035128763685774618370054),(175,56826413392393991502209068),(178,1031423831812808851),(179,12215287927),(180,9298023804345707298861),(181,869299193835233324),(182,121504357154844),(183,1031439775671165030),(184,13423403111),(185,968374537346556052),(186,124259512238235),(187,1067479020398608428),(193,8117414157133011845148),(194,64987179219662197259763798),(197,1532048),(198,3914970575181272789438627425878060),(200,57430765657770610062917734),(201,1139531116207931488),(202,77075920915982725516959788),(205,562996686625366045),(208,66497819881750433956003884),(209,1949886),(210,63),(213,238),(214,190),(215,1135028615018610752),(219,95668317429856),(220,106114550341785),(221,7416482938119330529376),(222,106113677910112),(225,102816350970009),(227,88521223315552),(228,76167934828761751721713688),(229,1139541013222342803),(230,824258247879983251),(231,106113677860960),(232,106113677795424),(233,1139532216121688150),(236,10738204765),(238,563006585048694843),(240,855785096552423587),(241,12886425684),(242,60755311661705892692369510),(243,124258908168355),(244,2693463350283608498201),(245,68310876614821645363994726),(248,14631403720),(256,117659958681654),(258,64986551989824697419333728),(259,881474063799149594612184399953),(261,56631627259949),(263,1753113),(267,99516876611628),(268,125905155678252),(270,99517145063468),(271,92919806599212),(272,125905424130092),(275,1031448572972048517),(276,6936791021114149085228),(277,16979787800),(278,125905155432492),(280,68727396409412),(281,8412471993069535789101),(282,7121298999197572530329),(283,97318121750572),(285,8707894651363880116268),(286,16040452198),(287,1860043275315372079),(288,10846969271807239315490),(289,139103053766684),(290,10847144912193109418018),(292,92919941062758),(294,96218610196582),(295,100616656707686),(296,100616522457190),(297,100617059360870),(298,70126036357782601903415398),(299,1878069769794920477),(300,1139516820744904867),(305,58336906516547437068722220),(306,4787119140200757032594609492131884),(308,8560320698773868159020),(309,2535593386949162500278119565598726),(310,7932928714642797305958),(311,10201341976),(312,7121271958905895845984),(313,824258248752439443),(314,12819325111),(315,113945870481963942320250886),(316,7416419872882147139734),(319,1067452624737566764),(320,70126146939160705197211750),(321,990904631453548640),(324,6936818042712584568876),(325,8080529691030267863084),(326,76472638611309126514720900),(327,918844285884956768),(328,102815814148140),(329,95668988559405),(330,102266259726381),(331,4612140917728041345065),(332,130307430506541),(333,139103590326316),(334,8412165693312111845417),(335,1139536064882180192),(336,8412526000525768319005),(338,9335079420974831763511),(339,1657380193578623017),(340,7121271974842505527324),(341,3383611),(342,125358687682645),(343,68913383854458986018807849),(344,130303604858924),(345,130304812867628),(346,968384432145981542),(347,68727664902247),(348,130304812916780),(349,130304007315500),(350,15973490875),(351,106115557138476),(352,7121298999747529728151),(353,828761848245674132),(354,1581243),(355,8707709976288884260908),(356,1026926828181184612),(357,702645108310687765),(358,106115489931417),(361,208915598516253),(365,68913383854442493210107933),(366,103915996815404),(367,103916399468588),(368,131403519107230),(370,68457777247551356431249985034174791686),(371,170159129985684600992166132798790010339334),(372,1783494180170465346),(373,15301640217),(377,14610114067294798987270),(379,106114751537196),(380,88518605414448),(385,89464310973525958196338696),(387,97318121644076),(390,106114751782956),(391,103916399665196),(392,106114751733804),(393,139100906020908),(394,139104127590444),(396,1062977070777532518),(397,864788446912315437),(398,574464933872088024874136838246),(406,119988322832710093093519364),(413,69218788545712873377267858),(416,981896881436541108),(421,463901001746030614),(423,60755311598652749063069798),(425,833265441161150488),(432,1139516820878991404),(435,3557179412),(438,1017933926403367044),(439,4611983291740882132998),(444,120959232319584),(458,119860458881048),(460,93696104951670452951334959),(462,1072086601833347569394869575686),(464,9298023808194401501229),(467,933444572279579254039859404806),(471,6752323570481449033864),(473,1333094629780037670),(475,106115557187628),(478,139104127393836),(481,130307497500716),(482,139100905775148),(484,138554371571757),(490,842273746169495596),(491,139100905971756),(493,1139510222467006508),(495,846779546565206060),(496,842272647127662636),(503,1139536614571606060),(506,139103590424620),(507,37782068106719706889920518),(509,321264608007655484460012637188192346538081),(514,13208400238163494690863),(524,68727396335661),(531,202326179979372),(533,237698391407338813264566026246),(536,19042721724462630468452358),(542,89070240825411),(545,71334187369106840199864364),(546,195728371114020),(547,108312768168068),(548,109412279795844),(549,116009349562500),(550,106114751643692),(554,1071984266005733478),(557,11953868503918762827780),(563,112163609419908),(566,900776556162089031),(567,105556404969513),(568,118210990497894),(569,14362935495),(570,1139532214645293120),(573,4237577169921632189423616577050789742427512838),(574,68311061118291729234288742),(575,11476983853),(579,139101174472748),(585,688180),(586,1031427680908894356),(588,1396146124611698710),(589,14362869824),(596,89070643593348),(598,1338799979950018800216235059494916),(599,120407396073604),(600,933476008040436234462756675622),(603,237708971094869592689223008262),(604,111233572112012157292773392),(606,855787295844098092),(607,767592950393370124673956110389),(613,99517815881786),(615,71952497269489349868207434198029672454),(616,231453976010793),(617,1139536613565079654),(618,1783483732595408962),(619,70126147164367624667947052),(621,114912656949392),(622,1139541012483694636),(623,76471457992656913854545972),(626,110511187435616),(629,12396644407632368042000),(631,1044961021389742124),(632,114912455172192),(638,119861130453138),(640,56629211357231),(643,11400650838089163898900),(645,8449455562006669197356),(648,139104060137516),(652,120957017260113),(654,9335047908976948412468),(657,9335083928426575339564),(672,16040583271),(676,208915598630941),(684,139103053766752),(685,121510732996704),(687,139103053652064),(688,121509793472608),(690,4612217498713587204125),(691,7121289988697903636524),(692,995415378107793505),(694,8707894637618642337836),(695,70126147047257543024222372),(696,869287647083921553),(699,6715376041886810030124),(700,98966247743540),(701,14765654112),(702,427414925790639929054189556803002207272983),(703,14765260896),(704,846777347407552660),(706,120960239009888),(710,114359947493469),(711,1139536611148349484),(712,95668317397088),(713,15369789542),(715,15235047526),(717,729669461565677652),(722,139103590375468),(725,8707894634869057962028),(730,1139536614571597868),(735,131407277252710),(737,131404995551334),(738,1071984269831225446),(739,1071984269830963302),(740,1044959371652808806),(741,1769972933713297474),(742,56826413392393993112879148),(743,128108474212454),(744,128108473950310),(745,128106594902118),(748,1387137825308483604),(749,1744448172930152388262226250842118),(752,6936800029963745132588),(755,195720251220004),(756,14020660528482165227565),(758,1711436585059000412),(760,563010432735248429),(765,8412580081103282741285),(768,14362542166),(770,846776246687924268),(771,1067479020399124524),(773,138554371768539),(774,1441187618846138397),(775,14020552418997270446125),(777,4612140932571649613856),(779,1648378493627318318),(781,828762947891437715),(782,16040444007),(784,15302066276),(793,563000534916046884),(795,208915598639163),(798,15532708014095745040434),(799,12214607926),(800,14631403719),(807,1139536614504243244),(818,9408884436961980653670),(828,262470491963644309505084358662),(829,9335083936124767092780),(833,14499438098204019703812),(835,824254399589310608),(837,7707625161601091249870353375412230),(838,1612349146651205702),(839,824258248618221716),(840,4612172462718655569965),(841,842266049990410284),(842,7121289991998116413584),(843,3547417),(844,846777897163448364),(846,1031432078149599276),(848,116012168396947),(849,105558753812525),(851,1657385141381111849),(853,8043627195683594068012),(855,71945804071840637702660987189910020102),(856,6936804533562298638380),(864,3252517),(865,139104060088364),(867,3252519),(869,14631403672),(873,3547433),(874,55314997764342644034043956),(875,815242248974598184),(876,3481901),(879,3416373),(880,3691421732),(882,564557484216872347705453346860),(883,900808995714924616),(887,208915598368813),(888,12215058486),(890,851279839670779948),(891,13423018056),(892,29015916919841163728584713),(893,6936818044362254655532),(899,8449351968767731204140),(900,963863239258193974),(901,3252549),(903,61662227405365094930120748),(904,1076465325107781728),(905,3514697),(908,14462540113055049785350),(910,3481969),(911,1072086601833347573243160272902),(918,815242252061605928),(920,1026909785281298532),(923,140203705983159),(924,3449189),(926,13422567508),(927,3383655),(929,963859390498111574),(932,11275083816),(935,9334908288042853114009),(938,89070240825428),(939,810737003167514676),(941,864780198695960640),(943,729666712316706840),(947,1134996176338190460),(954,8781695138458540515430),(955,14631403604),(959,262470491963644302907209203716),(965,1396149973036736534),(969,30829600855720030204313616),(975,1026913082406707240),(980,119997251088368065554128902),(982,118210789040281),(984,14647012061241271173124),(986,120409074065540),(987,7708107968794513469805570184945670),(992,29016544167688114276597769),(994,68723033874473),(1021,517280375533227853162701372656582060457988),(1023,292182865889313420883146276888),(1027,8782521062515531727418118790938648),(1040,113945870481970540329541638),(1054,8560320698774136848516),(1056,8782521062515716226389001617244184),(1060,68726724976695),(1069,109963243069492),(1071,119860459110452),(1076,7416487432919978786868),(1079,102266795630643),(1082,8449369985366539518054),(1084,562986241667588151),(1085,2028404381750012643538557139468292),(1097,68726255484964),(1098,828749752879448200),(1103,14020912673430140526628),(1107,119860459159610),(1109,121506571747412),(1110,119860459208768),(1120,1441187619047579689),(1122,119997251088368065889673222),(1124,1071984269093052518),(1125,1139514066260885532),(1126,1062975419899781222),(1134,109963377287222),(1137,69217755483002701450870947),(1141,563014831117393949),(1144,69217792390001097794855014),(1146,563009333827657764),(1148,138553096503420),(1150,9408681751338846199955),(1159,1703885825068828578299368362262532),(1162,4611983291740613484550),(1165,106114550341728),(1166,208915598581837),(1171,175926223028269),(1172,1441187618846335021),(1174,175926223028265),(1177,106115691372688),(1178,11274616857),(1184,68727664984172),(1185,208915598770235),(1186,3449141),(1187,139104060186805),(1189,864796144299327633),(1190,3547457),(1191,169328482099220),(1192,169328750534692),(1193,139103523274797),(1194,208915598680141),(1198,3383607),(1200,124259512311955),(1203,3416445),(1204,1441187618577834029),(1207,837738258087379028),(1208,169328750534676),(1209,563000534916046868),(1214,1603450798913003565),(1215,1387137825644060713),(1216,1711489362825265260),(1220,117661166641224),(1222,17114341559),(1223,3547445),(1226,3449143),(1229,1071982616738316390),(1230,3449209),(1231,855784546662293651),(1238,833265447134036008),(1240,7932955736791659724959),(1241,139102986444981),(1242,8412440461270913384512),(1243,837758600931737658),(1244,64875548483616),(1250,3407990),(1252,869298094323474579),(1253,846777897163366547),(1255,1711436585125978141),(1260,1031427681110368419),(1262,3416421),(1264,106114751733918),(1266,13134568225872584286281),(1270,1441187617906696224),(1275,8560194562796574277764),(1276,3080295),(1282,842270998262923327),(1283,64875548508192),(1284,968389382095683686),(1288,1139538264443166822),(1297,1062977070777794662),(1298,2531446),(1303,7084364964907732607040),(1314,14362542165),(1317,1031424932129874068),(1320,11585104753182225391642),(1322,139102986403949),(1337,35738087776301),(1338,9335097462318087569571),(1348,4612172442925231693872),(1349,125908175700070),(1350,562985691509088301),(1352,1031442525658071142),(1353,7932928714643804045465),(1354,1387141124380270633),(1357,119859250946199),(1361,1062975417483559014),(1367,869299193969549478),(1368,175926222856224),(1369,531460494318739497),(1370,139104060137653),(1372,11363649243207575085076),(1373,1441187618846335024),(1376,83566440718357),(1377,139102986395829),(1380,59380540940324),(1381,7010587004609315938406),(1382,7464194158209324258287834796113936),(1383,3080247),(1386,97867407704196),(1387,563009333223882800),(1388,563017030879019056),(1390,169328482099236),(1392,119860459126838),(1393,118210788843673),(1395,1657385140911210513),(1401,1396220899052937269),(1406,8560226109437798326425),(1414,17114292407),(1415,2398315447853504561184),(1418,208915598639149),(1420,62870636635070971071570060),(1422,68727396466780),(1427,108314177724548),(1429,30240126902313),(1431,1387138925357015081),(1432,1031424932129742981),(1436,14429659283),(1437,7416419872882147139732),(1438,109963645722682),(1439,3691421716),(1440,68727396409436),(1441,118210990096486),(1445,109964048375872),(1446,14631403698),(1449,14362787959),(1460,855787295844049043),(1461,105563317510208),(1462,8412471985915394564120),(1463,46732935602205),(1479,58035376132517817715196052),(1481,1139514621720789020),(1485,1441205211435089949),(1489,846779546632364180),(1493,732949363068065809792615391240),(1496,16912679036),(1500,35738289102896),(1501,1062975419631042662),(1502,99517815881782),(1505,7896021708000048857174),(1510,1071984266945257574),(1513,96725650673923516201844767),(1514,1333126515751460900),(1517,124259512262803),(1520,1878069770264682516),(1522,70126036357782601903390822),(1526,563017030543646756),(1527,233653469315120),(1540,1441205211435032607),(1541,1135009372893569078),(1542,8449478083853298245780),(1543,1031433177661751398),(1545,9335083931726721204393),(1546,69218936178212807294337126),(1553,16980222140),(1557,9335047908977753456668),(1559,8412553066102185599013),(1563,869295345544495252),(1566,855786745887121574),(1570,25502392427),(1575,114861087508179586625798212),(1576,13135468948546837192740),(1582,1603350193599184932),(1586,6789194545579271716903),(1587,208915598680155),(1588,1711436585126076507),(1589,208915598762085),(1590,175934678769712),(1599,125358956970084),(1600,968384433085423718),(1603,574467049787519346391219757221),(1605,119989614136321549866778630),(1606,851279843697311788),(1618,175926222757905),(1628,824257699868868660),(1634,208915598860396),(1635,162738995732487),(1637,529895163116881708804236935254),(1639,70126146975193350909665413),(1640,9335119975916029411356),(1641,982944340424173133789904551940),(1643,7121298996998347890838),(1649,169330495365139),(1654,70126146975196649444515973),(1655,1135037411917013169),(1660,13577938670708035428397),(1661,1031433178601300070),(1663,2398342472200383283220),(1665,815249400431583365),(1667,119988322805682997972582406),(1677,119860459274312),(1679,139103052660764),(1683,7932928714643803938964),(1684,1148520721598955670),(1687,207262304419881),(1689,237708969987889299084955287558),(1690,1638425),(1694,563017031013466160),(1696,1139513522411446436),(1702,175926222970927),(1706,35738087776304),(1707,1031432078150107238),(1711,68726255165485),(1714,1245281),(1715,1031423831544315944),(1716,11806208975237772714001),(1717,109961364021272),(1725,1387155418165714973),(1730,463904850171043881),(1733,6715430087282637553718),(1738,1148520721666203814),(1739,828761848245592211),(1753,61662227409873643769143380),(1754,1139536613564973213),(1756,6678482553739794333720),(1762,208915598630997),(1765,9297974257601974780028),(1773,195720318328899),(1775,130307430383661),(1778,1031440325292630162),(1781,3080245),(1785,1441256888481456169),(1793,968378385771700377),(1804,1333121018059104294),(1813,7084410014100092207265),(1825,1878069770868596777),(1826,1711436584656003117),(1827,68727664902199),(1832,68726255165476),(1834,1441205211434975261),(1837,61146678561387988617476065163821121542),(1848,68726255165481),(1849,3959857172),(1857,1657393387718156329),(1858,11437841578103627202582),(1873,1148520721599021159),(1879,68727664984165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c18284b10ca1 0x191419f81e28053 0xad43aa804b007f 0x18440148825044e) (w 0x105c54887750472 0x2c00885cf0b26 0x131464385ac8053 0x173c2c988cd08ba)) (q (w 0x1ddc27d803e8093 0x170c12487550092 0x2c2c98227082e 0x147c2c2403f8022) (w 0x122c140831b017a 0x1d542d68693091a 0x191427d853b10ea 0x23fc20b80330f6a))) (q (q (w 0x89c2e786650052 0xfc60780110b26 0x1f7a014c00f0016 0xf0c262812b15fa) (w 0x3c26988cd08ba 0xfe00580110b9e 0x1d5427d836d0065 0xfc3bb802908aa)) (q (w 0x442e78593044e 0x2bcc43e40298016 0xfe39b85c70cfa 0x8640ef8a05124d) (w 0x17945dd8a230072 0x5d401f86110c4e 0x257418280110b9e 0x1c743b6894d0ec2)))) (q (q (q (w 0xa441286510ed2 0x2c2c9896100a6 0x11841344039801e 0xe418f87b512fe) (w 0x2c00885cf0b26 0x2094328876d131e 0x241a01cc0530052 0x2eec2f283151286)) (q (w 0x2c54a895103da 0x259c3b6898f0022 0xa441286510ec6 0x5dc5dd403f80a6) (w 0x181c46687768093 0x12411682190eaa 0xb5405387928093 0x2cac13383250312))) (q (q (w 0x25fc1d9892713da 0x225c01c804903f2 0x25344c786d3007e 0x209418286510eda) (w 0x14c008800b0052 0xa60ba82888023 0x124a01cc3bf0001 0x34cc31440118022)) (q (w 0x1d4c015842312d2 0x110a015c5f90e02 0x1d541e180830172 0xa2c1ea8b690eee) (w 0xfe204810305be 0xb7c01f8b690e0d 0x210201fc4090206 0xb7c000404985f6))))) (q (q (q (q (w 0x3c58680328097 0x341c267801e80f3 0x25744a6898f0da6 0x1db41f683eb018e) (w 0x1b841a58b3f0ec2 0x230c3d786511b0a 0x1e443e80110c8e 0x12b200fc493104a)) (q (w 0xf1c465408381c2 0x940f980830002 0x140459f8a070dc2 0x2c342d2887d0d46) (w 0x2c46187af082e 0x3c01980110c8e 0xfac041409d8926 0x23a012c02503e6))) (q (q (w 0x241c00888c30f5e 0x22ac0d04083813a 0x1d5404085cd036e 0xf8c16f810316d2) (w 0x2cfc026800101ba 0x20c11089f91042 0x4400588c30f5e 0x241c249801f0066)) (q (w 0x166c3874083813a 0x102419b800b007e 0x3c019808310fa 0x2d4055846c807f) (w 0x75c0ed82cb0b72 0x1ebc3d8820d06ce 0x97432385991186 0x188c21140a38d82)))) (q (q (q (w 0x19842db84050e32 0x23f431c863b0fbe 0x3ac3aa8241068e 0x1ea4051801b0006) (w 0x1edc26a85cb0d8e 0xfc00082d30a92 0x97401986470016 0x3c041887d003e)) (q (w 0x1cfc3d788c3011e 0x1db44c7894d0ec2 0x27e43b18967188a 0x124c04e89070022) (w 0xcdc14888e28007 0x845f0401b8442 0x99406f80011582 0xe140ca81070fbe))) (q (q (w 0x3c2048d951a52 0x1db434b898f0442 0x27e43b18967188a 0x6c00183c30966) (w 0xcc00f808310fa 0x44461808f0016 0x27448387af0926 0xc1258ea28007)) (q (w 0x20c43e801f0022 0x3a001c00f0066 0x1abc3b6401b961a 0x361456783ed07d6) (w 0x230c3d78820803f 0x1cf2010c07910fa 0xc542da831307f6 0x20940058021120e)))))) (q (q (q (q (q (w 0x230c00881a9003e 0x25345cd83e30f5e 0x44c78add03da 0x21f40018acf10c2) (w 0x334c179401f80f2 0x2b7407080eb003e 0x263c72a8c09129e 0x21f44308001129a)) (q (w 0x1ebc461800300f2 0x7c3b689f8803f 0x3024049401f8022 0x241c4aa8c4518ce) (w 0x1d8411f88c30f5e 0x1d8c4b3876d129a 0x21f4001801113f2 0x543aa402180f2))) (q (q (w 0xb7c291864f1b6a 0x70c6d940338206 0x14cc49387df07c6 0x8401983c71b6a) (w 0x7c4fc876d129a 0x7400180110016 0x149c001c41703c6 0x1ec10f82c68017)) (q (w 0xd8a008c099046e 0x12643ca401f87ca 0x3a010c0410086 0xb041b94033931a) (w 0xfe1bd832f155e 0x10607580e10efd 0x27c021c05d001d 0x14bc005812080bb)))) (q (q (q (w 0x14bc00140798006 0x20e30881a280f7 0x26a047c1b70001 0x2a3443d40938dbe) (w 0x14242394099803e 0x15f204dc00919f6 0x250c1b285390bee 0xf9432b863314a2)) (q (w 0xaac4ae832100a6 0x2b744a287790dba 0x29423d842a813b 0x249c1518b0f07da) (w 0x1b64190807b0602 0x1c046a687790dc6 0x2942051cadd128a 0xaac04c83650196))) (q (q (w 0xf94190805312ba 0x26541b240998cae 0x10745e981870de6 0x195c04c86fd05ca) (w 0xc8403d805307ca 0xd94487894e8133 0x1bfc4ae86df02ba 0x14c0f989270dfa)) (q (w 0x12da052c32100f6 0x18b40cf80ab88ae 0xc044dc89e50b3a 0x2ee2056c5890bea) (w 0x157c1a040b58602 0x205a05cc6690a22 0x20bc3c4881b06de 0x31e00188ae817b))))) (q (q (q (q (w 0x26ca065c2bf0acd 0xc4c37d40df8ab2 0x3ae2f2827e81c3 0x1aaa058c5930161) (w 0xe2c01b40f1867a 0x40e1c588f0806f 0x135a095c6430675 0x14240c241458432)) (q (w 0x34e1e680d28297 0x30200fc329003d 0x26c03640c186d6 0x56617e85f080db) (w 0x422024c07b0091 0xffc00741098bd6 0x5ee1fc800e82ef 0x3a0c0c411001d))) (q (q (w 0x10040074185881e 0x63e201800e830f 0x3a0cac40d001d 0x554000400f8816) (w 0x54e0a9800082ab 0x20abc1570001 0x3dc00040fb81f6 0x3ce079800081ef)) (q (w 0x20cbc3cb0001 0xf6400041a187a6 0x6ce1dc80008353 0x20dbc3c70001) (w 0x6fc00041c18382 0x70e0e28000837f 0x207fc0ff0001 0x20400040f981f2)))) (q (q (q (w 0x1f603e80008103 0x20dac1b50001 0x158400041c58ab6 0x71e0e3800083ab) (w 0x20ebc3c50001 0x5f400041db85ba 0x5fe0bf800082fb 0x222000c1790001)) (q (w 0x58c080408982c6 0x5e60b185688203 0x6aa0b1c1630741 0x77e38e86250c22) (w 0x78e07c80f30eb5 0x2e4c3368c231855 0x6ac2a081ac841b 0x4360d2810c8423))) (q (q (w 0x71c10fc4f10185 0x184040815f013e 0x55c11b80f10eb6 0x186025815302aa) (w 0x19c278807d0185 0x8b60eb866a82bf 0x8fe02f80f90291 0x36632280d90759)) (q (w 0x68a120c5bf0355 0xbc4632424784ea 0x3c40ab83b084b7 0x16a20abc04b0522) (w 0x97e2f285f90442 0x412130c51b018d 0x984458811d1686 0x41459f8870820b))))))) (q (q (q (q (q (q (w 0x22d40eb83ee820b 0x91208ec1ff03f2 0x16d408583b317aa 0x149c06341f98ce2) (w 0x19440498762848b 0x2043ad409380a6 0x55445a897d02ae 0x1b140be818303f2)) (q (w 0xc844458683036e 0xd1418f8323064a 0x263c36989dd0e3a 0x19443b687630ed2) (w 0x47402988a50f3a 0x21404988b9019a 0x3b407780e3048a 0x1e7408280dd018e))) (q (q (w 0x14bc06340e3914a 0x38c08ec7d3020b 0x5fe03e817e81c7 0x10ea0fcc3c10519) (w 0x79a132c38d0382 0x61c04f41e78b2e 0x18e0318187831e 0x404257821b0585)) (q (w 0x9ee29588e684d3 0x22d213fcd351ad5 0x2062140c883053a 0xcdc44140e381c6) (w 0x6de0db866c850b 0x112a0dcc31d0371 0x2ec2144c4f9044e 0x241a145c91f025a)))) (q (q (q (w 0x239c14589110a36 0x3e40c1428b905e 0x2894093428d8102 0x146c488412780a6) (w 0xa8e1e48318853b 0xb0619f833d0ead 0xb0e3c8885706dd 0x214c1618cb910a1)) (q (w 0x2a3444142c18582 0x233c1b788828587 0x3ec1ae42cb923e 0xb462938906859f) (w 0x19243258009110d 0xb5603e809e85a7 0xb7602581530759 0x19b4611824318fd))) (q (q (w 0xb7e07d86208487 0xec2171c6c3123d 0xef41588c7f02b6 0xcc41f0822905c6) (w 0x1db44a68abb113a 0x220c32583db0ca2 0xe2c41583050b02 0x188448f83d70dca)) (q (w 0x3c414881f882b7 0x1db44a68abb113a 0x20ac32583050ca2 0x1a641bf838b1106) (w 0x188407e80f50e62 0x56e48f83d702b6 0x233c3dd808702ad 0x7e6325833102b6))))) (q (q (q (q (w 0x25340aa8c6d0759 0xc14328876d1042 0x1cc407a83e10dae 0x233c3dd822903f2) (w 0x192c187833102b6 0xa460ca82dc83f3 0x1cc20fcc1f90c41 0x9d435884bd133e)) (q (w 0xc3c0fc888306fe 0x380c15641f98c42 0xac63108003055b 0x2534099892d1055) (w 0xc2a986370efa 0x50a16ec3e30c42 0x1ac4000873101aa 0x76c16f807d037e))) (q (q (w 0x6040c2809f05ba 0x56c0fc889d0562 0xd72158c62106fe 0xab2171c1db05be) (w 0xac410b82e305ba 0x1884001815b06fe 0x227416581f9113a 0x56c32d87bb03f2)) (q (w 0x227419782c282b7 0x6a448f815b0662 0xcd4398822306ba 0x1ec3f2838b0666) (w 0xa0441541f985be 0x56c20b832f03f2 0x11c0c281e083f3 0xac611f81490466)))) (q (q (q (w 0x6fc04f81850321 0xebc12980468323 0xdc20dfc37f0c36 0xe413a83ab08fe) (w 0x6160c2837084a7 0x2434158864905f1 0xbec0fc8d270d1e 0x56c140806f06fe)) (q (w 0xb0e20b82df1056 0x7e469385211219 0xb7c0ad828106fe 0x20ac16188e5082e) (w 0x227401c83568587 0x7e416f815b151a 0xd5a165c2c30716 0x1cc216ec91f0352))) (q (q (w 0xd646818213039a 0x84c39841cd8716 0x73444142138446 0xb0c1c582dd0596) (w 0x73631082df03f2 0xa0fcc27506e5 0x3f40b942238a36 0x26744fc82510e62)) (q (w 0x1541f188c10e02 0x247018a931056 0xcbc0ad8223121a 0x220a02ac62106fe) (w 0x1560ad805514e6 0xe2c6a089cb0425 0x9d43a742138782 0x2274109882b0502)))))) (q (q (q (q (q (w 0x105c310815b00aa 0xa0413a82ac80ab 0xc20b862102b6 0x20ac09980028427) (w 0x2ba111c6210426 0x14ac4fc88e51a06 0x20ac19886211042 0x220c28d890d0426)) (q (w 0xc02a891f0446 0x84e3dd88cf039a 0x18341b2814d0bb5 0xca428d8a511576) (w 0x195c297864b07ca 0x380c6f9882a829b 0x220c310890d0012 0xaac3be894d029a))) (q (q (w 0x154c307877312ba 0x15448f8213113a 0x1eec0ad81cd0006 0x31fa02ac0030a36) (w 0x19ac0a6cc230532 0x26cc611817882b7 0x7364a383cd0532 0x61a109c317030d)) (q (w 0x5dc01f422385ee 0xab601988b4807f 0x54e34a8153013d 0x31fa161c0810e61) (w 0x10a165c1c503aa 0x73c09e42dd8662 0x15445a8389032e 0x4f617587e501f6)))) (q (q (q (w 0x15445a838904e1 0x10ea138c2eb0fca 0x1db4369826705e2 0xd740f681cf159e) (w 0x22d4166882b0712 0x13c17587e500aa 0x1604441404f84e2 0x13e17587e5009e)) (q (w 0x1cc449981e1186d 0x239408a806500be 0x243429081430292 0x1f940e7838902e6) (w 0x17e02a88b505d6 0x227402f88491105 0x13c15f83b50bf2 0x1942027c055116a))) (q (q (w 0x1f9402a88b50592 0xafc34c405f85d6 0x22d41c48967162a 0x3f407a873100aa) (w 0x1f9402789030aa6 0x17a027c13d05d6 0x240a027c04f0ec6 0x13e027805f8a4e)) (q (w 0x13c48f83cd02b5 0x31fa09ec055116a 0x17c06f83cd028e 0x13c48f8055116a) (w 0x1564334404f827a 0x149c2af405580be 0x15602a8c7f0cd2 0x14ac0e7828311c9))))) (q (q (q (q (w 0x4f62af852f0fca 0x6b202ac0551205 0x61c21b415b830e 0x7862ac837882e7) (w 0x15a138c4870599 0x31fa02bc055029a 0x1542438299027a 0x240c293890300ae)) (q (w 0x15e0eb824280ab 0x184414f8a550c4d 0x1c7444e82470626 0xa943b48e731106) (w 0x22d40298651060a 0x13c43380ed00aa 0x13c150413d80ae 0x1874565414d80ae))) (q (q (w 0xcdc13a824707be 0x1f94189814d1106 0x20ac02a88b500f6 0x39cc44e413d827a) (w 0x15c43380ed027a 0x22d40058903009e 0x34cc5f7405780aa 0x281c1f583ed0ed2)) (q (w 0x1ec029804d159e 0x536042857e827b 0x22d403d87e5019a 0x94370424380aa) (w 0x14c503804d167e 0xc0443388cf0f76 0x15445a804f00ae 0x6c44140258486)))) (q (q (q (w 0x196433c4243804a 0x13a469985eb0212 0x18ac31388e509c6 0x68c1c286111676) (w 0xfa4415820303e6 0x25fc4a883e307ce 0x25344c7871d124e 0x1db43b480dd0556)) (q (w 0x1944739819d0ec2 0x14c46787bb140e 0x15c180807b0fca 0x219c121889d0646) (w 0x22d40128883009e 0x15445a800b00aa 0x24b409b86fe804b 0x151c155857c80ab))) (q (q (w 0x25c467f89730dba 0xb9c04c85f701de 0x195c1918055013a 0xa1202ac3e500f6) (w 0xc344158153055e 0x5ec21b831105ee 0x9448f804f10ce 0x31448188b50046)) (q (w 0xfdc4154057916a 0x219c46787bb04c6 0x22d4012891f009e 0x31402b889d1206) (w 0x1344414057916a 0x219c46787bb04ea 0x15204cc3e3009e 0x9448f88cf0f76)))))))) (q (q (q (q (q (q (q (w 0x276001804f10ce 0xfdc077c1331055 0x1ec3f288cf0f76 0x9448f804f10ce) (w 0x26444e809d1106 0x55416140998006 0x426025817d0306 0x34606880f90e61)) (q (w 0x12f406882cb0211 0x1f92068c0850096 0x220c1fb807b01de 0x264068889d013a) (w 0x247c46787bb0006 0x15c03d87e5004a 0x37aa001c04f10ce 0x88c21a40579a5e))) (q (q (w 0x240c29380028133 0xe3459d80ba8007 0x9448f82af1056 0x240c02788671106) (w 0xb3204ec8b50382 0xabc41585e90366 0x253c4a28779116a 0x9448f800301ba)) (q (w 0x220c04e804f10ce 0x6943c5409d9206 0x23940348141020e 0x20ac0ae852b0dd6) (w 0x233c3dd80850502 0x220c012891f0006 0x105c481804f10ce 0x184401540bb813a)))) (q (q (q (w 0x249c1f183ed0346 0x247c46787bb0602 0x253c4a28701004a 0x27402f80bb01ba) (w 0x220c02788670006 0x3142bf402b8252 0xae015862080bf 0x13c43387c51055)) (q (w 0xe0018025123e 0xc01581330c41 0x9dc6f540039206 0x247c46787bb0057) (w 0xc0278867004a 0x8f42c8409d9056 0x233c3dd80868177 0x9448f800300a6))) (q (q (w 0x61a068c04f10ce 0xe344da84390ae2 0x219c06e80e50fca 0x22d404e8003009e) (w 0x22d404e8311167e 0x396027886701a2 0x247a077c5f904d5 0x219c001802505b6)) (q (w 0x39644180e5009e 0x1f94004851b1205 0x426072809d00f6 0xab20a9c2751879) (w 0x220a072c0e50212 0x1f9403f88b501a2 0x27407288b500f6 0xedc475889c80ff))))) (q (q (q (q (w 0x14cc3f282cd00a6 0x219c001809d01ca 0x1c0278025123e 0x247c02785330fca) (w 0x1fc04e80e5004a 0x7140ea800c8007 0x960ca809e800f 0x189c0c482d70df1)) (q (w 0x1d442118e1904ce 0x390c14b86ff0d9a 0x13e17d81fb0bfe 0x1fe4a688070845) (w 0x27640c8e710005 0xd7408a82170eb5 0x3461bf81190d62 0xcc416e829105a9))) (q (q (w 0x195c2a1888b0306 0x1d8c4b38e470cce 0x17cc0688871159e 0x21540ed80fb0006) (w 0xa9a04ec09d010a 0x2542a187530a32 0x17ec00180851126 0x216a04ec819013a)) (q (w 0x27a068c0031ce2 0x2244072c2dd0522 0x1f404084cb0a56 0x150c3bc81831286) (w 0x76c2f98893012a 0x2a241f088908213 0xd741bf852b10ee 0x3ec0ed810903da)))) (q (q (q (w 0xc2f9830501a2 0x1d4c28c862c81a3 0xc1444980950a86 0x192436a40958be6) (w 0x217a0cac2b70213 0x39c40cec1c503aa 0x10c02341b38006 0xb0461781490522)) (q (w 0x39c41af8a89071e 0x52600185f3060a 0x7ce09d81550ead 0x195c15b81091281) (w 0x52442881f310a6 0x6cc0c1817d0102 0x17cc04e8e71010a 0x3aba084c4790006))) (q (q (w 0x195c4288149832a 0x17cc025885310f2 0x30ba0cace7110ae 0x39c454482c102ae) (w 0x55e00185f3060a 0x4ec42986570291 0x3cc3ab815710a2 0x2540ca810901f2)) (q (w 0x11e400185f31ce2 0x3e6042809d01a2 0x197c31c8e850345 0x1f408381830a86) (w 0xa44023809f0282 0x76c042833105ba 0x2a4181410981f6 0x1c8c3a284eb0c2e)))))) (q (q (q (q (q (w 0x18e432a83990b96 0x313c2f6865f08ae 0x17cc31686271bb6 0x18b4270858d060a) (w 0x1b4c4ee89670e3a 0x1db43b1876912ba 0xc14567864b0ec2 0x2a604284790be6)) (q (w 0xdfc0e281d515c1 0x50607d81db06ba 0x2b62072c1db01c9 0x2ef40728c0b0a32) (w 0x5040c1807d0102 0x7b41ae837f0152 0x3e407d81db012a 0x21418285f301a2))) (q (q (w 0x256001809d0cb6 0x254054c52b103d 0x263c4b387fa81a3 0x1db43b185510ca6) (w 0x8243288b1d1282 0x204c0298e5103ee 0x60a07cc7891036 0x167c03e86351302)) (q (w 0xcc44ee896701ca 0x196c56780bd0ec6 0x6fc396414183b6 0x20541bf806f06ba) (w 0x76c07d8ac90282 0x42421380c28283 0xa44023807d09e2 0x3944ae89670e3a)))) (q (q (q (w 0x1d8c3b4833105ba 0x2b3c32580bd0ec2 0x7b41ae837f102a 0x3e407d81db0282) (w 0x3443cf865b010a 0x31c04e8003012a 0x1bc158835c808f 0x17fc47a881506fe)) (q (w 0x357c40980c901f6 0x396c07340958006 0xfb44a689670e3a 0x1db43b187691372) (w 0x2054567864b016a 0x2540f6835d06fe 0x214180852b103e 0x3ec3c4881b0bfe))) (q (q (w 0x13c6af88130192 0xc094809d008e 0x5b42bf4047818e 0x8f404f4095810a) (w 0x11e0238094813b 0x1a9a05ec3050ffd 0x640d584e10c22 0x346023811c8187)) (q (w 0x1944567805b0de1 0x7140ea86ca8213 0x52607f84a88283 0x4ec0bf8183019e) (w 0x39403e81c70282 0x259c4a187d10662 0x1f340ed81090ec6 0x4845d885f31ce2))))) (q (q (q (q (w 0x4843f440cf8a5e 0x11c06780c68213 0x4bc13340cf8006 0x390c37f86cd13da) (w 0x13e17d81fb009e 0x33c02781050211 0x13e06880470006 0x13c067c9350f91)) (q (w 0x1e740154047808e 0x6b2027c855114a 0x3460d5857f0e22 0x50645c812f88ea) (w 0x4140904157809e 0x13e02788b902ae 0x139416e80250359 0x17ec454888b0dea))) (q (q (w 0x13c449852b0336 0x31c02385530006 0x9440608170804b 0x380c3d68a2f0302) (w 0xcbc1bf8a931a4e 0x11c027802510e2 0x13e28d88b0804b 0x9608e80c7004a)) (q (w 0x31c097852f0241 0x27a012c0251172 0x6b4272823d0302 0x146c43140c18356) (w 0x167416c80aa825f 0x1b4c39c892d198e 0x1df43bc8d3d129a 0x69c0cf862f0c62)))) (q (q (q (w 0x184c58e866715ae 0x154c29583050be6 0x1c0c38e80c28157 0xf8c176841b0b22) (w 0x9418281ab035a 0x14bc05581088187 0x11c00180c70186 0x17f458e4025804a)) (q (w 0x206c48a40ab8aaa 0x52c41340c38f12 0x207c2b280f90c92 0x205440d852b0be6) (w 0xd9a061c0030186 0x31ac3bf8041064e 0x259c0fb82090a92 0x19440558763074e))) (q (q (w 0x11c06180c68083 0x19b2055c0251032 0x30e064814702a2 0x19443b681a50e3d) (w 0x20bc061881300a6 0x1e2440d80470156 0x33c00180251032 0x52c40a40ab804a)) (q (w 0x1924325881f104e 0x1a4458e852b1026 0x31c49a85530f92 0x2ac2ff8025008e) (w 0x3244a940478006 0x11c417803b1026 0x960558003004a 0x2dac04281e302f9))))))) (q (q (q (q (q (q (w 0x222c025813b00c2 0x19443b189671286 0x196c42a81af00a6 0x2cea023c5f3018e) (w 0x97404280fb135a 0x22a40238b6b00c3 0x31c01280030a56 0x2ae19880e4808f)) (q (w 0x97428d8113029d 0xc2958b6b114a 0x11e0638047004a 0x30e324864b029d) (w 0x102072c24b0309 0x11c0a0404180a6 0x2152023c0c716d6 0x14ac45480611abe))) (q (q (w 0x14ac2b240618006 0x11c452800300c2 0x186012825d0186 0x38ac209819904f1) (w 0x30e0d581ad05da 0x11d433481390af5 0x31c02380611172 0xdc57182e0808f)) (q (w 0x2bc23888c9050e 0xa3a01bc0690ba6 0x157c1768e2b1296 0x18606881ab035a) (w 0x26c2023c0470239 0x322c17440f98302 0x338c6288eaf123a 0x263c3b0895d0042)))) (q (q (q (w 0x27746ed89670eda 0x44e2f986510ec6 0x27c03e84f11631 0x2141488043046e) (w 0x44c09740438096 0x76c167413996a6 0x51e10e838b0283 0x2504645855105d1)) (q (w 0x27746ed8c51163a 0x1db44c78ce30ec6 0xa4402e414b8ca2 0x51c09c405d8096) (w 0x4e42a98b408273 0x2d4c5a0413996a6 0x96c00f414f8aa6 0xa7200fc8a11aaa))) (q (q (w 0x17cc0a541398272 0x31c09981388297 0x71c183815e8273 0x98430040ab8156) (w 0x2d0209cc13902a3 0x51c2bf81670a86 0xe2c01b4147810a 0x19444fc8167006f)) (q (w 0x2674567857710ee 0x51c2a986670ef2 0x17cc59c85090012 0x51e09c80c70a56) (w 0x1a4272818b003d 0x8741c5852b11ce 0x257404a839d10d6 0xb4c56787610eda))))) (q (q (q (q (w 0x2444388d30f7e 0x4e406381470a12 0x7e0018025008e 0x1f3413f80ab0fa1) (w 0x424089891506de 0x1f3c32587810faa 0x1f3204ac0c70a5e 0x2ae29787810296)) (q (w 0x113c2dc846b0375 0x9f42c4859d0472 0x19c0f2873f0e72 0x199c13f87730ef2) (w 0x2ac1be85f30aa6 0x44e297810900b6 0x4ec0ea816102fd 0x3dc305875f072a))) (q (q (w 0x1f42f082c701fe 0x27c08981db011e 0xdf407c80e5046e 0x424055821d065e) (w 0x9409c809500b6 0x11c063852f0006 0xe41ae401f803e 0x2ae2958988812b)) (q (w 0x53c04280fb1676 0x4cc01d81690716 0x5a207fc0250006 0x3fc14e41138076) (w 0x21407d8b3a81ff 0x35a40cf8acc8273 0x11ac1f185b9083e 0x115c30882070346)))) (q (q (q (w 0x1ce438e859d19f2 0x1de43bd873f129a 0x2c5456b87730efa 0xc2c485ff0602) (w 0x2408941478aa6 0x3ec04a41138a12 0xdbc48a81ed1122 0x21dc3d388bd11ea)) (q (w 0xdc3238146812b 0x1de44ce8acf1b16 0x1a409c8553162a 0x2ce42848009012a) (w 0x3fc089838b0bfe 0xc023852b004a 0x353465280ac812b 0x277438e8139006e))) (q (q (w 0x1da41c58dcb129a 0x2b3c0b4876d0ec6 0x221c29588e70076 0x2ce404a82d30f7e) (w 0xc07f85090012 0x7c0638047004a 0x8c204ac151006f 0x1f3c3258b410a06)) (q (w 0x1c92056c52f0212 0x13ac0fa863d065a 0x2fb422b845909fe 0x195c0ee8ad70ef2) (w 0x16143e885431c8a 0x1e043ea808f04a6 0x16c084852b0bfe 0xc042c4832f0a5e)))))) (q (q (q (q (q (w 0x13c40f28067028e 0x3e46dc809f0142 0xcbc1be811f01ca 0x1bdc04a80ad00b6) (w 0x72408487cd0a56 0x94001801f006e 0x7e02380c70a5e 0x12f404081550e85)) (q (w 0xf8c44c818302fa 0x75c04280cd01ba 0x35ec59f804d00e2 0x14bc090887f118e) (w 0x2574010876d131e 0x146c5a986510ec2 0x1ac44e58cca806f 0x146c43183d70716))) (q (q (w 0x7c2978121006e 0xde0128047018e 0x1db43ca88730e3d 0x14c0768651167e) (w 0x3c40088756812b 0x18426d831301c2 0x3442af85591672 0x6b417685910032)) (q (w 0x1a3443440118356 0x30c571838b08d6 0x44272818b013e 0x1cfc38e86250bca) (w 0x184428487610ed2 0xbb42c8801909c2 0x30a008c1ab035a 0x137c42880610716)))) (q (q (q (w 0x2540088acf00c3 0x6b406883e3019a 0x31c2978121006e 0x9400f80470006) (w 0x31c29781210266 0x2f0a008c025003e 0xe2c1e08d411396 0xde28d88631132)) (q (w 0x2b3c3b6894d1252 0x25601d852f0242 0x48404a851b0e11 0x4402380c70a5e) (w 0x256012801f0006 0x6b41f180b500c1 0xec04a85090012 0x14bc00f81210022))) (q (q (w 0x11c0128003018e 0x460bd82348013 0x241c295808d11cd 0x8c21b401f830e) (w 0x23469a4025818a 0x10cc0de82e0808f 0x77c3bd4061886a 0x642a184e10cce)) (q (w 0x74400185f3017e 0x660d68009030e 0x7a012c3110049 0x660d680090032) (w 0x7e0f080750681 0xe2400c842d02f6 0x112c09140758012 0x19040e9800d002a))))) (q (q (q (q (w 0x308c28d8ddf09ba 0x37c4a389b3003a 0x63c21280750722 0xcc0d680190012) (w 0x11c09040158012 0x61c00a8019071a 0x6200ac1ad0012 0x5421d82f712a6)) (q (w 0x1d6004818703a2 0x2403a80610345 0x146c4134015802a 0xeec00f812080c3) (w 0x61c2148047079a 0x64004801502ee 0x562938009835a 0x3dc0a44019818e))) (q (q (w 0x11e07d8580803f 0x75c3358cd10cd9 0x4ec00f83e080eb 0x25627b8a08811b) (w 0x3e1d8800f0525 0x68421a821304c9 0x218204fc1c1071a 0x2410580a18a4e)) (q (w 0x149c00e40ad8006 0x2b600480ad016b 0x61a05fc1a10869 0x30e219843b0386) (w 0x2fe0c381b5017d 0x2cec44a89e10371 0xaf2068c0690ba6 0xec001402f805e)))) (q (q (q (w 0x1d4c2b98e828077 0x3860fd84d11126 0xee01d80a10011 0x34407e80af11fd) (w 0x147c293873d070e 0x64056803b0012 0x380a056c0091aca 0x2b43a440af82ee)) (q (w 0x14f454d40ad8012 0xc409f81830002 0xd741998233005a 0x70407d83571746) (w 0x22000c389032e 0xb601d8019039a 0x97401d80010031 0x60048d65015a))) (q (q (w 0x4004802d05a1 0xb60cb803e8003 0x2405680e10001 0x27c03a40018006) (w 0x246b280190002 0x1f415d81728063 0x347c011866f0306 0x218443e8ab901ba)) (q (w 0x19443b6898f002a 0xc0e0836102ce 0xee01880190002 0x30c17b80bf0899) (w 0xcc1c8403f8046 0xc412e803b007e 0x992018c0010032 0xb4201dc0230622))))))))) (q (q (q (q (q (q (q (q (w 0x22018c0090062 0x6400082710e92 0x641628126807f 0x240508003007e) (w 0xb440048d650062 0x149c07540318012 0x400c8009128e 0x2cc05b818c807f)) (q (w 0x5ac21d817b030e 0x8741888387057e 0x30c0e0809880eb 0xafc34c810e80fb) (w 0x2204cc0cb0712 0xc6018803f05a2 0x1f406183110f91 0x8c017403f8046))) (q (q (w 0x1e7c4a1881702f6 0x1d8c3b489670e3a 0x46c0e080530ca2 0xc40008019071a) (w 0x6401f80150fbe 0x14c5a040158002 0xc00480a10a9e 0x1f200ac0150062)) (q (w 0x14c422d40238046 0x13541a4870b004e 0x167c634854d0c76 0x317444985e7088a) (w 0x263c0ff85270be6 0x1d8c4b389dd0eda 0x641c181670ca2 0xc01880150012)))) (q (q (q (w 0x2d042a58860804f 0x641c18167004e 0x9e00180310012 0xbdc0e180db0fbd) (w 0x25443e8833700ba 0x104328876d131e 0x1e045b6839100a6 0x105c01387cd0faa)) (q (w 0xc412e80010032 0x9ba013c0150006 0x153c44f40238046 0x1d8c4c789670046) (w 0x14c0ff86510eda 0xc00a80270142 0xc400080190012 0x7ca00ac0090a66))) (q (q (w 0x8e0c1817d0102 0x150c0be80d50ea9 0x7b410b81431126 0x32c07d81410382) (w 0xafc00180310712 0x149c00c8001002a 0x9e0048d650012 0xbe47f80af10f9)) (q (w 0x225c3aa817b0979 0x23ac0f6835d01ea 0x147c017864b1126 0xe242a782bf0a4e) (w 0x240138d650196 0x400a80030062 0x136c2c240018032 0x21441c482a88007))))) (q (q (q (q (w 0x5643887cf0013 0x214a00cc5990001 0x18c21c4027858a 0x884188838d050e) (w 0x2017c0010ba2 0x894000403188ba 0x1062d88000807f 0x202ec5af0001)) (q (w 0x180c00040638b4e 0x2061e1800080fb 0x204fc21b0001 0x85400040ad845e) (w 0x2ce2d68000815f 0x205bcc130001 0x29d400040bf981a 0x32e67680008187))) (q (q (w 0x2068c9d90001 0x20f400040d589de 0x3866b3800081b7 0x202cc0590001) (w 0x379400040e59496 0x3e66ab800081d7 0x207eca910001 0x173c00040ff982a)) (q (w 0x44e5dd8000821f 0x208dca110001 0x288c000411f8ade 0x49e2c980008247) (w 0x2099caa30001 0x174400041399336 0x5062698000827f 0x20a3cb310001)))) (q (q (q (w 0x89c0004149999e 0x40e08180008297 0x209ac1350001 0xa6c000414f8ada) (w 0x55e0b2800082a3 0x20b0ca8b0001 0x72c000412b8256 0x2c6058800082cb)) (q (w 0x2036c06d0001 0x864000416b8d3a 0x5160a2800082e3 0x20b9c5a50001) (w 0xfd4000417b8b56 0x6062c7800082fb 0x2035c06b0001 0x19ec0004183862a))) (q (q (w 0x42e0858000830b 0x20c5c50b0001 0x45c000418d8442 0x34e0698000822f) (w 0x20cac4950001 0x8ec000409b8136 0x68e15180008333 0x202ac01900a9)) (q (w 0x5bc00041a584d2 0x6600c828a82df 0x2096c12d0001 0x97c00041af8512) (w 0x6ce08a8ad48003 0x2d32036c37d00d9 0x49c5f241b580fa 0x6ee04088f88373)))))) (q (q (q (q (q (w 0x4e20decb2b105d 0x79c0dc4139849a 0x19c20dfc1270b92 0x95408941c1836a) (w 0x70e093810f08e2 0x3e2099c03f0265 0xfc19a80cb088e 0xe1c05b8259017e)) (q (w 0x4e205bc3cd027e 0x97400c40bf847a 0x147c25f88fe8197 0x1d844ae8127021e) (w 0x1cf40b380a10ca2 0xc402040a18a4e 0x41c04a81bb002e 0x3f40b882390932))) (q (q (w 0x18fa018c10f01fe 0x1405940418142 0x10605a8040800b 0x13e40aa800f01b1) (w 0x18a2007c1950256 0x4ec07f40838106 0x70c04f8004812b 0x16087812701fe)) (q (w 0x191407d8039001d 0x13dc0df400f824e 0x5e2050c10f08e2 0x2bc1a740b58a76) (w 0x1a4028823f13ee 0x146062813f071a 0xc44012815f030d 0x1dcc4ae84be804b)))) (q (q (q (w 0x225c3ef86ef041e 0x25c2bf40d9824e 0x3fc06c887c81ff 0x32c16280250222) (w 0x11e409f841700a2 0x9602080bf011e 0x14bc3e6812d025d 0x6bc2874051818e)) (q (w 0x291406cc12708e2 0x1f4a083c0c70276 0x31c083852f0392 0x52c4fb410780a2) (w 0x1a409d8043067e 0xfb469980828087 0x2944b4842307c6 0x57410186ff0ea2))) (q (q (w 0x1ecc46380838146 0xc042fc81290a36 0x64063849b0402 0x49c083812d0086) (w 0x14423c813f04ba 0x1e0402a87d08087 0x31c29787d30faa 0x2262051c6f11762)) (q (w 0x146c3d988c700aa 0x31c10080c7009e 0x10c051812d0032 0x10423c802500a2) (w 0x34d43ef402584ba 0x13e42d88608087 0x10e20b80ff0085 0x146483852b0195))))) (q (q (q (q (w 0x23c012804f0086 0x2aa021c041017e 0x28941a380dd040a 0x21bc1c685f912de) (w 0x10c01d804f00a2 0x2fc0128167058a 0x9fc063403b8082 0x28e01d80250087)) (q (w 0x346a052c85b018d 0x1b9c06a828d038a 0x31c28d88e11672 0x185c57340ab8096) (w 0xfb43a2868b0cf2 0x136622804d0b96 0x12c093828d01b5 0x4fc29580aa8197))) (q (q (w 0x1a4c06380bf011e 0x195c00089408157 0x22f402a40019116 0x14ac43b87a71122) (w 0x59c09380ab0002 0x605280c7027e 0x1c4450816d0195 0x1efc46988871172)) (q (w 0x23c09f818d0002 0x20a000c0a5017e 0xc042fc87a7117a 0x31c5a588dd0a56) (w 0x4a4052800104f6 0x9401d80c70146 0x139404e40018082 0x218c434877515c6)))) (q (q (q (w 0x15fa012c10f024e 0xee02080c5033a 0x8c14680f30ead 0x214c0ce813b0096) (w 0x5a42bc808506de 0x1e44435803b10aa 0x104430885110ae 0x5b404b87768047)) (q (w 0x105c02f81c503aa 0x1f14412403b8082 0x1bac25f88268097 0x1e2440a815d0a36) (w 0x12c08781271036 0xec011404b8f8a 0x146c04a88268077 0x1e2440a8055102e))) (q (q (w 0x15606388191036 0x4dc02fc51b118d 0x49c25f86510ec6 0x1d844ae810f018e) (w 0x21cc04940718ca2 0x257401080710107 0x59c02a86510ec2 0x17940894055818e)) (q (w 0xc14370813d03da 0x234c44388b9105e 0x13202ac0550f7e 0x207c6a6891d1b8a) (w 0x31c40c881b102a 0x1f046998488809b 0xfb4220843f117a 0x15c09b8ab11a9a))))))) (q (q (q (q (q (q (w 0x20c06380e30a5e 0x1c4c38e8021009a 0x1da44ae894d12ce 0x1d843b687630ed6) (w 0x8606381670ca2 0x136063805504f6 0x12c02ac1bd110d 0x12c01080548097)) (q (w 0x4011803b009a 0x66c01340018082 0x21c42a402190c2 0x215c3c8886b0042) (w 0x86000816710a2 0x230c3d7802b1049 0x2b040ec89728047 0x246c162802f112e))) (q (q (w 0x1ebc07780c7017e 0x17940bd40279186 0x3b428389cf089e 0xae4a287790aa6) (w 0x35ec4a2877901d1 0x9e0138d7b0056 0x21fc3e7812d10ed 0x21f428d852f0a56)) (q (w 0x1440b38041004e 0x8a013c0210002 0x24c40a402b96de 0x8c015879510e6) (w 0x244401888e68047 0x1b744ae851b0a56 0x8c44389071af6 0x244408784be8057)))) (q (q (q (w 0x14ac28d895d11ce 0x20bc0158b2f0dba 0x9c0118907110e 0x609380010042) (w 0x2cc26481a300e9 0x4cc09f8127007e 0x45c06c827e8043 0x180436580c709ee)) (q (w 0xfc05984c90a36 0x31c099813f024e 0x47a010c0010042 0x111c058814919de) (w 0xe2c08181570492 0x4cc05984c90042 0x4093813f007e 0x111c5ed86408043))) (q (q (w 0x1ac05980b10372 0x53c040810f024e 0x7140bf815a8047 0x8c199814502ea) (w 0x43c0cb80c5024e 0xae0028a44804f 0x62a013c01d004e 0x9fa017c33501ee)) (q (w 0x1812013c01d004e 0x2c401180130202 0xc600e82bf04fe 0xc4522800504fd) (w 0x2e3a013c01d004e 0x1ac0ed8699003e 0xac063401f8726 0x1040108027003e))))) (q (q (q (q (w 0x9c063827f0002 0x7e02080010042 0x8c00981a50289 0x9fc093810f0162) (w 0x7c2a98419018e 0x31c37883930c96 0x840008041004e 0x212405689b68027)) (q (w 0x244e480d106ba 0xe241a1819701f6 0x1410040098bf2 0x2c543bc899d159e) (w 0x267456788dd0aa6 0x242a98b150ef2 0x73c022801d0022 0x10f41b7875a8013))) (q (q (w 0x1c14640118996 0x445de4007810a 0x62c3028007007a 0x1e07d81db005e) (w 0x461a98a8d102d 0x4442480bd1115 0x2f400a40118bf2 0x3c0f68011102a)) (q (w 0x112419a89cb06b6 0x4a41a181950372 0x2d4c058810f01f6 0x460048007000a) (w 0x1c74445888d01cd 0x195c00ac94d12ce 0x25043b687630ed2 0x2d4c00880390ca2)))) (q (q (q (w 0x17e40638129000a 0x840098009000e 0x3a008c0010082 0x543b4400f8662) (w 0x1944424876d0ec6 0x17e406381290c96 0x840098009000e 0x31c46e80010082)) (q (w 0x10401080130012 0x1c00780110002 0x401080130012 0x1ecc04340078082) (w 0x3e458887f118e 0x5140508b530a36 0x31c093810f0046 0x10401080130012))) (q (q (w 0x3c2008c001000e 0x8a407a844b0052 0x1ac19883e10c8a 0x22343cc8086802b) (w 0x2374325819b1116 0x741878014803b 0x1c06381270022 0x10400080130012)) (q (w 0x2d4c00740118042 0x2c7432588dc801f 0x17e428d800f000a 0x31c00385530022) (w 0x10401080130012 0xae408f40078002 0x11e4233838b006a 0x5ac00c80811762)))))) (q (q (q (q (q (w 0x1ac12e813f0266 0x26429781088013 0x1c0208001120e 0x22846468014801f) (w 0x2b3c3b6894d1576 0x3c45c8bb1060a 0x221c0938009105e 0xa72004c0070002)) (q (w 0x9ec0288907000a 0x40038009120e 0x3340d0866c8003 0x1e05780c2800b) (w 0x432004c2b501b1 0x19c10f400f92ba 0x582008c14b0112 0x16425784fb01ae))) (q (q (w 0xd042ac866d084a 0x61c4f08011000e 0x246c16281ad031e 0x49c09f80bf0236) (w 0xd02003c00502fa 0x61c0e884f10326 0x40a082c5035a 0x7841a040118082)) (q (w 0x5603e80728027 0x237c0f480130211 0x1c00a865b104a 0x1f62002c17d000a) (w 0x14295852f0026 0x441628015009e 0x6da002c0410002 0xdc2bc4007819a)))) (q (q (q (w 0x3c3004011818e 0x74c2bf400f8242 0x35ec36e800f0b22 0x2fc19080c7000e) (w 0xe5c06380110a36 0x31c00482010012 0x346c2c88090801f 0x31c00a852b0dee)) (q (w 0xd02007c0bf001e 0x3c0d68e2b0122 0x92007c015017e 0x4606385790a36) (w 0x2dbc40a8a250bb1 0x59c008801381da 0x4c0524019818e 0x59c0b980070032))) (q (q (w 0x2e2003c00f018e 0x4e0c186690ab2 0x334071814d00f1 0x3c00980110032) (w 0x460208001000a 0x664098ab310a9 0x38c03c80850b09 0xd9a00ec041019a)) (q (w 0x64437801d01da 0x252c009801109b6 0x3c00381ad07c6 0x59c00a8005018e) (w 0x7c2002c0410002 0x190400b81b9021e 0x1e05b80df002a 0xcc456185590369))))) (q (q (q (q (w 0x49c19981ea801f 0x2f6c0b24011807e 0x252c71580028027 0x2c40068559035a) (w 0xa540088013088e 0x3e403e80bf001e 0x49c0c0803f0266 0x1040008005000e)) (q (w 0x360078ab48007 0x18443b4871d0215 0x156433481ab0ca2 0x21c440c88ad0c96) (w 0x2ec0d5400f802a 0x229a008c5590afe 0x4240088ae114e6 0x54006800f0a5e))) (q (q (w 0x1c063800302a2 0x104000865b000a 0x17942fc814e8003 0x1601980008007) (w 0x1e093823d0261 0x2606380091489 0x3606380e30af1 0x14bc66387d50125)) (q (w 0x37ac3b686d3001a 0x15e45d88009019e 0x31c13f8005018e 0x1a409a4009800a) (w 0x3204097400d8136 0x24a007c0c710b6 0x1db43698cc700be 0x3464080611bd6)))) (q (q (q (w 0x24c29588bc802f 0x1db43698cc70152 0x14c00680170ca2 0x22c0538baa802f) (w 0x1a0c35d86c50362 0x24b467181891a0e 0x7bc4a6898f0da6 0x2f43b68a0703fa)) (q (w 0x234c4178651060a 0x91407180170f7e 0x4a41af800f00a6 0x240068005018e) (w 0x95c4e240178002 0x14ac25c401980a6 0x2314218872505b2 0x1c740d3819f125a))) (q (q (w 0x1da4503894d131e 0x19441828e730eda 0x643df88d3105e 0x14c07680e30016) (w 0x31c0068017001e 0x41af8009000a 0xdf407e81248013 0xcbc127806d01ca)) (q (w 0x1c74073808c801f 0x1da43e8894d12ce 0x7b432b876d0ec6 0x1f5405e89410ca2) (w 0xc08e852f00b6 0x33c6b28bb1018e 0x4004800f005a 0x24000802d0086)))))))) (q (q (q (q (q (w 0x16040cb8244801f 0x24000800f01f6 0x1c3438118802f 0x661bf810f00ca) (w 0x331200ec1971695 0x7405e807f0efa 0x5c23785f90032 0x3406481db0252)) (q (w 0x65c063868f03da 0x400780fb0b02 0x6440a140178012 0x5c3b3806f022a) (w 0x51c07d868f013e 0xcbc007800d06fe 0x2c72007c0010012 0x154c001852f00b6))) (q (q (w 0xcc063827f018e 0x2ec40008009001e 0x335c12881b28007 0x51c1978177155e) (w 0xacc23e8446802f 0x53c6cb83550166 0xdfc197812700d6 0xd5200cc10f028e)) (q (w 0x7606489cb01c2 0x4544e581f902c5 0x171200fc37f065e 0x5643088bcd0892) (w 0x49c0878019003e 0x341bf801d028e 0x5c0638553065e 0x1b9c13688e0803b)))) (q (q (q (w 0x365c010c52b0a36 0x31c0a3837f00d6 0x8c00f80208047 0x31c0a3837f003a) (w 0x54c0b1401d802e 0x7c3b3825101a2 0x9ea00fc14706fe 0x31c00e801f0032)) (q (w 0x240078003002e 0x60c11640038002 0x8ac00281048013 0x24001400f8006) (w 0x111c35081608013 0x6640918171164e 0x49c08781410226 0x147433440178306))) (q (q (w 0x60c42a800b002a 0x5cc7398b3c8033 0x2400b801901da 0x1406380010006) (w 0x5e00580e28013 0x2154005801110bd 0x2c06040198282 0x34001801901c6)) (q (w 0x2e0028001001e 0x3c0068005002d 0x1dc40f40178002 0x12438e8927198e) (w 0x1db43b4894d0da6 0x38c1808a070ca2 0x5c06686690bca 0x4a400180a500a6))))) (q (q (q (q (w 0x14000800f001a 0x2cf2004c00b0012 0x2940768e730036 0x14063800b0012) (w 0x1ec10640058002 0xc00280d30456 0xc0d480470002 0x8aa004c001000a)) (q (w 0x272c257400b8a66 0x2b52006c1c101a2 0x4c14a80eb08fa 0x1c00683c10cd2) (w 0x49c05a800b06fe 0x43c000816f065e 0xc0588141030a 0x3aa003c009000a))) (q (q (w 0x2603180b30026 0x2e063852f0455 0x1a3c08c811501d5 0x3d400884fc801b) (w 0x1c0058c81001a 0x14001816f01a6 0x34c12240078002 0x2e0008003000a)) (q (w 0x5bc075824104e5 0x17400881b4801b 0x542338009001a 0x1c005800f028e) (w 0xc002832f02de 0x1088001024e 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h63 h64 h106 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3970,(R u1 Z5 1),(R u1 Z5 1)⟩,Z880,Z1588,Z2773⟩,⟨⟨Z290,Z4043,Z290,Z290⟩,Z1019,(R u44 Z1827 44),Z3318⟩,⟨⟨(R Z488 u106 106),(R Z4133 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,(R u56 Z1197 56),Z2124,Z3616⟩,⟨Z703,Z1425,(R (R Z2485 u111 111) u128 128),Z3895⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R (R Z1631 u28 28) u64 64),(R u56 Z2862 56)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R Z1100 u30 30),(R u37 Z1880 37),Z3380⟩,⟨⟨Z538,(R Z4157 u63 63),Z538,Z538⟩,(R u57 Z1239 57),(R u60 (R u44 Z2231 44) 60),Z3689⟩,⟨Z764,(R Z1472 u30 30),(R (R Z2565 u52 52) u58 58),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z938,(R u37 (R u1 Z1672 1) 37),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z370 71),Z4083,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1125,(R u101 Z1932 101),Z3491⟩,⟨(R Z594 u108 108),Z1282,(R (R Z2325 u111 111) u125 125),Z3792⟩,⟨Z796,Z1533,Z2630,Z3936⟩⟩,⟨⟨⟨Z183,(R Z4025 u106 106),Z183,Z183⟩,(R (R Z992 u28 28) u52 52),Z1754,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z446,Z4106,Z446,Z446⟩,(R u71 Z1165 71),Z2011,Z3566⟩,⟨(R Z651 u69 69),(R Z1362 u28 28),Z2370,Z3858⟩,⟨(R u65 Z845 65),Z1551,(R u37 Z2714 37),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3974,(R u65 Z21 65),(R u65 Z21 65)⟩,Z884,Z1592,Z2799⟩,⟨⟨(R Z298 u69 69),(R Z4049 u63 63),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1023,(R Z1841 u52 52),Z3324⟩,⟨⟨Z496,(R (R Z4139 u63 63) u106 106),Z496,Z496⟩,(R u56 Z1202 56),Z2170,Z3632⟩,⟨(R u7 Z713 7),Z1432,(R u57 Z2490 57),Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,Z1635,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1105,(R u101 Z1890 101),Z3386⟩,⟨Z546,(R u57 Z1248 57),(R u44 Z2236 44),Z3713⟩,⟨Z774,Z1490,(R Z2589 u122 122),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u101 (R u65 Z1698 65) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z396 1),Z4088,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1132 7),(R u101 Z1937 101),Z3505⟩,⟨(R Z598 u108 108),(R (R Z1312 u28 28) u58 58),Z2339,Z3823⟩,⟨Z800,Z1537,(R Z2644 u123 123),Z3940⟩⟩,⟨⟨⟨Z187,Z4029,Z187,Z187⟩,Z997,(R Z1763 u106 106),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z456,(R Z4113 u63 63),Z456,Z456⟩,(R u71 Z1172 71),(R u56 Z2030 56),Z3572⟩,⟨Z679,(R Z1366 u28 28),(R Z2377 u106 106),Z3862⟩,⟨(R u65 Z856 65),Z1556,(R u56 Z2755 56),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,Z1598,Z2806⟩,⟨⟨(R u7 Z315 7),Z4053,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1054,Z1856,Z3333⟩,⟨⟨Z515,Z4145,Z515,Z515⟩,Z1219,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3651⟩,⟨(R u71 Z736 71),(R Z1444 u124 124),Z2511,Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3998 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,Z912,Z1653,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z361 71),Z4071,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3427⟩,⟨(R Z567 u28 28),(R u121 Z1268 121),(R u60 (R u44 Z2240 44) 60),Z3773⟩,⟨Z780,(R Z1498 u125 125),(R Z2593 u122 122),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,Z958,Z1724,(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1141 7),(R u101 Z1941 101),Z3512⟩,⟨(R Z621 u5 5),Z1320,Z2346,Z3827⟩,⟨Z804,Z1541,Z2677,Z3944⟩⟩,⟨⟨⟨Z261,Z4035,Z261,Z261⟩,Z1002,Z1799,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z462,Z4118,Z462,Z462⟩,Z1182,Z2055,Z3589⟩,⟨Z688,(R Z1389 u123 123),Z2435,Z3868⟩,⟨Z868,(R Z1579 u63 63),Z2762,Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3984,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R (R Z1627 u28 28) u30 30),Z2850⟩,⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R Z1869 u108 108),Z3352⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,(R Z1231 u120 120),(R u44 Z2225 44),Z3665⟩,⟨(R u71 Z748 71),(R Z1468 u30 30),Z2541,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R Z1657 u128 128),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4077,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1117,(R u37 Z1908 37),Z3469⟩,⟨Z577,(R u121 Z1276 121),(R u37 Z2285 37),Z3778⟩,⟨Z790,Z1529,(R Z2618 u52 52),Z3926⟩⟩,⟨⟨⟨Z179,Z4021,Z179,Z179⟩,Z968,Z1732,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z431 65),(R Z4102 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1974 7) 37),Z3531⟩,⟨Z637,(R Z1338 u122 122),Z2358,Z3833⟩,⟨(R u1 Z817 1),Z1545,(R (R Z2699 u120 120) u124 124),Z3948⟩⟩,⟨⟨⟨Z284,Z4039,Z284,Z284⟩,Z1012,Z1818,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z477,Z4129,Z477,Z477⟩,(R u56 Z1191 56),(R u121 Z2106 121),Z3610⟩,⟨Z699,(R Z1393 u123 123),Z2476,Z3876⟩,⟨Z875,Z1583,(R u56 Z2768 56),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3971 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,Z881,Z1589,Z2796⟩,⟨⟨Z291,Z4044,Z291,Z291⟩,Z1020,(R u44 Z1829 44),Z3319⟩,⟨⟨(R Z490 u106 106),(R Z4134 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1199,(R u44 Z2128 44),Z3617⟩,⟨Z704,Z1426,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3896⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3989,(R u1 Z39 1),(R u1 Z39 1)⟩,Z904,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z335 7),(R Z4064 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1102 u30 30),(R u37 Z1882 37),Z3382⟩,⟨⟨Z540,(R Z4161 u63 63),Z540,Z540⟩,(R u57 Z1242 57),(R u60 (R u44 Z2233 44) 60),Z3690⟩,⟨Z768,Z1474,(R (R Z2567 u52 52) u58 58),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z940,(R u37 (R u1 Z1677 1) 37),(R u121 Z2944 121)⟩,⟨⟨Z386,(R Z4085 u106 106),Z386,Z386⟩,Z1126,(R u101 Z1933 101),Z3496⟩,⟨(R Z595 u108 108),Z1288,Z2329,Z3818⟩,⟨Z797,Z1534,Z2639,(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,(R (R Z994 u28 28) u52 52),Z1757,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z450,Z4107,Z450,Z450⟩,(R u71 Z1167 71),(R u56 Z2023 56),Z3568⟩,⟨Z652,(R Z1363 u28 28),Z2371,Z3859⟩,⟨(R u65 Z847 65),Z1553,(R u37 Z2716 37),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3975,(R u65 Z22 65),(R u65 Z22 65)⟩,Z885,Z1594,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u7 Z305 7),Z4050,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),Z1845,Z3325⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,Z1209,(R u44 Z2179 44),Z3635⟩,⟨(R u7 Z716 7),Z1434,(R u57 Z2493 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,Z1637,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1106,(R u101 Z1891 101),Z3390⟩,⟨Z547,(R u57 Z1251 57),(R u60 (R u44 Z2237 44) 60),Z3746⟩,⟨Z775,(R Z1495 u125 125),Z2590,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4011,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z948,(R u101 (R u65 Z1703 65) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u1 Z398 1),Z4089,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R u101 Z1938 101),Z3506⟩,⟨Z599,(R (R Z1313 u30 30) u58 58),Z2341,Z3824⟩,⟨Z801,Z1538,(R Z2645 u123 123),Z3941⟩⟩,⟨⟨⟨Z188,Z4032,Z188,Z188⟩,Z999,Z1765,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z457,(R Z4114 u106 106),Z457,Z457⟩,(R u71 Z1174 71),Z2033,Z3574⟩,⟨Z680,Z1372,(R Z2378 u106 106),Z3863⟩,⟨Z859,Z1558,(R u56 Z2757 56),(R Z3959 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,Z1600,(R u56 Z2810 56)⟩,⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1072 u69 69) u117 117),(R Z1866 u108 108),Z3335⟩,⟨⟨Z520,(R Z4146 u63 63),Z520,Z520⟩,Z1220,(R (R Z2220 u108 108) u123 123),Z3658⟩,⟨(R u71 Z739 71),(R Z1445 u124 124),(R u121 Z2516 121),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,Z913,(R Z1654 u128 128),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z362 71),Z4072,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1111,Z1905,Z3439⟩,⟨Z573,(R u121 Z1270 121),(R u60 (R u44 Z2242 44) 60),Z3774⟩,⟨Z785,(R Z1499 u125 125),Z2594,Z3923⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,Z961,Z1726,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z422 65),Z4099,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1143 7),Z1957,Z3515⟩,⟨Z628,Z1322,Z2348,Z3828⟩,⟨Z805,Z1542,Z2683,Z3945⟩⟩,⟨⟨⟨Z264,Z4036,Z264,Z264⟩,Z1003,Z1813,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z467,Z4119,Z467,Z467⟩,Z1184,(R Z2060 u120 120),Z3593⟩,⟨Z689,(R Z1390 u123 123),(R u44 Z2446 44),Z3873⟩,⟨Z869,Z1580,(R u56 Z2764 56),Z3963⟩⟩⟩,⟨⟨⟨⟨Z35,Z3985,Z35,Z35⟩,Z899,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1083,(R Z1870 u108 108),Z3353⟩,⟨⟨Z526,(R Z4152 u63 63),Z526,Z526⟩,(R Z1232 u120 120),(R u60 (R u44 Z2226 44) 60),Z3666⟩,⟨(R Z754 u111 111),(R Z1469 u30 30),Z2560,Z3908⟩⟩,⟨⟨⟨Z87,Z4003,Z87,Z87⟩,Z922,(R Z1658 u128 128),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),(R Z4078 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1118,(R u37 Z1909 37),Z3471⟩,⟨Z584,(R u121 Z1277 121),(R u101 Z2307 101),Z3780⟩,⟨Z791,Z1530,(R Z2619 u52 52),Z3927⟩⟩,⟨⟨⟨Z180,Z4022,Z180,Z180⟩,Z969,Z1734,Z3158⟩,⟨⟨Z436,Z4103,Z436,Z436⟩,(R u71 Z1158 71),(R u101 (R u71 Z1988 71) 101),Z3534⟩,⟨Z644,(R Z1339 u122 122),Z2359,Z3835⟩,⟨(R u1 Z821 1),Z1546,(R u37 Z2706 37),Z3949⟩⟩,⟨⟨⟨Z285,Z4040,Z285,Z285⟩,Z1014,Z1819,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z478,(R Z4130 u63 63),Z478,Z478⟩,Z1193,(R u121 Z2109 121),Z3613⟩,⟨Z700,Z1421,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3877⟩,⟨Z877,Z1584,(R u56 Z2769 56),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3972,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1590,Z2797⟩,⟨⟨Z293,Z4045,Z293,Z293⟩,Z1021,Z1831,Z3321⟩,⟨⟨(R Z491 u106 106),(R Z4135 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u56 Z1200 56),(R u44 Z2130 44),Z3619⟩,⟨(R u7 Z707 7),Z1428,(R (R Z2487 u108 108) u128 128),Z3897⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3990 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z905,Z1633,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4065,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1103,(R u37 (R Z1888 u5 5) 37),Z3384⟩,⟨⟨Z541,(R Z4167 u63 63),Z541,Z541⟩,(R u57 Z1244 57),(R u44 Z2234 44),Z3691⟩,⟨Z770,Z1485,Z2568,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4008 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z943,(R u37 (R u1 Z1678 1) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z387,(R Z4086 u106 106),Z387,Z387⟩,Z1127,(R u101 Z1934 101),Z3500⟩,⟨(R Z596 u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2332,Z3820⟩,⟨Z798,Z1535,(R Z2641 u123 123),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,(R (R Z995 u28 28) u52 52),(R Z1759 u106 106),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z452,Z4108,Z452,Z452⟩,(R u71 Z1169 71),(R u56 Z2025 56),Z3569⟩,⟨Z653,(R Z1364 u28 28),Z2375,Z3860⟩,⟨(R u65 Z849 65),Z1554,Z2753,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3978,(R u65 Z23 65),(R u65 Z23 65)⟩,Z887,Z1595,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,Z1848,Z3328⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,Z1210,Z2211,Z3644⟩,⟨(R u7 Z722 7),Z1437,(R u57 Z2497 57),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,Z1638,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1107,(R u101 Z1895 101),Z3412⟩,⟨Z557,(R u57 Z1254 57),(R u44 Z2238 44),Z3756⟩,⟨Z777,(R Z1496 u125 125),(R Z2591 u122 122),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z950,(R u101 (R u65 Z1704 65) 101),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1137 7),(R u101 Z1939 101),Z3509⟩,⟨Z605,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2343,Z3825⟩,⟨Z802,Z1539,(R Z2646 u123 123),Z3942⟩⟩,⟨⟨⟨Z189,(R Z4033 u63 63),Z189,Z189⟩,Z1000,Z1773,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z459,(R Z4115 u106 106),Z459,Z459⟩,(R u71 Z1175 71),Z2048,Z3575⟩,⟨Z682,Z1378,(R Z2380 u106 106),Z3864⟩,⟨Z864,Z1559,Z2758,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,Z1604,(R u56 Z2813 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1073 u69 69) u117 117),Z1867,Z3337⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1222,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3661⟩,⟨(R u71 Z742 71),(R Z1446 u124 124),(R u121 Z2523 121),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,Z915,(R Z1655 u128 128),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z364 71),Z4073,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1112,(R u37 Z1906 37),Z3445⟩,⟨Z574,(R u121 Z1271 121),(R u60 (R u44 Z2243 44) 60),Z3775⟩,⟨Z787,Z1527,(R Z2615 u52 52),Z3924⟩⟩,⟨⟨⟨Z161,Z4019,Z161,Z161⟩,Z964,Z1728,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z424 65),Z4100,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1962 7) 37),Z3524⟩,⟨Z631,(R Z1336 u122 122),Z2349,Z3829⟩,⟨Z811,Z1543,Z2689,Z3946⟩⟩,⟨⟨⟨Z267,Z4037,Z267,Z267⟩,Z1004,Z1814,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,Z1187,(R u57 Z2074 57),Z3596⟩,⟨Z696,(R Z1391 u123 123),Z2450,Z3874⟩,⟨Z871,Z1581,(R u56 Z2766 56),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3986,(R u1 Z36 1),(R u1 Z36 1)⟩,Z901,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z330 71),Z4059,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1097 u30 30),(R u37 Z1873 37),Z3359⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,(R Z1233 u120 120),(R u44 Z2227 44),Z3668⟩,⟨Z758,(R Z1470 u30 30),(R (R Z2562 u52 52) u58 58),Z3909⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z926,Z1659,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1123,(R u37 Z1910 37),Z3472⟩,⟨Z586,(R u121 Z1279 121),(R u101 Z2311 101),Z3783⟩,⟨Z794,Z1531,Z2626,Z3928⟩⟩,⟨⟨⟨Z181,Z4023,Z181,Z181⟩,Z970,Z1750,Z3166⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,(R u71 Z1161 71),(R u101 (R u71 Z1997 71) 101),Z3563⟩,⟨(R Z646 u69 69),(R Z1340 u122 122),Z2365,Z3837⟩,⟨(R u65 Z840 65),Z1547,(R u37 Z2710 37),Z3950⟩⟩,⟨⟨⟨Z287,(R Z4041 u106 106),Z287,Z287⟩,Z1017,(R u44 Z1820 44),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z480,(R Z4131 u63 63),Z480,Z480⟩,(R u56 Z1195 56),(R Z2112 u106 106),Z3614⟩,⟨Z701,Z1422,(R (R Z2483 u108 108) u111 111),Z3879⟩,⟨Z878,Z1585,Z2770,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3973,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1591,Z2798⟩,⟨⟨(R Z295 u69 69),Z4048,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1022,(R u44 Z1836 44),Z3322⟩,⟨⟨Z493,(R Z4138 u106 106),Z493,Z493⟩,(R u56 Z1201 56),(R Z2142 u58 58),Z3620⟩,⟨(R u7 Z710 7),Z1431,Z2488,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z1634,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1104,(R u101 Z1889 101),Z3385⟩,⟨Z545,(R u57 Z1245 57),(R u60 (R u44 Z2235 44) 60),Z3696⟩,⟨Z772,Z1487,(R Z2588 u122 122),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z945,(R u101 (R u65 Z1692 65) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u1 Z389 1),Z4087,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1128,(R u101 Z1936 101),Z3501⟩,⟨(R Z597 u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2335,Z3821⟩,⟨Z799,Z1536,(R Z2642 u123 123),Z3939⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,(R (R Z996 u28 28) u52 52),(R Z1760 u106 106),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z454,Z4112,Z454,Z454⟩,(R u71 Z1171 71),(R u56 Z2028 56),Z3570⟩,⟨Z656,(R Z1365 u28 28),(R Z2376 u106 106),Z3861⟩,⟨(R u65 Z851 65),Z1555,(R u56 Z2754 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3979 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,Z889,Z1597,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u7 Z314 7),Z4052,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1051,Z1851,Z3331⟩,⟨⟨Z509,Z4142,Z509,Z509⟩,Z1213,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3645⟩,⟨(R u71 Z733 71),(R Z1442 u124 124),(R u57 Z2503 57),Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,Z1640,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z343 7),(R Z4070 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1108,(R u101 Z1898 101),Z3425⟩,⟨(R u44 Z564 44),(R u121 Z1265 121),(R u60 (R u44 Z2239 44) 60),Z3763⟩,⟨Z778,(R Z1497 u125 125),(R Z2592 u122 122),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4016 u63 63),Z141,Z141⟩,Z952,Z1712,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R u101 Z1940 101),Z3510⟩,⟨Z609,Z1319,Z2345,Z3826⟩,⟨Z803,Z1540,Z2676,Z3943⟩⟩,⟨⟨⟨Z190,Z4034,Z190,Z190⟩,Z1001,Z1787,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,Z1177,Z2050,Z3579⟩,⟨Z685,Z1384,(R Z2381 u106 106),Z3866⟩,⟨Z866,Z1564,Z2760,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3983,(R u65 Z33 65),(R u65 Z33 65)⟩,Z895,Z1606,(R Z2832 u63 63)⟩,⟨⟨(R u71 Z319 71),(R Z4056 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1075 u69 69) u117 117),(R Z1868 u108 108),Z3339⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,Z1225,(R (R Z2222 u111 111) u123 123),Z3663⟩,⟨(R u71 Z745 71),Z1447,(R u121 Z2529 121),Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,Z916,(R Z1656 u128 128),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4074,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1115,(R u37 Z1907 37),Z3449⟩,⟨Z575,(R u121 Z1274 121),Z2276,Z3776⟩,⟨Z788,Z1528,(R Z2616 u52 52),Z3925⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,Z966,Z1729,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z430 65),(R Z4101 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1971 7) 37),Z3528⟩,⟨Z635,(R Z1337 u122 122),Z2351,Z3830⟩,⟨(R u1 Z814 1),Z1544,(R (R Z2694 u120 120) u124 124),Z3947⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4038,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1008,Z1817,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,(R u56 Z1189 56),(R u121 Z2102 121),Z3608⟩,⟨Z697,(R Z1392 u123 123),(R u44 Z2453 44),Z3875⟩,⟨Z873,Z1582,(R u56 Z2767 56),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,Z902,(R (R Z1630 u30 30) u64 64),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4060,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1098 u30 30),(R u37 Z1879 37),Z3372⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,Z1235,(R u60 (R u44 Z2229 44) 60),Z3670⟩,⟨Z761,(R Z1471 u30 30),(R (R Z2563 u52 52) u58 58),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R u37 (R u1 Z1666 1) 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z369 71),Z4080,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1124,(R u37 Z1913 37),Z3488⟩,⟨Z593,(R u121 Z1280 121),(R u101 Z2320 101),Z3784⟩,⟨Z795,Z1532,Z2627,Z3935⟩⟩,⟨⟨⟨Z182,Z4024,Z182,Z182⟩,Z982,Z1751,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z443,(R Z4105 u106 106),Z443,Z443⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),Z3564⟩,⟨(R Z647 u69 69),Z1341,Z2369,Z3854⟩,⟨(R u65 Z843 65),Z1550,(R u37 Z2712 37),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z289,Z4042,Z289,Z289⟩,Z1018,Z1825,Z3317⟩,⟨⟨Z483,(R Z4132 u106 106),Z483,Z483⟩,Z1196,(R u44 Z2119 44),Z3615⟩,⟨Z702,Z1423,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3881⟩,⟨Z879,Z1586,Z2771,Z3969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
