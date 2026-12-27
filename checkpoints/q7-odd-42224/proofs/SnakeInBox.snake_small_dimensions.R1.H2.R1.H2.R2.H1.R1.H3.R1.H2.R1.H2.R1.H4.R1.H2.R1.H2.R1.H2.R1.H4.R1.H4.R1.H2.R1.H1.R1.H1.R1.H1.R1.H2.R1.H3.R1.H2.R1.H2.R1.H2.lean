import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2190404 : Store4 := (node (node (node (node (node (lf 286725) (lf 130304007577765) (lf 1826911) (lf 3228023)) (node (lf 3288473609) (lf 105015642742935) (lf 132507057627309) (lf 105564391079976)) (node (lf 84122707067016) (lf 1581121) (lf 17114734817) (lf 15034081376)) (node (lf 2886000675) (lf 14832738445) (lf 3408183) (lf 2886000675))) (node (node (lf 1409359877) (lf 12819243183) (lf 12986944728738332016672) (lf 3506559)) (node (lf 10403111059) (lf 11585104751532957909034) (lf 16175194289) (lf 105565330604086)) (node (lf 8117414157133615939724) (lf 811075) (lf 3514795) (lf 8117414157133615939724)) (node (lf 3020201989) (lf 745555) (lf 3227975) (lf 3020201989))) (node (node (lf 1630343) (lf 11215908654132681342992) (lf 1603338648525766692) (lf 15033491552)) (node (lf 85771907383428) (lf 35738356244535) (lf 8523800631) (lf 126456320278586)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 3277079) (lf 10671579287)) (node (lf 127005338443943) (lf 103367511432038939215151126) (lf 3490133) (lf 127005338443943))) (node (node (lf 9887797121270329483268) (lf 417827) (lf 7047274537) (lf 13892780056)) (node (lf 7895918115861830975622) (lf 106115691405487) (lf 25502253148) (lf 15033172035)) (node (lf 87045020344130017658339344) (lf 12175328519692063703106) (lf 3408169) (lf 87045020344130017658339344)) (node (lf 96768366002340) (lf 5973286937) (lf 3457381) (lf 96768366002340)))) (node (node (node (lf 1106053) (lf 8707709974640019669132) (lf 69825498701855) (lf 3219847)) (node (lf 5436219409) (lf 12282282134) (lf 13503516619794991923246) (lf 117659019165736)) (node (lf 10404368998033204142098) (lf 35737953509409) (lf 139654084690112) (lf 17046683727)) (node (lf 11476983971) (lf 909391) (lf 3522871) (lf 11476983971))) (node (node (lf 13221568645) (lf 16040452267) (lf 1013431976714698912) (lf 10470088732)) (node (lf 1946329107) (lf 104466222637210) (lf 974947) (lf 12214460470)) (node (lf 2214846487) (lf 5167980613) (lf 3178765) (lf 2214846487)) (node (lf 95119098552453) (lf 6241804309) (lf 3457353) (lf 95119098552453))) (node (node (lf 79790579942186610048679940) (lf 106114751783081) (lf 61029942616135) (lf 1966215)) (node (lf 84022336846697872777953286) (lf 35738356211759) (lf 13798732086115580952630) (lf 13087801408)) (node (lf 14966841503) (lf 57729796874309) (lf 3195163) (lf 14966841503)) (node (lf 127005875364007) (lf 14899929286) (lf 3424599) (lf 127005875364007))) (node (node (lf 112711552966797) (lf 3825623061) (lf 7449960491) (lf 16107372568)) (node (lf 31338296188949) (lf 106115691372703) (lf 69826438225983) (lf 1966147)) (node (lf 106113677910169) (lf 1925339) (lf 3326251) (lf 106113677910169)) (node (lf 10994736874783114616866) (lf 14967070875) (lf 3408231) (lf 10994736874783114616866)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 140202699579551) (lf 3441021)) (node (lf 11879587985) (lf 3825655849) (lf 140203773485287) (lf 139649252048936)) (node (lf 120409073885339) (lf 11806208975238511067168) (lf 3252619) (lf 16107880534)) (node (lf 2751766563) (lf 1958095) (lf 3277119) (lf 2751766563))) (node (node (lf 13221798021) (lf 8781505959783715651750) (lf 7181492323) (lf 12482723847)) (node (lf 204821) (lf 106115557187757) (lf 1007699) (lf 16107618358)) (node (lf 4228112411) (lf 565253) (lf 3162383) (lf 4228112411)) (node (lf 30239321546787) (lf 6241689621) (lf 3244363) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 132503030833321) (lf 108203214782563847118798886) (lf 92369177608216)) (node (lf 100615582834835) (lf 69823350956063) (lf 1007675) (lf 117660629778496)) (node (lf 53330676293663) (lf 99135754527527676485877768) (lf 3490077) (lf 53330676293663)) (node (lf 1384489) (lf 122060220711062) (lf 3342687) (lf 1384489))) (node (node (lf 1302673) (lf 1387139474911428628) (lf 130857723322538) (lf 105563585773596)) (node (lf 84628054252200188107210772) (lf 140200551866551) (lf 14093884496544365527102) (lf 117661166649416)) (node (lf 123705863938201) (lf 6241787981) (lf 3309873) (lf 123705863938201)) (node (lf 102815948431523) (lf 761947) (lf 3285391) (lf 102815948431523)))) (node (node (node (lf 1597603) (lf 7449468971) (lf 53332689952801) (lf 3359103)) (node (lf 1204243) (lf 4362543129) (lf 9372026984762097385646) (lf 123156845821996)) (node (lf 10478164982626875768844) (lf 869299194305052832) (lf 3326211) (lf 139653010145376)) (node (lf 3020234789) (lf 12396576851988690042896) (lf 3440961) (lf 3020234789))) (node (node (lf 581639) (lf 35737416605737) (lf 7046996005) (lf 13422878792)) (node (lf 86321931657363) (lf 105565801365676) (lf 679987) (lf 109963645616186)) (node (lf 6375858207) (lf 56630687899719) (lf 3293455) (lf 6375858207)) (node (lf 88858040197222780681601030) (lf 1531274456344330260) (lf 3375445) (lf 88858040197222780681601030))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 15973802150) (lf 10201096216)) (node (lf 118209782161559) (lf 69823216672815) (lf 208915397443676) (lf 139650862661696)) (node (lf 53330676293661) (lf 110514207752328) (lf 3227943) (lf 53330676293661)) (node (lf 89464347826477860678582308) (lf 53332287348809) (lf 3514795) (lf 89464347826477860678582308))) (node (node (lf 927837191354318982) (lf 93696104730989123407855654) (lf 893005) (lf 16107405340)) (node (lf 84122774184073) (lf 140200551833759) (lf 17114587327) (lf 139651399532616)) (node (lf 123705863905425) (lf 14027432133) (lf 3473717) (lf 123705863905425)) (node (lf 11068262641749675245580) (lf 6510321741) (lf 3391859) (lf 11068262641749675245580))))) (node (node (node (node (lf 548869) (lf 130303739076749) (lf 69825498701915) (lf 3252619)) (node (lf 5435957257) (lf 104465886920854) (lf 1957999) (lf 11274838056)) (node (lf 87971199107208) (lf 35738356228145) (lf 1974497) (lf 15435874383)) (node (lf 87650737709102135901454371) (lf 663631) (lf 3424567) (lf 87650737709102135901454371))) (node (node (lf 2483200005) (lf 16040468655) (lf 12986944727638820388896) (lf 3539327)) (node (lf 84672462880915) (lf 11585104751532957909018) (lf 16174948529) (lf 12214362166)) (node (lf 8117414157133615890572) (lf 1614019) (lf 3547567) (lf 8117414157133615890572)) (node (lf 368677) (lf 679955) (lf 3375433) (lf 368677))) (node (node (lf 1122313) (lf 97318524526761) (lf 1603340847549022244) (lf 15435874311)) (node (lf 85772108734596) (lf 35738356244527) (lf 7986798679) (lf 16107651130)) (node (lf 12819095707) (lf 8486466157489704943750) (lf 3408153) (lf 12819095707)) (node (lf 127005875314855) (lf 103367511405016791359471638) (lf 3539285) (lf 127005875314855))) (node (node (lf 95118293082253) (lf 417811) (lf 7047028777) (lf 117657945423896)) (node (lf 1253401) (lf 106115691405471) (lf 2089087) (lf 15033983072)) (node (lf 87046200935750735069642768) (lf 1695949) (lf 3522857) (lf 87046200935750735069642768)) (node (lf 92919873962120) (lf 53332287234073) (lf 3506533) (lf 92919873962120)))) (node (node (node (lf 1204357) (lf 8707709976289488437388) (lf 69825364418591) (lf 3375485)) (node (lf 10805715081) (lf 104465886920854) (lf 13503584176538449985582) (lf 123156577386536)) (node (lf 87421711769747) (lf 1441187619047669808) (lf 3187075) (lf 17047347326)) (node (lf 93469629776035) (lf 1712335) (lf 3359035) (lf 93469629776035))) (node (node (lf 11074117765) (lf 12819226791) (lf 843875) (lf 11274616839)) (node (lf 172051) (lf 855787295844155546) (lf 974931) (lf 117659958689846)) (node (lf 4228128799) (lf 598085) (lf 3195149) (lf 4228128799)) (node (lf 92370051022980) (lf 5570600981) (lf 3490121) (lf 92370051022980))) (node (node (lf 84122371432581) (lf 132503030849705) (lf 61029808365639) (lf 17046683655)) (node (lf 84023517438318590189256710) (lf 35738356211743) (lf 1040507) (lf 109964048269376)) (node (lf 1318945) (lf 99135754527527676485877828) (lf 3244315) (lf 1318945)) (node (lf 6715398561535624495238) (lf 14899929238) (lf 3473751) (lf 6715398561535624495238))) (node (node (lf 253969) (lf 3825508373) (lf 109412288176133265261609002) (lf 139648178307096)) (node (lf 31338296188937) (lf 140200686117047) (lf 14093884496544902529118) (lf 1966275)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 3457325) (lf 123705863954585)) (node (lf 10994736881380318609451) (lf 1810525) (lf 3457383) (lf 10994736881380318609451)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 9371954918371161129118) (lf 3473789)) (node (lf 14027071633) (lf 3825655833) (lf 140203773452463) (lf 100067101294636)) (node (lf 981871590655615122) (lf 1441187618644951072) (lf 3260675) (lf 139652339056726)) (node (lf 3020202019) (lf 1712209) (lf 3350935) (lf 3020202019))) (node (node (lf 73735) (lf 1450033) (lf 6913024035) (lf 12483354682)) (node (lf 1946329093) (lf 106115557187741) (lf 1007667) (lf 139650191573046)) (node (lf 6375596059) (lf 109964384813188) (lf 3211535) (lf 6375596059)) (node (lf 30239724216359) (lf 1531274456747098180) (lf 3260747) (lf 30239724216359))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 108203214755541699262988326) (lf 100065759117336)) (node (lf 118207768879251) (lf 69823216705591) (lf 8523833451) (lf 123158187999296)) (node (lf 35736342732825) (lf 99135754527527676485861384) (lf 3522845) (lf 35736342732825)) (node (lf 26940786663461) (lf 6510288983) (lf 3375457) (lf 26940786663461))) (node (node (lf 1433745) (lf 169328146415636) (lf 1941613) (lf 13087506460)) (node (lf 84628054252196339615170568) (lf 140200551866543) (lf 14093884494345342271550) (lf 123158724870216)) (node (lf 106113677893777) (lf 7315529805) (lf 3375413) (lf 106113677893777)) (node (lf 129205167038635) (lf 6510321741) (lf 3309935) (lf 129205167038635)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 12986944728738600517712) (lf 3383707)) (node (lf 1543675923) (lf 3825541145) (lf 9372022478413690945710) (lf 16107536428)) (node (lf 103914654638235) (lf 565315) (lf 3350935) (lf 16108011622)) (node (lf 2751766533) (lf 132505178546321) (lf 3522881) (lf 2751766533))) (node (node (lf 1122439) (lf 35737416605713) (lf 7315431461) (lf 14362001415)) (node (lf 86321931657349) (lf 105565801365660) (lf 13651140118577370775602) (lf 12482895930)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 3326223) (lf 10805829783)) (node (lf 100616656707747) (lf 1531274456746983444) (lf 3391829) (lf 100616656707747))) (node (node (lf 110512261177481) (lf 132503030800529) (lf 15503769766) (lf 13087473688)) (node (lf 100615985488019) (lf 69823216672799) (lf 25502367852) (lf 13423370312)) (node (lf 35736342700049) (lf 114362699792520) (lf 3260711) (lf 35736342700049)) (node (lf 89464347826474012186542088) (lf 53332287348761) (lf 3375461) (lf 89464347826474012186542088))) (node (node (lf 1187857) (lf 93696104730989123407855638) (lf 892973) (lf 139648446742556)) (node (lf 88520954929289) (lf 9371810785588751483038) (lf 2089201) (lf 14362001487)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 3506485) (lf 8265006124671624773776)) (node (lf 11068532859376786292772) (lf 6510321693) (lf 3424627) (lf 11068532859376786292772))))) (node (node (node (node (lf 548899) (lf 6936768500368374268044) (lf 53332690034719) (lf 3449251)) (node (lf 3288604689) (lf 12752183462) (lf 69826438324327) (lf 109962437656616)) (node (lf 87971199090824) (lf 35738356228129) (lf 1974465) (lf 1966159)) (node (lf 11208532131) (lf 647239) (lf 3473719) (lf 11208532131))) (node (node (lf 10000343173) (lf 11745452199) (lf 15101321425) (lf 10200743943)) (node (lf 1220629) (lf 855787295844155546) (lf 1085498367919390896) (lf 13087719478)) (node (lf 1302559) (lf 1630403) (lf 3178761) (lf 1302559)) (node (lf 303109) (lf 5973368901) (lf 3408201) (lf 303109))) (node (node (lf 40134926016521) (lf 106114751783085) (lf 1603340847951675428) (lf 15436144742)) (node (lf 1237015) (lf 35738356244511) (lf 7986798647) (lf 139650460008506)) (node (lf 14966579355) (lf 1646665) (lf 3424537) (lf 14966579355)) (node (lf 127005338427555) (lf 103367511432038939215052822) (lf 3359063) (lf 127005338427555))) (node (node (lf 112711552868493) (lf 3959873587) (lf 7449976939) (lf 123155503644696)) (node (lf 31337759301653) (lf 140200686117051) (lf 69827243663455) (lf 15435874371)) (node (lf 88521357631641) (lf 1794253) (lf 3195179) (lf 88521357631641)) (node (lf 96768366002312) (lf 1794139) (lf 3539301) (lf 96768366002312)))) (node (node (node (lf 1335429) (lf 1433647) (lf 105785658223678075989245982) (lf 3391869)) (node (lf 11879456905) (lf 104465886920854) (lf 140203907735783) (lf 126455112319016)) (node (lf 102815008792731) (lf 1441187619047669792) (lf 3195139) (lf 123159664394326)) (node (lf 1351717) (lf 1695943) (lf 3440955) (lf 1351717))) (node (node (lf 11074183301) (lf 16040452263) (lf 876643) (lf 12214255623)) (node (lf 1946361877) (lf 103366643761306) (lf 974899) (lf 123157516910646)) (node (lf 6375612447) (lf 4899512325) (lf 3244301) (lf 6375612447)) (node (lf 94569074278532) (lf 6241853461) (lf 3162443) (lf 94569074278532))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 61029808365607) (lf 17046757502)) (node (lf 84023517546408279781031942) (lf 69823350956087) (lf 1007723) (lf 12885549120)) (node (lf 35736342749213) (lf 99135164195684672269221896) (lf 3277083) (lf 35736342749213)) (node (lf 8486285992611741450374) (lf 14430027926) (lf 3490135) (lf 8486285992611741450374))) (node (node (lf 385055) (lf 169328549183524) (lf 16040960235) (lf 92369446043676)) (node (lf 84626873552489231146975240) (lf 105015911309487) (lf 14093884496544902529086) (lf 17046683715)) (node (lf 88521223381137) (lf 1679437) (lf 3522861) (lf 88521223381137)) (node (lf 10994736881380318601250) (lf 6510321755) (lf 3359083) (lf 10994736881380318601250)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 1843297) (lf 3506557)) (node (lf 14027202705) (lf 35737953558569) (lf 9372026984762366017742) (lf 105564659515436)) (node (lf 1286173) (lf 12953575601) (lf 3285391) (lf 126458870415456)) (node (lf 303139) (lf 53331750395977) (lf 3375425) (lf 303139))) (node (node (lf 188423) (lf 35737416622125) (lf 7315726405) (lf 12885426183)) (node (lf 237589) (lf 103916399599773) (lf 811091) (lf 105565599039546)) (node (lf 4228112407) (lf 112163408068740) (lf 3244303) (lf 4228112407)) (node (lf 56628540153895) (lf 1531274456747098132) (lf 3342667) (lf 56628540153895))) (node (node (lf 110512261111941) (lf 132503030833297) (lf 108203214782563297027211302) (lf 102264782405656)) (node (lf 100615985504407) (lf 69823216705583) (lf 8523833435) (lf 126456722931776)) (node (lf 53328528777241) (lf 114362699792580) (lf 3178785) (lf 53328528777241)) (node (lf 22542605918217) (lf 5973401673) (lf 3408225) (lf 22542605918217))) (node (node (lf 1433759) (lf 169328549068820) (lf 893035) (lf 117658213859356)) (node (lf 84628054252200188107210760) (lf 140200551866527) (lf 17114718431) (lf 126457259802696)) (node (lf 123705863938193) (lf 7315628109) (lf 3391797) (lf 123705863938193)) (node (lf 1053944579064422562) (lf 794717) (lf 3482023) (lf 1053944579064422562)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 12986944728738600517664) (lf 3408255)) (node (lf 3422724115) (lf 35737953443865) (lf 16175194349) (lf 139649520484396)) (node (lf 6936696433977169445004) (lf 581699) (lf 3449251) (lf 139653412798566)) (node (lf 335909) (lf 132506252353681) (lf 3547567) (lf 335909))) (node (node (lf 1237127) (lf 35737416572945) (lf 1603340847951921220) (lf 14362402902)) (node (lf 85772108734610) (lf 105565801250972) (lf 8523800679) (lf 117660227125306)) (node (lf 12819112095) (lf 127008023060679) (lf 3211543) (lf 12819112095)) (node (lf 127004935774371) (lf 1761367) (lf 3424597) (lf 127004935774371))) (node (node (lf 110512261243017) (lf 450611) (lf 130857387475110) (lf 109961363914776)) (node (lf 118209782145171) (lf 96114251522628260181950494) (lf 25502367836) (lf 14362001475)) (node (lf 53330676293657) (lf 114362699776136) (lf 3309863) (lf 53330676293657)) (node (lf 97318121824393) (lf 6510288969) (lf 3391845) (lf 97318121824393))) (node (node (lf 2214731789) (lf 93696104703966975552176150) (lf 7315497005) (lf 100066832859176)) (node (lf 720660063086346376) (lf 9371810785588483047582) (lf 2089185) (lf 14362992726)) (node (lf 2617548835) (lf 15906480325) (lf 3522869) (lf 2617548835)) (node (lf 11068532859376786243596) (lf 761933) (lf 3473779) (lf 11068532859376786243596))))) (node (node (node (node (lf 9518817198302440767492) (lf 8707709976289488486540) (lf 69825498701911) (lf 3187075)) (node (lf 5436088337) (lf 12752183446) (lf 69826438291503) (lf 11274936360)) (node (lf 1269787) (lf 35738356162593) (lf 1843393) (lf 1966287)) (node (lf 11476967587) (lf 778319) (lf 3506487) (lf 11476967587))) (node (node (lf 11074084997) (lf 12819226795) (lf 15101206689) (lf 10201653272)) (node (lf 1677893651) (lf 104466222637226) (lf 1007735) (lf 109963377180726)) (node (lf 2214846491) (lf 1613893) (lf 3293449) (lf 2214846491)) (node (lf 95119098552483) (lf 5973368853) (lf 3424585) (lf 95119098552483))) (node (node (lf 40134926082057) (lf 132503030849709) (lf 1892455) (lf 1966087)) (node (lf 47832447000599) (lf 69823350956091) (lf 7986667575) (lf 12885450816)) (node (lf 12819095703) (lf 44535120453701) (lf 3490073) (lf 12819095703)) (node (lf 127005875298467) (lf 122609976533143) (lf 3408215) (lf 127005875298467))) (node (node (lf 95118293049477) (lf 3825623077) (lf 7315742763) (lf 126454038577176)) (node (lf 31338296188951) (lf 106115691372719) (lf 69826975096895) (lf 15436636262)) (node (lf 106113677910173) (lf 1925325) (lf 3309867) (lf 106113677910173)) (node (lf 96768365985928) (lf 6376104027) (lf 3359079) (lf 96768365985928)))) (node (node (node (lf 1597573) (lf 3288719403) (lf 123710025162911) (lf 3416479)) (node (lf 14026940553) (lf 4362543159) (lf 132507192058031) (lf 16107503656)) (node (lf 102814874558611) (lf 1441187619047604256) (lf 3227907) (lf 126458199326806)) (node (lf 2751766563) (lf 1827023) (lf 3522875) (lf 2751766563))) (node (node (lf 13221666949) (lf 16040583343) (lf 811043) (lf 12214919222)) (node (lf 1946361877) (lf 104466155389082) (lf 1007715) (lf 126456051843126)) (node (lf 2080595991) (lf 630853) (lf 3326221) (lf 2080595991)) (node (lf 1368103) (lf 5973254165) (lf 3195211) (lf 1368103))) (node (node (lf 110510650499205) (lf 97318390276241) (lf 108203214782563847118798918) (lf 85772107743256)) (node (lf 87421443301523) (lf 69823350956079) (lf 1007707) (lf 13893107776)) (node (lf 35736342749209) (lf 99135754527523827993837576) (lf 3326235) (lf 35736342749209)) (node (lf 8486322024707295297670) (lf 122060220711062) (lf 3318163) (lf 8486322024707295297670))) (node (node (lf 9961593105864873607174) (lf 169328549183508) (lf 16040943787) (lf 100066027552796)) (node (lf 84628054144109948558278664) (lf 105015911309471) (lf 14093884496544902398014) (lf 17047249022)) (node (lf 106113677893785) (lf 5436448837) (lf 3178801) (lf 106113677893785)) (node (lf 102816082665643) (lf 6510321755) (lf 3211631) (lf 102816082665643)))) (node (node (node (lf 1597587) (lf 4228243499) (lf 53332690018337) (lf 3539325)) (node (lf 7674638256168252833928) (lf 4362543145) (lf 9372026984762365821102) (lf 117659287601196)) (node (lf 10478164982626875818004) (lf 12953575585) (lf 3293443) (lf 16107962464)) (node (lf 3020234789) (lf 53331750363153) (lf 3408193) (lf 3020234789))) (node (node (lf 319495) (lf 35737416622121) (lf 7315726373) (lf 12886007872)) (node (lf 172037) (lf 106115557073053) (lf 811059) (lf 12482797626)) (node (lf 6375596055) (lf 1630279) (lf 3260687) (lf 6375596055)) (node (lf 30239724199971) (lf 1531272257321074708) (lf 3178833) (lf 30239724199971))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 15973802182) (lf 105563317338136)) (node (lf 118208171548823) (lf 69823216705567) (lf 8523833403) (lf 16107700288)) (node (lf 35736342732817) (lf 936859236700815496) (lf 3457315) (lf 35736342732817)) (node (lf 89462576903014139050622984) (lf 5973401625) (lf 3490145) (lf 89462576903014139050622984))) (node (node (lf 1695903) (lf 1499191) (lf 7315742765) (lf 123155772080156)) (node (lf 84628054252200188107194376) (lf 140200551833775) (lf 17114718399) (lf 16107765832)) (node (lf 106113677861009) (lf 7315496973) (lf 3424565) (lf 106113677861009)) (node (lf 1417261) (lf 6510321693) (lf 3359091) (lf 1417261)))) (node (node (node (lf 872488965) (lf 11879702695) (lf 12986944728738600452128) (lf 3441023)) (node (lf 1812127763) (lf 1531963) (lf 16175194321) (lf 102266795671606)) (node (lf 8117414157133615939732) (lf 680003) (lf 3482023) (lf 17047617662)) (node (lf 2751766533) (lf 712787) (lf 3211591) (lf 2751766533))) (node (node (lf 1368199) (lf 11215841098488869093392) (lf 1603340847951921188) (lf 15033171975)) (node (lf 83572884127876) (lf 1564735) (lf 8523800663) (lf 123157785346106)) (node (lf 14966595743) (lf 7896134315035445444742) (lf 3227927) (lf 14966595743)) (node (lf 100617059377319) (lf 103367511432038939215151174) (lf 3473749) (lf 100617059377319))) (node (node (lf 9887797112474236461060) (lf 483379) (lf 7047274569) (lf 10201194520)) (node (lf 118209782210711) (lf 106115691405495) (lf 208915397443676) (lf 14362894422)) (node (lf 53330676293649) (lf 630851) (lf 3375401) (lf 53330676293649)) (node (lf 792726454291169416) (lf 6510288921) (lf 3424613) (lf 792726454291169416))) (node (node (lf 3288473613) (lf 93696104730988573316399126) (lf 132507057873069) (lf 102265856147496)) (node (lf 87971199107220) (lf 9371806279240076607646) (lf 2089153) (lf 15033172047)) (node (lf 2885984291) (lf 15906611405) (lf 3359031) (lf 2885984291)) (node (lf 103915460059301) (lf 761885) (lf 3539315) (lf 103915460059301))))))
set_option maxRecDepth 524288 in
private def p2190404 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a2c7c59d0b1d162e30d858a8eb702443c0475781ba0a1a2d7c61b0eb5091e12a824700f1152e0f882a68a1f01643ab4489816e0424003850f0a950d861b084890b5e18242f7485981be0a1a400c80104dd0e061bf8381040d1ffe3ff84dc879f03641e7428380f200f401f828290af0ad40f9c1f3054d21560ce865090a721241d945558aaa01ba428c41b068e0efa0b0c06f02c2155629886070aa90bfe039807105fd15de05a8576909f132c26e45378be214da426c25d0fbd212e35f86c5080e1af23abc39b0ead0cd61918334907320e419a835c819f02e406780fe909312d41d58440908f034c1e54845873e0ed222ec391071a1172421c287050a03543d2480f866e203a420c1bf05090fa626583e8907f00b4060483d80ba040a3b4c4830ed10ba605d810485cf0ba41738078901f0c9c1aa451d901e1474136483b84ba1d6241cc323064a0d523bdc2570ef50be617b82f900f120de06c8102906b137425883b289270e7c1e141c18382124c22c457784de0fa62bb83e909b920ce0628401079520c60d381f1040906f60d381bd03e2062a417c1c1091f123c22c482d84b6016c0f2482b84be09ca414c4cb09dd209e0e1845909ee0a12412c14b0845208e02e835c891b123422b48218e3a1314359481f8e26131c359481d86561e4a40dc26f10331d8c1da481789a220561fd84dc827f04ec09f83ca8b6b16d41b045758aea03b2146c1af05191fde21584610faa1fdc21f4351872e0d423bfc289050e08ac3bf4813901620462e084dc901f12cc25b84df0bc210fa406c05d06b110ce21884330e55202e1fa83b4901312c41da480784ba09b2402c19d04ba09c2401c29904e91d1e1958746900312e41da47ff8b820ed23fec1bb01c10a9608682a48f23094c12280788e471c8c037478389b217863c885e08a8f1e0c2a345458c0a1512299c53300dd1fee0e182848ff3037414445b18b620d823fbc5dd0ac11d1e215843c8bef10ac1cf84c3076e1d1c2dc861b0bed1fd606c83cc8fe702d43f8c3f70fd91fbe22084b5076d1fb61ee87ec8a930cac2a447ed86560eea3f5c15d06191fa615f82848fcf036414347e581620eda2d9c1bb050914561b085150b651f8e034820a8a3f17642a3451d8aee15e428e851f0c22178426f84af087d1d7612f875882d705ac3ae47e181b20a223efc4c5036a09e23eec035006e09f23edc4bf0996101c1fa87d989de1eae3d584dc8faf10fc25784da8fab11840da81d88c3312cc25686188fa702c413a45c58c3617122c8c2df05510b7603782dd0a6e17c42c847d181aa01e23e7c2cd06151f3612580788b5b070c22d450b8a1616b41b047cb81b21e623e4c25f04d91f1e304850c8f8b132c26d43e98c0a1842114c46d092e08bc11482a6828b05141f4841289e70e7c1e04083869e020c1a544f189e6129c27847c389ae0a823e0c0630f6d1efe25784b30e631104398826c8f270fd4290c52104e612cc25c84dd0772170630885bd8c0a16f2290c5770af6147429086110b821e4a213c13b084d1ef626082d304f51eee25984dc8f6f1edc03c810d05de0aa23dbc1ef0f6d1ee62d783608f6f0bb415345518a42154217ac2f305ea01e23dac1f105590b8e17082e28f67101c27747b1848601e23d7c2f1050d1eb6176807883fb06fc176828283db07e40fe846703d91eae3b5860a8f5307940c281e68f4f0b7c14347a5837e01e23d1c763076d1e86189877704e91e7e12881e68f3b0be4143479b8386078a3ccc33d07991e5e265847b09b51e5626884dc8f270ee425884dc884f109c0bd477d83fa1df426d47918bea184a3c7c1bb05111e3600d878b86460c941ac47898e621102171c2e300f11e1e2f085f50b7d1e160df82e705151e0e2ec86148f0308843bfc13d00f1154e1c5838d06b5148e29185528efb184c2b5c5f50ad51dee12480788bbb183c2ee477983ce07940c281ac86f30d6c1ac8379066915261cf83b684b314f43048548849b096412682510dad096634a82590d351dde39285968acb18242b245df8c0a177a3bac6810a0a1a3a226c44d09d9156e2f8855a8c331864185477389d61dac2e9455f8afe157a3b8c06f06c214cc30485ae81c30a14144814701c11dbe39d83128baf17642eb4765883a1836306860f0ba9186627687650c31162629185888edb0fdc0ac841c8ed7186c30c4769880213aa3b3c61f0b0718142c145c98c3e18142e447658c3616522bec5230af915d62ba860f0a8510de25d84dd0bee186c3054435886a184428e85770b7a09b421c83b2886b137427084b3086e10d413683b30ec70aec2bd476187fe13723afc18d03cd1d760bc80788eb717dc25d453b80c6082a28dc06f0a3614ea3acc19704d91d5e03180968eab068c13647538312073a3a8c0b104dd1d3e21d84e08e9b097413c474b84be1d260ce826c8e8f0e7c25d474585320c323a1c7290c210aee29085c083eb097c13741878576082c103818703e91cfe0ae873e8e831cec186473f861a1cf626e873b8b2e1ce6307860c8bcf186c2f347378b2a15fe30d857e8e6b001c037850d0c1214ca288c0070a1f14442874733887e1cc62bc872f8bea1782396c25d04dd166e291859a8b77183c2dd472b800e0d8428786030b611ca628e85768e4f134426d47258c1e15d2391c5310c0e15ba390c32b0765) (q (ReplayFast.packedGroup 6 0x1dc244ac3f50162137444a86149163026c06448af8d7a0e7c35f83f50d8a212c26584bf09ba182c30886150b8a16f4456c5d707b20eca306c4d90c1a106a453c6c30a061afc27d88ab0602229c32a83d30d7a03643f383cb051208ac0a482fa89f3036414384f9079522ae35a88a98a0a1b0a453c6c30a060f7c35f48a587ea138221dc61d0e721f121dcc5390b5e15f42dc860b04e60ee421d84de8b0f0a240e1833a87e7161c2c185cd0c3e0fca451c5190a52017a3b3c39f077d1b6e25a84428b9706743b343f3878212c433943ed87da0fcc36d40c388be10ac06145c782b202d4189877704dd075612e87488187171c2e585dd0aae16a4220834f03aa114a05ec0bd0016030a450c39f076a0efc44fc5bb0b8d18060588600822f02c408b489d8b5e15ca44dc2cb1133054418640c1820604040b680c0912f1d8c13747cd87ea184430a85bd0bae202c21180a5029604122cfc4ab073e0e8c229850d0b3e0c723c3c32b08c61fb43c384448f730694138452b84b61f32098c25d059a09ea08bc29b033a1ee425b84b50f4609c2030c117023204c4030852b0a651ee60ce87b8912b147c2eb80f1106610723e8c2e7050a0a1c0e487d08edf1dbc27048938a9e11ec448c72f0c26136a3f2c4bf080e13aa3dbc74304d910f625f85c50ed60efc3db84ea833f0f741dd87e506521dc20c8c3dd07ea137430885df0b7a182c19584630fda10f444783b308f211d425c84ab074621242da8191033e1272377c7430f29153e23d86ee8397116c22b822d039510f61958463087a12d41d9409f8546027c233c2a10546119c084854f0b69223e1d083f1110e13723b9c773083522361eb884491170cf422b845b0dce08b41b4849691130f7c405473f87ea1cfa443c6110b7a0eca43ac6ff10e92216379833d0e19220e1d183b690fb0c7c43e4129825204dc20e4127858a0c3409382a286c308541b04881890a113a43fc5b1085e144243ec87b0ee2053c168830c90f708dc167830a8ae3071c22c40f588ca1dc2066c0cd01e909060378571048121e632586ed0ee121de32386e90ee121d631f86e10ee10c7e11e815b06250bae1758286825f04bc151431b863e0c6c1d948738fba18b2438c15b0a2d21be20084ee90db06743e9486b818a0a1a434c2db05b214ca433c5ff0b612196130826303362192146c2bf0519219628887b290c705641864629858e18a2430c035006603d242fc383070e108242ec23705860c2a428c0b103e904ae095812d09dd1fbe1c4838709d50c8618f83210b5d1f0626b84090f8106460c8842f109216ba3f2c3a107da0ed23e0c2d709dd1ef63bb826c8f7311042f285e30afa0aec13884b90fc91b9e37383cc8f6f0cdc24184568f670b3c16885168ecf10ac230843e8ddf066421f46eb82ba054c33b46e781be104c1e446e389ae19ca36fc45708b608b424b46db815602dc39546c986561102352c3ed07e616d2341c397072a18e2339c4bf0f65196e0da86498856114a322c48308b118f6231832b0fdd18e620184090ee1159e1d183b483d31d9c276400788d2001c2b381e884b3027c0848259019518a611c830a8c370eec211832707260d72307c4c104f118261fd8159022d181e34386830e69181615a80630409180e0d7827d018a03fa29dc2b50a75124624884708c0309742fd826f0e4a16022ffc26104c61442155c10d05de0aaa2fec2f1054d0ac60268096848b0ac41228253054b0b8c15280788bf7097413d45f98a2211e42d841ab840e081423f8019001e06aa2fac2b50f6d006e324801a8be319042fd45ed8c4e17e22f5c62f0be9176631b85f08b9f18f42f645938c8a17aa236c6290bb10e1632685ce86d718e42c9432580820c921a1c22f08d9089601f822486830e341a1433f871a0cfa19dc38d06810c761c2831d0675006600c836a801f003c1b54017802e0daa00dc6eb003517ee371801a8bf3196c00d45f58d4a006a2f8c6c9003517b636f801a8bd71b9c00d45d98ce6006a2e7c6ef0035164e36d801a864b0c9400d43238646006a24ec593093915a62c985688a9f164c2a7452f8b2614ba037c5cf00dd001e2e780068a4f173c29345138be2144a264c6030991156630185588a7f180c29f45a18c0616822cec6090f711436304850c8a57182429545198c0e14622b1c59d0ac515b62ce856c8a6b181429a45a78c0a169a298c60f0a6117362ec85cc8b5717642d541838bea060a2d4c5f50bd5155e2fa85a888d7186c23544c98c02132225dc5fd097514e62ff84ba8a6b17ec25d45318bf212ea235c5ed08d5060e2ab818280df14e403745198a6201ba28bc53500dd001e28b80068a27144c003449d8a32001a236c4f708da127424b43d987b221421b0c38906c110ce19084328f170ad43e04229872208a21bcc78b06f1033e0b280ce884f024c213475384ca1ef20dcc0370371032601a80c889170e24245439987060e62206c387081901260198048867700e419d40cd806a0332065c035019508961128752839b00fc0e641cb807e072a0e7c03f039d104e1c7841286670c8c19944958722125224bc391092d12661c8849886870c941a1433f864a0cfa24dc39109350d061928340828b0e3c0a248099012137242dc33d08ad1f1e19e880c8a6f150429b806e8f03001c3e3853c8aef0ffc2bb450d8a1a) (ReplayFast.packedGroup 6 0x1e406d82870292050c17783cb014603d423780a509a20a6436b88b50a061b4a2bac4ff0a0a1c7a1c5c03f0a0a1c1c14986b1037606fc1c5801a8a8b1b4c28287168a6b0a6436b446f85321b421c5c2e70715119e14c86d888bb0a6436740bd853202f2212c2990bb10e2e212807886c70a4c35840bd86aa1a8203bc23303c2079c10780bd00ed09fe13282d304fd049609283df07ae1c32092c66507a6198a03bc077024a0d5428282930cd10d56149865680ef015401f81bb00ee06fc03c802986c60e2c1c6802906a901de03b85d90cae036c1eb82870da205241e5407780ee141c1738859050e036c2e783d30be1109606d8286824b194c350850707be1ab205ec233041e07840f380998606015401f8299051e197c33086590ca606ec0df81c30bda01e43338099024a036c21582870f3a05240a182ef0cd60f2c05180f509ae12f433180bd04be0e7c08a84370b5e14d41fe83f10c16163423387c4860f01740f3420f80b6079a0bfc15f060e0a840bf820f0e69103e0e38288804b03fc012810287230e4434082990ca10e4614b829b0cad08b609e8681051e19f209ec29705221a82014c0290669013e19e879910b60f2422d86df007a0e44116840f084a0d9c03c835b06aa013c19a41178af61ca415d8611101102b61f08463022d02860e1845d0b5a11641448285008208bc0a38079011a063405080d100ae07943ad883f020902360f0808d03c502860e185ad050a1164117845d00820a240a38079104e0afc2a2813d05be028412781bd03c20794013805b064a037419f40a1818a0af405084970a06128441681e5008602b432786770ce219ec14c84cb0e7d02b605a846f0aea0f7c0564575903a1972237c6650da6054c2ba40a186d211bc15680a10225151614f81c3050a1164144814709ee141c28286790e2e097c05a82730e52184440b40ef82b2101c077415582b203be26583fb0ec902b60aa80ad01de150c2a287390b3205543a286d9102b132c40a487f8386116207bc04707c603da113c2270456062a3f1c4cd08ea136a3e6c42d10fd092612b824905ce01e4395c0d505151b0e06a81028277041409d81008427084c211841d011204e428b46c18592145a054c0a904dd1aee13684b708811ade0ca851082cf05cc0b343e784a21f8a0b3c16700f103d609e869f01ea0a4c1f342cb85920b2c28d85190ade1adc1f783f90b6a08fc35cc4cd08ee136a35bc5190ade137427084cd099e1dc423e823e8cff0fd429e43e787ce03d432ac3f507be14f2318c19504d9187e1f783f90b3906c60d981b10e6909e60628337079903d607a82790d81180e0e9861709b903d645486b5115e1b1409e869f01ea19fc2c1c1b5059a130414a874d0b021c940ea4279827a1a7c45786c5098222a435a82cd099603d433f82790d72074c311829503d20cf435e867307cf1f3435f41d384ba0a542cd857d0b12074c18541e98982116c22b81af090607a43a640f587ce22bc36284cb09ba195445786c5027a1a7c30b859b11521ad414780f487cf160c32a813d0d3e18c435b86bb0c0613f428386c50d6a132c16680f504ba16542cb857f0ed61c9439c826d04de13741f384da84f3187c13c4603827a1a7c28386028c3f1b0c09e869f0a0a180e14786b484f31954452867f04f222bc36280f51155160e1fa86be87cf0dd401184c109961d342fd882909da05f404d83e708ca1caa07ac13d0d3e18c435b86bb059a0c2c186814b010a08cc12e84c1099622e426e87c506ea22ec2b9826d04de063405281e10c06160c30f882909da04ac1f3821501e922ee1ba84c1099615fc3b5874d105213b4095821b07ce03d245cc25d0c16185c2bf857d0e9a09b40d7818d03c109e613c813d0d3e130445c4279827a1a7c2ca857f04f21d3445f88bb0d6922fe27f85070d8a1afc26585970e7222f61fa84dc84f322ac09e869f04ba165c392826d04de008c0be827911770b3445c427b87de133c26e42798b2a15fc09e869f0c621adc35d827b0136127413c88b98d8a22be27d86c2914f137426d837507de16c213cc5970e7216543b584cb105213b43e284dd07ce11941ba85b483a709e40e9826c914b1f3435f813d0d3e18c435b86bb05222256231819d06561efc0c8484b86160c4c44d82c902be1dc240cc23d02be0c4a3e6c5030d8518ce2d485be8aeb0a642ba88028b0f14cc28b850d0bfe029c137453d816214f430b86110afa16f4400453d81621eec26e87510962206208bc32b022d0bee2ef8611114904fe2ef86110f8904f645588a704ee18c435b83010d86140c27d86bf0d8a0fd426584dd0c16185c2e2857d027a19fc14b819d0fa609d41368655014a02ac05b84ad09720984286853d0b0e0364143828901fe08ac09f82fa8b0f1b1435f86bd10961f6c1e082d1019104f636185030d7e0fd427d86c50996137430885bd114e161c35c813d0d7a0e7c1d983270f9904f636284cb060204f432a829902ba225209ec05d01b20a1c1448103045604f417d45878d7e0fd436284cb09ba18442de8633068a22bc3f680b10caa03642c387f491230a5c0ce84450f7e22423e6c6110b7a0fd41da80b10caa017441183930f99167e0d7859e8f471e8c13a48b7859e0b443b848b5873e204e1fa88128ecb1d9426e48b3804a00b40f144f789ee08bc17d4395872a))) (q (q (ReplayFast.packedGroup 6 0x3a6020833e81cb0b9c42c807880ef06fc176828480ab141403b819f0a06141412b8029017a0154237846701d20f8c072429f88be1922075c0150ff902f60cf850504ae119c0cf85030a0a00a426580eb057e16cc05e835d050e0a7c06e8424853f01541fa80e907c60afc1428859037e14ac03c804d03ce063414f40eb833e141401480e9033e140c282805509960fd43d583f50652120c43f8389033e132c2828029069a12f4243848509de140c14c83e10d8e18d434180ea869b067c28283a48653067c26584ed09960f8425580b10ffd067e281850504ae00a432e866b0cae1994265845d0aa6182c30886150ed6169c2de85df0bae16841cb84070cc613dc0cf859109d9067e32e83dd07ea156420484cb0cb2189432f81d1090621fc3338395103a121420c85190ee2067c2928329016e01241a6844906a516461ee83f50b210e56265865d0cb2189432f8667097a2074276848507ea15641ca842289ef19743308627057e16cc142828710b2070c0df80dd0a5601e433385ed009a079c0c684f188be10ac36443978b4200a432e85030cca11741ee85530c2a175c305876b04ae19ac26585050cae1964312865f09e2167c15f82d1060a0b3c20e842107f20e5c1428771038613da2cfc4f10906167a2d0c0290cba140c332845d07ba154c305876b0a0a195c12b866b09960fbc20184f109061d94182859f89de12f443f866689e313c427582bf097a1fec333459189561c822acc39702be108a2a9c2570cd6132c28188bd0cc914863f188a689ef1214333445d8a0a01da0a3c289028e0a121aec35d0c4d02f622e866080ef02f403b40eb81d201541d2832b07ea117c1c585a50baa0d4c07584228873132c27543b9834609ca03bc0770ca5095e12b8308871716ec39c883486bb0044004801308490c7601e803f05110bee0df82f70509095e27182991175077617d874681d30a6436540e7849e013406fc1a903cd015614c86d2805303a414c88bb099603a4014873f017900a601480e9063a039c02a82990c6e037c0ee80f481bf0f7c22e841509c60394284846f071614aa02ac52108ba105427183df04ae03d4072850908de037c02a81e703ca00c40df835d073601e41c5c2ef10b10a7e05881fd914a1ffa06fc52108ba07f406e80df084a1ea40dd805b0f5a0a120fec1fd07960a1c17780790826016c1cd83651071095e14f83df068a0fd426e860b0c2e18442f3859b0b7a0d5418d83a5097a10ac12b863504be02c427b83b9077606340ca8439034a167c0f04257858e057418740e7863a03a407382570aa613dc0c681e1041e0e2a2a9c05503ce063427bc3df0c9d095e18081dd87be093412f81a309ed039e18e80e907be03d416f82850a0a0c74074855910b2039c0df825703ba154c14140e785be0a140df803f0e0e050403c8679041e039c0c684b909ed1566180831d01d2039440b44f781620fd443443a585321b521aac1c308b20a14144814709ed0c76074831d06a9050616f82b3050e0a140df88bf04ae01e40a0859086ab0a642a2431d853222ba074c81101d219a2092c33d10b61da41e440e981d2194c147850506a903a607485050cad03a6184866b082a198431386250cbe00a40748125063a199c19e85ac863b0fd426584dd0c2e166c1d283d30c2a175c30885df0c161dac2f38345097a10ac40e8559057e0c74142885908f20cbc0df852b088601e40c6820e8ab320a420b830e863b12f415f830505a21ecc14285190b4206bc2db831d08aa0e64274841e874b01ec0af830f057e0a1442c87a481d30fd4184866b0996137430a85d70c2e166c305876b0c2209dc32c86610c4e189432f802903a203a433183a50802100c20483c907960cdc19e80df0cce10ac3ed881d08d601ec0af8079061e06fc3f4446b885612f42f384cb0ee2145c23a848508d6156422a81810371207625e82cf090e13b23edc5df0b7a11e4197844304d60eea1d2c41d060a0e92074c3f5080e1f6c182841c81cb12fc20380e481cf02bc1ff87fe81cb0e7c07280e901ce207440548118cd2140c33243db860a1d92072c3db07ea10742e985d50b8a16ec27980e5111902661be8334805302644088028917f0acc0b3831890230a6440888bb8aea1b6445cc4fb0dad204614c8811115f140c28386d691571c6c454c5050da9204614c854507ea132c0c6881107ea0f7c0588889114b12e4434c11704e520fe2658810903b227c27948178da2202628287108e7f14141b14231863208c40b346df8bb21b3e282801a8c9f0fd4058858d822e20aa290c03b007e07921d5c0f50afa20aa04cc0990cd60c2627d8668860713044348533081213ba134c4d90c22177c22183ab086d0266014818d0cd2132c28185050cca195c1fa830306121f6c26e86630c161dac04c8269074b20a427884bd0906216c333426989960fd426e860b0ed61f6c33186590c4a197c200840307920cf433384bd085613b424283a50a420e9c13485ae874b0ebc1d28331065e219c1dc40998996137430a85d70c22177c305876b0cb2189432f82330eca108c200840308120e4c04483c9067a199c25e842b09da120c10a8485094a1dc4239836f088501de1478656805300a433480290466079c0f0820f0a0a026432b402980ee08cc0f381e1041e015401f838b005202f40dd81bf084a) (ReplayFast.packedGroup 6 0xbf405682710dee15ec05382bb11121c5a023c0ad053612f425680470e061b9432187510e521664308884f07fa0fc43f1829c814f140c0274047808e0a6c25f84c109c612b40ce826d0e52166430887c50fc611e4053870d0c7e1b8437f86ad110a0a741f286e6814f140c42787050dd2191c1f8829c808f0f7c0ce815d0536011c25687bd0625011e023829b02ba12b4136857b0e52175c2cc87eb09ce10741b88420808f08f411b815d053612fc26084ad04da15ec394851f0bae1664430885f0fd60b4427387b30a32108429f85b7073203dc02380a7019908ee163830c846b101c1f940c7818e0a4a118c339077d08a60be8734816702cc13a4209890e17fc055826e840f03141e24205832e09d2101c6310a2107ce0af851a835709942d3418987ea1e0c1ca41858e0e140c27d87010e160e341c7813507921bf20b9c28f04ba0b3430741678b3a08d411d8532827f0a4441d412184ba0a3c136410d828e01dc03c40bf87ea1dba04bc30b0e761e5a031c18b056a004c0f8806302ce025c155810d0c0e02fa08ec6550e2d04361238481040d02fe15a806303e2025c15585e30bfa059c1b683670026125405f82b5023a1a3c0868473040e08cc36b82970e0a191c37485e508ea0fc42d8830b0b2e1c941368275016e17fa08ec2b5031a08140ce81aa821b1a3c38d871f027e172a05fc2df0239025e0b38367056a004c00681f100c60054086824505ca20c41038205070211cc240837b031a125408e82bf05c605cc04b8123014a02fc02c86b10d1e176c14883a50ae615e42bf872f109a111419586f4823b07c415a8063002609141028185046104360b382b5002607c4031818903e6080c3ad811d034e178c104810d0241047600981f3056a018c0b3818904061d6c11982bf0d0219f43478247021a0474052822d061608863bb872c840707c4418820709021a3a0f9c2b50a9506ae123868e83130ad40d581890a9506ae0e88167056a07c40318207040a11cc240818d0bb61b5c09e81f2831307440b382b503e2018c1198189041211cc24086d70e361ac414b82fd0fed062611982bf031a04f4101822882cf0ad4009859f03e2018c00c854b055a0afc08681670412081c238818d0466091412382210356062424c85fd027a08a638d855f0d6106260b381f1056a0ab40868189054906ae0f882b500260ab4086806302ce081c12385e30d1d059e0d580130b3e006423f8473056a018c0f882ad021a178c2a582bf0dae1a3c122816705be08142ed871b0d620634215843f052211ba0d5c59f003211fc15a806303e20ab408685e30d1e0a5c0d584730316176c0f941ab8b3e006423f82b500c607c4156810d0bc60bf20c5c1890316080c0d584730d620754394861109c21f141fa871f040313f438b41f38a3a22440de83b104e906f62bc87290e5e18443eb41ab80c607c415a81f30411062e10181bd0d1d062615a81f10556004c0c48247038e062c10081bd03e61a3a0c4c2b50b3e07c40e381bd00c606ac10385fd0451059e0b3801303e20ad40318245040e062418c834308b10dfe30e84ec82cf0ad4009816705c2152a114c22908b107ce15a801303e2018c103824504060dfc0f8818d040e07c42fe82330dae1c7c14b85710906088c0f982bf061618643de437f83e2018c15a82070026091410182330dae1ac415382bf0b550a960f88063056a081c009859f0032152c24882a482430dfc0904607857e152a302c57f0ed604c4300c83309dd088e111849686370c6c055850c8abf1f542af884c8be71e0445845e58e3e132c39e830a80c70ad4031854a8bc7004c418824f0f610bf60ce868e844f1c6c2c186b0840707c415a82a7055a050c03180130b3e091c2f181aa80d3132c339406383e2004c2cf82b500d2018c00c82e305ea0ab40a185f505fa089c117820308e1178e0f88013056a069c30282ad044e050c03c41ab840e12040d542a584420a922edc68f08c21c6a237c25d08de1f7a152c24505f9071623186f6831306140c481c50c0a0a922d5c29506161ddc0ea4351808a0d422d3c2d30c1d168639287390f7609ba059c0b30bfd167e15a81110f690b9617282a689bf0fd426f45918e521556308879689d70fd42a2421d89de0874275406f80de17ca2a9c1350d55151623d81a309a220ac3a184de85530444154452588f213de1fc84e0890f066c0c7851082c715540b141cb867a072a237c5890bc904c6260813088cf06bc32243d987ee02d41cf83d310350a4e149860083ab0a440ea436f8532214209ac3f509961374305876b0fca0f4c2e2839f097e101c30885bd076618542eb83d90ce608742798135071200d420e841b010e0dbc28c85b707310a7614e887c8427217c109433f89860cfa22ec3870d05077622f81dc836300dc0d84449870e18e2213c3d311691096384887888331c1443b42a585660a921f3c62b0c0d0f8e18e877e81d7004c07543c389020f9a1d2c29110090e5e267888e863f0a7418f439588be1d1a13fc4c104fd0d764578544868301041a0433b80820cea1a9c1ef054d0d36215839f06720f5419584530c660eda19fc3d506720e7c215845f065611042ed85e30b8a16ac15d83c3069e0edc0628043014a0402196c05d020a0d6c213810086531d0c27042ed865a0694220419f85be0a12070c31d01c1)) (q (ReplayFast.packedGroup 6 0x29e04c80f6809f070c1454047838609240f2404182ee05a403c400d801a011c27f804f033e095c1e380d9079a010419d8287014e0a7402c8102809f003402384ff0a0a141c18084a7009e15d433487170c8e1c1437484c10d620ec444582f70ee902f606c87a6809f0c042ba84bf102d005e0698100801b003402782e3009e138c45d80bd001a013c0e282e509f613f40e686b1051e070400b8617071e080200bc381095a166c2be826f04da02940c682f902960c4c11981e700ae03ec00b42f981fe041406b82f580ae01e20e6c04703990716172833d091a0dea066c16d00f102f617a804f001a02f434786850a02033434540bd845a0be40e285010de60cac231819d0179071637b81c505fa0e62100c4fb04010be611684ad06da0e3a17bc1910ded0bd6027800d05ea0b8e27d82e285eb013c00682e5067a12341168201067a123425384ad07d10b9627d82e485cf121c360409984aa05b4287400d809e026400641cd8cca033432e4099839a13e404c4283863a0a0c12341cd904e13ec17c4099808e0c22006c04f09fa013c04c82e705ea1fd419d80d90fc20c7414382f7050600340e642f5808e129c25683910cca21541c642e7894e12b417a831706e20b9a04cc277009e138c2238099077a132427c8047094e12b432f86590722199442a826d0e8614821ccc32b017b12a425687308133013c45c804f09f6013c04c839901790fce1e983dd0de1012e05d804b0209026604c8411094e0fcc14b86890d16109c05a80a5068619b2208c31d05060a1414381c901aa01e21a1c05906850fce25384ad0e2e0fa617e838d87ea0e320bfc15102fd0f9602c8078868705b408240bd8e2e1a3c32387050dd2225437b4099808e19a2027c04f0132140c35884c10e3d02661e380bd008e02641a1850907c60f9438c86f9019b0fd41c785c101990f9626086ad0d4e0fd441f80cc87c70cf402e885b093e0d6a066c4ab06560f741d940bd819a02f41f0c5030e3d02f606684c101790f1e41084bd09821aba066c0cd0d221c6435981d50e860e3e25388bc819b08b4260867d019a1ab21a1c81f098212fc35540998cd61304329404f8132013a016c051004a0404149802d03bd026604c8343071e03641d8831d078b1f843fa81bf0676057441e43b183861f821c7c50304ae070c05085ad02e201040748459050a051c02e822f00f21e6c0828497011e00b41b4c367066a208a1a1c38f01330ec41a180d9079a010428487e1050e0f2c0df81c302920cec209807905560da41cd83070936208c018809909490d0e023819f10fe070c33586650a12015425081e107ea0d0a1d8c2570283070c2d68509105e01040748147105a01e2027c141115e0504281871f0282140c25e871b0282140c0278399852e1a3a027c1410a061a3c0a08503097e1c4402784a9095a07140ce826d0af21cbc220832b0ded0e3e02385030cd10e363db84dc8283011c0a0819f04ae030606c83cd00820cec3f08287079608ac0a481cd00f2003600a800d00b203020a0c4a7095a050436c86910e320dc61fa829709ba0db630b857d0e9105060a084a706da03641e6833d071a0dc436686c70c6a1b4c0c886ca86e30e3414b8370871b12ac345868507ea0f741958887109d0dc625484ad019a1bcc0ce832b08c61cc21b6c4bf102e1a243868297019b0fd40ce80cc868706340664141808e199433583910281095e1b684bd097e1c3a0cfc66b097a199a0a0c3f510aa033201fc3430c2d00660a0803f033d005e03c84110795003e00b800f003217c208ec1bd04d9011e02380e3023a0dc402a82570e3d0e0601e804107990dee19e885b079213d4027850886e3011c071811d05360e4427f8690823b0dc427d84fd02390dc6023871f0caa140c38c436d8e3a130c38943438afa1d6218bc6d109861b5217cc71b09861c4217ac68d09861a22173c71509861c32172c6b1098e1c42171c6b1098a1c6a0c2c7e30ee104360c2810c80c70614031418b830a062a16fc1850ef509260c28248828306140a040e5830a039215dc1850fa10aae0c2852a801f06140074017830a005a152c1850f2100660c28018853b06141734293830a1d6a141c18505f109c60c282f4848f06144214245830a0a0a0bac18507c505ae0c2878a82bb06140b540f7830a17d2075c18505c501e60c2807881c31ccc136405b832a17e2023c4c1008e016c05ec5030d61016e2608047016212ac25380e10d59011e25e805b008e140c38d4047897a011c02d868d097e1c3c07187150e3602f432a405b830a011c25f80e300b603ac07b85ad03860284283850300820cf41aa86f70a6a0a2408683e1078e05d4047853d07d610a207bc0eb008e03ce281868e81d7061407184bf008e016c27180eb0b5a21fc0e1831d050a0a240a3822f018a01e4046818d01e61c5c28480b107ea0f7c0cf858d01e903ce0c681c3067a21fc07184ad017a12840f28043016209c42bd851f01e60f7c1f086f281d7011c25584a70d1602c4070c3df1025023e047809503c9016e0c286890b5a070c075804101d2038422c8285028e002c1178079011a016c0d6824f03c9033625680ad87d209b2053c317050d011e02380a70dae02c414d84ab095a0674138857b0a060aec44486d2814f011c25e88ab097e0a6c0e884e3095612b428287110162) (ReplayFast.packedGroup 6 0x17542dd83b3064e0d620a0c1050296108c1c9835a81870ce40618492821703640974099814a1522048c17b0205013e155825b01aa05d43614027813209dc01680270daa1b1c31a804f0086017419d86cb0fea04dc368404f805a00f41a0804f005a00f436886d50dae1b2c19f818d03461e7c34a4027813200b413b80270dc218fc38a80910e1a042c021805d0de604de19c845f01c60e7c1ea832b067e0d3c0ca81a50b4616942e285bb09260efc1db8137013617ca085c099005a009c01680910682042c02786f2821700b4048870d0e2a0cfc0c681a30d3203be3cf850881231fd401e805d067500b618e802d0281013e406850906f20d6c01884a3060d009e04c810b00ba0cec3fa805700a2009c18e83f30122031406880d501de01e42d98077009e0afc0e680f4812301741f98057051205d414381bf01fe01e405282ef01ea135c21380908217009c04c810b007a0d040aa83f28217009c04c803d0682042c0aac80d065a00bc1bc410b8132009c01e831d02aa034406a8509038a0aac0dd81e701de04d4085870e82ab0264013803d0202029409a80918cea18ec36e870f02aa1bc201ec0d90fea040c19d8175079601c404880930826079c411836500620cd2013c0990306009c028805700ba0fcc04c8183063a00f406280d101aa01e403b80f5058e0734027c07701ea0b1c26b81bf04960784184870f0de2173c0d3818908f61a5a01ec78f007a05d407f403d817209241a38592804f02640c18341007a0c741f980270a1100f604c831d0306013c06a80c503d601e40b68105026a00f20f5c1bf00ee03d416381c5039b0c24388403d81aa092401e85b2809f058c1a081010f1e02ec1248593064620341a3402d838603643fa87f9009e1e3c0168324804f04bc0138378825f04bc0814183811602e40c141c5855607920c1c0d901161fd43c780bb0649058e06880b90201026604c86d30d1618fc37086ff039a060c2848257033a0a5c320863f0dfe038c08a807d0d32029c35f80978f9215cc394858b0b32049a03ec4cb04721e5c23d877d012e185c16882cf0b360c4c03e816283071a2c0ce86d3052e132c31f86e10dfe1bcc23181c506562244171847908ea0a3438680e9073e0f5422b845b072e0bdc24181af0b6216d405580b709da14442b487cd0bfe0b1c16781eb030612ea146c0d907960a1c20082bf09dd073604c86d30d160a5c26586410c7e1b8437f8715039a03040ce8461023a10ac38686990e2e0e7c10386bf014e095e33b80a987fe02a430b884e840f097c1c741cd81321c5434586f306761fd41c6870c81530a5c05440e1896612bc070418f8b8a081c146409981321a040c781cd0d961f2c05941cd899618d436386cd0321063e04c80c1016704d436840998132095c04c81cd052e132c09a83f50df618ec36e884f02fe185c33a859b029a21ec07a83490165026604c80d90fea0cf4045828707960afc200818f0d0a0fd4414832b07ba0e2c30e418f814a0a5c1fa88290b42187204cc0c104ae03040c781350e1e1bec31d86dd099605fc1fa842b08c2224c33a884f0d2e185c04c814d01e90e6e09a8710831f0fcc14b818e871b067419f417f852e205430b80a98b3615f4054414d852e05320abc0d9079a103c192414d858e05fa059c0990d2d02a60a680b304c602a20a6c87b029a0c340ab831286d710ac230854e8117036408080ff011605d21a4c4cb07ea137430b859b032e0e340af809c82ff097c2cd857d0b1e05fc1864281882e0c32121c1a703be090c1278078804f035402e82ab03ca079c14080270736091a1a3c407014a02ec05c836b06720fd4450415587ee05642658155109e1ffc30586110c2a12d42f3876b0b7a175c40e83bb084611741a483471101042e0d486970de20634215845f065611042ef8554807b00f414081e505561c42051c10b014503be2e780ef08d90a363b585c50bce0efc25884b509de0a3422940fd80ae05b407e40cd82ca03321e3c4b110de0f421ccc4af09ca11421bfc431090a14c41bf41c187fe07021c7c89d0f91030e19580c2863702d41ec84b3084d063e09a863b0df61b74378870f09960fd4427860b0c2e184430a876b0b3616f42eb881d06e2156404e85330a2e063c0cd848706360e8c40541618e4a16ec400412b843a107420d812b010f021c0b0423b86160c3411e8162824f135c12f823b10ba049c0b182c7010a0c2a01dc03b07c90e3611c831286f70fdc05a884482af08f43d9414d829a055c28b40b3890e02ca1b8c2d111310db620387668133018c388809901ee004400485ce8193098c06440b3816609b20bfc7c903ea0c2c0cd817e86af0cac2ee85bb033a11041ab863d085a10bc1f64357865617742dd88530fd90c5e0a8841c8613101c37185c909e50bde0ce832b0f450b9632586ed0e121c6436c86910df20a5c44a42e38c4618742be85dd0d750a2e1cf861d0c4216ec2e688ac84af04d43444249817202ec2e741cd826a0a5c31d86fb0dba225437841c5832e118c08ec297112611ec25b811c838302d4265857709721ffa0cfc197033d027626583f509ba185c2be860b0ed609b413a809d04c202dc28685110a661ecc204882882ff02ac0bf419f852e1f243bb8628825f05b40ba409f825e027a013c02700620d5a07dc10f014501261a780830091)))) (q (q (ReplayFast.packedGroup 6 0x1ea40d481570bb106ce34a81a308f609a44344109820e19c400e80270d4209741fa84cb0d8e1b341958161036606d435a82d30f2a0e2c1cb860b0c2218742c585bd0bbe13b43e087c30546042c1d987ed08d2042425a814104d6153422184790a2906d606080630bb106ce02881a90f3e1b5a0b0c695034611ec3cb814382861842083c10702c206c6166828f07ea213c0c1c60b0c2e1dac2cd82811051058608380e3051e132c1fa8035109e00fc3054107803a009c1fa884f0c2e184430a857d0a4616f42ef85d702c204d433786ab02b202d430481070fe61a9c02e850907c61abc215861b02fe1a4c128879f03ca0634112882b055a03d20b0c02707ea007442786110bbe154c09e83dd0d4e017428483e30d5e10ac0bf81610d2505fe02e81a308f6110c19383af104613ac25180f50f52079411281cf04560a9a09ec027003a154c1fa884f0c16184430a85d7027a1a4c0a6805d0a1205863cf80a702af02e400b414d804e00741fa884f0c16184430a85d7027a1a4c2de810b0c2e15f43b586a90d4618b4353832b0fda15641d980b70972053420088290306080c3d9414d8c5e211c1e583c9014e035c19d8509105e0bd43cf413d87ea04f43b584cb0d521a8c31681d1034611ec0a18327065e0cac3538823101a1f1c1c983370d5e1834211881d0806057c23541438bbe16f436d83b2806b0fd4166825d051e04d401a80cb0df61b74427860b0c2e18542bf876b0b3615f42eb813102e6022444d872d00d702dc0354139851e04e20a0c4b1010d04f62048316825302dc19881130ec60eea065c0ab02ad01ae03580cb036e14da044c15f062202242114113816e1ee2036c0ab110501ae24e85130a1a1504065806d00d604a418184d30d49029e0d481a70bd5007600e802709961b4c34586ad059a1b840e985830c2e188c3e2884f09da11941ba83f106c216aa043c57f0ed618042fd404f89960c82022c2a702260ab201fc2cd0c09007605383f50996009c350804f05b20b6c31a86cd01c609741168577003a1b4420383d3073e021c2e985c50ed616bc1b68439089610f436a401d814e009c350825d099608b42bb8671009e0b4c35a868107ea00fc03181f705b20b6c31a86c70d9a038c06085d9003a067409e86d503961b2c1ee8463065605840a085610b4a100402283c9066e0d2c1a8845d036211d40558786808b07640ed8045048105061ee81610baa021a09ec25d036a118409e85810bd209f413c865a827b1184215819d04ba1c942ee813d0a6100fe34a803f09b904f642483a4809f029c1fa813d0da2101c1e9839f00d2013c30e86210d9616ec2e685d7039904f6053802707ea132c34086a10c6a1b1c36680e304ba08b409e8401080605040ce81430e4a177439c83a509b202ac05b84790f9a14c442483c908c60cf436541438b0217ec06283ca8283053436a413d899609742bb83f50c6a1b3441486230c4216242eb85fb109a1d3406286d503661e6436583dd0281029e01380a701c60fd4265867d059a08b426e860b0c2e18442bf876b0b3615f42de813102e620a4276830d06e2048410d815f082e05f431586870a2e14fc08583e7019602dc422410b8156159a053c0a7021604f405341138286044a09ec0270d521a8c316817e814f04f416680a6839b106c1d9836d0726203a0b0c3dd06ad05360ce825d036a2134230842b0b02161439285dd0b520e941cc88490a6100d601a863a827b009c337813d02c2100401384070d56211c20483f509961aa4351862d09ba185c2cd814d10f603d41a4869300c617ac00e88190313132c1fa84dd0c2e166c43d857d0a2e082404e4161804e04f40b0418389960f6c26587d882c3009c1fa84cb0d521a8c31684dd0c16185c3b5859b043a067440c809c82af0e8c40d41418252021a09cc0b504420c32097c37900620d62060c0b90181042e166829502b20fdc06140fb816a1cb2070c15103e5030e3a0884e806b00d411a87dc810f1074043841a8183034c07d40a789960fd4301404f880e0fd41458068807b0b34163869e805b187c2994027804e029c016871d0dda192c13b803d0086017437c833b026e1fd4389403d804e029c016864d007a0d0406086f9101a14241bc804f00620c1a060c027014e00b401e87130e3a0cfc0c681a30d3a1e7c38f40a7804e029c09c80c30d221c6436c87090c9609dc085867b0282014c284815700760354067840f0709029e06180270d221c6436c87090c9609dc060871307a605841cf80270d221b6414b871d08c2010c326812f0a1210ac0ce81630d8a029c34e811d08f603820b1c4d1040d04be38e86ed0c9609dc09b86f88187009c06181390d221c6436c87090c9609dc0978161821619ea09cc71907a60f7438987cb0df104be06180270e3204e438983d3004e030c348819d0db20a5c38c864d028214240ab812f07ea035403c8343014a045c13a41578392123a0a0c02705c904e60b180d902ae02ec08040c3804e1a4436c87190e12192c13b80c30cf6042c1e980c10e25042e1fb80b502b20a5c0b085970baa0c4c186876d047a08dc09c851b05ba174412f83d910360e8420640c38d221c7438c816302160d041fa871307a60e7c14b80c3014a02ec1da83850b8615f40fa86c500c6081434e40c38e260f4c08080c501861be4389839f0282) (q (ReplayFast.packedGroup 6 0x156c0dc40c9873e09dc2e2818f0b5e124c20580c881df0d1419d80550fea01b4281871b00da015428184cb06561c441ea833f04d603ba079c06d052e03ca077c2670bed03b60ae80ff020a035401d40cb8cf20cac1ff88870ec1030e1cf83d5046102761f884dc8103117c1a6405586020e4402a866880db138c180800e809b056c29940358656050c26c400f802e003c32b86d307be19fc32b839100aa14d2007c035009a1c5c03682bf059a0b1c35680f5010206340ce868b001e068c34c400f850e031405882990f3e010c00786770dd60ffc07685a10a85003e15a885707860aa40074081859a1ab415f80b105321f4c2bd851f013a056c3d0808110d603b204ec7290c22213c1f887c506ea0b3c16887e310e901b626587170c8218fc37086ff01620a6406180cb0d1603bc1b787d30e5a03d40c686ad020e1a64128805b0e2a03043a2830b02b6053c036881d0c3a1ce43e284730139030626585950b2e1dac2d084ed07fa12140d280c0820f0a6407781a30fa503be26582990ae61ca43b585990c2213b43a2830b0f8a213c10a815b029e0dd423283f110e9032e14c863f0dc21bfc044886c818719dc37580b387fe030a04ec0f704aa14ea044c4cb053215cc394876b0b321844276874510f60c7c3e2884f029e14cc1ba846500ef0fc42ce404d812200d600b86650cd200d415f82cd05a20b3c329808900aa0c7402682c701e901362d981350cc6189432c865f00ee0a1c42c80dd00f20aac2f6807b009a1d7c04e408987ea213c30b859b0c4a196432f865107222064059403587ea213c30a85d70c2216f430b859b0c161dac26586690c4a196432f882909da102406581d100aa060c185810b0112085404e85330a3215bc01a823e81970fd4427860b0ed620a420486150bae185c2cd86250cb2197c328839110f6060c04480b281831c942d0826f07e2219a059c09d03360622048c2990ca901b6391823e80b7070c0f0402784c6032a00ec4d5080613ba00bc0170e320fd436c80270d661c24376864b051e00742cb87250e72168409084dd09c202dc05584cd099e016a00ec0170e3200741ee86f907a61c4c01386b30db20a3c32687090dda192c03686170afa0484396818d014a02ac0778691060e0174284813b055501b638c86b30db20a3c44d83f50e121bb4325879509ba138436284cd099e02cc34e847910961c7c119806d0d220c1c02e81a9034e07941f18385039e0304069807300ea024200ec0170e320fd436c80270d6600742cb87250e720e2c3a78120803b0a3c12e83f50252032c38486ed0c96226c083860b0c2e18542bf857d0bae04843968195003a1444164851702be084c1894107851e226c12e83f50252032c38486ed0c961f8c26e84e10962133c23c881b086a16d442580a5093a065409087bf0af60c9c19585d70df201b4348882300ba0e4c412810480db08f403640ef851e226c40c82e703a502ce44d83f509c21ae423e8167109502163aa847b0651007601185fb01360072036c237084901ae055889700d90076147830b061a1d3404282110451005e00e8017004e1ab436984cb059a18fc37086ff051e02cc053871503d201ac074803d0ae6165409087cf031a08cc183403d859a15fc3b5803d02e501ae147825d099618fc37086ff077a00fc44285730b72182c035832b0242044c3e287e300da0e5c02d40b3851e097426582cd0c7e1b8437f839f07420e8c38680870ae6182c3f181130242016c3e240a7851e132c12e82cd06fe029c2b9860b02421cb43e2884f004602ac1f883fd0bf210cc0be85390b1205ca053c25d059a15fc3b585af089a05ca035c5730c161cb41d6884e809f16443aa40358342064c2864017816600d409a86d1003a0fd442786170afa132c01386a101c60974027805d0a120f8c36a842b086e005c1d383b904e61a540c6879e802f06cc3cf818d034e06a443486df014a005a027c1350da20fd442786150bae18442de860b0ed615fc26586350d9a1b2c1ee832b0fe60584338812b056a10041e583c90d6a031419d82d304fe00f623384ec806b013c059802701c600f409a86ab036200d201ec4cb07ea213c305803d051e00fa01ec027003a0fd442786150bae18442de86170b36182c3b5850907c60174357806b01de0afc01e81070d261e7c05381ff108e0514157410788560fd442786150bae18442ef86170afa182c2f3805d034611ec2218327075e208c40682750726128c19b830503ca107c0d784e908a903be1c083e300ba20a42008417108e0f2c18780d70466071418387a9044a029c2f581cf057a0ae405d822b020a046c157406b803a0174013813d0cde056405a861a809f03bc071804f07e600d2027c0ef051e0974166802701c60ef40d884cb07ea213c065860b0c2e18542bf876b009e05042cd85d702e604c443987ef1036226c044806a81df009c353813507ba053435540b3820e18dc013801d01660f4c1ee86d10d96017428483e301de1e7c12881a9034e07943c681cf01a604040398075020602e40bd40ef87a61b441ee86cb07c61b5421586950f2e17840bf40b3820e02cc00e8107004e1a8412e83f5021202d408b881510d20ee4308818d0d2a16f43f986cb00ba03ba084c107003a009c350825d07ea132c33881090d96017428483e30daa10ac0d982510f3e) (ReplayFast.packedGroup 6 0x58e00b819082c3005c3b8415f802e142a0aec0170b39056e00b853282af005c28b4153802e0b720a7c0171129032626b80c8807f0a3c01f40fb851e03ea0a6c2970e9502ce03980b2828305e40a040c3873a0502060c5070281003e281850509f6003a00bc0170182050200bc0c3001a10540a680170a0a1c120a6c4fb0e09030e32f80c301221b32061c65f018605041c38389070600341ef83f509fe1c2426587728187197c04885070d99030627e85070e1200bc366400f801a005c061800e800f097c268800d0f2a02a4056860b0afe162c3b58006812b0ad404a8343002203041a9414581a21eba076c17701d9050e08d880c82830d74100802f0e3104f602b8102822f0c54395813281ab0354008404590160d7200ac01503e2018c02240098012045a059c0090165033600480cc8063002401840db8012036a09dc009038901060048040826f002417c40478012011a099c00905bd039600480e4824f0024093413180120aaa096c009054904ae004878c8253002414e40eb80120a4a060c00904e101e6004824680270024075401180f200260048013002203042ec802f070a13ec00d40c18026002400886ce80b7016c0604047808e0302092c1250181028605080c0824f0aec06041238b5a030208fc33d018104760e180c08237111c1a04119888e0cea08bc05d01b220dc3c2804080d3101c2e2876b078201a406282bf050d044e08b872c821f0fd43ca410d80ae0a0a016c2c5058600b43ca410b814e16c2060c71b115200bc060410981a203f414140c189f61c7204dc3f50109025602e813a80f7137403d84da81131ae404a80890b61008e1b5847b0f05001e060802305a61d4c0d587c309da026c0be8006820f03643d740f78f1209ca007c00f0db103ce36b88af117613ec00740f186ba04d445d40cb899a11d426c40c985ae0a8c09984ee806b11ec01a40c782b20c4a061c02f012219aa060c2d50542086427640b784ba15da026c1bb009902ce0bc8041002d01be1c4806f091502a63ca874303e900fe1868737007d029e0d286b6813b002c19a409785e20a12025c04b0ded0246017809701220f8438c40998132227c02140978122080204ac3fd08fa1382046c0890fc61dc41fe847909c10226267809c810f021c05b81a104e9021e28885ff032609b2040c0b504e901fe03180f480fb01fc08c407b87de01de23e84770b69003e006800e80db0c842b9403180620c8a01cc039006e114a017c00d005d01ae1e9837a80cf12ac1e3405584c601aa026c0130485012e26180808087130c061403f801a17ea01ec0ab04c609ba017c0890096132c01780b1007e1ac4046803d0e3500fe0588055059a031c39680870e2100f626586e90e0a191c0258055007a00fc2b987290ed61664308881d061a1f1442787e3009a11e403b403f80aa012c01e80b30cf20c7405884cb0dd21c14323836f0ea21f4c07a826104c606340d181a50182144434d830b061a05ac15a823300ce082c40e8473087500f618e84cb0dd21c1432382bf058e0b3c1688287050a03d406281bf007a1ca430887610f2e1f1442787e30cf21a6c23c83f101ee01ec45b403d8dd21c1432387510fa609840d181a50d36161c03d824501ee216433c871107ae01f2017c4cb0dd21c14323804b00aa01b427183010cd200bc38d80950d62097401e85730c161cb409081130f8a213c3f180ab032a0fc42fc402f809619a403684cb0dd2191c0e88447007e1ac418e81070e220d041cf802f0dee117c09b83d50086032404b80ca811b0c740e18285028e116415f822f00f2120c276808d0c4606342be8802807f132c37487050c8e0154053839f0e2200fc2b9860b0e5a0ea4427404d829e013204cc3d50a91025e2dc817101320412044c50300d9012e03685030095021e043857280fb054c05780f10ec1019e0a788708097042402a868f0c8e1c14374804b00ce022417e87d280cf1ba438286470d1e0b3c168810d07fa0fc437487050c8e1a3c17e87d30e521664308831f0309012e37487050c8e1a3c265805500da105433480a90cf205c4025810b09ba0fac33c87050c8e1a3c17e807d0d3603cc04b80f5056a062c08f8123021e019c00d410b8c16185c3b5859b021620a2025c2bf059a1ac418e8285050e07240e380d501a201e4025801a821b02c426584dd0b42185c2cb857d063e1d4443287d282131a3c0848226821721ec186812d04750426084868e81e3151c0784109821202c426586e90e0a191c02a85db05fa09d439481bd01121664308847508f20b3c168831f09ba0fc420c40b382a602ca084c68f0e36132c2ed805500da105433486470e0a1ba417e80a9023a19e434d817101e603fc08280d102120364388410988560e7c19f81630dee03d40298063003503ce33c87050c8e19a405280bb017209d400d85730e52018c2c58599024e03d2077c05305d1036e15580ef037e0782051c0db014503be155820f00f1015614c805500da140c14786b081db015c082405581e6015403684e3060203b404ac31d0386140c1d885ad014203a40b8805d08b204141aa81e5044622cc086809506d103b6079805500da03bc281831d020e0d0437b802f80ba20340978379060e078c017821f01d9041e06c83c4819310ac19c839f04ee179c3b585af01920a7c40e82610a82))) (q (q (ReplayFast.packedGroup 6 0x741fa80090dae0064003802d0cf2024433486e90c8e1bdc1ee832b0716165c2ea855900261c4400586b1051e226c0138017041a02340ab8617014e15f40904017819a04da009c6f7003a003437483bd073e004c074801702461ac200ec0090402001a00cc009000e00b433c86d7012219a405c80bb00360074358801907ea080200ec0090dae001c0488669005a19e405c80bb00360294147825d04de1ca430882010136043c03f8030803302940dd878f028e025c07c80f5009a1514018401787ba0fd400486d70dd2191c19583b30b8616f42be861101960a3c090839709c2015400b401386720f4c1cf83f50656117c1d985b90b7e16f42e285e70aae1cbc308804301060d2c1ca80cb06e600e2004c301002619a4004802b0cf1004e07180330cf2030405880e3002603d400c80290dee0fd408786110b7a1fb200cc01301ea02c41fa80a880270f7c05883f500321ac41b181128013004c15980f50cd200243588115060215d400e80c08027030427f871f099600dc33480090d6209740b7811506020fd400e80f5008a04d426e87110c2e15f41dc80a5004203b40998013063101161808031049a018c022801a803b0fd4265825d0cd20034374864705a6043c09a860b0c2e18442bf858b0ed615f42de82a30092032400e825904fe060402384eb04e61fb4126818d060e1bda023c0ab091100de27f871f018204d438880410cd2195401b8363062a1d5a020c16f0172034c07f403787ea213c30885bd0c161dac09a871101c602c41ef8655111201041b18029031a016c3ab80dd02320afc03340338cd202bc04886d701820f7c2ba88150382184401485bd0fe21bda015c6d7016a030401586b104ba15d401984cb0c2e184405b857d0b7a0a44139868f031a1fcc1dc86f7049a0c1a019c8150ae900ae36b80090d1e030405a819d0aea205409a86170e2215f405e802a805b1b5c0488669016a04540e8802d0b8616fc2be80fb0d62002c05083bd023600cc02e8154806710ac397800d0dee012c19584f108be0f5419c82ed02fa011a016c1d1012219a41ff80b50dd2191c100806b02b2002c358825d01f60a3c09c857b0e52171c2a8861100fa059a010c07502d204da00fc1ef0061001612e88bb0dd2013c00f8004800f1c7c01780f2800b1f2400383ef0009007e12e80ac800b1ca430885730b1615fc12e84cb05a61e54393875307f2027a001c6ef0f91000611c859b0626054440c830b0ac615f43ae8197000204fc0eb803702a5000614b8819032e08e40028021000215ac3e4819f0e86000a002c239052e206418580c7032e085c16780050c2615e413683f50f75001601981970ad607e40fd801f06ee11dc02f852d0a5214bc01685ff0f6e0012016c6e909f61bb2002c15f099e01ea000c03304720a5c189815110320c2c06381970042056c0ab856b0aca000400285ff04da1ca4308802f0005008614b881904720c4c0a88033032e0c2c2bc88070f9200bc0a9400386160c4c0a8803302b6159400080e1018e1ae40018153000a01ec267807702d500160ad8565000a0d7c0b881ec800700343e484d104be01b401640018066000c0008021003e09d42bc87290ad618440f686b90059014606c828705d6028c02c81288093099416987c2806b132c1ee83f5033200d2023c5570b52011c02485270ab900e62158039053e113c10d8449091601bc2f7840502b9011e2278453043606e2018c69b09f6141434e802f0d2900ae41580f4802f11e400b400b80161fd400580d9008e022c3f0811d023205d404980a5005603ac0188307104606341938792808f00ac00580d90206017402b87e1037e04740238010806300ac00580d90fc206fc08e803102ea004441e8047829204641e7403180ae0504081402b8fce002e023800b037604340a3813b0e21002e02881f70056011c141807100d2002c0188078801701a4023800b01a21e74032833300f3036c3884065801601440fb81ac80a301a402380090d2e01e40a2805105060bec127809d06ce0df4032818680f301a40188697008e04343cf871080a301440234069808e01a4378828305f601c402b80790856117c015804d049e039c0f385cf031a051435e825f065603dc05a80870ce900ae03c80470506015c038869700561c4409887788057015c03886f10e2204c40f3802b08f6077203cc0e9024501a6023828302860474047882280a30924084404780121b4401787128057096c0a080c30055011602880de805700ac1584041899607f2004c0090082141437b4009808a011c02e8009023604ba020c06901b20102034c08900d205dc03c4069818214140228105014a063402384ff00d20cfc389406980d2101c388406981321c42020c785008202240814045860222ec0608047021606fc06a804101ca202426180a506020f4c1cf804500d216e2072c0d9027a039206ac04101da035407f410b822e077c044c05700f304a403c4047808e015c093403d8e7200f404440fd85361952072c12910820392059c47b09c1028e41b80d9016605d2043c0d1017203f40518010807b00f4043407780ee13da056c3fb0159005e00b810a80f7005c03d402d802e00b2044c017011101de00b8076811b005c04640e1802e03820b8c017114505ae00b884a82cf005c165409f802e027a030c01700c1) (ReplayFast.packedGroup 4 0xc201bc2f3006100d6178803080030a5c000400589fe0012015c1070009001e0078006804b003c37b4023801e191a00cc7e31136006200ec00f0dd10066292827b00310026004802c803305ac11b8160802702d41ff85a0801b003c334400b8e4a00f2002c031001e00bc010800705fa0034265835d07ea004c002847b006a137c07880230dee182c40b876b02490016017835d001e1b5c015802d02de191c010800b003a004400c831905c204a407a86b10522001200ec00f005e00ac016835d07ea033c00e80d707350076017800f0dae05bc07f8025014a1b7c427801d0756185a009c031005e003c36b802b005a05bc01b800b002600c4017835d001e132c32386e9004203c40b188170dee00c4017800f0dae00ac0168041006e01c4039816f001a0144077803b0256007417f403780e201cc007802f0dae00ac016835d07ea132c0b78021006a03c401186f7102e047c077803b06f100ce00780208063003c38f401380260c62016c00f0cf100a608787430299009e03088628043001c3474015802a00c200ec063006100660968030802f07c4018401384a600c2005c2b70061002615a8030800f002436b8007012219a40168679003200741fa800b00ba0d0c08281010506052c06286b1007e0a3c12e82c1010a03d404a80308017)) (q (ReplayFast.packedGroup 3 0x674014802301ea004c0044003847211ec05f4001806603cc14b8033003203cc018819d07ea00740118003047211ec059800b0c2e165c2b680010616085c0fd4003804600740a78025033a0fd400180f5001e0042009c0b5002e004c3c987a10af6165c1978331046e08f42a88026801f003c015801f0e22034418d803d002a006a00cc00f0042003c018822d01e61ac4374864703aa1ca42cc86111032006200bc19d01010046048800c801300ec01680110012005a00fc035050d005e01b801f054d00560048017002a00e4156403d80a600f4082402d82ca00b201ec0bb005900ee0b6802c8073044401640318402) (ReplayFast.packedGroup 1 0xcc000802f01e60304000802f01e603f4002800c800315d4003803301e60a5c07980010062052c00183f50022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2190404 : (runProg 6 (evenMask 217) (s2190404,get4 s2190404 0) p2190404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h30 h42 h50 h56 h58 h62 h64 h90 h92 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2190404 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1115,Z2382,Z3853⟩,⟨(R u7 Z340 7),Z1384,Z2795,Z3984⟩,⟨(R (R Z596 u92 92) u108 108),Z1606,(R u128 Z3298 128),Z4119⟩,⟨(R u1 Z823 1),(R u101 Z1940 101),Z3574,(R u1 Z823 1)⟩⟩,⟨⟨(R u1 Z37 1),(R u71 Z1163 71),(R Z2460 u64 64),Z3885⟩,⟨(R u65 Z424 65),(R Z1469 u30 30),(R u128 Z2894 128),Z4035⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),Z3337,Z702⟩,⟨(R u26 Z881 26),(R u57 (R u42 Z2070 42) 57),Z3645,(R u26 Z881 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1206 u56 56),(R (R u50 Z2565 50) u58 58),Z3926⟩,⟨(R (R Z491 u90 90) u106 106),Z1554,(R u57 Z3012 57),Z4060⟩,⟨(R u71 Z742 71),Z1814,Z3427,(R u71 Z742 71)⟩,⟨Z950,Z2193,Z3713,Z950⟩⟩,⟨⟨(R Z270 u5 5),(R u57 (R u26 Z1244 26) 57),(R u50 Z2651 50),Z3950⟩,⟨Z541,Z1581,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4089⟩,⟨Z779,(R u37 (R Z1888 u5 5) 37),Z3509,Z779⟩,⟨(R (R Z1018 u92 92) u116 116),(R u42 Z2238 42),Z3780,(R (R Z1018 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1127,Z2392,Z3868⟩,⟨(R u7 Z344 7),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2829 u56 56),Z3991⟩,⟨(R Z621 u5 5),Z1623,(R u128 (R Z3314 u126 126) 128),Z4130⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z3579,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1171 71),(R Z2483 u108 108),Z3898⟩,⟨(R u26 Z446 26),(R (R Z1496 u89 89) u125 125),(R u57 Z2920 57),Z4039⟩,⟨(R u7 Z710 7),(R u42 Z1723 42),Z3372,(R u7 Z710 7)⟩,⟨Z902,(R u42 Z2124 42),Z3656,Z902⟩⟩,⟨⟨Z162,Z1213,Z2600,(R Z3932 u56 56)⟩,⟨Z514,Z1558,(R Z3024 u60 60),Z4066⟩,⟨(R u71 Z751 71),Z1830,Z3443,(R u71 Z751 71)⟩,⟨Z961,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3719,Z961⟩⟩,⟨⟨Z293,(R u26 Z1291 26),(R u37 Z2716 37),(R Z3956 u56 56)⟩,⟨Z558,Z1585,Z3231,(R Z4095 u56 56)⟩,⟨Z790,(R u101 Z1901 101),Z3525,Z790⟩,⟨(R Z1046 u5 5),(R u101 Z2317 101),Z3786,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1135 7),Z2427,Z3876⟩,⟨(R u71 Z368 71),(R u26 Z1396 26),Z2843,Z3998⟩,⟨Z635,(R Z1631 u64 64),Z3322,(R Z4143 u56 56)⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z2000 71) 101),Z3610,(R u50 Z868 50)⟩⟩,⟨⟨(R u65 Z71 65),Z1177,(R u57 Z2499 57),Z3907⟩,⟨(R u42 (R u26 Z456 26) 42),Z1528,(R u57 Z2924 57),(R Z4046 u56 56)⟩,⟨(R u7 Z719 7),(R u50 (R u42 Z1732 42) 50),Z3382,(R u7 Z719 7)⟩,⟨Z919,(R u42 Z2135 42),Z3665,Z919⟩⟩,⟨⟨Z181,Z1221,Z2616,Z3940⟩,⟨Z522,Z1563,(R u62 (R u57 Z3112 57) 62),Z4071⟩,⟨Z768,Z1843,Z3456,Z768⟩,⟨Z970,(R (R Z2222 u105 105) u123 123),Z3757,Z970⟩⟩,⟨⟨(R u71 Z320 71),(R (R u26 Z1312 26) u58 58),(R (R Z2748 u113 113) u125 125),Z3965⟩,⟨Z569,Z1592,(R Z3235 u64 64),Z4106⟩,⟨Z797,(R u37 Z1907 37),Z3550,Z797⟩,⟨Z1054,(R u62 (R u42 Z2335 42) 62),Z3823,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1145 7),Z2444,Z3880⟩,⟨Z387,(R u26 Z1406 26),Z2857,Z4010⟩,⟨(R Z678 u30 30),(R Z1653 u92 92),Z3327,Z4152⟩,⟨(R u50 Z877 50),(R Z2034 u56 56),Z3616,(R u50 Z877 50)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1193,(R u50 Z2557 50),Z3916⟩,⟨Z467,(R (R Z1548 u90 90) u126 126),(R u57 Z2928 57),Z4053⟩,⟨(R u7 Z725 7),Z1773,Z3388,(R u7 Z725 7)⟩,⟨Z938,(R (R u42 Z2142 42) u58 58),Z3707,Z938⟩⟩,⟨⟨Z185,Z1226,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3946⟩,⟨Z529,Z1571,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4078⟩,⟨Z774,(R (R Z1868 u108 108) u116 116),Z3501,Z774⟩,⟨Z992,Z2228,Z3763,Z992⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1363,(R u62 (R u50 Z2770 50) 62),(R Z3976 u56 56)⟩,⟨Z574,Z1598,(R u128 Z3247 128),Z4113⟩,⟨Z802,(R u101 Z1932 101),Z3568,Z802⟩,⟨(R Z1097 u30 30),(R u62 Z2343 62),Z3835,(R Z1097 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1121,Z2385,Z3854⟩,⟨(R u7 Z341 7),(R (R Z1388 u89 89) u92 92),Z2806,Z3985⟩,⟨(R (R Z597 u92 92) u108 108),Z1611,(R u128 (R u124 Z3307 124) 128),Z4122⟩,⟨Z833,(R u37 (R u7 Z1962 7) 37),Z3575,Z833⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1165 71),(R Z2461 u64 64),Z3886⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1470 u30 30),(R u128 Z2905 128),Z4036⟩,⟨Z704,(R u101 (R u65 Z1692 65) 101),Z3339,Z704⟩,⟨(R u50 (R u26 Z882 26) 50),(R u57 (R u42 Z2074 42) 57),Z3652,(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨Z141,Z1209,(R (R u50 Z2566 50) u58 58),Z3929⟩,⟨(R (R Z492 u90 90) u106 106),Z1555,(R u57 Z3013 57),(R Z4061 u56 56)⟩,⟨(R u71 Z745 71),Z1817,Z3433,(R u71 Z745 71)⟩,⟨Z952,Z2194,Z3715,Z952⟩⟩,⟨⟨Z287,(R u57 (R u26 Z1245 26) 57),(R u50 Z2663 50),Z3952⟩,⟨Z546,Z1582,Z3211,Z4090⟩,⟨Z780,(R u101 Z1889 101),Z3515,Z780⟩,⟨(R (R Z1020 u92 92) u116 116),Z2241,Z3782,(R (R Z1020 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1128,Z2401,Z3873⟩,⟨(R u71 Z365 71),(R (R Z1392 u92 92) u123 123),(R Z2830 u56 56),Z3992⟩,⟨Z626,(R (R Z1628 u30 30) u64 64),Z3318,Z4131⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1988 71) 101),Z3589,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1172 71),(R u57 (R u50 Z2490 50) 57),Z3899⟩,⟨(R u42 (R u26 Z450 26) 42),(R Z1497 u125 125),(R u57 Z2921 57),Z4042⟩,⟨(R u7 Z713 7),(R u50 (R u42 Z1726 42) 50),Z3373,(R u7 Z713 7)⟩,⟨(R (R Z914 u90 90) u114 114),(R u42 Z2126 42),Z3658,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨Z178,Z1215,Z2606,Z3937⟩,⟨Z515,Z1559,(R u62 (R u57 Z3106 57) 62),Z4067⟩,⟨Z758,Z1839,Z3445,Z758⟩,⟨Z964,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3721,Z964⟩⟩,⟨⟨(R u7 Z304 7),(R u26 Z1302 26),Z2722,Z3959⟩,⟨Z563,Z1586,(R Z3232 u64 64),(R Z4096 u56 56)⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),Z3531,Z791⟩,⟨(R Z1047 u5 5),Z2329,Z3789,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1137 7),Z2432,Z3877⟩,⟨(R u71 Z369 71),(R u26 Z1397 26),Z2850,Z4000⟩,⟨(R Z647 u69 69),(R (R Z1632 u30 30) u64 64),Z3323,Z4146⟩,⟨(R u26 Z869 26),Z2011,Z3613,(R u26 Z869 26)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1182,(R u57 Z2503 57),Z3908⟩,⟨(R u26 Z457 26),Z1529,(R u57 Z2925 57),Z4049⟩,⟨(R u7 Z720 7),(R (R Z1762 u106 106) u114 114),Z3384,(R u7 Z720 7)⟩,⟨Z922,(R (R u42 Z2138 42) u58 58),Z3666,Z922⟩⟩,⟨⟨Z182,Z1222,Z2618,Z3943⟩,⟨Z523,Z1566,(R u57 Z3116 57),Z4072⟩,⟨Z770,Z1844,Z3458,Z770⟩,⟨Z971,(R u42 Z2224 42),Z3758,Z971⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2753,Z3967⟩,⟨Z570,Z1594,(R Z3236 u64 64),Z4107⟩,⟨Z798,(R u37 Z1908 37),Z3563,Z798⟩,⟨Z1058,(R u42 Z2340 42),Z3824,Z1058⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1148 7),(R Z2456 u64 64),Z3881⟩,⟨(R u1 Z389 1),(R u26 Z1408 26),Z2858,(R Z4013 u56 56)⟩,⟨Z681,(R u37 (R u1 Z1666 1) 37),Z3328,(R Z4158 u56 56)⟩,⟨(R u26 Z878 26),Z2056,Z3619,(R u26 Z878 26)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1196,(R u50 Z2560 50),Z3923⟩,⟨Z477,(R (R Z1549 u90 90) u126 126),(R (R u57 Z2929 57) u58 58),Z4054⟩,⟨(R u71 Z736 71),Z1787,Z3390,(R u71 Z736 71)⟩,⟨Z945,(R (R u42 Z2143 42) u58 58),Z3708,Z945⟩⟩,⟨⟨Z186,Z1227,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3947⟩,⟨Z531,Z1572,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4080⟩,⟨Z775,(R (R Z1869 u108 108) u116 116),Z3503,Z775⟩,⟨Z994,Z2230,Z3775,Z994⟩⟩,⟨⟨Z334,Z1364,(R u62 (R u50 Z2771 50) 62),Z3979⟩,⟨Z577,Z1603,(R u128 (R u124 Z3295 124) 128),Z4116⟩,⟨Z808,(R u101 Z1934 101),Z3569,Z808⟩,⟨(R Z1098 u30 30),(R u62 Z2345 62),Z3837,(R Z1098 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1123,Z2386,Z3861⟩,⟨(R u7 Z342 7),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2817,Z3987⟩,⟨(R (R Z598 u92 92) u108 108),Z1612,(R u128 (R u124 Z3308 124) 128),(R Z4124 u56 56)⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1971 7) 37),Z3577,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1167 71),(R u128 Z2469 128),Z3895⟩,⟨Z440,(R Z1494 u89 89),(R Z2908 u116 116),Z4037⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),Z3351,Z705⟩,⟨(R u50 (R u26 Z884 26) 50),(R u42 Z2119 42),Z3653,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z160,Z1210,(R (R u50 Z2567 50) u58 58),Z3930⟩,⟨Z493,Z1556,(R u57 Z3014 57),Z4064⟩,⟨(R u71 Z746 71),Z1818,Z3434,(R u71 Z746 71)⟩,⟨Z956,Z2195,Z3716,Z956⟩⟩,⟨⟨Z289,(R u57 Z1248 57),(R u37 Z2703 37),Z3953⟩,⟨Z549,Z1583,Z3225,Z4093⟩,⟨Z785,(R u101 Z1891 101),Z3519,Z785⟩,⟨(R (R Z1021 u92 92) u116 116),Z2276,Z3783,(R (R Z1021 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1129,Z2408,Z3874⟩,⟨(R u71 Z366 71),(R (R Z1393 u89 89) u123 123),Z2837,Z3994⟩,⟨Z628,(R (R Z1629 u30 30) u64 64),Z3319,Z4140⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),Z3593,Z864⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1174 71),(R u57 (R u50 Z2493 50) 57),Z3905⟩,⟨(R u26 Z452 26),(R (R Z1498 u89 89) u125 125),(R u57 Z2922 57),Z4043⟩,⟨(R u7 Z714 7),(R u50 Z1728 50),Z3375,(R u7 Z714 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R u42 Z2130 42),Z3661,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z179,Z1219,Z2607,Z3938⟩,⟨Z519,Z1560,(R u62 (R u57 Z3110 57) 62),Z4068⟩,⟨Z761,Z1840,Z3446,Z761⟩,⟨Z966,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3722,Z966⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R u26 Z1310 26) u30 30) u58 58),(R u101 Z2729 101),Z3960⟩,⟨Z567,Z1590,(R Z3233 u64 64),Z4101⟩,⟨Z795,Z1905,Z3534,Z795⟩,⟨(R Z1049 u5 5),(R u42 Z2330 42),Z3801,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),Z2435,Z3878⟩,⟨(R u71 Z370 71),Z1399,Z2853,Z4002⟩,⟨Z652,(R u128 Z1641 128),Z3324,Z4148⟩,⟨(R u50 (R u26 Z873 26) 50),Z2022,Z3614,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1184,(R u50 Z2553 50),Z3909⟩,⟨(R u42 (R u26 Z459 26) 42),Z1534,(R u57 Z2926 57),Z4050⟩,⟨(R u7 Z722 7),(R (R Z1763 u106 106) u114 114),Z3385,(R u7 Z722 7)⟩,⟨Z926,(R (R u42 Z2140 42) u58 58),Z3670,Z926⟩⟩,⟨⟨Z183,Z1224,Z2620,Z3944⟩,⟨Z525,Z1568,(R u57 Z3117 57),Z4074⟩,⟨Z771,(R (R Z1865 u108 108) u116 116),Z3469,Z771⟩,⟨Z973,(R u42 Z2225 42),Z3759,Z973⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u26 Z1314 26) u30 30) u58 58),(R u62 (R u50 Z2758 50) 62),Z3972⟩,⟨Z571,Z1595,(R u128 Z3245 128),Z4109⟩,⟨Z799,(R u37 Z1913 37),Z3564,Z799⟩,⟨(R Z1075 u69 69),(R u62 (R u42 Z2341 42) 62),Z3830,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1149 7),(R Z2458 u64 64),Z3882⟩,⟨(R u1 Z395 1),Z1411,(R u128 Z2887 128),Z4016⟩,⟨Z699,(R u37 (R u1 Z1672 1) 37),Z3333,Z4161⟩,⟨(R u50 (R u26 Z879 26) 50),Z2057,Z3620,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1199,(R (R u50 Z2562 50) u58 58),Z3924⟩,⟨(R (R Z489 u90 90) u106 106),(R (R Z1552 u90 90) u126 126),(R u57 Z3010 57),Z4057⟩,⟨(R u71 Z739 71),Z1799,Z3424,(R u71 Z739 71)⟩,⟨Z947,Z2170,Z3710,Z947⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1239 26) 57),(R (R Z2645 u116 116) u123 123),Z3948⟩,⟨Z535,Z1579,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4087⟩,⟨Z777,(R (R Z1870 u108 108) u116 116),Z3505,Z777⟩,⟨Z1002,(R u42 Z2234 42),Z3776,Z1002⟩⟩,⟨⟨(R u7 Z336 7),Z1365,(R u62 Z2773 62),Z3982⟩,⟨(R Z593 u92 92),Z1604,(R u128 (R u124 Z3296 124) 128),Z4117⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),Z3570,(R u1 Z814 1)⟩,⟨(R Z1102 u30 30),(R u62 (R u42 Z2346 42) 62),Z3839,(R Z1102 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1126,Z2388,Z3866⟩,⟨(R u7 Z343 7),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2824,Z3988⟩,⟨Z599,Z1614,(R u128 (R u124 Z3309 124) 128),(R Z4125 u56 56)⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1973 7) 37),Z3578,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1169 71),(R u128 Z2481 128),Z3896⟩,⟨(R u26 Z443 26),(R (R Z1495 u89 89) u125 125),(R u57 Z2919 57),Z4038⟩,⟨(R u7 Z707 7),Z1712,Z3357,(R u7 Z707 7)⟩,⟨Z891,(R u42 Z2121 42),Z3654,Z891⟩⟩,⟨⟨Z161,Z1212,Z2594,(R Z3931 u56 56)⟩,⟨Z503,Z1557,(R u57 Z3015 57),Z4065⟩,⟨(R u71 Z748 71),Z1819,Z3437,(R u71 Z748 71)⟩,⟨Z958,Z2214,Z3718,Z958⟩⟩,⟨⟨Z290,(R u26 Z1290 26),(R u37 Z2710 37),Z3955⟩,⟨Z552,Z1584,Z3230,Z4094⟩,⟨Z787,(R u101 Z1892 101),Z3524,Z787⟩,⟨(R (R Z1022 u92 92) u116 116),(R u37 Z2278 37),Z3784,(R (R Z1022 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1132 7),Z2415,Z3875⟩,⟨(R u71 Z367 71),(R u26 Z1395 26),Z2839,(R Z3995 u56 56)⟩,⟨Z631,(R (R Z1630 u30 30) u64 64),Z3321,Z4142⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1999 71) 101),Z3596,(R u26 Z866 26)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1175 71),(R u57 (R u50 Z2497 50) 57),Z3906⟩,⟨(R u42 Z453 42),(R (R Z1499 u89 89) u125 125),(R u57 Z2923 57),Z4045⟩,⟨(R u7 Z716 7),(R u50 (R u42 Z1729 42) 50),Z3380,(R u7 Z716 7)⟩,⟨Z917,(R u42 Z2132 42),Z3663,Z917⟩⟩,⟨⟨Z180,Z1220,Z2615,Z3939⟩,⟨Z520,Z1562,(R u62 (R u57 Z3111 57) 62),Z4069⟩,⟨Z764,Z1842,Z3449,Z764⟩,⟨Z969,(R (R Z2221 u108 108) u123 123),Z3756,Z969⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u26 Z1311 26) u30 30) u58 58),(R u101 Z2742 101),Z3963⟩,⟨Z568,Z1591,(R Z3234 u64 64),Z4102⟩,⟨Z796,(R u37 Z1906 37),Z3545,Z796⟩,⟨Z1051,(R u62 Z2332 62),Z3820,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1143 7),Z2442,Z3879⟩,⟨Z386,(R u26 Z1405 26),Z2856,Z4009⟩,⟨(R Z675 u30 30),(R u128 Z1642 128),Z3325,(R Z4149 u56 56)⟩,⟨(R u26 Z875 26),Z2029,Z3615,(R u26 Z875 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1187,(R u50 Z2554 50),Z3910⟩,⟨(R u42 (R u26 Z460 26) 42),Z1540,(R u57 Z2927 57),Z4051⟩,⟨(R u7 Z723 7),Z1765,Z3386,(R u7 Z723 7)⟩,⟨Z928,(R (R u42 Z2141 42) u58 58),Z3689,Z928⟩⟩,⟨⟨Z184,Z1225,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3945⟩,⟨Z526,Z1569,(R u57 Z3118 57),(R Z4075 u56 56)⟩,⟨Z772,(R Z1867 u116 116),Z3483,Z772⟩,⟨Z991,(R u42 Z2227 42),Z3762,Z991⟩⟩,⟨⟨(R u71 Z331 71),Z1341,(R u62 Z2762 62),Z3973⟩,⟨Z572,Z1597,(R u128 Z3246 128),(R Z4110 u56 56)⟩,⟨Z801,(R u37 Z1915 37),Z3566,Z801⟩,⟨Z1076,(R u42 Z2342 42),Z3833,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1161 71),(R Z2459 u64 64),Z3883⟩,⟨(R u1 Z398 1),Z1447,(R u128 Z2893 128),Z4034⟩,⟨Z701,(R u37 (R u1 Z1677 1) 37),Z3335,(R Z4164 u56 56)⟩,⟨(R u50 Z880 50),(R u57 (R u42 Z2067 42) 57),Z3644,(R u50 Z880 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1205 u56 56),(R (R u50 Z2563 50) u58 58),Z3925⟩,⟨(R (R Z490 u90 90) u106 106),Z1553,(R u57 Z3011 57),Z4058⟩,⟨(R u71 Z740 71),Z1813,Z3425,(R u71 Z740 71)⟩,⟨Z948,Z2191,Z3712,Z948⟩⟩,⟨⟨(R Z269 u5 5),(R u57 (R u26 Z1242 26) 57),(R u50 Z2650 50),Z3949⟩,⟨Z538,Z1580,(R u62 (R (R Z3183 u30 30) u58 58) 62),Z4088⟩,⟨Z778,(R u37 Z1874 37),Z3508,Z778⟩,⟨(R Z1017 u92 92),(R u42 Z2236 42),Z3778,(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 Z337 7),Z1367,Z2783,Z3983⟩,⟨(R (R Z595 u92 92) u108 108),Z1605,(R u128 (R u124 Z3297 124) 128),Z4118⟩,⟨(R u1 Z817 1),(R u101 Z1939 101),Z3572,(R u1 Z817 1)⟩,⟨Z1107,(R u62 (R u42 Z2348 42) 62),Z3841,Z1107⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2190404 ok2190404)
