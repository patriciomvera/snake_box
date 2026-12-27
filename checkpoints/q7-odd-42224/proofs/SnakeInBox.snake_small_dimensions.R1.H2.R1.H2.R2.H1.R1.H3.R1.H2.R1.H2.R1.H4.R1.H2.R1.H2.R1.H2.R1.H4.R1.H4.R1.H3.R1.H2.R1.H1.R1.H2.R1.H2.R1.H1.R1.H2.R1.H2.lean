import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13892780056) (lf 155653) (lf 155653)) (lf 58827831877675) (lf 909391) (lf 132507057823949)) (node (node (lf 112711552966797) (lf 139650191573046) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 122609976631495) (lf 2023651)) (node (node (lf 84023517438318590189256710) (lf 123159664394326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738221977629) (lf 123709890928797) (lf 17249067231)) (node (lf 14966579355) (lf 55531042021381) (lf 59930162520101) (lf 3227973))) (node (node (node (lf 2483200005) (lf 116558702215196) (lf 2483200005) (lf 2483200005)) (lf 103915728511147) (lf 123709085524113) (lf 7584210991)) (node (node (lf 5436219409) (lf 109964048269376) (lf 5436219409) (lf 5436219409)) (lf 3557187621) (lf 119311307448473) (lf 2056315)) (node (lf 84122707067016) (lf 139100906021021) (lf 69825498701911) (lf 141303419248833)) (node (lf 2886000675) (lf 927851487757353094) (lf 9003074085041038983332) (lf 3318163))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 7449468967) (lf 14295916691) (lf 62129789599792)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 450613) (lf 14967070931) (lf 17114816699)) (node (lf 120409073885339) (lf 17114341535) (lf 9371954918371161129118) (lf 3326217)) (node (lf 55528357404677) (lf 8560262138234951729288) (lf 7181459499) (lf 12482723847))) (node (node (node (lf 13490004101) (lf 16107044916) (lf 13490004101) (lf 13490004101)) (lf 11879702701) (lf 117112149942421) (lf 9445818464107209818288)) (node (node (lf 46732801122309) (lf 14228774996) (lf 46732801122309) (lf 46732801122309)) (lf 12685107371) (lf 68725987057693) (lf 139104664395965)) (node (lf 121506572181645) (lf 17248559281) (lf 1013431976714764496) (lf 3326241)) (node (lf 12282290339) (lf 6241755205) (lf 62129722662989) (lf 15301927012)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 1958095) (lf 132507057627309)) (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311901) (lf 139103053717709) (lf 17114783967)) (node (lf 53328528793629) (lf 125908377215173) (lf 59380406698020) (lf 3162443))) (node (node (node (lf 9463472261) (lf 131951865233436) (lf 9463472261) (lf 9463472261)) (lf 130304812884109) (lf 8265082710607389065360) (lf 110621361578709332567638062)) (node (node (lf 11879456905) (lf 117660629778496) (lf 11879456905) (lf 11879456905)) (lf 270245118056103956) (lf 1008925627905540248) (lf 8389615675)) (node (lf 118757524684936) (lf 139100905906333) (lf 69825364418591) (lf 1157564758318907584)) (node (lf 12013838499) (lf 43985364631620) (lf 6577242150) (lf 3309935))) (node (node (node (lf 1122439) (lf 12214255668) (lf 1122439) (lf 1122439)) (lf 1450159) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362510361) (lf 1810525) (lf 2072701)) (node (lf 981871590655615122) (lf 17114292399) (lf 53332622934096) (lf 3260687)) (node (lf 15369281699) (lf 1695949) (lf 16846266603) (lf 1597447))) (node (node (node (lf 13490135177) (lf 105565330604086) (lf 13490135177) (lf 13490135177)) (lf 16174686383) (lf 121510330671253) (lf 1007699)) (node (node (lf 117108257235091) (lf 15302516836) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 68725718491165) (lf 9445872513900345000124)) (node (lf 990878240020267148) (lf 680003) (lf 1153045214430691536) (lf 3211559)) (node (lf 15637733541) (lf 14832771277) (lf 62129722466349) (lf 16912539772)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 62128917192777) (lf 139104127393965)) (node (node (lf 1302663) (lf 117660227125306) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 9076798001593970114710) (lf 9224480056518695862450)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (lf 68723570745373) (lf 9298167940976811344076) (lf 141304359002337)) (node (lf 53330676293661) (lf 117111747289221) (lf 128108474425541) (lf 3342667))) (node (node (node (lf 10000375941) (lf 100067101294636) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486540) (lf 5839167571) (lf 1080995317913600174)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 12282388631) (lf 6241869851) (lf 8255266875)) (node (lf 32437539397651) (lf 12953542839) (lf 123710025195735) (lf 3252619)) (node (lf 15235080355) (lf 128107668906183) (lf 15638241481) (lf 10200743943))) (node (node (node (lf 1122313) (lf 1597492) (lf 1122313) (lf 1122313)) (lf 1433767) (lf 50583239802900) (lf 132507057856721)) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (lf 1405158271735988248) (lf 68725718605909) (lf 563017030879117372)) (node (lf 51129237069845) (lf 864793395251757214) (lf 123710025212121) (lf 3227925)) (node (lf 15369281669) (lf 1794255) (lf 1941613) (lf 13422878792))) (node (node (node (lf 24740957888517) (lf 12214460470) (lf 24740957888517) (lf 24740957888517)) (lf 16174686381) (lf 9002984002601856041108) (lf 679987)) (node (node (lf 117108257235077) (lf 17046683727) (lf 117108257235077) (lf 117108257235077)) (lf 68723839311931) (lf 123709890978005) (lf 2089087)) (node (lf 1302559) (lf 1728707) (lf 6778806307) (lf 3195179)) (node (lf 127555161342116) (lf 15906480325) (lf 68726792233005) (lf 94568200896536)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 132506252353741) (lf 1957999)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 123709622509721) (lf 138554908639444)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 9298167940976408625308) (lf 141304358772929)) (node (lf 87046201075363972919787536) (lf 8412670172895966150788) (lf 9003074085041039229092) (lf 3178845))) (node (node (node (lf 13221666949) (lf 109962706092076) (lf 13221666949) (lf 13221666949)) (lf 3288719403) (lf 5839151123) (lf 62129856946257)) (node (node (lf 3422740499) (lf 14227767363) (lf 3422740499) (lf 3422740499)) (lf 135801968320663) (lf 14967087323) (lf 16980599003)) (node (lf 87421711769747) (lf 12953510063) (lf 123710025162911) (lf 3350935)) (node (lf 55528357404707) (lf 128107668906121) (lf 7449976939) (lf 425991))) (node (node (node (lf 84122371432581) (lf 14227767348) (lf 84122371432581) (lf 84122371432581)) (lf 62125695688749) (lf 121510599237843) (lf 141303419314385)) (node (node (lf 46732801155093) (lf 125357748158536) (lf 46732801155093) (lf 46732801155093)) (lf 549472143847866394) (lf 68725987057749) (lf 141304224768189)) (node (lf 3394471141484863324172) (lf 1581121) (lf 123709890961617) (lf 3326231)) (node (lf 3154436131) (lf 1925339) (lf 68726792478821) (lf 14362001415))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 12953460881) (lf 51682885648454) (lf 2007267)) (node (node (lf 954848892909928580) (lf 125358553464916) (lf 954848892909928580) (lf 954848892909928580)) (lf 33539064438813) (lf 121510733455517) (lf 8523825246)) (node (lf 6375596059) (lf 55530505183301) (lf 15369789603) (lf 3227961)) (node (lf 127555161325704) (lf 15906480269) (lf 139104127639781) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747488291) (lf 1712335) (lf 132507057823917)) (node (node (lf 918820095555379332) (lf 105565599039546) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691421747) (lf 135804653068487) (lf 2023635)) (node (node (lf 87421443301523) (lf 125358687682646) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311925) (lf 139103322218701) (lf 17114816751)) (node (lf 1302679) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 103915460010125) (lf 132505178546321) (lf 69826572574767)) (node (node (lf 9731940489) (lf 12885549120) (lf 9731940489) (lf 9731940489)) (lf 4094074901) (lf 123709622395033) (lf 8523849851)) (node (lf 972861642219094152) (lf 106115557073053) (lf 53332690001951) (lf 1157564759124345056)) (node (lf 6644129827) (lf 963883583311200390) (lf 7449894983) (lf 3342687))) (node (node (node (lf 188423) (lf 131952938975276) (lf 188423) (lf 188423)) (lf 495422350444281894) (lf 14698602707) (lf 62129655382064)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 4362526745) (lf 16846151899) (lf 16846250171)) (node (lf 102815008776339) (lf 12550856879) (lf 9371950412022486253726) (lf 3162383)) (node (lf 55528894275589) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 12483354682))) (node (node (node (lf 10268844169) (lf 16912449588) (lf 10268844169) (lf 10268844169)) (lf 106114751783085) (lf 121510599237829) (lf 9445818464106941382832)) (node (node (lf 83417800140907063963435012) (lf 14362992726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550758555) (lf 68725718556749) (lf 139104127525053)) (node (lf 121508719730837) (lf 140750441906352) (lf 1153045214564942040) (lf 3178789)) (node (lf 12282355879) (lf 7315628109) (lf 62129722662957) (lf 16107044871)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 1712209) (lf 139104127590605)) (node (node (lf 1187975) (lf 12482895930) (lf 1187975) (lf 1187975)) (lf 3959873587) (lf 9076798002144061571222) (lf 1859795)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 33538661785629) (lf 121510330736797) (lf 17114718431)) (node (lf 53330676293663) (lf 117111478853765) (lf 55531914428452) (lf 3195211))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 6936768500368374268044) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 14026940553) (lf 123158187999296) (lf 14026940553) (lf 14026940553)) (lf 1499191) (lf 1008925627771322520) (lf 8523833451)) (node (lf 118757524668552) (lf 864795044787617948) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 15235063971) (lf 40136872591368) (lf 7382548518) (lf 3252619))) (node (node (node (lf 1237127) (lf 12482723892) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 46734814781461) (lf 141303419363561)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 532533) (lf 53332555817045) (lf 68727664902236)) (node (lf 981886983952629915) (lf 17114292383) (lf 53332622934048) (lf 3293455)) (node (lf 125905692565667) (lf 1679555) (lf 15906726059) (lf 1105987))) (node (node (node (lf 7379382255801213173892) (lf 12214362166) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 9003002018649834406084) (lf 1007667)) (node (node (lf 117108525670547) (lf 16107044943) (lf 117108525670547) (lf 117108525670547)) (lf 35738222026805) (lf 105180088500219139439820828) (lf 9445872513899808129212)) (node (lf 990895282651873428) (lf 811075) (lf 1859683) (lf 3227943)) (node (lf 15637815463) (lf 15906513101) (lf 68726792429645) (lf 17046683655)))) (node (node (node (node (lf 1597587) (lf 10469408796) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 53331750363153) (lf 9298240007368016167116)) (node (node (lf 1433735) (lf 123157785346106) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 123709622509781) (lf 16980549861)) (node (node (lf 6715326495144419672198) (lf 131956697071716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 95507501207548606221221916) (lf 8265136760400524181660) (lf 141304359002305)) (node (lf 53328528744465) (lf 125908377182341) (lf 130307766132901) (lf 3244369))) (node (node (node (lf 11074117765) (lf 102266124582956) (lf 11074117765) (lf 11074117765)) (lf 8707709974640019669132) (lf 6107603027) (lf 1144046262788145326)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 12282290327) (lf 8255168603) (lf 8255135803)) (node (lf 50031738724379) (lf 12953542831) (lf 140202833862875) (lf 3285391)) (node (lf 12013887651) (lf 128107132035269) (lf 16175145161) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 13422362676) (lf 40133852209157) (lf 40133852209157)) (lf 16040452263) (lf 46734747664404) (lf 132507057856689)) (node (node (lf 15944596496389) (lf 116561655005256) (lf 15944596496389) (lf 15944596496389)) (lf 1531963) (lf 51133398294557) (lf 68726725247036)) (node (lf 51131384602653) (lf 1144019870952046750) (lf 123710025212113) (lf 3211543)) (node (lf 125905692565637) (lf 1925327) (lf 62129722712165) (lf 1105999))) (node (node (node (lf 42334217805837) (lf 13893025846) (lf 42334217805837) (lf 42334217805837)) (lf 106114751766673) (lf 9003002017000365523092) (lf 67076786634802)) (node (node (lf 117108525670533) (lf 17047347326) (lf 117108525670533) (lf 117108525670533)) (lf 33539064504365) (lf 139103322218715) (lf 69827243663455)) (node (lf 2214846487) (lf 1859779) (lf 876643) (lf 3326251)) (node (lf 1044931881714614408) (lf 13758931085) (lf 132507057873125) (lf 10200973336)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 59926403964965) (lf 123709085556881) (lf 7584211051)) (node (node (lf 5435957257) (lf 139650460008506) (lf 5435957257) (lf 5435957257)) (lf 12550824083) (lf 119311441666201) (lf 17114783959)) (node (node (lf 84122774184073) (lf 139654083887216) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472891) (lf 1826911) (lf 141304224686305)) (node (lf 1335331) (lf 1630279) (lf 8707908163813707907236) (lf 3277149))) (node (node (node (lf 13221798021) (lf 13892943916) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 102157552558725185994768402) (lf 62129856716849)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 1107986125593821334) (lf 14832853203) (lf 16980598971)) (node (lf 102815008792731) (lf 12953510047) (lf 140202833862815) (lf 3178761)) (node (lf 55528894275619) (lf 8560262142083443769540) (lf 7315742763) (lf 1105972))) (node (node (node (lf 9731907717) (lf 14362001460) (lf 9731907717) (lf 9731907717)) (lf 62126769446957) (lf 119311307530437) (lf 9445818464107210014928)) (node (node (lf 29139004465157) (lf 131954818023496) (lf 29139004465157) (lf 29139004465157)) (lf 549472143847800858) (lf 53332555767837) (lf 139105067180253)) (node (lf 3394471143134332092428) (lf 35738154827808) (lf 141302345474265) (lf 3244315)) (node (lf 3691372583) (lf 1053962173398220994) (lf 59930565189677) (lf 14362402902))) (node (node (node (lf 112710479126669) (lf 125356540198966) (lf 112710479126669) (lf 112710479126669)) (lf 16174817457) (lf 51682885648406) (lf 2007251)) (node (node (lf 1237015) (lf 131955623329876) (lf 1237015) (lf 1237015)) (lf 68723570860077) (lf 139103053766813) (lf 8523726942)) (node (lf 6375596055) (lf 55531042054213) (lf 15772442787) (lf 3326269)) (node (lf 1400875) (lf 663631) (lf 130307900350637) (lf 10201096216))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 1695943) (lf 139104396091597)) (node (node (lf 918828891648401540) (lf 12482797626) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 122609976533143) (lf 2056419)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 35738221912093) (lf 123709890863261) (lf 17114816735)) (node (lf 14966579351) (lf 97926681115943859833552900) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 130304812884133) (lf 132506252353681) (lf 8523735147)) (node (node (lf 11879456909) (lf 13893107776) (lf 11879456909) (lf 11879456909)) (lf 3557072917) (lf 1008925627905638600) (lf 8389615723)) (node (lf 118757524684948) (lf 139101174472877) (lf 69825498701855) (lf 1157564759124345024)) (node (lf 11208532131) (lf 1646665) (lf 7382777926) (lf 3244399))) (node (node (node (lf 319495) (lf 138550008840236) (lf 319495) (lf 319495)) (lf 11879702699) (lf 14430134419) (lf 132507192107241)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 532535) (lf 14967070875) (lf 16846119099)) (node (lf 120409073868947) (lf 12550856863) (lf 1843297) (lf 3211535)) (node (lf 10773132750418740527108) (lf 8560262142083443753096) (lf 16040960235) (lf 12885426183))) (node (node (node (lf 110511187435657) (lf 17046683700) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849709) (lf 134705007239381) (lf 9445818463007429755056)) (node (node (lf 83418980732527781374738436) (lf 15033172047) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16845856923) (lf 51132995575837) (lf 9445872513900345131228)) (node (lf 121508719730829) (lf 565315) (lf 1153045214564942032) (lf 3309861)) (node (lf 819750800901554310) (lf 3984911095072614285324) (lf 68727060930637) (lf 16107233392)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 9076770979996205891734) (lf 1859763)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 68723570810925) (lf 139103053717661) (lf 9445881521099734106334)) (node (lf 53328528777241) (lf 125907571875973) (lf 59380406452260) (lf 3244363))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488486564) (lf 8855446076609906966672) (lf 132507192090799)) (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (lf 30239925518358) (lf 1794139) (lf 8523833435)) (node (lf 1269787) (lf 1135011022429847708) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 11476983971) (lf 43985364631560) (lf 132506789388489) (lf 3187075))) (node (node (node (lf 1368199) (lf 12885426228) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 51132995510293) (lf 132507192074449)) (node (node (lf 29139004465171) (lf 16913031292) (lf 29139004465171) (lf 29139004465171)) (lf 434201) (lf 68725987057755) (lf 68727664902204)) (node (lf 981886983952621714) (lf 17114259631) (lf 53332622835744) (lf 3326223)) (node (lf 11611185285) (lf 1794253) (lf 16846282987) (lf 1597575))) (node (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (lf 12953460909) (lf 8117540287063797563540) (lf 811091)) (node (node (lf 86321931657349) (lf 16107823216) (lf 86321931657349) (lf 86321931657349)) (lf 35738222026797) (lf 105181121531399715726917660) (lf 9335178535360133824700)) (node (lf 990895282651873420) (lf 1614019) (lf 827491) (lf 3309863)) (node (lf 15637815461) (lf 14027432077) (lf 68726792429613) (lf 17046757502)))) (node (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 62128917192721) (lf 8855504637150434525356)) (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 119311441764553) (lf 16980549845)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 95509714830349899919622172) (lf 9298167940976811344028) (lf 141304358904033)) (node (lf 53330676293649) (lf 7822338331541218279556) (lf 130307497435301) (lf 3227987))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 5704933395) (lf 1144045712696787118)) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (lf 16577388711) (lf 6376087579) (lf 17114833147)) (node (lf 10404368998033204142098) (lf 12953542815) (lf 123710025195679) (lf 3293443)) (node (lf 8338730055520019054755) (lf 114912455598217) (lf 131957033566408) (lf 10470088732))) (node (node (node (lf 40133852274697) (lf 647220) (lf 40133852274697) (lf 40133852274697)) (lf 1958063) (lf 414377900465750036) (lf 141303419347153)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 270248416591036442) (lf 68725718605853) (lf 141304224768237)) (node (lf 2213753419977885646860) (lf 1144019870683611294) (lf 141302345490653) (lf 3227927)) (node (lf 1026915284114751620) (lf 1794243) (lf 68727060930667) (lf 1695879))) (node (node (node (lf 86321394720901) (lf 116560447045686) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607917) (lf 9003002018649834291348) (lf 2023669)) (node (node (lf 702645114753925252) (lf 117661971955796) (lf 702645114753925252) (lf 702645114753925252)) (lf 33539064504349) (lf 123709890977949) (lf 69827176546398)) (node (lf 6375612447) (lf 1613893) (lf 811043) (lf 3178801)) (node (lf 127554490237064) (lf 15906611405) (lf 139104396091627) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 33538393350181) (lf 132505178579089) (lf 69826572574827)) (node (node (lf 3288604689) (lf 12885450816) (lf 3288604689) (lf 3288604689)) (lf 837769598262853778) (lf 123709622493385) (lf 17114783927)) (node (node (lf 119307280507029) (lf 139654889193596) (lf 119307280507029) (lf 119307280507029)) (lf 103916399599773) (lf 53332690034775) (lf 141304224686273)) (node (lf 2617548835) (lf 5839069255) (lf 9003056068993060733092) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 116559775957036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 14430150867) (lf 62129789829200)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 4362526773) (lf 16846135515) (lf 17114816747)) (node (lf 120407194837147) (lf 17114341559) (lf 140202699612319) (lf 3211529)) (node (lf 29140078338053) (lf 7969930299079227113608) (lf 7449960547) (lf 12214255623))) (node (node (node (lf 10268778629) (lf 15033172020) (lf 10268778629) (lf 10268778629)) (lf 62125695672337) (lf 121510330785989) (lf 9445818464107210014896)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 4501275802401721630746) (lf 68725987057741) (lf 139105067180221)) (node (lf 121506572230797) (lf 12953559217) (lf 141302345474257) (lf 3326235)) (node (lf 10846928735012479320070) (lf 1679437) (lf 68726792478765) (lf 15033171975))) (node (node (node (lf 112711552868493) (lf 131953610063926) (lf 112711552868493) (lf 112711552868493)) (lf 16174686353) (lf 47834259308566) (lf 2007219)) (node (node (lf 47830836371475) (lf 138552693194836) (lf 47830836371475) (lf 47830836371475)) (lf 68723570860061) (lf 123709890928845) (lf 69827176546398)) (node (lf 10671579287) (lf 55530236715013) (lf 1053967672365564066) (lf 3350935)) (node (lf 32438747504683) (lf 647239) (lf 139104127639725) (lf 13087473688))))) (node (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 1827023) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 13087752250) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187619) (lf 9076798002144061571270) (lf 2056403)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311917) (lf 139103322218653) (lf 17114783983)) (node (lf 1826975) (lf 117111747322053) (lf 59380406698052) (lf 3342663))) (node (node (node (lf 2508919334607006007301) (lf 125354795368476) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 130303739076749) (lf 8855446076609906966728) (lf 8523735087)) (node (node (lf 14026940557) (lf 116561118134336) (lf 14026940557) (lf 14026940557)) (lf 33538661720085) (lf 977398781112287384) (lf 8389615707)) (node (lf 972861642219094152) (lf 139101174472861) (lf 69825364451415) (lf 1157564759124213952)) (node (lf 11476967587) (lf 44535120453701) (lf 7382777894) (lf 3285391))) (node (node (node (lf 581639) (lf 139649520484396) (lf 581639) (lf 581639)) (lf 11879702695) (lf 1744981) (lf 132507192107217)) (node (node (lf 14161207443) (lf 15302418532) (lf 14161207443) (lf 14161207443)) (lf 450585) (lf 9224371956933029675162) (lf 9372081034554964132026)) (node (lf 837756402579759250) (lf 17114292407) (lf 53332689952801) (lf 3244303)) (node (lf 11611185315) (lf 12175328519692063703106) (lf 15906726115) (lf 12886007872))) (node (node (node (lf 13490069641) (lf 102266795671606) (lf 13490069641) (lf 13490069641)) (lf 12953460911) (lf 121510599237781) (lf 1007715)) (node (node (lf 86321931657363) (lf 15034081376) (lf 86321931657363) (lf 86321931657363)) (lf 9224218816401005428890) (lf 68725718556701) (lf 9445872513900345131196)) (node (lf 846763051944411276) (lf 581699) (lf 1153045214564909264) (lf 3326245)) (node (lf 11879637157) (lf 14027432133) (lf 68727060930605) (lf 16912449543)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 129204361715875) (lf 62128917192781) (lf 130307497500845)) (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 68723570810909) (lf 139103053652125) (lf 141304359002353)) (node (lf 53328528777233) (lf 125908377247941) (lf 130307766132963) (lf 3260747))) (node (node (node (lf 13221568645) (lf 11543150636) (lf 13221568645) (lf 13221568645)) (lf 8707655931444491223180) (lf 1728595) (lf 140203907735727)) (node (node (lf 936845489248239752) (lf 131954281152576) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282388647) (lf 6376104027) (lf 8523833403)) (node (lf 32437673631771) (lf 1135012671898615964) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 12013854883) (lf 43985364615176) (lf 16175145189) (lf 3219847))) (node (node (node (lf 1630343) (lf 548916) (lf 1630343) (lf 1630343)) (lf 1433771) (lf 50583239802948) (lf 141303419347177)) (node (node (lf 46731190509587) (lf 17046683715) (lf 46731190509587) (lf 46731190509587)) (lf 532505) (lf 53332555816989) (lf 68727664771132)) (node (lf 1286173) (lf 17114259615) (lf 53332488618016) (lf 3195157)) (node (lf 15369347237) (lf 1925325) (lf 9224444023324234498218) (lf 13422362631))) (node (node (node (lf 24740957921293) (lf 109963377180726) (lf 24740957921293) (lf 24740957921293)) (lf 11879686289) (lf 9003002018649834406036) (lf 811059)) (node (node (lf 117108525703317) (lf 16913129596) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 9445872510601273245884)) (node (lf 990895282651824268) (lf 1630403) (lf 7181475939) (lf 3326247)) (node (lf 96768164659336) (lf 14832738501) (lf 59930162339885) (lf 85772107743256)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 9298226494919463764140)) (node (node (lf 927837191354318982) (lf 131953878499386) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388627) (lf 119311441764505) (lf 16443547861)) (node (node (lf 7896026205551422750854) (lf 139653278580836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557187757) (lf 9298154428528259072156) (lf 141304358904001)) (node (lf 87045020344130017658339344) (lf 8412634141899923931268) (lf 9003074085041039229124) (lf 3277139))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 6107619411) (lf 1974385)) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (lf 16577388695) (lf 4501428942933745877018) (lf 16980599019)) (node (lf 10404369013426501148690) (lf 17114341563) (lf 140202833862871) (lf 3326211)) (node (lf 1351717) (lf 128107668971721) (lf 1925227) (lf 11543830572))) (node (node (node (lf 9739988966106397196292) (lf 1695796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1450033) (lf 50583239688212) (lf 132507057660081)) (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 549472143847866410) (lf 53332555767885) (lf 141304224768221)) (node (lf 3394471143134332141588) (lf 1144016572148727966) (lf 123710025179345) (lf 3277079)) (node (lf 1368103) (lf 1925315) (lf 62129722712109) (lf 14228185172))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833297) (lf 1761367) (lf 2056437)) (node (node (lf 954846693886673028) (lf 123159530176596) (lf 954846693886673028) (lf 954846693886673028)) (lf 68723570860085) (lf 139103053766869) (lf 8523825262)) (node (lf 2080595991) (lf 46734412161093) (lf 15772459235) (lf 3326257)) (node (lf 127555161342088) (lf 14832738445) (lf 132507057873069) (lf 102264782405656)))) (node (node (node (node (lf 4630585349) (lf 13892812828) (lf 4630585349) (lf 4630585349)) (lf 59927477755949) (lf 132506252353737) (lf 8523751535)) (node (node (lf 5436088337) (lf 13087801408) (lf 5436088337) (lf 5436088337)) (lf 4094074931) (lf 123709622493337) (lf 16577650871)) (node (lf 119307280490633) (lf 139100906021037) (lf 69825498701915) (lf 141304224555201)) (node (lf 2885984291) (lf 98530627489893313900199942) (lf 9003074083391570215076) (lf 3277151))) (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 14698586323) (lf 62129789829168)) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (lf 3691421721) (lf 14832853147) (lf 17114816731)) (node (lf 102814874558611) (lf 17114341551) (lf 8265145767599913156766) (lf 3227913)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 7449960491) (lf 12214919222))) (node (node (node (lf 110511187370117) (lf 15301640244) (lf 110511187370117) (lf 110511187370117)) (lf 11215908654132681342992) (lf 121510330785941) (lf 8892402629997261095088)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 549471593488007194) (lf 53332555702301) (lf 141304224653533)) (node (lf 103914386137229) (lf 17248559293) (lf 141302345441489) (lf 3178785)) (node (lf 11745419427) (lf 5436448837) (lf 68727060930661) (lf 15033491552))) (node (node (node (lf 95118293049477) (lf 138550679928886) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607889) (lf 51682885550102) (lf 2056439)) (node (node (lf 84022336846697872777953286) (lf 139652204838996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738221977645) (lf 139103322218709) (lf 17249067247)) (node (lf 1302683) (lf 55531042086981) (lf 1876069) (lf 3178821)) (node (lf 32438613270563) (lf 778319) (lf 139104396091621) (lf 109961363914776))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13843674a6b8f220f1a534c50d08dd299e21e849508dd299627b84c694c70bdc4d444758b5e245a236c46d0cf611d2530c0ed14bf039c00b4a5d86f6114a52dc069078129662b98575126d295e26c845094ab19a42284a4b83ae0aea4e5c37b1475266620883ae92d707844b5493d873a16a2131c27304c6025a3bac25f0eea0222494c18d0a9d160e4c786d50d6a23cc35b88d10b0623fc49e89cb0fda1a1c3428677071e167c239803710ca266407489288e8b1d140444a4987ce19924c7c6b5131e26fe524880e931f1ad447986b711a2160c47f893d139621944c78917071e26fc1608880931f1ad433b88d111e6272c2c188ff149622cc4c788470d6e24f443281bf058222044df8a5386ea2612528c39d149f15b42d249bf8d0e19dc23589bf08e5263e308898e94971ad45254a3d947a06d24dfc7ed11a203c407480170d1219fc08e89be949b22cc525c2cb10c929261668864830306040a64a47848a0852522c3f30b3d290e208854e9483044415d4a3f8f1a0f1a51ec1fb05ad28ee2b6858694731a1c33f8a37821a123251ac37b0b1928860618a209467037c518c4db0ddd28be2c5866d08a528a61bd897e8ddf0dec22b46d786ea115a2c1c6b510ca160c48486b511e61fb446886b90d0e19fc16082cd0596220440788b3021a0ce419d809700c604a424c849b0a820e8424845838d6a10c42c186d7105a037c514845109b6244236bc5830dae1b6435d86b511a223cc4e587ed0d721a2433f86ef05820b34440880f01da039c00b82cb03c222cc15d81830672288404b807b02d91bbe2c186d70db21aec35a889b11a223cc4e586ef05e6211c040816e92530b3440746ef8b061b5c36c86bb0d6a226c14286a102d604b416c45838d6a234447989cb0d6e160c06580df105a24a451383270dd60fe40b745838cee1ad435b86bb1136234447989cb0dde0a142c1860b0c22245c4238a2d837e0aa22c1c43108a61ad435d889b050a19dc35b88d111e6272c37784310b0528ae2d986648ddf23cc46882e905ea0bcc416884712521844377458386ea1a8434286770ce60aa40db85830b3e245a514c71f144f0b2c459478f8f361cce1e387330f1d28960eb85a8944709340d68216944305f40a649398d261a142bb89390dc9287e1c6859c943b043415d4a1b88c20e5250cc6a3139d285e2c486670d9927264e486e707de272a506c4f7141928562ef86cc942707440fa4a1183a6072c00b4a0f871e11aa506c43f08e5282e34b81d107261672504c43f08d5281e1348096940b17cc501c5770b2d2806078847080bf017c1c583c093ff0dd44bf4789806200d40918485077909ae13f826b012d1cae3958789078d27f630f85210df527ee2b6858893f3105432149f78d461b324fac28505ee0aa24e4c6eb0dd217d430289c88b7b16e42de858693e70604262854093e310c423d409b8756026c1d449ef8ada169a4f6c6af05ad27ae33586f893ab09b44ea46eb8dd619dc37749e1868627824f4c26713cf09440fb49e58c3e18f24f1c6850dd9259638989648f171e2c1e349e1868a025a4efc2ed11312776074812093b7219c179883093b30d241a5809693af22b42ff88ae92bb0a544ae49d5838e07ba4e9c20905cd2746077850d0d2a10f423747398e721e4219ac3330669273e29086f8939b098404b49cb8d6e272635c83da938f1a544e2c50d064e1ba24e1c2ff05d620ca4e0c33f0682025a0d2c1f7034a07e24dfc1e1057526f617f8303108926ee13881cf03f126e614d8299002d26de0e481f4931f0c944c749b58bfe16624d9c6870dd926c61f883ef0dc926be35a86e4935b1a8c4d5c5ed0d9926a635486ce934f261445649a58d2e0e242ce49a383c20a5415d49a1802e267e1b6836f07810cd619a8096933b099c0f181f69337099c04b49998392005a4cbc1f903ee06940ea49958c0e1b9a4c9c43f08dd26461e183c107ce0e624c7c6e70dde1adc49e49818d2e1a2c2bc898108e126364c6826d04e222ba4c6c83504f6210a4c5c4a101d2049a4c4c4db08ad1dc63d78770917722ec00b4987883e0f0a4c2c56d0b15260e3eb88e1012d2606074801692ff10c4229497d888203224bdc4a1078125e644387c3002d25de38888aa92eb128c094497384f619724b8c27b0cc525be310861b12db02241e387450f5e1e2a4b5c2bb030604524b4c68b08b616724b3c50d0dd1259635a86e692c710f4246496189b6257e0c8854a822705f4061811292bb0a5c00b495b8a1a1bb24acc13f05cd255e28284f507b5255621e848692a72284165885292a303a4220846e929f139c367474d81121ce43a6494d89c2152a4a5c079015d25260d681e492670d0413d809700c624ca4a3c37508a5251611a8231034e085a0adc4250ac9055e0ad815700e204c409789438006022439687af0e8924fe49f88529283000c398c7310e5d24fe16582c111420cf4437493d89ee14241ed493b858221ba49cc4f30a060f6a1a8c08d011e0d4249bc003078e1cbc3d5878c926b0f6428b493383ee07e40d281e492631aa4366473780061ce439b47758e861eb43ba492f8582214a496c31d05c608c235fc6bd0d7e0f6a495c3d7002d24a627d850f07b5076e0ed86210b4d249e20784df0a9d2496267851d0a95248e1c4846a92430b1448fc2cb10910b0e15e82c30fe5) (q (ReplayFast.packedGroup 6 0x22ac16687f9131a09c41378a151556025c4568725030e05fc0e785630aca128c21583eb07ce0fb42cd816d02d207ac11080e701da257400b872f8af206d22aec4b114c2220a258c19f049229ec3e388a5068a09bc04b419f833e2562224c66f0b110f1e03c851502de05b401b813f01ed067e2ae8883033e20642738a62833f15744418a7b0d520bdc36784e30d9a0a14451889d0f8a0b6416b84b10b760f1c0cf878d01c2034422487ab0ce61cbc0d18002833f0bdc35482850f8e2294451889d04320b5c36689f503f617442dd81b7033e08bc1e380790f222aac3be88b30ee61bdc11f820494c31364531455d94f6298440c830f09ce1572530ca7b0f8e229444f815d063a278403c8a7d150629824a5c5690aca12642a1426584ee099404b475b863a01e453e823101ce03b454b473980ca252a398c375089d1afe00187310eb5145618e816d05c608aa288c205078e1ce43b9415d8d7e0574288851510692b6e02e8128926b09e454947a780c62a9c09583f70062021a28ac4c90662298c419451182ba144428a87a6910f0b343d94517801a012c002804901f2048228ac331067a1b242238517126a221c28a4ad586720cf4390842506c62a9c31a82290cc1256616687f88f4f25642888819061e0574264855d868e2acc459451182ba14443d3826d0ab92b36086848895172234545455d8646132416683630aba298c55dc331111a1f0c3fb8abb15251e9e3d388a50f8e057435f898d04de2aac4598a858d46255a3d3c15d0f4e14424acc8830992298a3d3c4c90f4e0c7452f49578c3e1bda3d3c8a5113e255c3e384f50992297c14986c3041a27844ac8a848a231e9c13687a702ba0cc4264851114c61f0a288c6c9088e0b341988323159a0cf419c8a9300f20d8c391851115aa1fdc40782f715792b563648447159a2a9c549451187d2195428883d912891e9e26487a714bd2b3e0768ac580ba04823d3c7c70d92111c566815d059a1fe44f0826f0f4d2a5e104801694bf298c44147a7863a2a5c03c8a83154e0fa428884bf0f4d06c6301859a82bb1afc0ae8ac4835f06c40d786908ab70c3c17b881682bb2b2452f84c914f60b0456a88730f7e111c18b815d04da0d8c19a855d0ab6018c553812b025201dc567415d862e21cc3df886d12ae0834361815d15b60d8c19a855d154d2b6e139833495b314a4293896c95af112c227415d863a057252fc6bf158a29ec3648447159a2a5c28a84c905822b243df8a5f15ab298c4334a5f864609b41b18337066a1c8c03c8063154e2a0c32c865503f224b40e68a5f02cd2b4e04481970e861eb43af448f8c06073c2cd4357811e02341ab448989121a0c24748878992298c443889b15a30c3c559451787920f4428b4acf817603e23d3ca6102cd1d263d38748959b0f241e885109597224c44d85211121252e211894a956f1824330497592ea2ada564c2c1059a1fd2563c1cd03f10e661b68398958b0b044184887910e255c40b49b9829e145a0aec07f02ba26e4173444b8cda112c2c54ac3820e122a55dc079154d1afe35f8abb099222cc560c30d15652afe086848a95772aec1868abd89922aca55dc2c111021324531833111352ae60828120956f198c33283f50b8a0f6a55ac03701f12ace35186ce9563126c54644bb897612e42434aad821a126c554c06902512a7e034812a95270cec19c809694f30c6440a497586da0dbc1dd46bf95260b341868975153e1afc19e87f8933709e44cd46bf867a08642648a79113e22943e38aad0d3a132455485590aa22aac13e8aa707ee1afc386862b07b613d404380310066048415981ee955b018c555c34d069e025a554c12b0252032c08688a9154710c42284a9f89921c5438c8a79952222ba4baca9312ea1c6453d497595462a4c1668aa9153a29ec2ac82190d9225d453d8aab153e02340318a78953f100c4e049758ab225d413c806306c604ac19b8163065925d61f48403153e10ac133806912ea012c085809695530b3454e821914f62aa413c8aad154a2702557c39d15312ab616087be9557012c024812895531b241b18337065a05945538a9f154b0b044394aa395260b3410c86c90e2a29ec13d8aa5153a0d8c19b832d0a0a05945538a9f08120f4c3308aa30c2d2a9e03180ae954b09ec38a86c90806109454e8a9f86c60cdc19f8341065a025c0b18aa4926b0f3c49a4a9b8cea1c32549c2cd09922a4c54d8a9f14f6298c1a38882953f1b242238515153e2a8e38b827b06c6058c5518aa5809601240904aa38e2e09ec2d78aa112670cf419f8932954310242018662953b0b043fa4a9b89922a7454d4a9f85820cf43fa4a9d89920c3453186d30bda0cdc44a4a9b861a22b42f686d29527132454988af061a2a422d0c6cf0cd2113a2cdc5a10cf2166a54cc43108f92a4e264830d05820cf45494a9787960f542884a95805e07ba549c87d1523179c3694519858221e228ac519079a1452547c069151b04340944a8b8f86025a544c5770c692a1e34981d10b312a1603c8a83002e016c0e680af0456106c10683da9507071c104822a950309f403381f68a3b10dc28e847894ff1a8c37c4a7d80f205ba3c0c7ab0f0129ee160886894f304a409580bb022d29de03481f694eb03ec23e473f8f561cfa539c6050dc929c6246848f08861502537c6a914db) (ReplayFast.packedGroup 6 0x17fc3058b1791da00540058013002d28d648988e90c0a00540058a34962b21842ff885e96271adc35c8a109037206c41a4b11905e18442fe8a109393200435b86b913912c3e0c7854e89db12bc228879b09d92c3657b828b10d52c2e389871f122125de4bb88b296130fec2008640960f0dc41b986908f3711441f0845289db1ccc3cd84ec960b1c7c38e890c896f10cc09984d3095e12da295c4af0a552c0e1b4836508a52c0657f88b30e1e22ba57fc7130e3a246a57ec8650e26213257dc60d0d261bb2257c433095e11420bac1750df12be620083ff0de92bde1b4836b0ce52bd635785250df1278e4f1859e95e717443724af18bc228fa573c32515cd2bbe30f86f495db174c2b7858895d710cc265845095d31adc2fc86ec913f002c44f4ae786c60cec13149f3914a27ca4a1c00b12852b9630585f91423215c5084ae38b8a18c208ac2bb030602ec08a4ae190e6005400580130f99031e063869095bf1abc4e74add8d5e255a56ac32702dd2aee209840d14bd2a5e2b685a895130dec517499f8016267a540c325137529f60bf8187098d29961928a618c0e1baa52fc51f0a4a25b252cc5470c851e5641d88430c0a002c3ca4a3580261e8250dc8570dd61ba42fa86050d72284600a801300161eba4f9c0150026002c3e4481b8dd21ae437586110bfa22944f98015103526ee44689ba941b178c51a49bb937627ce37486eb0d6e1ae4308800a8f2b004c00a87949393005400987d493771ba437586b70d7218444cfc015002625e24a1c01500261eaa44fc015113d07f60fe894282fb096c32140c382fa030c08b49918cee1a1c2374981852608240e381e1036a1a0415d81090686025c031826f03dd040e0748105020604841a18063012d25d60d6848892bb1a5c4a5c5770d21248e14d829907a923460328423015d0a2634b8922850f0a1c1448940919b0fd41f884729197016c05748c78ade19ca461c51f0a4229ac39987470e6e15c433941438d2e167a081c29b0882040c0a180c8917f0a6417348bb8256048424b8116916f19f43478472913f004c3da486d86da11ca428c035010520de452820d00162294104820d1037004c3e4478989361e2200bc7e5002d1ff63ef88508faf1fa441b47d58f661ff23e6c7bf10351f263e387c88f5f1eec3d747b58fae22ea3d6c7db0f591eae3da87aa8f431f843d047978fda1e5a3cac7b70f291e2e3e8878a8e5b1ae4396472580721c921edc7d507b51df601f877c86df013c1b7424d809a09321d0c405074106b620281ac873f0ff41b3839e87b71f341ed4015802a0f6a005c00b07b5004e00983da802f232c00b48519186005a41bc8cd002d1ff63fe8016903721b400b47c9913e005a3d7c851002d1eb645f80168f57206c00b47a1918e005a3cbc8d1002d1e5641b80168f1722dc00b477d8f92005a1eac3d5002d0dbe1b7801686e30dc400b43cb8796005a1b6c36d002d0dce1b980168ef71df43bd47778efa1dda3b7c77d0edd1d9e3be87668ec31df43b0475d8efa1d723acc77d0eb11d063be874081131e8404440038f42000a21dc7ab08751de63d587788ed71eac3b547558f561d523a8c7ab0ea11e163d587848e9f1ebc3c5455d8f5e15723a5c7af0e9d1d0e3d6874288771e5421d47478f2e10ea044c74b01111d0e3a180888e6b1d1c04440038e6a000a0abc2f902ad252655089748f1300a43c4493986d629623c8c36d13911e361b989808ee7267c4c8475b86e624e23a4c5b315011cb621f8a648e4b0db450d405f8942017a0eec5af137503fe02281dc8087010c07f443b86d210ea314c4010c5114be1ff852e8a570ffc295452d87fe14b21c2c36507090e0e1b2838280af010402b439f808e0e7a20bc3fb082d040602181008c6b102454446338d2a28321cac36d072901ae024806a8857100c2154429880610a2216c4030859109e2018426822b012c08a41178096045a126c24d129118c6204863083cb01340f24541880e15021cbc36d072d15f620486328a870dcc2be453f880e150a1d1c4070a7d0e861b783a283d7102431a41ad86de0e820cfc40713e5044e0258112817b067c0ae80bd035a07aa32ac61f13dd07ae2ad81eb09ce037c28aca550d9d07ae16682c1102e1fbc40a8a630d52207c26c8825067a20b40f58957105107ae19e872106762a4c56a842507b2252a0d6c0bd033e0b041988337102a220418784e7156503de3a48088817b067c0ae8447035a0b34564880103d60c8c19c833b152601e40b6816f017a03dc0a68009006e0f6428a46138d0219d42cf455d8e5a000a28ac21704550f1e02d81ee83d70c8c1e38334835b067c191815d02320b041b181ad080621cc55d8a61050a1aa417b88e70e4223b450a851511d106b619183630d9207ac2ae8a9306720cec03c8a7d02da039c076814d079a0f641ea8945002e19543908613142208ac0d684b08cab01e419e86c90e461954553455d8d9207ac19183630582219c14282f714c221e4390887d0d520c8c50a887b0a2b073c16b86cd03f6174411641eb86460b04198833510da01e453e875b0a2a039c07681ea8963018c4ea420b841608b21ebc6a905ee1b320f5caa71506073c1b1865507d6005c1eb8612833f067c40c84e70962297a0cfc19f049229ec3e388a5113e08640ae86c90962220c35482f70aba))) (q (ReplayFast.packedGroup 6 0x2b1a5f1c68b08e52cf659e847c97c301841c683be97bf189c37b4bdd80c22f6e0e881f897b3136429086a30d96152431c8b5297af0a5414b87c88c77093c10942c98c76169a161c2c911610afe16182bf10d10b0e16482c297ab1024203870c97a717140f54bd185d227da15fc84d057e1fe2161c2c310912f3e03481f888ab0da41b284549797019c0fc4bb181de1284236444988920aa2565c4e715452afe14a836e950307c405481f4948b037c06a880294830c3c18088b094131a8c5364943852e290240fc81f128526ee1ce85210b4a199c37a49b3849e09440da496587f229123e1c2f905b10a7600a801300160f6c14e8b068f832a9442b44cf94aa1b2a20dc6a50bb21b320adc4530cda161a036c06d0835054e267851f0a9501b6165888300da0c2c4198a091132056c449888d0f862ec40a980690f8226cc44b856d12c926ce136871d0c0e16cc332842315252596136861f0b4e075c0f789d5039a25e414b810505761a7c4fe88908f830cf444d41538596220c0ad8893176201b450488991112054c519888e82a7222444987c313761c4c38e8897082225940a987c1171a146c565810d12e9259644989650a92146c565869f087a2afa4b2c893092e12845658889111710442a447c19126125c2508acb171a2222036c2cb11060b343fb8a091132056c449806d09b6223c34a84df099e13244d98bcb055219ac33785890b1617441ba87c112ca20ca3e0c3750ba2282444c86950596220c3e088851116178c2ed8897147e1c7414386e506fa1a1c44484a108d5259634a832515022594376871d11361a1c44b861f08d62d4c24b889097970b2c4418a09113215fc0db81bf106609b454087130e3a226c5e588969367056c44984db111e137c26784c91412226416588830f82221444580cb019a036c15289b3112e1c745e78b3b8ade2cea5e7c6950b12162c2e883750dca1a1c23949b38d2a1f04442888b15da28fc4a085710b12162c2e885e306ea20cc239832513652f36082898a92c7043434f849712c52f2e2b6861f0b4e075c5e4c1f103de01a42da4bc781960aa235fc1bf026f178c4fd406d8596220c0ad88930582219c16687f7111a1f0c3e0888515260cf413c806311362f1c4488acb139e152c4f585490cd21ab40c4840b08f62a9c07d806d0242032c15481590376070c05b86bf026d2f1e08681210252032c24d849711121bbc4474ba58bbe1b4a504c2cb1106056c44984e1061e1b3c351889b05820cf4433441b859a1fda0adc2cb11060b04433841b11320c3c19e889b0d4622343e18a15112e1c845ca815a88370b2c44182cd0fee0b04433814f0afe282438f888d0f862e9419e8a930676106a504c2cd0fee1264251849f112222245dd888e8837018c0958129056602ec08681ef006e03e434a84ff0ad2158c210841b0a7e0e5c5044ba5911a1f0c49a44d589aa2e925e2c4c90dd52f0e267851f0a9126ee174830b137620ca5e0c5e310652efe0848128977b08f411d85a69777037c5144bb98d26165a3c8c6930f212ede34986e893771a544dd4bb5803e0e1209ec13d098d2ece160884a97630b044334baf8d4a1774366479d8f3a14b25d6c66f0b512eae077846c97531a0c2384ba7899a2e9635386ce97471b3c36683e3099a28fa5aac51b16a92e865c985868c470dd423945d58baa1a94366461d8c4618744b6402b805600dc0fa4b9f882227925cec6210c812e6e059804297330e741d647558eaa010a5cbc61f149d294630f8a50972b13243674b938cce1b2a5c8c3750b0d2e3e374864f0dd92e36208854c97170fbc1cc4b8592ae199c2d24a718912061c5384b7796ee165a525c12b0176045a140c28114952bc63558b848ba7174c5784b89887a11aa5c3c61f12ae1bec3558a5e970b1ab44b64b838cda16925c0c4f708dd2dfe35686f496fb0e2c5004b7b8cca196c12581ea96f316644d88b7780760e525bac5e30c7d2dce35c84f70dd12dc6290854896df09e41b14b67872600dc2cd49bb96de26ec2fe8b6696df1b9c37586b716cf223427b8b668f2317fc37387910d0a165a5aacb550e192db60e581d312552dae347846e96d3263c5904b678a12267a4dac5af13692d96250847096c7219c354887e96af0bc45ab4a0784fa281a5b0c39f0f0a28fa5afc46f16bb00e41cb40c5818a045a55bc437087224da20ec295052e0db213bc277083a2ada5adc697071216745acc6790d1611c25abc30310952d5630c85a496a7148437a4b5188ae2bac1bb896c969f161c336844e969b0b6405b82d705b216ec09a875d14d52d2e420832310492d264098323105d25be321863f082a103c4b74b478cf6165a598c8e516612d1621a84529687146c53f417382e605ec2a54b418d520bf44a74b3f8ade161a59ec66d0b512cee51f857112812ce613a80bc85bf0a2c16f4b3785e20bdc4264b358866113a599c7eb119e25b2464c7e3119225b2598c7dd118225b23c7c61d0ded13ae3c784ea82ef05dc16c43fb87f60ffc2a44b2f86d20d942274b2d8196251a595c61b0b49056e54986f90a36056a594c5790b3d2c9e33486b10d661e6c5354b2591de005400580130fad2c8e28d86f8913f238444f49c98d721adc400800b13912c8634985ff0dc92c7e35b86b913e528d658c8a34963b27cc30288ae9637181c3088b169633) (q (ReplayFast.packedGroup 6 0x2c92446c50d09ee142440f485785260aea14fc857053e31623e0c39d18610a7e14f88f3067a1f02439c415161d0a7e14f88bf10e60cc456e888c91cf037c228473188621cc2471c26d017923861878a148ecb177c627400380061d940e248a5873a11e2400c5e50da510261ba858c880b179c36644038cd22bba1e4c52112c10a7e476829f0792100c20484050cbd101e08282ba880b215c13d8c58853f259c1e488ed0806102445285af04f623a4330856d0e2e1c8438e88f311ce23bc42b840505820b344398801053e2acc26c88e112c62864471429f8d461014203829f143219cc471842f0d3e043424849b3839a00c411a483b892e25521e8c6750dcd0f26476883b07a22c2c60982710ba20f2442b8aa513660b2c45286cd05d20d8a4d9c6a10d462f5447943d38d3e25521e4c85711da20ec1e88b0b182617441e983c9136623cc4fb82f7060621444528331154926ce38b8c58907723b44f089b31076215c38b88f30e3a23bc2e8830d13ed278641d88ed12ce22944f08c4d11d12f5634e8bd498b30b2c4524c4d8ba2215c550c1bf13f527862d7827b154126ce45289678596215a45fc2c110ad0b960e481c70c2908ce28386e8844f0b9418e8209044e071c4b3823302762782172c31d044e0824007800905ca00544d988be981305744534b6390c22a0e160887c93c30fd40b649d98936030a4e9c863139b0b0443f49b38276259e0078a8304de2732496c6bb06ab1a544b342278412003c00482e5063a0a640408079002a0cd44ec857b117e1b0c0bf89e106aa26cc12a82270b9d248e30885fd0029192e4ab886085870b0c4064609870e142c23543578dce0fd437442e5863a0504362892313a50b8e33183eb0cb900a6171802904ea31343df8873066a01e40b6892d028218242fb8ae085c73134171816b025a00a4433899f10fe212417b828516c60b62171cc4d0052267c43f884904ea0d643df80bd18b100a63df88730052317444040758e420d8a014c6f100523134604816f014601ec0b5807504fe0d8c1ab8141027e0b8c1728ae10f9a15ec0d2864f0c96173a627c4d90d953026014827f0f7e21cc627887f18ba0d8c440872110f21a8c4188849061a3022627c02904fe313a62dc37b02b500a63df887318b621cc3df8c5d110200a441886af04f60d8c38e872110fe21e417d8c0990922b24077887509b21b3a014c831189a1efc439816f02d600a41fc83ed181221fc62e833510ce05fc17d88810f7e21cc135809704aa197c2d789ad10f5302638e8c08805331340b7808518c621cc3df809704d631340b78029006609440f74c63989a05fc0b54c6183fe250262fc5f50dd53136626884898bb1c5c62b47a981121ea262bc36304fe2702368c5ed0da131366298c5706b21efc439815d10ea313462e82f7061a219c41882750bee083411880790669317662b8717157a220262dc33510cd316643a80ef1591315e43f8c558e3a314e13d8362917f1b0c45f4c518be61662627c71d06c5313628584f915c1312e564884880eb01d40b74c498bea2b82561c4451585311e2f58c4589ba1b4a621c6a3083627dc36785eb099a25b2620cbf5036a093c1a946c7960e24ac1ea86c6987f18042f98b24982718242fb8b24968f1a2c5a34bff931e2d8634a84f70dc92d460df884695ef018c09043ff95ee0ffa276cb0309d9040e006810296130d9c5b04981801e2602461c4d915650ffe1ff88c288ab11545a8496f961225ba276c3ff09d92fe61b28bf895770ffc55d461d8802187256cc3ff15b112de35984b694bf0ffc52f4b6187fe2d825f0c69318252cce0068a92956f0da455b48eb91e22cca464c8eb119125ae007896a94df0bf453749e38d26278a0e5c5fb039505163628144878f09bc1e34a038d2e280a5eec5b117c12c6e2d88bdc946f1a7c51b49b58d2626d23cacb0b0f29250e34f894296331a7c5ff4ae98d262ba2585c5fd163529962fc8b1892ef2c2c4bb499f8e3a2992428c88d133d0e861f988508417013c1d041ad809e06b20e5c1cb04152cae21984350e6e1e1c535839f165530f625c853e987715b41bd858a98731acc3394c37841a0b9a61ac38908e130ce2fe86e6986310441d44c2f873a237a616c08d00c6045c0944c2b86fa070c2c5452d8f4614b2614c853180a216a31dc3e70855084e19982e7034e084a0a2c145053600441ec863b05cd309e5c1847c984b1a0433a8598981f0b346074c2384f22f2a610c60d04690f1e0e683c6876312441d8848a96c3148428f8b60983f212c357885b183b187c5a94c1b8b62165a501c3890b62280a60cc3311095305e07980eb0f5d30565b78a9298270e4c2cf89e30aee13dc284800a98231a844ab4c0f980e0b3c4268c0d8662302e56e884a933b17e437349478ad619b44a3859c84cf26740f18267181600b40f84c0b811e01ac4ce4c09864e143c375405b84f2016c0fc4c07859a0b1c4244c058c3e26ea601c0d7146125ae008896a98030e5c2394bff888a04442484195882606542a74bfd882615325fdc56d12792e8e20d8ba297f30de41be893697ef14844e7866908f12fd60c182ba97e7061c2484bf180720e525f7c66517a6198a5f6c61b0b8708042e14beb902a0c8c4184be988e211bc1f7839685870b0c4314be78096013415d496b852a25aa5f2c26f00b6) (ReplayFast.packedGroup 6 0x332c290806919e60d1407d804b057227c423d866915de23ec2d98a0703ed340634f8cd494d303bc5344cf3831604a2657c9f108fe0e744694a8f831633cc0348caf151e082c165885b102614840c8854d081627f41e18cff8b66218267ec5b319cd33ee0d289a092c3330c29082cb10b225844094a8f951e33ca657ccf300d2062c6778cf1195e33e6077812a995f01a467782cb10b621642908caf13e2078407d8cac99ef01a42d889b707820e344d08cf5820a04a2547c18b151d33ce0c581ad14e23352678c10d19c229c44d180ed06dd33be08280e7024d33b6165885e99d730143c54ce98aee173a673c4230785339660288f494e304345384cbf820a25f260ac4f718290bbe1778cbe99c70e242d683ba99c304340924c358d2e30d266ec65f0816153a3bec69f0d1e0a4c245884b0a361df255fc68f157e28da0c5c18b10ca062c5134cdb838e07bc130826f012d335e48d86bf108d30a66148860997b0bbc175881287930f2447c4cb5980a005a473c1e303dd062e0c58769996a22aa39cc0ed0e7115762ae876901fd1ce607387fc84a31a8c65e418b831621343e387390a361484454869f021a125c24d89a3114e06b42488b190d1e10bc1b8825111cd1ce60c5873901f604344548cdb114e128466b88a099b727c445447398316213439c881919b622a466e88a70942228466fc39d19a3334423c4cdd997222a266dc49719ba229a39cc18b0f8e1ce4453849719b622a456f88828e73062c426844719ba22a425280690f8e2b7c37d89fd14fe220c30c88af11620d0c2d98acf068a281c04b8739132e108c2ff865e99bb126c0d6869f0df2331c357888319ba239e40c84db11cd337634f829317ce0d0c1a2809713462bdc1288c8099b703bc57b8cd986860d1404b4cd7873a11fa668c6690df1062e0c58cd109423322668c18b19a233561658cd390a6216c5fbc39d17ed21b61b8886c99a3125c664c2cb10b12bc607d89f084a303b4128418b95e203ec0c5849b1976330a578c18b09362bc46644ccf83222fca578c18b09362bc4666c2cb1997212c56f885a95e3062c034812101da039c578849b06860d1415a82cb10b61ebc00780970e9227f44304c8d801a001400789c295e3062c24d8c8d19920a5414b806915e20482646c49b00d20aec0f08c8d1993330c290896117e5323609080e715e303b44e1418b888e2bc40c580cb094a043434f81ad198e32342284cc7885e19a40cfcb230921062e5788447094a043434f81ad033e1a3c14b82950922146c646818a833f111c252810d0d3e0aec0f081ad033e2b144e14c8d89b62fce165881295e3111c252810d15e2039c0768bf3052a270a5f9c69f057607844e14af1888e1294086869f035a09443478297052a0a4c248851b158a25e43bec6af0df10fee165884a8317062c562878a83172cbc1fd812100ba1df40c54251821a1a7c5f382bb033e0784128812100ba018c1b88bf3012d065635d8c8c831706542a585490df21bec0c5840d0c4e2bc2662c39d1039330e165885a990701246414cc18c0a284265fcc7b10952046180881096bb2d740bf8166997b0c245364cbb8a4227c265cc4db01be2a8a65bcacf0f9132d6165885c99670f1c3d74cb181da1eba657c52113e22b7c07d8857109532b656787ae97fb063c5fe4cab8a8212424e1c2cb0f5d26f64de8863060e20ba176c9c310960bb44174ad786f62b5c3774b5796ae2cdc4314ca98d761b9a1e4c9030792209a653c0e701da1f5a5a6c0e701da1eb20cfc445022203240cf8b1882ef05dc5a6402d805a00ec1df4ca580a20482651c2cb10d1328616682cb0ff1327e1d5809b00ad32760df884099370b2c4544c998a12324600580151921325e055865e94031a5c1c98a0083a70e4c0e98142992b032c0904c93820e049a4e8c49713a1324600987d482170494095810b00c6025a0d9c1b30b9d323e0058013002a1e82646c31f0dcd2eae2868baa991702b432e4c8997ce2aaa4dbc1e1136d321e4ae8c6a80b301640954c8580ca04aa641c065012d320607387c898fb032c2364b3798fa2cdc181888298fb31f44584c7b98f631fe18082eb102d31f6175889898f7220c17a881898f30c9c5ea4c778bf2167a63ac6bd12b931ce2848c6c8c1310f424a8608957f0a5c55f4c7185ea20aa637c00b002600543d64c6d8026002c00a87fc98d70e4c1c78c6987b6319e009801506d9271638989c498cb15e43484c63871e183c2cd4c5d871611b262cc0150f15315e1948afa963b22bc2fa8b1c989b23dc2838820982b14244f948ef8d1611742cf429f887a23ba113c29f044d266e14f899a92470a7c4914c13853e315a5f0c29f17c124d614f8934853b0a7c14e4b33853e2cca5eac29f182929c614f8a708f230a7c3c84a07853e281a573c29f15cd002e14f800a80270a7c0094103853e040a131c29f04c5260614f8980802b0a7c00a4a93853e2a4a555c29f1555270614f89c084cb0a7c132426b853e09aa3adc29f0eb50cd614f833492670a7c4994097853e025a5aec16702de12fc0a64b25937a22c4186883487230e442364b0f948220ac1818818925b0c844964aa588d600e423749e188d611bc4d88b5c92cf02ac05681f691e7130c34848ef892a0a22476c039077922fe1ec84f7117d23a61c4846c917f23f4415850b09f2)))) (q (q (ReplayFast.packedGroup 6 0x162c4624be78016005458348ed8ba223b2595c19d0005034e2188b2a804f034c013492d8bae24b25efc69d19110bbe1ac82ee938b1ad44e24bcb87d20fac375402786fa009a5bec29518812de65f38cf293c31a544f04b3b86d62cea496c6b117d90556496815496eb003c66d4b578e2e304a087c297021d2a3618f8cd2950f12845be42ef829e0bba4b4c69712d123be33d88ee938b1a544e24a398d3e33e223cc4ff08f128763498c72917f111c45f49bd8bfe30fa201c3f30805261e03181ee929f1a4c66c49218d262b9437648ed8dda178c680415989ca01cc0ac481f834227b23bec0fb15311d6e1ac8b568ea7138c2f586ca8df71a7c50e46f38c0e0652276c76b01fd0fee009800b18b10dde35b86b9103d0c261b2836b0b0d01c616780b280a7198c33285f503d5009e03881c100a6009a09cc5b3140e0a040f181f0821f043c09c80c8850316cc5038bcb012d02ce49082cb0f76341467782810d3e082c0598853094601a44a788610c3e255c3578377105e096c184864110be102c2d883c286ef0fec4c0834311d90c2612d8b7481670a0434f8cc308620b2c42787b919de111c1d2839d19be2e14379886117be1bdc31280b310c62de442f837b1396113c1f1875281670b2c140869f19860e7437986f70c4a2f7c5c288611532337c29485270cea1a0442a884f0f720aac36483090166138c3a9837506f6217c2d7859706ee180c4de428185963414677828110a6128c0348a8d00d233bc25182cb0f761514223820b129e218430f8957150a1abc1fd86fb068623b44c380110012032c07c814f09d90a0616587bb1a0a0e940d68a870502330c0868a3714721df44d1867b088a2b6c5834281874a33bc2238431073a2e143798a9910c21bdc07d861913460a0442f85af19a2204c184875a99a332c40924a87874a0b2c6828cef088e12646618431073a2e143798a9910c21bdc07d86190502217c2d78cd10eb7218c38d8b151a261d6c5438d070cb533466778d050932330c66f8527073a1bcc1658855109e0aac18488130166343c2718d1096f319fc33a86810e3616bc2ff8b791a251bce33386f319a1344e349871b0b5e17fc3ad85969a0f10641ca42818ada2a5c14086728ea7026c56c437786ea0ddc2ce874f1a0e07243a94d119a0a0aac6688a990dee14a407d8625134604843a7805d0ea71d4c4e180b10085343e08e80ed01ce268c4e14cb181ce32c24c3c4a3024a04ac0848c828de71bcc2d2494f8b66261a184c309129d34361b3836b0b49342e21888a49a13134436748ed894601a45df812b0252025c05d842111da270a683c1cd03a20b2c41789ad10bd341616587f29a07179c4fb4d018d26217a67ec035072933be378835919dd33ee301866499f31114088848a99b3143c66c4cf397ea281c0f74cf18bfe16bc32f4cef859e335407187f299db18444f94cd98c161bb266ac2cb01c62562512c4350ce5055635d8321144901be037815499a717f4106822c999b0dfc22b4caf8c221bb2276c6690d5613b2356c6ad0a3e1be23c6c0f10f1932062738824970b187c5c24c778ada19ca639c57718ed2e0634a843f17012d7e43e8877180a21ba5a2cb5f17112a3e5788868923f247c5478af185822132547c2c5123f247c434417d8bc610440be40e3951e213416280e2955303445a24a8f8582038a422c1d1108929a60e681c70f9929860e78c2481c7038c42480e3194521160e487cc906703a4534414982920b9a178c84505e220ca1c6c38d0b350ae630f82b8820310c421a8100949b0ca4530414982fe0522512c6e906ae1b9c27d87738bea227a3a5c77300760f0223cc4f718e5100e01a8396879303b4640418b97d200ec23840e383162932059c431073a11f423c8451089e05ec05980231736038c3a587528573169c3338aee8317062c3b44251880611ea0c5c2b904a222c4426818b10322c3c504418b8d461f1c0c58a25041622a42908caf19be03ec0828109114232ec45383c915e1289634f8a8e84a30ae412882b9144a062c5548cf900d23352554c2b9144a2aa4024806319b23332554c2b9144a330c2908cf301f60b2c4f88858944b062c34f8a8f04a1260e4c580f106dd0946165881304a2218a15cc2b9109a1f1c0c58983041622a42908cdf1142289440c8cb9114e2aa407d8105021211ec1e4866915e32bbc4574a6981e21f22512c52119be228451286750d0629a44538af1195f148466f8aa9114128960348a2501f627c423d88a7085e29c634a8a68944b33bc4d1812701da1f224c1c18b0d3e04345388aa903592586031812a85730ae434986950cea19f40c5898319da25842b6810d14e20aec1cd8a2493070ae433a818b151e330c290820b0d2a2b7c6578069025203ec08489f108f6223c334834313062bbc67e88fa995f2b7c29086750cfa2f9c34a8caf19a203ec1ce8889068a0d0c04b8af380c604a2547cce101ce33c21e4c06919f50ae61e482b9151e1a7c105867f0316340429082cb1026334c2b6819100d215342a5840b09920f0c1de85b306ea1ca4579858699f716cc503805f19f53406547869f198533d60348cca87932a3c34f820b03160f24680806919da332e1c485b107810f2615c8a8f0d3e082c0c583c919aa01a42d883c1136e0e3467a89c285732a3c341818b14d2340434f82cb10b6) (q (ReplayFast.packedGroup 6 0x134025869d0fda1abc14282d9026604c44f6869f0fb6255c3f280490f961f4c01f827b03ee07bc2d785b3036e1f843e882a9130a2fec4fd80db06f206842dd893680971efc0078005001a3634288808b0d5e36340d187bf009e012c38e89570fc9012e025804d05761a243dd86950092003c00282cd0f66048409484670dd21b94192835d03ee07bc2c981d4809f1eec0078a8b0f7e012c0268d8d01160aec34786890cfa068c28b8327009e1c7c119404f8d5e003c002800d0ffa013c4e787da809f013c025819e8a230cf43cb41a381161fa464687c70f7634543df833d0fda0bdc3ed86a90092003c002804b001a221c0908129019628643ef849f0f6a10c468486cf09c60bdc14286a90f961f4c6b182d7047e068c2e089f50d9a086c2884d158fd2003c002800d1b1e1efc027804d00960aec347833d09222d0c3f64a8b859a3452045c7bf0122022c0498a8b001e001400683311b15363e4e187c89b1b003c00680051b1732343e44d8980e21ed26c3c31b06c609e419a439181e20e42202c6a90809361612a81ea9a070c346814d8388c611a40954c33864a30ca5c9c4d91351133e194895a854f13642ef84cf17260a9c36944cf89b2177c2674025870a008c01282a899eb128467a4d81864a2bea139c36304e60cd26bfc4a10f1935f61b1827f066935ee193836297a7108c04785b30cc62f4c5154d7981d204925edc05d17b530c60f08c308c6b1c7413d85ff0b5e1974349810506720cf40f5863515260f3c57b8a2b01d22dda6bbc43d092e11ba6bac28505b9256e34a895a9ae71c3c4d7440585f610126b8c4db125135be2e88408930f0a540f0898717bd35b6082829715ee2f7a023c07f008d2ec61c4850d176135ae57483930c66002a6b4c0ef15a9356634b846b1652287421f8d589acf1c743734d658a160e1c5d843c9966e2c9411383c9063a35925c9cb930b113596113816f02d601fc09f87c8930701a424b869f021a258c4d18983024d345e5d78d171a1228fa1c6c5b1071906062628180806b00d41f983989ac70a14357867280b7074402d4d61888a041c2464d4789c2351a6afc2b7024907f635782d913da04bc09881fc97db19cc6158439086e2adc5fc8bec9abb05040b54c6787160e1c6334d5b8f1a16c467a8a0b03920dba638cd5b0ab631c26adc86305fa204a6acc60b1a9d355e6038d5595921fca5f7cbef1069354e69b8d51859e34126a7c3db002a002c009836d06e211aa6a6c695170211bc3418be69a97220c19088189a931a3c2178a75057533ce35786f699db183c2fd89f297df17f467647918b5a1e42054c0a9011e108c5f746c38d8633ca6a3c5e71a8b0c443694d3f8d4a176436547938f021e4a69cc2270fe105e616c81790df133be61f847299530c6c6544c9989ee326230dc61b19dd2f8e5f1814292b31d24555432f9a7e071c4ac832f0a8a213416682c10ff221a407780e3068e0caa197cd3f0392071c69c8959036e22ac42688ad106a34dc077832f065613fc35d8d410dca1c6c6a1c6bf115d35062e889fa9a7f213401b8d3e92b3256469cc69511621a5c456884d006e032c0db82cd05821fe443480e901de1f240e388351a72350c4594d39868e27d444149599a7222cc4268037019606dc4ac80e901de1f2440c82c1038e21a441a83470616220c69ec285055134e66a088ad1a7a213401b86f112b203a407780e30f92071c41a8d391a8722c458789ac847f0b5c11f86f69a83213401b8d409a7b213401b8d3d038e34fa69ec84d006e34f46a0c1c91a7f1f2407489589a7b20d40db8137115934ee35d86e89a7322bc38d84ff0dd61ba435c8b1c9a6f1fe469ac2cd109934ce0f08b7499f716bc67d4d31800e00c408b8af69a5f22b44588835110617b449842f185e222c441a82fb1105339e2d68ce687c30f842c347a988021ea4314436786ce0da423e4d2d8c021992695c1cf143934a62d981cf071206c267ccc6b19f1344e0f48942986307240f84b0b86ce0d9461888b4902317b4550453d928a01e404b413d8a7a04f2182c305102220ba182c30505fe204a421c4d709961134689479596161e542fa88429a4f251c2d44d25898614fa691c4c10a7d340668088629a43082c1de4a2b884628aa1d8c491076206b2666c4d71999347e141828510cd347663685f5121929965328a350bea244a68dc067077d3466302850f135d2f9e1ed801317cd345e27185f10da5200627188009a131a9c6844d139676162a0ffc28f03fe27b261bc6c31a25277e3618c3685e30bc418389de99fb0fcc67e4b7796ee1662059c0b319912cd62688b349a2b003400287d498d32a94235838718d127ae357812f0a4a27ac3e14d138b960b9a62cc6870d6e1ae462c4d118d6e11e2275c9f715662ebc1f184ea8bbb17c42ee8a6a9a1f028c0b44d078ada2e4267cc6010b2d33ce3628c6a99df15cc2d24cdb83ae1952669ccd308dd011e079816e8083011c02083ac99b3100c2364cd388d62a94075836c98a315dc6284cd188060e5c1f8822e8f1b0e242d889a50f1a2d6a62ec0f118b932261c980f108d931ce01d836c98b331ac2354c498c0a3122620c40302d101660788058987f03ac07987d49247248c3764be980d201745f44c13808e01142d44bed8bd6161a586c907021a2032442c8850d5e2c32462c36506d6) (ReplayFast.packedGroup 6 0x27dc2f88a3f0f0217743ac87410a520e74012804300020e1464f4025873a309c23e86270ce2009456c4a95823e0c3447288c10fba03ec0828109021a2404529890b152a235c1ce8cdf0a4e309c23e8a990c4a189c4fb86710be228fc56c8781004b009404d4a958b6229ce3e38c3116361ff2529c30d135926863548a1491570b04455887892ef0cc41eb889291570b2c19e88aa92d30fbc1f483c48f1b0e2434b80690f1a33d40e481d10416168c21e80e908e1243e2bc837288f31a5c1c48b5b12d211ca204c4e70da1047e08f885c8773096c1ad411f921e268434a82cb11560ee4420811f079a1ae427b843f05820b3443c880708f2242c0df89770c6e178c2048c0092ef21040df84f70d721a545828d410dc911e64558479121a2c14590447997aa082c67a846311560cf4488411f823e2b9a158c69508f231a208fc3b90596243c4d08841023e0ac4635890b037e294a267c27b0cc10e463f08a948563047c420851906ea0e4415844639202012c46b43918d6e1a541c8845d08c611a42bb8a01083a357c348439188ba118c2348be91b050ac65ea86b7079e22ac34a8391056217442fc8a3b12150ac648086b70d2a1b944bb804b11ae1afc539411f908222ac267811f05621462539ca03121511662fc8a02856329cc23384590a1a209418584790d2a1f7446088e5067a0cc41f689111126026457b8285056e041415886910af61ff400c819383fe064a539c45908f21a5423880e901e21ff42bd82950d220fb415b8af288b3116422f812b0fbf018c1f6411f915621042678695023e0e4431b82c110f230043458441167212843ef8a7296731a5431b8c01087a2ce446b4c0188d611cc25080f101de109c5b6c087165325641f64391960a3474372411f915621042678695128a047c220843d16520f2c1c884a111ae14644868b3992020cf40258910965324344d98a738d7e242a08fc69508d611cc25080e9023e03c41e589b30b6a2ce44cb49b38c16072459449458e3a29ca267c6950d0e19fc35b847918da11ac239811d01d203c41e589a30a310ee616588ab121e268434a832516da09b4267847915ce0ee434286870d721aec6368611128a11cc23589b301d2047c25083cb034a071c2cf85b4928b09b41f98231049e25121dcc8ab099e11e419286950dda2bec3088c6d087e0ee40e681c70ffa254407484a118010ee628c843f0d2a0c9437685d115f609b45b68c1d0c6611ac07480f107721ff260ecd0712150ee60f081ef03e20ee42da44cf9156133c1988518899f17f435b84cf104a1a5419286ed07b22db41368893050a0bd416082cd10f2201c1f6833b00c6052c6998d831a56307411a81f903de01dc15987fd131616d260ec1b7039a0aa43fe80cb052e32fa5eac983035a258a5b6c3250d2a1c74303899f1a221b9a5abc32112b526864d08b3b859622aa4d0c2cd13412a2e18d892a93432a2c487880713422ce63e382c1067621e24d0c5191672224c4d0890d067a2b7448849a191ee0b0443c827b160e0c9459c8893050a35ec41280df167616bc4d0890a967709ec1f6806303f207dc0d282b315ee00dc4cb86350ff92ce618d8362960f0d8c13f83ec933b1a4c4ce4ae7859a201a545c519059622ac487897715162c12555c33111252a4e2d3866712ad251e33782a9036e251a545c33115ba224a503c099012d2706084809693430ba41928c9d0551266e17a82a8932b2aa40708b3a92eb0c3c504495984f22a9a0a4c0110412089c0a449358a1213dc58b4933859a2182002c005167124ae0028bd491c7001463c4887800a361a139c00504e521b60028d7e8fdb00146be4635800a18d23f4c00518cd1f9600289588fc3001463947df800a356a3edc00511c514f6002853c8fa70014669478d800a1e32140c005050104e600281388fa3001467b47cb800a21b2085c00502151f1e002899a8d8f001436347bf800a2d5a3ddc00512691076002841c8f6f00145b647b3800a281a2e0c005160d16ee0028ae684c70014131436d800a0db21b9c00506e50f5600283d48b4700144d04517800a24aa1b8c00506e10f2e00283ca89d700144ba40bd800a02f21f6c00515250f8e0028aaa87b700144e04265800a0992135c00504d50cd60028334846700144994097800a025a0fec19f10c1068e1608860833f0b34405419385f207f20bbc10d15b5024e1ce8c9e805321a440a802910f9024629281750a95022e00280750faa0d641e583d512561bc40718d890d2a151424f84791a9d01d616687ae809f1a7c51b810d093232aa026c5b30846346a025c39d170900fe13d85af0cc9003e1f6842a801b064c2a74005800a0b043dd40058f7e024c04582d300961a74048835301161efc025869d0fda1abc34f87db0f961f4c01f814f000a1fa453f86f7139e149c00682e906461b3455987b70f760f8c2758285086205dc33985a3153100363df804b01161a743f686af12ae1f9434f87db139e1f7c13d8074800b00fc04587bf00961a743f686af0d3e1f6c0078005001a0c9c026871f0e3a1ff460e87e4809b022c3df804b0d3a1fb4357869f0fb619fc33a800f000a003437386e906ae141c27d87fd07b614842fa8aef0fc900fe045800f000a00343d5803f05ea1eea01fc005001a003c3d5803f0f75012633f86750e3a265201fc08b0f7e))) (q (q (ReplayFast.packedGroup 6 0x1b54495886d85822b8242ec0cb05822b543fe48419082151c349868512ca182c2cf83e7059a160c3508b29136a21564ab880a90831a1416085830d4226d44ab887c904b2ca443a47fd902a037c43a454785ca160c2a387dd80e233222a3c685136a160c35085468f57216436dc2c110e9151e4ab88ae86ef1ae435b8687006e002c284847285cb0ddc17285b10a8e214a2cec9f300260054005808a8a8f0ddc3ee82e586ee1adc35c8c6b0b061a1c34286930afe2ee42ce8a0b0c1617fc51a86db05ca004c1b7878b0ffa33d46078cee86ef1adc35c8c6b0d0e1a14349854717721674505860b0bfe1b6c172801306ed03d60a780f48a8f1adc35c8c6b0d0e1a1434985af0a8e167c30586db00260054005837788e61eac57280f5029e0dda2a3c5af03a207240f4854702321eac28488251625151e2c186b70a8e24d46078c988a8f1adc35c8c6b0cfe1a1c344869308e6151c3d787f301760aec6034547859a1adc35c8c6b0d0a151c0a181d1039207a4412c5af06ee053c35b86b918d6160c33f86870d121a4c41284730f5603d405d82c105761fd2412c6b70d42255c49a47ab8d6e1ae463585830d0e1a4c62c8473093e125c0748cb50f59151e2c186b90d6e1a4c2bf860b146a1b6c4e4861f18b2127c24b89bb18dd0dde34986b70d7231ac343888d08e61a142a383770c1626cc0a180370f5603a4403c2cd0fdd151e34986b70d7231ac343888d08e603bc34288070b3e182c2a3480781d603cc07781c9059a1f523eec6b70d7231ac34386930fba11cc2848013002a002c40347dd8d0a1adc35c8c6b0fba053c3fe814310820724412484181d216c43d148258d0a1adc35c8c6b0fba053c3fe8143006e201e2d8878a8ffb1adc35c8c6b0d0e1a4c30586db002600540058c5908e61e2c25080f48fbb1a4c35b86b918d61a1c44684730b62207407787a3859a1ffa2a3c2cd139114be21083bc84c70d8c19d8262896b1304479418f82a2063c0c485470fb61d3439a87a30a5e12cc57584b505ba03740678c608fb7188412c86408a2b136428a4793884200023c6c4b9098211aa3b4c43d16891d4e21283da8e83140c3754739883e19920a8c15110a909ce139872989621ba2393c4a30abd064e17c8192847f1abc11f41798d5e05e2391c2f11a5d15761ac87da808b01142ae4721879a33e238fc4a10f1906862d981a08e371c3c68c4273874209ca38cc2d318e1123e2d7848e8e2b128462e471189623132158c71d056115162a287228ad3151439344a58a8a1292255c5450955144e2a285128953151425445678a8a1ca2214c545085110b62a2842c884f151421345418a8a15021d1c545074500062b380008ac3158400045658aca00022b1c5630001157e2b480008a6314c400044f589ea0002279c4f3000113c627880008927124c000449989320002251c4a30001155e2ab80008ab315640004425884a00022aac55f000110862108000883f107c00045538aa6000229cc539000114ee29d80008a6b14d400045338a66000229bc537000115462aa80008833106400044fd89fa0002282c5050001140e28180008a331c5400045018a020002283c507000113fe2a8800089a31c84000449f893e0002258c4ff0001127638d800088c71c4400044018e3200021fec71f00010e8624e800085631c3c38d8cd485430c6c62a42738d0e1adc35c82b082a3054447882c1059621c419e88a282a305443338af8834309ec53b415187fa10042d240e3862e09ca002c675175100063a0885d0a32217459d8005104a00040a880e304322d2c19884d107da1ff40f084b081c704140738af71ada025c19c80e282a3054400288250002042456782a10ffa1ce46b681a08543071c4c381a18676038a0a8c00110ba09b459d411f84de098404b4005823e054448887930e8200043b480051216073c1988359029e21743ed88f710da2f54231890d0c060e820a8c793067a1da2002c00511ae1e4c3a08359023e0aac08c88e511821f7419e89110d461d4c47b885d061e1b3c4fb84d5083613a451f856d17aa0a8461589010b0a0a1c49e82a917da05440d08d7515550a863a08793023e2304472811905560d6400288d70ea623dc42e830f08361a8c3ee856d130a2f5415081bb17da24023a9c6a309ce0dec3a98d3f0d9e2cd451f830f0ef20b42002c00104da0d643c98741023e01a4403890d0b66105c0d2885d039a1ff40028bcd11ed201e3c9811f0bbe25dc42e479390f20b0442e4741900e0b3442e44ed8ada186c54b85a5147e090427645f1814e02ac1178a2303e5134600380ed00fe2d7220bc5b3179d0e86138869703ba16bc6288063036207c41d08407944608ba1c1c297080d0006000885c81730f7c1c18793082d02de3338588804b16c450f40019082047c45589110002294c4854001858221e457388ab01c60cec42082c115ce22ac00085b110f2038c539884105822b9c455800110f224440718a95023e1a8c186801100d20ce44c5809711ee2bdc39c8c810d9d00062bf887901c60cec43c891101c6047c351830d035a00041988963112623dc367828509c613440bc823f175e2cc419c8a068003235c43c811f0d46046418688e511821f74480839d19be149c29489f70bba1d640008a991736010c05c80b706620aa4449821b05b90006293830d175e) (ReplayFast.packedGroup 6 0x100426884a3093e0ff42aa836107da0cc40318aa703de07841598121019600c45c3865913c6164446988fb009623fa4f1c94f01ce1a8c4ab80168b232b2c2c8882d170a20a232cc90512122b744484591959633122a1c3610a85163e07886c68a87150c5f181ad06be2e6c1f6833b067a018c2a281ef03f2078415982b50b6a048406c86930cb2170406086910b1e16444f180e9094a23dc0274659807200c4465842707d60fa44f1454397c60d7c5cd827b0f7e1c741f6833b0662018c0f781f903c20acc15a85af0cb2048455380310a861b1e0d689631781150e0d684a50d321b1c0608b19009e0f642a184b497c72f8c13d841697c70d842508aad00d20d645e781ef07da0cf419882b30b62075c0f08af70a8a2fb46088be313fa2b7c0a7881698232bf447f894f17f12fb64828bed1211300627086d297f332e44164bed8caa240a5f1c521057223ec4148cb910c12f060748ba98f5a1e2c5fb8796974712e41d14b3b8d2e2cec3e5466d873a24f4336847c97371f7c3dd82af03dd2e1e48c891d11ba012c4834b5d85e628b24fac85f122a27d444a4b5b8dee02dc3578bc096972d2c2ef85889697247458688fd10c622643578431050a19ca5a2c7df03dd11e62d8847896771a5c0e8839317c52ce634181e1073a35224c1c983041633d2598c44106e12ca62738828964f086419547298d2a1ca2582c4210abd2be66b786e4871711041c5837095cf14fc2b24ad58742107c2af4ad3879a10642b281870a7d2ade3f982f710192aae280849f01de25442b1818102d51c4635d87110d2a1ba254fc2c110252a6e24f84b112a12a562d788289507128c54f454b92c20cd204fc09f10e2152a539c7f70fde34e461f4a6b858e1fca524c861162a359a51fc16b006205b2012c1d10049027e04f854a943f287c42548179106225c40b827b0e3a35ea50fca1f1099288e16089cf0d46288c4314a3590b21fcc4298cf510bd288e16082c5109a2b7c4fe884b143f0a844304a0780d2128409549db8e3a1e624dac5ff0dd9027e04f85488de70ac437949b387fa24aa4cac4d112551e7e399879e930f194437249779856015a4b9c4d112e525b61bf88788e4f107c39347a98b622692123c24703c918e62ef815a8b7b0e742b6837b1a162a645fd85a51396026c1d4817b048216f431c87a88e6f16cc20f83c489a70dec2c38c5b0b1a2cfc33685710042033c227873709a613943a0445789ce115a4b2c2410f51112e2278457086610d406e844b037221e24afc10501ce2bdc0878096929f03b4073879692971a5425886e49293042409049398d461b3c53684c9084a24de5918564913f13cc281889e926b14e4000491184fa2f4a486c5b304f62522485c2fb1261240628d895f0a6d23de34f84f30972110c25d8491021a12aa479c5030dc906660e0837d0b1502e62b680990bc627ec2c38643036e070405c83a7074a2a5c2da81d71501055e0cc815691e304c4099887884cb0994330479981b22c823b9c6050ee513be277872b0f31239620f83c291af109400048c1884a0fb2455c4250cc11ce62d987388dff199437f865e914713cc281859c8dab13142a046bd887e13c414446a18d7a252a2c1c0d915d2253c00940a3814607ba2a3c7810c950b9654d86e681b3151c17281c901b10b960e8854681b3036417286b70d72160c2ce83cb0daa151c35a86a10cfe1a24342884d05820b3443487f9020a0aec0f381e91b0a2ee44ab83e719e222ba172c58305960b94276c07110b105460a884ec832705440c9489382a22652446c1511a2d174e0a885d29087054442145dd82a2177243cc151126d21c60a88ad281a70544069477582a21dd242ec151188521560a88ba2908305445fc482582a22e1a3a7c151156d11560a884548e9b0544593474582a225b2395c1510e551cce0a887328e8705443a7474182a229aa39ac1510e9903de0a880f68dbb05443a2408982a2022236cc1510e85192e0a88a3e8b2f054439a445382a224e20abc15102ad0fbe19d804e876310642af40d9876203642c186d908a61a841f7864a88a71b5434285af04f629245dc43ef8a8e0c9c17481b705ca1aec1f788fb112e20a414280df05510fbe608858287631b542a385830d721adc35086850d26004c00a87e10b2e16bc4ab8b1681b3151c0e881c907961b5436e82e50b061a1406c885907622ee41f983e7059a0b044128802876316c42d781e90f56234c47d894319c903662c186a101b2210436a85830d421a145dc83ef0dd61c7432540d98daa1b742c1854703a207241e582e50d4219fc34386890d0a114c06580d901be0ec45dc83f307de0f9c42e8b2902de1fba1d8c5b10b5e21545418aef0582146c5af87f5020e0ec2229c6d50b061aec35086850d261d04338828508a60dd42cb85af12ae225a3a0c547036e0b0436a81d103920f2c0e785830d761a8433f86890d0a0aa416689db0e820ac442a8bb907e60f9c59487f105e61fda42ac1e90576041442a47418a8e07440e483cb0daa1a1434986eb179613241f783f71546165c5948d1310091b761fe87408dab1ae457286dd0a8e1ae435b860b0026002c00a858305ca227c03887c90daa24ac16088448a8f151c35c86930d0a2b942c185990d4221062d7864a8a8f151c35c86b70d0a1a4c4208013002a002c1b6859f0dba)) (q (ReplayFast.packedGroup 6 0xece556820b09420dde1de842107d9064e5e6812f0fc20ecc1c381c70326281a179c83f11220b5e1428b5c832703bc5b640cd80322ab447a8193019907b629f856083270cc4447833d15be23fa066c12f00322ab42d985b100762e6c08287b5038e033201dc20b007600dc0e680cd09421c5415c8961077a0fa421640cd91f62f0447c4019825e07a40f681930032033416b81d1006e00cc2da8121067a043447f88f517ee0fb44608aa685af04bc42c81e90f6a06a40e381c90df620f447c85b511ea0cf447f8bf714a6134447e83ed11c610945f68958819b04144a1833d11ea0cc447f888f17ee1abc0ab895711f500660c982050032033428881ad12c6150c09782ab0336071c0e485b50c6e0cf4423891710ca0ddc58382e90662226c142856d073a2fec2d2824101fe1dac3d282d70c51033600c8205035a258c0c9812f036e13943ec88bd0f5a216c0cd81c7039220fc2da890314a615b448382a10e3a238c4488823050a1abc1798475047e27ac154898513f630ac06683790bb60ffc4a08bfd0b2d11d624f847489cb1bc410281ad12c62fdc24f82b9177e03bc23a83d50a7e12dc0258016896f134446b83ec88eb04bc0f681c7039216d426883ed084a0d863d3855e803306b44b18193025e00dc090833d0572006442d8bf710c900660d680fb025e07442da833d0c6e07344b183611212245c423801906ef2bfc408891c80330cf409781d1122e15b41ce81cd108e233c019801903da046458382e907da0cc404c88cb1136102c142837708ea12dc16bc6b104020b5a25bc39d0c961cfc02b83ac88eb0de42f7858686ef10dc23e436b967a25946134361825e07442da81cd003206b44b181b702322fdc3ec8903107e15b45298b0d130a27ec15083790bb6224414286af05e6358c15480b507fe1be215cc49f0255064e09788d3040a0ae43c581d103250ae609781c90327064c4294205820a27720c9c12f11b216d419e88df0326081415b8120840b06dc065803701d203bc3c5881d038e20e452988dd0542063c4444193867a237c0d6896311aa04bc0f481b706622224142838303261e2c0e3883907da0bcc1028bc712c1081656f849e832704bc1988889050a16d419e88df11b222d43e780190076073441c8a5311ba1a541bb871d138e20741f680990325063e142899a82af0fb413c812f0fbe048401b899509a22304553822302be2fb2097c205168a075c0c78157025e2ab454988da825f063c102812f168a075c15c4157831e08140978b4503ae055c15cca931209055e0c7820517521f7c09080cb02522d140f081d706c224ac1748bd50d3e126415c8515170a055a15cca9311f5055e1d281ad1526055c414418f840a04bc5d487df0242032c0948b4503c20d8449582e9067a24243f588cf10ca246c4a7882d155a2f54198849911be23fc44d84110a2a136c142891d0b7615242a7818f108d08160978ba90fbe0484065812906c224ac174833d04f607e419885af040a2424432889b122e2f5424c828511fe145448e82a90b762d42102c33d06c224ac5a281e117521f7c094812104f6105c19881f90b5e06b415a80cb05d208142c78133094a234c28a8b8502ae2072102c33d06c224ac5a281e117521f7c0948121025e09ec1f682e9093223045a68aa7104600c45698939010e0c944834133835a032c174858f094a04cc47c8515170a209c0abc4db198e1142099c56d198e29744478d6310b104be5d487df168a075c1b0892b067a0ae45cd835d03f212dc09788df12362fec23a412f826612dc5d482b917360cc40ab8897025e236a0abc1330fbe0d84495833d168a2ea409082b917360d741f6847703ae0ba44608aa70062055c5698bfb010e2074192893911b9055e3ef836112560d740fc85af026624544134133896e0d844958b4517521f7c09082b907da0784567815f01ce25644608016825f2d140eb87df17f612dc1b0892b06ba07e40978a95104d04be3578b4503ae2ea43ef83611256048415c85ab01962fec25b83ed01320ba41ac8119127a19bc1b585750ae624544f682d9026604bc11f87e30dba1b6446487710ebe13940ab8204922b1f7c1b0892b067a2ea409082b906ba07e41f6847705d223042d78939154e245401885bb17db021c569c3f715a523ae43085af10bd16ae25b87df06c224ac5a28ba902520ae45cd849f06ba07e40eb88d311f616bc5fd88f8896f1f7c19e8b45175204a415c849f03ae12dc54988fe896f2ea415c8b9b0fbe0cf45a2812107da026419880cb03c2075c54988df129e226c25b882c8a5b0e7459e88a5127a16ac0bd86670c420b6439a81330a5912de1ce84310cda229430d85ab096e1e6c0bd862111d52a4e30f8a9297c7199c2d34bc1907a1afc42c4b9b80d2128c09442b986c224ac19e82b917360fb4198835d17a6246c56f8896973711dc5d48b9b07da018c252812897372e6c5a24ba985662d161b0892b06ba2d125cdc33d03c2163c5cd805d056604825cdc477067a2ea40828af707d92e161938ca6959733ac3cb42b9867a2b2c5a281d703c20fb4159806315ee0ae40944acb86c20d7449542b9857212842c742b98572253c47f8bf910c90ae629082b88a870cf448443618a860d843ef812886c30acc1b049c192c215564e0812486c30d845a242518a4209422a1c5430932) (ReplayFast.packedGroup 6 0x1524459840b08220f8c457827d015d0bae00b84990192032c40c84db085e114215bc01703ce1a7c08689a304a22b6c3e442b580ba2ac2130c39b0b5109460f38aad002e079c42680c901d2229c07388191286075c34f8445052e032c045810d114206b451b84910932146c26d8515116228cc456869301b21a442b585a913120e9c2a440c98d3e04344d1801704a21f2414b894319c2078c24d81ad019109460868ac48193338424c810d088a257c0648b1902fe131436a83470295022e04582e90d3e043400b884d04a2220c1a3834310ae0d1445981d7012e2f5403188a71562048409481ad1142032c24c8a93115e331c52e8a5708a222b445884c90d2603644da425181161a7c08689a3002e0b4c63d81a9196d022e34f810d1346022c1758cbd035232b2045c69f021a268c045884b18fe06a4567897881171a7c08689a302320d1c1a18345012e2f5412282230606022a122c30101662192045c10d17aa0d141a1809700c60d1c090808b104201c4416408b8d3e04344d181a901da329c045894e8447204c6588af683ab08640ea4205800e0e5c5e6839880fb0f3c1f8807d080d02b658d80ad17b907a666188a883cf216c00b8c9a835704ac1a18063012d06a614b86fb088a078c4af419384c2239a0abc72508b604aa099c05d158d04be00b89528077078c04b4019852a07840e4872f186209143d9827117ea19d41a28c510429005e3ef812f00760cec00b8aad021a1a7c37d8943035a048409489a30d1e124401b8499067a0f542a04017803204bc00b812901f604140ab8133032600dc3d68cbb0a21064e00b812a826700ec19d87c703ee064c2d9812f0392071c00c8157002e04a407d81b706620cf423a813309ca32ec4824193825e072400c8157002e04a407d81b7067a04ac0658193153232ec617419392062a2446a4157802e00ec19d87c703ee04bc0ab81c9032616d419e84b709a214fc25c83ed084a157a0c9c12f002e04ac09481050032111c0ab8ab5066207240e380cb036e06a41fe819313ea0bcc42d41a9825624ac1f681631609064e00c843100760cec3e381f70b6604bc0958129088e0cc40e481c7019606dc08c83fd080227d42b68133169621846b1889682af04bc00b812b006e04a4082820b003206dc3f087ad02ae1e8461d83770f15055e00c812f006e041407d803b06761f1c0fb85b1155e1e2a00bc03b06761f1c0fb8019025e064c00b810507060ce4090833d0d0219d433f80cb01ce0cc40ab857d0352128c2da81cf0b2608442e781ab170e164432c41ab87fa07a20d4c1570076064c00b81050662048407380cb06760ce404b833d000e1f1c0fb8019088e04bc1ac84a50b620edc2a181d5154e088c49586590a8a27f460841578326005c082833d0076006422381a1094a055a0c9c03b06761f1c00c8447025e00240d481c7039206ac0c981a1067a1294460815709a226541f682b7154e2b4c0438d7b02ca1a642b284b50a7d064e09781c9038e00ec19d87c703ee16d4251833d066211d432c813315be27f444b413399ae2192066c0df05ad005e01d833b0f8e07dc00c8447025e005c1f681d100660edc25280c1884a16d200bc7ad018200ec19d87c703ee006409780cd01f6047454c839d0f1616cc2d88a83002e07543d082a719761f5c3cb87130b7503363d6833d06621e5c4bc8adf15ba055c00b40c18f5e00ec00c812f036e074401b81cd10b6217c090882f01f6042455787c710a607dc2d9813710c100ee159803a809f04dc41740338066232a01dc1e103ae0064223812f024204a4065803707da0cf401d892b009e0304073894f0fc20dbc28b83d507960dc454983ef162e081402684a481830cc409781d7036e030454981330e3a20a444b82f5019904ce0eb833101822a4c09989190ab61a8c5598957165104ce19e833101820814099855b118504ce09781b704a10306198833d025e06dc0c9404f83c232c4198833d10ca212c357895710c2081438e87191726218a01dc2b506620cf419d83ed025204bc090803703ce078400c844705d20d7c01d88650f5e32c442580c110261abc4ab8861040a2f4c0d684a510a62c640278a6d098612e40998b2110c507a6372850309e6004a01dc35f066204a409080cb03c2006409781b700762e140f485bb04a320ac0c7889883d304840978019088e0784094803b170a2ad41748331067a00dc06581e703d2075c0db8997065a18d40668193905a063c44d40cd9a7a2a4c44b403b825e0ba4198833d006e0784364855d065a253c4f18ab309b2081200cc019019a00ec0c987b5020a216409080cb01ce208409781b70662063c44742058932055a0c9c019032604ba01dc0cd025e00ec0c9c037024204243e382b303ed03363dd81a48077033424f803b040a2f543d6819304f6005c19e8aca832700ec066849f03ee075c1028bd50f5a1e2c33680fb02420cf436340cd807608145ea8129177e03ec3e381a503ee1e2c3d681d70cd900ee5ea820b040a128402f8bbf0b461f1c0d24019825e006455685b30b62082c01d80cd09422f340c983bd081604a407d83b3067a0fb41ff87ad002e09443cb43ff92c203bc065812f036e071c19883ff08ea150c2f184e5108d150e09781b710c2225c0c7882889cb187c5ad4475922e244c56e889487ff27ec48b89e51225))))) (q (q (q (ReplayFast.packedGroup 6 0x217a02fc059007a127c0944059808603c407487af052a066c01d885f109e022c155805100d2018c4298bdf10ca15b41ce8cdf0a4e2a5c2d283ab0c4e18941bc80ff0ede1d02021c03d093e010c031855500860174034803d093e00ec0f1805f00b201c43d78441070619d45f44071812a047c0f18295038e081c0da8cd116b1017e02e8069093e1404092846d08060e5c0b48343079a288202cc82f00860d34432803b10be00f41828059135a218a02cc05d00d2127c00b8695096226442368343072e0cac1f886ec808700f415c403b807a010c02e803b10b2127c078812a807700ec021805d007a016424f80f1024d016602f80590b62214c045804300ba0e7401e884f10b210c403881031a16186c0bd8c950f3612bc064c7430f39016602f808b0086017423b820b03a2001c2bf803d02fa07d40eb81e30192047c04b882f15e602b402c8121093e214c43280cb10b20e741a3884b080a340469340c980860174046812101e22164038810e80bf010c003857f007a2184475805f02122b6c24f834f0191010e2bf812f020a0424021886111d6017a021c043011601c442c898302af012c429412f808615fc04584770232082c0978071009628d2097c0430afe00f443088eb00321ebc276849f1af1029603484a311c9016601e8af3093e13b2021c03d0f72022c432804303ae07843d78297020a0d1c1a78bdf109602640318af304462e6c24f814f05de214c42c8431014a218421287b303ba016404380ae814b0e745d6852c80b315fc43088eb0f66180437f4043807a219434e83830f5e0a544d181c90af206441a68bdf068e1cbc2d8806303ce08542e583cf0076216424f8c75014a050a01ec08b08ee010c07d8105021204bc02c89830d2e214c33681d7047216bc61488650d3a00f43d78295039215e41a68bdf068e1cbc03181e7042a172c1e786a102ae167a052c725025500f602e80f103a200f40f780a507c508e6045847700be30a443281910f5e01745094191852a07245408bde82fb2f6c61887ae80bf1ecc00c8bdb0f5d0166021810902fa025c02f808b00b22194290804301f606420bec08b00b22194290885f0086042407d817d032311ec3348b5317ee187c67f885282fb022c027806905e9013e0f181f503ee06dc3d9811f009e218202cc3e300b2017e031885f011604bc021810508ee082c02f885317f6075c0f381f7105e09f40be886080bf018c250805f07861ebc0f0896680b304bc0218109020a08e403484a10b6621841f18a0700b203bc3d788131a6606441a3882f05da0ee211cc08b0de2217c021810901f61ee4429823910c21ecc5fd839d03ae309c23f852307c60264031836b03de16e40db89fa847318dc2da41e78212041403183c71a661eba097c8590086041408c80b303ce0acc0978239196508160eb89ee825f20bc4328043011600ec42f80fb0f720d1c176820510c21f942de812e8473079c031811900862164045803b0166219442f80fb021234cc1a3882f05da081443087e5155e04ba102c5e304b60ee452c89f083cf04640a5c0b3021f0f8c432403b8212041407d808b08ee040c03485b1136e082c3d781d1015a00ec0fa4103955e214a01ec39303a200f2021c25103c607840218103021e053c18282b7000e0ad2087c81304462b3c60b80970f5e11040874103808609440f0808b08ee040c4098cb1024a048403484a48207046417783470489010e12881e10116040c1f182230086216421884db0296113c3dc84db0322079c1ef854e83cf064426d843108a2249406e80cf08a5052e12881e102060f8c111804310b2136c0c881d70116216421883e308ee082c49e812f06b6113c2a78375009a0b24430404384a2078408183e300c6010c0f387ae81ef19bc33382d8808709440f0810307c6088c0c8814f00c602641a3884b069e022c15781d70f72046415580b101d225f45e6812d0296214c25f866d040a148c021875701ee0d6c11c82d50cd60b6a102cbcd10a60f3407486f105d6253443186330e1e2da410242eb971a2182081c251055e078c00b80c902060ad612881e1056a1eba128c08b04a20d0c1a682ea84a3094400b82f30f5e0a5c1c1869d0192040e074897d02fe040c1a942f38116268c34e80c910ca0bcc1a2809700c604a425082f597ee214a179c08b05d7219456f884a856f046465e881310960d1c4c087af02060912128c05d04a20bac15b81cd03262b3c04b8cbd068a212a175c3c7056f2b3c1824251811609441f18009044606441e3882f15b611dc15a84a50e920ee443042b580ba079a128c05d0192079e07881208117079c128849b035a022a0d4c2cb019321640388864811703240f381a9011503260f3810d0d3e03244d189c303ce043456781e70117094424b80c9199203245f9817709b6032416581e700e2043434f808b09222404432408b83ce094424b868f0cf6111434f810d13461a1c2e08acf085e126c0bb80c9011604bc667835b04ae0b2c42c881309b6290c227837b10be23ac5ed425183ce04340948adb00d2018c55f86fb03c6094404b417783ce043424c8177157e1bec0f18af3012e2e6c128c187035a2b320bbc1e7093205da064c01703ce032434f810d134609443e480ed103203c445382b70932136c15a88a10062017406581ad05d6124428d8a550df2) (q (ReplayFast.packedGroup 6 0xe742d28241182603fc181876d06d20d9c180808886ab252c35b86b90b3a263a1a9c49312a90cae1658860860b200c2498804843f147c5bf421d843e08744fd4303873a16941208c1301fe01143b68439011211f4180c17b11490bd6265844e85df113c21a843310f10bae2f785db06f62cbc225427385f21abc3e181ff11e107f606c850718ad06ae1978472821f322c214404f809e06ac087832711420c9c0fe410f809e043c4508853059a0b043ff801710dd04563d18852821f06ac34a850d021e04541aa81610dd61adc35c82b70c2a00540778a1b059a30fa08ac1ab022a09cc0fec84d03fa0b3450387f883fb03bc6504115821e06ac08a884d05620bac45780fd029b1afc4564115821e06ac07e871d022a05340fe82ef10c2281c0cf42ef85de0cc419a8c070fea128464242ef8d2a143453389c505ea1afc17742f5983e2bf2179c25d13f10bbe48b889512060bb630f86af16a50ade34a86870d6e1ae43f4847283fb05340778c4b01fa1c740fe80ef06620bb406582cd10120b5c3fb41fd81de07f20a6c71d07122ec415b82ef029a2182177cbb105d60bb63f98c0f15f90bae5d88389056e05361668c3f023b072408e411583560aac08a89d102990ae61668808829b0b04535411585820ae2087c1ab021e359469b410f870e359434a86090a1a09cc08a89c7021e355a08ac2ed05d60f3434a850d021e256c1fc833b02de05b4075814c821f1a24343867f08e604540f0810e85db0cc4175cac90573216c57e8a2310910ad638e885905822c1c43a40a18c3e0e7c3c282b513ca18fc050840f10490ad62eb85e916122dfc325404f809e06aa157c6b7133906ae453818182760556401814b859a216209dc0170f55030e1608858809f013c19382af027627141d280c31592238c38e82cd027b202c407833115ba1fda061c3270d2a14344e88d6901de005c0b580c315ee048402e808507e60ad4239868712b504ee19382af138a0ae44328861181e1fcc00b89d101832124511885a809f213434a850d0182013c65089d101de22a423988b7085e0b04434804b11662f7c57b80fb073a11f2027c04f194203ac34a89d1153622a41608869180a35b4459404f81fa05543e48ca113a222a407783750a1a03f40c082c110d2107409e80d9071e15e40e4804f093e052c0d58d4d06422d5c09d8c36809f0724602804f1165052e24f814b14e21a0c5be418183c229ea0aac375072604f616a88ac81831a5428683a5115e0ac411c8155115a0b04650886901de022c0608bf71166263c38d8d731ada2c745fd843f0c6604f40eb83970f6600241c840c181de1a5428680c1093e2a6c0c08c4117550b562f182b285930f744f9429588e60a5423642b98d2a143438e8a1a856f14346b58ae90d2a18cc2398583002a0dc215ac6950a1a0fc41fc88cd08da35a414a42b3837e1632157c6950a1a053c1fe817d0e222aac34386b70d720abc00a801300161f2c64882cd182d0abe28686eb0d2a2f2c46683f90aca03ac0c0816c852b10f425442738d2a09ca149c7c714ed0a36270892884e70ff413942818c6e26342d9865c84b710f4249846e84a30e8435e42499a7e1b2c2f587408227044c27542458cfa2daa11cc2b10f31088e13f80ae840f1a94353864a83cf0a3451240fd81fa20c4160882e82c303645db403b8862128c047806500762cb409540fd905e03f40b041e389a21ce20c8c29518c905f61fe872882d31c5c2b24155856205520b0c835059620ba07fc5a50b52090407f414b8d2a2a6c24f84b108c61ca419580ef14e2030434781810256343c5ef412f871611b208ec5790f5103f616680fc821f03ac07983ca820713dc35c843f13c103f600b87f08183127c280856280a70ac43cc80530a1210a205cc3c5092a082a051c3ed06be244203bc1cf0146017e1928c20805b16cc3d98281012e00b44cb40598b660292016c4230059013e0458bdf00c60d1c0f7869d0e5e291c59c8c74808709c420b403d8a6613cc2b2403b812e320c297812907361df201ac52301fa27c2018c03d0076017c0188043006a2bca021c05f006200f4031803b0086022c42c843110be128c42980350242032c52e403580c60234699811f020a1ebc5f28077017202ba018c03d00be018c04680590076046402180b310ca1a7404588590862217c23b804f10c21ecc212820b015e00d40268853073a01c40188a75024100c6045811d00622fec4d187af03ae0e0a038c063015e04ac1b081610abd013e417808b08ee00f401d885f0086216402f804f0bc628ea02fc1190086052a02cc03b0232010c059886510b2217c01e851908c6218443185df00b22f7c149884b0eb624c202cc5df011611dc51d804f80c60dd41bd8853094610846904043807600f40458477008603c407480ef0f5e016402f81091a66013c03880b910be15b4105882f093e030413e88610b6a178c5c883bc818302bc3d38361010e15841e687010a7d02e621080c080e300ec0278059008603c407487af00be0424699882f03c2111c42f803d03ee095c13e80b910c1013e01e808b0076217c02c804301e203a43d7805f021234cc41780ef060a11dc14a8bdf10ca025c02789ad10c612c434a81e1093e005c1a1832b049207bc0db807106ea11ac3438d230dda2e3c2b085d110c2102c4f24071930a) (ReplayFast.packedGroup 6 0x33ec07e42f184320bc2276c2190e45123e24780fc89cb34a407e44cb93be03f2261ca4d01f912de53480fc896b2a3407e44b396ea03f2257c219164912a663180fc844f089c07e41cb839603f2109c2190425051610c814489231edc07e4485906e03f2241c99f01f912064c080fc817b02f407e447f93aa03f20eec1dd01f901e603c80fc8443088407e40878432021a106c20d01f908a611480fc88fb17f407e447b8bf603f223ac2190c2d01fe03f80fc8413082407e4329865203f2136c26d01f9021610c808484230864108421584320852117c22f01f908c611880fc8103020407e445b8c1e03f2229c61101f908b611680fc846b08d407e432d84320cb2225c5f701f9111630380fc886f183407e4225844a03f218fc31f01f907360e680fc838f071c07e426f84de03f2138c27101f90c8e19180fc863b0c7407e442f86f61682195c2550c61068e43081a3033d083e2ae80fc8347068c43e801703bf0cac45741b58af6077c10781b48847025408544158b621c7a002c0e9000a3582115c22b01f9101e045886887ff1aac3c743f397022fba080c43302021d643a043cb825202ec09543c785622132192c4f113e5076e33f80cc814315b430f8b9703b6087c1cf80a10f0e1e143bb85d30c7a18fc20a825e819b3554029cd050ff20cc43fb805310162b741b340539a0a1fe438e892b1a0a1fe438e88e30fde0cc43fb83c71012014c40183250fe6033407e43c79a0a1fe438e805302b21a4c06c85ff0f321b9c19383c70ffe0cf40d6827b0b5e203c5fb8665100a0fa447b8512878f34143fc871d0bfe0b4613d8a2b07d904f66c080fc80a734143fc8159027a03643f983c70796202c13d871d0b5e1e6419e826700a60b4464c805b08ba10744ae43cb9a0a1fe419887f7067a0fca1e3c7f906621fdc0ac83890b620b44405845919320a7c40282ed067a203a168c6950e3a1e645028c98827b34143fc83ed1a0a1fe41e582d10ffe0f1c09e43f395ba203a1e3c71d12210b4668287f906621fdc1e5880f10120aac1f6809902b22bd435787b10ff615b435686f90dee189c3128abb0b2e1d1439f877906f20b444bb83ae860b02641f642dd8bc62e7a0acc15907fa0b4a0acc7f315921fcc65083f31016056434988090d2a26cc47182e9064a1fbc07e8a450567178c0df844882b30fcc4058ca1078e2b2420388e315160ba419287ef01fa0acc37283ff1012182c2fc8c91067a203c0ac80cb148a094412d842282b31fdc35784ad050a1fbc3fd842f08ee14c4221840f098e0c1409682dd02f22bbc0ac852b04021e7a217c805084616c42178251100510be21889471ac5108e402804b0ffd103e298856287ff0fcc4058ca1080e0c9435f80fc85673284203832501fa2b2447187ef05d20f1c1f9880b0d0e036440485e3037e11240658a450c460aca1e3cca1078e1b8c20343c78a0e1fbc28189c919420f1c61980fd061612c45228803099232a43fb8285055206dc0df88090aee1b5c2cf43f387aa34143fc83ff0fe62b2405187ff1a0a1fe41f9849d0fe62b2446085650abe0cec24e83d51a0a1fe41f987f3133e03f43cc8809037e30ec55088030ba2124c692894a880f26cc56443ff9a0a1fe41ff87f287e71fcc1e385f51a0a1fe424e827b0e720fcc37083ff932a2b221f9c7ff078e17d425888030a0e1fbc28184c90fe6291437783f30aee20221f9c7f3148a1ffc40186ef10120fc62d78b7687df025c3d988aa87bf1ecc33043d587aa0f2c3fa43d587aa1fe415e87f287ab0cf46aa43c789e60f1a1e5c33d05a50f1e2818c9084ef09dc07e428987420a221e1cafb01f90b4e65087f284ff180c07e423d8c8608f431e423384661fcc1678c07067a2132119c677078606b41e386750e1a19ec018884d07b60cdc13f884b046616bc326869907960b4c24f80008797125c24343c380620f0c42643c7877a19dc3648d010d2a216433a870d0c320f6c13f833d0786214c60387f300c615b42d381d703de06dc61d43c3867a301c3f985b304650ef64268031859e1fcc162803110910e1634a85091ae50c5e2d78a6085a70b4c4268031070a2122169c2d310c6216c00b8849144621941de863714de101418b881301fa0d041ed833f00f22a9c21383cf07d614f21dec85b002e2124511886510c61aa443087bf05d20ef410c8a6d16910ef617480171092288c432886110c61aa407e8233135623aa0e7c5b1039e2f3a1d4c3ad176a0ea21b7c0150016004c1b743b9859e20221d9c1cf01f90b8e33182e3015710a44b3808f01560e9e0d281e4873310fc67688ee8723179c31f438b8ae624b218bc38b1a8e29bc07e831710950e2e4098b4906320e1e202884a870b0b144264377851627b2071c0e301f906c60d880fc84eb0e745aa8d0a849709d407e41958bea3302091c509128902fe18b80fc8153305c40940a5832a03f2046c5ad0d26036424e84a3083e252c37286650cb6141c2798503049627cc628862b0aee00040468097014a14e4105408d8b5a0234054853f19ce120c242848102461a4405f8ab486e30c9407e40d38ada0dec1bf80d286d70dac54f881486d7204c00b880686cf005c19e89be86c30b34402435b802e26fa181ca1f10c50c061b28547070903fe21b867309662292044c56d033215b42c5839d01362fec2b681b9058a))) (q (q (ReplayFast.packedGroup 6 0x1a544a58687072e127c0ac809509860b3c0274095893a0054005835b057a167445186050dd605a4170894b058a1aec20c8b2704e219840f58095057d0b1624983b0857f002c24e8ae682d30054005835b088e1f740b480c2857b002c1ad849d079e17d41aa80c305c21f740b4c8a1109a002c31b816904ea0dac06f837b05820b340ac897f080d09d624e8507098508ce24c810a843721340b4c04d1941030e3ee88ac802b127400a85f50d6e160c119836b049e0c6c061815902d208841668583093a05a413d800b06b62164425885310be035c35786ef0992301c1f684250cc2159430c851b0df9030e00a8233049e0dc418d82e90bea1adc2c183cf00160d6c24e80c30932086c20f8935000209ac330862d012e23443c4808684370dac0d682bd0f56086c42487fd1a3e09d4424421b86b224bc16086c90c6e0c0c110885f1876272c10d8376857b1a7c0868d61024a2b6c07c40c3802a005c1278371063608cc1b585f50d6e160c24e80c3109221d406f8d1f02d209d611085cb10f5030e005835b0bea1adc2c1849d06b21b2431b80c305820c0c42d81690d5e0a2c218822118ee217a061c5f50d6e160c061424f893a314a119c49d0a0e0c9c62f42218bea0f3c2bb83de82d309ec39c403d8ade176c2c44015802a002c24e803d083209ec044cd850cc100f650882cd0582056400b8ae0802b00540ac8605046500563028a110582005c624400b8016005401e8533032a0cf41608c48807b00f4005875302d100f600a86e30f7e002a00ac08900160054110849d007a093c2818a11002e21b2127c49d001605a429d826b0e16198200ac00b0d6a15d424e8089049e05a400a853b04d6078a127c3d50112127401e82210a0608ce1668a1081131d4c005401582d2157c29b84a680171274044800b0a060ec2005c221046627cc00980150016270a119c089093a14cc0f4c4f30ac505fe16580308113088435a849d0c6e05fc29b853309fe2c840f48605088a2c7463780750946127c1fd80890ee507a60f483d5059e34da0f4c17f0a6e07a435a857505c205fc251851b1a16254a0bfc2210d6a12741278419084a107c2ac83e3057e127c49f82e104ea1c34323862f1ae6025c33d817f0466131c16589f284eb127435a8b210cea26bc2e889cb058902260448c8e849f1274110824f05ca1ad424e82210c6e0e1422382cf02b2128c24c893f0aca00f42818603002a002c0098373057a0d4434e8275191e29941efc69307e10af61a38ae1057a28421c2c221093a0e1424f889f0ac90e16110849d07be0e1417043df893a0884302803d00e90b961f1822105ca13cc28183db802a002c0098ae105821eba172c49d0ac9093e2b284f30a0627ca110c6b5093a18ac2fa824f0e1a19d44d782e50ab20882172c49d049e0b9446b83da85cb127431586b5049e1c3434e891e81130dec04442bf857e0f52170ccc9114d093e24e862b049d088635a849d0bea198438682e50d0219d41ae85cf135e0b841108507164d093e35a853b0bea0f7c6b986790b9e093c1f743df8bea127429d855307bd180e279850318dd18063208391082223722fec84d181222c2162c8ad058a21ea2fdc2c1194517de17d8b928be310f424a8c348ba7136436942eb85d6134a2e5c30b1459102618581bf002e0b04154866b1a3e1024150887e8b17005c49d404d86b6111c3ee88af009a111c3ee80df0b160b0420384771972082c02c458b91420b045148406809b15b41ad84470fba174c45085cb037e0b0422387dd10d222bc2038477041610c422387dd1ac6205c2c5837506860d1402680968bcb30ec45045d3837e30ea2e5c4470fba294c45845c19036140c2798b1f17de1b9a2ddc063079630b22dcc26d06e20d8a023cb37008e2c3a2d5c55f187a00022d4c4c909c211b4077c0ef06d514061b58b310fa5089e2f28c44808f1404113831d0fa6011c598432386460daa1adc86505820d6a1e1c0d90785103e279840e85ff0bfc185804f06d500ee2518069177e00ea064ca991002342406445a38a020daa0bbc17708ee128c10587d0823f2efc08f435b90ca289c1ad88808b43037c57541fd83fa0daa2cbc06d1095164617e89a88b1f0bf4498458387fa252a2bec4d10fd915e62f6890a8aeb118c4a541cf84da073a2b9c6b1118d15ae33386b312da162a0bdc2710e7100ee01d8096819305ec064436b86d62fcc40c456186261dec3a0455d89a21c9a2adc55f0aca14c42534555883234b2141c3590506347c235ca7900510e5e2358aa507620e5a103c855188e081a2a3c08b10ed0e163788bff070a01d21d3c3a703ed085e10b822e8a871ec43de80170f89114605a874680eb005403a44358b5e31421dcc46900722e2a1ccc6e906ae0abc27989f2819f10d4067845081a70e0406942ef95da1634517858b0bc2210c2b882ee80eb004c00580750fa904be097846e84eb15b413a4317877222b207ec31701f9073e0e780fc84330e6407e4133826603f203bc07701f900b610c802c809f08640274071843201c20c9c19301f9010e02180fc80bf017c07e407d80fa03f20fec1fd01f9099613280fc8a7b32bc07e41d383a603f229cc6f301f905260a480fc823f047c07e452f8be203f2131c26301f9012602480fc808f011c07e452d99da03f2295cd3301f9147e49180fc8a23) (ReplayFast.packedGroup 6 0x64458853394a622b2297c83303c203c45eb86c901de2904197848111061aa4142852b05761a0451e452b8212046c295451983c212840348bbf0965144e456837b0bbe18e42c682a51099144624d820a82db1a5469d402380f205b200dc02300362662287c0ef1aed14362e885e707661662285c275065511b602689928433110410c43c181de168c2364219892208621ddc3c10776019c21642e783fe08240a4814105cd123628f8b30830b12340c283f08a0f04fc3e444f5881e13d2265c13f09951416218844e8a0707343e444fb810208d227cc36b0dc90cae195835a89eb013c4f944d581da039c3e444c5869a025a049c0930d521a8c261c883109a0df6160834710d1024e426830f0836135444e87c514da1b3c36684c909d2192c39f8ca1059a127c148837d0ada30ac049437d86ea0df42c2846d050e2f1a16dc2db1941130650388a0893b118c2b24265889609920a7c14f164d0dae0a78512865b053c19640f9829e03e2043c14f010d020e0a78082828f053c0a3416782ce0daa0b6c16d06d505ae0b5836a86530ca41b5448b8a0e0daa237c50506d5118e27a836a80f301e41b5416582ca0daa03fc07f06d503b6076836a81e703cc1b5415f82be0daa0b1c16306d510ce286836a86430c841b5431986320daa193c32706d5039e073836a81d703ac1b5407b80f60daa040c08106d51066285836a881f143c1b5414182820daa09fc13f06d51026378856688031bc42a243fb8de215a21f8c6f10a8107ae37881ea87df1bc429f435b8e1a0d6a1f1c53b06b50f7e200835a86930d241ad434b86960d6a1a0c34106b50cfe19f835a869b0d341ad434f869e0d6a19bc33706b50f56384835a879b1c141ad43c98c5e0d6a1d8c62b06b50e66383835a872f1c2c1ad438d8e060d6a1a3c34706b50e1638b835a86d31c3c1ad435f8e260d6a1aac69b06b50d4634e835a867b1b041ad431d8d6a0d6a117c8bf045d05be0b7855e84df09bc29740f786be03da17ac0d90731011e257804680ef09b403b42e5802e34c216dc3c9161d0436358810c82030da408042d988660bd2051c33d01450b3e35186f6858b0364490429182fe0a42091c6950245052614c8148800b125c00242b5856a0b8200cc5af0031078e13d81e2857f128c3c942bd84e2144213ec27d1455099e00b8266818f1adc06340958aee0252046c57f011901261b8804881fb09fc07e413d81b204f215cc6951535029e0e8838c801f029c0074291909a0a3e1608406818f17e467440c5822e031406342758a660d6a127c6950a1214f2117c36b0fee29cc6ae422188c60d6a10dc24d045d0806166880283ff0c741b541ed8a320d6a0f4c69704a20e841c4841f0b5a338c502836f0e421a2c00a41a98a6e0d6a0bec27b09a20d8a0bdc099066905be23181ec82d30ae4160801710f5030e15c82c110f6005c061410f821e196a096c43f093e13c4237411382de0daa086c5db0b8503de1f6835d084a199205cc0b9077d03562688ad4812b11ec0e9408d94ca26f448c4089920e288c43f404f89f60daa026c4f906d500c62988113098d005634b84fd141d002e0278159180e002c460803080171274005801509e60134027855a8017013c0ac8c070062002c0518994810b035c06a8858809f00c4027832701ed013e1b5804d002a13cc0188483093a1e6404a804f0582005c68f887b010a21d2027c031021a09ec00a849d00160f64044803100160d6c00a849d09e6025442586af009e126442d804d10b210c43cc885f11820234424410d802a13cc24e879910be1c9c429804d10b217444e540f7849e00c204ac031063615f2042c0df0b95013e24e801509e600c42b1853504d60d8c018831b093a005427987990062120c026840f0ac614d41e6855f084a1314027809700160d6c19c808510be2164425885b10921abc218808d851631da042c36b058221d443d87fd0811013e193816d147e0212026c49d002a13cc3cc804d0e4e127c081404d893a0054279815915aa127400a84f30f321ae4018800b06b605f418d82e90b06174424182cd10be212c42987b90099009e148828f004e2502026c6af095a07fc37c851b0e5a04b416c80f705b60a442c38201108100c6026803105960136547800b06b6013c3ee800b06b6127400a84f30f32013c061810d109a229c454804d088a09d40d4817b06d50136005835b093a00542798799009e030c42688a70c6e013404a404f809e127c0ac8d35009e127c1678158809f0234027409580160252059c7dd1a6d013e005849d002a13cc3cc863702b205a426080b3098629c402740b3802a05a429a810d00161274279836b0166107c2d5404f809e0d6a0d4c49d002a13cc3cc83cd06aa086a059c35b0f32040c06180b3109a229c454817b977622820b4c49d03d20052086c0150a62110c34f816902b2043424c848a82d300542798531001612742b18493023202560d48d36811b0b3c69a404f818602cc426804d114d00560058015093a013c3cc84b1035217fc24e800b06b61e6445184b1109a32840468220809f002c00a849d0c6e05a41e785f506aa02540b485f5093a05ec027421b893a05ec0058637012905a6027841f00160d6c00a849d0b3a18142d98b7a812b0b841ad80c30fba086a027c00b06b6005424e82bd0b3a228c302816905c2)) (q (ReplayFast.packedGroup 6 0x132423788510d520bec36840c382de0f7c0c3832316dd01ee0b78187066e0f7c5b7807b065a030a0afc7c7154e0b941fc8086818701ec0b7839704ea06a41b38c0702de061c1ef8b6f05d20d9c19b81690186068c062815f0fe6095624f85ba82bf268403640c386821f1c0c383df084a198413b826501863242062c0c510962d0442c40c5841e1b6a03dc16f06ce301c0b7818707be2dbc1a087c7079a0e5c1ea81a906ce0cdc1a581a3084a0b0c3308255006601ec24f8a9d099d01ee19187c70d32129c553807b02be11d457b85c701890d2e5b78323070e0b042028866865f2014197854685cf01a42518a4b173505be0bf816e807700ec04542d786960b9a0b7cd3702de127c2b88a8e857f03bc503416f909a0b84547816902de0afc06f82d7068e01b215fc3f3057e22c40b7816909f62a0c44184c581960b5a1f9c169057e22c41f9816e884306fc50643f385c222841bd800b03460b5442642bf82de1b245788869068e13b20b7c56f11620c74110884d0bf632840b782e11296046c24f83f282df15bc4588221109a17ec650853b02d21624450816f057e0d3c262416f8ade22c44268ca102d217ec29d85891142128c2ba80df08ee0f8c13a858d098a10840b7458d89922a8a2c4c7c50b7915d60058221063a0ca424585c10dd619d45f7847d0a1515be4268ca1109a15bc24f85fb0ae3046c1a689c08adf0b8442685138bf63284289898d0179144e289811f914202f42518069023d138e1bd8b4f166a138c2b04569885e214a2b3c1591019154e2a986d28ac30dec62d858d0b0e2cfc010857111261cac3b181c4867b0cf414c455b86960d2429e81128aa72e843658d3f06fe1a9c3548560840b08142ae455187c6159218fc5a3093e03bc18f44fb8916088425185630abe0f8c21082e78692025a0b4c16902fe22b214cc29905cd114e22984fa8a8b1ae45b0416982d2217a135c26b06c5095612a855e8a830e5c2b2453f8aca00cc33040818832020408943918c3e0e4213cc279030d14f603c80968a770a4465045378016149e1678862899f061c1b384251092157c24f8a6a80ab13443f98055075a102c267445d8a4e255c0d188630f72213c22e8853073a286416786f90c321894313851b0a6e217c2b683e101360dec42c849f02fe2134268817d0ac60ba455e45378b5e0ef429ac97302fa17445e84527939e002c29943e18a52149c56c87350bd60f84124453392ae068a22ec4770416255c0d18059144605fc4248017109910764dd885a881b11741c9841d190d01ce20680728a3f0ec42e744df85360a643d744bd80fe03b408943ef90c6274c1f7846182fe22c21f7c017048f0b34406402b801200ac1238bda87733364089431f87720f02052c695063e02921f2c69501de0ca45c0851e814b1aec12780a5057611f42ce43b98806044a192c46917e10c5e00582f1802e274a12ac0330002198425c83ef072d01d61968087066a10944ac407183520d541a9403380e219242e2864500660fd40058d5700ea08a612a81eb074e0596031818680e300cc6ab800b07ea01c403a817d05d213244e983db08c62acc061c17d00160cdc0c3832d084a08a44ac40718066355c22583d90186193c329865100660fd42e884c90016247c0be82e900e2127c4dc8165154e061c18389d2830f0d0419f809680e300040388187012e0cfc55989d2818700cc2f9844b00160bc4268827b02fa198c2128559066a0cb42d18163024a060c04b833f05d2274c4d680c285e300cc48f42c38b66107c2688970840b128c0348a8307721cda08bc00700ba07bc01b812b0242126408b407587ca05fc19240338016118429983f5006617cc03a84f107c900ce178800b08c214cc161803307ea174426483170a6a01d423a84bd04e2137c30c8645040a07c229ac00b058617442e485c509bf14d418384de8a6b0c1c0f642f188c20fd42a884b90aa601d42e282f10cc6061c3d942f180160fd42308533097201d422582c30b66146c2e884c905e206a4183c6a30d950bc62e884c90da60c1c17888a11152337c1a34533932a1184005836705d213245598519901a08961668862806700cc1b38033132a08941fa800b0a3211d42d7899509a20ce228cc00b08c200cc4ca82e9044a17cc28c82cd09922acc00588628a3320344d68808806711841fa800b0a3213c42d180750be6112c0198d51116222b4297c311135900ce1a881ed08c217cc2e485c508960d6c1a6834f0aa606a404b87b312d600cc0ea451980160f92230c00b002e0f94230801707ea002c278817f1162046c42689f3138217cc22585330699118600b800b08c1137e1a8835a88c3127c1f2c17f0bf90ce61f6833906ba10940f586628187030c42f432f8582216a15dc69516e5065634a8a1b0a1213dc58981950dcd01ce2f784df00e60de41f242b38d2a13dc57c8632842b1c741938c5283c3005c36d4191864e103c375411b8556101c0788833109a2f5c0f0811b0a3214ac45082bb06a2012c5fb852f029b22bc00588b0823720cc0f0832f0236228403481f50b660534457411b9066213429a80ef109a0c2c41981e101e22f5c19780cb06a2268c1a3834d0236220c5bc88af080a22c418e8191056622b20c8c69503221cbc2308a1d042905364268833023a053229ac2ab080e2fdc02588af0016) (ReplayFast.packedGroup 6 0x419b85968003088c0b480010012034c09b81a309c20bf45d2413789c20e140dc80e305d226a42cb4129830e018c0f781370251090e11186c901a600240008169048607e41c281a304be0cdc3fb86a9156e285212fc1a304ca097c35482f71429097e135832304bd09ae19b888e84cb0c8c42c825f81de0afc0c38081084e01e44ac424382d2088c069800906b2000426c81f9070a068c15385df109e154a111c0090446218c1788246846712e4195422381a60024103c35f0b71080e191826283f30c8c136836283eb005c43a41d9800e03c445d40d38012034c0b741d586ce301a0b7c3671aad040e166816f1591034e004800102d2034c0ec81028377218c0d9c4050385040e0d183850206218c0dd857918a60c644254103802e0e1408182c1037621fa081c01718a60c6416088670af221fa069c16901a6002400081030c6e178c35f85b510a610444fd81b70c86095c0b281f8820700240b480d30002068c06181f504061ee4427820710b2040c0ea8009063a048c07880870d2a09ec00b831d06be061c19f80630b76088c1d38467130d040e004831d02461a541af819501a606b41aa849710761da40ea8103072e1b8c0c381b31421081e26d82ea840705a4000800901a6068c06181f514660b0418e835f002e09ec43a86950246080c2e885450dca2b841d88661085207540d9c0e901e2119c22f8517038215ec1aa81b30d21080e550816883ab002413d80170682061c19f80631176001c00881d503ca07ba0fac58b10a5062e5f4818b03f106e61a0826a826f03ec07240d382d2000410181a30d7e00240fa80d30376218a069c009002e05a4000820303461afc42481f506be221c2cb828b01a621642508137036e06e40c381c1802e16ea0dcc695063a00240348355087a2a1c13c8bc9035e1ebc083898a826f05a410181370345034e35f884f0f72178c2b684db13f606e40e08b4f0716034c067837f187221e2101c009005b01a400b802c83eb01a400b802d0346030c0ecc6bf10c61afc2bc81c3866e212a07fc30d0ba5030e1af8327018500b613d85b302110026004817f005a070c0b4402d82fe34dc000817f02d203fc00481bb1162068c0bf80ff00120c741b4802d05c208cc426837d029d00b60bf802d114205a43e285bd052100b60bf800902d200b40e1c6bf109906ee2f68311180100b60bf8d37034605fc42680690a7617ec23b802c82a30f1428883be8213279c1d340ff82fe2134650817f02d200244268d4302fe03fc08486950866213400480ef02d206fc18e863706d21b941598b1c821305a4004817f109a350c1708169001205fc42681bf058221a420384770bca01a4016c20b00120d3c1a6802c81ff05fc4588169001217b442684af037e285a072c1d70559031628b829b099500260bf8008806b0dec16c8b4f09ae1582004c0e5000200d44268ca1034621342228b01063a2bc4434840706a211dc0628cb905c21a5400440c586a2111418e83290dd613d402780c4806b34d401a82e100021fe4426810915e221a41a8811b068e220c14284c110d205a42b68637113a0e9420880ff0f820e7449e8b9906f216d40eb805102a207d41c1819b0a05042614887f8806b34d40008169113a1f1407287f9109a0b04434840706a210c465c81ff114201a42b6834711060a142b986730d66081c084834d038600d40dd81d913f6269c15485e1089a099412f41c38702070c4c241d98c4207641018bbd048509960b9852313e1097e3a280991292025a01ac4310ada0a1433986b30ae609940db82a5032633344bf874d10f216143bb803512de2ef412f8099069e025a132c285055203442b5410986520a8c55184c9069a048408981090a79081e26a852b134507fe1bd8a291552141407082a5108503960bf800102d234d4458884d01ca138418785fb0d9e1aa413a40e584ee26340d1884d0ff2099417088b103fe220c59b82850d5217ec29d82e10ff222743e286cf09ba081c20d8751058622842b6867318561d3c21c81bb01ca0aa2161c4a100d216cc20b8bcd0b520a760d287e083ff26340d181ff053a106402689f3090a112c118807905ad0a760ff80ef0ab509de45885df109a17ec1eb8275868e220a132c8b104ca263405e884c84cb0a9c42642338d2a1b9c15d8b1c82df0d44029411786521b9c374804f0f2903161d8835b069e0e8a004c6e5182a0ec41ad834f174500060b78367180e0004005831d02de0f7c0ac80170012127c2c184b10abe0fac2b183e303520b9c2dd842a801300040b78159002e03141938341067e0d74132835503521264561823301f200240f2811684cb05bc0b4800104ca21643dc834102b2005c173832f0b7a214a03dc0170b76156427f807a84cb0cfc1a083df02b2221c06283270b2e16e400581a304ca13141194265802e0b9c1608875084221ba062c3df01872dbc0c3400182de0d9c000407b92b2159417283f7010d00064e980c3000205bc0c3833707be0cb45b74001818601ec0b7818706821f1c1b3833707be0994212853f000215941c6839907620314278846509fa0a72132c0c300f605bc0c38367066e0f7c0b481a30bbe09945b782e904ea12646ab42758ac613243694265818a09546ab40c380f605bc0c383410f8e0d9c19b83df02d2030c1a581a3084a14fc2b2849d0762)))) (q (q (ReplayFast.packedGroup 6 0x46c09540db950601a415f800f000205a406d80f101a6336c23f40f180021a8c470816880ab011405a805502fe21342fd800102fe22840b48a510115015600080b5093e0154022863702d2036c35180f10202212c17e8a148203003c136833500c6258406985b5034903c602280b502d2015406d80010d46238206dc00f01ab0bc405bc3fd0b7102d60bf80b5016e213405a8ca1016f003c0c8886306e20ff425882bb16221baa05ac04501372a140004093822605ac03f850680ab003c191831e808b05fc02a8045151d015602a849f001e068c13880930b6601a40218bcd053a1cda049c055008a02d40bf8169011615b424f88a10236270411b800102d21f1444e849f0d460e7466f85a50c4a0f8404d837501260f0202acd53008b068c05a804509a200040be82e9093e1a8c36784c91646158a022c1a3008a078c01980d4808b02d40d180450fe6003c429884f0f72000426886a302d2301c071899510960ba419185910b1e106c27485d1016e216c1ce8bfb0a6e337c30c824100aa2b6205bc1ad0002124c21e869f1646121a022c0b50002068c2688169001e0b343fd87ff0582355c07189950fee0ba4142856d016e20146b1823f17f610e4615881f008902de0d68493087a1a7c243851b14fe000205ac1a302fe053418b800b0a310086001813b05c100365a18b188007068c00780b7049600d426c80010d4605a43ee8003019a00341d2837b15ae10bc2558c4f036e0ba42e88235045a024459786ef089e0b6428281fb016a0084124875d0ece1dec3f9885b038a1be4601819b0a3604d4189807f09d60b7c3d781111091003601a80b7000603340d18853001e092c2d987f309b2000435181690ada313c2e885d90bd6304c59786f91612293c30c86270cbe297c205800c800702dc01a84d900021a8c0d18169001e046400b80cd01b603c41bd8ad7189e16042ec85eb0f72213c42480910dde113c0f380210ce20404001819d055903c6066885281b7005c007800102d216cc03481a1008621240eb8a2310b6126c2b682610e950336007820e816f00d400087dd001e2634426800f017900d60d1800f006a23f41708371056900f625d8185090d00d600087dd006a003c0d1884d005a218a01ac1a3000205a43ee800f058200f451980351a6e0c8c09b82630562091a01ac16914660dec0d1800f0232150c01a85d1016e005c09b40b79162101c1588329178a141201ec2c1001e00043ee898d034601bc65082cd007901be037801703aa21ba037c001001e22c44508407088a0ac403485b30a420a040fb861903ae2f8c37a403582d2003c1848034807b003c4068049019900b638e85b8804f21640f08802801f000400786a302d2009c50a821d0721003e000817f005a00f4426886300de0ff442787b9001e216425880b710961abc0138957000102de18d816c801f0ff41d28027000218dc0b485e306f62d3c264815b09a6161c06583270cce044c007893680df009c00082dd02d100f601e8191058201bc00b803d058205a401381bf141a01bc0fa849f074a18dc2f1887f07fa0bfc25886950abe02dc12a863b18fa112205bcb8907ce1da2037c00102fe009c0b48a51080d00f60b48027000206fc0bf85e3082202dc18482d515da0bcc11e837905820b34208854314be2e340ba887117861d12016c03d02fe218c037884d07fa221c016884a80e715b46b1406f80e601bc0138001007a3034424407382fe0004511802702d2178c18482c10f720282037c17f109a00f60b486bf004d00b60138add0001009e000816901e2009c0168861001614bc431402d82d20004529802d004e0642016c1690002294c013817f029a0c5c0d1402781e200040b4852f01b6218442787b9000203c40b4817f10c621342b6802d0fe6355c0c683310b2e2bd40a9803d18062fdc039810d05f2000435781690c961ccc0138673047e10ec2288745026201ba01ec27b0e3a214c2d9803d036e0cec09c403d800205a44fd803d0ba217bc332865d081618640dc854c805b05a406d800102fe2134430856d109e1ee407880170606212417c828b005a214c039837719e606642df827283ab16cc0348108821b189408640db800205a452980f102d2000416681a301b632846ab82470662014c2cb869f0d5e273c40240db83aa005c0b481bf000207544c2836513f617bc01e817f05820b342a189d30542165c68f818f01b609ca0eac00102fe05a40df829108ee2fdc10588a10b6601a465c898505c20dd44bd40f1800205a4078886103aa17b4111817f109a090e4fb890b05d215f4425422383aa05a42f680f1077a088c3f98c0712163062111c0f103aa0ef40b485ed00021a8c0b480171092288c42d8c4f060e216424b8d070b51085624b854a83ab03c40bf884d10c2085443141b99612293a078c00102d2294c0784191859a159a078c16901e2068c0bf8ca1058204dc0df89fb0ba2091c193871d03220b344e483d100a503c60d1817f01e2005c160813790fe0c9c01440f1800205fc0b481bf1162002c15880f105c21a5421980ef0a1e22a44fd85d117ee1b9415b88a081e3000400582b102d215b40df89fb0ba2269c61d8375114216cc034815108160b04203843116e2358c264888306421baa004c3850371000600481d50001034e07480f10f5d0006121800902d2) (q (ReplayFast.packedGroup 6 0xb0400e40018046009c000800f000a0aac010884d00261b240168883080e2fdc17688af131a01ba009c0270002004c2308a411411008600280170045001601080050bf500b634a8027001e012400040058042008c013800102d2003c160826d010221fc34a802d034619545cb81d707362f240db84b7130a03a4220837516ca00145af4021909a0004013800f1092288c136804310c61a541b88021006901b624b806c806b00040d1861f0046009c511885b092e10f43dc8013001e05a405083a519e62e7c2da818b0b2e174401a80d28087008c021885a80db034c64987ae8087004c01384e10002125c007826d02d20c1c55985d105d20bf42cb803501a6108c4b08333012d00d610481c70459008e01a804300463282024c53908120292011c1690026009c0078001059a0204406833100a601b4024869f0046068a040c027000225d40094043959200d60018859109a003c00087f3006a0dc46078021034500d60138d57002600040b4886309c22acc17e83310b2d008638e81948027000c00982e1004e003c000808100420b2c01080930002004c23086a3006a0aac0138169001e27ec0db8ca1080e14845fb8aef1142010c457409380420b2c009846102d2177c01081df0ba20004351802707f6003c65082910a422fdc37a88a10c320a02040c32908661a540bf881b078e102201ac0130bf600861de8013802600844278017059a1fea010c013000222140098001004e21ac51188bd000622e401087fb01de0852010c013058e21aa009c0130002008460786c9004e003c01a81a30866120a010c013044a004c16680210002009c0b487b90662212c57a80550102026c18385eb0126009c35680008137000401383311096020402a8af5099a1374049c3050e8902060008625059d00860108849058e004a010c2cd0025007600188588027003c1918003004e000401080130d920074401805303b610cc34a80490d3e093c376880b100a11f4176822f192100761558003003a07d2009c021000205a400783230006009c04988030f622034131840100262adc02a8af5060a2172009c3230fee29cc04080128127005c010cd550042000c00e87aa804300846ab408184da0c8c225820d046201e419a402180420004013808114460b04077800f0646009c000885b057e125c21e81ad02562fa41dc867500790206007832306b2009c04980008043000c0108802803b1a54219800f064603bc08984bd003a100c31984730d0e123200ec0ef0d2a10cc25082b707ca04ba009c013010200740b54093812600a2010c027001e0004010809383f218dc200403b81e603ac3ea401d82823242009c419009a3242001c027088e000c01a8013181e0002009c01d0fe6007400084470fba213400b801d0f720074013801309b62cbc424803b004e00040b4801309b62cbc00e80cf001e28c456b80dd0ada187c59585a6803b05a400980270002136c06f8a55012233342d08873165e111c3ee80730c3a1bda009c0130002111c3ee801d1099004e00982ab000205a401384470fba003c2a1801d05a6101c0ff8cbb114203ec034809305da220a049c48100ff1354090401d8026009c0018001003a203402983310d3e01163fb802385da201200ec0170027000422387dd004621340008add00461fcc01187b9001e008c136884b066a018c03c80af081600040b4802707fe05ec42480131606333457587430e7a00ec1bd83af145e007402b403b8002009c5118169088e1f7405040138046000401388491446003c01d83290c6e032c022800700fe05ac207804f0026212c26f84ca80ff04fc4254045801e0ca4013884b10b609b40228333066a01fc0e688cb0266042c22983b7084d011635d82990f5d008e2fd800115ba000422387dd00e6003c01d8329008a024c0db82c110ce09b425a845315c2013c0a080230669024e0b4802700022bac6668b030006111c3ee800f15da28bc325874107020a1c3bd83150551011600084470fba01cc007803b06520a940228ac880e70b042a1404582d2009c46280e101a2032c00782ef05820dec4378867066a01e44b08af713b2059a01dc0030c6e009c0008401001e111c3ee81f91161000e00086a3088e009c0b487650005009e022803b05c2009c022814b0077000402287dd001e026c4268513000201143ee809b109a00ec0b4800f1162122c650853b012610c4039888281270ca435d829909aa024a04dc03b001e0c8c07880cd04c6134404d81a2819b03c401d800f0646355c0be820f10c2213c3dc80ed019a214a076c1690bbe003c27140cd801e01a45cd8a8309460f2c0c180ed0f5e033425940f18076003c19180db002e098c2b383fd0449036e05b89d2819b000466d81688077033401d804503010336066803b02d2003c06d81a309a2038c5a0859681b7139c07840cd819a00ec0078567059a301c43183711365033601d81690202036c06680f1034605f410282e90ad103c600081690bbe0c1a06dc03b001e03c400780db0075040601d800f09ce035206dc0170582036a078c0b710c5036e05b887e816b139c42680b3861e1b3a01dc0010166011417081690fba003c42685fb0522037c51488a100d200ec0c981b7031e0d0c44140b38002011405940558c4e0b3a022c04500aa02d406d83bd01b601a41d082cb0bf6) (ReplayFast.packedGroup 6 0x1160e380239aae0d9c004802302b201146ab82cd181901160058932806b00241fe827301b2009c0ed83a1096200d42c1402382de011405189fd0012008c02280651aae028c033880b0e3a00b41684067810a052c26d8aa280cb0114004832700ca019c4fe80a386c2216a033c32701b2009c0cf81d6808b355c004869f00a6303c6ab80090346028c022406580121c740df404598aa068a011c0230012008401281a300ca355c1988c0f008901961068021004605ac24a84f70a120dbc1dd402581b2009c38e802d024606942a280cc8013002428c8009004900ee0108a5a8013002401d81c7002e0006251802100d22a0c000826a80c3094c0f5402582de00ec0128311023a0772012c6a30d9e009401d84e702a90096032820b004a00241d0818300ce061a012c00903d2068c0ed803b0d46009426484fd01660182012c3a1003a07ec0dc868b08820092032c009074207a40ed803b087a0054032816b0992068c568806080cb0e841ef81a90f26061a012c02501e9018600e8a11009205a4010823d1a8a03a2004c06105e2018401d84e1004201a40e7831100ca002454881a28013005c004827b065a0d241d3406581ae073a030c519007601840328155027202e43f9413989c20b340428aa310b5019601d80651aad035e1888a0880cb05041888a0906cd018628c80611aae00ec0aa806501730c3c522851480cb1fcc06b811d06221452030cd570076125410e816b0046008403280f50272018409d805b07ea02e413d842c80cb007451c833b06ce1e341f8403b80760bc4032403b8076019400b81d10346073c2f384a306b207140e98849061a05740108069079606145e787c713ee0f8c1ef856283a7073c0e881a303a60cdc160838683a7073c0e881a3080a2ecc0e781d1034600840348333074e095c1c841d18946157420f84d108c62432032c5190076355c1b386a30a6600840f1899509a203ac19c403b8076005c01d806503a2274c00b84d9019e068c2f386d3060e0c340d941d1839e00ea032c1c5055607d425080ef025601941f641c5838e1eaa078c0210525033e067806904f6042201dc5190076071407881d1059a17dc3fb41d18076071407885f7109507166ab811d8042085461183ec81e30cc46ab403b80760552066c68101531a14346804917cd025600e84730d06007423988b70d161a1c21f8b3103a602540668be68077355c28c8141023a02a418682cd007607445ca86a30d520cdc3fb40a9823a0084011801d0fe602a40e88419009a28440248169038a172407881a316621ebc607829706a204320a0c11d004209b410a813b0282308c599837283a30474011801d03a211cc0688b3084070dd40c0417d8bce080a040c67d052e0824040407580ea0c640be427381b2009c05788f284d70f2c07c426587fa009c18d8ca91a7613cc098426187fa0364013848b064e1ba2089c043022501d6268827b044605f40e5807483bb073c6ab404f81b2009c193835701b2009c19381dd0dd2013c50840ff8bce03fa12fc1dd09e909461ac846a832f13643518c4f0d5a179c2ee88610ec21a8c048811906b209ec19a82cf013218640cb8cdc84931b142218a7c84830ba41918a09048d044e0898cfd046907de00e84330a1d03ce219832903ed004e04d80f3002500d60708d4e805700d40d140018056000211fc40d0001086610c8000847b14340004239921e0002118c9db000107f60fe8000802b00540004095812a00020f4c1e9000102360468000818f031c000403f807e0002117c4350001089617a800084471554000417782ee000210ec5f1000108561d98000841b116400041cf839e0002104c4910001081621b80008007000c1d440fd81fa00020e9c1d3000107fe254800083f70a24000413d827a00020fbc3c3000102b6056800082c3058400041e78472000203bc0770001006600c8000823b0474000405f80be00020f0c00306010776157800081b3036400041db84a200020ebc0031491075659d800083a311e400041cd800623aa012c0250001072e5ed80008393251c00041c7882a00020e2ca05000106fe3c88000837323a400041b1986200020d2cbb9000106866ac8000833b14b400040a7814e00020cdc6c30001066615e800080b7016c0004195891e00020c9c4e500010636644800083170b140004185908a00020c1cccb0001060650e800082f728040004175936e00020b6cc6b000105ae14f800082d3280c0004167839600020adcb470001054e6128000829b306c000414397c200020a0c9a5000104fe5ee800082772c6c000413996ce000209bc00313ad04d63cc800082632b94000412f80062c52089c1b1000104463098000821b2574000410182860002078ca0b000103b60ee800081d717cc00040e988f60002070c5f9000103762c9800081a7072400040d183a20002067c5ad0001033622d8000815f182c00040a5871e0002050c5950001026e1c980008127166400040818b3e0002037c59b000101262bb8000808709fc00040358b5e0002016c5ff0001009e349800080470e2400040218b62000200ec6970001004e00086970529003e4418405115d00162f3831113ed000e2bf800182fe000444e8003000a005c3fd400582fe0004166884e800705fc000886b0582213a000c0030046000417081f50002))) (q (q (ReplayFast.packedGroup 6 0x6c00b8025005308a400e822e8037218c35187f30dea146c1a98859010a115a009c4d103f10036014800d006a081c1af80d9004e004c1ac804500aa0464061888700ce104403987db0582219c1c58341030e0264031801b09b6037c2a7818908a9006e033886700361f1c1c584110fb60d6408c8073000206b40fa81d9009e21dc1ce87c100a62e62027c355092e10f46b08185009e1f3200dc01b037a063a02ac00d020600d2027c1af03dd0116006803506be004c0008853009e355c443884b023210443dc82070c6e0e2c3ed8341030e0cfc04c8063008a216c2dd84a50f822e641ce8447003e014e28e805703c21cec49381890db10116424835f110e212c145804f01b2009c1aa804510b2136c2a4851b06b60cac57183cf07b213e2022c7c71092076424b806d01a604a201ac013001a00d46ab811900020d640338073007a00bc4e980418582101419b8866807b2c2c20883ef061e138411385d5174e29b4439854f0cce06243a28bbd173900d6009800d10c6355c0d9802f09c216440e1402f84da0854191818700c601e40f7824d0455004e009801716c600340098385000200ac13d82e3076208a2014c00d06cd004e0b7800d8026003430f8d0d005e00d40148067006f187c2088b9f00820112014c359027a1324033861f0822222c02086410a9e149404e8028806b004c0068035005f187c68680010f72214c02a861f0002214c2088641027a1324445854f0a4a02743dc835900531dd411d8a92801b004c017800d002600a401ac0011aae014c08a402981b2009c43081d7025e1c7419380290fe600be00b803c805335c4205803e8027003400080130c3e3434014802f0fce015446e402f8d46179c6274029802618dc2008023006e07e2011c61f0a4d004e009800d0052005c011802f13a500a60068013002e111c012c001034600ac13d8215032a010c0f88cfd0435008e427886309b22acc18385d1004a17dc188884b0056065a009c00d1aae008c31b8401002600a407f82468053355c01186370802016c0094023801a00a40118247005f13645604023801a111c00081a3005609ec10a8195004603b40f8802f017e01ac03e8394805300d46ab402590c6136455982e9088e008e00081a304f600a2006c023055600340fa8155001b008c00b800d0046009403b805397ee0d8434f82cd00a501de0008114804b1fcc607800110a603640d1802b025e1c74118827b004a19742a2823f0c321a7c20e40678002162a02fc01d0a010036011801700be00340aa405f8002008c00b86370c3e1004686821f002600dc02d81150c0210445cf825904ba01042f385e90bae297c277888a80b70904131403792ea0fba009c00110c6214c3f98411173e0a340be400d8002008c00b81ad034600ac13d8267036200d401b811517ee0b34406880512ea0c340068ab30faa13240094037803a08540ca80ed008608bc04d806b03d6325a01ac02b034609ec0d88001035a218c4298bf710b600343d7805b07d9008e0118d57006e00d436d403d8002068c015871d005a08c413d866507d202aa01ac001006a187c01e805f058221bc43587bd0822087c044405f806a18dc00081f705822d7a01ec0d9040a03cc1b8824f04da085402f8143045a020c1268076806b036400081a300561c740168034806f000442c8853018200dc033803c81132e7c32087db0bd2175c12e8a5f0e8a06245c640678f72213c02ac61f08222e7c022c6410fb617a412e8824807b10f424b817b03ee036400081ad040a0dc409e824f04da085401e805f0222020c2348960806f0364000812f034600ac38e803584f6048c055803e8047008c3d54029842a068c0158112804700a4011897513a500a601180290c6e10040fc8d03139900a66ab80230506007400081ad06b200d42c582c110d61ef4014825110ce2fac1748ab30992133426e817900aa2ebc287864b0e8a21dc3c0841300070e740014035805603bc00e8089087a125c287846d08e200f4092808d02a6041c06987e0804700044318853004618dc30f841115ba2e7c20086411096179c12b80bf06c5008e35180c110c2073413d8d570396008c2708a09060e0ba418885d1042a07fc11a80ed00c6020a011c497023210f400088530f72213c00e835901de143c23684710256042c264841914220dd40288237012216dc1d78abb013d002601b80f88003008c00b8045006a008c004800104c101961328c0a808b008c00b8023008a002403380c306be00844438065038a037c1608867031e06dc13c8bce80cb0024033835f110e01a40108065018618dc06c802710b2212442584db0146024c37280b301420dac4d883e902a102ce3408355029a1cc442d40a3851605c40b980e501e102861ec823281271ee442785d1026212b44b782570211019e03381cf00ca187c00480270042071404982c1061632e406f85471312072424d83750b4a0e6c01d409380d2008430f800901b2009c060849b19e6212c18d8887014225a436f836b014e0f6425f814509be08e410980928143002418d806900420364013818b0dda23b412489e50f8e102c5e780a102a1019e0048327039e019430f80d9004e0e94010806913d20e9c12b81c51a1a087c31f86410ba2175c2f4840b0dda1d0c0a884c90f060dd4282844f073e2e0a032c0cf16c5) (ReplayFast.packedGroup 6 0x403f8024802b000401380d9005a1b9c19084f500920ec428f865d04d20842003c001002e009c0ef817f109a0ac40048011000e14e406c8027022e00b4005802b032a08541388199045e26c432e826f002a0f240418216802f05fc0018001004a22c442685fd001202c400381df0056006c00c8013020a022c23b820b00b2228400b801d03da0d341a787b3012e088c0318425154e048404380e6803b00040068029073a0aac458889d19be14a454c87551119006e0068001004a22c442680090022077c0098105002e12bc4618347069a220c1a786a9012e02d4031807e802f003413880bc8013000c00081df0036005c01380d9005a05fc42681e705621b9c0b180f9001200e4015806e802f05fc00b401980020b6a00bc001001a000c0128013003a22c442685fd0036077c0158017003212bc26a87c909ce002401c81cb156601bc3d981ed0cae154200ec001001a22c4426801b0196077c0098017095e145200dc17f0002004c0ef8001004a00ac00c87c900ba072c4a487b2802f00940158271032a0064099836c8027000448f400d80060004170400382fe0094000800d004600940008003093e12c415c818d0f92034c0d0801d025a09140b681b513822a3a006c0250002008c00080250006127c458891f13820034542834c801b00040128003093e247c4e0884d003a011c45881df0056006413481cb0f92254455e834c800705fc0128001001a000c00e8447113a213401788b10822036400b80370a760b0448f839d17321f04009811b06a2147430d8375003e078406980d10c660f745988bd701521a4200bc001042a2bc4009c025000200bc20880031162111c434840702360e745cc87c10a3a186c1ba801f03c218cc0c082c8801b05fc00080250026077c001884d005e22c40f382b1038e00ac00d8137001a1424087808b0c3226ea009c00103be05fc0008003109a22c41588013002d000e001817f004a0004011c84d0582046c4344003804a008c00e803300620c346a38a910baa089c5d384c90a1e05fc0008447113a00bc454872b0efe000a019c02302fe00ca001c411000500ce00080250d921f14426802f038e00f4000802f08220854426889d0d92111c01985d5044e2e9c395853b0efe000a019c00105d22cdc01988a9180a1f0419e8375012a1064026819d13e601240804033804a000400e843d092e35dc238817b08da10640cd89f302920312011c001004a077c0118031058205fc4348019106500c600083bc805f000401281c71141008e0bf8001005e068c426802b000200940e388a1006222a41ce82c110d200641a3888314c60f5c26485d1004607541ba8105194a0eaa018c001004a11dc147402f8002068c36483fb02fe000401286a3003a21340e3801311420c345598a6d0992143c5fb88a880530464012c17f000234da011c001003a056c0d5806e8037000445780d9160200b409a8545151e30541a8823f07620d340c08347018e069c10840178002010c06c800d026a15141a88c15047e012410c80810219005631b802b0086065413881990cba0f9c0f58061011e07cc1da8428802718dc015801d008606640ca821504e2064c052822f0cba10a404781ea801b0004547400587b2142a000c015002e003400280150036004c31b83df0002059419b8341030e0cfc3e3810913a6036c061802701b209cc01181c100f61b94070815f15c603741ed855706b607bc34181e5098e00440a3402384e603640d6807103520d5424c810b0ac60cac6b08009064a060200dc00d002a001400d8013008200040d6820f030e0b0401281f4802700ac00981a28037006c36481bb10920f7c017826d042a038c011884a804b01c412a4023851604a45a0849f10b1006e430802b002500566ab800506cd004e13d83df030e109401f866300661502002c00d000a006c00980150046005c000804b1275008e431826510961abc22e4013801a001400d80150026340c351845c802b068c00582f1034600ac02282ce802700540d1824b0086134401581990026005c10a8133044610940f880830435006e00280290036000402587a2803700040ab4005801a006c0118005002a340c00b89d305820ff44438add10cd005654280d4800b006c1b080230036003400a8025000a0642012c2611a06091a00ac015001a02dc00d8025048e1a8c18786cf09ce0802012c015001a02dc011801b048e003400081ad061e1a8c21e8493003a187c37a86cf0a361324244825b154a02ec07a4015801a006c19180b7000209b400a824704da0d6405e8200802b06b400e8493087a168c00a8aa500be059c6a7853106a60f4c33f80308047006c00680230052068c015827b062e13440124029834600340158d5709a2265419c80eb01ed0096351830d13ee174432e86190ded008e00681a309a2002c00d83590086092c0118025120e02f40158215002e23d4014865c804b068c26884990496010c00081ad0056065407e8215002e19740e58d61004a07c4114836d003a10f42e681ae804700340d1807709a206540cc837508160ebc02880ec8037003442d801b001a0194011401b834600ac00d800b10c600d403a884b19e6011630c8534806b1344005886314d6212449582430ba203da00dc1a304f6002c0158001035a010c0ca80fd042a25cc1ba86190026)) (q (ReplayFast.packedGroup 4 0x9c00580030a76247c00280df001e088400d8224801f0004012800d08ee082c02588a1094627fc01d40058002036401386370916003c450804b04420d4413986e5000a03844f9400f804a00040108069150605d426a40038006003401280010012213400386370a76247c23b8cb90416003c1a88011114212941ce841115320eb407d8051134613540934011804a008403481750022029c09f80ad015e10b2008c001004a135455c87c8801f000431b840905da352c000825f02c1002e000800d00120364013884d000e081400581fd01be14ec48f800f1142012c110858d0dc9003e0bb80248017000400682150012081406c8027109a14ec65c83290dda132427a82030a090026000884d000e18dc45880090016247c1a3800e8017340c003400980060094000800d000e22c42fe884d113a002400c800b0a76247c0bb88a1073a342c2ea80c880170004012800d0012001c458884d0a76247c025811e8013000445880090002003442684d914c6130a004c00d004a000400388b117b20a42003c001000e005c01380d903be00b40bf884d05621b9c0f38009002200ac009800b002a006e1a3814e801700940008013011600240828007002e009c06c81df005a002c0bf884d05621b9c0088bf7114201a413e801b029e0d0c1a280968037) (ReplayFast.packedGroup 0 0x17f001a000442680070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h51 h52 h58 h59 h60 h64 h80 h84 h90 h95
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3950,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1032,(R u37 (R u7 Z1974 7) 37),Z2791⟩,⟨⟨Z293,Z4049,Z293,Z293⟩,Z1235,Z2207,(R u121 Z2936 121)⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,Z1512,Z2368,(R u95 Z3247 95)⟩,⟨(R u71 Z746 71),Z1732,Z2548,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1104,Z2055,(R u51 Z2813 51)⟩,⟨⟨(R u7 Z344 7),Z4067,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1290 28),Z2264,Z3105⟩,⟨(R (R Z593 u80 80) u92 92),Z1536,Z2388,Z3310⟩,⟨(R u1 Z823 1),(R Z1814 u115 115),Z2593,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),Z4089,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2313 101),(R u121 Z3144 121)⟩,⟨Z635,(R u95 Z1589 95),Z2432,Z3359⟩,⟨Z883,Z1868,(R u37 Z2719 37),Z3907⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4030 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1209 84),Z2152,Z2909⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,(R u95 Z1475 95),Z2345,Z3203⟩,⟨Z696,(R u95 Z1641 95),(R Z2483 u80 80),Z3475⟩,⟨(R u84 Z945 84),(R u37 Z1910 37),Z2765,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,(R u101 (R u71 Z2000 71) 101),Z2795⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4053,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1245 57),Z2218,(R u121 Z2941 121)⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,Z1516,Z2372,(R u95 Z3256 95)⟩,⟨Z762,Z1752,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1122,Z2059,Z2830⟩,⟨⟨(R u71 Z366 71),Z4071,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1313 u58 58) u154 154),(R Z2274 u124 124),(R u57 Z3112 57)⟩,⟨(R (R Z597 u80 80) u92 92),Z1546,Z2401,(R Z3315 u124 124)⟩,⟨(R u65 Z845 65),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4017 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u95 (R u71 Z1163 71) 95),Z2124,Z2889⟩,⟨⟨Z436,Z4095,Z436,Z436⟩,(R u28 Z1406 28),Z2329,Z3158⟩,⟨(R Z647 u69 69),(R u95 Z1594 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3386⟩,⟨(R u84 Z894 84),(R u101 Z1889 101),(R u101 Z2734 101),Z3912⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4035,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1215 84),Z2161,(R u57 Z2924 57)⟩,⟨⟨Z470,Z4121,Z470,Z470⟩,Z1500,Z2349,Z3207⟩,⟨(R Z700 u80 80),(R u37 (R u1 Z1677 1) 37),(R Z2487 u80 80),Z3500⟩,⟨(R u84 Z1000 84),(R u101 Z1933 101),Z2769,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u69 69),Z2028,Z2799⟩,⟨⟨(R u71 Z327 71),Z4057,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1254 57),Z2222,(R u121 Z2945 121)⟩,⟨⟨Z535,Z4152,Z535,Z535⟩,Z1520,Z2376,Z3293⟩,⟨Z774,Z1756,Z2570,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1126,(R u57 Z2067 57),(R Z2855 u115 115)⟩,⟨⟨Z387,Z4077,Z387,Z387⟩,(R u95 Z1379 95),(R u37 Z2285 37),(R u57 Z3123 57)⟩,⟨Z605,(R u95 Z1580 95),Z2409,Z3322⟩,⟨(R u65 Z853 65),Z1852,(R u84 Z2689 84),Z3895⟩⟩,⟨⟨⟨Z141,(R Z4021 u90 90),Z141,Z141⟩,(R u95 (R u71 Z1172 71) 95),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2897⟩,⟨⟨Z450,Z4102,Z450,Z450⟩,(R u28 (R Z1415 u20 20) 28),Z2335,(R (R Z3183 u58 58) u190 190)⟩,⟨Z659,(R u95 Z1600 95),Z2462,Z3415⟩,⟨(R u84 Z906 84),(R u101 Z1895 101),Z2753,Z3916⟩⟩,⟨⟨⟨Z264,Z4039,Z264,Z264⟩,(R u84 Z1221 84),Z2167,(R u57 Z2928 57)⟩,⟨⟨Z481,Z4130,Z481,Z481⟩,Z1504,Z2356,Z3211⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R u57 Z2497 57),Z3519⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1937 101),Z2773,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3965,Z35,Z35⟩,Z1076,Z2051,Z2806⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R u121 Z1279 121),Z2256,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,Z1529,Z2381,Z3300⟩,⟨Z783,Z1763,Z2589,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4005,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1132 7),(R u57 Z2080 57),Z2862⟩,⟨⟨(R u1 Z401 1),Z4085,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1387,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨Z626,(R u95 Z1584 95),Z2415,Z3328⟩,⟨Z871,Z1864,(R u37 Z2703 37),(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z178,(R Z4025 u90 90),Z178,Z178⟩,Z1186,Z2144,Z2902⟩,⟨⟨Z456,Z4108,Z456,Z456⟩,(R (R Z1470 u31 31) u157 157),Z2341,Z3188⟩,⟨(R Z677 u142 142),Z1606,Z2472,Z3430⟩,⟨(R u51 Z930 51),(R u101 Z1901 101),Z2758,Z3923⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R u84 Z1225 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨⟨(R Z491 u90 90),Z4134,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1508,Z2362,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u7 Z720 7),Z1724,(R u121 Z2523 121),Z3583⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1941 101),Z2784,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R u101 (R u71 Z1988 71) 101),Z2792⟩,⟨⟨(R Z295 u69 69),Z4050,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1239 57),Z2213,(R u121 Z2937 121)⟩,⟨⟨Z520,Z4141,Z520,Z520⟩,Z1513,Z2369,(R u95 Z3252 95)⟩,⟨(R u95 (R u71 Z748 71) 95),Z1734,Z2551,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1119,Z2056,Z2815⟩,⟨⟨(R u71 Z361 71),Z4068,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1300 28),Z2267,(R u57 Z3106 57)⟩,⟨(R Z594 u80 80),Z1540,Z2389,(R Z3311 u124 124)⟩,⟨(R u1 Z830 1),(R Z1817 u115 115),(R u51 Z2606 51),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4013,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1151 u31 31) u151 151),(R u121 Z2102 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1400 28),(R u101 Z2316 101),(R u121 Z3149 121)⟩,⟨Z637,(R u95 Z1590 95),Z2434,Z3382⟩,⟨Z884,Z1869,(R Z2722 u181 181),Z3908⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4032 u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1210,Z2154,Z2910⟩,⟨⟨Z461,Z4117,Z461,Z461⟩,(R u95 Z1487 95),Z2346,Z3204⟩,⟨Z697,(R (R Z1658 u80 80) u92 92),(R Z2484 u80 80),Z3488⟩,⟨(R u84 Z948 84),(R u37 Z1913 37),Z2766,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1056,Z2011,Z2796⟩,⟨⟨(R u71 Z319 71),Z4054,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1248 57),Z2219,(R u121 Z2942 121)⟩,⟨⟨Z526,Z4147,Z526,Z526⟩,Z1517,Z2373,(R u95 Z3257 95)⟩,⟨Z768,Z1753,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1123,Z2060,Z2834⟩,⟨⟨(R u71 Z367 71),Z4072,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1341,(R Z2275 u124 124),(R u57 Z3116 57)⟩,⟨(R (R Z598 u80 80) u92 92),(R Z1547 u90 90),Z2404,Z3318⟩,⟨(R u65 Z847 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4018 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2126,Z2890⟩,⟨⟨Z440,Z4096,Z440,Z440⟩,(R u60 (R u28 Z1407 28) 60),Z2330,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z649 u69 69),(R u95 Z1595 95),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3388⟩,⟨Z897,(R u101 Z1890 101),(R u101 Z2736 101),Z3913⟩⟩,⟨⟨⟨Z189,Z4036,Z189,Z189⟩,Z1217,Z2164,(R u57 Z2925 57)⟩,⟨⟨Z473,Z4124,Z473,Z473⟩,Z1501,Z2351,Z3208⟩,⟨(R Z701 u80 80),(R u37 (R u1 Z1678 1) 37),Z2488,Z3501⟩,⟨(R u84 Z1003 84),(R u101 Z1934 101),Z2770,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3962 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),Z2029,Z2800⟩,⟨⟨(R u71 Z328 71),Z4058,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1274 121),Z2250,(R u121 Z2977 121)⟩,⟨⟨Z540,Z4154,Z540,Z540⟩,Z1521,Z2377,Z3294⟩,⟨Z776,Z1758,Z2580,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1127,(R u57 Z2070 57),(R Z2857 u115 115)⟩,⟨⟨(R u1 Z389 1),Z4078,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u95 Z1384 95),(R u37 Z2290 37),(R u57 Z3124 57)⟩,⟨Z609,(R u95 Z1581 95),Z2411,Z3324⟩,⟨(R u65 Z854 65),Z1856,(R u84 Z2692 84),Z3896⟩⟩,⟨⟨⟨Z156,(R Z4022 u90 90),Z156,Z156⟩,(R u71 Z1174 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2898⟩,⟨⟨Z451,Z4105,Z451,Z451⟩,Z1447,Z2336,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z668,(R u95 Z1603 95),Z2463,Z3424⟩,⟨Z909,(R u101 Z1896 101),Z2754,Z3919⟩⟩,⟨⟨⟨Z267,Z4040,Z267,Z267⟩,Z1222,Z2168,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,Z1505,Z2358,Z3225⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1704 65) 101),(R u57 (R u51 Z2499 51) 57),Z3525⟩,⟨(R u84 Z1019 84),(R u101 Z1938 101),Z2780,(R Z3942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1083,Z2052,(R u51 Z2807 51)⟩,⟨⟨(R u7 Z341 7),Z4064,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1280 121),Z2258,(R u121 Z3037 121)⟩,⟨⟨Z574,Z4164,Z574,Z574⟩,Z1530,Z2382,Z3304⟩,⟨Z811,Z1765,Z2590,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1135 7),Z2086,Z2869⟩,⟨⟨(R u65 Z415 65),Z4086,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1391 u92 92),(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨Z628,(R u95 Z1585 95),Z2418,Z3351⟩,⟨Z873,Z1865,(R u37 Z2710 37),(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4026 u90 90),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1197,Z2145,Z2906⟩,⟨⟨Z457,Z4110,Z457,Z457⟩,(R (R Z1471 u31 31) u157 157),Z2342,Z3192⟩,⟨(R Z678 u142 142),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2473,Z3445⟩,⟨(R u51 Z935 51),(R u101 (R Z1904 u69 69) 101),Z2760,Z3924⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,(R u84 Z1226 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨Z493,Z4136,Z493,Z493⟩,Z1509,Z2365,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1726,(R u121 Z2532 121),Z3604⟩,⟨Z1023,(R u37 (R u7 Z1962 7) 37),Z2786,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z2793⟩,⟨⟨(R Z296 u69 69),Z4051,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),Z2214,(R u121 Z2939 121)⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,Z1514,Z2370,(R u95 Z3253 95)⟩,⟨(R u71 Z749 71),Z1737,Z2560,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1120,Z2057,(R u51 Z2817 51)⟩,⟨⟨(R u71 Z363 71),Z4069,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1302 28),(R Z2270 u124 124),(R u57 Z3110 57)⟩,⟨(R (R Z595 u80 80) u92 92),Z1541,Z2392,(R Z3312 u124 124)⟩,⟨(R u65 Z840 65),Z1818,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R u121 Z2106 121),Z2886⟩,⟨⟨(R u65 Z427 65),Z4091,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u60 (R u28 Z1401 28) 60),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨Z644,(R u95 Z1591 95),Z2435,Z3384⟩,⟨(R Z885 u20 20),Z1870,(R u101 Z2729 101),Z3909⟩⟩,⟨⟨⟨Z185,(R Z4033 u90 90),Z185,Z185⟩,Z1212,Z2155,Z2911⟩,⟨⟨Z462,Z4118,Z462,Z462⟩,(R u95 Z1489 95),Z2347,Z3205⟩,⟨Z698,(R u37 (R u1 Z1666 1) 37),(R Z2485 u80 80),Z3495⟩,⟨(R Z969 u115 115),(R Z1931 u166 166),Z2767,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,Z2022,Z2797⟩,⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1251 57),Z2220,(R u121 Z2943 121)⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,Z1518,Z2374,Z3258⟩,⟨Z771,Z1754,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1124,Z2061,Z2836⟩,⟨⟨(R u71 Z370 71),Z4073,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2276,(R u57 Z3117 57)⟩,⟨Z599,(R Z1551 u90 90),Z2406,Z3319⟩,⟨(R u65 Z849 65),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2685,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4019 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2135,Z2891⟩,⟨⟨Z446,Z4100,Z446,Z446⟩,(R u60 (R u28 Z1410 28) 60),Z2332,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z651 u69 69),(R u95 Z1597 95),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3390⟩,⟨(R u84 Z902 84),(R u101 Z1891 101),(R u101 Z2740 101),Z3914⟩⟩,⟨⟨⟨Z247,Z4037,Z247,Z247⟩,(R u84 Z1219 84),Z2165,(R u57 Z2926 57)⟩,⟨⟨Z477,Z4125,Z477,Z477⟩,Z1502,Z2353,Z3209⟩,⟨(R Z702 u80 80),(R u101 (R u65 Z1692 65) 101),(R u57 (R u51 Z2490 51) 57),Z3505⟩,⟨(R u84 Z1009 84),(R u101 Z1935 101),Z2771,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3963,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1073 u69 69),Z2031,Z2802⟩,⟨⟨(R u71 Z330 71),Z4059,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1276 121),Z2251,(R u121 Z2978 121)⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1524,Z2378,Z3298⟩,⟨Z778,Z1760,Z2586,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u57 Z2074 57),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z396 1),Z4079,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u95 Z1385 95),(R u37 Z2291 37),(R u121 Z3132 121)⟩,⟨(R Z621 u5 5),(R u95 Z1582 95),Z2412,Z3325⟩,⟨Z859,Z1857,(R (R Z2694 u115 115) u124 124),Z3898⟩⟩,⟨⟨⟨Z159,(R Z4023 u90 90),Z159,Z159⟩,(R u95 (R u71 Z1175 71) 95),(R (R Z2142 u58 58) u170 170),Z2899⟩,⟨⟨Z452,Z4106,Z452,Z452⟩,(R (R Z1468 u31 31) u157 157),Z2339,Z3186⟩,⟨(R Z673 u142 142),(R u95 Z1604 95),Z2464,Z3425⟩,⟨(R Z915 u90 90),(R u101 Z1898 101),Z2755,Z3920⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,Z1223,Z2169,(R u121 Z2930 121)⟩,⟨⟨(R Z487 u90 90),Z4132,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1506,Z2359,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1712,(R u57 (R u51 Z2503 51) 57),Z3545⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z1939 101),Z2781,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1087,Z2053,Z2808⟩,⟨⟨(R u7 Z342 7),Z4065,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1282 u90 90),Z2260,(R u121 Z3038 121)⟩,⟨⟨Z576,Z4167,Z576,Z576⟩,Z1534,Z2383,Z3305⟩,⟨(R u1 Z814 1),(R u51 Z1773 51),Z2591,Z3752⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,(R u7 Z1139 7),(R u121 Z2093 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),Z4087,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 Z1395 28),(R u101 Z2310 101),(R u121 Z3142 121)⟩,⟨Z629,(R u95 Z1586 95),Z2424,Z3352⟩,⟨Z881,Z1866,(R u37 Z2712 37),Z3905⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4027 u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1198,Z2148,Z2907⟩,⟨⟨Z458,Z4112,Z458,Z458⟩,(R Z1472 u157 157),Z2343,Z3193⟩,⟨Z687,(R u95 Z1634 95),Z2475,Z3449⟩,⟨(R Z938 u20 20),Z1905,Z2762,Z3925⟩⟩,⟨⟨⟨Z289,Z4046,Z289,Z289⟩,(R u84 Z1227 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,Z1510,Z2366,(R (R (R Z3237 u31 31) u59 59) u191 191)⟩,⟨(R u71 Z742 71),Z1728,(R Z2537 u115 115),Z3613⟩,⟨Z1025,(R u37 (R u7 Z1971 7) 37),Z2788,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),Z2794⟩,⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1244 57),Z2217,(R u121 Z2940 121)⟩,⟨⟨Z523,Z4145,Z523,Z523⟩,Z1515,Z2371,(R u95 Z3255 95)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1749,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3974,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1121,Z2058,(R u51 Z2824 51)⟩,⟨⟨(R u71 Z364 71),Z4070,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1305,(R Z2273 u124 124),(R u57 Z3111 57)⟩,⟨(R Z596 u92 92),Z1542,Z2394,(R Z3313 u124 124)⟩,⟨(R u65 Z843 65),Z1819,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4016,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),Z2117,Z2888⟩,⟨⟨(R u65 Z428 65),Z4092,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u60 (R u28 Z1404 28) 60),Z2325,Z3155⟩,⟨(R Z646 u69 69),(R u95 Z1592 95),Z2444,Z3385⟩,⟨(R u84 Z891 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101),Z3910⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4034,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1213 84),Z2156,(R u57 Z2923 57)⟩,⟨⟨Z467,Z4119,Z467,Z467⟩,Z1498,Z2348,Z3206⟩,⟨(R Z699 u80 80),(R u37 (R u1 Z1672 1) 37),(R Z2486 u80 80),Z3496⟩,⟨(R u84 Z997 84),(R u101 Z1932 101),Z2768,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1062,Z2025,Z2798⟩,⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2221,(R u121 Z2944 121)⟩,⟨⟨Z531,Z4151,Z531,Z531⟩,Z1519,Z2375,Z3292⟩,⟨Z773,Z1755,Z2568,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3999 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1125,Z2064,Z2841⟩,⟨⟨(R Z386 u80 80),Z4075,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u95 Z1378 95),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨Z602,(R Z1552 u90 90),Z2408,Z3321⟩,⟨(R u65 Z851 65),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u84 Z2686 84),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4020 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u95 (R u71 Z1169 71) 95),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2896⟩,⟨⟨Z447,Z4101,Z447,Z447⟩,(R u60 (R u28 Z1413 28) 60),Z2333,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z652,(R u95 Z1598 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3413⟩,⟨(R u84 Z903 84),(R u101 Z1892 101),Z2748,Z3915⟩⟩,⟨⟨⟨Z261,Z4038,Z261,Z261⟩,(R u84 Z1220 84),Z2166,(R u57 Z2927 57)⟩,⟨⟨Z479,Z4129,Z479,Z479⟩,Z1503,Z2354,Z3210⟩,⟨(R Z704 u80 80),(R u101 (R u65 Z1698 65) 101),(R u57 Z2493 57),Z3506⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1936 101),Z2772,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),Z2033,Z2804⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4061,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1277 121),Z2253,(R u121 Z2980 121)⟩,⟨⟨Z545,Z4157,Z545,Z545⟩,Z1528,Z2380,Z3299⟩,⟨Z779,Z1761,Z2588,Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u57 Z2076 57),Z2859⟩,⟨⟨(R u1 Z398 1),Z4080,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u95 Z1386 95),(R Z2299 u173 173),(R u121 Z3136 121)⟩,⟨(R Z625 u5 5),(R u95 Z1583 95),Z2414,Z3327⟩,⟨Z864,Z1861,Z2700,Z3902⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4024 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2901⟩,⟨⟨Z453,Z4107,Z453,Z453⟩,(R (R Z1469 u31 31) u157 157),Z2340,Z3187⟩,⟨(R Z675 u142 142),(R u95 Z1605 95),Z2466,Z3427⟩,⟨Z917,(R u101 Z1899 101),Z2757,Z3922⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,Z1224,Z2170,(R u121 Z2931 121)⟩,⟨⟨(R Z490 u90 90),Z4133,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1507,Z2361,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1723,(R u121 Z2519 121),Z3551⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1940 101),Z2783,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3970,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1091,Z2054,(R u51 Z2811 51)⟩,⟨⟨(R u7 Z343 7),Z4066,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1289 28),Z2262,(R u121 Z3041 121)⟩,⟨Z587,Z1535,Z2385,Z3306⟩,⟨(R u1 Z817 1),Z1787,Z2592,Z3754⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,(R u7 Z1145 7),(R u121 Z2096 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z421 65),Z4088,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u28 Z1397 28),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨Z631,(R u95 Z1588 95),Z2430,Z3353⟩,⟨Z882,Z1867,(R u37 Z2716 37),Z3906⟩⟩,⟨⟨⟨Z182,(R Z4028 u90 90),Z182,Z182⟩,(R Z1203 u20 20),Z2150,Z2908⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R (R Z1473 u31 31) u157 157),Z2344,Z3198⟩,⟨Z695,(R u95 Z1636 95),Z2478,Z3469⟩,⟨(R u84 Z944 84),(R u37 Z1906 37),Z2764,Z3926⟩⟩,⟨⟨⟨Z290,Z4048,Z290,Z290⟩,Z1228,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨Z514,Z4139,Z514,Z514⟩,Z1511,Z2367,(R u95 Z3246 95)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1729,Z2541,Z3632⟩,⟨Z1028,(R u37 (R u7 Z1973 7) 37),Z2790,Z3948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
