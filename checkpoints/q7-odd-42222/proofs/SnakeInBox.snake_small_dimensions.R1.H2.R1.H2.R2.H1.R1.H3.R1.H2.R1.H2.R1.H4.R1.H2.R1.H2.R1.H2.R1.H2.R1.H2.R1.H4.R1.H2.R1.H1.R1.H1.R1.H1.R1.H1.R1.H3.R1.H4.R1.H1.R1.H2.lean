import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (lf 486415151055323172) (lf 50583239802900) (lf 136905708208312)) (node (lf 1812127763) (lf 3557179412) (lf 53332555816989) (lf 3350935)) (node (lf 120409073885339) (lf 8523358239) (lf 6913024035) (lf 3244383)) (node (lf 2885984291) (lf 1679555) (lf 139104127639781) (lf 125355600674856))) (node (node (lf 1368199) (lf 16040452263) (lf 47834259308566) (lf 17114816731)) (node (lf 46732801155093) (lf 101716973658265) (lf 123709890978005) (lf 3211543)) (node (lf 8117414155484147122316) (lf 869298094524989600) (lf 15839568068) (lf 10470088732)) (node (lf 29139809902597) (lf 14027432133) (lf 62129856929839) (lf 109963242962996))) (node (node (lf 110512261243017) (lf 62125695639569) (lf 119311441666201) (lf 69827176546398)) (node (lf 2080579607) (lf 1126003273486385306) (lf 1826911) (lf 3178801)) (node (lf 53328528793629) (lf 125908377247941) (lf 1925227) (lf 16644104312)) (node (lf 6912532515) (lf 1827023) (lf 62129856716849) (lf 13087801408))) (node (node (lf 1433735) (lf 8855301943827497287824) (lf 6376104027) (lf 16712081601)) (node (lf 17593863929864) (lf 106115557073053) (lf 1843297) (lf 3195211)) (node (lf 87046201075363972919820304) (lf 44535120437257) (lf 62129722712109) (lf 102265050841116)) (node (lf 96768366002312) (lf 1728595) (lf 2056439) (lf 16107724912)))) (node (node (node (node (lf 1589382) (lf 138553766936676) (lf 1589382) (lf 1589382)) (lf 130303739125901) (lf 121510599237781) (lf 8389615707)) (node (lf 1220629) (lf 846777897163571348) (lf 53332555767885) (lf 3178765)) (node (lf 18143888236565) (lf 8523309103) (lf 59930162520101) (lf 3228003)) (node (lf 6644097059) (lf 1925315) (lf 132507057823949) (lf 102266124582956))) (node (node (lf 22541666164741) (lf 62125695688749) (lf 8191327264458147414166) (lf 2072701)) (node (lf 46732801122309) (lf 136902151184553) (lf 139103053766813) (lf 3244315)) (node (lf 270367) (lf 1613893) (lf 61029808136231) (lf 12483354682)) (node (lf 55528894341157) (lf 14832738501) (lf 69826438324327) (lf 138550545711156))) (node (node (lf 42334217805837) (lf 91882494582086001678942224) (lf 123709622493337) (lf 17114833121)) (node (lf 10256777031044749778962) (lf 106115557187757) (lf 69825498701911) (lf 3244351)) (node (lf 18143888220177) (lf 1630279) (lf 7315742763) (lf 92369177608216)) (node (lf 95668787273862) (lf 62128917192781) (lf 508967238280806448) (lf 125357211287616))) (node (node (lf 5435957261) (lf 3557187619) (lf 8255168603) (lf 1144052859925168320)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 53332622934096) (lf 3342667)) (node (lf 88521223381137) (lf 43985364615176) (lf 68727060930661) (lf 116558702215196)) (node (lf 1400875) (lf 6107619411) (lf 2056371) (lf 131954818023496)))) (node (node (node (lf 4630585349) (lf 1062952877965025420) (lf 990909030104334484) (lf 8255266875)) (node (lf 29139004465171) (lf 417831) (lf 53332555702301) (lf 3244303)) (node (lf 414348759850500108) (lf 11732696719620588290078) (lf 59380406698020) (lf 3285391)) (node (lf 29139809902627) (lf 5436448837) (lf 139104127590605) (lf 117659287601196))) (node (node (lf 40133852274697) (lf 35737416605737) (lf 9076798001593970114710) (lf 8389607516)) (node (lf 99516339658901) (lf 1116998273120764056) (lf 123709890863261) (lf 3277089)) (node (lf 778271) (lf 55530236715013) (lf 60480052314150) (lf 1105999)) (node (lf 88255274378863047984037892) (lf 14832738445) (lf 140203907735787) (lf 12482895930))) (node (node (lf 112711552966797) (lf 132504104607919) (lf 123709622395033) (lf 17114800321)) (node (lf 1253401) (lf 103916399665309) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 53328528777233) (lf 1468229559387799623) (lf 7181459499) (lf 13087473688)) (node (lf 26940786663433) (lf 62127843385361) (lf 1085498367919390896) (lf 13423370312))) (node (node (lf 3288604689) (lf 417811) (lf 14832853203) (lf 3187075)) (node (lf 7969822190145161576584) (lf 532539) (lf 15101321377) (lf 3342673)) (node (lf 123705863938193) (lf 936859236700815496) (lf 68727060930605) (lf 138548935098396)) (node (lf 129205167038635) (lf 14430150867) (lf 16712130791) (lf 15033172047)))) (node (node (node (lf 4630683653) (lf 385063) (lf 47834326425623) (lf 16980599019)) (node (lf 29139004497941) (lf 3355754518) (lf 68725718556701) (lf 3178773)) (node (lf 121506572230797) (lf 106115557171361) (lf 1933541) (lf 3187075)) (node (lf 55528894275619) (lf 7315497029) (lf 9298226494919463764140) (lf 139649520484396))) (node (node (lf 9740205143287027277828) (lf 62126769446957) (lf 119311441764505) (lf 1139548160517701820)) (node (lf 116558702772373) (lf 549471593488007194) (lf 139103053652125) (lf 3227943)) (node (lf 14966579351) (lf 11953940561512800755716) (lf 130857387475110) (lf 15033491552)) (node (lf 56627600613411) (lf 778319) (lf 9372026984762365821102) (lf 123157785346106))) (node (node (lf 1216014783430770704) (lf 106114751733905) (lf 9150593986187843240088) (lf 16980582593)) (node (lf 18143619751945) (lf 139100906021021) (lf 140202833862871) (lf 3211591)) (node (lf 53330676293657) (lf 1646665) (lf 16040943787) (lf 139648178307096)) (node (lf 26391030841352) (lf 132506252353737) (lf 811091) (lf 14362894422))) (node (node (lf 11879456905) (lf 12483723443) (lf 9224371956933029675162) (lf 3260675)) (node (lf 10404368998033204142098) (lf 532527) (lf 6913040483) (lf 3195229)) (node (lf 8264866511433774596240) (lf 745549) (lf 59930162339885) (lf 13087604776)) (node (lf 26941055131685) (lf 1744981) (lf 16577781975) (lf 138552693194836))))) (node (node (node (node (node (lf 286725) (lf 131956428636256) (lf 286725) (lf 286725)) (lf 486415151055323148) (lf 46734747664404) (lf 2056315)) (node (lf 5570224147) (lf 29140413874196) (lf 68725718605909) (lf 3178761)) (node (lf 119857371906203) (lf 483375) (lf 13060772241828668530722) (lf 3277151)) (node (lf 3422855203) (lf 1794253) (lf 130307900350637) (lf 131952670539816))) (node (node (lf 1630343) (lf 1450033) (lf 51682885550102) (lf 17114816699)) (node (lf 29139004465157) (lf 136901614280873) (lf 123709890977949) (lf 3227927)) (node (lf 8117414157133615890572) (lf 1614019) (lf 1892455) (lf 11275395112)) (node (lf 55528894308389) (lf 14832771277) (lf 69826572574823) (lf 117659824472116))) (node (node (lf 900803498022609030) (lf 62126769446929) (lf 136903762043033) (lf 1148555360443678942)) (node (lf 5838675991) (lf 9224218816401005428890) (lf 53332690034775) (lf 3309873)) (node (lf 35736342749209) (lf 954875284611965122) (lf 7449976939) (lf 16912539772)) (node (lf 6912598055) (lf 1958095) (lf 62129722499121) (lf 12885549120))) (node (node (lf 1433759) (lf 1466419) (lf 6241869907) (lf 16711950529)) (node (lf 84122774184073) (lf 139101174472877) (lf 53332690051153) (lf 3244363)) (node (lf 106113677910173) (lf 43985364631620) (lf 68726792478821) (lf 105563585773596)) (node (lf 101166412513416) (lf 5839167571) (lf 2023635) (lf 16644595832)))) (node (node (node (node (lf 872488965) (lf 139653278580836) (lf 872488965) (lf 872488965)) (lf 846773498580123788) (lf 990910679573217476) (lf 8389615675)) (node (lf 15944596496403) (lf 101167217918100) (lf 68725987057749) (lf 3195149)) (node (lf 51129505521685) (lf 8523309087) (lf 55531981545509) (lf 3309933)) (node (lf 3422904355) (lf 1925339) (lf 132507057823917) (lf 105564659515436))) (node (node (lf 40133852209157) (lf 35737416622121) (lf 9076798002144061571222) (lf 68727732019293)) (node (lf 83418980732527781374738436) (lf 136902151184537) (lf 123709890928845) (lf 3277083)) (node (lf 6375612447) (lf 46734412161093) (lf 60480052543558) (lf 12886007872)) (node (lf 55528357404677) (lf 15906480325) (lf 110620845065368920025317422) (lf 105565599039546))) (node (node (lf 9887797112474236461060) (lf 91882494649641645491191824) (lf 136903762026697) (lf 17114833089)) (node (lf 118208171548823) (lf 106115557187741) (lf 53332690001951) (lf 3277119)) (node (lf 35736342732825) (lf 56630687899719) (lf 7449960547) (lf 98966247473176)) (node (lf 126455515504774) (lf 53331750395921) (lf 62129789599792) (lf 131954281152576))) (node (node (lf 2214731785) (lf 3557187603) (lf 6376087579) (lf 1144050660901912768)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 53332622934048) (lf 3178833)) (node (lf 106113677893785) (lf 119310502125765) (lf 62129722662989) (lf 117658213859356)) (node (lf 58827831861283) (lf 5839151123) (lf 1728691) (lf 138551887888456)))) (node (node (node (lf 1409392645) (lf 3288719399) (lf 990910679573102740) (lf 8255135803)) (node (lf 46731190509587) (lf 417815) (lf 68725987057693) (lf 3260687)) (node (lf 414347110381682700) (lf 1581121) (lf 55531914428452) (lf 3309935)) (node (lf 55528088969251) (lf 6241787981) (lf 139104127590573) (lf 123156845821996))) (node (node (lf 40134926016521) (lf 26941055115281) (lf 123709622509781) (lf 68727664902236)) (node (lf 117108525703317) (lf 1116994424494424216) (lf 139103053717709) (lf 3178789)) (node (lf 10805829783) (lf 55531042086981) (lf 131407143297191) (lf 1695879)) (node (lf 1368103) (lf 15906480269) (lf 140203907735783) (lf 13893058618))) (node (node (lf 112160656195725) (lf 106114751766697) (lf 136904298930329) (lf 17114734817)) (node (lf 18143619768341) (lf 139100906021045) (lf 105785658228184424664121374) (lf 3195205)) (node (lf 53330676293661) (lf 127008023060679) (lf 4501501009324950700074) (lf 116558433779736)) (node (lf 26940786647049) (lf 62128917192721) (lf 1007715) (lf 1597519))) (node (node (lf 5436088337) (lf 3959840803) (lf 14832853147) (lf 3195139)) (node (lf 7969822190145161560200) (lf 4362559535) (lf 123709890961617) (lf 3227987)) (node (lf 123708011454621) (lf 972888033719779464) (lf 62129722466349) (lf 98967321215016)) (node (lf 128654538801323) (lf 14698586323) (lf 16712130775) (lf 16107044943)))) (node (node (node (lf 4630814725) (lf 7449468967) (lf 52232641372183) (lf 16980599003)) (node (lf 46731190542357) (lf 106115288703145) (lf 68725718491165) (lf 3195157)) (node (lf 121508719763613) (lf 12953559201) (lf 15839568068) (lf 3219847)) (node (lf 29140078370853) (lf 7315628109) (lf 1957999) (lf 102266661453876))) (node (node (lf 9740205152083120300036) (lf 62125695672337) (lf 123709622509769) (lf 2089087)) (node (lf 1237015) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3326247)) (node (lf 1318945) (lf 11953940565911115702276) (lf 135255433986214) (lf 15301927012)) (node (lf 3154452519) (lf 909391) (lf 1974385) (lf 125356808634426))) (node (node (lf 1187975) (lf 132504104607913) (lf 9150562459341049888920) (lf 16980517089)) (node (lf 17593863946260) (lf 106115557138605) (lf 140202699612375) (lf 3227975)) (node (lf 53330676293649) (lf 44535120453701) (lf 1941613) (lf 92369446043676)) (node (lf 26391030824968) (lf 132505178546321) (lf 811059) (lf 15033983072))) (node (node (lf 1543675923) (lf 1482805) (lf 1810525) (lf 3285391)) (node (lf 10404369013426501156891) (lf 532511) (lf 7181475939) (lf 3277149)) (node (lf 8265006124671624773776) (lf 876621) (lf 68726792233005) (lf 109962437656616)) (node (lf 26941055082509) (lf 46734814781461) (lf 1144050661371723990) (lf 123159664394326))))) (node (node (node (node (node (lf 286739) (lf 139653010145376) (lf 286739) (lf 286739)) (lf 486413501586505740) (lf 50583239688212) (lf 8523849851)) (node (lf 5570256915) (lf 3557064724) (lf 51133398294557) (lf 3211529)) (node (lf 119859250970779) (lf 483359) (lf 1876069) (lf 3318163)) (node (lf 6644080675) (lf 1925325) (lf 139104127639725) (lf 138549740404776))) (node (node (lf 1122313) (lf 26941189365801) (lf 122610110881991) (lf 16846250171)) (node (lf 46731190509573) (lf 136901614280857) (lf 139103053766869) (lf 3326231)) (node (lf 1302559) (lf 1630403) (lf 61029808365639) (lf 11543830572)) (node (lf 55528088969221) (lf 15906513101) (lf 62129856897071) (lf 123157382692916))) (node (node (lf 1155085) (lf 91880723694654925561987088) (lf 123709622493385) (lf 17114833145)) (node (lf 5838659603) (lf 1126002723126591642) (lf 69825498701915) (lf 3326257)) (node (lf 53328528793625) (lf 1026932878649893058) (lf 7315742819) (lf 17046757502)) (node (lf 10847144907794660253730) (lf 1712209) (lf 62129789829200) (lf 117660629778496))) (node (node (lf 927837191354318982) (lf 434227) (lf 8255152219) (lf 16175079617)) (node (lf 119309428007061) (lf 139101174472861) (lf 53332690051105) (lf 3260747)) (node (lf 123705863954589) (lf 40136872591368) (lf 59930565189677) (lf 13087506460)) (node (lf 828759099802173576) (lf 6107603027) (lf 2023603) (lf 16913031292)))) (node (node (node (node (lf 1409359877) (lf 138554572243056) (lf 1409359877) (lf 1409359877)) (lf 1062946280693907596) (lf 990910679573217428) (lf 8523833451)) (node (lf 29138736029715) (lf 103366241173652) (lf 53332555767837) (lf 3162383)) (node (lf 144131132739452940) (lf 1040431) (lf 59930162274341) (lf 3211631)) (node (lf 3615787041520735256611) (lf 1053962173398220994) (lf 139104396091597) (lf 13087637548))) (node (node (lf 40134925950981) (lf 62125695688745) (lf 9076770979996205891734) (lf 68727664902236)) (node (lf 83418980840614172431630340) (lf 136901614182553) (lf 139103322218709) (lf 3326235)) (node (lf 253975) (lf 55530505183301) (lf 60480052543526) (lf 1597575)) (node (lf 55528894275589) (lf 13758931085) (lf 110621361578709332567638062) (lf 13087752250))) (node (node (lf 9887797121270329483268) (lf 106114751783081) (lf 119311307448473) (lf 17114800369)) (node (lf 86871620378758) (lf 139101174472891) (lf 69825498701855) (lf 3326271)) (node (lf 53328528777241) (lf 1468220762757857351) (lf 8255299691) (lf 102264782405656)) (node (lf 1384489) (lf 62128917192777) (lf 62129655382064) (lf 138551351017536))) (node (node (lf 3288473609) (lf 483379) (lf 4501428942933745877018) (lf 1135043461647171776)) (node (lf 7969822190145161576596) (lf 139100905906333) (lf 53332622835744) (lf 3211601)) (node (lf 123705863938201) (lf 972891882211819716) (lf 62129722662957) (lf 123155772080156)) (node (lf 10994736881380318601250) (lf 6107586579) (lf 137455463973042) (lf 14228774996)))) (node (node (node (lf 2483134469) (lf 401455) (lf 1761367) (lf 114248139091603012690067514)) (node (lf 46732801122323) (lf 3422871575) (lf 68725718556749) (lf 3293455)) (node (lf 88521223397517) (lf 4362477601) (lf 59380406452260) (lf 3342703)) (node (lf 29140078338083) (lf 7315529805) (lf 130307497500845) (lf 125355869110316))) (node (node (lf 40134926082057) (lf 62125695672361) (lf 119311441764553) (lf 8389492828)) (node (lf 117110136316053) (lf 1116998273120665752) (lf 121510330736797) (lf 3309861)) (node (lf 10671579287) (lf 55531042021381) (lf 135255904018630) (lf 14228185172)) (node (lf 25841275035683) (lf 663631) (lf 140203773485287) (lf 116560715481146))) (node (node (lf 112161729937549) (lf 132503030833321) (lf 136903761928345) (lf 17114734785)) (node (lf 13745439023113) (lf 103916399599773) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 35736342700049) (lf 8486430125394151096454) (lf 16040960235) (lf 131951596797976)) (node (lf 26391030841380) (lf 101553310987325458780586000) (lf 1007699) (lf 1695939))) (node (node (lf 5436219409) (lf 3959840787) (lf 14967070875) (lf 3227907)) (node (lf 1269787) (lf 4362559519) (lf 15101272225) (lf 3277139)) (node (lf 106113677861009) (lf 972891882211819656) (lf 68726792429645) (lf 102265856147496)) (node (lf 128655344124075) (lf 14698602707) (lf 17114783975) (lf 17046683727)))) (node (node (node (lf 1122439) (lf 909359) (lf 51682885648454) (lf 16980598971)) (node (lf 29138736029701) (lf 106115288703129) (lf 105181121531399715726917660) (lf 3227925)) (node (lf 6936696433977169445004) (lf 106115288670369) (lf 1876164) (lf 3277179)) (node (lf 24741763391493) (lf 6241755149) (lf 62129856929895) (lf 105565196386356))) (node (node (lf 92919001391241) (lf 35737416572945) (lf 123709622509721) (lf 8523833455)) (node (lf 1677910035) (lf 1126003273486450858) (lf 8265136760400524181660) (lf 3195179)) (node (lf 18144022470681) (lf 117111747322053) (lf 1108016365720617126) (lf 15436144742)) (node (lf 56628003282983) (lf 1712335) (lf 62129856946257) (lf 131953878499386))) (node (node (lf 1433745) (lf 132503030800529) (lf 9150593986187843141784) (lf 16980517057)) (node (lf 13745371906056) (lf 106115557138589) (lf 8265145767599913156766) (lf 3342663)) (node (lf 87045020344130017658339344) (lf 40136939708425) (lf 62129722712165) (lf 94568469331996)) (node (lf 828759099802173576) (lf 8855378520966094717072) (lf 679987) (lf 15302418532))) (node (node (lf 1812111379) (lf 29140480991253) (lf 53332555817045) (lf 3293443)) (node (lf 10404369013426501148690) (lf 1040449) (lf 6778806307) (lf 3342685)) (node (lf 8265006124671624741008) (lf 876635) (lf 110016382146554406048989228) (lf 116559507521576)) (node (lf 59926672416805) (lf 51132995510293) (lf 2039929) (lf 131955757547606))))) (node (node (node (node (node (lf 141839281831940) (lf 131956697071716) (lf 141839281831940) (lf 141839281831940)) (lf 486415151055273996) (lf 121510599237829) (lf 8389615723)) (node (lf 3025491222364862709779) (lf 103366442524850) (lf 68725718605853) (lf 3227913)) (node (lf 1286173) (lf 1040443) (lf 59930162520133) (lf 3342687)) (node (lf 2886000675) (lf 1794243) (lf 139104396091621) (lf 98967589650476))) (node (node (lf 13745036271621) (lf 35737416622125) (lf 9076798002144061571270) (lf 16846119099)) (node (lf 46732801187861) (lf 106115288604825) (lf 121510733455517) (lf 3195163)) (node (lf 2214846487) (lf 1728707) (lf 56631493189671) (lf 12080701492)) (node (lf 29140078338053) (lf 14027432077) (lf 69826572574767) (lf 131953475846196))) (node (node (lf 24740957888517) (lf 91882494649641645491191848) (lf 136904298930389) (lf 17114833137)) (node (lf 5838725143) (lf 106115557187765) (lf 53332690034719) (lf 3211583)) (node (lf 53330676293663) (lf 1026937276964839618) (lf 8255283307) (lf 85772107743256)) (node (lf 127005338443943) (lf 53331750395977) (lf 62129789829168) (lf 123158187999296))) (node (node (lf 2214731789) (lf 3959857203) (lf 6376087635) (lf 1144052860462170336)) (node (lf 119309428072601) (lf 103915996946589) (lf 53332555735073) (lf 3293515)) (node (lf 106113677910169) (lf 43985364631560) (lf 68726792478765) (lf 10469629980)) (node (lf 101166882300040) (lf 5704933395) (lf 2056403) (lf 17047249022)))) (node (node (node (node (lf 2483101701) (lf 139654083887216) (lf 2483101701) (lf 2483101701)) (lf 1062952877763674252) (lf 972894631594852500) (lf 8523833435)) (node (lf 46730922074131) (lf 103366442524820) (lf 68725987057741) (lf 3211535)) (node (lf 414348759850500116) (lf 1040415) (lf 59380406698052) (lf 3244399)) (node (lf 24741763391523) (lf 1679437) (lf 139104396091565) (lf 11543371820))) (node (node (lf 22541666230281) (lf 62126769446959) (lf 9076798002144061472918) (lf 8389607532)) (node (lf 83418980840616371454885892) (lf 1116998273120764072) (lf 123709890928797) (lf 3178785)) (node (lf 6375596055) (lf 55531042054213) (lf 56631426072614) (lf 13422878792)) (node (lf 88253503491431971867082756) (lf 15906611405) (lf 110621361574202983892762670) (lf 109963645616186))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 136903762026649) (lf 17114800353)) (node (lf 117658348609670) (lf 103916399665325) (lf 69825364451415) (lf 3350935)) (node (lf 35736342732817) (lf 1468229558850879559) (lf 7449960491) (lf 105563317338136)) (node (lf 26940786663461) (lf 53331750363153) (lf 16175194321) (lf 139650862661696))) (node (node (lf 5435957257) (lf 417827) (lf 14967087323) (lf 3162371)) (node (lf 7969822186296669536392) (lf 9298023808193998979228) (lf 53332488618016) (lf 3244369)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 68727060930637) (lf 131951865233436)) (node (lf 102816082665643) (lf 12470404365078758055954) (lf 17114800375) (lf 14362001487)))) (node (node (node (lf 2483200005) (lf 7449485359) (lf 52232641470535) (lf 17114833147)) (node (lf 15944596496389) (lf 319511) (lf 51132995575837) (lf 3326223)) (node (lf 121506840682651) (lf 4362469408) (lf 15839568068) (lf 3252619)) (node (lf 55528357404707) (lf 6241755205) (lf 139104127393965) (lf 131952938975276))) (node (node (lf 9740061028098951421956) (lf 35737416605713) (lf 136903762043093) (lf 16980484317)) (node (lf 117110136348821) (lf 1531963) (lf 139103053717661) (lf 3326245)) (node (lf 14966579355) (lf 11953868503918762827780) (lf 135255904018598) (lf 14362402902)) (node (lf 2751782947) (lf 647239) (lf 8855513644349823500462) (lf 117660227125306))) (node (node (lf 253969) (lf 132504104607917) (lf 9150593986187843240136) (lf 17114603713)) (node (lf 18143619768329) (lf 139100906021037) (lf 140202833862875) (lf 3293509)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 15906726059) (lf 138548666662936)) (node (lf 22542538801160) (lf 101553901283135817486237712) (lf 1007667) (lf 14228676692))) (node (node (lf 2951695242168969035784) (lf 12550840499) (lf 16846119067) (lf 3252619)) (node (lf 10404224882845128286226) (lf 8523358267) (lf 8302034753247350751392) (lf 3178845)) (node (lf 123708011454617) (lf 972891882211803272) (lf 68726792429613) (lf 105564391079976)) (node (lf 1417261) (lf 981902380739748034) (lf 17114783959) (lf 125358553464916)))) (node (node (node (lf 1237127) (lf 16040452267) (lf 51682885648406) (lf 17114816747)) (node (lf 46730922074117) (lf 136902151184565) (lf 105181121517887267174711324) (lf 3277077)) (node (lf 8117414157133615939732) (lf 12953526433) (lf 15839568068) (lf 10201653272)) (node (lf 55528357437477) (lf 3984911095072614285324) (lf 69826572574827) (lf 13087703092))) (node (node (lf 110512261177481) (lf 62126769446953) (lf 136903762043081) (lf 8523735135)) (node (lf 47830433718291) (lf 1126003273486450842) (lf 9298167940976811278492) (lf 3309867)) (node (lf 35736342749213) (lf 125908377215173) (lf 1108016365720617126) (lf 16107233392)) (node (lf 6912548903) (lf 1695943) (lf 62129856946225) (lf 138550948364346))) (node (node (lf 1302663) (lf 132504104607889) (lf 9150593986187708924056) (lf 16980385985)) (node (lf 17593863946248) (lf 139101174472885) (lf 9371954918371161129118) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 44535120453641) (lf 68727060930667) (lf 98966515908636)) (node (lf 101166882300070) (lf 8855446076609906966672) (lf 67076786634802) (lf 15436636262))) (node (node (lf 5570207763) (lf 3557179428) (lf 68725987057755) (lf 3326211)) (node (lf 102815008792731) (lf 8523358255) (lf 7181492323) (lf 3211615)) (node (lf 2617548835) (lf 1486246157188972620) (lf 139104396091627) (lf 117659019165736)) (node (lf 216197523944275980) (lf 50583239802948) (lf 16711884985) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204624084c309d5 0x204e1e4849109dd 0x70e0e185a50a59 0xa1a40ac0c30841) (w 0x59403248178542 0xb6c143416582e2 0x1a3438c86c082e3 0x206e02c82491033)) (q (w 0x19fe00386810cfd 0x146240ec60b0c5d 0xa84145481f8ab6 0x19d438b86e29043) (w 0xa32411c00706fe 0x99414048258112 0x20a611181e0904f 0x19d2415c1b3004a))) (q (q (w 0x1a3a33ac0070cee 0x1c02c86730e36 0x1cbc3e880088cef 0x20b613382808fa3) (w 0x9fa417c1a304fd 0x66c13f48318352 0x20d624984ea9067 0x1a0602c86810d2d)) (q (w 0xa8414746978dba 0x176c14c4837816a 0xb4414648398a5a 0x20f605b828c9077) (w 0xec34687190d05 0x1264318483f80b2 0x210e1f884269083 0xc5a422c4b70c71)))) (q (q (q (w 0x132427548478296 0x4d609a80cc9093 0x1802425c61d0bd9 0x54c275484d889e) (w 0x114108484f891a 0x21462f5828a808b 0x2d4429c2df051d 0x215e169828690ab)) (q (w 0x10b242cc5550a69 0x12bc206485b87e2 0x1a3c38d86e090bb 0x40a42fc05906fe) (w 0xa6c0f14861826e 0xa74150877690c7 0x219605a828e8eef 0x223e3c6490f8d))) (q (q (w 0x1923d6c7ad0e52 0xa1a3f6c7350fda 0xcfc1b9486784ee 0x1de4391800890d3) (w 0x21ae2c985188ef3 0x1472436c25303b9 0xa9c436486f867e 0x1af638d86bc90db)) (q (w 0x772438c25503c1 0x22439c2530536 0x223f1c7410fc6 0x1a9a3f0c73f0fc2) (w 0x123420246a78e36 0x21de1a9853a90eb 0x1f0639587c10011 0xf7a215c5f70855))))) (q (q (q (q (w 0xf7e1ba83730742 0x3aa43cc3e30805 0xe841a3487b82ee 0x10321a3c37506e6) (w 0xc8c28e43a187e6 0x1c943c6800890fb 0x93612680648f1b 0x21fe1de83bf06e9)) (q (w 0xdca440c02103c5 0x24441c323064a 0x5dc22980f0910b 0x222627c8512910f) (w 0x22445c2650505 0xafa3a8c71f0ea2 0x1754318488d8bc2 0x22463058630911f))) (q (q (w 0x18ba43ec87d0011 0x22449c6050aee 0x17e4216479f8f3e 0xba4143489586a6) (w 0x226612a81e6912f 0x2244dc5930a2d 0x122c27747358e6a 0x227e3908008913b)) (q (w 0x227a3cfc7270f3d 0x1f5c39a47658eca 0x1ce43ed80088e6b 0x7b23edc16d0faf) (w 0x227e0ff82070a92 0x3aa450c0b301d5 0xfc420648a382da 0x22452c0b3096e)))) (q (q (q (w 0x1b841bf47d58faa 0x22a61a98430914f 0x18c2455c5a30b89 0x114445148ad8bae) (w 0xa042ee8402915f 0x22ce1f1841e9163 0x22d609b847509bd 0x22de2a1854b0a1d)) (q (w 0x15542dc821f0579 0x22ee302862e9173 0x90c45ec3d30b99 0x230627c8510917f) (w 0xdfa461c26704fd 0x192338c6710dbe 0x79a128c25f04a2 0x79e12d82a70082))) (q (q (w 0x19212fc3530a69 0x160428c424f849e 0x23161f984108dbf 0x2ac33787190d31) (w 0x15a43174699800e 0x1a4c38886ca918f 0x219e16388668d97 0x2312464c4730205)) (q (w 0x6fc0eb48c5894a 0x23360df81d49197 0x21da467c5d30c5d 0xf341b348778bf2) (w 0x234e133883291a3 0x235616b81f1041d 0x18cc46bc5d30a21 0x146e2c5851a91b3)))))) (q (q (q (q (q (w 0x2246dc03501b9 0x8423f3c7e70e8a 0x19ec37248dd80a2 0x185c3f3467b86fe) (w 0x237e04481228dcb 0x382470c105023d 0x23960a688e3806a 0xc5a473c32f0809)) (q (w 0x176420148e9847e 0x15b428848eb8a26 0x123447348ed89f2 0x23c60ac80da91df) (w 0x36a479c32f0a29 0x13e428748f589ca 0x23e601a81da91ef 0x13ba371c6e306fd))) (q (q (w 0x26c47248fb879a 0x23fe14d828691fb 0xc5a480c3e30801 0x144107490382a6) (w 0x4de09b8104841f 0xa22482c0b70511 0x8c418b4907816a 0x242e04482809213)) (q (w 0x240a486c4f90a55 0x1a3c02c490f8472 0x244611c83168d1f 0x2066122881900b1) (w 0x10c2489c34b0a5d 0x177420049158982 0x24661e68368922f 0x222a47bc32f11ed)))) (q (q (q (w 0x2f433b491b8346 0x99413f491d8182 0x24862ea8400923f 0x208a491c48b0801) (w 0xdca492c4ff0a02 0xb7414749278082 0xa2c2f5840e9253 0x24b62f5828c9257)) (q (w 0xa62497c3cf06cd 0xb3c146493184ca 0x1ba41bf493384ee 0x24d614d828e8dd3) (w 0x182c49bc4930c61 0x104c1f8845c9273 0x245c140493b8822 0xec40294917814e))) (q (q (w 0x10bc1fa84de927b 0x16cc29a493f885a 0x1c5c34349418bea 0x284053815c8d0f) (w 0x1b5638b86d49287 0x19be38c866f000d 0x25161f484c30839 0xa024a3c55903e5)) (q (w 0x1ca40324949915a 0x252e30286308e53 0x224a6c3cd0b99 0xf8c21047d98fb2) (w 0x25462ea83fe929f 0x15c431a49538c62 0x255e044882692ab 0x14f2126c2590499))))) (q (q (q (q (w 0x97a12cc0210046 0x11bc213425f8bf2 0xebc290447188e2 0x1f7c004453d8752) (w 0x17641fd85128fbf 0x256e1f183fe92b3 0x1c7a417c265105d 0x7c00e8721115e)) (q (w 0xe1e1c380088e43 0xec608e83b100a9 0xaea4aec1b303c1 0xc8215dc2c10bd2) (w 0x1c4434942b38566 0xc4436580588583 0x1b2e19483708d27 0x10a621485e3085d))) (q (q (w 0x1aba217c0a11291 0x574357c68d0e32 0x1794218415d80b2 0x25862fc853e92bf) (w 0x258e39b84c10851 0x10724b2c2a70641 0x1624b3c4e906b6 0x25641ff46af8d5e)) (q (w 0x25ae2aa851892d3 0x18ca44cc0411131 0x1ecc394496d8c0a 0x1ece23d88908e53) (w 0x16ac370871b0e19 0x122c44846e186fe 0x25c631282bc92df 0x14424b9c5db0505)))) (q (q (q (w 0x122c31949758bb6 0x25e6260864292ef 0x1a4bdc0891115 0x30c14c46738ce6) (w 0x25fe050882c92fb 0x190a4c0c01b03ad 0xb0402c49838b36 0x249e1a989268583)) (q (w 0xf8c4c2c0c3083d 0x26264908630930f 0x14b23eec7dd0011 0x26362d1898b89f2) (w 0x22d209ac01f0269 0x87c4a348b58782 0xd561928354928f 0x13721abc32506ad))) (q (q (w 0xf0c2dc44dd8782 0xd1619183448b73 0x137a1fbc32707ed 0x840e543c18782) (w 0x72601081c88397 0x33226fc3c30b6d 0x7c06740cd803e 0xef61de83dc819f)) (q (w 0xd0a021c01d0085 0xed41ea43438646 0xf761dc84d287ab 0x1352268c3b909a1) (w 0xeec2d744d38772 0x16ae1dd85aa89ab 0x16b21ebc3b507ad 0xaac44345ad8776))))))) (q (q (q (q (q (q (w 0x16de2c288d48b5f 0x22e21a3c883068d 0xeec37043c38786 0x19e633c80068dc3) (w 0x162003c67d000d 0x1a3402c467d8d22 0x16634a80588d1b 0xfba1bfc6e706fd)) (q (w 0x1bcc1f746918dea 0x140e384850287df 0x1a3230ac71d0c29 0x1c6c345468d8e32) (w 0x1a5638d869a8d17 0x1be234dc71b0da5 0x1c6c33946d38e36 0x1b9e38d88a68ce7))) (q (q (w 0x1a7236dc7170db5 0x1c5c351469d8e2e 0x1ae638b86b88d47 0x140a1f7c71707dd) (w 0x1c4433c45038e2e 0x1b5e38286d68cf3 0x162003c705000d 0x1c141bf40598e0a)) (q (w 0x1a9636786a486ff 0x1ada356c6cf0d59 0x1b3c35d46b78d9e 0x1b1636786c48d77) (w 0x22366c6cf0d99 0xe0400443238646 0xc9e19380088703 0x221c4c3890011)))) (q (q (q (w 0x1f4c0044325864a 0x263f280088d9f 0xd321c6c72d0719 0xedc1a7434d876e) (w 0xd461db8350869f 0xd52379c7330fa9 0xefc1ab4355877e 0xc96011832486af)) (q (w 0xe321dfc7310d9d 0x1cec3ee438d8e66 0x1bd639e87de8d9f 0x2237cc7370fb1) (w 0x15d40d840098e86 0x19bc33a86b30dc6 0x19637980648e0b 0x17ac384c3230821))) (q (q (w 0x1c5e2f584108e23 0x3cc0748439019d 0x1c6e2f3840e8e33 0x121c24d86070dc5) (w 0x1e0a38ec6350c5e 0x177a396c7810ad2 0x1a4433f873389fa 0x131426486e90cf6)) (q (w 0x1e0e2f2888c8f03 0x19d23e9c3ad0821 0x11e23eac26904d6 0x94c4b247d98c4e) (w 0xfcc26b87d88fbb 0x1f661df867689af 0x1f7e117855f10bd 0x76a3f2c5e70819))))) (q (q (q (q (w 0xbc43a64883833e 0x14641d58342910f 0xbc43ba488d8a3a 0x22e611c85cc914f) (w 0xd4246ac19f11d9 0x75a4b2c3b70d2e 0x7624c7c1b7031e 0x264648e81bb044a)) (q (w 0x23024c9c2350b99 0x13042754995833e 0x234601a88d0932f 0x217a4ccc2f10f59) (w 0x15b4479499b8792 0x267e0508280933b 0xa3a4d0c2f10f7d 0x19643e049a38112))) (q (q (w 0x269e1f38400934b 0x26a61f380bd010d 0x26924d5c02903ad 0xbc48e49ad9332) (w 0x14fa4d7c0e101b6 0x3824d8c5f906a6 0x217a4d9c02f02ae 0x1f8a4dac4c5099a)) (q (w 0xcbc47549ad935a 0x26e627c852e936f 0x1b6c1a749bb837e 0x224dfc67d137b) (w 0x54c27749ad935a 0x270e19385ec9383 0x1ba24e2c59f0dcd 0x48a4e3c47d0912)))) (q (q (q (w 0x2a441149c985ca 0x8840e449cb812a 0x8842dc41c98a6a 0x1002110c5350a76) (w 0x273e04d89cd891a 0xc5a4e8c4c90c81 0x52c3b649d382b2 0x67c288476d82b2)) (q (w 0xf5c33886ea93ab 0x21ae435878c93af 0x273a4ecc58f0fc1 0x1e4c3c889db87c6) (w 0x160431c49dd8eba 0x15742e345818c32 0x11f420046198b3e 0x13ec28849df87ca))) (q (q (w 0x168c32049e18aba 0x27962b586e293c7 0x14544f3c3330dcd 0x142c20149e993c2) (w 0x69433983e70bbe 0x279c47549eb8326 0x19ca4f3c9eb13c2 0x9cc13a8403066a)) (q (w 0x27124f3c9e70bba 0x27162e685c70792 0x27ae1dd83b90c81 0x5824f6c4ff0dcd) (w 0xe5c19c41618d5e 0x19cc1f384010806 0x27be346868f0da2 0x27c613981810571)))))) (q (q (q (q (q (w 0xf9423e84c508d9 0x25fe4bf879e88db 0x10024f3c9df13cd 0x177a4f9c3e508c2) (w 0x2fc195835113da 0xf341b4836707ce 0x19cc36d803511b6 0x277c347867d13de)) (q (w 0x27b62c98638817f 0x27d6325865d101d 0x27d43e786470f95 0x27d64f984d08f97) (w 0x154637385510571 0x21e420083970939 0x1bdc38184d107c6 0x13464f9868d0582))) (q (q (w 0x127633d86fb0939 0xe5e20083970805 0x140008275017d 0xe5c07c8550817f) (w 0x1a9c4ef89cf0bbe 0xf2424484e88aa3 0x27de0db818c90f3 0x21d24fcc0f913e2)) (q (w 0x7ac4fc88fd0672 0x7ae35389df0ce6 0x139c14b89810809 0xae42a4854f0b8a) (w 0x374070814d01f2 0x21e437381eb0052 0x15442ec83e309a6 0x9b44f386a713be)))) (q (q (q (w 0x1a3436889e7017e 0x2fe16087030d1e 0x18440f5c3970dcd 0x277c34780bf0baa) (w 0x1fd432587c2817f 0x140c28581d48573 0x140e11685a50436 0x171c1e685070671)) (q (w 0x1b8c36885030b96 0x171a281c22d0ce2 0x140e281854b0a8a 0x1400082750bbe) (w 0x6140ea4001845a 0x6c0ed4275836a 0x9d428145078052 0x157419c4275845a))) (q (q (w 0x16842e585c7079a 0x19d433786e30da2 0x141c13a85df04e6 0x277c20183970002) (w 0x3e44f84001845a 0xd40c9833910ea 0x19fc0da81d903aa 0x76207cc6ad13be)) (q (w 0x1b4407c41b58376 0x3e64ef86e90ce2 0x18e416f82e90f15 0x16842e3855b0ac2) (w 0x21e401480f884eb 0xf8c1f384d3036a 0x1bfc11689df0002 0x143410c81d48003))))) (q (q (q (q (w 0xce407cc21d0b8e 0x1b4411684030a0e 0x6d64ef83970ce2 0xf340ec821b0b95) (w 0x6d2281c22d006a 0x628180010baa 0x12242e683990809 0x9d400086e70792)) (q (w 0xae43e580bf045a 0x13b2000c9df0dca 0x205fc3b50772 0x1ccc19c400185e2) (w 0x4b406d41b584e6 0x413ac14504e7 0x3e611680f88003 0x172a15cc71309a9))) (q (q (w 0x200a281c3b50776 0x1f3a283c6490c8e 0x197c402450b8f8e 0xbc428545458c96) (w 0x382000c0010a8a 0x1514285854982aa 0xc1c000802f1366 0xad4147400192fe)) (q (w 0x17f43b282eb0a17 0x151604d80890626 0x142c2a8c64b0fcd 0xbac3b146118bfa) (w 0x22430846ad85be 0x151604d85450d5a 0x75a308c5010a5d 0xc1c2a246ad806a)))) (q (q (q (w 0x64d6897f0002 0x19d434785a10dc5 0x3c0ec45458ce6 0xe5c24e473383aa) (w 0x27141e9868e893b 0x54427747c38b9a 0x600087508f8f 0x14422a4c02f0a91)) (q (w 0xc3434747cf8326 0x43d6497f861e 0x8d411f878a8003 0x26062c387e08f17) (w 0x526017814901c1 0x1cd24c0c9810d9d 0x100a000c0090002 0x1ba433f83e7011e))) (q (q (w 0x26b62b5855d0a1a 0x1b9a4d9c70d09a9 0x27164f089e90ad6 0x7522d0c5a10b8d) (w 0x14aa0c7c18f036e 0x17e445449e78b3a 0x600087789153 0x217a4f4c78f10bd)) (q (w 0x15bc2af84830a06 0x554179862f0c62 0x8fc30582f5062e 0x13f43e742f38e6a) (w 0x140e2b7862c85eb 0xc1c40547cf892a 0x14643e488010cae 0x18bc318855b0916)))))))) (q (q (q (q (q (q (q (w 0x37a3e4c60b118e 0x202e0a288018182 0x417987c90e69 0x1f2632987e085e7) (w 0xbdc4f8c7d70fce 0x27ee0aa831693f3 0x182c318848b13f1 0x27f61f283fe93f3)) (q (w 0x20124fcc9f90f81 0x20164018655060e 0x199432b8307101d 0x19943eb4805900a) (w 0x15f41bf870a901f 0x1c2e361824a8afb 0x27e4318848b1009 0x417987350c16))) (q (q (w 0xcd40d288ea8003 0x1eb4000875085e7 0x2016373897e8003 0x10c24fcc29703b1) (w 0xefc42f49ff8692 0x1b8c27e86749403 0x168611685a09407 0x143a502c5d90a5d)) (q (w 0x182c4204a0789f6 0x86c10b81d49413 0x49c09784ea9417 0x4be27d89d4824f) (w 0x1f5a4eac3e70805 0x122c3184a0d8ca6 0x28463f8885e941f 0x252a40fc81f0c5d)))) (q (q (q (w 0xc0c33e4a138916 0x15a44bb4a15860a 0x28662a585de942f 0x22761e981571139) (w 0x18c250dc5710c5d 0x17641ff4a1d8906 0x28861978a1f8a1e 0x7262f881c90a75)) (q (w 0x143a511c1bf03b1 0x285c1978a258ba6 0xb743b04a278ad2 0x28ae26c88429453) (w 0x1a12516c0b51265 0x19ca517c3370d36 0x208a518c26f04e2 0x4ba519c3e907d6))) (q (q (w 0x264140412f8aca 0xa404b80e0946b 0x1c6c1d487e4946f 0x6f434b834c8e37) (w 0x144a34bc52d0a56 0x1b6c3714a398346 0x25cc51c4a3b869a 0xca41b749738346)) (q (w 0x9dc16782869473 0x93e12e824e947b 0xd3212ec1ad0505 0xa8c51e4a3f8db2) (w 0x201e28e88069483 0xb1415e82cb0205 0x2916226840e9487 0xd1242cc8590a31))))) (q (q (q (q (w 0x36a523c40d0752 0xfc42f64a49829a 0x29360e1891c9497 0x2702527c63f09d9) (w 0x25ca4e0c48d079a 0x6fc4be49738142 0x29462ea89d092fb 0x172a529c56d0b8d)) (q (w 0xd2c2954a55879a 0x11f424489ca94af 0x29660d188c09397 0x19024cdc3d31335) (w 0x12942064a5b8c1e 0x297e2ec852a94bb 0x217a530c32d06c5 0xfc42054a638c1e))) (q (q (w 0x299619887d48817 0x10724f2c55d13c9 0x18345314a6787c6 0x1a34344804a94c7) (w 0x109c09c80cc8d13 0xf342764a69885a 0xdbc194850e94d7 0x24ae05a892a94db)) (q (w 0x18ca537c54d0bbd 0x168c48646338ba6 0x180621b8600921b 0x22aa538c14d1069) (w 0x167c42f4a73879a 0x181c3174a758b4e 0x8bc3ef885f14ef 0x29de2af8a76845f)))) (q (q (q (w 0x217a53cc3290821 0x75217fc2ff0602 0xcbc4b943018346 0x18ce319850e92e7) (w 0x9fa52cc56914b1 0x234140497592ea 0x1a3c33e86730faa 0x9fc04e87d494f7)) (q (w 0x11ec2064a7d850a 0x132c261885e94ff 0x2a0e0ad83169503 0x56c42f4a85847a) (w 0x2a1e18b82fb05f2 0x18bc1cd847f0dc5 0x18243184a898c62 0x77a546c47f1517))) (q (q (w 0x28c414c4a8f84a6 0x27e64fc80de9523 0x19ca549c08f01b9 0x37454ac08f013e) (w 0x2a662f8853a952f 0x253a54dc0b710b9 0x1a3a54ec0c30696 0x122c2754a9f9462)) (q (w 0x10842ee82989543 0x29a2551c0c30696 0xa7c0b84aa587e2 0x6ec0db867682e3) (w 0x1f7e2b787de8cef 0x17cc3004aa78486 0x122c44789228c03 0x217c2bd8248911f)))))) (q (q (q (q (q (w 0x18d430386090fbe 0x1f7e34686c10c62 0x2aa630385670c5d 0x123c11786e90492) (w 0x1a3436087df08fe 0x92617c82fb0d02 0x13b23efca050839 0x14ba555c06f00d6)) (q (w 0x3141a58675030a 0x2896512862e955b 0x173219dc0110675 0x47a557c06d00de) (w 0xa6c0ef43b18762 0x17e429d4ab184b6 0x2ad60cc86749567 0x2ade13f85db0a25))) (q (q (w 0x19cc55cc0910501 0x2aee0cc81ad0faa 0x4ce079813301dd 0xcda48bc48d122d) (w 0x13a2368c66f0da2 0x18ba55ec481098a 0x15dc55fc27f0bae 0x121c5454ac18352)) (q (w 0x124c04c8948890f 0x280e27d8a029517 0x13aa561c3cd09d1 0x20c2240c481098a) (w 0x17642874ac584ca 0x6a44ba4ac78806 0x181c2b1862e9593 0x2b3604682829597)))) (q (q (q (w 0x18b2567c2e71079 0x9e44e14ad19242 0x10f40664279871a 0x13642fb8431084e) (w 0xe3419383250df2 0x14ac2e98640819b 0x882569c34b0992 0x24da110c5f110b2)) (q (w 0x1e40f148598c0a 0x1264480407983be 0x27401580e095ab 0x266c2e0855295af) (w 0x2b6e173878c95b3 0x1f8256ec2e7051d 0x1e4256fc7c10cc2 0xafa570c7c50472))) (q (q (w 0x2b8e30e827705a6 0x190a572c2770515 0x28142104ae7928e 0x291e523840e940b) (w 0x15b4574c1a91181 0x2bb6302864095d7 0xda2021c04303c5 0x2b2c5444aef879e)) (q (w 0x2bce27c891295e3 0x13ba57ac3cf09d9 0x10a57bc3cf02b6 0x9dc3d6404380f2) (w 0x223257cc28700f3 0x168c569488d87f2 0x2bee2f5842695a7 0x8a62b682290b8d))))) (q (q (q (q (w 0x28ee26484c51475 0x2b6252fca5f0841 0x17bc3f345c38b86 0x1a0438383dc8bdf) (w 0x2a8e0df8aa295b3 0x36a57ec5d50c5d 0x30c5244aff904a 0xb0e0f882c29493)) (q (w 0x1002067c133019d 0xa454f4b018932 0xd344f34a9f805e 0xf9c33f86dd0dd2) (w 0x8c1aa49e787ca 0xd5e011835686ab 0x1cd2581c0b10ea1 0x27643c64b05816e))) (q (q (w 0x128625084d693b3 0x26a2236c60f08d9 0x99c51a44d784e2 0x26a63048a1c84cf) (w 0x217a50ec76710bd 0x1fd442f4b078fe6 0x28ee1dc8a3a8feb 0x26d21efc87f07bd)) (q (w 0xee4540487f8772 0x266e1da899a936b 0x151253ac3bb14e9 0xee426845458776) (w 0x170e1da85c289a3 0x8ba402c9eb1009 0xee43c0422f8486 0x8401185388f03)))) (q (q (q (w 0x2a0631187ac93d7 0x24ba26bc08f09ad 0x26c58040318062 0x2c2604489329603) (w 0x19d20afc6af02bd 0x37a357c1a10322 0x11fc42f4b0b806a 0x2b2c45d86310aea)) (q (w 0x123c31a4b0d8c0a 0x20f2588c575161f 0x25c2589c2d104ee 0x40415f45578aae) (w 0x9dc14649718c4e 0x2c5e02c8712962b 0x37a58cc0790519 0x190258dc157005e))) (q (q (w 0x1c5c1464b1d843a 0x2c861978ac6963f 0x21fa591c3e10801 0x169c27784e902ae) (w 0x8b443f4b258b7a 0x23c4d34b278482 0x2cae04f82f29653 0x18e2596c0a10801)) (q (w 0x2cbe17685930c36 0xa22598c0a30fa9 0xcc4974b3384ee 0x2cd62b48514925f) (w 0x76259bc0950ce5 0x35c0ec4b39806a 0x2cf6058828e9677 0x171259fc48b0c69))))))) (q (q (q (q (q (q (w 0x2f414c4b41879a 0x48c3b24b4384e2 0xdb619f836c968b 0x1b9c11382370d1d) (w 0x2d2611b885e968f 0x219a5a5c07b0531 0x148c0e54b4d8536 0x2d3e0d181d68397)) (q (w 0x14ba421c4391085 0xcbc4a94b518832 0x56c3404b538916 0x2a0e11b8a8296ab) (w 0x2d5e01c86870cf9 0x217a5acc2d30511 0x2cc3b24b5b80ea 0x14861a1852096bb))) (q (q (w 0x24a25afc4610c61 0xcbc1ff4b618162 0x2d9613b890496c7 0x278a5b3c61d0c71) (w 0x2cc41424b698baa 0x2dae0b583209663 0x241a566cacd0ce9 0xa741434b6d853a)) (q (w 0x2dc633b829896df 0x15bc5b9c49b0c69 0x2dde0bf829896eb 0x10a25bcc56f0c69) (w 0xd2c20e4b7b8886 0x1c35a81ae96fb 0x1ad60b587dc800f 0xc5a3e3c3d30f8d)))) (q (q (q (w 0x2e060ad8b7f8486 0x1d92022c0450221 0xe4c2764111896e 0xc8c205439389d6) (w 0x2d9e16b8b669707 0x1f9a5c2c1990e09 0x11cc0824b878c46 0x59208ec11d0246)) (q (w 0x1bcc12841658de6 0x24fe379893e84a3 0x932127c6f3049d 0x1184269424d8de6) (w 0x1c1c26946f389de 0x2e2e0ac80de9713 0x29ea5c6c23913a5 0x8c2164b8f842a))) (q (q (w 0xbb44f64b91803e 0x1924329880c9727 0x160e2c1851e972b 0x2e5e1a0838d0645) (w 0x23ea5ccc1110011 0x165c0f94b9b88f6 0x16d62da853e973b 0x17225cfc23f14a9)) (q (w 0x129c5cb45c99306 0x32c01e80649307 0x229201ec0ed01e6 0x59c03240cb8872) (w 0x186c1e0417582ea 0xea409148a58862 0x190a5d0c34300a2 0x1cd25d1c62109b6))))) (q (q (q (q (w 0x1b843204ba59426 0x29c4e64ba7963a 0x2e8444d49cd87c6 0xcbc4b488e69137) (w 0x13ec27e89ca92d3 0x26de2898969136e 0xd124e5c32f0346 0x2cc413f4ba9875a)) (q (w 0x26fe1db89be9663 0x2ae25d5c2d713d9 0x1abc5984ab984d6 0x4fc0a7867c975b) (w 0x2ec607d8086975f 0x1c5424f837d0b55 0x54457a46fd8dfa 0x4fc0a7868095eb))) (q (q (w 0x121c55489090dd2 0x2ed6254811e9767 0x76a5dbc06b02bd 0xf1c2744bb99556) (w 0x2ef622787349777 0x248a5dfc2d1051d 0xc9c38449238112 0x1f7e1a587de8e13)) (q (w 0x2f061f5807b0841 0x13b25e1c70d0b59 0xe643684bc580ea 0x8ce1198bb8978f) (w 0x256a5d6cab91759 0x7625e4c3e312ce 0x4b420f4bcb9556 0x2f3e1ed8374979b)))) (q (q (q (w 0x3ba442c0411109 0x2da420f4bd1803a 0x14b42e989e296d3 0x177c31e852c97a7) (w 0x29864b28a6097ab 0x212a5e2c0711789 0x1cc0af484b84ee 0x2ed60808bb482bf)) (q (w 0xccc4ad839b0a29 0x2efe0588bbe97af 0x1f025acc27716b1 0x2e5c2084bd985fa) (w 0x2d560a38b5497b7 0x215a5eec0a7104d 0x6fc579485784ee 0x2bee2f28afa97bf))) (q (q (w 0xe25f0c2eb1629 0x280a5f1c1d90e66 0x25641ff85df0666 0x68c48d80950152) (w 0x6fc4c5495984ca 0x2f96152828e9317 0x3224d3c095134d 0x2f4a5f3c3e307ce)) (q (w 0xb4c58a4bd38b46 0x1c541e5868097d3 0xf2e4cd85ab0dc2 0x2b0a38ac9ed0d9d) (w 0x65413f49ed8992 0xb645da4beb8faa 0x275604a89d4976b 0x13ba5f6c0a904b9)))))) (q (q (q (q (q (w 0xf3445c4bef80ea 0x2c43b24bf18ada 0x2fd6520879e97e7 0x1a3c33e8abb1661) (w 0x29761f98a5c9577 0xc5a598cbd90fcd 0x2a0c3474bf7846e 0x19da541c1950ce6)) (q (w 0x2d245434bf98066 0x2f6a5fdc2fb1552 0x2f6e2f386270c4a 0x2b725a3cb47150d) (w 0xbec5a34add8162 0x2ff60508826968f 0x2ffe33986850075 0xbc01a819113dd))) (q (q (w 0x27be00780a10346 0x12e4600c5970c71 0x12241e484ee9807 0x301e1998404980b) (w 0x37a604c02901c1 0x2aa45a44c0b9556 0x15161e485449693 0x14b2606c5910c71)) (q (w 0x8c44414c0f8432 0x304e13b88249823 0x303224ec49d1241 0x27c6044c0d8972) (w 0x1eb451e878c9813 0x305e00d8404982b 0x2cc2370c54b0dc1 0x306e31d8c198626)))) (q (q (q (w 0x1a3a104c2090575 0xf8c5be4c1d82aa 0x294e11c8a52983f 0x1eb260ec1431839) (w 0xa8c0214c21860e 0x3b605880ec8547 0x308e24a85750c59 0x183430785d50939)) (q (w 0x27a411789fa893b 0x20ec3ae4c2594ee 0x36a41dc93304ee 0xc5a613c14b0136) (w 0x30a6121814f829e 0x254615c26b0501 0x1c5638a878c985b 0x16d25b0c29d16c1))) (q (q (w 0x17dc5d145b58bea 0x30be25687d69747 0x2cba618c0b10f3d 0xfc5e74b2f8952) (w 0x2f3e1768c02807f 0x2493c441124d 0xed40af4001839a 0xed6226888482bf)) (q (w 0x12721e5c3bb0795 0x167c592449d8c0a 0x2cde0548b36964b 0x279a5a4c2271691) (w 0x69c54149e787c6 0x300e15a88569507 0xea003c17f000d 0x17ac5234c338d0e))))) (q (q (q (q (w 0x1045234c358516 0x2fe60168bf8948f 0x2eaa61bc23d029d 0x2c141474bab8c3a) (w 0x30ee05b87649873 0x107a61ecba90245 0x2a6c3b74c3f87d2 0xb444824c418f4e)) (q (w 0x17cc42d4c4384ee 0x311627f852a8be7 0x1ba2623c0b7051d 0x10422b3c57b0ace) (w 0x10cc54d4c49896a 0x10c409a84789897 0x65433f8566826b 0x2a961928aa488f3))) (q (q (w 0x313616882cf0eb9 0x18e246ec2d511b9 0x2262627c61d05a6 0x120c4fe48998542) (w 0x2cf442b87608907 0x2fac33a49fd8542 0xb0e31282c2967b 0xc5a5f5ca030a25)) (q (w 0x55442f4c519692 0x22441d4c5198a2 0x2de624a8b789077 0x1e643c986530f2d) (w 0x206c5bc822e8f33 0xc5c07089a900da 0x28f43cc4c539076 0x306c18980d1056a)))) (q (q (q (w 0x314c47481cd0bfa 0x20ec139883b111e 0x1f8c520878c98a7 0x29dc5bc885e9483) (w 0x181c40f86ce98ab 0x12544c4481f9596 0x15244d4881f10be 0x314c41d8a410ef2)) (q (w 0x85418b454985f6 0x2c022a4c549103f 0x15262a488410baa 0x28443fa8653160d) (w 0x8e460d848b092a 0xe645a447f5846e 0x2aa43fa89530c6a 0xc5c2a482fb1352))) (q (q (w 0x193c3f14549903e 0x207e0c482988feb 0x38241dc57b0c69 0x1b9c37f4a11904a) (w 0x306c17d898707ba 0x2c0610e85c69483 0x80c10080150095 0x80626c8ae68097)) (q (w 0x80241dc4951075 0x17dc13b82bd03ee 0x15240ac86f90fae 0x1d92100cc1b0fce) (w 0x52c1008ae785a2 0x20ec52042018a92 0x56410089a91552 0x80660d8b870a92))))))))) (q (q (q (q (q (q (q (q (w 0x306c3cc8b791849 0x29dc3e447999352 0x1f263eb89a910be 0x1f241c780cd0fad) (w 0x7c415f897101fe 0x9dc5c38c4d057a 0x194c62a876e819b 0x50c3cc80cd0eda)) (q (w 0x306c0a5815902aa 0x2b644c340cd9352 0x306c17c89a9019a 0x15240ac81550286) (w 0x33660d87e70402 0x1be426c84f50851 0x21820b2c1650046 0xefc066420188ea))) (q (q (w 0xe3e13b89c2819b 0x13d611789fb10bd 0x3142066c0cd0f59 0xbc406645499552) (w 0x28c440f85de819b 0x181c27a4799952a 0x3343cf44f58c12 0x26a441140cd97fa)) (q (w 0x4b409888b28f93 0x9ce0948272903f 0x1efa430c5b30c85 0x224fdc6170c46) (w 0x2c841eb4a41819a 0x1bac2b284d309da 0x1a3442f881b0e06 0x3844ef806d0582)))) (q (q (q (w 0x2b660ac8c1b062e 0x2b64583c489180d 0x1fc40ac80be95b3 0x33432380089693) (w 0xd456c8980980f 0x13b423d83d7189e 0x1bac269839309d6 0x1b4160868d0e06)) (q (w 0x1fcc60d80e113be 0x200c4128159062e 0xbe417d827705a6 0x301c40687a70f7a) (w 0x2902401c0cd172a 0x17642e149818c92 0x20fc00884030baa 0x38426984ed14d6))) (q (q (w 0x2094160870313be 0xbec5a483170486 0x73413b8c1b05f2 0xb4c15e81e90fae) (w 0x3344fd898104ee 0x34460188031482 0x7a652086450626 0x7a40ac8739071d)) (q (w 0x260406689fb0bee 0x7a63cf87ad0df2 0x7a21c7c6490fad 0x5545bf41e985e2) (w 0x200e32287e28b87 0x87e2ac821f09bd 0x1dbc3de808917c1 0x273c17880c301b6))))) (q (q (q (q (w 0x191c1f1850702b2 0x36c58487608a0f 0x277417880c3184e 0x10543b683170472) (w 0x27c23487988edb 0x30c1f184d107ba 0x151c2a68b4089a3 0x26d404f8799107e)) (q (w 0x301447888e901be 0x1a0438384d102b2 0x30c5a489870d1e 0xf8c0668c1b05f2) (w 0x1db408385c3103e 0x29043cf86490a0e 0xf4c27740cd83d2 0x1346246890083d3))) (q (q (w 0x33660c8bfd0199 0x4d2283c70307b9 0x2b5209ac3f509b6 0x15a431a43f58136) (w 0x1db64de86e28a8f 0xe3240fc3e11229 0x2faa251c4b10946 0x12c6244847d07fa)) (q (w 0x2ad2478c00f0075 0x33439a4915835a 0x247c0d38a7a9303 0x27762198a2a937b) (w 0x26f648f81951379 0x80c103818103d9 0x18d431784f5073a 0x9220c0caa90ae2)))) (q (q (q (w 0xa620f6c9d3046e 0x99418b80df1056 0x274c5c08248840f 0xa040468b3c873b) (w 0x175c24786e309eb 0x20ae554862f0c6a 0x2a2227ac7d509e9 0x1f823eac6e30c12)) (q (w 0x193432787d7171a 0x10424fdc78d0fc6 0x9dc2f64a2b8bc6 0x99451a4a418c46) (w 0x2ad65f487ac946b 0x27ea56cc0c301b5 0x27ee4cc87e317ea 0x18ec2f784371549))) (q (q (w 0x2a9e5538b72954b 0x1f8c0688aa51301 0x103c4c1840c954b 0xefc1ce87e09307) (w 0x1f8c326864f0fae 0x7402d83de9613 0x30c1034b41864a 0x1f5c0ac8b090ffe)) (q (w 0x27ec55287e30c9e 0x602103c8030ef2 0xbe417d8c1d0d7a 0x26f2401c2f1062e) (w 0xbe418b82fb02aa 0xb04283841e93f7 0x141e3b587670186 0x18241f48b5f083d)))))) (q (q (q (q (q (w 0x1dae3b58a1d0186 0xde42bd8afd0a0d 0x107a283caa90ed6 0x15ee2ea860907ba) (w 0x1dae1f48461083d 0x15ec318862f0ace 0x2a9616086810e06 0xbec40d4afd8186)) (q (w 0x37c18b806d05f2 0x1ec411c88029613 0x2bf43fe48038f7a 0x8e411b82fb0fe6) (w 0x141a57ec2f9062e 0xbc440182f91626 0x50c0a584e10c76 0x138431d8afd02aa))) (q (q (w 0x89c17d89bc8a0f 0x108a401c317046e 0xede55283b70772 0x29f21dcc0c305f2) (w 0x1e8a0d3c4f5034e 0x1ff457087ef13f6 0x50c0aa83b90626 0x2c4c3df414395fa)) (q (w 0x7b227ac2f10773 0x1ec652087b90f62 0x1ee63d287f11005 0x5643d287f11379) (w 0x1fbe0aa8bf68f4b 0x1fc63fd80c3076d 0x5640f6c0bf03d9 0xbec17c87ef0fe2)))) (q (q (q (w 0x30c0ac8b088fe3 0x1fc43c787910f26 0x1e3c1ce87928ff7 0x8121cec7f10ff6) (w 0xa640c3817f0092 0x28c433985490ace 0x22c3478681090e 0x36c3f98c41001a)) (q (w 0xbe43f7891101be 0x6022a4c27b05f6 0x1a3c35e82f10472 0x15240a5876f0ece) (w 0xbec17c87ef1536 0x1fcc40187a68303 0x26f43d345499222 0xc542e445678fe6))) (q (q (w 0x180c23d84f7078a 0x159c2b8862f0c6a 0xbec0c085490276 0x2ec2fb87ef05f2) (w 0x10cc1f884d90856 0x2c5c2d641818ca6 0x21841aa43bb8776 0x1ec2212c5f7084a)) (q (w 0xbc40c083f10bee 0x1e940f687b88a93 0x15243f782f905f6 0x27a20c0c9810302) (w 0x52c2438317154e 0x7b653b85c30f1e 0x274046817f0ce5 0x994140891f0532))))) (q (q (q (q (w 0x7b43ae8a9b0f0e 0x170c17d82f90d1e 0x1e5c21580bb0f1e 0xfc432984d90866) (w 0x10c421a842483db 0x2f1431184c10856 0xbc412480bb0f12 0x16ec0ac83171612)) (q (w 0x1e3c0f6866d0f26 0x81c2fe83130302 0x6064c083f10bee 0x138432985070285) (w 0x6044c0863b0fe2 0x15bc3b589e88287 0x1c0c2bd862f0c62 0x170c17c8a770582))) (q (q (w 0xbec27086530f2e 0x30c3c7863b073a 0x50e0c081430f22 0x20020c0c3f11895) (w 0x112407941ed8252 0x15dc40e439d816a 0x2b2c5548794884b 0x13c627886428a0f)) (q (w 0x1f022a4c01d1101 0xa2c03c856785e2 0x2f42145c0b716c2 0x33c07745c3803e) (w 0x3be2fa853a819f 0x4122e4c32f136d 0x382329c61d0c36 0x4c45ad475d8116)))) (q (q (q (w 0x13bc05f83950c0e 0x121c31a863114e2 0x56424989d3042a 0xe54303885e8ecf) (w 0x2fc27786350c62 0x2fe0ac84eb0262 0x298a1cacaa91511 0x26fa3b5c641042a)) (q (w 0x1dbe20f841d018e 0x16661c1838b0b31 0x30f2205c4370815 0x31123c3c44502e6) (w 0x2c4c3a3478f8b3a 0xb7405b81228f23 0x1e560cd891e8f27 0x108a3cbc129176d))) (q (q (w 0x1b5437747a58992 0x181c2b1862c8ddf 0x904116885e8f4f 0x1ee60e782988f63) (w 0x261a3f8c2d10ec5 0x87454f47f38992 0x1fee0df898b0532 0x762400c0991491)) (q (w 0x218601988038482 0x16962d281bd0a61 0x1e32440c01714f5 0x8bc0a742e985d2) (w 0x29dc2438b7510be 0x3220a7c2f905f6 0x19d2064c299025a 0xd9a009c01300f6))))))) (q (q (q (q (q (q (w 0x1a3c1e38673005a 0x2552117c92f10be 0x246c3bc49558926 0x11d409b49818112) (w 0x20ec4d486e2826f 0x2444a4483b9552 0x121c0d681990e0a 0x18d42bb86310c0e)) (q (w 0x26f623185de936f 0x30aa3e4cc2d0f91 0x31411749e9811a 0x140427f8299043a) (w 0x251429884cb0bb6 0x6fc1a587df1226 0x1f7e2b4850e845f 0x2dda489c91514f9))) (q (q (w 0x994413888101a6 0x4a410c8bb69103 0x13a24fdc1d503b6 0x26fc2114a41879e) (w 0x26464c7899094f7 0x2afa4e4c0b31391 0xb4c1464a7d8ad2 0x2a962bb8a249537)) (q (w 0x8a2553c14109d5 0x84c4b24ae194ea 0x30409e80da8427 0x1b640dd8a90827b) (w 0x2dc20ddc34f137e 0x6ec21085dd07d6 0x4f446d80dd0052 0xa3209ec0c30292)))) (q (q (q (w 0x11141b641bb858e 0x15c44c9436d87b2 0x182423f862c9523 0x2c2617c8bb295fb) (w 0x4b4036800f171d 0x56406d80e1062e 0x2c5e1408269050a 0x10320d3c1a70729)) (q (w 0x8421cac3f10872 0x2bc212bc58b04ae 0x2cc2489c9e91226 0x172a5a4c6590c8a) (w 0x1dac2e34b5b843a 0x2a9a43cc87914ea 0x24543714aa7891a 0x2dc648a89e096bf))) (q (q (w 0xa1241dcb3d1075 0x22c605488b10036 0x26ca59ec23f1205 0x22ec31a848f0dce) (w 0x172a4d9cafd14ee 0x2bd40a08a750ed6 0x27b4264849109da 0x217a4f6c3cd157a)) (q (w 0x2b425b8c67d16e2 0x2dce2458ad18ad2 0x17325bbc48b0a8d 0x286a5bfc3d30482) (w 0x126c4114b8d8c16 0x28c04889b70332 0x2b2c2438827123e 0x28e17d815e8123))))) (q (q (q (q (w 0xa0405480951075 0x20ee616883a8937 0x1a9c04680bd1761 0xc4436486c70cea) (w 0x155c5ce838c8d8f 0xb6442282bd12e2 0x197c3a1455780c2 0xbf432787e6936f)) (q (w 0x146628c873a971f 0x1d925cac9150e75 0xb943b24b9d82d6 0x165e2cb838c9763) (w 0x170a5d9c9eb0e79 0x1c9a5dbc0b50542 0x22405a8bd1904e 0x17dc1e0846f072a))) (q (q (w 0x8c00f885b0852 0x20a418b4be180be 0x840b587c1055e 0x3ac09d85c30bfa) (w 0x2fa600e801f0112 0x132c07e855b0089 0x20d449c84930e3a 0x1e34354864b0e86)) (q (w 0xc743918833175a 0x2ae440882a70632 0x1cc45f4876502f6 0x1cdc3eb805f00b6) (w 0x170c393826517c2 0x7c04480eb0276 0x1c9c1328281003a 0x24f42db838c808b)))) (q (q (q (w 0x165a18cc05b0966 0xc6618c8b670b0a 0x2242e1831f01d5 0x2cc400e801f104e) (w 0x1c92022c727008a 0x17ac567831d9212 0xb0a18fc723081a 0xe34178872900f2)) (q (w 0x46c2538117063a 0x1f040bd831f096a 0x3ac391829d0276 0x11405a8bb70b86) (w 0x17c02d801d003e 0xbc403c404580c2 0x1f04173811b851a 0x1c8c18e827b1862))) (q (q (w 0x5ec61885c30542 0x9ec02f805b0276 0x10a439b42c38f82 0x213c24684c11202) (w 0x3ac0448c310eca 0x7400f87c10586 0x11439a87d70046 0x258c27542c384f6)) (q (w 0xb9e011801f1202 0x5ac0448765091a 0xa7407885c30276 0x1f5c00e801f0586) (w 0x1cba161c0450e6a 0xb0c5e8431d868e 0x191c5c0873e863f 0x66417d82f90fb2)))))) (q (q (q (q (q (w 0xc721a3c0a9012a 0x1cc439d83470b92 0xc7639a8023003a 0xd1e39f89110e49) (w 0xc7c18e86471726 0x5ac3e08b310c2e 0x123424587650e86 0x11439a87d708f6)) (q (w 0xc7609d82c30e4e 0x24942958a6f168d 0x250428d86f50e4a 0x23ec1ad873b0e7e) (w 0xe441b7872f065e 0xf8c4ad84c30652 0x5ac39b87c11662 0x13041e287650852))) (q (q (w 0x13ac27780a9014e 0x4ec18e89a705ce 0x8c00e8731003e 0xb0c39382650fae) (w 0xe32022c0450e6a 0x2cbc2c981f5041e 0x1cec3c685811756 0x18439189810336)) (q (w 0x1144ab80ea83eb 0x7400f82c30e4e 0x261c06188f4808b 0x178c325893e841f) (w 0xb0e02f8023003e 0x222c007817f0fb1 0x8642068b050e4e 0xf842ee83eb0532)))) (q (q (q (w 0x1fb403584e5083e 0x83c06e80db0eca 0x16c0618a4904e6 0x83e23d806100be) (w 0x1e0c16282c903e5 0x17842f282fd0e56 0xb2618387290716 0xb9e02f805b00c2)) (q (w 0x1d141e088b50591 0x16c42d82c98bee 0x7c214806100be 0xb245c8431d8046) (w 0x122c39587430586 0x16c18e8735019a 0x10a43eb806100be 0x87a161c023003e))) (q (q (w 0x1f9c32a86430a76 0xf84521841f0992 0x122c3f6840d0bd6 0x17c02d80230042) (w 0x26fa10fc47b00c2 0x1cfc5558b6914d6 0x13243d2830f061a 0x1d0c32587450cba)) (q (w 0x137439b87d7043e 0x23441142c980be 0x177c39385410312 0x17ac1f08acf04f2) (w 0x104c206878d075a 0x11fc30587ed1436 0x1d0c090848b091e 0x195439f864b0636))))) (q (q (q (q (w 0x9b418382990fce 0x3416487ad020a 0x4ec0be817901be 0x11ec030805b0e62) (w 0x1cdc10780890186 0x1d44161805f0fae 0xb843c64189808a 0x1d9450d811f0593)) (q (w 0x192c3a189390c16 0x1cac3f386550e7e 0x1eb408282f1060e 0xeb41c6431b80be) (w 0x19b416a85b10246 0x1f9c5fd86430f1a 0x1f0420982fd05f2 0x11fc10f87650fda))) (q (q (w 0x1d0c249848b091e 0x17f4030805b0e62 0x17c26e81890636 0x1cdc061820f0112) (w 0x1143a8847b0586 0x2b8c393421f8fae 0x17c3b281030132 0xe342c28054863b)) (q (w 0x48c31c831f8766 0xc6c10f831d05b2 0x22423d805b0312 0x1d441618737041e) (w 0x15420c4c7d7008a 0x261c39587430992 0x87e39a80cd0916 0x22423d81890742)))) (q (q (q (w 0x1d441618737041e 0x1b920c4c7d7008a 0x122c4c387430992 0xc6e23d87e50e6a) (w 0x6242f1840d043d 0x1cdc10780890636 0x1d443eb847b0586 0xb7458c4189808a)) (q (w 0x182c3cc868e841f 0x83c04f87310606 0x284393864b0e86 0x2274066872b0fce) (w 0xf8c06186550e7e 0x1d0c26589db0eca 0x261c26487e70c96 0x1f5c066872b1202))) (q (q (w 0x83e02287510312 0x87e08188c90741 0x1e2161c92d0819 0x192c3a1828d1122) (w 0x24e43b2431b8312 0xb7c16e87ad0e86 0x15041e543a1858e 0x11cc25a8529071a)) (q (w 0x1d94206829913a2 0x17742ea83e9057e 0x1ca403c814d07c2 0xc3442484e9083e) (w 0x132418387a5061e 0x1f5c1d0831b0e8a 0x1143a880c30312 0x18402f820f0fda)))))))) (q (q (q (q (q (q (q (w 0x14a45d9431b80b6 0x17541d9c9d10b36 0xa6426487a5083e 0x962239c0c304ca) (w 0x129c20642598bea 0xfcc3a18a8b0eca 0xd04209453b94ba 0x1d942b484b50e76)) (q (w 0x192c3a18a8b0c5a 0x842da853b071a 0x9642d9873f0046 0x18402f820f0fda) (w 0x1c9c23987e700b6 0x1143a881890636 0x55c27743418fae 0x224430386931336))) (q (q (w 0x132c261864b0e86 0x1cfc1a085d5083e 0x86439882590b66 0x1f9c06182650532) (w 0x1cac18d872708e6 0x1f5c02287510312 0x97604e825c84b3 0x1cbc36388690e76)) (q (w 0x107c1a584cb0986 0x864011801d102a 0x30c13282990382 0x37c00686748683) (w 0xc440ab86c901b6 0x13aa29dc7310d26 0xfac29d8131028a 0x192c3a188910682)))) (q (q (q (w 0x96437a81c11002 0xa6410c84730fce 0x1cac18d872704ca 0x1d4406181890fae) (w 0x17c10787ed008a 0x1cfa12cc05b00c2 0x20fc3a188fb0c8e 0xa6417c8677017e)) (q (w 0xbec3988265011a 0x36c06f800d0fce 0xc7218dc0c302b2 0x2fc3a18a5d0aae) (w 0xbc417c872900f2 0x1c9c030805f00b6 0x13bc261806f0636 0x212406d80df09d6))) (q (q (w 0x83c3f6825902b2 0x18402f805b0186 0x62402287510fae 0xf04237811e817f) (w 0x24b4216420f916a 0x17c1d0820f0bee 0x1d940ac872b0276 0x10a426084eb029a)) (q (w 0x1d440c48023003e 0x2cb212cc7d7008a 0x216c216873507c2 0x1ca218dc023003e) (w 0x1d1410783070596 0x964393831b0bee 0x5640a6872b0eca 0x10a426084eb0276))))) (q (q (q (q (w 0x8c00f80bf0e6e 0x1f5c030805f00b6 0x2fe0c480450ea2 0x1d9212cc08917a1) (w 0x2245248901160a 0x29a459187348637 0x224011801f10b6 0x22d417383c0863b)) (q (w 0x10a418e85f70e8a 0x7c12c831b0e6e 0x1d443eb805f0046 0x1d1212cc189008a) (w 0xb9e30f86251842 0x1fb4313871b0719 0x132418389870e52 0xb9c030805f00b6))) (q (q (w 0x7c2f0842d0e6e 0x1d0a18dc0230bce 0xc6c372831d8c62 0x62412c80bf0c06) (w 0x1163eb80450ea2 0x24e419e8c490ec9 0x18843a187ad071a 0x2fe2f386170c46)) (q (w 0x177437a85290531 0x1e942cd841f0a6e 0x2fc3a289d10992 0x842f0860305ce) (w 0xecc14c40bf8186 0x1e9420f85dd0baa 0x1cf20c4c0c30992 0x8c010825981de)))) (q (q (q (w 0xc6e0ab8c0a85cf 0x9cc0f6800d17fd 0x1cac1d089348683 0x222c1d9c1590e4e) (w 0x11ce006800f01b6 0x37406f809d0765 0xc6c1a087d908e6 0xb9c0df81c10e46)) (q (w 0x1f5c0c487e706b2 0x30c14c821907d6 0x192c18e43418bba 0x1f9c0ac84e50e56) (w 0x3433b803a863b 0x1a0c18e80db01be 0xece10c87310d1a 0x1606011802101dd))) (q (q (w 0x22dc287839b1465 0x1044194833f0e76 0x17641f0873114be 0x160437a81c108f6) (w 0x37c006806f09de 0x105c1d9815701b6 0xfac14c83410996 0xd6406185dd0baa)) (q (w 0xcfe3eb81890fce 0x105422e886f08b1 0x190a1a0c5fd008a 0x741b88a2b0b9e) (w 0x191c3a143b38046 0xecc194850f0c56 0x13bc2e5847b0e7e 0x177c0ab806d00de)))))) (q (q (q (q (q (w 0x8641488529107e 0x1be27c83590e62 0x14ec60e806d062d 0x9b4518821d0fb2) (w 0xa6441c826f04e2 0x1fec391847300de 0x1f9c39883410e76 0x130440a80bf0312)) (q (w 0x116419f841f0996 0x17f4022841508ba 0xb9c3eb87510186 0x1f5c3a881890fce) (w 0xc74305869280df 0x1cc445682990432 0x13940ab84cb0186 0x564395864b0e86))) (q (q (w 0x6fc4df40bf8fce 0xb9e06182990432 0x107c03780bf01bd 0x62422c80c3067e) (w 0x17f4022841508ba 0x2f42037c7d70ea2 0x2245248765160a 0x105422c83f900de)) (q (w 0x1d4402287d70bfa 0x564509869280df 0x51439881570432 0xc1c2a840bf92de) (w 0x222c4f788f08313 0xb04358894301ba 0xc76398868d0d06 0x1c941908223113d)))) (q (q (q (w 0xa6c001800f0016 0x74391803b10e6 0xa433b433f8042 0x1afc3468683067e) (w 0x1c8a19fc73100b2 0x27c5ac86770536 0x135c19f80dd0112 0xc743938ae301ea)) (q (w 0x1d0c17281890e52 0xd6421a8735017e 0x114030805f00b6 0x1cac09d806f0e6e) (w 0x8640a6876502b2 0x1f5c3a88157028a 0x4dc4af40bf8e62 0xa6c1d88b650512))) (q (q (w 0x8400e801f10e6 0x2c141f8805b0046 0x3bc10740f587f2 0x6fc39e85f90862) (w 0x2c141d080f50e46 0x17c0118021003e 0x1d940ac872b0276 0xfc41fc87d7029a)) (q (w 0x2acc39e40ef8e6e 0x27404687d90382 0x55c011802101ba 0x3bc3938737028a) (w 0x1bc10c804508be 0x1d4414c80bf0bfa 0x364413408d8fae 0x117c0778727011a))))) (q (q (q (q (w 0x1142fe8299017e 0x1cf2046c75100de 0x96c0f040bf90ee 0x209a077c021003a) (w 0x7863a8808d01a6 0xc7600e802110c5 0x14bc2ec84ff03d5 0x1a0434786dd069a)) (q (w 0x1cc40df81d9042a 0x277c18e8723017e 0x841ac84350e6a 0x55c0378737008a) (w 0x1f5c0ac872b028a 0x1d4404680d701a6 0x24ea046c1e10e4e 0x2dc25a8793075a))) (q (q (w 0x1544998104817f 0x17c02d8793023e 0x1bd2082c0bf016e 0x15a438985ad1316) (w 0x18b402c83070b6a 0x10c43058303041e 0x1cc400f85e500f2 0x150402f80230042)) (q (w 0x1542c1873b107a 0x2dc39b83f100b6 0x7ae25b874308f6 0x101c0f58b130239) (w 0x55c02f838d020a 0x3d439180b7028a 0x2fc03787370742 0x5343b2804508be)))) (q (q (q (w 0x1d443eb81590e56 0xa3205fc5fd0276 0x47c23a80f592be 0x2dc05f84a7020b) (w 0xe84046845f07e2 0x1cac3b281e10e4e 0x7c09d8159029a 0x1143eb85fd0046)) (q (w 0x23603787370ea2 0x8c00f80b70209 0x95c3c640bf87e2 0xf3c1e689910e7e) (w 0xd451b80df06d2 0xca41a289350e46 0x1f5c2fe87311276 0x14c3b2872f0ea2))) (q (q (w 0x84021410580b6 0x238c391829b086a 0x23405f81050112 0x1cdc02284350e5e) (w 0x1d441d0838300de 0x84c0eb40438fae 0x2fe01a88f91196 0x2bc03c869d1429)) (q (w 0xf3c05f8017107a 0x202c1b48365017a 0x1c8c01a88e301be 0x2dc49d8329126a) (w 0xe840218179020e 0x17f402f805b0e62 0xfe404687510fae 0x1cdc02284350e5e))))))) (q (q (q (q (q (q (w 0x4d2021c27b00de 0xbc43f38a810bee 0x10c3e0802305fa 0x1caa021c06f0e6e) (w 0x1d9c2f287290376 0x1d943a184311272 0x129c20484a508de 0x16c011801f0086)) (q (w 0x1d443eb806100be 0x1bc39b804507e2 0x13ac26080f48087 0x1cfa05fc47b0812) (w 0x13041e08a6b0caa 0x17c011801f0862 0x1c8a07ac3f10fae 0xa1c044829b11c6))) (q (q (w 0xe8407a85e5051a 0x1cbc04687510fae 0x1bc39b8045086a 0xbf43a240f58086) (w 0x238208ec5f7020b 0x29c43b280b71626 0x29ac39f86470e86 0x47421884c10782)) (q (w 0x1f5c02f8023003e 0x1d9c3a1413587e2 0x1ca458982d30eca 0x18402f805b05e2) (w 0x5e405f813482f3 0x1d443eb8023003e 0x10d439783f1011a 0x10c0378737008a)))) (q (q (q (w 0x16c07a817d0f82 0x29cc3a2404380be 0x10c42fc85f70dea 0x8c00f8a6b0982) (w 0x1b8c2c58b94817f 0x181c247873f0f1a 0x18bc31a80bf1056 0x27a4398855b15fa)) (q (w 0x1abc438872281eb 0x123c39f878d0dc6 0x18d405f882b0c0e 0x743988afd0c5e) (w 0x146209ac9e90042 0x5e6398862b1226 0x1f9c0bec5f70861 0x7c275894b0982))) (q (q (w 0x4d40bc81e18046 0x1f5c3a1827f01ea 0x10c3938ad707e2 0x1cdc02284350e5e) (w 0x3d6046875100de 0x130431c85e10861 0x7c47d8a6b08f6 0x178445241798046)) (q (w 0x8c00f86470c72 0x1e0c39441eb80be 0x40c26082670862 0x129425b84eb0eca) (w 0x5e439f81eb08f6 0x17c02d8023003e 0xfc43a887d700c2 0x1cdc02284350e5e))))) (q (q (q (q (w 0x25ec462417980de 0xe3439d83450352 0x15fc2c685870e4a 0x156c05f873f0b1e) (w 0x2343eb80f502f2 0x11421a872f07e2 0x10c393806f0e6e 0x3d64cc87c0817f)) (q (w 0x3d20bcc2e505b2 0x69c3c682e105aa 0x1d0c0f081350c56 0x9fc04c876502f2) (w 0x1c9c56b80bf0502 0xfc421a872f0086 0x1d4402287d70e62 0x10e046806f0e6e))) (q (q (w 0x1cac1d08bfd0e4d 0x1a5c37a40bf819a 0x1c8c1f085d91152 0x304c07ac31d0802) (w 0x1cfc26083d30b7a 0x197427584ef099a 0x313c325847b0e8a 0x1cdc398801f0ab6)) (q (w 0x2fc066872b06b2 0x1cc400f80f4826b 0x29d441283590e6e 0x33439584c5099a) (w 0x3d62608277017e 0x3d20bcc29b10ad 0x197439f83d3180a 0x13ac277864b0e8a)))) (q (q (q (w 0x11422f808d00de 0x1cd4066872b0bfa 0x3d63eb87510086 0x138c45589b10e79) (w 0xc3c43c41a78042 0xf0c0d384ed07a6 0x192c3a2865d0e7e 0x3d423d847d189e)) (q (w 0x1cc413b861d026a 0x117c046806f0e6e 0x33439585fd008a 0x1d440218735017e) (w 0x62439540f58fae 0x1cd407a87ad019a 0xffa07ac7510086 0x4d6011801d0d96))) (q (q (w 0xdc419488250809 0x4d41f084310bca 0x2fc011801d003e 0x13bc1e284c10916) (w 0x3d43a1848b1542 0x117c046806f0e6e 0x10c39a85fd008a 0x1c9a046c7d70ea2)) (q (w 0x10c39a808d133e 0xc344d740438ea2 0x100439184e51812 0x3343958731063a) (w 0x98c3a880bf104a 0x994393826f0bba 0x1d92046c7d70086 0x3d604b80bf9626)))))) (q (q (q (q (q (w 0x2bc49b8a9b0e85 0x22407a86790d3e 0x9bc2eb82630ea2 0x1ca4132872704e2) (w 0x1fb43eb804304da 0x16c030805f011a 0x3d614980da815f 0x2bc07a814d017d)) (q (w 0x1d443eb808d0fda 0x9b439482650e4e 0x17c02d80610086 0x100c21a87ec811b) (w 0x37401580110e5e 0x2be030805f00b6 0x27c04b80bf0fd9 0xa4c18d87d9015e))) (q (q (w 0x1f5c0468b1d061e 0x1bc39b8751008a 0x9c413785dd0bae 0x9b439482650e4e) (w 0x17c02d80610086 0x17f4525845e811b 0x1cdc2fb8263008a 0x2343f3862300de)) (q (w 0x184021826d0e52 0x1d0a04fc05f00b6 0x3343958551141e 0x1f5c04f84350e6a) (w 0x1cdc2eb8751008a 0x10e021808d00de 0x1be05a829d051d 0x2363eb83a10086)))) (q (q (q (w 0x7c074828b02f5 0x2d402f805b003a 0x129c25a838c813f 0x1e341678728815f) (w 0x17c02d890905e2 0xb444cc40bf80c2 0x2fc0a980f58eca 0x10c04f82a10e46)) (q (w 0x27e04687d70f82 0x10c05a85671631 0x20a2046c09f011a 0x71204fc021003a) (w 0x1ec5e082990696 0x1a5435c80ab000a 0x240c0ad868f0cfa 0x5c17c809f062e))) (q (q (w 0x1cc40e6828104fe 0x113439783f901a2 0x1cdc3e082fb04ca 0x1c9c02280430872) (w 0x96204fc7d7011a 0x1cc404f8723045e 0x1cbc3eb80230042 0x11421c8737089a)) (q (w 0x11e204fc0431662 0x250439f41358e62 0x208c1178b750e7a 0x1f9c01187310e0a) (w 0x4d4318860710b2 0x121c55c84930c6a 0x99413f8281002e 0x1c8c1538a8e834f))))) (q (q (q (q (w 0x4d43c681a70322 0x124c2438ab90c6a 0x113439787d70042 0x11402184390e6e) (w 0xa0413f8017013e 0x4d6046872704ca 0x14dc39f859b14a9 0x13243f385f51282)) (q (w 0x1ec14c841f039e 0x64439e869900fe 0x1c641538723045e 0x5c09a876502d6) (w 0x1cc4140827f0112 0x17c0118021003a 0x1cbc1fc80d10fae 0x10c21c8737089a))) (q (q (w 0x2343938265008a 0x4041c6407b813e 0x4d6091811f00a2 0x2ed418f40af815e) (w 0xc1c3298729108a 0x12dc4e48745023e 0x16c059816b0c96 0xd120d3c06100be)) (q (w 0xe0c25288c51756 0x6243d641e18632 0xa9c0f141e183c2 0x78439288330e46) (w 0x1134010801d020e 0x1d0c04f80450086 0x994140808900f6 0x69a046c08d0e4e)))) (q (q (q (w 0x1d0c046876505ca 0x1ee021809f00f6 0x23660686df0719 0x130c33d861512b1) (w 0x75204fc7310992 0x31c0ae8677044a 0x27c45984eb0466 0x1cec0978bd70962)) (q (w 0x2ed40548095011a 0x234c0cd87291116 0xec415386530e46 0x74398801f01d2) (w 0x1f5c030805f00b6 0xc4c314873501a2 0x1d94172804302d6 0x7d204fc72500f6))) (q (w 0x2404445847b03c6 0x7404f808901ca 0xb9439a80430042 0x27e03d80450eca) (w 0x2343a2861d1841 0x2361728b2f0c96 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,990908478737547305),(3,15717659148634093766459396),(4,2064508),(9,1787947745307435021),(24,436889300727177233),(30,4381532844222661455497714086346886),(31,8892303531561723437201),(33,123155503964281),(34,123159798931577),(37,663568504858214719061443706896),(44,1824000733125787664),(50,95668115996806),(55,959372836119945369),(60,12148170810),(61,123159597604985),(70,9335083931726184161415),(72,4612140924874262904861),(79,5132004285198489552041499135746076),(81,29017208336050307901653016),(87,4746611266537639834582609413963911),(95,6973684485616161857568),(100,10256777042040805589010),(101,1139528917520195737),(102,5704785945),(103,7969957311328122208392),(118,65288783476248604570755222),(119,132504104542343),(122,103915996061724),(124,508962287860965417),(130,17046757441),(136,139103053717532),(141,103366240927809),(142,135804115542081),(147,53332488216599),(151,58830650449961),(153,7969822189595405746312),(154,4746628597698189829906458001703047),(155,14966800539),(158,30830818484945182286618644),(161,77078318934133619248398361),(164,184663529318678545),(167,563012081063305245),(174,193137990638882247014594314256),(175,29017208250474767954706456),(176,237708063957665923211175624720),(178,77077322818980635571568726),(184,1121502422235496621),(186,869290396399902854),(188,1139516821147656361),(190,9408839394920742043798),(192,1013428127954018461),(196,16980123707),(199,26391299301411),(218,6571802793738510381642197017845764),(221,869297544567865492),(225,62129319985199),(228,136904701427880),(229,11678310503),(243,1085478024068276377),(244,508960090381090833),(246,2080579592),(250,5131994380166870519623011984121893),(256,14966554779),(259,1148483880039546905),(260,8744603470484221411469),(271,7969952793435045060756),(272,9372067517708566831302),(276,508967237810774061),(292,37782510882623969714044944),(294,869292046204256390),(295,1085464828318040198),(296,1085473624947933318),(300,1148526767771803750),(302,454892702778204165),(303,130857387614409),(313,2080579604),(314,53328394526740),(316,75566940577960761782386868),(337,9187379368149975875736),(345,614076597093131538623662129304),(348,14905536726140376105006),(349,103366643761306),(352,1805986334616305680),(353,8117540287062321045652),(356,106115556941868),(371,215423330120072092147719020560),(372,139100905971756),(377,454910294360227845),(378,59380406231075),(383,38387305887874955239497744),(384,454892702644117542),(397,436900842579345425),(401,1613958),(402,199),(403,1728646),(413,11953940565911115702281),(417,116561924391109),(418,125358017413317),(419,1080958477629136928),(422,179226167279687),(423,179227241021511),(424,179227241136199),(426,15436677319),(427,15436792007),(438,8892362091552025682118),(447,1824016129241759820),(448,1679494),(451,1794182),(452,1925254),(454,128657491853447),(455,17114832992),(457,53332622811168),(458,990910129816936596),(459,46734747738132),(462,68009936495060139323367560),(464,869298644079140961),(474,959377232891158662),(475,2555893124087361429896327982137360),(476,9298118379386583351354),(477,38085295888491165784457232),(478,1080978823225868432),(479,79),(480,1144037465621479582),(485,274854729019146898384798203934),(490,12396644407632368042000),(491,12396716465226405969936),(494,12913288357932669026334),(495,72543814291110806080848008),(503,14647120165776485146642),(506,562997787881611289),(507,119861130461395),(517,1121517267924459716),(530,68726255214637),(532,999917878962077846),(533,9408839395470833500310),(535,563000536660877337),(566,572010485097603098),(568,9076793500193768792262),(576,572010485097168925),(577,68725584339012),(579,8389353501),(589,4612068867280225058861),(590,38387933104198907553087508),(592,9408852907918848647322),(593,1053966022695166087),(600,2048763558447101680425225299312644),(616,436896998315237396),(617,12913288357382577635358),(618,13503584176538450182190),(619,46730989215763),(622,1008928926708973726),(623,1080995317913796782),(632,9408965512754617917601),(634,9298118379386583351361),(641,563017031214661709),(643,125355869315179),(645,74960485212607560323104916),(652,15838797924),(653,132506520682669),(656,1062975420369567944),(670,15369740493),(674,18777597028115513481014114180374069252),(675,68727060865116),(676,12349415559),(680,16980123774),(683,76473782422031686989750407),(691,1572923),(701,866596113275324067212341526550),(702,277331515939669833294834925612),(716,1135037413527871660),(720,508966138701799465),(722,508963387439702057),(725,13503521126143666995246),(726,13503584177088541573166),(727,9187491964736656031880),(730,1148547113099509926),(731,1139539910891774092),(732,1144046262788374702),(737,972878684850651271),(759,16712130686),(761,9187451444438664528022),(768,136903627808952),(776,56629546762275),(780,572019282264498224),(793,563009333827960900),(823,213857293451268),(824,1751958535203831884),(825,216056316706820),(826,218255339962372),(827,23575566291156192439959556),(828,220454363217924),(829,1806001730732277836),(830,1783468336479453200),(831,224852409729028),(832,1842015131635269648),(835,3252489),(836,193141617416327579002919297028),(837,3219725),(838,1751943139087859728),(839,1765453937969971216),(840,14757800630218742456338),(841,38084041298198582769467408),(842,3219733),(843,2231320101671632306830275789438992),(844,25388696716618210033680388),(845,3219781),(846,3252501),(849,3252503),(850,3350807),(851,3219739),(854,328785315336847385),(855,1787958191875989522),(858,7121289984300931063961),(859,3350821),(860,3252519),(861,3350823),(862,3219755),(866,3350833),(870,3350847),(871,1867876),(872,25390246441303525124358148),(873,3219805),(874,3252549),(875,3318085),(877,3252551),(880,33854018585815574270017582),(881,1783483732595425356),(882,16980598910),(883,1769972933713313868),(884,1837526928123871308),(887,2761029),(889,866596112242180292797012377630),(890,1884262),(892,1753174),(894,67793143081153682580200889057141964828),(900,120960574455942),(901,122105640140007374858846224),(904,990909028023566470),(906,9335178522162772082732),(907,990909029164671124),(912,8301940138067320078360),(916,837765198806908986),(918,8855464068462991482920),(921,26391030841349),(922,1736788),(936,1245208),(942,144131132672335880),(946,1277980),(947,563003284097572889),(949,314470018906865200539743010832),(950,32040297760945562395934791),(951,30831076779917153740898320),(955,833265447134036008),(956,1376296),(960,172883715272957970601425180759861584084996),(961,135802304028826),(963,37887561966790133374085594580222451860),(965,864785694038827049),(966,1409068),(967,62129588461638),(968,7859155248046590361624),(969,66498779261074249501352076),(970,3557138473),(971,29017097570010325563146249),(975,1474612),(978,572010484829044758),(979,68726658211932),(982,1523770),(984,279806488733480985623716503582),(985,14832083003),(988,225206922155171862),(992,1572928),(993,2576145826757216843095566123909150),(995,508960090381066257),(996,309517049491862671484468346884),(997,139096677548096),(999,563017031214604365),(1000,1638472),(1001,8117526774615312072845),(1002,14610384314612012662860),(1003,1835104),(1005,88521223381088),(1006,7121289984300931088537),(1007,563012082607079492),(1008,1966192),(1009,2031736),(1010,1130524467246309524),(1011,2080894),(1014,954858789118541908),(1015,35737148006417),(1016,7084401007450525270044),(1017,572010484829167641),(1018,17114603640),(1024,436896996167753753),(1025,508929300431511560),(1026,4686022492156922003472),(1027,131954549588068),(1029,53328394526728),(1031,16174817376),(1033,508960089374457885),(1035,846776247694729369),(1036,193137990749621265949394190352),(1037,277322144661395775844646109200),(1038,8389492795),(1039,9076766467046702309459),(1040,815249400431583380),(1041,32039854985043495507607556),(1043,434196),(1046,3959857172),(1047,6778429481),(1048,55528894382125),(1049,29140413947945),(1050,563003286043754525),(1051,959370086871015577),(1052,60480052051990),(1053,4612068867280225017860),(1054,959370086871089309),(1055,193140408490553001469529890820),(1056,68727664713757),(1057,9076798001594171441305),(1059,35737349365785),(1061,1139545959749345461),(1062,1121531561441165465),(1063,436900846606229533),(1064,116010826244244),(1065,1139516820946329748),(1066,9335011874132884627609),(1067,139100771778741),(1068,69827377766429),(1069,9076770979996407218326),(1070,8302007727800892760212),(1071,32039854985043496313012240),(1072,508946892819054609),(1074,959370087072440473),(1075,106115422945461),(1077,16980418604),(1078,7121222428107295891592),(1081,7121258459103539544200),(1082,436895897662758932),(1085,68010047216041584393093256),(1086,1876102),(1087,38387305919409498479771664),(1088,193134666092896322832275021840),(1089,454889953663721480),(1090,972888031773270150),(1091,102264782463000),(1092,56631627382820),(1093,3557064724),(1094,15369568341),(1095,68725986992148),(1096,8389361723),(1097,69827377799213),(1098,8523368657784919367830),(1099,1139511872942653613),(1100,8892235966570518880409),(1101,5132016670342313305401236894490772),(1103,737829794609565677363315097612),(1104,65289853292827638014066824),(1105,68010047053911997807755400),(1107,102265856204840),(1109,572019282331623504),(1110,8389361715),(1111,68009493651589786521206920),(1112,5704687621),(1113,51682885672982),(1115,61030076817476),(1116,508966136890007597),(1117,8523849836),(1118,508966138030718993),(1119,508966138030858257),(1120,59380540940324),(1121,3959857188),(1122,1139531116543770772),(1123,68727664943205),(1125,56627600588808),(1126,56628070391844),(1127,8389492835),(1128,4169401049959085973529),(1130,508963389520060457),(1131,67627213692964),(1132,563009333827960868),(1133,328785314464317460),(1134,8707786543530669088925),(1135,8117414157133615824917),(1138,3578997135614385790996),(1139,454914145604149268),(1140,62126769381408),(1141,454910296172298260),(1142,508963389520060452),(1143,3726679198787327729684),(1145,486444290798067748),(1147,486445391383535689),(1148,328789163828871193),(1149,508960090381426720),(1150,3579051196402905620505),(1151,869298094323679401),(1153,53330676416541),(1154,7859159753297432559773),(1155,7859159753297432559769),(1156,35737148137504),(1157,9999654962),(1158,572019281996062790),(1159,508960088569258013),(1162,1787984580960362514),(1163,53332018634781),(1164,508960089106317320),(1165,55528894308372),(1166,23575750736076182955098116),(1167,434212),(1168,67626139820052),(1169,671105070465196114),(1170,31133492715770148257153028),(1171,8523364146487770816665),(1172,869295895300251796),(1173,7969952814327645249689),(1174,116011094679700),(1175,436889300727308305),(1176,3557081110),(1177,102816485318804),(1178,869298094323605652),(1180,68725986779165),(1186,53332421566534),(1187,16040427691),(1188,68725651185684),(1189,8523849820),(1190,508966138030923824),(1191,47834460635158),(1192,67626139820100),(1193,68725651447876),(1194,563012082338209821),(1195,1220661),(1197,50583374045252),(1198,96768365756455),(1200,1071983719337214118),(1202,3763523139640452431888),(1203,29319919527919614859747397),(1204,454914145604149284),(1205,16040943845),(1206,69827377856604),(1207,68725986992187),(1208,986391685037965469),(1209,3726625148993387438105),(1210,59380406329380),(1211,563017030879158357),(1212,1148555360443678815),(1214,463918593730748441),(1215,215512802508816),(1216,92368976781365),(1217,70730610029136197289484436),(1218,51682885648409),(1219,51682885672985),(1220,68725651447828),(1221,60480052568105),(1222,572019281996062758),(1223,24741763375112),(1225,508966136889843753),(1226,486445391383207977),(1227,122602056810528),(1228,1523777),(1229,34156065550755547924774942),(1230,4169419070954866581540),(1232,138550948364353),(1233,103366442524693),(1234,16980582464),(1235,50583239565331),(1236,8389353557),(1237,184668477859241989),(1238,18777556473199826639728423307709718532),(1241,309519166071412811203846193198),(1242,32040113316027771239383056),(1243,123708011241596),(1244,56631627399206),(1245,56631627399209),(1246,549493036850831410),(1247,3763460089245669244944),(1248,4169401056556357263389),(1249,137455463710854),(1250,118781131196211020866109476),(1251,15053020599040051159118),(1253,30528955996468540493701161),(1254,436896998315434013),(1255,436895898602283033),(1256,572024230268117079),(1257,53330676416537),(1258,46733808017427),(1259,277330608654923736974124187664),(1260,139104126631980),(1262,9408947486809692741830),(1263,53332421550100),(1264,62129588445220),(1265,572024230469492830),(1266,14610330273066020192334),(1267,18777434771313053262932124836527620100),(1268,3556974611),(1269,15973802119),(1270,38387564173822132501422109),(1272,8456634464),(1273,52232909922324),(1274,105784551419031454325391380),(1275,3615787041520936583203),(1276,216195324249841672),(1277,237708063367347596503801888792),(1278,76471494881641461646311452),(1279,9076798001593969721415),(1280,3911115109377417396240),(1281,30529029805962833669799940),(1282,463918595072901142),(1283,59380809375812),(1284,68725181472797),(1285,61026049794084),(1286,17114734688),(1287,68727664812117),(1288,6936791021106028027912),(1289,69827377766485),(1290,217708537274384),(1291,4612235519711112863829),(1292,549500184615862322),(1294,386269332112014665571836854288),(1295,486444291267928132),(1296,486444291267928137),(1297,56628070391816),(1298,68726725320772),(1299,4612194980717128228937),(1300,7121294495048188510236),(1302,959369537115234457),(1303,9777152703221035737092),(1304,26374201348),(1306,3557007385),(1307,184665178854596613),(1308,7969930299079226622021),(1309,38387305919409498479984711),(1310,102816686710957),(1311,215510050996295),(1312,436900847076057105),(1313,75565907375628005150113950),(1314,7859258841836089974932),(1315,564565947767651419570452988041),(1316,436896994557108244),(1318,2292167330482291972012714854842372),(1319,572018182081609760),(1320,572017632325853267),(1321,508967237810921517),(1322,508967237542551600),(1323,495452590436966473),(1324,4612194981816908029993),(1325,69826371108955),(1326,1139531116745236628),(1328,2069055869455262977641776607903760),(1329,38387933023129164310626320),(1330,14647169698224553762867),(1331,51682885673030),(1332,9076770979996205891736),(1333,508960090515644448),(1334,534852968530387144605004767330),(1337,4685981960860659884105),(1338,38387564236874176417480720),(1339,8389533803),(1340,990909030103941189),(1341,252568180981036273154440478736),(1342,563012082606710820),(1343,972894631594459229),(1344,17114816570),(1345,1967586869847340681245629293510674),(1346,53330676359185),(1347,32040113293504825300361264),(1348,14610384323408709820494),(1350,8389402715),(1352,563012081197359145),(1353,382819713698390024),(1354,1769961385082691605),(1355,14499523666597409636360),(1356,136904701427878),(1358,463918596079820825),(1359,23575935257568912141918217),(1361,463918595274252313),(1362,68726255288365),(1363,436900846605951005),(1364,8389484589),(1365,53332622319625),(1366,982955524242509267462617489412),(1367,62129654865929),(1368,1085473625216458918),(1370,139100368830522),(1371,55529901039652),(1373,30528254876060956382961680),(1374,572010485097562141),(1375,68726724927524),(1376,68726255165485),(1377,508960090515800137),(1378,6778429485),(1379,486444290798026772),(1380,59380406329389),(1381,8389484645),(1382,119987843176823533661790212),(1384,4612194980716792684564),(1385,4685981958111478079561),(1386,562997787881611284),(1388,47830903496724),(1389,103915996815404),(1390,828761848849604761),(1391,16711024704),(1392,2576145824641338341285495719575568),(1394,102816686710932),(1395,103916399665180),(1396,486445391383273517),(1397,508963389520125997),(1398,69827377872990),(1399,436889300592893960),(1400,14610384323408374276174),(1401,463926292795432998),(1402,436900845800628241),(1403,436899746289295377),(1404,103366442524730),(1405,999917878962077875),(1406,68726725288027),(1407,6936791021106028027926),(1408,62129655119919),(1409,99516339626008),(1410,99516339626068),(1411,454916894383251476),(1412,37781809897341969227915293),(1413,328785314934104086),(1414,314474552637028741923312222224),(1415,68726725288013),(1416,68726255525965),(1417,117110539198621),(1418,103366643851412),(1419,3579019666808272789524),(1420,103366240927802),(1421,436871705521209361),(1422,69827176415279),(1423,8117526766917590098068),(1424,486444290798067732),(1426,314470926228558833153955430425),(1427,314470926044037348120745877545),(1428,50583239335955),(1429,454910294360268805),(1432,2080960),(1433,846779546632364180),(1434,563012082606833700),(1435,1769961386357833749),(1436,328789163828887577),(1437,1771072099553774870551),(1438,508960088569225245),(1439,68726725288021),(1440,1080987070368391303),(1441,2550341651),(1442,8117414157133011845148),(1443,32040113293504825300361261),(1444,2072825),(1445,27490341003283),(1446,106115422920873),(1447,454892702174330888),(1448,3800470679781976096791),(1449,563005485268770889),(1450,15089873544343584096289),(1451,193140408490507962174721302532),(1452,1139513522411446420),(1453,62127776071727),(1454,117108257234972),(1455,262473817026211143488928784402),(1456,106115020071065),(1457,454914145604223049),(1459,1139540462862295213),(1460,4685981958111276752918),(1461,7121289990348714778777),(1462,7859182273494592667801),(1463,869298094323679385),(1464,18777394186684689452473843424472219664),(1465,4612194980717128228884),(1466,68727060668445),(1467,563012082607071317),(1468,68727060734029),(1469,9187478466035421749398),(1470,463922444504809545),(1471,508966138030661649),(1473,990910679707459718),(1474,1393944955634461165888939638461612006440058884),(1475,16845856894),(1476,15053110669932885622814),(1477,436884899660742664),(1478,68727060521005),(1479,16711950401),(1480,1108004270019068039),(1483,1053968221517553861),(1484,121510330073116),(1485,995357646566006816),(1486,106113677860892),(1487,4169459609948582846505),(1488,524947030216845904905967476884),(1489,140203706245335),(1490,116556756394081),(1491,314473646348532946167048912972),(1492,125357748953229),(1494,218256615219229),(1495,14610172622886114959389),(1496,139101174472732),(1498,9335038892430503157908),(1499,7969952806080301179015),(1500,3579091715055656665105),(1501,436900847076089929),(1502,136903761535060),(1503,842274297536028825),(1505,14462814868921438257198),(1506,53332622581777),(1507,32946327961800136819097604),(1508,3579091739247999885385),(1509,3579091715055656681489),(1510,51682885648415),(1511,1139548158436941981),(1513,572019281996005414),(1514,4685936919365418369062),(1516,1572991),(1517,9261296970277437530260),(1518,5704687645),(1519,463926292795433001),(1521,79791760641907464358526992),(1522,1121499673456222356),(1523,10256772556582583205911),(1525,250091091644622531142235602948),(1526,454910295165779973),(1527,436899744678412305),(1528,4169419077551936512045),(1529,99516071190556),(1532,23576746891789057713651721),(1533,309514329593235979306726178861),(1534,5704687641),(1536,9335178522163913654445),(1543,60480052543535),(1544,454899299512557576),(1546,101167216934956),(1547,414377897445457925),(1548,2080833),(1549,1040449),(1551,463922444504834121),(1552,1523839),(1553,563017030409297997),(1556,62126769283089),(1558,5704687635),(1559,139103053717600),(1560,86321931657268),(1561,14647039075689861029892),(1562,68916741670850389626757268),(1563,35736879603729),(1564,846777897163399252),(1565,117110136283164),(1567,51683154124822),(1569,959369537316626589),(1571,959370087072440477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69e010801d10d9 0x7860ea806d03ad 0x1cec0d3882f0e45 0x27c3b28043011a) (w 0x30c414e80e8811b 0x5ac00e801f0e4e 0x1e342c98520813f 0x7d40cd873b0972)) (q (w 0xb9403d87231302 0x22444580450882 0x3a40f18043013e 0x5ac010801d003e) (w 0x258439e41eb8086 0x29540df859b03eb 0x1c940cd823503aa 0x8432e873f1136))) (q (q (w 0x394172816b0046 0xa9c39189cb0e76 0x1cc404f87d703d6 0x1104397807b0e6a) (w 0x23439b8043008a 0x2363b28043013e 0x16dc0f881190575 0x12e41c685670e52)) (q (w 0x18402f805b0952 0x16145b340e585da 0x159c3948bb5071a 0xbb4072812300a2) (w 0x146030805f00b6 0x9fc17d82f91505 0x9940288725185a 0x1cd439882a10e4e)))) (q (q (q (w 0x3a43eb87c100f6 0x146021801d003e 0x14415782eb0235 0x10c00e801f01d2) (w 0xaea028c5fd0f82 0x16140f88b67022e 0x82409040e585da 0xe3425481010c72)) (q (w 0xbc43948bcf01ca 0x185c030805f00b6 0xbb402887c11662 0x30b4541827e81cb) (w 0x1ca45ac872704ca 0x1c9417882f905f6 0x1cc402880e701ca 0x114030805f00b6))) (q (q (w 0x1d9403d87350086 0x14604687d70f82 0x14402189571861 0x265c21840518eca) (w 0x1cd42458952811b 0x2fba072c7d700f6 0x2a1c42f8117862a 0x26a431a86070732)) (q (w 0xbe417d80e5141e 0x1d0c24587310f82 0x1f5c03d873500a2 0x69c35787228233) (w 0x181c1cc878d0dc6 0x26a431a827f1076 0x1cc44588a0f12a6 0x1d0c24589a704ca))))) (q (q (q (q (w 0x46404f87d700a2 0x1ec39a80430eca 0x179409d808c80a3 0xb7c14e828901d2) (w 0x22405383e10e4e 0x256c39b887507fe 0x7400f80e50e86 0x14424680430046)) (q (w 0x23603d87350fae 0x17dc1ff881f109d 0x1f04598895b0e6e 0x1234011801f011a) (w 0x1ec39a87d700a2 0xf8c0be8736811b 0x396011801f07c2 0x4662fb892d0861))) (q (q (w 0x115a08dc023003e 0x1c8c05f811b06e2 0x100404480e90542 0x13bc26083c501ca) (w 0x245c0a98727109e 0x7c3e08b3102f6 0x17c02d8023003a 0x41c02180450bfa)) (q (w 0x1cd43eb8051091a 0x116046832900f6 0x1141d08b6f0085 0x6243a140438fae) (w 0x10c03c8939011b 0x10e02287d700a2 0x1440218bdd0e4d 0x26da021c07b0e6a)))) (q (q (q (w 0x26da022c04307ea 0xa74074808915aa 0x10c0bb801d003e 0x14e2022c0450e3e) (w 0xcbc39e873b12d6 0x1460118021153a 0x1cbc1b884f306e5 0x128c4ad832900a2)) (q (w 0x10c011801d08f6 0x1143b2809f0ea2 0x24cc3c6405184f6 0x167c2d1876c80f7) (w 0x149c2ef40bf8e62 0x1b9a072c8390522 0x14e436c85b90a82 0x2fc072873d069e))) (q (q (w 0x84398863b0c0a 0x1cfc06180610046 0x261c26783e30842 0x1814332873f0f9e) (w 0x1d44061865f0e86 0x1143b2827b013e 0x237c46d40bf8086 0x23fc1de8723074e)) (q (w 0x2fc1ac845b09ee 0x16c18380790cca 0x5cc20a83f90bfa 0x30c02889870982) (w 0x1d9413d809f0ea2 0x1f9a022c043008a 0x10c02280518cae 0x7c58188ae808b)))))) (q (q (q (q (q (w 0x28e204fc71f003a 0x126439f895307b2 0x114404f8765029e 0x1c7c011801d0e62) (w 0x2c24391409f819a 0xcbc195857d102e 0x254c4d486350c0e 0x53c420849900f2)) (q (w 0x33438f87311412 0x2fe021809f0e5e 0x1f04021809f1119 0x1cec5ef82588237) (w 0x1cbc01180210236 0x3a41508723013e 0x7400f804302da 0x1c7c05f87651606))) (q (q (w 0x1f9c02287c1019a 0x2fe02287c11836 0x1d0c02186490fcd 0x1143e08c1b017e) (w 0x2fe1698998808b 0x15f458488210e45 0x256c31a832f0656 0x126403c86070112)) (q (w 0x28240a7884115aa 0x27c39789a90e62 0x33438f80bf0e86 0x11407a8043008a) (w 0x1d0c5048764813f 0xb1c16f82dd0f5a 0x116022809f0e56 0x3c2046ca090119)))) (q (q (q (w 0x7c21e8177053a 0x2e40dd409f803a 0x1ca403c83f9020e 0x17c02d8061011a) (w 0x10c0228737013e 0x1cfc2d181f4811b 0x1cdc01180210cca 0x1274320859b008a)) (q (w 0x23402184e10e62 0x171205fc4c1013f 0x1b9c160855f07a2 0xc344fa86ff0e06) (w 0x1cfc2d187cf0262 0x10c27087310cca 0x19942dc40f593e6 0x179c29f8a430ab2))) (q (q (w 0x3d439e85f90862 0x10a421d872f013e 0x197c4b88743017e 0x8400f872900f2) (w 0x18402f805b0046 0x1d9416e80450e6e 0x1384398849d0c76 0x1cac183808d0086)) (q (w 0x27e395804300a2 0x7c3f384d90231 0x2fe16e87370046 0x22405f8b151841) (w 0x2343b282dd013e 0x23602180450e56 0x10f421484d90209 0x1cdc04680cd0e3e))))) (q (q (q (q (w 0x10c011801f008a 0xfc408e8b90808b 0x17c02287ed0866 0x236021805b00c2) (w 0xc1c39482c70f05 0x8043a2808d0e56 0x10cc5c884290bee 0x8c00f818107e2)) (q (w 0x17c02287ed0086 0x1cfa046c05b00c2 0x14fc37a89e30cca 0x27e01180210f06) (w 0x5cc58287d30f25 0x1894081838d095e 0x17c3f685e708ee 0x17ea05fc05b00c2))) (q (q (w 0x40c1f985ed13d6 0x166c04f80bf1626 0x1ca403c8641058e 0x17f43a283070c0a) (w 0x17c02287ed0086 0x27e046805b00c2 0xa6c3a8897d0e45 0x195c02140bf853a)) (q (w 0x5dc14e839c81eb 0x10c32b809e8207 0xc1c07a87e6813f 0xd408580de81eb) (w 0x2ac4397872311b6 0x15dc39f873b06da 0x30c01180210ae2 0x1143f681030ea2)))) (q (q (q (w 0x10c02d806100be 0x42e0468737003a 0x176c54f821d0a59 0x37413980bf037e) (w 0x28f44998089027a 0x40c3a880c30e62 0x18402f80450fda 0x23439b804300b6)) (q (w 0x7401088730e46 0x18c4317810b0f1a 0x16c03080f50e52 0x1c1a05fc76500be) (w 0x8641ee83110d9a 0x181423482990262 0x138407a80bf0bae 0x1fb408187510186))) (q (q (w 0x16c030805f008a 0x23439b801d0086 0x1ca204fc72b013e 0x1143f6809f1626) (w 0x27e02d806100be 0x1cac04f830700a1 0x3084372409f8086 0x1cac04f89b6817f)) (q (w 0x52c57f409f8086 0x18742ab80f58eca 0x20f43f6410385a6 0x3d402d806100be) (w 0x1cdc06182f100f2 0x3d6022809f011a 0xbe43f782fd076d 0x3d416782fb0e4a))))))) (q (q (q (q (q (q (w 0x1ca403c81030e86 0x10c27080c305e2 0x18402f80450fda 0x27c046873700b6) (w 0x3d602f821e811b 0x3ac09d890900f5 0x1c8c04f801d003e 0x2d40218449176e)) (q (w 0x1143f6808d0e3e 0x266402d806100be 0x7c4514045813e 0x144395408d803a) (w 0x10c3d682f1060e 0x1c7c224887a813f 0x7c05380990fda 0x18402f805b003a))) (q (q (w 0x112404641038112 0x290c2f5885c8217 0xeb41c6805503e2 0x17c02d84130fca) (w 0x12bc08f81010246 0x40c3b282cb02e6 0x1cc0b041198112 0xd406f81ed06d2)) (q (w 0xca43c385050362 0x18940f88a430e2e 0x17c39881f7015e 0x12bc08f810109c2) (w 0x111439782cb02e6 0x5fc33786b30432 0x10cc39b80c30532 0x9fc00b809f0232)))) (q (q (q (w 0x1d94085875113d2 0xa04044872b0206 0x114393804304ca 0x1c5c5ed8a42815f) (w 0xe141d6873b03e6 0x2bc39280551062 0x12bc08f81230202 0x224030805f00b6)) (q (w 0x40c3b282cb02e6 0x11439382650502 0x15604f872b0086 0x26a453b8b790dc5) (w 0x1cc439f889b0e86 0x1e345d0851b0e6a 0x20bc41986af0e76 0x1c8407482a70e46))) (q (q (w 0x1cd45fe8c2d0e3e 0x1d940b982cb00aa 0xa0413f80890206 0x994021801d003e) (w 0x1cac04f80450e4e 0x1124059808c80ab 0xaec2ac838c811b 0x13c42f5840d0956)) (q (w 0x12843118783057e 0x251c16b8742815f 0x1cec16284f10122 0x10345cb85eb0bc6) (w 0x188c1c684ab0826 0xc4c2e182af039a 0x3d405784a10bfa 0x112400e801f01d6))))) (q (q (q (q (w 0x2f743f680990e3e 0x1f9c02d806100be 0xa04044873105fa 0x1c9c13280550eca) (w 0x246021809f008a 0x15542d8820d068d 0x88c17e87e70ab2 0x1124075813b062e)) (q (w 0x18402f8bdd0fda 0x7400f80890086 0x99414080990e3e 0x15402287270eca) (w 0x16c048838500a6 0x7c425682ee80a7 0x17942f182c5081a 0x2bc048805309e2))) (q (q (w 0x188c22480eb01ea 0x2643f387ed0e3e 0xa0417e8bdd0112 0x16c00e801f0eca) (w 0x994021806100be 0xc4c04f80450e4e 0x2a8c391405380aa 0xac422281dd0e5e)) (q (w 0x74046885d0ea2 0x90c2d640918042 0x2ab4298870f0cfa 0x1cbc1a5894f052e) (w 0x24439a8bfd0e42 0xc5c17c82fb0446 0xc4c02185fd0e62 0x224029810700aa)))) (q (q (q (w 0x994140827f002e 0xd9a048c0450e4e 0x4ac17c879702be 0x1c843978c1f0696) (w 0x10c270873117fa 0x224029810700aa 0x11439382650502 0x55417c8880815f)) (q (w 0x1fb4046875105f6 0x1cc413f8091015e 0x10c030805f00b6 0x154022872704ca) (w 0x17dc39b809180a6 0x15ea057c63b0bc6 0x14a433980e50dfe 0xbec14c84210382))) (q (q (w 0x2343a880c313d2 0x24400b83e107ee 0x19243a1828104fe 0x1c9c132804309c2) (w 0xe2c0298055008a 0x16d437a863b0a82 0x23620a80230042 0x10a45fe843d0e3d)) (q (w 0x1cdc4ee84d90e6a 0x16d437a80af011a 0x10c0118021003e 0x4142a080450e4e) (w 0x1ee4391408d80aa 0x88c0b281dd0186 0x5b418b87510562 0x8400e801f0276)))))) (q (q (q (q (q (w 0x9fc18985fd00c2 0x14c17e87e704ca 0x11439380550086 0x2be16a81348123) (w 0x20ec38f810b0fd9 0x16c39887430286 0x1c94419806100be 0x244057864904ca)) (q (w 0xbf404480170fce 0x234251828104fe 0x99404f805500a6 0x10e02180450e4e) (w 0x116021864d0e81 0x81c38f82ad03c5 0x740e680ef0f82 0x14e02187410042))) (q (q (w 0x115402ac0cd0ea1 0x8454c408d8e6a 0x24602187410046 0x1143a282fd15bd) (w 0x27e2dd80430e82 0x3bc02981050f81 0x2be0df898c80a7 0xf045698b7b0e6d)) (q (w 0x7400f85af0fae 0x10c3a0805f0046 0x2bc28c40e58e8a 0x8c01085390dea) (w 0x1841c285b90e8a 0x18b2057c09f0e7e 0x1d9430285690926 0x3c45a4816b0e86)))) (q (q (q (w 0x742d787d70556 0x3be0218741003e 0x10c3a08651015d 0x3d60b8878c815f) (w 0x40602186510e81 0xbf43f386231331 0x190c3f341038f82 0x1f0417e85ef020b)) (q (w 0x17c26e80430e82 0x114c0e484df0206 0x1d0403080230886 0x10c0e683850706) (w 0x2cf446e87648207 0xbc4394864f0fae 0x98402f87950f1a 0xbf43f381cd00b6))) (q (q (w 0x1c9c03080430e82 0x27c39f80af0f82 0x170c581817a8217 0x42c32782a501e2) (w 0x7400f871f0206 0x27c3a0805f00b6 0x2bc3e082fd0fce 0x30c5c540f18086)) (q (w 0x40c32787388207 0x8c00f885b0e6e 0xd417e85ef0fce 0x3c406687ed0e5e) (w 0x18402f80af0f82 0x42e021874100b6 0x10dc3eb81030e6d 0x1fb40218741088e))))) (q (q (q (q (w 0x16c030805f019a 0x1cbc07880350216 0xdca078c0af0f82 0x3343f6833d0896) (w 0x17c02d8023003a 0x42e021874100c2 0x42c38f84551681 0x1fd402187410f82)) (q (w 0x1f0417e87e701e2 0x27e04f8043015e 0x2be0218b8f0e81 0x1d0405786630e55) (w 0xaa42a440af8086 0x10c3a0809f0e46 0x1d0415481e281e3 0x42e010801d0086))) (q (q (w 0x112c04641198e46 0x16c011801d07be 0x1f9a046c0430e82 0x46e02182fd040e) (w 0x10c3a082ad0a91 0x1f0408d871f023b 0x27c39180f10243 0x3c607286f4813f)) (q (w 0x2d243a288590e85 0x10c3a087d70ca2 0x11459e873e8247 0x1d9409187c11662) (w 0x1d0422784130166 0x27c1d583af0086 0x48e08e87230fae 0x156c1e6823f0b99)))) (q (q (q (w 0x1f9c022873f013e 0xdba022c7c105fa 0x1d04011801d08aa 0x27c1d283ab0086) (w 0x884077873a8257 0x8c2dd80e50e7a 0x1d1439780430e82 0xc4c1c18adf0202)) (q (w 0x1c8c095872f008a 0x10c3a087d7023a 0x122c5b140e58e3e 0x16243a1873b01df) (w 0x3c209ac09f0b1a 0x4d439f81010392 0x394221873707c6 0x1cd4095872f008a))) (q (q (w 0x1c7c08e87230246 0xe0c02187410046 0x2a4439140458fae 0x122c21787270546) (w 0x16442ca87430e4a 0x27c02187410042 0xf34022835901a2 0x17544bb40218fae)) (q (w 0x39639d855b01de 0x1d0406686590e55 0x8407287430086 0x8604f87d7008a) (w 0x1d9414f80891251 0x122c47e872711ce 0x1c8c3a1873b12e6 0x1cfc029858d0b12)))))))) (q (q (q (q (q (q (q (w 0x1d04066872b0042 0x1143eb809f0086 0x1bd455181188043 0xeac20587370122) (w 0x843f6809f075e 0x1d0402d806100be 0x40a029c0450086 0x14c3e0811b006a)) (q (w 0x843f6840b0e6e 0x1d04030805f00b6 0x27c1d583af0086 0x1cba010c0450fae) (w 0x8c00e802106e2 0x2bc04f83a50756 0x11629183548043 0x1bd2029c52306ad))) (q (q (w 0x14d437a409f8b66 0x3be29b86f481cb 0x1bd2078c5390de9 0x17e437a41018be2) (w 0x4662fa86f48207 0x1bd208dc3530de9 0x71c37a411d8a66 0x4ae44a86f48247)) (q (w 0x1bd209ac25f0de9 0x24437a413d924e 0x10e02187408123 0xbf43f3864d0119) (w 0x2d020a7c0af0086 0x1fcc3a84155815e 0x55421f84550df2 0x1f0432886610fce)))) (q (q (q (w 0x2bc3eb8043029e 0x16c030805f0fda 0x145c2ad8a72829f 0x2b7c51386cf0122) (w 0x2405787d70626 0x10c32887e70cb2 0x246569809082ab 0x110c21484c109d1)) (q (w 0x1d440218023003e 0xf34004848b019a 0x57e3e080af0fae 0x3ac0b0c13b11f5) (w 0x2bc3eb801d003e 0x2bc49187d681d7 0x58407441658012 0xf8c0b280eb0bfe))) (q (q (w 0x1f84245815f0df2 0x1d44322864d0012 0x1f0417e80cd0fce 0x53c3e8834302aa) (w 0x16c00e801f0fda 0x10c010806100be 0x2282010c0af0fae 0x5643b28751089e)) (q (w 0x7400f813b02a6 0xc5c05787d70086 0x17e3bc8021047e 0x8c00f84370be5) (w 0x166c078401f8086 0x194404887e680c3 0x2bc3eb805f0f82 0x8400f86f90086))))) (q (q (q (q (w 0x2b7c3268c18803f 0x7c021805f8fc2 0x193404687c0803f 0x1f4405787e70ca2) (w 0xf7a046c043003e 0x16c011801d0cc2 0x10c00f87d10896 0xbf43e080af0042)) (q (w 0x734090401d811a 0x7600e810b003a 0x22404c8b990e11 0xefc58b401f803a) (w 0x33439a8629003e 0x192460c401f8f82 0x1e7c3e0801f0fae 0x863258566803f))) (q (q (w 0xa043cf40238f5a 0x98c028856700f2 0x255c3cf40438112 0x1d440668735016e) (w 0x17dc56c86f880a3 0x1443b2814b1386 0x10c04487e71502 0x1be2021c01d0ea2)) (q (w 0x17dc3eb87651492 0x212c0448043160a 0xc9c0118709056e 0x33439a87e701a2) (w 0xbc407e4023803a 0x43c06d808108d6 0x1d434786a70222 0x4c418b821509de)))) (q (q (q (w 0x30bc0ac847b09d6 0xbf4189801f0046 0x8e1df80cd0e6a 0xc4c00f82f11569) (w 0x7c0448022803f 0x6fc4998142803f 0x1be406188ad0532 0x1e44e185f70232)) (q (w 0x1c2423d8a810012 0x743d680cd0e6a 0x15dc4178b848047 0x18242ad851f0d9e) (w 0x18c431a809d0c0e 0x1e7c4a4891f13d2 0xc8c384847b0046 0x1f9c0668735077e))) (q (q (w 0x8e00e801f0012 0x20b458b80430fad 0x1c2406883bf0112 0x11ec066873505fa) (w 0x22440114051803a 0x14417e89490112 0x1c243d9802280a3 0x7417e80cd0e6a)) (q (w 0x1f5c17880428047 0x8c58287650ece 0x1443cf80cd01a2 0x7c004402385fa) (w 0x10d4213401f8046 0x133409484ea8047 0x1461a686108087 0x19202dc4930c69)))))) (q (q (q (q (q (w 0x741284065803a 0x23600e83868103 0xc9a048c01d0701 0x741c4409d803a) (w 0x3a600e8322815f 0x93a075c01d0e21 0x74126410b803a 0xf600e803c821f)) (q (w 0xed2090c01d02e9 0x743844143803a 0x53e00e88848297 0x2e0a0aac01d10f9) (w 0x14a4078401d803a 0x1b45ab40f18692 0x4b44668b4f042a 0x1b60df82650532))) (q (q (w 0x280a096c0b50729 0x29a20afc9d50152 0x5861f8811b0206 0x21920b2c4350255) (w 0xe8c1bb416d854a 0x8742d641718752 0xcdc37783d482e7 0xb7448241758722)) (q (w 0x3a420741778536 0x60623d814a82fb 0x66e2b481a3157d 0x2224465835d1375) (w 0x6c65af857c834f 0x1d440ddc01f0f81 0x71e16686388383 0x1f5a0e4c6471661)))) (q (q (q (w 0x195c3eb41e38cbe 0x7c633187d683d7 0x1f5a0f9c65b0fad 0x12bc3eb41f58892) (w 0x81e1ec87d68403 0x1f5a104c4510fad 0x13841e0420d89ee 0x84e270866a841f)) (q (w 0x12ea10fc4e108b9 0x138425e422189c2 0x8be27084be844b 0x115a0bdc4e102f5) (w 0x1384333423389c2 0x93e2708668849b 0x2b220e4c65d0391 0x85458042518ada))) (q (q (w 0x966074841284af 0x1e3a011c11b0045 0x1bfc36d86e7069a 0x46e26983bf0e02) (w 0x97e3e080b100a9 0x9862ed82950a5d 0x2472131c3bf107d 0xefc4924267877e)) (q (w 0x9ee1df867c84e7 0x1a32143c3bf0dc5 0xefc02c428b877e 0xa361df868e80b3) (w 0x1a02148c3bf0581 0xefc3744295877e 0xab61df86e68547 0x19c2157c3bf0cf5))))) (q (q (q (q (w 0xefc1bf42b1877e 0xb161df89c48583 0x2852166c3bf12fd 0xefc3e142d1877e) (w 0xb661df89ac85a7 0x2932177c3bf0d2d 0xefc3494311877e 0x9261df82488633)) (q (w 0x1a2218ec3bf150d 0xefc33b431f877e 0xc9e1df8a888647 0x2bc2195c3bf138d) (w 0xefc586433d877e 0xd061df8818867f 0x279a1a1c3bf153d 0xefc5d74347877e))) (q (q (w 0x5761df815c86a7 0x280a1aac3bf16a9 0xefc5314357877e 0xdb61df8bfa86cb) (w 0x206a1b7c3bf168d 0xefc5414373877e 0xe061df8aba86ff 0xbfa1c1c3bf17f1)) (q (w 0xefc5f542ff877e 0xe1e1df8822870b 0x275a1c4c3bf0961 0xefc3b5438b877e) (w 0xe761df87b0871b 0x1f221d0c3bf13c9 0xefc5b843a3877e 0xe9e1df89b2874b)))) (q (q (q (w 0x27b21d6c3bf13f5 0xefc03643af877e 0x57e1df815e80db 0x6c21d8c3bf0935) (w 0xefc3ea41b1877e 0x33e1ca80ce8767 0xea1cac69b066d 0x1b5414343b5945e)) (q (w 0x24d21dec337076f 0xfc401143bf85be 0x1fc14040238206 0x2454284826b0bbe) (w 0x81e10383748503 0x1bda1bac5771181 0x23621e0c49f0562 0x2c1405c43c38ad2))) (q (q (w 0x441b0817487a3 0x76c28a85cd155e 0x5d62b6819f046a 0x4419b869b0599) (w 0x14541e683c907a6 0x15b40ba85cd03b6 0x1c4a1ecc235033e 0x4426a83370dae)) (q (w 0x4bc28a83cd0792 0x17342e381db1416 0x8d40cf856d02ea 0x6cc07743dd91aa) (w 0x9fc1d881b081df 0x18d445686070732 0x30b44d4863112a6 0x6c00c82848363))))))) (q (q (q (q (q (q (w 0xf7e1568bc28763 0x19fc24284970545 0x13f400b809307fe 0x2c8428a8a070bb2) (w 0x29b21f9c32f0a1e 0x2b1a1fac3c50b7a 0x4742e843f78ad2 0x99c5498322823b)) (q (w 0x75c1168241036e 0x2802201c80b03b6 0x23c1cb89df04ea 0xbc401439787ce) (w 0x99c54b828c880b 0x7640c9822d080f 0x1014595880b0806 0x13ac09883428807))) (q (q (w 0x35406c83890532 0x2c1c13a839c81b3 0x27841cb80d913be 0x1014595822d03a6) (w 0x15142e340d98806 0xffa16cc2d90b9a 0xb641f2847d01f2 0x2d0c33a840504f6)) (q (w 0x2cac06c81d50326 0x6960d289aa81b3 0xd5c0c9826f13ed 0x1b6c02842d98cea) (w 0x30c060827b04ce 0x2adc53283b280a3 0x30655f856304fe 0x2f1211ec23d1445)))) (q (q (q (w 0x13245e583438992 0x27440d9806086af 0xe5e03984e880c3 0x19e033806909d9) (w 0x1d42034c1b301e1 0x3c639a83bf016a 0xece020844d01e5 0x1f04201c65d0fc1)) (q (w 0x102e0aa87ba8813 0x103e5b4829717a5 0x102617e84c90812 0x2742207c4c9081d) (w 0x2f5220bc5d30a4a 0x105c20e442196a2 0xa62214c4c90bb2 0xa4c20f44218842))) (q (q (w 0x10a421082938bba 0xd24030442f837e 0x107c21182990baa 0x102426480c30526) (w 0x10ce24f84ea80c3 0x11c102443782ba 0x1b4c360824b086e 0xd0c166828b0646)) (q (w 0xbf4264838303b6 0x2ee2023c30d061e 0x11a0edc4c90686 0x26fc2d5837b0a9e) (w 0x17541f583e913a2 0xa5c459841f0846 0x1c4c03084090c52 0xc3c26481db00b2))))) (q (q (q (q (w 0x28641c64047861a 0x2af42488365055a 0xd7c27484ed02ba 0x16aa21dc4c90832) (w 0x17644e8818d0a9e 0x19cc21d841d0baa 0x132402c8713005a 0x16ac2a78204831b)) (q (w 0xe42ea800b13a2 0x314125818d0ede 0x11c14c81d703aa 0x16434186c10e26) (w 0xbf40ed82cd0516 0x184204830d061e 0x19ca005c4c90526 0x74c125819d131e))) (q (q (w 0xfac14b8be30073 0x13244df876f0f4a 0x1b0434182cd05fa 0x11e187830d0516) (w 0x44e08984e70219 0x63c19d804d06c6 0x19cc05682d90832 0x1a2c1c1800f0532)) (q (w 0x1abc1f186950d36 0xfac35383e901fa 0x540898368809b 0x764191801b002e) (w 0xdec2a78437009a 0x274401c80fd0b56 0x17541f183eb07d2 0x1b4c353827b0992)))) (q (q (q (w 0x164389828b0d82 0x5742488364809b 0x61427484ed0bbe 0x1ccc0ec867306be) (w 0x107406282970072 0x1b04023804d083e 0xc1c17e82cd0516 0x1324149830d061e)) (q (w 0x13b40a8849e808f 0x43424f404d89d2 0xdec026807309d6 0xd3c36d870f0b56) (w 0x6c00b801515de 0x1a9c369867301fa 0x6c33f40159556 0x2904577837b0dfa))) (q (q (w 0x1c341a785ab15ea 0xfa44e880150db2 0x107c21185d507d6 0x2aac14b81b71166) (w 0xc3c183804706ae 0x1842048629061a 0x150c2d540158992 0x1dbc1cd8bba8037)) (q (w 0x6c4e885d506ca 0x76c00580590e26 0x1024186830f002a 0x574535400b8992) (w 0x57200ac4c9075e 0x266c1c984e90922 0x294400dc59f14ea 0x544df876f128a)))))) (q (q (q (q (q (w 0x1bec02640158992 0x150c1cd83e9055e 0x13a42e688b3083e 0x9041e982970b96) (w 0x1324005801506ae 0x18a4186830f05fa 0x13aa005c0610812 0x7bc3c64047872e)) (q (w 0x1ce19280e4809b 0x1ddc3a7829b0e91 0x102a056c7ad10ae 0xb9435a87890ada) (w 0x18740e340e58ec2 0x3962ad80e501fb 0x84c00580fd0ee9 0xf4c1a185cd0ab6))) (q (q (w 0x18400a804708f6 0x1324187830d0812 0x18ec17e83070b76 0x3f43a6400b8bfa) (w 0x156c109800b01ca 0x11ec27685cd02a2 0x541a1804707a6 0x132431d85fd0b76)) (q (w 0xc34187830705fa 0x1dba005c0610812 0x11c1f183ff12ce 0x1f040058402802b) (w 0x1324217400b85fa 0x30c61f8a0080c3 0x13a42a1815d078e 0x13244b684eb008e)))) (q (q (q (w 0x396186830f05fa 0x1fc207eca290f55 0x93207ec0fd058e 0x44e31d800b0bfa) (w 0x1d5a0c2c29d16d5 0x3fc0408185130a 0x1efc3b88277057e 0x2bb430185d50f9a)) (q (w 0x3f400584c913a2 0xc82040c30705fa 0x1b842ef418584b6 0x123c20683e116fa) (w 0xc34072847b08fe 0xee426482930c7a 0x16ec0058307016e 0xa7410f81130102))) (q (q (w 0x17f41ac841517b2 0xda400c8322831b 0x107c14c84e707d6 0x30c06e80df0636) (w 0x1df43a980e5006a 0xa4c005830f0ff2 0x122c00a418f8992 0x63c4c38c1f0eae)) (q (w 0xa7414d8765031a 0x204005830d0992 0x1cd20c6cbd90226 0x44c04080e50916) (w 0x2ec0b580ec8103 0x1fe44c388b30eae 0x2f6400584c90102 0x10542fe8233031a))))) (q (q (q (q (w 0xbf407e8c4706b2 0x2063b2818d060e 0x1f32076c30715f1 0x2c17e82c710b2) (w 0x44e18387ad0102 0x1e14061814d1615 0x1f3414e829b0eae 0x20400582fd10b2)) (q (w 0x6361ad84e88103 0x206040811301d9 0x105c1c883650bbd 0x541ff804709d2) (w 0xc3c1f1848d14ce 0x3b62648293061a 0x26fc21485290841 0x1324149830d061e))) (q (q (w 0xdec29783ca8227 0xa5c2ec801b07ae 0x44c3d2841d128a 0x534274808105fa) (w 0x11c14586eb09d6 0xc3c264879f061a 0x9dc1638b6c8037 0x1f343df87570ff2)) (q (w 0x13ac0a6801b15da 0x2c18382fd0992 0x1d5a00dc79f01da 0x63e04480b51492) (w 0x30c030831b14f5 0xa7414d87570f0a 0x9dc163818f0512 0x124c3e687bf0ff2)))) (q (q (q (w 0xbf426480ed0036 0x2c186830f060e 0xb9a00dc79f0102 0x30c18d84230526) (w 0x5dc14e87850eae 0x1dc43fc82771886 0x108a076c7cd0f7e 0x1324061831b0226)) (q (w 0xab42a1862e82ef 0xa64294834f0db2 0xd3c36d8286831f 0x10642ef84170a96) (w 0x11c247847f031e 0x18143cf80810226 0x44e2648aed0526 0x1d340c7c7910ea5))) (q (q (w 0x2bb40bb87c1053a 0x1e7c040801b01da 0xbf4183830f0016 0x310c3a3419d8992) (w 0x24120e3c7530e9a 0x1e65df87b500f2 0x1d843b48277120d 0x1e9203cc0fd00f2)) (q (w 0x1e40e380c30226 0xbf426480ed033a 0x204005830f060e 0x1d5a03cc01b0f3e) (w 0x44c3e6877116c2 0xbf400d800b14ce 0x132403c89870f3e 0x1e600580088037))))))))) (q (q (q (q (q (q (q (q (w 0x374166802b0ce5 0x107c1f5831b02ee 0x5fc49840818992 0x222c3a880c30102) (w 0x1e42648aed0112 0x87c53f40818036 0x107c1ac80e507c2 0x10542fe80c302ee)) (q (w 0x132403c8aed10b2 0x1a421140818102 0x2043a840699262 0x39650980788103) (w 0x3943a980c300d1 0x1e4576859b0102 0x612034c01b0992 0x20343c28081854e))) (q (q (w 0x1efc165840f00c2 0x27343b8816b060e 0x2e943e6801b0ff2 0x186034800b05fa) (w 0x3963068a1913a1 0x1e12076c5bb0499 0x3b4406808106ae 0x17f4244847d1402)) (q (w 0x541f180e50c76 0xa5c165816b00c2 0x1fe44e688b30ee2 0x13245d287cd0f7e) (w 0xc34187830705fa 0x1a400d82650016 0x11c0ae84ea8017 0xbf4187830d0302)))) (q (q (q (w 0x1324068807910b2 0x1d9400580690166 0x52a005c07910b2 0x89c13d4015816e) (w 0x306c372401b846e 0x1a624581b080c3 0x158c0608281064d 0x1e6318848f0c5e)) (q (w 0x81a040c6590fc5 0x18e2060c0410412 0x240c3b040e58756 0x30c1f740ed85e2) (w 0x31413940838106 0x3f650289450a5e 0x2f1a089c1cf0b8d 0x25d4134826b0762))) (q (q (w 0x17120b5c27f156e 0x168c486850f06b6 0x1d41a0417789f2 0x32406382988303) (w 0x1a8412081cf051a 0x171c0c085c4818f 0x6161fd85de8303 0x75a0cec2711695)) (q (w 0xa1a006c00d002e 0xce20d8c6070c12 0xc3443f41c7876e 0x171410b8340839f) (w 0x2d415083b283b7 0xbe417d838083df 0x4407042059852 0x7a2103c3370032))))) (q (q (q (q (w 0x305c44541e982b6 0x84e4d38673166e 0x286210fc78f070d 0x1d41c542338a9a) (w 0x4fe09f8a008497 0xa1a126c5691449 0x252c1408509137a 0x22ec2b1857504fe)) (q (w 0x19cc166425b8c0a 0x5440a0834084d7 0xa640f080508283 0x19cc518821d0326) (w 0x26ec5a1834d0db2 0x52a0a8c1bf1316 0x2de05b81e1896e 0x782091c12303b9))) (q (q (w 0x2dc3cf41dd92ae 0xa1a05bc73503ba 0x15842b98a3b14b6 0x1d4187829483bb) (w 0x1b6c0ee88ab0b8e 0x1d62d1834d0dba 0xf720eec23b1179 0x131c15641e187b2)) (q (w 0x21fc2d683bb0e1a 0x13e44dc852b0436 0x144c0fe83168477 0x303a139c4f90a1e) (w 0xf941c3421d843a 0x1d62144c3ff07ce 0xa2e3aa87570c8e 0x56c0a3821d0519)))) (q (q (q (w 0x1d6c065877c8527 0xa5e3c2877f0e92 0x1e8c17882eb13f9 0x13d43d440cb8196) (w 0x3b2065c7350196 0x1da405a82a116b2 0x32e06587710ebe 0xa5c06582fd0515)) (q (w 0x3b623e83fe8197 0x3b4065834b1289 0xa4c156867307da 0x15e4139815302b2) (w 0x65c0fe85770aca 0x143c0cf81a90356 0x7f627c8bf10a26 0x16b424f8af705fd))) (q (q (w 0xab4157870d0df6 0xc5c0ad831e84e7 0x15942a7820305f6 0xcb41978bf104e6) (w 0x86c4a281fd0662 0x2bcc27c834b0a56 0x28c41f582328407 0xbec1b7828d0ce6)) (q (w 0xd2c295821b128a 0x1bec1aa84328517 0x159415782a3136a 0x8dc145817f1182) (w 0xcc4196832f0406 0x14ac10d894503fa 0xdb457984f90696 0x2bcc29589450436)))))) (q (q (q (q (q (w 0x7f419684f90696 0x2bf428383de8407 0x7dc28285771126 0xf3c55580768437) (w 0xa34033823702b6 0x19e37f82fb09a6 0x1c1c269831509d5 0xa4e57b85a9052a)) (q (w 0xa4c0a3813109d5 0x1b4c24f8af70096 0x16a410180670d16 0xcb410d82730a9e) (w 0x15945f881fd065e 0xcb410d832f04e6 0xa32025cbf103fa 0x13b2033c14702b6))) (q (q (w 0x2bdc1e7827388c2 0xbec17e83ba8527 0x2fc4149c29306fa 0x26e4231818c852f) (w 0x7fc0c581870bbe 0x32a0c3c4f9113e 0xc5417b81870352 0xc7c35e84c50c1e)) (q (w 0x56c0ac80670776 0x12c1be8297028e 0x86c1018331065e 0x12e5f881fd065a) (w 0xc7c35e82f7113d 0x13b40a380670776 0x6e401983610476 0x8c40ea88830a52)))) (q (q (q (w 0x2fc4025819f025e 0xce0fe8331065a 0x13a2025c4c514b5 0x13a2097c46908ca) (w 0x2e220acc46708c6 0x13bc274814706aa 0xab4303860d093e 0x32a097c6d3025e)) (q (w 0x23040fc8aa913a6 0xab42b2855315d2 0x2fc451885df02b2 0x4bc1ae8c110662) (w 0x80c019852b06b6 0x13e40fe832f065a 0x32e13984ee8067 0xc5c17d82370519))) (q (q (w 0x872019c03300ce 0x14aa019c03309f2 0x240c019412f86b6 0x13b431f84d282b3) (w 0x2bcc296835b052e 0xcc0a981fd1372 0x8dc11382950e0e 0x4320adc4f902b2)) (q (w 0x14ac119807f010a 0xbf426984ed06b6 0x65c0fd86750516 0xcb450085651182) (w 0x56c51882950e0e 0x9ec146803302a6 0xcc40ac8227046e 0x4ba042c4f903fa))))) (q (q (q (q (w 0x43627c80cb0526 0x212097c2330559 0x7f45f8810d05f6 0x564113803302a6) (w 0x21636d83a08067 0x13e41978333068d 0x566171878c821b 0x56e58e80470519)) (q (w 0xe320c3c48f0a05 0x2c9c1208a6b0252 0xda428688f90b7e 0x15ac2ae83cd006a) (w 0x62e2658bcc8253 0x8820c6c3070fcd 0x7020dcc091011a 0x10d40b0416d82da))) (q (q (w 0x7ee59987ac83f3 0x16920fec1550d9d 0xbbc27f887f1476 0xf4c1e484c9099a) (w 0x28fa0ffc5a3079a 0xd9429582ad0316 0x6f42e985d50c1a 0x12c0ff8bd30c82)) (q (w 0x168c1e683d30792 0xe6400c81c68317 0x18d44a989890c0e 0x17120e3c9a90c62) (w 0x308a0ffc5cd042e 0x264a101c33312a2 0x2141a842178ada 0x171c1e98244810b)))) (q (q (q (w 0x1b6c36283a10b8a 0x12c1a680750dba 0x13e42d1890d0386 0x86e14a86f080eb) (w 0x1b3a10ec19d0d31 0x854133423b9316 0x354069800d13f2 0x91602c870a81ab)) (q (w 0x13b211dc1550475 0x17dc3f342738de6 0x68c006806c8517 0x2f9c35282a2801b) (w 0x7ac2b3406d87ca 0x64410e4293831a 0x64641688c30342 0x14450083cd0195))) (q (q (w 0x6fc2ce84051026 0x62400441a1829a 0x1f2a0c4c2931272 0x1f340a68a370342) (w 0x8ec49c81890e9e 0xa64183830305e2 0xa4c1368305037e 0x170439980508313)) (q (w 0x6fc20284ed14d6 0x1e741958c388343 0x170435782ed09d2 0x35c0ec81d70f16) (w 0x101416882950342 0x1f2c15a87630b3a 0xc140df81cd0c96 0x2bf42478a1c843b))))))) (q (q (q (q (q (q (w 0x5415942958ee2 0x11ec000829505c2 0x17042df878d09d2 0x7342fe859d046a) (w 0x75c36180390446 0x35c02c828d03b2 0x8ec0df813b02ae 0xfbc11940158f82)) (q (w 0xc1413682d11402 0xbc5e289f88073 0x203423f803881af 0x2d0c181823b0342) (w 0x13ac0df82990186 0x9b414980d70726 0xe4245880c8073 0x195400a84eb0342))) (q (q (w 0x8ec2fe821d0f82 0xc1c18182f1056e 0x62413683050532 0x5614981bf1686) (w 0x16f42df8b3b04e5 0x61c156870315fa 0x1014305828d0522 0x192c3fe87ff0b3a)) (q (w 0x1fda01cc7c50caa 0x420082210a7a 0x201a000c0d309ca 0x34e07080d5080a) (w 0x34c017802900a1 0x10d42ec85010002 0x195429789bb06b2 0x1f041a4804506d6)))) (q (q (q (w 0x179c30b842b0862 0xe42fb8ba30c86 0x8ec2cd80150982 0xc1c18182f1056e) (w 0xa6406180bb060a 0x614981bf04da 0x574035807103b1 0x1f9c0008750802b)) (q (w 0x20c0974001860e 0x1c0437f848f0916 0x30c13984ef0196 0x13b4309899a8053) (w 0x1674292841b0bbe 0x3f41ce87328073 0xa641818039128a 0x16740df826d060a))) (q (q (w 0x8449c80088073 0x266a010c18d0526 0x3440c840518b3a 0x1d940df8b610f3e) (w 0x1ae00080210ace 0x1ea2038c96f0ee1 0x1abc16840d392de 0x20342e083d303aa)) (q (w 0x22444d384ef0caa 0x46a06ac305002a 0x2804276803910c2 0xc0c2ce805100da) (w 0x9b41828299060e 0x19544064039837e 0x122c23e84890072 0x1c45b080d301aa))))) (q (q (q (q (w 0x542b3864b00d6 0x4068818d0042 0xbc418183050526 0x3da000c23b037e) (w 0x42403e8675036a 0x9ec34d86a70032 0x3b4561804709d6 0x11b4021815b13be)) (q (w 0x183c1bc86410b4e 0x1e3200ac3e5098a 0x3448d40218416 0x10e400e400d837e) (w 0x18c0b3803c803b 0xb6c3c64039854e 0x14616a878c807b 0x1e32031c2550f19))) (q (q (w 0xb5c3c6406b859e 0x1c6108878c80db 0x1e3203ec2530f19 0x16143c640d385da) (w 0x13e027878c81ab 0x1e3206bc8970f19 0x28b43c640f78fba 0x42656e878c81fb)) (q (w 0x1e3208dcb670f19 0x7dc2cc412f9132 0x576600878c82b7 0x59e3f381f117b1) (w 0x1eb4035831302d9 0x7c3a8416d85e2 0x6460b687c08313 0x1f020d0c18d0f59)))) (q (q (q (w 0x5b40d0827701ea 0x3d4328819081eb 0xe2427e828881eb 0x145447585130ad6) (w 0x1ac4cc416d93c2 0x3345f2875080d7 0x432035c7c100d6 0x1ac39a410d866a)) (q (w 0xf4147406b81ea 0x632035c06b053e 0x63660a85670ca2 0xa7c035825f0171) (w 0x2e607a818d054a 0x63405c82a507a1 0x1d92035c0f500d6 0x1cd404480b109a2))) (q (q (w 0x46c05f40b9816a 0xfd42e640bf8c72 0x168406380e30b8e 0xd1c1c386730256) (w 0x156c4ec82f50a22 0x17742ec83e7017e 0xcd419989df0802 0x2241ac80d110ea)) (q (w 0x154205fc441091a 0x130442787c100ea 0x1f8409e80d715f6 0x2fc3bc812f0542) (w 0x1b3c447800905d2 0x2e437c844102aa 0x2c439a82250eca 0x2741ac8089016a)))))) (q (q (q (q (q (w 0x244074808d064a 0x1eb414e8566811b 0x234174807b051e 0x1ec4b787ac8123) (w 0x291439a80910012 0x23604e80e9011a 0x2463e0829d03f5 0x1002046c08d0fa1)) (q (w 0x1a42049c3e70126 0x72c0f2407f80fe 0x19343308b308163 0xcf458881b08173) (w 0x5440df81a4817f 0x38e32a87e6818f 0x280206bc29b01ad 0x7442ae856b03da))) (q (q (w 0x6f42e588ab0482 0x168c4c6818b0096 0x16602c82b881eb 0x592095c9a31641) (w 0xca458f412f87e2 0x6ac0cb86d0827b 0x24aa0a8c5110a1e 0x1dca0aac44d0542)) (q (w 0x59618982a70eee 0x1d920c5c0a713bd 0xcac144418d8402 0x9ea0c8c55d0ad6) (w 0x64445f825705f6 0x5b40cc89150cfe 0x6461328bed13aa 0x9fc17d82f906fd)))) (q (q (q (w 0x11040a741a184ca 0x55c55780e0829f 0x37613180dc834b 0x2c3a0d8c2c90ec9) (w 0x2d7420941b58ade 0xca4316847b0926 0x13e428785690c0a 0x260c36741bd8ad2)) (q (w 0x1d94059809d015e 0x2132057c7e710b2 0xaac3f381bd0202 0x2bc31480b9049e) (w 0x7c439a80b90fc2 0x19640048bbd1662 0x2be3f382fd0f82 0x285a059c7db0ec9))) (q (q (w 0x1f9c0b380090c0a 0xbf44d281fd015e 0x194405c87e10fce 0x246048879e815f) (w 0x6243bc83250181 0x306562879e8173 0x40627d85650a21 0x28020b3c21b07ad)) (q (w 0x1d920dec31d0456 0x11f400a41098212 0x28405b8764802b 0x28343f340a18132) (w 0x72e0e98a10816f 0x1d920e8c04d0579 0x2d6c033405180a2 0x1a447d83cd062a))))) (q (q (q (q (w 0x9fc28681c70916 0x181c1cc82ad0f3e 0x2a3459f8953115a 0x1a639a848b0c62) (w 0x6540e3c86b0d9d 0x656134827f0332 0x6820e9c6471831 0x31404341a1985a)) (q (w 0x25423e84d301f6 0x1a9c109870307ce 0x9ec14682910cea 0x1434445408784ca) (w 0x21c0f488bf07fa 0x245c0c88bed05f2 0x1c52043c2650262 0x21c0e340c581a6))) (q (q (w 0x68439a8c190c76 0xbc40ca81d30fc2 0x1a400487350f3e 0x1a60348008810f) (w 0x191c06281910fc1 0x245c3b2847b07fa 0x18639a8c1900c2 0x209a062c91f0f3d)) (q (w 0x1863cf806900c2 0x5fc10982f900cd 0x256c1c8833882ff 0x1a8c48a80c91792) (w 0xbe4033827b0d36 0x33413288b102fe 0x51c4d384e9008e 0x1e7c043806109d6)))) (q (q (q (w 0x1cd2023c0c50e6a 0x11e3cf80470342 0x1865888a8d0379 0x572033c38f0fcd) (w 0x25e43f340878966 0x2b2c17d8060818b 0x51e0f987e080c3 0xed20aec06b0fc5)) (q (w 0xf403740118022 0x3b61f280ec80df 0x1f9a0bfc4950405 0x191c3f341198232) (w 0x27e04f87e68323 0x1f9a0cac4db0fcd 0x18ec10741a183d6 0x45608a8764837b))) (q (q (w 0x1d9207fc0ff0ec9 0xb2c3b241c785ba 0x5a60b4876483a7 0x1d920b7c16f0ec9) (w 0x58c3b2404f809e 0x34e069876482c7 0x1d920f4cadb0ec9 0x41c117411f823e)) (q (w 0x41e083817a83d7 0x9fc0548269070d 0x4e40de417b850a 0x104a0dec42d0273) (w 0xd120c6cb5d031a 0x110402940e581ca 0x124196839e80a7 0x8a024c5790922)))))))) (q (q (q (q (q (q (w 0x1ca011c12f0272 0x30d2097c09f0232 0x2740be4139816a 0x1fe204ec1f5016a) (w 0x5f63f588091442 0x5820f6c07b0f5d 0xef20a1c4350286 0x74c19041618722)) (q (w 0x1261e3804883a7 0x19e40db819303ad 0xa4458d802f017a 0x29ac5e28372805f) (w 0x7c3ab41d7862e 0x7ce027806483e3 0x3fe02880ff057d 0x3fa0e8cb8703a1))) (q (q (w 0x2b9c14740ff970e 0x7ee48181f483ef 0x2c6a0fec27703a1 0x8065008387017a) (w 0xc8c0ec830d0489 0x231422680e483b3 0x4de09b820c81cb 0x13415d81150041)) (q (w 0x6e45a2402180ca 0x58c010404d809e 0xeb418b402182de 0x7440f98b44822b) (w 0xcbc126416381fe 0x6e6367819b0f42 0x7ce0fe80ff00c9 0x171c08c859b00e5)))) (q (q (q (w 0x1ce2b4823f11ee 0x2fcc03982f103d9 0x1e7a039c6cf0372 0x6e63f086cf0336) (w 0x8f20f6cbf300f5 0x1c341ea84d5155e 0x182417c82ad0dda 0x18cc3d3862d0666)) (q (w 0x8fc2b485cd0b8e 0x11ec09b811e83fb 0x17341e281ed03fa 0x7a41ac8569047e) (w 0x2ce059820917e6 0x6e208fc1e903e5 0x1f043f080730166 0x68c3cf40738d9e))) (q (q (w 0x1ce05b80728167 0x57c15886b3035d 0x4de503801709fa 0x1cb447987df07ee) (w 0x1b3c19784830fc2 0x145409b850e82bf 0x57a09bc32f1642 0x1b3c3bd817f016e)) (q (w 0x181c1d1415f80e6 0x6b431a862f092a 0x1dcc0dcca7d0332 0x7cc0f688a683e7) (w 0x57c05c87e10e5a 0x1ce3e086cf00e6 0xca405b824d0fc1 0x1cc39a81f5031a))))) (q (q (q (q (w 0x8c408a40738d9e 0x1f040398779033e 0x2a92039c6cf01a2 0x19c00440b9865e) (w 0x57e2b58288822b 0x3ba039c0730229 0x1cc0e040ef8232 0x45624c854680e7)) (q (w 0x220c6cb871341 0x4540044147828e 0x1cc03380b70fc2 0x4fa0f6c6cf0e6a) (w 0x9344748b7501f2 0x27c45658487186e 0x3e63e080730d9e 0xc0418b821906a5))) (q (q (w 0x19c11f87a9175a 0x1f0407c8073028e 0x6240f6809d0d9e 0xa3a039c7790f82) (w 0x47a07ccbf30eee 0x18241c3411f84ee 0x1e9c3168335032e 0x15dc5948a1f11b2)) (q (w 0x15a40dc413f82fe 0xa8408441478f3e 0x3fc0e8806482ff 0x4540bf405180a2) (w 0x1f843a88009028e 0x1f0439a80cd016e 0x28a032c6cf00e6 0x45418b88b905f2)))) (q (q (q (w 0x27c42bb80cd0472 0x1cd400487c10d9e 0x274032c06700ca 0x11ec485841280e7) (w 0x231c2a383290bae 0x7d436789f1049a 0x1cc3cf800900ca 0x19c3e0801f0ea2)) (q (w 0x19e30588c680cb 0x2b42039c82f0d9d 0x1f8204ec4990136 0x68403240a3825e) (w 0x186542806080cb 0x422028c16900a1 0x11345d48b4501ce 0x2d449682c30822))) (q (q (w 0x18403240b783d2 0x1de400487c10d9e 0x13ec1db820680c3 0x236428a8511091e) (w 0x58431940cd95fa 0x39e57e84ef0f4e 0x11a028c05102c5 0x3fe3e0806507f2)) (q (w 0x8fc2ad894d0119 0xb40c9815e822b 0x28845cf8919116e 0x11ec046832f12d2) (w 0x1f0417481150c72 0x1b9407f81910fc2 0x624367806500c2 0x3bc0ea402d8f82)))))) (q (q (q (q (w 0x171c2cd80b31182 0x6442ad87e1047e 0x1b3c06981110c72 0x2cf403240b38dca) (w 0x3fe0c887e081df 0x1cd43e080b301de 0x142a059c061005a 0x1ac0888c3b016e)) (q (w 0x23ec046406b85d2 0x7ec16140b788f6 0xba405a823f0c6e 0x3bc05b863881df) (w 0x1940a986e505d2 0x1cd4059806b0ea2 0x1ae03087c1005a 0x1d5417880fd0f79))) (q (q (w 0x1cd4059819100d6 0xb63e08061005a 0xbec17c89e100b1 0x22fc0cf88c114a6) (w 0x1f0403280ff0ada 0x6ec03086cf005a 0x76c2e6402d8ef2 0x186315807880b3)) (q (w 0x922035cb3f0e69 0xf342b485cd0486 0x11fc0d68607077a 0x93453e862f091e) (w 0x15a40e68b770a8e 0x2ce0bf879e80f3 0x1e405984930a8d 0xfe40c7888680f3)))) (q (q (q (w 0x1b3c03c8750816f 0x1e63e08065005a 0x240c2778a8d0495 0x47a077c48b02a6) (w 0x7a43a68071009e 0x25bc5a980ef02fe 0x158c2ba87e100c6 0x1cd4034806b0ab6)) (q (w 0x71452b84d2809f 0x67410a817303ae 0x233c0d680ab062a 0x209c0cc831d05f6) (w 0xa1c35c869d157e 0xb0438982af0e06 0x2b2c24781cd15fa 0x5fc1fc86350f3e))) (w 0x31c75100b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527366176809),(3,15717659148634093766459396),(4,2064508),(5,69827109331031),(6,3800484182332507758616),(8,25390246441303525526994953),(9,1787947745307435021),(10,572019281593327701),(13,1783461189855322142),(14,120960709206169),(15,532505),(16,58337607614447470617395228),(17,65894390228326215200850017),(20,20937876509664889581222279760014680087),(22,125357211844734),(23,992858440462695788280272855044),(24,436889300727177233),(25,3800484196077745479725),(28,65289927228429318027944084),(30,106115557138476),(31,8892303531561723437201),(33,69825498677279),(34,13423403111),(35,116560312934465),(36,3726679194389281349661),(37,69826371133531),(38,5111692163522295094674888774221852),(39,343039853826233493131810161201245522853912),(40,4462595634781988593258027175739420),(41,977391633413906535),(42,10201243713),(44,279807092827392843476539523088),(45,68726725287965),(47,2039920),(48,37782953708082125311909941),(49,2375259415461426431118950218043597736366145560),(50,15301853280),(51,68727060865083),(54,139100906020908),(55,959372835649953836),(57,15301255209),(58,2576145825246207174059466380804136),(60,68915855835280447535153176),(61,102816485113900),(62,106114751733804),(63,14757800630218742456341),(64,16980123768),(65,14647120164676905934871),(66,34156176253744036237197383),(67,9335178518315622957100),(70,815235651703734316),(72,6936664903825934991412),(73,50583239368723),(78,4612194980716322463769),(79,132507191197798),(80,139091777888277),(81,8456634470),(86,9334867688017851908120),(87,16711688345),(88,6789194548328386330727),(89,761192453155160092),(91,7859128210500069064728),(92,563005484463366189),(95,217711691735137),(96,12080422957),(98,1126035162745782367),(99,3800484190030364221465),(100,10256777042040805589010),(101,53332421509152),(102,2535568626033900437094424469831705),(103,66498890031612333103677576),(105,139100904849436),(106,139104127639596),(107,9334921795542864699436),(108,279804977834492390324381663257),(110,1460447394036899638902293786656772),(113,16174817406),(114,42041906533666034313052397567325970580),(115,2535568626033900473129820974481412),(116,197),(117,120960574709908),(118,53332421550148),(120,9334921795542260023320),(122,38387564200851428121845785),(123,7121289982101303795756),(124,6936791007364280287260),(127,16979574896),(128,58830650449956),(129,16577650790),(130,1126035162746568830),(131,7084274890715557535773),(132,828761847506501660),(133,132503030800542),(134,34155954888302755532283938),(135,106114751733918),(136,139103053717532),(137,4169459615993749102629),(139,436899745752293393),(140,16576921702),(141,1139540462862295084),(142,72846488431842334396964966),(143,6899897514273219641372),(144,106114550341785),(145,6789194548878142144614),(147,53332488216599),(148,314470926154735828060822904857),(149,56826302738917609286836297),(150,990910129817165977),(151,16174268518),(153,7969822189595405746312),(154,130856313757798),(155,267425577183384189787259109416),(156,68916741670850389626757273),(158,8117526762519073554501),(159,4612140932572991823897),(160,240179712242465716395560935453),(161,968391031363280998),(164,184663529318678545),(165,14765695124),(167,118210990252185),(168,267425577478527591366917464082),(170,7859218306689658069145),(172,139101174472748),(173,1135037413527871533),(174,12147687468),(178,869296443176157224),(179,33852911664062715025145872),(181,454909746685059108),(182,279804977834492405167654322180),(183,106113677795356),(184,995414278663643272),(186,4169419077002918731817),(187,4685981960860659916873),(188,1139516821147656361),(189,32039855016568694174416914),(190,76170739305892330049732700),(191,815244451554623516),(192,279807698323320320018641911838),(194,4501446953482488004629),(195,563017031214702669),(196,1245249),(197,436899197338689565),(198,1135045103263383617),(200,16980516990),(202,122610245099646),(205,563012082606710825),(210,4169450602746106511377),(211,463926291855646756),(216,106115556016156),(218,68727060832333),(222,4990024949650259334720143267717217),(224,1573016),(225,62129319985199),(227,106115557138460),(228,2072817),(229,465520165231902134497039351833),(231,4685950429615417294864),(233,7121285486749087432732),(236,21103766221430773194747987211786977284),(238,508966138030694417),(240,508962288867581993),(241,16980123744),(243,1085478024068276377),(245,9298154428527721324573),(247,7859218298442515480729),(248,138548666662977),(250,119311307055200),(251,842274297535954972),(252,968391031363141734),(255,62129655382063),(256,17614238560733867887232814927963168772),(258,508962287592579101),(259,97926090784102505085403161),(267,508962288599146537),(271,279805582039107264153039028228),(276,508967237810774061),(292,4612122903328659406864),(294,68727060865092),(296,62129185398829),(299,7584186415),(300,120960776315028),(301,572025878931218482),(302,454892702778204165),(304,56629546868759),(305,21762362033678585266511876),(307,1697253590914048327684),(309,571975845581815812),(314,53328394526740),(316,75566940577960761782386868),(317,217706389553168),(320,14647264293610085326885),(323,217710416576588),(325,16577650814),(326,215507366297616),(337,224307486343244),(342,216061149134924),(343,220459195646028),(353,8117540287062321045652),(354,14499649804224978133028),(358,26307715088),(361,314470926117824321664925941790),(377,454910294360227845),(378,59380406231075),(392,279805582334065993408292454404),(396,4648867768839883178000),(398,3911146642273403936816),(401,1512808670923533189124),(402,199),(415,38388006913699795450445840),(416,19344621101943065130811408),(422,179226167279687),(424,179227241136199),(439,3911146642273403936813),(441,33851730937318615227285520),(442,563006585048506404),(450,30528697701513611872190468),(451,3911115109376611991556),(457,53332622811168),(458,14499519186090680950788),(464,1783487582161379418),(466,2292162376304209489866000332636176),(467,37783101327076759180156974),(478,32039855012065095822385156),(479,1139516820744904852),(480,37480611536681379847307292),(481,563012082607030308),(494,4649088468863674589225),(505,486444290798067741),(513,16980123760),(514,508929300431577105),(515,210463710579953933714400018436),(530,68726255214637),(568,9076793500193768792262),(576,572010485097168925),(618,13503584176538450182190),(619,46730989215763),(675,68727060865116),(680,16980123774),(768,136903627808952),(780,572019282264498224),(825,216056316706820),(826,218255339962372),(835,3252489),(854,328785315336847385),(859,3350821),(860,3252519),(861,3350823),(866,3350833),(871,1867876),(874,3252549),(877,3252551),(882,16980598910),(892,1753174),(922,1736788),(936,1245208),(942,144131132672335880),(956,1376296),(960,172883715272957970601425180759861584084996),(975,1474612),(982,1523770),(992,1572928),(995,508960090381066257),(1000,1638472),(1008,1966192),(1009,2031736),(1024,436896996167753753),(1026,4686022492156922003472),(1029,53328394526728),(1031,16174817376),(1033,508960089374457885),(1038,8389492795),(1043,434196),(1050,563003286043754525),(1051,959370086871015577),(1057,9076798001594171441305),(1059,35737349365785),(1063,436900846606229533),(1064,116010826244244),(1065,1139516820946329748),(1066,9335011874132884627609),(1067,139100771778741),(1075,106115422945461),(1087,38387305919409498479771664),(1092,56631627382820),(1097,69827377799213),(1113,51682885672982),(1117,8523849836),(1120,59380540940324),(1123,68727664943205),(1128,4169401049959085973529),(1130,508963389520060457),(1131,67627213692964),(1132,563009333827960868),(1138,3578997135614385790996),(1142,508963389520060452),(1143,3726679198787327729684),(1145,486444290798067748),(1147,486445391383535689),(1149,508960090381426720),(1153,53330676416541),(1159,508960088569258013),(1162,1787984580960362514),(1165,55528894308372),(1168,67626139820052),(1173,7969952814327645249689),(1174,116011094679700),(1175,436889300727308305),(1178,869298094323605652),(1189,8523849820),(1190,508966138030923824),(1194,563012082338209821),(1198,96768365756455),(1202,3763523139640452431888),(1204,454914145604149284),(1210,59380406329380),(1211,563017030879158357),(1222,572019281996062758),(1226,486445391383207977),(1228,1523777),(1230,4169419070954866581540),(1232,138550948364353),(1234,16980582464),(1244,56631627399206),(1248,4169401056556357263389),(1255,436895898602283033),(1264,62129588445220),(1268,3556974611),(1279,9076798001593969721415),(1280,3911115109377417396240),(1283,59380809375812),(1289,69827377766485),(1291,4612235519711112863829),(1295,486444291267928132),(1299,4612194980717128228937),(1306,3557007385),(1307,184665178854596613),(1315,564565947767651419570452988041),(1316,436896994557108244),(1319,572018182081609760),(1324,4612194981816908029993),(1326,1139531116745236628),(1328,2069055869455262977641776607903760),(1333,508960090515644448),(1337,4685981960860659884105),(1338,38387564236874176417480720),(1340,990909030103941189),(1350,8389402715),(1354,1769961385082691605),(1362,68726255288365),(1363,436900846605951005),(1367,62129654865929),(1374,572010485097562141),(1375,68726724927524),(1376,68726255165485),(1378,6778429485),(1381,8389484645),(1382,119987843176823533661790212),(1392,2576145824641338341285495719575568),(1394,102816686710932),(1397,508963389520125997),(1401,463926292795432998),(1402,436900845800628241),(1403,436899746289295377),(1404,103366442524730),(1406,68726725288027),(1411,454916894383251476),(1420,103366240927802),(1422,69827176415279),(1424,486444290798067732),(1426,314470926228558833153955430425),(1429,454910294360268805),(1434,563012082606833700),(1436,328789163828887577),(1439,68726725288021),(1441,2550341651),(1446,106115422920873),(1452,1139513522411446420),(1454,117108257234972),(1465,4612194980717128228884),(1467,563012082607071317),(1471,508966138030661649),(1475,16845856894),(1478,68727060521005),(1485,995357646566006816),(1486,106113677860892),(1491,314473646348532946167048912972),(1496,139101174472732),(1516,1572991),(1526,454910295165779973),(1527,436899744678412305),(1529,99516071190556),(1549,1040449),(1558,5704687635),(1561,14647039075689861029892),(1565,117110136283164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2a3417d82f91401 0x18457b85750ac6 0x1a6031879f00c3 0x2bdc10a813106e5) (w 0x124c0a98903106a 0x1ac0bf806880d7 0x2dc3a54069839a 0x1ac034806100e3)) (q (w 0x143a030c1cd00c6 0x11fc2e98607077a 0x18d431781ad091e 0x16c0594063957e) (w 0x2da034c3f900c6 0x18c034874b00b6 0x45c124406387f2 0x734034ca8d063a))) (q (q (w 0x1ae03185750ac6 0x18ac05f828102d5 0xfe40bf879f00d6 0x2fbc1b9406b80c6) (w 0xc5c10a849305f6 0x73403580ab82a6 0x18ac034406b80c2 0x158c0b580bf0502)) (q (w 0xfe40e680710aea 0x184031806b0156 0x142027c04f039a 0x1e4027405181d6) (w 0x1f0401680650d9e 0x7e3e0801f0012 0x1224027c333143d 0x66448a83870742)))) (q (q (q (w 0x1865f68c2d04fe 0x18e09384cb1165 0x3b450f8489026d 0x5fc0e04069865e) (w 0x1f040168065008e 0x1465ae805080d7 0x14413c80e514b9 0x354043817f16ba)) (q (w 0x34c37281110c72 0x464035818900a3 0x1ae00f87c1005a 0x5fc3e0804700c9) (w 0x178c53c4071805a 0x18e42ad80510a1e 0xb4038811116ba 0x13e400f80d30dca))) (q (q (w 0x1f0403581890d9e 0x11c4e0808c80a3 0x8143cf40478e6a 0x1b3c0e08047106e) (w 0x1f040328051005a 0x11c0368998808f 0x7c07f87c1003e 0x1e7c56286ce803f)) (q (w 0x2662028c01f008f 0x3045f982a103ee 0xb4367801f0f82 0x123c1de8aa480d7) (w 0x18d40d586090c0e 0x1b62bb83750c5e 0x372035c06b0381 0xec405407184ea))))) (q (q (q (q (w 0x1c454a8685051a 0x101a01dc1c30622 0x14c1b8407984c6 0xca427783c506ee) (w 0x2e1c0624053943e 0x21e59f89a1109e 0x236113823702cd 0x14c08c809f010d)) (q (w 0x3fc3f08153091a 0x2c408e40538082 0x1741ed803f02b6 0x42c08381eb03ca) (w 0x113409980cf02e2 0x10415080b503de 0xc5c17d808c807f 0x1234029857909de))) (q (q (w 0xd640a9803f0e6a 0x1ac02880ff0fc2 0x1b3c032802d003e 0xd6403681f0807f) (w 0x634082404180aa 0x4640a984eb0982 0x25c619405380b6 0x30c524801b01be)) (q (w 0x1ffc423823705f6 0x4d402984930eae 0x54c0e68041013e 0x15dc0f8401b86b2) (w 0x1f8407f803f0036 0x1b3c035801f005a 0x1ac00f890f00ca 0xcc3e8401b80ca)))) (q (q (q (w 0x5f405c87d08067 0x1b3c00f801b0322 0x1ac032848d07f2 0x16c57289a0807f) (w 0xfc39a82a1016a 0xb403580510322 0xf14065402d80ca 0xc5c11185d106de)) (q (w 0xb42ad85790aca 0x7c0a98033013e 0x6c03286cf00d6 0x19448787e10382) (w 0x6e3e0806b003e 0x273a00fc57700b5 0x443ae402d821a 0x204c0ee802d02a2))) (q (q (w 0x53446081970a1e 0x3e2016c4f90ada 0x2bac3cf8033838e 0x73407187e10626) (w 0x1060f3801a807f 0x1043f08aeb0f3d 0x154400d40518d9e 0x131c1a6821e80a7)) (q (w 0x1b641468aa700c6 0x24c19987c70ce6 0x65c0d58a1f0386 0x15b427c848d1182) (w 0x1043f083590e6a 0x194367801b007e 0xfc0748154807f 0x38c00d403f80a2)))))) (q (q (q (q (q (w 0x1f8a028c7e10083 0xfc3bc4055815e 0x26542bb8008807f 0x6c367803f0aa2) (w 0x16e07187e0807f 0x74a02ec0e31019 0x88c3cd8165173a 0x25345c688d5003e)) (q (w 0x15b457587a10f52 0x194367805300b6 0x7aa031c03f0036 0x210c0ca892b0752) (w 0x1941458439025a 0xca035c01b053a 0x7c00d80338626 0x14c031803f0fd6))) (q (q (w 0x1ffa036c0650d9e 0xcc00f87f900d6 0x88c0ef81b315e6 0x1b41e688f70b9a) (w 0x19402087e10ada 0x18c14e803f008a 0x1de436780530036 0x23541ba805c807f)) (q (w 0x14c01f8041833e 0xa1201fc6cf0036 0x1e7c0d487510142 0x172022c6cf007e) (w 0xea02ecaeb1582 0x4201dc4f9144e 0x18e07380df091e 0x941ae895d1371)))) (q (q (q (w 0x514405810f00c6 0xc4401d8319024a 0x19400d83130386 0x1f8436784f90a1e) (w 0x11402e879e804b 0x1eb201dc01b0d9e 0x122c09f4045969a 0x1d4c61d893480bb)) (q (w 0x18e0e38749167e 0x6c03180250ef1 0x65c0d581dd00ca 0x15b40048375084a) (w 0xec02980e30fc2 0x194367801b007e 0x16740988a00804b 0x32c0ee85c503fe))) (q (q (w 0xb41e6804914d6 0x7c2b68757029a 0x19407187e1004a 0x1b3c029803f0036) (w 0x6c36780530082 0x1f82012c12f003f 0x1b3c00d865d04a2 0xee01287e0805b)) (q (w 0xb43678ac10011 0x236427380cc805b 0x5140ff828c807f 0x33401f8187055a) (w 0x77457e88d70202 0xef201fc05d0aee 0x6ac1268acb036a 0x1742bb8afd007e))))) (q (q (q (q (w 0xb6016879e807f 0x67c1e1848b07b9 0x6c019802c8083 0x7fc1d385c48093) (w 0x24031803f079a 0x38c3f0856d0092 0xb4367805300ca 0x48200fc01b003e)) (q (w 0xe4079810f0246 0x22016c439148e 0x19401287e112aa 0x2200fc01f00a6) (w 0xec020802580a6 0x7e00f86cf00ca 0xe8201cc91b0d9d 0x19d40d283d30196))) (q (q (w 0xee06d80bd04ce 0xec0ab826700e1 0xfe0b7804c8077 0x10600d82a70ef1) (w 0x1d42010c1b10041 0x6c407b40418082 0xc82024c779173a 0x1d32010c1b10042)) (q (w 0x1d2403e802100ce 0x10407187e10092 0x9400f801b0d9e 0x124c2a3805a8043) (w 0x6c03286cf0083 0x32010c021004a 0x28c006c1a3034e 0x1712026c6cf0042)))) (q (q (q (w 0x25341e6822d09aa 0x1c3436a8019066e 0x176c15682870506 0x27842888afd091e) (w 0x15a459a83c314b2 0x1940d1804d16ee 0x1e7c36780250042 0x2abc01480de8033)) (q (w 0x60418c815707a6 0x29ac008824c8043 0x4c40a2880b0726 0x99412b802100ae) (w 0xc4c2b48b7700ce 0x6400d801f00b6 0x66c3678065004a 0x94367801b00b6))) (q (q (w 0x55c27380588023 0x443cf4019828a 0xa341ca8a068023 0xa7408440219402) (w 0x7c008801b0ea2 0x1b3c01280650082 0xa6c3bc40298036 0x219c40e87ac8083)) (q (w 0x10407187e10ad2 0x6c00880250d9e 0xfe01f811e8083 0x22461d8b730e69) (w 0x182c4bb8734809b 0xfc3da40538ad2 0x2cfc01e862900a6 0x281a01fc04d0ad2))))))) (q (q (q (q (q (q (w 0x18b4500847b027a 0x182c1818305030e 0x2dfc58c856915fa 0xf4026803f0ad2) (w 0x6c00f801100a2 0x19402086cf004a 0x27447d80e68023 0x53451b805b0ad2)) (q (w 0xa402080110926 0x1b3c032801b004a 0x4200dc3070023 0x1974004401f97b2) (w 0x1b3a012c7e1003e 0xf600880299126 0x15e4027403f804a 0x28d43a840418912))) (q (q (w 0x13e07d84d6809b 0x2144005802d0ffd 0x21543be402d816a 0x1fa2028c29d0f0a) (w 0x4e2029c7fd03f2 0xbf44d2405783ea 0x1f8c00480598022 0x181446386ce80b7)) (q (w 0xf402d405d8022 0x11600d8044807b 0x10446b89e11009 0x15b4008801503ba) (w 0x1b3a02dc6cf007e 0x782031c03f11da 0x1b3c0cf803f00b6 0x1a1c047803680cb)))) (q (q (q (w 0x6ac143838706d2 0x1041978b21032e 0x85c0ee88f3002a 0x1b3c2b685c50b3e) (w 0xde01f8011079a 0x2af409d8bb10641 0x19e43f8a0109da 0x306c06883070159)) (q (w 0xea035c0470022 0x1d44044830f15c2 0x540cb81ab10a6 0x1ac00f804700b6) (w 0x15b400881dd0082 0x7c14d803f0d9e 0x50c3da406d808e 0x4442b83070f5e))) (q (q (w 0x8a2031c0630536 0x1d4401d80718b4e 0x65c0d588530112 0xfc00886cf00c6) (w 0x2c03686f90536 0x7c0238011007a 0x8a403c403b80d6 0x1040cb81ab14ea)) (q (w 0x7e43be805b002a 0x1d2403a830f03ba 0x1ac01d877b0efe 0x306c01f86cf0ada) (w 0x24008803d0016 0x2400f81e300ca 0x1060f180088077 0x44367856d02ed))))) (q (q (q (q (w 0x7145a1405b807e 0xa3413d86730d72 0x4403886ce80c7 0x3440784065807e) (w 0xa7416f812b00a2 0x15b401d801f008e 0x1cd2028c6cf007e 0x1443c28037005a)) (q (w 0xec008803d00b6 0xb600f8047053a 0x1fe2019c3f30065 0xb4028803300ae) (w 0xfc367856d053a 0x7c01d8359008e 0xc3c5308066805b 0x1940ee805b0016))) (q (q (w 0x173411185c50b3e 0x15b41e6803d0022 0x11c14d86cf007e 0x65c28840338076) (w 0xd9a01bc56d09fa 0xc3c4b280630056 0xcc01b87490016 0xf3402d81dd00ca)) (q (w 0x4401e86cf0ada 0xb400f803b007e 0xb6004801f03c6 0x26740ba83cd042d) (w 0x1b3c01d802d033e 0xa60088029007e 0x15a4016c8bb0021 0x1b3c3f1805f0067)))) (q (q (q (w 0xee5098010806f 0xf623881bd084d 0x1f8201dc03b0049 0x99412d403f901e) (w 0x102023c0110d9e 0x2632019c6cf0066 0x442d188c10226 0xcc01f40418d9e)) (q (w 0xfe014815c8067 0x146014806f0f3d 0x602019c033003d 0x1b3c27c85a30386) (w 0xb3202bc0290022 0xe1c33986190482 0xbca02dc0110d9e 0x157417a405f814a))) (q (q (w 0x524367805b100a 0x285c01d40658022 0x4430280330d9e 0x1964033c0090077) (w 0x4460d87c10fc6 0x5b4199817a80d7 0x44367801513c2 0x1b605480950066)) (q (w 0x13ec3068185140d 0x5448a80610742 0x25400886cf0066 0x186413806d04fa) (w 0x1e7c14e8bf316b1 0x9bc064406d8f5a 0xb14350406f836e 0x1d42037c06f0326)))))) (q (q (q (q (q (w 0x1f04030806700da 0x1b600d80111836 0x1dcc3d1814f0f41 0x4403580330016) (w 0x1a4042836280e3 0x1b3c0198029065e 0x24c18683a480d3 0x10c583818b0f8e)) (q (w 0xcc008848d014e 0x9aa021c6cf00da 0x1f1c049800b00de 0x1b4246801500be) (w 0xcc03580110d9e 0x168c003852c80bf 0x1a44b480a509f2 0x24c01483cd11de))) (q (q (w 0x1b424680150086 0x1e01980110d9e 0x2c0038af900e1 0x594008806b0066) (w 0x10c02f806702b2 0x15ac15640078052 0xd04146861905a6 0x5400383090616)) (q (w 0x12343e38c1b0052 0x44367803300da 0x4460d87c100be 0xe845bf40078ea2) (w 0xcc36783230cea 0x364355804f036e 0x2cac187830d005e 0x1b3c0088015000e)))) (q (q (q (w 0x2484032402f8066 0x24c0a6809b1026 0x5400d802f091a 0x1b3c01980071656) (w 0x1843cf40078022 0xbe0bc8778802b 0x19c00380150f5a 0x306c3e08011060e)) (q (w 0x1e01d80250022 0x1543a840158e6a 0xcc0058010804b 0xfc4081803c8077) (w 0xcc19286f90872 0x10e437c40438022 0x545ae804304b2 0x13e4a580108087))) (q (q (w 0x1d44012803b0085 0x3600686ce804b 0xc4c00680010121 0x945ae80290362) (w 0x122006c055002a 0x363a8800d0052 0x13a012c0370011 0x1e7a01bc14b08f6)) (q (w 0x1cc01b803b9876 0x2d0c18681c4806f 0x1b3c289838509fa 0x60c3c040438022) (w 0xa402181af000a 0xcc3678605000e 0x4c07040058022 0x91c013829900ee))))) (q (q (q (q (w 0xc3c014833f038a 0xc00880330d9e 0x382001c011061a 0x144c0078013802e) (w 0x2e9c00280030bb6 0xa1c00886050d9e 0xa8c36286bb0d6e 0x81c01881ce8007)) (q (w 0x1b5436d83510006 0x2e9c14384e309ca 0x1814003802d0ac6 0x123c00886cf0016) (w 0x174019804f08fe 0x440ab82cc8007 0x1fc06d40058066 0x11c00140178106))) (q (q (w 0xe189800d006e 0x984444800f01bd 0x2c003834d040e 0x3e36780110066) (w 0xcc401580131111 0x9bc1388675001e 0x1b6c00280170bbe 0xabc14382ad0daa)) (q (w 0x440058605000e 0x123c23f86cf09f2 0x2b2c36740058066 0x3c002804e801f) (w 0x54004800d0006 0x35c3cd4003804a 0xa400883070eea 0x13f42848acc800b)))) (q (q (q (w 0x99413d825d0bbe 0x32c0ab8145000a 0x118c0258b1d0b7a 0xf042f48603098a) (w 0xe6c2ae811b0c72 0xa40d880070ab6 0x3401984030c52 0xc08880110d9e)) (q (w 0x3e017879e800b 0x1dd43cd8c3b077d 0x3e001801b001e 0x293a009c9750d9d) (w 0x95c031818107a6 0x440198029061e 0x15c36781ad0332 0x100c1898013061e))) (q (q (w 0x5e008800d0006 0xa4002800f0032 0xcc00184030626 0x27a43c04005801a) (w 0x994301864104ba 0x15ac2ae8639164a 0xa40d880070ab6 0x3401980030222)) (q (w 0x18a00cc0110d9e 0x55c0a2825700ae 0x4c00b8199035a 0x1b3c00680330626) (w 0x100c002800f0032 0x1eda002c0150006 0x3d400587af0046 0x1b3c01987bd0252)))))))) (q (q (q (q (q (w 0x18e430d801b0022 0x140d8855b0236 0xa4088865d001a 0x1ec3cf400f8006) (w 0x1eba00bc0290076 0x1edc4b2843511a2 0xc341878c3b0586 0x10400b879b0016)) (q (w 0x44432e87e116fe 0x1401481b10006 0x3c0198011001a 0x340d18012801b) (w 0x6c00786cf000a 0xe0018081002a 0x7a002c2fd0021 0x124c02740038006))) (q (q (w 0x24006c0030066 0x1e7c02287788013 0x8040db8404801f 0x2dfc01040139402) (w 0xc3440980130aba 0x1c005830f00a6 0xc0a68481146e 0x4e01980110d9e)) (q (w 0x2bd449784c113fd 0xa43fe81d90206 0x2ec472808b146e 0xc0a6803501be) (w 0x44019830f0016 0x4a417a805a802b 0x120451b80151026 0x1b3c472808b029a)))) (q (q (q (w 0x24b400180110066 0x197400988e50112 0xcc001802902b2 0x1b3c00580c68027) (w 0x72a00ac0330022 0x1ef459c86ad04ee 0x197400081bf002a 0x5343cf801301ea)) (q (w 0xa400481590006 0x4401986cf001e 0x1c39a801f0ea2 0x402680028003) (w 0x3e3e080510003 0x40c192803d0039 0xcc00883f10872 0x4c00586f88027))) (q (q (w 0x600080110066 0x156c0a08b9b0235 0x1d41e68a730b96 0x7243f085a30386) (w 0x427c801b0f5a 0x1b3c00180290016 0x1cc00480330022 0x140038735001e)) (q (w 0x1f8a002c03f0003 0x20043ff40018002 0xcc3c282a90c02 0x1d5c0088bd90006) (w 0x2f6400080af00b2 0x143cf8011001a 0x1d5c04c80388013 0x445ec80af0006))))) (q (w 0x3400480010cb2 0x44002879f17b2 0x3a428e80070e6a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h27 h28 h30 h31 h33 h44 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1098 u30 30) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3102 u116 116) u122 122)⟩,⟨(R u1 Z398 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2333,Z3328⟩,⟨Z635,(R u31 Z1563 31),(R u57 Z2503 57),Z3753⟩,⟨(R u1 Z817 1),(R u101 Z1890 101),Z2784,Z3993⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z456,Z1434,Z2356,Z3424⟩,⟨Z703,(R Z1653 u95 95),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3898⟩,⟨Z878,(R u101 Z1932 101),Z2810,Z4022⟩⟩,⟨⟨Z187,Z1201,Z2258,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z499 27),(R Z1497 u95 95),Z2382,Z3545⟩,⟨Z762,Z1755,Z2700,Z3934⟩,⟨(R u27 Z932 27),(R u101 (R u71 Z1999 71) 101),Z2869,Z4066⟩⟩,⟨⟨(R u71 Z328 71),Z1233,(R u37 Z2278 37),(R u128 Z3308 128)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1540,Z2435,Z3663⟩,⟨Z782,Z1831,Z2757,Z3964⟩,⟨(R (R Z1019 u82 82) u116 116),Z2064,(R u121 Z2935 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4156,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1112,Z2156,(R u57 Z3111 57)⟩,⟨Z440,(R Z1337 u122 122),Z2340,Z3372⟩,⟨Z653,(R u31 Z1568 31),Z2548,Z3769⟩,⟨(R u1 Z827 1),(R u101 Z1899 101),Z2791,Z4001⟩⟩,⟨⟨Z155,Z1186,Z2218,Z3158⟩,⟨Z460,Z1438,Z2365,Z3445⟩,⟨(R u31 (R u7 Z713 7) 31),Z1712,Z2613,Z3908⟩,⟨Z882,(R u101 Z1936 101),Z2817,Z4032⟩⟩,⟨⟨Z267,Z1205,Z2262,(R u128 Z3293 128)⟩,⟨(R Z515 u3 3),Z1528,Z2388,Z3609⟩,⟨Z769,Z1765,(R u37 Z2710 37),Z3940⟩,⟨(R (R Z964 u81 81) u91 91),Z2025,(R (R Z2883 u64 64) u184 184),Z4073⟩⟩,⟨⟨(R u7 Z338 7),(R u57 Z1244 57),(R u37 Z2290 37),(R u128 Z3314 128)⟩,⟨Z593,Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨Z795,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2764,Z3971⟩,⟨Z1023,(R u57 Z2076 57),(R u121 Z2941 121),Z4110⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1128 u82 82),(R Z2168 u122 122),(R u57 Z3123 57)⟩,⟨Z446,(R u31 (R u27 Z1352 27) 31),Z2344,Z3385⟩,⟨(R (R Z676 u30 30) u142 142),(R u31 Z1577 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3823⟩,⟨Z866,(R u37 Z1906 37),Z2796,Z4009⟩⟩,⟨⟨Z159,Z1193,Z2222,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z478,(R Z1443 u91 91),Z2370,Z3472⟩,⟨(R u31 (R u7 Z725 7) 31),Z1728,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3919⟩,⟨Z887,(R u101 Z1940 101),Z2834,Z4054⟩⟩,⟨⟨Z293,Z1217,Z2267,(R u128 Z3297 128)⟩,⟨Z546,Z1532,Z2404,Z3632⟩,⟨Z773,(R (R Z1791 u3 3) u33 33),(R u37 Z2719 37),Z3947⟩,⟨Z976,Z2030,(R Z2908 u116 116),Z4080⟩⟩,⟨⟨(R u7 Z342 7),(R u57 (R u27 Z1251 27) 57),(R u101 Z2307 101),Z3318⟩,⟨Z597,(R u31 (R u27 Z1554 27) 31),(R u128 Z2471 128),Z3696⟩,⟨Z799,(R Z1867 u116 116),Z2768,Z3978⟩,⟨Z1058,(R u121 Z2093 121),(R u121 Z3027 121),Z4118⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u31 (R u7 Z1146 7) 31),Z2185,(R u121 Z3136 121)⟩,⟨Z452,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2348,Z3412⟩,⟨Z687,Z1644,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3866⟩,⟨Z873,(R u37 Z1911 37),Z2804,Z4016⟩⟩,⟨⟨(R Z163 u3 3),Z1197,Z2253,(R Z3209 u122 122)⟩,⟨(R (R Z488 u66 66) u73 73),(R (R Z1472 u30 30) u157 157),Z2375,Z3501⟩,⟨(R u71 Z749 71),(R Z1735 u33 33),(R (R Z2643 u113 113) u116 116),Z3926⟩,⟨Z921,(R u37 (R u7 Z1973 7) 37),Z2856,Z4058⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1225,Z2272,(R u128 Z3303 128)⟩,⟨Z557,Z1536,Z2414,Z3644⟩,⟨Z777,Z1818,(R u101 Z2742 101),Z3959⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2054,(R u57 Z2926 57),Z4088⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1282 u73 73) u81 81) u91 91),Z2325,Z3323⟩,⟨(R Z621 u5 5),(R u31 (R u27 Z1558 27) 31),(R u57 Z2490 57),Z3743⟩,⟨Z806,(R u37 Z1875 37),Z2772,Z3986⟩,⟨Z1077,Z2117,(R u121 Z3039 121),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4149,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1100 u30 30) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u1 Z402 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3351⟩,⟨(R (R Z647 u69 69) u73 73),(R u31 (R u27 Z1564 27) 31),(R Z2511 u33 33),Z3754⟩,⟨(R u1 Z819 1),(R u101 Z1891 101),Z2786,Z3995⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z457,Z1435,Z2359,Z3425⟩,⟨Z704,(R u101 (R u65 Z1692 65) 101),Z2594,Z3900⟩,⟨Z879,(R u101 Z1933 101),Z2811,Z4026⟩⟩,⟨⟨(R Z189 u66 66),Z1202,Z2259,(R Z3263 u95 95)⟩,⟨(R u27 Z503 27),Z1498,Z2383,Z3550⟩,⟨Z764,(R Z1760 u66 66),(R u37 Z2703 37),Z3936⟩,⟨(R u27 Z935 27),(R u101 (R u71 Z2000 71) 101),Z2875,Z4068⟩⟩,⟨⟨(R u71 Z330 71),Z1235,(R u37 Z2281 37),(R u128 Z3309 128)⟩,⟨Z574,Z1541,Z2437,Z3665⟩,⟨Z787,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2758,Z3965⟩,⟨(R (R Z1020 u82 82) u116 116),(R u57 Z2067 57),(R u121 Z2937 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4157,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1123 u82 82),(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨Z441,(R (R Z1338 u82 82) u122 122),Z2341,Z3373⟩,⟨Z665,(R u31 Z1569 31),Z2551,Z3816⟩,⟨(R u1 Z828 1),(R u101 Z1901 101),Z2792,Z4002⟩⟩,⟨⟨Z156,Z1187,Z2219,Z3166⟩,⟨Z462,Z1439,Z2366,Z3446⟩,⟨(R u7 Z714 7),Z1723,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3910⟩,⟨Z883,(R u101 Z1937 101),Z2829,Z4050⟩⟩,⟨⟨(R Z269 u5 5),Z1206,Z2263,(R u128 Z3294 128)⟩,⟨Z526,Z1529,Z2389,Z3610⟩,⟨Z770,Z1773,(R u37 Z2712 37),Z3942⟩,⟨(R (R Z969 u81 81) u91 91),Z2026,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4075⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1245 57),(R u37 Z2291 37),(R u128 Z3315 128)⟩,⟨Z594,Z1545,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z796,Z1846,Z2765,Z3972⟩,⟨Z1041,(R u57 Z2080 57),(R u121 Z2944 121),Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u7 Z1135 7),(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨Z447,(R u31 (R u27 Z1353 27) 31),Z2345,Z3386⟩,⟨(R (R Z677 u30 30) u142 142),Z1606,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3824⟩,⟨Z868,(R u37 Z1907 37),Z2797,Z4010⟩⟩,⟨⟨Z160,Z1194,Z2250,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z479,(R Z1444 u91 91),Z2372,Z3488⟩,⟨(R u71 Z736 71),Z1729,Z2639,Z3920⟩,⟨Z917,(R u101 Z1941 101),Z2837,Z4055⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1219,Z2268,(R u128 Z3298 128)⟩,⟨Z547,Z1533,Z2406,Z3633⟩,⟨Z774,Z1799,(R Z2722 u181 181),Z3951⟩,⟨Z982,Z2031,(R u57 Z2923 57),Z4083⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1253 57),(R u101 Z2311 101),Z3319⟩,⟨Z598,(R u31 Z1555 31),Z2472,Z3701⟩,⟨Z800,(R Z1868 u116 116),Z2769,Z3981⟩,⟨(R (R Z1072 u69 69) u81 81),(R u121 Z2096 121),(R u121 Z3028 121),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1148 7),Z2188,(R u121 Z3137 121)⟩,⟨Z453,Z1431,Z2349,Z3413⟩,⟨Z694,(R u128 Z1648 128),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3868⟩,⟨Z875,(R u37 Z1913 37),Z2806,Z4018⟩⟩,⟨⟨(R Z164 u3 3),Z1198,Z2254,Z3211⟩,⟨Z493,(R Z1494 u95 95),Z2376,Z3506⟩,⟨Z758,(R Z1737 u33 33),(R (R Z2644 u113 113) u116 116),Z3928⟩,⟨(R u27 Z922 27),(R u37 (R u7 Z1974 7) 37),Z2859,Z4059⟩⟩,⟨⟨(R u71 Z319 71),Z1226,Z2273,(R u128 Z3304 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1537,Z2420,Z3645⟩,⟨Z778,Z1819,Z2753,Z3960⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2056,(R u57 Z2927 57),Z4090⟩⟩,⟨⟨(R u1 Z389 1),Z1288,Z2329,Z3324⟩,⟨(R Z623 u5 5),(R u31 (R u27 Z1559 27) 31),(R u57 Z2493 57),Z3746⟩,⟨Z808,(R u37 Z1876 37),Z2773,Z3987⟩,⟨Z1088,Z2126,(R Z3050 u91 91),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4152,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1101 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u1 Z405 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2336,Z3352⟩,⟨(R (R Z651 u69 69) u73 73),(R u31 (R u27 Z1565 27) 31),Z2541,Z3756⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),Z2788,Z3997⟩⟩,⟨⟨Z141,Z1183,Z2201,(R u121 Z3149 121)⟩,⟨Z458,Z1436,Z2361,Z3430⟩,⟨Z705,(R u101 (R u65 Z1698 65) 101),Z2606,Z3902⟩,⟨Z880,(R u101 Z1934 101),Z2813,Z4027⟩⟩,⟨⟨Z247,Z1203,Z2260,(R u128 Z3291 128)⟩,⟨(R u27 Z509 27),(R Z1499 u95 95),Z2385,Z3551⟩,⟨Z765,(R Z1761 u66 66),(R u37 Z2706 37),Z3938⟩,⟨(R Z940 u3 3),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 (R u27 Z1239 27) 57),(R u37 Z2284 37),(R u128 Z3310 128)⟩,⟨Z588,Z1542,Z2439,Z3666⟩,⟨Z788,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2760,Z3967⟩,⟨(R Z1021 u116 116),(R u57 Z2070 57),(R u121 Z2938 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4163,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1125 u82 82),(R Z2166 u122 122),(R u57 Z3116 57)⟩,⟨Z443,(R (R Z1339 u82 82) u122 122),Z2342,Z3382⟩,⟨(R (R Z673 u30 30) u142 142),(R u31 (R u27 Z1571 27) 31),Z2560,Z3820⟩,⟨(R Z833 u145 145),(R u101 (R Z1904 u69 69) 101),Z2793,Z4004⟩⟩,⟨⟨Z157,Z1189,Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z464,Z1440,Z2367,Z3449⟩,⟨(R u31 (R u7 Z722 7) 31),Z1724,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3914⟩,⟨Z884,(R u101 Z1938 101),Z2830,Z4052⟩⟩,⟨⟨(R Z270 u5 5),Z1213,Z2264,(R u128 Z3295 128)⟩,⟨(R (R Z540 u73 73) u91 91),Z1530,Z2392,Z3612⟩,⟨Z771,(R (R Z1787 u3 3) u33 33),(R u37 Z2714 37),Z3944⟩,⟨Z970,Z2028,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4077⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u27 Z1248 27) 57),(R Z2299 u173 173),(R u128 Z3316 128)⟩,⟨Z595,Z1546,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z797,(R Z1865 u116 116),Z2766,Z3973⟩,⟨(R Z1049 u5 5),(R u57 Z2083 57),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u31 (R u7 Z1137 7) 31),Z2170,Z3129⟩,⟨Z450,(R u27 Z1355 27),Z2346,Z3388⟩,⟨Z680,(R u31 Z1614 31),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3825⟩,⟨Z869,(R u37 Z1908 37),Z2798,Z4011⟩⟩,⟨⟨Z161,Z1195,Z2251,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z482,(R Z1445 u91 91),Z2373,Z3495⟩,⟨(R u71 Z742 71),Z1732,(R (R Z2641 u113 113) u116 116),Z3922⟩,⟨Z918,(R u37 (R u7 Z1962 7) 37),Z2843,Z4056⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1221,Z2269,(R u128 Z3299 128)⟩,⟨Z548,Z1534,Z2408,Z3635⟩,⟨Z775,Z1814,(R u101 Z2729 101),Z3956⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2033,(R u57 Z2924 57),Z4084⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1254 57),(R u101 Z2317 101),Z3321⟩,⟨Z599,(R u31 Z1556 31),(R u128 Z2480 128),Z3703⟩,⟨Z801,(R Z1869 u116 116),Z2770,Z3983⟩,⟨(R (R Z1075 u69 69) u81 81),(R u121 Z2102 121),(R u121 Z3036 121),Z4130⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u31 (R u7 Z1149 7) 31),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z454,Z1432,Z2353,Z3415⟩,⟨Z699,Z1649,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3870⟩,⟨Z876,(R u37 Z1914 37),Z2807,Z4019⟩⟩,⟨⟨Z184,Z1199,Z2256,(R u31 Z3226 31)⟩,⟨(R u27 Z496 27),(R Z1495 u95 95),Z2377,Z3519⟩,⟨Z759,Z1749,(R Z2645 u116 116),Z3930⟩,⟨Z924,(R u101 (R u71 Z1988 71) 101),Z2862,Z4061⟩⟩,⟨⟨(R u71 Z321 71),Z1227,Z2274,(R u128 Z3305 128)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1538,Z2430,Z3651⟩,⟨Z779,Z1822,Z2754,Z3961⟩,⟨(R Z1017 u82 82),Z2060,(R u57 Z2928 57),Z4092⟩⟩,⟨⟨(R u1 Z392 1),Z1296,Z2330,Z3325⟩,⟨(R Z625 u5 5),(R u31 (R u27 Z1560 27) 31),(R u57 Z2497 57),Z3749⟩,⟨Z809,(R u37 Z1885 37),Z2776,Z3990⟩,⟨Z1089,Z2135,Z3052,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4154,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z1102 u30 30) u150 150),Z2154,(R u57 Z3110 57)⟩,⟨(R Z410 u137 137),(R (R Z1336 u82 82) u122 122),Z2339,Z3353⟩,⟨Z652,(R u31 (R u27 Z1566 27) 31),Z2547,Z3757⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),Z2790,Z3999⟩⟩,⟨⟨Z152,Z1184,Z2217,(R u121 Z3150 121)⟩,⟨Z459,Z1437,Z2362,Z3443⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1703 65) 101),Z2610,Z3904⟩,⟨Z881,(R u101 Z1935 101),Z2815,Z4030⟩⟩,⟨⟨Z264,Z1204,Z2261,(R u128 Z3292 128)⟩,⟨(R u27 Z512 27),Z1527,Z2386,Z3608⟩,⟨Z768,(R Z1763 u66 66),(R u37 Z2708 37),Z3939⟩,⟨Z950,Z2022,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z1242 57),(R u37 Z2287 37),(R u128 Z3311 128)⟩,⟨Z591,Z1543,Z2450,Z3668⟩,⟨Z790,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2762,Z3969⟩,⟨(R (R Z1022 u82 82) u116 116),(R u57 Z2074 57),(R u121 Z2940 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4164,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1127 u82 82),(R Z2167 u122 122),(R u57 Z3117 57)⟩,⟨Z444,(R (R Z1340 u82 82) u122 122),Z2343,Z3384⟩,⟨(R (R Z675 u30 30) u142 142),(R u31 (R u27 Z1572 27) 31),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3821⟩,⟨Z865,Z1905,Z2794,Z4006⟩⟩,⟨⟨Z158,Z1191,Z2221,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z465,(R Z1442 u91 91),Z2368,Z3469⟩,⟨(R u7 Z723 7),Z1726,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3916⟩,⟨Z885,(R u101 Z1939 101),Z2832,Z4053⟩⟩,⟨⟨Z287,Z1215,Z2265,(R u128 Z3296 128)⟩,⟨(R (R Z545 u73 73) u91 91),Z1531,Z2394,Z3613⟩,⟨Z772,(R (R Z1788 u3 3) u33 33),(R u37 Z2716 37),Z3945⟩,⟨Z971,Z2029,(R u128 Z2893 128),Z4078⟩⟩,⟨⟨(R u7 Z341 7),(R u57 (R u27 Z1250 27) 57),(R u101 Z2304 101),Z3317⟩,⟨Z596,Z1552,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691⟩,⟨Z798,Z1866,Z2767,Z3976⟩,⟨Z1051,(R Z2086 u33 33),(R u121 Z3026 121),Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1139 7),Z2181,(R u121 Z3132 121)⟩,⟨Z451,(R u31 (R u27 Z1358 27) 31),Z2347,Z3390⟩,⟨Z682,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3854⟩,⟨Z871,(R u37 Z1910 37),Z2799,Z4013⟩⟩,⟨⟨(R Z162 u3 3),Z1196,Z2252,(R u128 Z3198 128)⟩,⟨Z485,Z1447,Z2374,Z3496⟩,⟨(R u71 Z746 71),(R Z1734 u33 33),(R (R Z2642 u113 113) u116 116),Z3924⟩,⟨(R u27 Z919 27),(R u37 (R u7 Z1971 7) 37),Z2855,Z4057⟩⟩,⟨⟨(R u7 Z304 7),Z1223,Z2270,(R u128 Z3300 128)⟩,⟨Z551,Z1535,Z2411,Z3639⟩,⟨Z776,Z1817,(R u101 Z2736 101),Z3958⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2034,(R u57 Z2925 57),Z4086⟩⟩,⟨⟨(R Z360 u136 136),(R u121 Z1268 121),(R u101 Z2322 101),Z3322⟩,⟨(R Z620 u5 5),(R u31 Z1557 31),Z2483,Z3742⟩,⟨Z803,(R Z1870 u116 116),Z2771,Z3984⟩,⟨Z1076,(R Z2112 u73 73),(R u121 Z3037 121),Z4134⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1171 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3142 121)⟩,⟨Z455,Z1433,Z2354,Z3417⟩,⟨Z701,(R u128 Z1651 128),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3896⟩,⟨Z877,(R Z1931 u166 166),Z2808,Z4021⟩⟩,⟨⟨Z186,Z1200,Z2257,(R u31 Z3231 31)⟩,⟨Z497,(R Z1496 u95 95),Z2379,Z3524⟩,⟨Z761,Z1752,(R Z2646 u113 113),Z3932⟩,⟨(R u27 Z926 27),(R u101 (R u71 Z1997 71) 101),Z2863,Z4063⟩⟩,⟨⟨(R u71 Z327 71),Z1228,Z2275,(R u128 Z3306 128)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1539,Z2432,Z3661⟩,⟨Z780,Z1825,Z2755,Z3962⟩,⟨(R (R Z1018 u82 82) u116 116),Z2061,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4094⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2332,Z3327⟩,⟨Z628,(R u31 Z1562 31),(R u57 Z2499 57),Z3752⟩,⟨(R u1 Z814 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2781,Z3991⟩,⟨(R (R Z1097 u30 30) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3097 128),Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
