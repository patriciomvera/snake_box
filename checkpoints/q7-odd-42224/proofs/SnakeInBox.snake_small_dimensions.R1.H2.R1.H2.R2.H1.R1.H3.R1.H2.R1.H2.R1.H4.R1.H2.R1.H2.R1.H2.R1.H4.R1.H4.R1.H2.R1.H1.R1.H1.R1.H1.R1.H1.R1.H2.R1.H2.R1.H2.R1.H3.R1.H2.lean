import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2327661 : Store4 := (node (node (node (node (node (lf 286725) (lf 15638257833) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 1153060609606779068) (lf 12819095703) (lf 12819095703)) (node (lf 3288670225) (lf 3449251) (lf 3288670225) (lf 3288670225)) (lf 175926223028256)) (node (node (lf 918828891648401540) (lf 8523735147) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351717) (lf 3162371) (lf 1351717) (lf 1351717)) (node (lf 11437512784544503578646) (lf 1277980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14765670596)) (node (node (lf 1243008891726479364) (lf 2056371) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 26940786663461) (lf 3195179) (lf 26940786663461) (lf 26940786663461)) (lf 9224227824150619963546) (lf 16980353229)) (node (node (lf 102814874558611) (lf 16980599019) (lf 102814874558611) (lf 102814874558611)) (node (lf 8707709974640019669132) (lf 3473729) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 69823350956087) (lf 15906709701))) (node (node (node (lf 1409392645) (lf 15906726059) (lf 1409392645) (lf 1409392645)) (node (lf 4362346527) (lf 14093884496544902529086) (lf 4362346527) (lf 4362346527)) (node (lf 450611) (lf 3391869) (lf 450611) (lf 450611)) (lf 13758931077)) (node (node (lf 9731940489) (lf 140203773485231) (lf 9731940489) (lf 9731940489)) (node (lf 11611185315) (lf 3293443) (lf 11611185315) (lf 11611185315)) (node (lf 12416639145) (lf 138549740404776) (lf 12416639145) (lf 12416639145)) (lf 14832853203)) (node (node (lf 1286293) (lf 8523800679) (lf 1286293) (lf 1286293)) (node (lf 10994736874783114616866) (lf 3391797) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 103916399599773) (lf 8523604059)) (node (node (lf 1286173) (lf 17114816731) (lf 1286173) (lf 1286173)) (node (lf 12819226795) (lf 3195211) (lf 12819226795) (lf 12819226795)) (lf 106115691405487) (lf 1892455))) (node (node (node (lf 7231862348606289805445) (lf 8389501005) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805829789) (lf 141304358985967) (lf 10805829789) (lf 10805829789)) (node (lf 3959873587) (lf 3539325) (lf 3959873587) (lf 3959873587)) (lf 14832738501)) (node (node (lf 1543675923) (lf 1007735) (lf 1543675923) (lf 1543675923)) (node (lf 30239321546787) (lf 3383707) (lf 30239321546787) (lf 30239321546787)) (node (lf 1581241) (lf 1490998) (lf 1581241) (lf 1581241)) (lf 1810525)) (node (node (lf 12282224791) (lf 2097336) (lf 12282224791) (lf 12282224791)) (node (lf 129204227498147) (lf 3359031) (lf 129204227498147) (lf 129204227498147)) (lf 139100905906333) (lf 6376103969)) (node (node (lf 8117414157133615939732) (lf 2072701) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737416622121) (lf 3514795) (lf 35737416622121) (lf 35737416622121)) (lf 140200551866551) (lf 130857454854370))) (node (node (node (lf 92368641532036) (lf 16980484301) (lf 92368641532036) (lf 92368641532036)) (node (lf 11208532131) (lf 17249067261) (lf 11208532131) (lf 11208532131)) (node (lf 20669939748) (lf 3441023) (lf 20669939748) (lf 20669939748)) (lf 8707854109071898083468)) (node (node (lf 10403111059) (lf 811059) (lf 10403111059) (lf 10403111059)) (node (lf 819750800968704162) (lf 3211543) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 11585104749883086422042) (lf 1884262) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8389369885)) (node (node (lf 101165137297544) (lf 8389615707) (lf 101165137297544) (lf 101165137297544)) (node (lf 11068532859376786243596) (lf 3359035) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 35738356244511) (lf 1859747)) (node (node (lf 10805829783) (lf 208915598770268) (lf 10805829783) (lf 10805829783)) (node (lf 3288703017) (lf 3457393) (lf 3288703017) (lf 3288703017)) (lf 140200551833759) (lf 860263)))) (node (node (node (node (lf 141839281831940) (lf 1908905) (lf 141839281831940) (lf 141839281831940)) (node (lf 14966841503) (lf 1139548160517701820) (lf 14966841503) (lf 14966841503)) (node (lf 4362477585) (lf 3187075) (lf 4362477585) (lf 4362477585)) (lf 175926222913568)) (node (node (lf 148437157003280) (lf 8523735143) (lf 148437157003280) (lf 148437157003280)) (node (lf 2751766563) (lf 3195139) (lf 2751766563) (lf 2751766563)) (node (lf 105015777091735) (lf 138548935098396) (lf 105015777091735) (lf 105015777091735)) (lf 14765670548)) (node (node (lf 10537312403) (lf 1859795) (lf 10537312403) (lf 10537312403)) (node (lf 10920940892388331929636) (lf 3309867) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 9224218816401005428890) (lf 14832738461)) (node (node (lf 120409073885339) (lf 16980599003) (lf 120409073885339) (lf 120409073885339)) (node (lf 8707709976289488437388) (lf 3506497) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 69823350956079) (lf 129757943185572))) (node (node (node (lf 10000343173) (lf 9224444023324234498218) (lf 10000343173) (lf 10000343173)) (node (lf 35736342732817) (lf 14093884496544902398014) (lf 35736342732817) (lf 35736342732817)) (node (lf 483379) (lf 3416479) (lf 483379) (lf 483379)) (lf 1613957)) (node (node (lf 11879456905) (lf 202317522370664) (lf 11879456905) (lf 11879456905)) (node (lf 11611218085) (lf 3449251) (lf 11611218085) (lf 11611218085)) (node (lf 1515703) (lf 100067101294636) (lf 1515703) (lf 1515703)) (lf 16846135515)) (node (node (lf 1220741) (lf 8523800631) (lf 1220741) (lf 1220741)) (node (lf 10994736881380318601250) (lf 3424565) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 139100906021037) (lf 8523603999)) (node (node (lf 121506840682651) (lf 17114816699) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819226791) (lf 3244363) (lf 12819226791) (lf 12819226791)) (lf 106115691405471) (lf 65428391780391))) (node (node (node (lf 1122313) (lf 8389500973) (lf 1122313) (lf 1122313)) (node (lf 10805813393) (lf 1153061709118554334) (lf 10805813393) (lf 10805813393)) (node (lf 12550856883) (lf 3359103) (lf 12550856883) (lf 12550856883)) (lf 15906480325)) (node (node (lf 1812111379) (lf 974899) (lf 1812111379) (lf 1812111379)) (node (lf 30239724216359) (lf 3211535) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515689) (lf 138550679928886) (lf 1515689) (lf 1515689)) (lf 8389369947)) (node (node (lf 100066162565266) (lf 1900728) (lf 100066162565266) (lf 100066162565266)) (node (lf 129205167038635) (lf 3408183) (lf 129205167038635) (lf 129205167038635)) (lf 1564735) (lf 193520355475488)) (node (node (lf 8117414155484147122316) (lf 1711436586065690716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3288719401) (lf 3359079) (lf 3288719401) (lf 3288719401)) (lf 140200551866543) (lf 127558852821158))) (node (node (node (lf 95118293082253) (lf 16980484269) (lf 95118293082253) (lf 95118293082253)) (node (lf 11476983971) (lf 17249067201) (lf 11476983971) (lf 11476983971)) (node (lf 20669939732) (lf 3473791) (lf 20669939732) (lf 20669939732)) (lf 1794259)) (node (node (lf 1220629) (lf 13651140118577370775602) (lf 1220629) (lf 1220629)) (node (lf 1035923583082487970) (lf 3408169) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7010609527555859234970) (lf 2064508) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 68725718491165)) (node (node (lf 101165808402568) (lf 8389615675) (lf 101165808402568) (lf 101165808402568)) (node (lf 130303739076749) (lf 3375425) (lf 130303739076749) (lf 130303739076749)) (lf 69823350956091) (lf 15772475619)) (node (node (lf 12819112095) (lf 141304224653533) (lf 12819112095) (lf 12819112095)) (node (lf 4362477613) (lf 3482023) (lf 4362477613) (lf 4362477613)) (lf 9371810785588483047582) (lf 7047274537)))) (node (node (node (node (lf 1335429) (lf 7315742763) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 2089087) (lf 1318945) (lf 1318945)) (node (lf 106114751766697) (lf 3219847) (lf 106114751766697) (lf 106114751766697)) (lf 7121298999747529801888)) (node (node (lf 1302673) (lf 8523735087) (lf 1302673) (lf 1302673)) (node (lf 3020234789) (lf 3227907) (lf 3020234789) (lf 3020234789)) (node (lf 855785096552530086) (lf 100066832859176) (lf 855785096552530086) (lf 855785096552530086)) (lf 14094467220)) (node (node (lf 1220755) (lf 1728691) (lf 1220755) (lf 1220755)) (node (lf 10920940892388331929608) (lf 3522861) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 9224227823600260169882) (lf 16980353181)) (node (node (lf 981871590655615122) (lf 16980598971) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819243183) (lf 3522881) (lf 12819243183) (lf 12819243183)) (lf 69823350956063) (lf 127558517031076))) (node (node (node (lf 13221568645) (lf 1941613) (lf 13221568645) (lf 13221568645)) (node (lf 4362346525) (lf 14093884496544365527102) (lf 4362346525) (lf 4362346525)) (node (lf 417827) (lf 3441021) (lf 417827) (lf 417827)) (lf 181426532859980)) (node (node (lf 14026940553) (lf 202317522337840) (lf 14026940553) (lf 14026940553)) (node (lf 11611185285) (lf 3482023) (lf 11611185285) (lf 11611185285)) (node (lf 12953526441) (lf 1409068) (lf 12953526441) (lf 12953526441)) (lf 14832853147)) (node (node (lf 10537312389) (lf 7986798647) (lf 10537312389) (lf 10537312389)) (node (lf 102816082665643) (lf 3473717) (lf 102816082665643) (lf 102816082665643)) (lf 139100906021021) (lf 14967062686)) (node (node (lf 6936696433977169445004) (lf 16846250171) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16040452263) (lf 3318163) (lf 16040452263) (lf 16040452263)) (lf 105015911309487) (lf 108203214782563847118798886))) (node (node (node (lf 11342520453) (lf 16980484331) (lf 11342520453) (lf 11342520453)) (node (lf 12953329821) (lf 1153061709118554302) (lf 12953329821) (lf 12953329821)) (node (lf 12550824099) (lf 3383707) (lf 12550824099) (lf 12550824099)) (lf 13758931085)) (node (node (lf 5570207763) (lf 1007715) (lf 5570207763) (lf 5570207763)) (node (lf 56628540153895) (lf 3244303) (lf 56628540153895) (lf 56628540153895)) (node (lf 11585104751532957909034) (lf 1523770) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 68725718605853)) (node (node (lf 87970997764232) (lf 8523849851) (lf 87970997764232) (lf 87970997764232)) (node (lf 1417261) (lf 3424567) (lf 1417261) (lf 1417261)) (lf 35738356244535) (lf 1892579)) (node (node (lf 8117414157133615890572) (lf 208915598884972) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362477615) (lf 3375473) (lf 4362477615) (lf 4362477615)) (lf 140200551866527) (lf 130857387704486))) (node (node (node (lf 95118293049477) (lf 15906480301) (lf 95118293049477) (lf 95118293049477)) (node (lf 12013854883) (lf 17249050817) (lf 12013854883) (lf 12013854883)) (node (lf 20669825044) (lf 3539327) (lf 20669825044) (lf 20669825044)) (lf 1728659)) (node (node (lf 1946329107) (lf 2056419) (lf 1946329107) (lf 1946329107)) (node (lf 1035927981531660455) (lf 3457321) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 9224227824150620029098) (lf 2080894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16980353243)) (node (node (lf 101165808386184) (lf 8523833403) (lf 101165808386184) (lf 101165808386184)) (node (lf 8707709976289488486564) (lf 3408193) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 35738356211759) (lf 15504007331)) (node (node (lf 10671579287) (lf 1153060609606910172) (lf 10671579287) (lf 10671579287)) (node (lf 35737416572945) (lf 3539313) (lf 35737416572945) (lf 35737416572945)) (lf 1581121) (lf 860201)))) (node (node (node (node (lf 10872832132) (lf 7181459499) (lf 10872832132) (lf 10872832132)) (node (lf 35736342749213) (lf 14093884496544902529118) (lf 35736342749213) (lf 35736342749213)) (node (lf 864788446912512144) (lf 3375485) (lf 864788446912512144) (lf 864788446912512144)) (lf 1679557)) (node (node (lf 11678236816) (lf 140203773485287) (lf 11678236816) (lf 11678236816)) (node (lf 2751766533) (lf 3252619) (lf 2751766533) (lf 2751766533)) (node (lf 855785096552530070) (lf 1376296) (lf 855785096552530070) (lf 855785096552530070)) (lf 14765555860)) (node (node (lf 10537312403) (lf 137454121795762) (lf 10537312403) (lf 10537312403)) (node (lf 8560118009301034123428) (lf 3375413) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557187757) (lf 1826911)) (node (node (lf 981886983952621714) (lf 17114816747) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11745452199) (lf 3547567) (lf 11745452199) (lf 11745452199)) (lf 69823216705591) (lf 129757540286628))) (node (node (node (lf 13221666949) (lf 8389501035) (lf 13221666949) (lf 13221666949)) (node (lf 4362346513) (lf 14093884494345342271550) (lf 4362346513) (lf 4362346513)) (node (lf 417811) (lf 3473789) (lf 417811) (lf 417811)) (lf 15705260236)) (node (node (lf 11879587985) (lf 202317388120112) (lf 11879587985) (lf 11879587985)) (node (lf 1368103) (lf 3547567) (lf 1368103) (lf 1368103)) (node (lf 12953526441) (lf 102266795671606) (lf 12953526441) (lf 12953526441)) (lf 14967070931)) (node (node (lf 152834129715218) (lf 2097384) (lf 152834129715218) (lf 152834129715218)) (node (lf 102815948431523) (lf 3522869) (lf 102815948431523) (lf 102815948431523)) (lf 106115557073053) (lf 778333)) (node (node (lf 8117288054694580748428) (lf 16846119099) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16040583343) (lf 3490145) (lf 16040583343) (lf 16040583343)) (lf 105015911309471) (lf 131407277777063))) (node (node (node (lf 11342585993) (lf 15906726061) (lf 11342585993) (lf 11342585993)) (node (lf 12953329809) (lf 1148555359906676926) (lf 12953329809) (lf 12953329809)) (node (lf 12550824083) (lf 3408255) (lf 12550824083) (lf 12550824083)) (lf 15906611405)) (node (node (lf 1812127763) (lf 1007667) (lf 1812127763) (lf 1812127763)) (node (lf 100617059360931) (lf 3178773) (lf 100617059360931) (lf 100617059360931)) (node (lf 11585104751532957909018) (lf 1572928) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8389369933)) (node (node (lf 101165808402580) (lf 8389615723) (lf 101165808402580) (lf 101165808402580)) (node (lf 11068262641749675245580) (lf 3522871) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 35738356244527) (lf 1925347)) (node (node (lf 2214846491) (lf 208915598884956) (lf 2214846491) (lf 2214846491)) (node (lf 35737416605737) (lf 3408241) (lf 35737416605737) (lf 35737416605737)) (lf 140200551833775) (lf 1908841))) (node (node (node (lf 112711552966797) (lf 1957999) (lf 112711552966797) (lf 112711552966797)) (node (lf 8338730055520019054755) (lf 141304291885248) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11437512784544503578662) (lf 100066027552796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832787653)) (node (node (lf 1946329093) (lf 2056403) (lf 1946329093) (lf 1946329093)) (node (lf 1035927981531652258) (lf 3522857) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9224227824150620029082) (lf 138553901154406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14832853149)) (node (node (lf 102815008792731) (lf 17114833147) (lf 102815008792731) (lf 102815008792731)) (node (lf 8707709976289488486540) (lf 3440961) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 35738356211743) (lf 15772442787)) (node (node (lf 12819095707) (lf 1153060609606910140) (lf 12819095707) (lf 12819095707)) (node (lf 4362477609) (lf 3359091) (lf 4362477609) (lf 4362477609)) (lf 175926223028272) (lf 1908967)))))
set_option maxRecDepth 524288 in
private def p2327661 : Prog := (q (q (ReplayFast.packedGroup 6 0x6641938337033e0cec095825303ee08cc02b811b007606dc11880f9065a03fc1af8211041e083419c808504ee0c4418782e5056a05ac0c881eb0306004c0624085846208cc0d881b30372068c0d3835902da0c840cd819d03160d7400380d1000a082c19a821f03220bd417e807b05ca01dc06d83630565015e07f8231059a0aac0b582df061a06441618183024609dc10f8153010a0c840d8804903460bb402b819b052e01440e6419f85320d0a0ccc12b06e9064607f836e82030644080833c832304ac1ba833d04920ce20c3c26906ba07920c2c1c104320d4a026c1c30099035e08980d682f70ce412683308267090c0cf81e6824f09f40e381b103a5048e1188360809b01340c481a6820706ac0c7400f8342003c0d1410184960cc2077c29f0691039619981c5063d037e100813304a5036e04781030305033e04a8184813f08440dd827880bf084c13a403f807e0472017c10902c2089a015c1c30331001608a80cf000a04040a48049024e08fc09e814300be00ac04f80de805701fc01780e5004e00ac02a805d024600e204fc217030d017e06780050202052408a801f0036063c06c816903be0afc136807f00be05ec04f80ef01b6082a0c3c21d031d049e06780050202052408a81270152076404f8191030e063c10b82bf01c201fc1a3419183b202a40d081e70386085c0c74127800a04040a4828b050201240c8403f807e0432080c14900c609bc1aa812681e7040407981c8857f09b416c42b1838606fc0c7413f84de018c09f42a5814e028c152412184960482039c06300e50abe16881bd04f90a0608a828082af04c41b9407d83b601f205dc17f0306055c04780228137026c05d415f83f6057a009c01305ad01e603c80528547046c08c803f05450a3615882be836b0c840a7832c81d7084c146405b8032016a005c0570016016a074c25506c1027e07480eb013d047e0da811e80f3017403c8058807b00f408d40c182120b9416782af018205fa133c049034d096609982578406094a123c0950092015a08fc25904ed030608f80c10231074612582550212091c08f80c102320b1c1558313061a0742123c25505a60b54184831903a309dc0e88246836f0644133415d845e0b2c1af82fd036606dc12b82e502b9057e07f80c282bb05fc0c1815f02ba023c178437583fe094a1b9c29b04a10b2e165827886e3083c12b8274840b07e4102409983e602641b4436f83fa08b214ac29905290db60ea81f286d709140d1415f82be0226044818085af021402e40ed81d603b414a428b822a0a2a162c11700c204fa090c10902c204820c8c2c503220bb2115c2d704550da60f981f101da02e207cc21301f20d7a03bc159030201dc09b40f181e2058c0bf42a381460a8a0b3c16705110d9e0ad82c286cb02340c0436381e2055c0bf431584360a0a0fac0af03e908960ad8224860b05ac116428784460924143426184c20854141430182c6059401142fb83aa07fc0f1422584ba09241118288839307240e582f08167092c0598225023e0c0414442f985f20b741648344858703fc0bf400380060b0c06442f981ee05fa113c24b023d01f611381f0807301f401c805285db08fc0d14185820a04b40c24281819e0a040c74209822e08240c742e7822e06ac0e18061031e09b409f410d821a043c15242d9822a050a162c23f03490afe084811e80bf052402f400385da000a0b6c30502d90a8e18282a2856b0b9c15f42a985ce0b120b5c2fb05f1008e15a802280070aa4001405f8226017a088c11102d502fe07380be85470a8c001407b862a0b62017c02f00f508ee18a823a8517033c09e428184da04f213fc0d1013d09060898149041309b4069813c83eb087c0fa414184aa09da09dc141048204ea0d6c109041106ae0d581ad027d01b600d806c82f304241a2417782ee05e4013424784aa0a2a0eec01b012601d20d4c1dd048d065e11f828104fe06a40cb4361837209da1a7c1c503450af61a782bc86bf09d4165c2d7045d098e13082cb04c50ace159802285a3097c19e42b185a20ac416d8180861704c4128430382660942175c01f01c10ab615682bc831b0bac0c642a180720a8215bc08d0305038e00f80e2854301f40334209849a02d408f415581f6084c12d815504ea0c2c0bf4197832e08240c74041800601041508303056d098e11f81a104c2098c1aec187031d0d6e0cd81a085d3012c0d2428f82160462146c25504e905be1478231051905ae12581670241017e0b5802700be05bc09f416b819a05aa102c223045505b6174818c82d705b409e416982e605d40134127819e050a06cc16902d5035e0b881268197035c06c820501950d6612181a286af0a641274355822e0454003435384be09f21a8c25b04ed0a7614e825082d705ac013407b81ca01ec013434f855a0b321a6c19b03450d2e16482dc85830c14160434983fe093a178c023031a0acc18282e885df0bc417742d786120bda157c2af05ad0c4e18a831286030c6416ac30105a90bfe0cd8246859f0abc1674045808a06740d1423b85fe08ea1a3c01b004d0d160528118817f026c05f430b85ba0c261858308868704ac12842f3862a0bca153c31505a10a9600182a705490d06084811a85cb0abc17242cb837a07040c742ab85560b2a164c30b0591099e1338269031d) (ReplayFast.packedGroup 6 0x82004c25900920cd412d827506a208340d88017008a0d3401d836b001e0bb41ac835d00d6002403e8061045201e4042812b0016017403380290019008612c8326803b07e40ae401b80ee036c01183630236046415982a501460b0401980350272016c0644019806e0cf414c801b00ca0c8400c801c803700dc19e801b053200761818326803700dc19e829901160d0c00d818504be09c4027818f004a0394058401b806e0cf414c801d055d004603f80108033097c0124015822e045400382450105003601380b7005900060008131053a0cec006833d04a204c4018400d84e20a7c006833d02620954193809f002a0a1c18b831b061205ac102821301d20c840da8049012a01740a081b10076023c00c40158262027c0fd822304aa00540e7822b04e5005609882130422083c079801501d20c840248247036a02540a081b100e201d41a6801b054100560fd8223060a0c3a006c33d00ae0284111800d002a084c0a083070626012c19a80430099005612a827300560282006c057026206c40dc8017008a0c840248095048e003402c805300720054040806f00e606540104017836206e40d380490641003e00b800e803b093c0f0801c80cb022413181c500d900f601e82dd00c9016e085801300f608ec103805a80c3077c046820a809701841984009814e021c004835d00960bfa039c07306590106020832c805f00bc196401180220cb200dc01b065901f603e832c801300241964005800a0cb2047c1dd06590236068832c81130544196402181aa008203fc0ad065901f60ef827e80e7053c067402583fa03fc046806505c20b8c0b582ef032208bc10f820d024e0a4a011c0db004a02ec07a802280db0c54196406b81520cb2026c20d042601b4196404182e20102021c147065900b60bb812480570c3c0b58204803b06f41ad4017833a001a008c14903160074008804d00d6063c10e802b05d6038c0168016805f09ac0a48043058a05a40b98175012600ba036c105040604bc05580dd018e01fc047402582b20222005c02500150036096800c80c3092c030403d861200f2035c0d3042e0382006c0970019002e028800a803f01ac043806d013201f403980910522079404e801e816308541a9404f814a05e415e80028083010402740a780d6021c0f2402b831200aa04cc0990671028606f8338813707a404d409f86ea0ce2048c3690671023e17d833880fb01f419c408b86920ce2043c1ff067101fe0f480be80f307a405e407383e60ce2036c1f1067101ae0ea8338807b047c1b8809f059200f2034c25b00bd00f601e818c80cb03fc15b405b821604e2005c00b00b5018612e8166803f0bfc1ae401b800a007c00d801d01b2001c1aa813f0411016603c805880ab073414b404f822600140a48241001e070c081404d837e01ca004c2170011012e11e8186808f07dc117403f82e20492014c02900dd003e0d1800f008e001a01dc18b0096069a01bc17d00630a14000c013000100be0a48060802f0334083400d802e0172004c1d703c50006000833c800702d40af400184b20cdc19380030012000400681610012000c000800d00620b6c16e82a70592048401780b1035a00ec077808680630d940188322801b0ccc01f831e8003000c004803702a605840ad816502c6023c1998255001a0cac00082dd0612017a006c0490292001402081a3034a0ac417380d3000e04ec006803900d60152020c0050292091411f819b033a001c09e804d01a6063a000c32b000202e201bc06900060024198803705b60b7415382c9024200bc058803b821204641a080a7008100de19d803182fe07440c04003864e0194018833504ba0584001403180fe0994084816101160c840468365051a030416d82dd016a0c7415382c902420d0408c80310076028401b81a3037a0704027821b00d9013e0e5804f05460ae2036c16f043e063c0368338806f052c13282450336067401b8197062a09ec0994037827a00dc0a1408b8212058417c832c80ff099404580c3038a05340cd8283032609840c7406580120cc201bc07f00c9000e060831d051209740b0810905f20d9c07680b304420b6c05180a7054e01ec0888137026a00dc001408f82c2056c1974009867a015c004408b80920d3a004c33706860a7c004832680db076c036400982560dd4095833901fe031411183350322099417e82e50586060c0a9808d01ce05341904001814a03dc07c808f05660b04000831101d5000600082cf0552002408e4087867e00fe01f831101d100fe16782e5010e00f601f810f0079021e07880870302022c0c140098012032a042c09101090316062822481cf044c09e81250137039c04d406d81a6082a030c06100da009a07cc0f7030501060188040811703f41804087810e022c011403f854a00fc08c40ed86ce0d2c14740c5863a0b941b340b9814a03dc078817f030605940478023021a0464155830d01d5020e0c582e88027004c185801305360402009c01302f6037c04140858126009a041c0130202020c0bd81ff06d9020e193817b066e08c40fe80ff01060cec1af820d03aa0bec050808481070a6412f835701da07bc05c80c5052602740d48083035e0732062c25f0529030e0e28266810b03fc1198119059a0ab40b580c303ea0642009c01300af04a412b40138202)) (q (ReplayFast.packedGroup 3 0x14400a803f015e05c41358013013e07e404d814500c6015410f822d05ea0bf417b82f3059e0c240f68239046a0d1402f83288007002401b833d02fa012412c8003005e00140088006800700dc19e800d04b2006400782bb05ee000c0fc801680070ccc19480a50005005e07d8213045d003e01b825901f60cf400682c90612003c1098275046e0d1400e8324801f096400c833302f20ca2006c259003e022a004c00d00120cd4085800b00d20c44167834504b20554192400d80120cd40058069061e05ac10980fb0256011c129400b80320cea004c01906760cd401b833d00120c1c18882e5059e01ec12d810b0036) (ReplayFast.packedGroup 1 0x400183368003055c000400384b2000c190800b007a0c9a001c259006e0cf400c80090006010407d812b01ae)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2327661 : (runProg 5 (evenMask 217) (s2327661,get4 s2327661 0) p2327661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h26 h28 h30 h36 h44 h48 h50 h56 h58 h64 h90 h100 h107 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u48 (R u44 (R u36 Z2228 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2234 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2241 36) 44) 48)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u76 := (R (R (R Z3952 u12 12) u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u106 := (R (R (R Z4132 u42 42) u43 43) u107 107)
  have u114 := (R (R (R Z4141 u43 43) u50 50) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2327661 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z2682 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z3207 u122 122),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u56 Z1201 56),Z3861,(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨⟨(R Z296 u69 69),(R u56 Z2808 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z864,Z3317,Z864,Z864⟩,⟨(R Z1364 u28 28),(R (R Z3972 u43 43) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R u106 Z2164 106) u108 108) u122 122)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R u121 Z2941 121),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z971,Z3519,Z971,Z971⟩,Z1497,(R u106 Z2372 106)⟩,⟨⟨Z631,(R u121 Z3136 121),Z631,Z631⟩,⟨Z1127,Z3617,Z1127,Z1127⟩,Z1560,(R u114 Z2579 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u101 Z2736 101),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 Z768 48),(R Z3233 u64 64),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3874,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u106 Z1756 106)⟩,⟨⟨(R u71 Z361 71),Z2847,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u114 Z897 114),Z3325,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u124 Z1429 124),Z3997,(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u101 Z2307 101)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R u57 Z3010 57),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1046 u5 5),Z3564,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1534,(R u48 Z2385 48)⟩,⟨⟨Z652,(R u121 Z3143 121),Z652,Z652⟩,⟨(R u71 Z1169 71),Z3663,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1581,Z2594⟩⟩,⟨⟨⟨Z87,(R u56 Z2767 56),Z87,Z87⟩,⟨(R u76 Z785 76),Z3239,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u57 Z1248 57),Z3879,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u1 Z389 1),(R u57 Z2919 57),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z919,Z3341,Z919,Z919⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z4042 u43 43) u107 107),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,Z2329⟩,⟨⟨(R u76 Z525 76),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1056,Z3572,Z1056,Z1056⟩,Z1546,(R u48 Z2439 48)⟩,⟨⟨Z701,Z3158,Z701,Z701⟩,⟨Z1187,Z3763,Z1187,Z1187⟩,Z1592,(R (R Z2641 u99 99) u123 123)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R u114 Z2796 114),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u65 Z840 65),(R u124 Z3291 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3883,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z1957⟩,⟨⟨(R u65 Z424 65),(R u57 Z2927 57),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z964 u67 67),Z3424,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1472 u30 30),(R (R Z4142 u43 43) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u48 Z2345 48)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R u57 Z3111 57),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1102 u30 30),Z3589,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z1556,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u56 Z1195 56),Z3829,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z1598,(R u56 (R u36 Z2653 36) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u124 (R u114 Z2688 114) 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u71 Z751 71),(R Z3209 u122 122),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u56 Z1202 56),Z3866,(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u56 Z2811 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u26 Z866 26),Z3319,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1373,Z3978,Z1373,Z1373⟩,(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,⟨⟨(R u76 Z467 76),(R u121 Z2942 121),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z992 u28 28),Z3524,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1498,(R u106 Z2373 106)⟩,⟨⟨Z635,(R u121 Z3137 121),Z635,Z635⟩,⟨Z1128,Z3618,Z1128,Z1128⟩,Z1562,(R (R u114 Z2589 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2748,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z772,(R Z3234 u64 64),Z772,Z772⟩,⟨(R u57 (R u26 Z1242 26) 57),Z3875,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u114 (R u106 Z1758 106) 114)⟩,⟨⟨(R u71 Z366 71),(R (R u56 (R Z2880 u40 40) 56) u64 64),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u114 Z903 114),Z3333,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z4000,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,(R u101 Z2310 101)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R u57 Z3012 57),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1049 u5 5),Z3566,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1535,(R u48 Z2392 48)⟩,⟨⟨Z682,(R u121 Z3144 121),Z682,Z682⟩,⟨(R u71 Z1172 71),Z3665,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1582,Z2612⟩⟩,⟨⟨⟨Z141,(R u56 Z2768 56),Z141,Z141⟩,⟨(R u76 Z795 76),(R Z3258 u123 123),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u121 Z1274 121),Z3880,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u101 Z1937 101)⟩,⟨⟨(R u1 Z392 1),(R u57 Z2922 57),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z922,Z3384,Z922,Z922⟩,⟨(R u124 (R u76 Z1440 76) 124),Z4048,(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,(R u48 Z2332 48)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1058,Z3574,Z1058,Z1058⟩,Z1553,(R (R u48 (R Z2459 u40 40) 48) u64 64)⟩,⟨⟨Z703,(R (R Z3179 u58 58) u64 64),Z703,Z703⟩,⟨(R u56 Z1189 56),Z3784,(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z1594,(R (R Z2644 u99 99) u123 123)⟩⟩,⟨⟨⟨Z287,(R u114 Z2797 114),Z287,Z287⟩,⟨(R u65 Z849 65),(R u124 Z3297 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z3884,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 (R u106 Z2096 106) 121)⟩,⟨⟨Z440,(R (R u57 Z2929 57) u58 58),Z440,Z440⟩,⟨(R Z966 u67 67),Z3509,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1494,(R (R Z4145 u43 43) u107 107),Z1494,Z1494⟩,Z2349⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R u57 Z3112 57),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1121,Z3614,Z1121,Z1121⟩,Z1557,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z739 71),Z3198,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u56 Z1197 56),Z3830,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z1604,(R u56 Z2654 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z2710 37),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,Z3211,Z758,Z758⟩,⟨Z1219,Z3868,Z1219,Z1219⟩,Z1653⟩,⟨⟨(R u71 Z320 71),(R u56 Z2815 56),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u26 Z875 26),Z3321,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1389 u123 123),Z3982,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R (R (R u106 Z2167 106) u108 108) u122 122)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R u121 Z2944 121),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z995 u28 28),Z3534,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1499,(R u106 Z2374 106)⟩,⟨⟨(R Z647 u69 69),(R u121 Z3138 121),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u71 Z1163 71),Z3619,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1563,(R (R u114 Z2591 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2753,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u48 Z774 48),(R Z3235 u64 64),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z3876,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨⟨(R u71 Z367 71),(R (R u56 (R Z2884 u40 40) 56) u64 64),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u114 Z909 114),Z3335,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u76 Z1437 76),(R (R Z4009 u43 43) u107 107),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u101 Z2311 101)⟩,⟨⟨(R u106 Z484 106),(R u57 Z3014 57),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1051,Z3568,Z1051,Z1051⟩,Z1536,(R (R (R Z2430 u103 103) u107 107) u112 112)⟩,⟨⟨Z699,(R u121 Z3149 121),Z699,Z699⟩,⟨(R u71 Z1174 71),Z3756,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1590,Z2616⟩⟩,⟨⟨⟨(R u76 Z181 76),(R u114 Z2784 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u76 Z796 76),(R Z3259 u123 123),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 Z1279 121),Z3881,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u101 Z1938 101)⟩,⟨⟨(R u1 Z396 1),(R u57 Z2923 57),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z926,Z3385,Z926,Z926⟩,⟨(R Z1469 u30 30),(R (R Z4057 u43 43) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2339⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R u57 Z3106 57),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1076,Z3575,Z1076,Z1076⟩,Z1554,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z704,(R (R (R Z3180 u30 30) u58 58) u64 64),Z704,Z704⟩,⟨(R u56 Z1191 56),Z3826,(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z1595,(R (R Z2646 u99 99) u123 123)⟩⟩,⟨⟨⟨Z290,(R u114 Z2798 114),Z290,Z290⟩,⟨(R u65 Z851 65),(R u124 Z3303 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z3886,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 (R u106 Z2100 106) 121)⟩,⟨⟨(R u26 Z446 26),(R u121 Z2939 121),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z968 u67 67),Z3512,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1495,(R (R Z4146 u43 43) u107 107),Z1495,Z1495⟩,(R u106 Z2361 106)⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R u57 Z3118 57),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1124,Z3615,Z1124,Z1124⟩,Z1558,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z742 71),(R Z3205 u122 122),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1199,Z3832,Z1199,Z1199⟩,Z1606,(R u56 (R u36 Z2666 36) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u37 Z2719 37),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z761,(R Z3232 u64 64),Z761,Z761⟩,⟨(R Z1233 u120 120),Z3873,(R Z1233 u120 120),(R Z1233 u120 120)⟩,(R u114 (R u106 Z1755 106) 114)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2843,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u26 Z878 26),Z3322,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1390 u123 123),(R (R Z3991 u43 43) u107 107),(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R (R (R u106 Z2169 106) u108 108) u122 122)⟩,⟨⟨(R u106 Z473 106),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1018,Z3563,Z1018,Z1018⟩,Z1528,Z2382⟩,⟨⟨(R Z651 u69 69),(R u121 Z3142 121),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u71 Z1167 71),Z3620,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1566,(R (R u114 Z2592 114) u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u56 Z2755 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u48 Z778 48),(R Z3236 u64 64),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z3877,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,⟨⟨(R u71 Z368 71),(R (R u56 (R Z2885 u40 40) 56) u64 64),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z917,Z3339,Z917,Z917⟩,⟨(R u124 Z1438 124),Z4034,(R u124 Z1438 124),(R u124 Z1438 124)⟩,(R u101 Z2313 101)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1054,Z3570,Z1054,Z1054⟩,Z1540,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨Z700,(R u121 Z3150 121),Z700,Z700⟩,⟨(R u71 Z1175 71),Z3762,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1591,Z2627⟩⟩,⟨⟨⟨(R u76 Z184 76),(R u114 Z2786 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u76 Z801 76),(R Z3263 u123 123),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u121 Z1280 121),Z3882,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u101 Z1939 101)⟩,⟨⟨(R u1 Z398 1),(R u57 Z2925 57),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z954,Z3412,Z954,Z954⟩,⟨(R Z1470 u30 30),(R (R Z4071 u43 43) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u48 Z2343 48)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R u57 Z3110 57),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1097 u30 30),Z3579,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z1555,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1193,Z3827,Z1193,Z1193⟩,Z1597,Z2647⟩⟩,⟨⟨⟨Z293,Z2806,Z293,Z293⟩,⟨Z859,(R (R Z3314 u112 112) u120 120),Z859,Z859⟩,⟨(R Z1363 u28 28),Z3963,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u106 Z2148 106)⟩,⟨⟨(R u26 Z457 26),(R u121 Z2940 121),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z969 u67 67),Z3515,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1496,Z4160,Z1496,Z1496⟩,(R u106 Z2362 106)⟩,⟨⟨Z628,(R u121 Z3132 121),Z628,Z628⟩,⟨Z1126,Z3616,Z1126,Z1126⟩,Z1559,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z745 71),(R Z3206 u122 122),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u56 Z1200 56),Z3833,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u124 (R u114 Z2675 114) 124)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2327661 ok2327661)
