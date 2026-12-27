import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2455375 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1139548161054703836) (lf 155653) (lf 155653)) (lf 106113677893777) (lf 1613893) (lf 7181475939)) (node (node (lf 148437157003280) (lf 3309861) (lf 148437157003280) (lf 148437157003280)) (lf 100617059360931) (lf 6241787981) (lf 62129454243913)) (node (node (lf 954848893111279748) (lf 3342703) (lf 954848893111279748) (lf 954848893111279748)) (lf 4228243499) (lf 119311307415701) (lf 139104127639781)) (node (node (lf 18143888236565) (lf 1572928) (lf 18143888236565) (lf 18143888236565)) (lf 531458844581576726) (lf 68725718556701) (lf 811091))) (node (node (node (lf 9463472261) (lf 17114833121) (lf 9463472261) (lf 9463472261)) (lf 12013887651) (lf 125907571875973) (lf 59930162520101)) (node (node (lf 11879456909) (lf 3211583) (lf 11879456909) (lf 11879456909)) (lf 468400752277356552) (lf 1712209) (lf 128108608659657)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 62125695688749) (lf 122610110881991) (lf 62129856929895)) (node (node (lf 990878240020267148) (lf 131954281152576) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115288719529) (lf 121510330736797) (lf 1859795))) (node (node (node (lf 40133852274697) (lf 3227907) (lf 40133852274697) (lf 40133852274697)) (lf 88255274378863047984037892) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 8560118005452542083208) (lf 1080987069898653896) (lf 8255283307)) (node (node (lf 17593863946260) (lf 94569274638376) (lf 17593863946260) (lf 17593863946260)) (lf 132503030849709) (lf 1008925627905638600) (lf 140203773452463)) (node (node (lf 12819095707) (lf 138552693194836) (lf 12819095707) (lf 12819095707)) (lf 35738356211759) (lf 12913153249393756520478) (lf 7986798679))) (node (node (node (lf 900812294115631236) (lf 3260687) (lf 900812294115631236) (lf 900812294115631236)) (lf 56627600613411) (lf 128107668971721) (lf 131407277777095)) (node (node (lf 46730922074117) (lf 3211615) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125925) (lf 14430134419) (lf 59930565189677)) (node (node (lf 119309428072601) (lf 109962706092076) (lf 119309428072601) (lf 119309428072601)) (lf 417827) (lf 16846119067) (lf 16175194345)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833759) (lf 53332689952801) (lf 17114833147)))) (node (node (node (node (lf 1204357) (lf 69827243532351) (lf 1204357) (lf 1204357)) (lf 8265006124671624741008) (lf 46734143692805) (lf 7181459491)) (node (node (lf 11678236816) (lf 3326247) (lf 11678236816) (lf 11678236816)) (lf 819750800968704162) (lf 7315628109) (lf 57731273269289)) (node (node (lf 47830433718291) (lf 3244411) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 9003002018649834406036) (lf 132507057823949)) (node (node (lf 6241394717) (lf 1835104) (lf 6241394717) (lf 6241394717)) (lf 105015777091751) (lf 123709890978005) (lf 2023669))) (node (node (node (lf 10000375941) (lf 17114603713) (lf 10000375941) (lf 10000375941)) (lf 24741763391523) (lf 1026932878649892996) (lf 486445941139456068)) (node (node (lf 14026940553) (lf 3350935) (lf 14026940553) (lf 14026940553)) (lf 128104447402149) (lf 53331750395921) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 100066027552796) (lf 118209782161559) (lf 118209782161559)) (lf 26941055115281) (lf 9076770979996205891734) (lf 62129856897071)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 105565532897432) (lf 8265136760400524181660) (lf 16980549861))) (node (node (node (lf 9740205143287027277828) (lf 3293443) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 95119098552453) (lf 468418346611163204) (lf 8707908163813707907236)) (node (node (lf 14161240211) (lf 3293515) (lf 14161240211) (lf 14161240211)) (lf 1342130966160048171) (lf 1728595) (lf 4501501009324950700074)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 97318390276241) (lf 1794139) (lf 1144046262788341934)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 69823350956063) (lf 140202833862871) (lf 17114783959))) (node (node (node (lf 86321394720901) (lf 3211543) (lf 86321394720901) (lf 86321394720901)) (lf 30239724199971) (lf 8560262138234951729288) (lf 9076870068535266394310)) (node (node (lf 5704425477) (lf 3342687) (lf 5704425477) (lf 5704425477)) (lf 130304007577741) (lf 51132995625029) (lf 68727060930637)) (node (node (lf 7969822186296669536392) (lf 131952938975276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12282388643) (lf 68725987057755) (lf 16175177937)) (node (node (lf 53330676293649) (lf 138554572243056) (lf 53330676293649) (lf 53330676293649)) (lf 4362592305) (lf 53332622835744) (lf 17114816731)))) (node (node (node (node (lf 1089541) (lf 572024230804963390) (lf 1089541) (lf 1089541)) (lf 6644097059) (lf 11953868503918762827780) (lf 15369789603)) (node (node (lf 3288473609) (lf 3260721) (lf 3288473609) (lf 3288473609)) (lf 26940786663461) (lf 14027432077) (lf 7047258185)) (node (node (lf 30238650327059) (lf 94568200896536) (lf 30238650327059) (lf 30238650327059)) (lf 12819226795) (lf 1761367) (lf 132507057627309)) (node (node (lf 121506572230805) (lf 2064508) (lf 121506572230805) (lf 121506572230805)) (lf 105015642742935) (lf 121510733455517) (lf 2007219))) (node (node (node (lf 13221666949) (lf 16175079617) (lf 13221666949) (lf 13221666949)) (lf 3020234789) (lf 179226167279687) (lf 486445941139210276)) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (lf 128105521160359) (lf 62128917192721) (lf 132506789159081)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (lf 62126769446953) (lf 119311441764553) (lf 13503521126143666995246)) (node (node (lf 4228112407) (lf 131954818023496) (lf 4228112407) (lf 4228112407)) (lf 532509) (lf 1826911) (lf 2023543))) (node (node (node (lf 110511187370117) (lf 3211529) (lf 110511187370117) (lf 110511187370117)) (lf 774711505958748292) (lf 128106595147973) (lf 1892455)) (node (node (lf 46730922074131) (lf 3342673) (lf 46730922074131) (lf 46730922074131)) (lf 128654538801323) (lf 6107619411) (lf 16040943787)) (node (node (lf 119307817394327) (lf 125355600674856) (lf 119307817394327) (lf 119307817394327)) (lf 132503030833297) (lf 4501428942933745877018) (lf 62129856946225)) (node (node (lf 53328528793629) (lf 125359358771296) (lf 53328528793629) (lf 53328528793629)) (lf 11732696719620923834398) (lf 140202699612319) (lf 16577650871))) (node (node (node (lf 112710479093893) (lf 3195163) (lf 112710479093893) (lf 112710479093893)) (lf 10847144907794660253730) (lf 876635) (lf 9076870068535266164902)) (node (node (lf 117108525670547) (lf 3195245) (lf 117108525670547) (lf 117108525670547)) (lf 8707655931444491223180) (lf 50583239802948) (lf 68726792429613)) (node (node (lf 1270031589472165906) (lf 105565330604086) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 417813) (lf 68725718605853) (lf 8892402629997261095088)) (node (lf 87046201075363972919820304) (lf 35738289045536) (lf 123709890961617) (lf 8389615709)))) (node (node (node (node (lf 2483200005) (lf 17114718431) (lf 2483200005) (lf 2483200005)) (lf 12013838499) (lf 125907840344261) (lf 1053968771944571042)) (node (node (lf 5436219409) (lf 3244349) (lf 5436219409) (lf 5436219409)) (lf 216195324652584968) (lf 15906611405) (lf 7584161833)) (node (node (lf 10256632915856673923090) (lf 116558433779736) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040583343) (lf 531476438915366934) (lf 139104127393965)) (node (node (lf 720662262378037388) (lf 117660629778496) (lf 720662262378037388) (lf 720662262378037388)) (lf 9076653869361651925142) (lf 123709890928797) (lf 2023603))) (node (node (node (lf 22541666164741) (lf 3162371) (lf 22541666164741) (lf 22541666164741)) (lf 6778331173) (lf 14362935495) (lf 134706081112293)) (node (node (lf 3025491222364862709779) (lf 3211591) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 128104447385737) (lf 123709085556881) (lf 1080992018976014504)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 91882494582086001678942224) (lf 123709622493385) (lf 132507192058031)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (lf 1024045) (lf 53332690001951) (lf 974903))) (node (node (node (lf 110512261177481) (lf 3244301) (lf 110512261177481) (lf 110512261177481)) (lf 1026915284316102788) (lf 119310502125705) (lf 4353927054535982596166)) (node (node (lf 15944596496389) (lf 3178845) (lf 15944596496389) (lf 15944596496389)) (lf 3288703013) (lf 14430150867) (lf 62129722712165)) (node (node (lf 101715094446217) (lf 139649252048936) (lf 101715094446217) (lf 101715094446217)) (lf 7084346957107568115856) (lf 14967070931) (lf 508967238281003056)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117047) (lf 1144037465621446814) (lf 8389615707))) (node (node (node (lf 918828891648401540) (lf 3211553) (lf 918828891648401540) (lf 918828891648401540)) (lf 127004935774371) (lf 1925339) (lf 7047274597)) (node (node (lf 117108525670533) (lf 3211631) (lf 117108525670533) (lf 117108525670533)) (lf 1433647) (lf 119311307530437) (lf 110016824868412175078228012)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 68725987057741) (lf 974899)) (node (lf 106113677910169) (lf 12953526449) (lf 15101272225) (lf 16980599005))))) (node (node (node (node (node (lf 286725) (lf 2089087) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 46734412161093) (lf 6778806307)) (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (lf 127005338427555) (lf 7315529805) (lf 62129454243881)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 121510330671253) (lf 130307900350637)) (node (node (lf 51129505521691) (lf 1638472) (lf 51129505521691) (lf 51129505521691)) (lf 531454995955236886) (lf 105180088500219139439820828) (lf 811059))) (node (node (node (lf 10000343173) (lf 17114833089) (lf 10000343173) (lf 10000343173)) (lf 15235113123) (lf 125908377247941) (lf 55531981545509)) (node (node (lf 14026940557) (lf 3277119) (lf 14026940557) (lf 14026940557)) (lf 97318121824421) (lf 53331750395977) (lf 128108608659625)) (node (node (lf 118207768879251) (lf 139648178307096) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622121) (lf 9076798002144061571270) (lf 69826572574827)) (node (node (lf 990879889489035404) (lf 138551351017536) (lf 990879889489035404) (lf 990879889489035404)) (lf 106115288719513) (lf 139103053717661) (lf 1859763))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552483) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (lf 8560118009301034123400) (lf 1008921229187940496) (lf 7449960547)) (node (node (lf 13745371906056) (lf 100066832859176) (lf 13745371906056) (lf 13745371906056)) (lf 106114751783081) (lf 1008925627905638552) (lf 1144046262788374758)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 12913288357382577635358) (lf 7986798647))) (node (node (node (lf 1155085) (lf 3293455) (lf 1155085) (lf 1155085)) (lf 30239724216359) (lf 8560262142083443769540) (lf 131407277777063)) (node (node (lf 5704458261) (lf 3244383) (lf 5704458261) (lf 5704458261)) (lf 130303739125901) (lf 14698569875) (lf 68727060930661)) (node (node (lf 6789122479188201341064) (lf 116559775957036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417811) (lf 9224371956933029675162) (lf 16175194321)) (node (node (lf 35736342700049) (lf 131956831289446) (lf 35736342700049) (lf 35736342700049)) (lf 1144019871287591070) (lf 53332555735073) (lf 16980599019)))) (node (node (node (node (lf 1335429) (lf 69826438225983) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 55530236715013) (lf 13060772241828668530722)) (node (node (lf 1187857) (lf 3195179) (lf 1187857) (lf 1187857)) (lf 1035923583082487970) (lf 14027432133) (lf 7584161893)) (node (node (lf 30238650343447) (lf 3277179) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 9002984002601856041108) (lf 132507057823917)) (node (node (lf 6241361941) (lf 1867876) (lf 6241361941) (lf 6241361941)) (lf 105015642841255) (lf 139103322218715) (lf 2056437))) (node (node (node (lf 11074117765) (lf 16980517089) (lf 11074117765) (lf 11074117765)) (lf 2751766563) (lf 1026937276964839556) (lf 486445941139456036)) (node (node (lf 11879587985) (lf 3178821) (lf 11879587985) (lf 11879587985)) (lf 101716705222823) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 100615985488019) (lf 1277980) (lf 100615985488019) (lf 100615985488019)) (lf 62125695672361) (lf 9076798002144061472918) (lf 69826572574767)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 101717040758936) (lf 9298167940976811344028) (lf 16980549845))) (node (node (node (lf 9740205152083120300036) (lf 3326211) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125905692598437) (lf 468414498119122952) (lf 9003056068993060733092)) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218878664867) (lf 5839167571) (lf 16040960235)) (node (node (lf 101715094462613) (lf 116559507521576) (lf 101715094462613) (lf 101715094462613)) (lf 132503030833321) (lf 6376104027) (lf 1144045712696983726)) (node (node (lf 8191210140627843104918) (lf 131955757547606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672815) (lf 123710025162911) (lf 17114783927))) (node (node (node (lf 95118293082253) (lf 3227927) (lf 95118293082253) (lf 95118293082253)) (lf 56628540137507) (lf 8560262142083443769480) (lf 9076870068535266394278)) (node (node (lf 83418980732527781374738436) (lf 3228003) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130303739076749) (lf 51132995624981) (lf 68727060930605)) (node (node (lf 7969822190145161576584) (lf 138550008840236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388627) (lf 53332555816989) (lf 16175145169)) (node (node (lf 87045020344130017658339344) (lf 139654083887216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592289) (lf 53332488618016) (lf 1144052860663447770)))) (node (node (node (node (lf 1409359877) (lf 572024230268092478) (lf 1409359877) (lf 1409359877)) (lf 3615787041520735256611) (lf 11953940561512800755716) (lf 15772475619)) (node (node (lf 5435957257) (lf 3309873) (lf 5435957257) (lf 5435957257)) (lf 22542605918217) (lf 14832738501) (lf 7047258153)) (node (node (lf 47830836371475) (lf 100065759117336) (lf 47830836371475) (lf 47830836371475)) (lf 16040452267) (lf 47834326425623) (lf 139104127590605)) (node (node (lf 121506572230797) (lf 2080894) (lf 121506572230797) (lf 121506572230797)) (lf 135802505322663) (lf 139103053766813) (lf 2056439))) (node (node (node (lf 13221798021) (lf 139654890127584) (lf 13221798021) (lf 13221798021)) (lf 24741763391493) (lf 179227241021511) (lf 130307766132963)) (node (node (lf 1812111379) (lf 3293509) (lf 1812111379) (lf 1812111379)) (lf 97318121808009) (lf 12396644407632368042000) (lf 1080992019110461640)) (node (node (lf 819742003801809042) (lf 117658213859356) (lf 819742003801809042) (lf 819742003801809042)) (lf 62125695639569) (lf 119311441764505) (lf 13503584176538450182190)) (node (node (lf 6375596055) (lf 138551887888456) (lf 6375596055) (lf 6375596055)) (lf 1024065) (lf 53332690034775) (lf 1040503))) (node (node (node (lf 110512261111941) (lf 3227913) (lf 110512261111941) (lf 110512261111941)) (lf 1026915284316102818) (lf 110514274869385) (lf 61029942616135)) (node (node (lf 1946329107) (lf 3227987) (lf 1946329107) (lf 1946329107)) (lf 128654404575394) (lf 5839151123) (lf 15772442795)) (node (node (lf 101715094462601) (lf 126455112319016) (lf 101715094462601) (lf 101715094462601)) (lf 106114751733905) (lf 14967087323) (lf 62129856716849)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 11732696719070564040734) (lf 140202699579551) (lf 2056315))) (node (node (node (lf 112711552835717) (lf 3244315) (lf 112711552835717) (lf 112711552835717)) (lf 10847144912193109418018) (lf 181426532859980) (lf 9076870067985174806694)) (node (node (lf 86321931657349) (lf 3244397) (lf 86321931657349) (lf 86321931657349)) (lf 1062946280693907596) (lf 50583239802900) (lf 59930162339885)) (node (node (lf 1270064574955225115) (lf 109963377180726) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 303125) (lf 53332555767885) (lf 1007735)) (node (lf 88521357631641) (lf 12953575609) (lf 15101305049) (lf 8389501021)))) (node (node (node (node (lf 4630683653) (lf 17114718399) (lf 4630683653) (lf 4630683653)) (lf 15235063971) (lf 112713432342661) (lf 1876069)) (node (node (lf 2951695242168969035784) (lf 3277117) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 468400752277372964) (lf 14832738445) (lf 62129453998121)) (node (node (lf 10256777031044749778962) (lf 117657945423896) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8781505959783715651750) (lf 531472590289027094) (lf 9298240007368016167116)) (node (node (lf 8117288054694580748428) (lf 123158187999296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9076626847213796245654) (lf 123709890863261) (lf 2056419))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 55528088969221) (lf 15436677319) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (lf 6789194545579406164104) (lf 123709085524113) (lf 1925227)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (lf 91882494649641645491191824) (lf 123709622493337) (lf 140203773485287)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (lf 1024029) (lf 69825498701855) (lf 8523800679))) (node (node (node (lf 110512261243017) (lf 3162383) (lf 110512261243017) (lf 110512261243017)) (lf 1368103) (lf 128106595147913) (lf 4353927054535982596134)) (node (node (lf 1946361877) (lf 3195229) (lf 1946361877) (lf 1946361877)) (lf 7315267629) (lf 14698586323) (lf 68727060930667)) (node (node (lf 119307280490633) (lf 100067101294636) (lf 119307280490633) (lf 119307280490633)) (lf 8855301943827497287824) (lf 16846151899) (lf 508967238012370992)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117039) (lf 1843297) (lf 8523833451))) (node (node (node (lf 253969) (lf 3244321) (lf 253969) (lf 253969)) (lf 100617059377319) (lf 15705260236) (lf 57731273498697)) (node (node (lf 702645114753925252) (lf 3244399) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719399) (lf 121510330785989) (lf 132507057873125)) (node (node (lf 120407060603027) (lf 131953610063926) (lf 120407060603027) (lf 120407060603027)) (lf 34638307581975) (lf 53332555702301) (lf 1007715)) (node (lf 88521223381137) (lf 12953526433) (lf 8302034753247350751392) (lf 16980549853))))) (node (node (node (node (node (lf 286739) (lf 69827243663455) (lf 286739) (lf 286739)) (lf 106113677861009) (lf 55530505183301) (lf 7181492323)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 6241755205) (lf 7047274569)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (lf 7449468967) (lf 9003002018649834406084) (lf 139104127639725)) (node (node (lf 1946378261) (lf 1736788) (lf 1946378261) (lf 1946378261)) (lf 531458844581478422) (lf 105181121531399715726917660) (lf 679987))) (node (node (node (lf 11074084997) (lf 17114734817) (lf 11074084997) (lf 11074084997)) (lf 8338730055520019054755) (lf 125908377182341) (lf 59930430971941)) (node (node (lf 10805715081) (lf 3309887) (lf 10805715081) (lf 10805715081)) (lf 101716168335525) (lf 62127843418185) (lf 132506789404873)) (node (node (lf 100615985504407) (lf 92369446043676) (lf 100615985504407) (lf 100615985504407)) (lf 62125695688745) (lf 8191327264458147414166) (lf 62129856929839)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 139103053652125) (lf 1728691))) (node (node (node (lf 40134926082057) (lf 3260675) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130211) (lf 44535120453641) (lf 9003074085041039229124)) (node (node (lf 14161207443) (lf 3244363) (lf 14161207443) (lf 14161207443)) (lf 8560118009301034107016) (lf 1080978823225868432) (lf 8255299691)) (node (node (lf 17593863946248) (lf 1376296) (lf 17593863946248) (lf 17593863946248)) (lf 132503030849705) (lf 1008925627905540248) (lf 1080995317913796782)) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (lf 69823350956087) (lf 123710025195735) (lf 7986667575))) (node (node (node (lf 24740957888517) (lf 3326223) (lf 24740957888517) (lf 24740957888517)) (lf 56628003282983) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 1946329093) (lf 3277151) (lf 1946329093) (lf 1946329093)) (lf 97318390243469) (lf 981902380739747986) (lf 62129722662989)) (node (node (lf 7969714099905612644488) (lf 117659287601196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405347) (lf 1810525) (lf 16175194289)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 1144019320927797406) (lf 53332622934096) (lf 16980599003)))) (node (node (node (node (lf 1335443) (lf 572024230805094494) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 55531042086981) (lf 15504023779)) (node (node (lf 1140957193) (lf 3309867) (lf 1140957193) (lf 1140957193)) (lf 1035927981531652258) (lf 14832771277) (lf 62129454227529)) (node (node (lf 47830836387863) (lf 85772107743256) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 9003002017000365523092) (lf 139104396091597)) (node (node (lf 3394345040695296950284) (lf 1884262) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 105015642841239) (lf 123709890977949) (lf 2007267))) (node (node (node (lf 13221601413) (lf 16980517057) (lf 13221601413) (lf 13221601413)) (lf 55528088969251) (lf 1630279) (lf 468429893160960036)) (node (node (lf 7674638256168252833928) (lf 3195205) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121824393) (lf 53331750363153) (lf 132506789388457)) (node (node (lf 118208171532435) (lf 105563585773596) (lf 118208171532435) (lf 118208171532435)) (lf 62125695672337) (lf 9076798001593970114710) (lf 69826438324327)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (lf 105565532782744) (lf 9298154428528259072156) (lf 16443547861))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 92918464454789) (lf 92918464454789)) (lf 125905424130181) (lf 468418346611163144) (lf 9003074083391570215076)) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (lf 129204361732267) (lf 6107603027) (lf 15906726115)) (node (node (lf 119307280507029) (lf 117659019165736) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766673) (lf 6241869907) (lf 1974385)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 140202699612375) (lf 16577781975))) (node (node (node (lf 112710479126669) (lf 3277079) (lf 112710479126669) (lf 112710479126669)) (lf 56628540203047) (lf 8560262142083443753096) (lf 8781695141208057757862)) (node (node (lf 86321931657363) (lf 3342691) (lf 86321931657363) (lf 86321931657363)) (lf 792728653582860428) (lf 46734814781461) (lf 62129722466349)) (node (node (lf 7969822190145161560200) (lf 139649520484396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100067571941522) (lf 68725718605909) (lf 16175145137)) (node (node (lf 87046200935750735069642768) (lf 139654889193596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356162593) (lf 123710025212113) (lf 2072701)))) (node (node (node (node (lf 2483101701) (lf 572022031244836926) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 11953940565911115702276) (lf 15504007331)) (node (node (lf 3288604689) (lf 3326257) (lf 3288604689) (lf 3288604689)) (lf 26940786663433) (lf 15906480325) (lf 57731139051561)) (node (node (lf 47832446984211) (lf 1245208) (lf 47832446984211) (lf 47832446984211)) (lf 12819226791) (lf 52232641372183) (lf 139104127590573)) (node (node (lf 121506840682637) (lf 109964048269376) (lf 121506840682637) (lf 121506840682637)) (lf 7010591510958326464662) (lf 123709890928845) (lf 2023651))) (node (node (node (lf 7231862348606289805445) (lf 139654889996480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357437477) (lf 179227241136199) (lf 128108474425541)) (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (lf 128104984289445) (lf 12396716465226405969936) (lf 1080992019110461608)) (node (node (lf 963857191877664914) (lf 123155772080156) (lf 963857191877664914) (lf 963857191877664914)) (lf 62126769446929) (lf 123709622509721) (lf 132507192090855)) (node (node (lf 6375858207) (lf 139651399532616) (lf 6375858207) (lf 6375858207)) (lf 4362444829) (lf 69825498701915) (lf 974951))) (node (node (node (lf 92919001391241) (lf 3260681) (lf 92919001391241) (lf 92919001391241)) (lf 1026913085091496068) (lf 114912455614601) (lf 61029808365639)) (node (node (lf 46731190509587) (lf 3277139) (lf 46731190509587) (lf 46731190509587)) (lf 128654538793122) (lf 6107586579) (lf 9224444023324234498218)) (node (node (lf 119307280507017) (lf 131952670539816) (lf 119307280507017) (lf 119307280507017)) (lf 132504104607913) (lf 14832853203) (lf 62129722499121)) (node (node (lf 53328528793625) (lf 131956428636256) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372719) (lf 1008928926708973726) (lf 8523849851))) (node (node (node (lf 112711552966797) (lf 3277083) (lf 112711552966797) (lf 112711552966797)) (lf 96218610196643) (lf 1794253) (lf 1908841)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 1062944631225090188) (lf 46734747664404) (lf 110016382146554406048989228)) (node (node (lf 1270064574955216914) (lf 116560447045686) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 3355738132) (lf 68725987057749) (lf 974947)) (node (lf 106113677910173) (lf 12953575601) (lf 15101305041) (lf 68727664902236)))) (node (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 125908377215173) (lf 57731139264549)) (node (node (lf 9731940489) (lf 3309885) (lf 9731940489) (lf 9731940489)) (lf 468396903785332744) (lf 15906480269) (lf 7047028777)) (node (node (lf 10256777044239291965458) (lf 125354526933016) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1450033) (lf 531476438915268630) (lf 8855504637150434525356)) (node (node (lf 990879889489084564) (lf 125357211287616) (lf 990879889489084564) (lf 990879889489084564)) (lf 9076653869361651826838) (lf 139103322218653) (lf 2056403))) (node (node (node (lf 40134925950981) (lf 3195139) (lf 40134925950981) (lf 40134925950981)) (lf 6778363941) (lf 15436792007) (lf 130307766132901)) (node (node (lf 10403094675) (lf 3260743) (lf 10403094675) (lf 10403094675)) (lf 8560118009301034123428) (lf 132505178546321) (lf 7449976939)) (node (node (lf 13745439023113) (lf 138548935098396) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 119311307448473) (lf 131407411994799)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (lf 1423205656265326620) (lf 69825364451415) (lf 8523800663))) (node (node (node (lf 756688309946753156) (lf 3211535) (lf 756688309946753156) (lf 756688309946753156)) (lf 25841275035683) (lf 114912455598217) (lf 4353900032388126785574)) (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (lf 7315234853) (lf 14295916691) (lf 62129722712109)) (node (node (lf 119309428007061) (lf 1409068) (lf 119309428007061) (lf 119309428007061)) (lf 1466419) (lf 14967070875) (lf 508966138500743216)) (node (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117023) (lf 53332690051153) (lf 8523833435))) (node (node (node (lf 385041) (lf 3326241) (lf 385041) (lf 385041)) (lf 127005338443943) (lf 1679437) (lf 57731273498665)) (node (node (lf 954848893111279762) (lf 3285391) (lf 954848893111279762) (lf 954848893111279762)) (lf 4228259887) (lf 121510599237829) (lf 139104396091627)) (node (node (lf 119857371898002) (lf 138550679928886) (lf 119857371898002) (lf 119857371898002)) (lf 279253416822489110) (lf 68725987057693) (lf 1007699)) (node (lf 106113677893785) (lf 12953460897) (lf 1859683) (lf 16980484317))))) (node (node (node (node (node (lf 141839281831940) (lf 69827243663423) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454617) (lf 55531042054213) (lf 6913024035)) (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 7315497029) (lf 7047274537)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 8117540287063797563540) (lf 139104396091621)) (node (node (lf 2214830101) (lf 1753174) (lf 2214830101) (lf 2214830101)) (lf 105015777091763) (lf 105181121517887267174711324) (lf 549504032302579762))) (node (node (node (lf 13221568645) (lf 17114734785) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 954875284611965060) (lf 59930162274341)) (node (node (lf 11879456905) (lf 3326271) (lf 11879456905) (lf 11879456905)) (lf 92919941079177) (lf 62128917192781) (lf 132506789404841)) (node (node (lf 118208171548823) (lf 94568469331996) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446959) (lf 9076798002144061571222) (lf 69826572574823)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 9298167940976811344076) (lf 9224480056518695862450))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692565667) (lf 44535120437257) (lf 9003074085041039229092)) (node (node (lf 12013756563) (lf 3260747) (lf 12013756563) (lf 12013756563)) (lf 1342097980676988962) (lf 1080987069898653840) (lf 7449960491)) (node (node (lf 17593863929864) (lf 105564391079976) (lf 17593863929864) (lf 17593863929864)) (lf 106114751766697) (lf 1008925627771322520) (lf 1144046262788374702)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 69823350956079) (lf 123710025195679) (lf 17114783975))) (node (node (node (lf 9887797121271134789636) (lf 3195157) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 56628540153895) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 5704491029) (lf 3318163) (lf 5704491029) (lf 5704491029)) (lf 130304007577765) (lf 1744981) (lf 62129722662957)) (node (node (lf 7969822190145161576596) (lf 125355869110316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405331) (lf 53332555817045) (lf 16175177961)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 53332622934048) (lf 17114816747)))) (node (node (node (node (lf 10872832132) (lf 572024230805094462) (lf 10872832132) (lf 10872832132)) (lf 6644080675) (lf 55531042021381) (lf 15772459235)) (node (node (lf 2214731785) (lf 3178801) (lf 2214731785) (lf 2214731785)) (lf 1384489) (lf 15906513101) (lf 62129454227497)) (node (node (lf 47832447000599) (lf 92369177608216) (lf 47832447000599) (lf 47832447000599)) (lf 11745452199) (lf 9003002018649834291348) (lf 139104396091565)) (node (node (lf 88521223397517) (lf 1966192) (lf 88521223397517) (lf 88521223397517)) (lf 100617327796375) (lf 139103053766869) (lf 2007251))) (node (node (node (lf 11074183301) (lf 16980385985) (lf 11074183301) (lf 11074183301)) (lf 6778298403) (lf 56630687899719) (lf 486444291670442020)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 128104984289447) (lf 62127843385361) (lf 128108474212521)) (node (node (lf 118209782145171) (lf 109961632350236) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 123709622509781) (lf 69826438291503)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 532525) (lf 9298167940976408625308) (lf 138554908639444))) (node (node (node (lf 92919001325701) (lf 3178761) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565637) (lf 468418346611146760) (lf 9003074085041038983332)) (node (node (lf 1677893651) (lf 3244369) (lf 1677893651) (lf 1677893651)) (lf 129204227498147) (lf 5704933395) (lf 15906726059)) (node (node (lf 88520954929289) (lf 123156577386536) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607917) (lf 8255168603) (lf 62129856946257)) (node (node (lf 18144022470681) (lf 139652339056726) (lf 18144022470681) (lf 18144022470681)) (lf 11732417495893667069982) (lf 122610245099679) (lf 16577781943))) (node (node (node (lf 95118293049477) (lf 3326231) (lf 95118293049477) (lf 95118293049477)) (lf 10846928735012546469922) (lf 876621) (lf 9076843046387410583718)) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (lf 1062946280693907620) (lf 51132995510293) (lf 68726792429645)) (node (node (lf 1269787) (lf 1490998) (lf 1269787) (lf 1269787)) (lf 417829) (lf 51133398294557) (lf 16174948529)) (node (lf 87046201075363972919820312) (lf 4362477601) (lf 15101321437) (lf 8389615725)))) (node (node (node (node (lf 4630585349) (lf 17114816735) (lf 4630585349) (lf 4630585349)) (lf 11476967587) (lf 117111747322053) (lf 15772442787)) (node (node (lf 5436088337) (lf 3195197) (lf 5436088337) (lf 5436088337)) (lf 26940786647049) (lf 13758931085) (lf 7584161865)) (node (node (lf 47832447049751) (lf 109961363914776) (lf 47832447049751) (lf 47832447049751)) (lf 16040452263) (lf 531476438915366982) (lf 130307497500845)) (node (node (lf 121506572181645) (lf 116561118134336) (lf 121506572181645) (lf 121506572181645)) (lf 9076653869361651925158) (lf 139103322218709) (lf 2023635))) (node (node (node (lf 1122313) (lf 139654084690112) (lf 1122313) (lf 1122313)) (lf 2751766533) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (lf 128105521160357) (lf 132505178579145) (lf 1080992019110232232)) (node (node (lf 963870386419851410) (lf 125354795368476) (lf 963870386419851410) (lf 963870386419851410)) (lf 91880723694654925561987088) (lf 119311441666201) (lf 140203907735783)) (node (node (lf 3468267126628559306774) (lf 117661971955796) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 368669) (lf 69825498701911) (lf 974935))) (node (node (node (lf 110511187435657) (lf 3326217) (lf 110511187435657) (lf 110511187435657)) (lf 1026915284114751620) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 5704425491) (lf 3342675) (lf 5704425491) (lf 5704425491)) (lf 1417261) (lf 12470404365078758055954) (lf 1941613)) (node (node (lf 119309428007063) (lf 138549740404776) (lf 119309428007063) (lf 119309428007063)) (lf 132503030800529) (lf 14832853147) (lf 508967238281003088)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372703) (lf 1144037465621479582) (lf 8389615723))) (node (node (node (lf 918820095555379332) (lf 3178785) (lf 918820095555379332) (lf 918820095555379332)) (lf 100616656707747) (lf 1925325) (lf 62129454243941)) (node (node (lf 117108257235077) (lf 3342701) (lf 117108257235077) (lf 117108257235077)) (lf 1062946280693858444) (lf 50583239688212) (lf 110016824881924623630434348)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 53332555767837) (lf 974931)) (node (lf 123705863954589) (lf 12953575585) (lf 15101272273) (lf 16980599021)))) (node (node (node (node (lf 2508919334607006007301) (lf 17114833137) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15235080355) (lf 117111478853765) (lf 59930162520133)) (node (node (lf 10805715085) (lf 3326269) (lf 10805715085) (lf 10805715085)) (lf 468400752277372936) (lf 8707854109071898083468) (lf 132506789404901)) (node (node (lf 87421443301523) (lf 131951596797976) (lf 87421443301523) (lf 87421443301523)) (lf 26941189365801) (lf 119311441748167) (lf 1957999)) (node (node (lf 990879889489084556) (lf 126456722931776) (lf 990879889489084556) (lf 990879889489084556)) (lf 9076653868811560468630) (lf 139103053717709) (lf 2056371))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 6778298373) (lf 1646665) (lf 134705812644005)) (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (lf 8560081976655523119240) (lf 132506252353681) (lf 7315742819)) (node (node (lf 18143619751945) (lf 139648446742556) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783085) (lf 123709622395033) (lf 140203773485231)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 69825364418591) (lf 8523800631))) (node (node (node (lf 900803498022609028) (lf 3244303) (lf 900803498022609028) (lf 900803498022609028)) (lf 30239321546787) (lf 128106595131529) (lf 4353927054535982366758)) (node (node (lf 1677893637) (lf 3342685) (lf 1677893637) (lf 1677893637)) (lf 95119232770189) (lf 14698602707) (lf 68726792478821)) (node (node (lf 101715631349897) (lf 105564659515436) (lf 101715631349897) (lf 101715631349897)) (lf 450611) (lf 14698569883) (lf 16175194349)) (node (node (lf 53328528777233) (lf 138553766936676) (lf 53328528777233) (lf 53328528777233)) (lf 140200551833775) (lf 53332690051105) (lf 13946306041455445885018))) (node (node (node (lf 385055) (lf 3178789) (lf 385055) (lf 385055)) (lf 127005875314855) (lf 5436448837) (lf 7584161895)) (node (node (lf 954846693886673028) (lf 3309935) (lf 954846693886673028) (lf 954846693886673028)) (lf 7449485359) (lf 121510599237781) (lf 132507057873069)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 531458844581576742) (lf 68725718556749) (lf 1007667)) (node (lf 123705863938201) (lf 869299194036617376) (lf 6913040483) (lf 139104664527069))))))
set_option maxRecDepth 524288 in
private def p2455375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a25f2c5750eba12ac23f8af490a7240c4294be38aea2ecc5f0c7f506e62cca5efc42d0a2d2f763e387370cd12f6e0ce81990aaa126c2d34a8187422a025ecc5290a56137c2eb4bd78f56168c5eac50d0a0e13642a24bd3876626925e8c8cb08e52f3e11c868f05412f362b28bcb8dae20025e4c35f07052f1e3cb8504978b168c2844bc389b214c42844bc18b1e158a5dfc4ad089929e61cd8399062a29e222cc7890f1e149c22c852c977b036c0a3450f81c6051a283c5070f1e143a5ddc10302812ee6265840709e92ede02d8468976b18143038a0a976715d42794b9f806e2e7a5d8c437161a19a4309847a974f2e9c5d7c77d09e52eb6085810714212eae11c8a0c975312ac2274ba789ee1fd420086d70c992e961ba8ba38f0a13ca5d0c5b10a592e7e12d829e973b08e44f04b9b84ee29225ccc10f0f8a0e025cbc34d14070cfc0444337866e280c0404b9583ba17aa5c9c85d01012e462178b8f8bfe19625c6c5330a092e2e06d837497131e743c5850502ba14325c3c1c302f92e1603a82f497071c6459e4b8184fe0e5a5bfc7810c552df626584f296f7125c3264b798d3e191a5bbc0dd16b12dd625585ea96e704bc1cd4b718f7225fa5b7c8c508e52db63ce879316d704a42944b698bbe05025b3c4070d1a18c25b2c25b05352d8e0f381409673030459c4b6181ce15dc5ae4b5f8c5a1e0427a4b5d880e13da5adc12907312d660ee8b5496af100427b4b55808a051a5a9c7e113252d460fe81a293cf1ed44f34b4f844e0dd25a6c6a30c8d2d2e07184f49693038c1ba4b47893a068a5a2c14f05752d0e13b83969683108c3264b3f84660a82463c8dd108f11cc42388c6967b01d417b4b3b861e087416a4b39837e05f259bc04502852cd63858b1b0c912cce3bd862a96631d6c224871f085a19ca581c60d0d462c0a597cb13049a0b04323864b092a009c2134b2d82520e6c595c16702d6008c5604b298d3612ac2264b2782520e6a592c60d0f9a10dc350866e94371f0c50d4b238cfa099c14d4b1784ce1a2414e42598b1e2c5a129c25300160962590c4990d9e11ea58fc08107a6228e43088fd11452c7612682c09637093c123800e9633108c2824b1789b6143258ac60d083a1a843254b138f5a0934212864a9623049c2934b0f8e6a184c3344b0d8b8a137c2914b0b824a0222584c35f07012c1e36b87f4960b136c2824b03848a191a580c3c510210d161a2808895ff1f543fa4afd8df6183c3224afb81ee142a57cc051083e11a257bc40114a92bd63fa877d0fb21f5c27984f108e603a4579c41311822414455483b907623042394af18f0e13a43144aef825210dc2944aed8e4e16dc4094aeb8bfe18aa574c38106fe0454136826b14212b9e483883c95cb0cd4571c4b10eb92b8621e86a908712b7e3af881b0e8d2b76048808f07e12b6e0e1855d0bad2b66265851895af112c049844895ab1e1427a48158bfe1eec32d4813902a1dcc4094ad38ef21dfc4084abf868e2afa55bc53f156d2b462e98088959f172c0444acd86860ffc18a82c2959710743224ac98e4e1d5a563c79b10012b16461847295871f2c1cc4ac186d228d255fc24305752af62ba84f6957703d455cc5a30f5613642844ab783fe059255ac473109b21344654ab3941a25ba558c5b710212abe1d8892a955b1e842844aab8fc62aa63f2847a954f0ebc4ae4aa587b60f740444aa3858608541624aa18aea17aa54fc27b01112a761a5824b05892a6e12282c095331f242944a978e2a191a54ac7b50f6e254c21b894c95271c1c3234a9184fe0b0245ec8fd11792a3e21b87cd0a512a3639c87709517199c40e4a898f5a1074325427584860cf413a82be950f09dc1b4839a950b1ee4541c35f06fd2a0613d8a7794ee0f5453fc799073929f613b8369072929ee1868a798376022253bc3d5072929d61a1827b058529ce1a1808894e31b9c3ae4a6f858a0b0c10a825694db136c2844a6b88d611a4245842a94d31eb43d0861114ae142a533c7c90a4d299621b866e90e3241c4384a638dce2986345863094bf092c35782be94bb14f4077816894b715dc27b488b920e222a52cc5ff0cf218b252bc0ef001d295626584f494a713740654a518a7e081c0b54a4f8e521c84526c08108e62174525c907118529261cb839b038a04d2523c4010a1513e63d084f90c9529162cb8508948713642944a418aee07842f34a3f8c1a1a8c3354a3d837e03040994a3b8e4e1d6251cc5b70bcd28de2d8880c946b0dac0074a338b462002518c2670cb5166e2cd858d08f528be26c8522945b03bc26e850894571a1c4d74a29806e0512513c0810096216c482884e944b1f0c32d87830705288e45f8a21810221344324a1f80d602b250ec21d0519286e133837e93f71f0c4fd4a198e16191a50bc4cb0f0d285617b82f3042e0b52509c2350c5528460038081107a241c42e4843800e210c4204a0f8b1e167c23d4a0d86be0dd2505c00708e62104504c9031189281e23c85ac940b001c426884a9407216c482888e94031f9c3f4847a93ff1a9c13f82c293fb260c4c58985080e13c241fc85d10be20fc421883d10d6001c12f811893f7099c32d878306fd27e613687290cb527de08b85b9078627d628c8785070127ce253857b0bd527c620e850493df27bc4ed867f13b927be345867913c5) (ReplayFast.packedGroup 6 0x1ac624876698cb159462b83bf122a263c4b78989154a038c1af837f0702264c5d284f70faa203c00e820d0fea1d3c3958aa103ca2eb262bc7ed09ce16ac0428201069a01ac58381990aae169c23b84991429055e1dc815712b931060818b0d806e05920abc7ed09ce26045d883b90bda315c6208157068e0cfc5868c5b8f7225ba586c31d027210fc2b2898918b600dc4b7898f128a2f3c34c829f161a262c12d826717d2261a62dc565063a04e43f684e70b5610fc044896f131e25144c4869917c62c344c38537024e0594066819109e613dc0e5877d17ca16c42e985e513261d3c4064b0d8d322df4586837305412c3634c8be306be1afc5be8be5002e035c1b987ef09d9055e4c087ed09ce2ec41dc85ed18ae0ffc1d3883312de1ee40ab80370aca0ee44c085ed12de1ee4401813909ce1fb44c7894513121a645f1898b18b6261c63286a1161931964a2835f188e26341338383053e06c4631c325066631761e888a391460202430c8fd10c1316e3dc89450d322f8c4c584cb16fa03a406b8373053a096c133898d0f8e1834350866f18b610b41bd851a82af1fb42738981077217b462b8c410b562ec41ff83a7106631742b28b07131e25144b789890d320d7c5f1898b02ae14dc0b281030706096c1338be9964a26320abc7ed09ce15944c4869917c6262c1af85ab160e04e40bf898709961afc5be840101d2035c0ab86a1131a099c1c18be9090e11fc3fa85e50ef6318628a865c97d32fa42d98515176a19720abc5ab08ce11b4216843d02ae145c3e3860d0b62317c24d81931402072c40e87410111317e2d581990aae169c23b849905e6285418783130cd5317624684c698b725bc1af8945188e0dfc1c087c70c1a096c1318117107e19ac040871f18b312c4199875a98af31043f68aa5106531465b883bf188e263c4a2896f131230d434c835f06fe2f8c61e825b164a262a620c7ed09ce16ac5d8834d00ae01ac3b3c0ad091a169c2ab81990fda139c58385aa8bdb159441885ed18821d9c01b8565189e1ac43528827187d3126100805907560ffa620c95b1222038c506822709e613dc3be84010fea1b5c31389670d56193a3b3c8310bda1fb427385ab0aca0d3c6248c4118a20eac1ff81950ecd315636b82f68ecf0d3c2b28c4f0ece0bdc1138ba518a7038c48a4c518d62313e2b2891512de038c50684f309ee089c3be84010fea1b5c313864f13152c1e2b280cd032e2e9427982270efa2c1c17b4c41869e31041df8aa5189b2dc43a6843f0c3e311c35284370f9a25bc4c9835f06fe1f54407825b0e3e19c2620c6b11881312e1138a0c98930d3c1008a1e98830efc5528c4116e31ecc5b84c41922a25bc071835f06fe283412d8227057d30e611c89668bdb20c461c805b006e1fb427381390e9a10fc2b288270bda187c6248c3f931225bc4a28993131a1f5434382670fea2f8c14e86d71316089c1b986ab185a13da30fc96f132630f44c3835f0faa203426587f50f0e1b0c30f4c3992ba139c4188c3918821fb42738827187e31243f684e717620d3c09c88270bda1fb427385ab0aca26244b78945132626341af87d50d0e099c3fa8be307061b5c4c5810302ca03b40cb8b1b05ed31263528b0c988f25bc4a2898d188b0d7c50d4c41906214dc4138c3f8aca30fc62086750d56310e4c4896f17c6262a620c5651312261c61e84cb0d7e179428b8401094210b42334c3f8f6e1ee44bb4c3d9312264c61dc5b7130d287e25e8a1e98731fb45d881390b560d5435883a705860b14551825b159a0ffc41383bf0bda30e4541895a9873092400780ed02c60714060808900d6066261bc3bb125530d61df8bf9132516b6056849b00d616b230fc4cb0d7e1e1c27984870c3e03a437a841317e223ca619c3bb1863166c49548af84722baa35fc4cb09e113b627684870f0e104c35f88ad115622bc48389051206214441c88f3000e1bd412f829b053a0ccc0244c2f800e121c4258413115222d2616c4010c9d30ae07184f697c71ee41af8be3141a13dc279862718531df43fa4be386e630945f184f10fde309e30f8786984b1e04276862c965b048c2934649849618343244acf8252149a4bfc399072e049454f49238d5a193a2f6c7b10f661edc3dc873d1246273c4bf86a5176214dc5868437025217b41d18b2d0a56015c1438ace982709ec1cb4bb183fa081c2d54b0d8a6e1f3421b8c250b4e279e2aa85530a451cf63d989e68bdb14fc3e68437161a30942358bb108f617b425d873d182614aa612c493091a118a611c7a50a4d30863e684370c1a19a42958a378e3e28da60fc3d707aa022260ec23d0462254260dc59b124928ae515869d0d0a254a515ca2b129130660738b7c94e70d4c5394c1787be0f840444c15825205aa609c1270111304602a80ac940f11dc503464f8c9e1e343244c0f8996146a606c4ab0eb916be35586448b5716bc23a85aa963b014c58e4c0b8206149a604c60d17b9301e56c89ca980b040c2d8852698071ea412686469803101c34b8b5e97ff1e243c6827d0e7219aa5fec05905852fee26885b30a2d2fe63ea881097ef01ac0fd81a297eb1f643eb847297e7241441c800697e3240c4574bef847218aa5f6c0e301ce07aa5f5c05b05852fa656c85e50bce069c25584b1082607ac456890710f12f9e3c4878d0d42)) (q (ReplayFast.packedGroup 6 0x49c066837318d9054e41485650f721fb42738bb106be30dc5838c65074e25141dd8c310d76163409c89930b361f543fa8831131e1a5c37186e913162fb462f898706e614d42fa85ef18da049c0918153163616b417782cd011131b60b28525006e10b41508755089931961ff83bf0be61d9e3b38380961b2c341504c5f974a13cc11b822b1867133c2668a0a97db1a5c3dc883f064a0ccc3a8880d17b716fc2de8a4c907f1ee426586bf16fa102406b837305420a6c021844304c6146c08b883f0101166e2b286d70fea1df43ea84f1080e166c38189e0970b309427845ab877216ac4ae4b35885a2ca243bc473109a21f23f7c4cb0d7e16dc46045ab98b61fb44c081570aca260c4c487ef069e0d1c19f834d131e251404484ab034a17942d5891501c62df45ed8803106516ae3f7831d0aca055c4c18981069e263c34b898909561d6c38f875d0dd21b5c2f285b10fda139c2d5834d067e02240fa81a516ea0d1c4a2896f15e6262c1af813910ee2fb409381cb0aae05dc2d38b1b08ee124c5c2864f05aa1adc308821d0f9a19343398b310f1610b4204881d1652264c3ea85b51016319c1bf829317491fbe2b28157130626244b78af313161fb427385ab13021fbc48a80e3174a13cc27b82270efa10043fa86d705ee2cf432781950b4e154c59a83ab07fe0efc632869f188d2cd648a80e309ee10045d2822709e61df43fa86d70c9e132c4c384c909ce151c3f686ad0d4610ec29187c910651fbe0ab87ed09ce16ac4c08b070aca260c4c4896f15e6262c09c8bb11866251434e887717da144459a898f106612ac5ba88030f9217940d585b117b6317c3e987ef103a1c7c3ab4c5f81d215944c487ed09ce16ac0bf87f50dae1ba463385490b4e11dc24d8b3d142a066458d82f916720324296842d1652010c488490d921a02025edcba509e608dc11584cf099a001c2e1884b115223a259ac56502ae26044c1896f13122bcc4c58c33128a1fb42738bb10b5604e45f685110d3a2c1c1dc874d104e1c2c4c98c5501ae0dcc448860d0d3e1f3462f849b032601bc2138bdb166a19140918791019522464a2896f06be263462383cd0796224262ac94512de0d7c5d284f309ee089c11b822b099e100432780070d3e20f44c68c47120e099c1e6886902360e0a5f6c69d1312261c26586bf16fa100c20480d7118230f42d985b9104e263c5ba8c6717ea23144618903120e210443c800717da08ac62a4c6781ae1fd436d837308e623144618903120e210443c800717da315612f8043053923062f284410a2d21de2b28157130625144c4896f15e6262c1af89810fda139c2d5817f077e315c5528c4707020dfc4c98c350c1a06cc12d87d50b6a203c61e87f50e3e1af43e68ab70cd610b434f898f16ea1ba459484730086230443b81ea98671fb42738bb106be0e9c12583ff077e315c552837f1066096c35682bc95e71a445f14ab78c1a1f343394ab58e3e19ca448c26707062c5c14d804302360cec43688fd1121281e5f186930d222522096c00f011204b40654911810207ac486c85b10ef241443b45ed8e16092c32741578772159421f89810bda055c5038ab7156a25a448880e3121a166c35d8ba509e613dc3be84cd003a1fd43718af2956b1594619890d87763154486893b124a038c5d284f3046e08ac3be84cf099a001c3fa884b0db61ba455a4c558776243449d80e3174a13cc27b82270efa10043fa86d70dc6319c49b4c3392de31541a388290aca30cc48a898f128a264c35d80e318d71f545d284f309ee1fd400e822b099e13343748a0a98ab080c2b28c6b07560ffc41485f318aa021404183e498d715944148c69922a263c4c980e30faa2e9427b87f5044e100436b86e31316319e357864e98ab0efc552835f0702040c48a898f1326038c5cc87d509e6261c40784c9151e306e393898c940f25745038ab790522dc2503c5ed140e0d1c1a6833f12de15944c7894501122adc57ac82913252ade34c853f027210fc3ea87f50dc631244c381270b9614942168437189e2632503caf5156e1fb42738bb10bda0ffc1d388290bea17bc3f684e7140e14fc09c843f0aca0eec49d8929183624fc1af86990faa1fd43718937189224cc62a85250206054c1c1846b04ce1a8449c4c55885a10dc49c8c4f84ce1c9c32f4ab78fda139c5d88af507fe0e9c2f785f5105217b429f8139087e15945838c33131e25bc4c9894506be1f5434c87f50dae1b8c4c5860f156e054c62489870a4a116422d84530c8931261af8c48956f14fc55b81030706096c133898d0d422c9423689870a57100435f45258a4a1e5c2954c498d7e2df407480d706e613b2621c7cd086e14aa57ac3bb12561fb427383bf0a7e2ec45838af512dd30be22a866c95eb0d7c1c083f30ecf040c0b34157877226042f6843f0aca055c3b3895b12d224440718a0d09e613dc3be84cd003a1fd431386db15e71ba457984728ecf15943b387770f72244c501c0e309e51d9e3f684e70b5631943b38c2f03ea280c3f684e70b5630bc0ca81cd087e15946278675122a263c4b7898917c6038c5508ba5094e089c62a8af4985f159421f8c43063a0d1c48a898f12de26244a280e30d322e9427984f7003a08ac2678be3185e2f92621cc650aca0ffc1d58c4f0cea1abc62147678fda139c2d58201069a) (ReplayFast.packedGroup 6 0x20cc3a68b71025a0ffc1d3884b02720b5c2ba884d12de25144c98be5019a068c0ce807500de2f8c4c58bf5011222443f782ef0d3a1a1c58d89830c3e263406080c90a6e2a3a5fac17902ee11ec0078b1b15e70b3c17747ef96e215d44b7898100c60ffc1d3894517c6262c096813910961fb4419899317ca03340d1806f00ea06743ea884d0e9a0b5c3f7843f0d56187c29b889105de2c6c0608165184200dc61f4891859a0b2c23d817b001d1fbe2ba896f128a2f8c4c58be506e6035c3a684c313061fbc448873915e52f8e2ba869317c52f962ba894518de2ecc11c84cb18aa262a425cc2f104e262436b857511da25bc3be8945131e1a645f18bb309e2262c06680e901ae2f9458381a3033a0c94199817b00de003c1058007109620f44548907119621745fa8081094e2a840d585e4986b020c0358bf7033e0334076815d029605f42af855d14ce26244c3857516f930be36b8c29931229462ba8aff132505660358bf702b202b250bc5b1103923b62ba87f4909b01ac5fb82f7019a089c6374063930204b46238c29154a2134031883118ea01bc03a8b71077e04e4273896f132625144c7835f0faa0dfc1c08a1b186a203c12d825f020626342d881b30e3e1c8c5288a0d01d2035c64080070c36212c41e88a9120e23b4434860b142e046a528c2270472262c30683f318a214fc52886a1185e17ea628c60d098a109c2fd864d0a6a1e2421c867280c7176c4268c29154a2dc41df87ed0dae25bc4c9894506be1f544188c77131e018c34c8aff0ada15fc1bf8381143630d4407826304be06cc3918473118a230c4818907108223ac42e88e10102170419984cb022a1d743c380070126182c074840f046e007a626c9451316260c11c8693080e18c2623c12d130221346148aa5140f26245b883bf05ae04b42ba896f132625143ea8aff0dae30d44078c750b6a16ec35e8075140e31444c789830d321ba45ba8c5f01d2319a503cb710aea264c3ea880f0e3e2bfc36b896f188e313450384c313162bce34f8770909b30a455283a715e62624418884d18f603340ce81c107ca0c441778227049632064c9898f13161b8c3458aff09de18c263dcc29154a0e9c5798989106221343f68c7700de01d45b883bf190202240e481c1033a03b463d8c7d001e096c55f4c8186220bbc63fc227156521363f68c7700ea2dc41df86d705d62134066819d03820f9418a82bd0576016c4c9898f13061f54407872706e626345b386a3131521365b883bf109a02240e481c1033a31ec15d825b18fb2a0c4b74c7b80b6056c26285fa909b0a3c5b883bf05f225bc4c9898f06be28341bf87d5101e2bfc10687230e4e15b42bf827108e621344444c77833e068c63a81c1017a0f940be831108ea11e41768b1b0e352bce1d38b71077e1fb42ed8575106625bc4c9835f0faa2bfc36b837f070230d4407825b020630f438f8c7500ea31e406681670a6e260c2618af318ee1dc263cc57518de13dc1138627057a31de356898a98eb067c17981c106220f92614c085010601ac5fb83e5033e0334076817d08f228546148c7390522622614c6d70aea30a2637c575174929ee0558a7a98af1844112487f8f0618aa41cc007048220e4482887e95172a2c1cf4c4b8c5630c63c18374985330a45d94351860a08342b6857f0b82238c4708903120e210444288c3000e11cc11b872d04e10d061a883410111287e02b8a1e97630b3c1124b078e2e1c0c23d483f88e61cc4461890711f117ce0668c4a825b0ee4096895c8bdf151c21d880d0b1b16c4291412d825a30da0cac7d102620e620c8c5350a4d04b60968195130216341fc82030b1a0d3c1a3833f069a2c1c4c7817f105217cc2f78089107e04940e5819102cd2c1e1eb80888b1b080c2c683ff105220c41d083a3160d2c8662b8afe960f05fc4c7883f922a038c2b28993128a30c435d8c6a8ccf1ba462f458d8b1a159460f806b0cce24540718ba5044e0bdc59082ec8ccf307c03582030b1a0e8c2f98b0703322ce40b34195825a260441f8195069a0cfc1a385650112307c0fa874d09ce1fb4638883318de1f2c092839d07321e7c3d2836915820a2c03780f302c6059c0cc80510386150440e86670a5916ae1ec839c832b20fc3a689810fda139c09685650b5631c41ff8bb1032a08040fa8833011231bc3e5827b072e1e7c560824905ee0bb459083130aa62072638c3a1074631be4c48c6d922a038c4a28c6597661df43fa8c578dd21b6c62f483f930220fc1a7898e907f04b44c087ed09ce15942d5883f174e1f544c789450fea1b5c62b8bb107460ffa62bc9890fda139c2b2891501c62e945d984f7044e08e426484cb08022cf44c589870b4e193c3e885530d561a7c21d85470a452e9e4c98af5904e263a41fc4e70fda0e841ff81cd176208040fa80891502040c48a85ad81c605022d5cc57183d166e0718ba4832708e44ee41578e16193a0a9c4cd0f0d04b61dc895d1302054c2d58157186e260c0bf8565122a30c407186bb174a13cc27b822709921df42658403080e1fd44c38c5f13161b5c4a2860f068e2e9c58382ef05ee1e4416682cf00d6064c037812c82a725bc0ab89830aca0eec3f684e713022ec42d58c310d76054c18e834f068e0cfc1a6898f128a022457a869702721f543fa883f0dd2261c62f85350b96))) (q (q (ReplayFast.packedGroup 6 0x132c08785188e3710dc5db41598e461c9c38d8a0902b1199e43080808bdf001c573886886a30eec49a42758aea3192031c98106a220a403180ff8f66264a031c2751302139c096806301fe0ffc1d08351105220c41bb89930faa24544c7894501c61a643b485ef0db61fcc33345ef901e1d6419285ee8ed3038c3ea87230e561c9c3b48903118a056427b87f5090e317a0acc56d02b11da60718841110a1c6c3c2836306c22d2c00382730072007414e471b91d621041ba8237045608e4003860b0c13133c3c345ef901a1d640da83330b8f228c1e740ff87aa0f5c60f806b033e068c05e80ff02fa002c01784790ed10d4613a806313020d443d9899307b20ffc4138989131e15d4638435186a226242ba8c6d174e263c40184e7122a26244c9894501c615d46378bb314a21f5427b82270472132426586d70802121c4c5898718be193c3e886bd0d561a7c2f743518fda0e841ff83d90fde20ca141c10f070509d64b786090bb6018c4c0827507560ffc4148831077e264c4c789450f721f54407872317f20d7c425838106fe24540718b99020e28341a88c6a84eb18240318981025a248c3dc835f130220a44c9884b1062263c14785db00c604b427387ed122a038c50682270e3601d4035806f14020f2c141871f0e461c9c4c682750b8e1b8c3f9898b09ee1a8c61645c78f72038c506822706be212c3ea8aff0ada15fc23988c3120e217404088cb13061aa42e3860d0c9e191c2008be714aa10dc4c342758bb61ee4147835f109624540718a0d14020f2c037806b044e1f5427386d705c62bfc2b6857f08e6230c483885d0102232c4c18a4b011209d42e3c98b0d16287a13ac6a9160e171c13a4a4b84fa0c6a50fcaf10f02188c5a548cb8d2e12bc020875d012a143a141c7d50f720a3c2ed82d709ce20342d8828311221ba436d87f309e62df426685c108e6292c47042838cea1a5c33f868b130626344c5827508f62c1c1778283059a0b3c0ce8089001e02ec0e542758c1a245413a819d01fe02fc05d856311961e2c3c980890c9609f415f84530cdd09d60bd8179001e022413a8279006e2c940a18a07821e261a500c0e30faa0d7c1bf8381101e2fe45cc820d020e0c14393827106a2220c27b8907003a20f641e80068e370a3c16b819f03460bdc17680bd0dae1b3c07f800b00460b5417c8087061e05f415f84750cea1c6c44886a31835248e2738923154a0f741ed806b033e068c05e817d01fe11e400582490ed1248e1f983bf0bb61fb44188c7700d601bc4c987d50f72203c1af884b17f20dfc12d8381122a038c5cc8107141a0d441138c6900be0aea448c7590eae219604c83368c13018c4c0812d09ce1fb44b7860907fe0eac48a898901c615d46378bb309ee089c264877d0996100447689870dae189c59e82f705de262c035806f0506193c0ce86ad0d461abc07f88330a8e10ec05d8a988fdf24544c480e30aea294463784f70dae089c20086271246262a304c12d1302018c3f78c290dae31d40358a0707e618223f7c4e7154a0f741ed806b033e068c06680bd131231bc0be80ff044e11e4005876985aa0bb2304c3bf0f720d7c1bf825b09ce1824552806b033e068c06680bd131231bc07f82270c73013415d46098f720d7c1bf825b0fda20cc61489151312038c63c41598afe11ca031c981025a1fb403183a307fe0efc1ec83d507ae307c0358bf7033e03b4079817d08ea11e42b0855f142a003c5608adf02b220c438d8b1b0c220bb410e86090e7a264c4c7898d0faa187e393880e8c131f3c33586390f4d13b602a8abe82b3260403183a307fe307c03583d5025a067c1eb8bf701da05f423c8a150dae0f643f688330ed21c2c50f8c111899018e4c0812d00c60ffc1d3861f105220c44b7815916e213b22f9c267053913b61af898f128a1a642f9899310961f5409c82d70fde283464080cd01d2035c30d81a3033a01d40378bf50506022417782f91636182406080c90fea1ba436d8865189213b44c1898709e214fc5478781131a1c9c5184865827210fc5f68061130e14d40b247ef844e08e417b8b3d05de262c0378283033a03b40a5800f05960b3c04488cb08f50a0e5fa8891011105665b886d702b225bc1af86d70506033407480d7033a263c4a2869913262bfc42583731902182458382f902f20222141c35f0dae28344a28993131e08dc11582390faa2bfc4c5856d0afe2c1c4258865033e067403782e301da052c00788cb01120be43f785b1101a1c7c393831b05062632465c5c7039521962ae81790fde0be4044484b879a0e040d98bf88fdf1a6442584a10bf614fc29a89830fde261a0acc08300d62fdc0ac819f019a03b4250817d0a9225bc5b889451326263c34c8aff0eae28342bf875d0e560a4442583cd18f918263ea856d0afe1fcc275884b0c121e1a2f9c06b17ee17cc17b484d8d261a644ee46098c120204199809305411826432885f1152240c465884108e6182400347ef89961fbc52a484b8eae1d74391833314991fbe25784410102146c42f81151085187e4c0806307fe0e9c096884b0c3e262461a857512de25145f1898b0fde033407680f302ba052c5d98b7d001e2c6c264898705de299c1658ad08fdf068c0ce807500de28045fa808911220bbc58d817b08f6183c39f86d48c3f26243f6898100c6) (ReplayFast.packedGroup 6 0x229436b83cf100228341af87d3045608dc11c8ca299bb1ecc64a8c3f0d323384391872b19ba16ec0ea88110bd232f45db8141028e1dec3be874f17a22dbc082803909ea28145f88413045b08b43154ce1901e1d643e98bca99bb319436b880119b31f4c3f187e5101e204423d872308fa311a647c1d518f706c40a041d3922a0f9c66e83ad01c6338c0e9898f105626240f3814716aa00e463d83c70792320c4838375045608e46534c7b828e00e467183f106460a5c1ba890715a632bc42441d381c6200c1f3874d106e176c63d898b0f52074a63dc69901c6338c11c8c9716be103c2cd837509d20ec44838cd919062b4a0e9cc8f0dae338c3d988010fa631ec664880f1022074c0ed8cbe98f7323c36b88010f261e7c1988ce307ce0efc1e283c70792320c4b78bf1073231ec08181db0281323e198869919c6338466481d303b6323a554caa9100132fe39588d8991f1ecc3ae8759199e1c8c3958b9311b2235c3ee881098f71b5c40087e50fc611ec23e87d30f262e4c34c874d0f6624ac46c880d0e4e1c8c4c688d7099a13d42008cbf18f62574373898b08262b1c1138c2e98f7323c03a8c7b073d33861e383310eba1d64667872719c1338e01f81e3028d33861e483c50662320c510888511a212cc0228c2f053e08341394cdd87ce24544c98b531042207c4c4898f03ce1a641988cc9077e0eb40718aa7028230fc64a81030362337440087910f121ea41cc898b19bf2eac4b74cdd8dae1c543ac898b060e08e46508b9299b7077c2f54c658eba31942588b9299b332b427985859976161266bc29b002a0a7a66ac83d10862e4c3928b6e99a7011414e4cd18ace179a667c48108fe13da666c08111fe1cca665c71513b9332619883f0998f0c9418183070536189c3ac489d800e2272662c41314a9330e24384f699830c9402284ab053e0c143ad4cbf807200741504cbd894e15cc2f24cbb89e6121427a4585908e23742c248d9995a216c33388d911ca17042658a5509e612142c24c6d8f9a1a846364cb9996e269440f89a0996f208c41689ea996b25b44f08cb38e2a32c63d4880099471a6464a8b931092329c41e88bb008a2cdc255844f089a133c0848403086a328c3c34caf83a606cc0a04cad899a152c2794cab8b6e0472654c4cd0ace16d42a845ef8996133c2f7811c994f216c5c988ab107a133c27984f5090a104a652c1a9035620420f8c90d03e1328e30288d698cb1d743ac84a718c9328664b8631081a235a563cac70c992ad612d8ab4993f1b945b74c9d8e4e1eec4064c9b894217a264cc5e90ea6204a64bc6d90c0218aa64ac4cd0ace13ca1f9c39b07e60e7a649c7230db21d622d7c4190b5d324620c86a10c89323e12d8287050a0a6c16a822705de0bd4050835a991b021c041835a99171f8c3808800991307540a04c8784b6040c1cf4c39846230e263bcc770a513216216871f0cd1320e1e383c9109132062ff867d0c5531f625a883b119931ee59c819e98f3040c0a14c778262175c2914c7581ba15dc2794c71880218b2636c4370c1a2c9433483170e8e0a2436582150c8d31ae06b80e9141531a6203862c98cf159c2b98bd098cb1c8c46b4c63885a1122558c7bd1561187e3dd861e98bf212445d843298ab1f0c133867d0bfe1972628c695189b101c5af4c4989421d72623c5b50b76293261fc03f186b07940a34c2f808a1a6c1504c2d828e050401f8bac984300e414e4c01899e041c05c4bff86660a825f6c4cf09e52d9e3738b6690331494294881917d92fd604088ff0e612fb63d0866897cf129c5264be58a4e137c23d4be38b6210b42924bc18f42148a5dbc0450d3612ac5aa844f09de17aa590c04516512be61318af8962b12842364af984be2eb2578c32b0eb908a612f822905392bae5118434876b0ed44954ae98c96191c24a8426876b0ed44ae4ae78f8e1cec3344adf837e030409b4ad18f161e742844ac5944223a2556c78d15592a961a383a707fd2a7629285270f9a10ea50fc7ad13e3183c3d3490b80ae12f405649098f5a27c2483c36106c6210a482c499092a1432481c04d015923f62da85b717a2211c42f8a0511e3180c3c348eb8f5a1932473c7910f4a143246dc925047224da336c66d0f2a19c23b4c7c50ed122a63f28a1e914f22a4453489f9152227a44ac8a911292226454888890fb22a443e486f915221ba42bc8a910ad11ce47384728103239c040400791ce001a459c8e71165211647e8844916323f4458485591fa2152305c9030c15135e48184d6910b240c442486b920621aa45dc9031175235e4838ac4907b241c41e48d5920e23c2469c90711b522b648388ac912f241c44b4867920e219a42dc90510b522de48288b68fbf242c3ef48c992121f7a305c8eb0c15135e46984d690c7235c26b485f91aa135a239c8c908e50206431808090b7216c040484990be0202003c849000d2116422800695331f045744a758662318a4bfc3a512fd27de3e289f694a3038c60044ed874e13b24fcc7c313f119263518648943f136c5e04a1d8a7a2be2504c67915d528063568a9c92470e8453a48cb8d4e2ffa462c7ad162909663d5825891870c3c50e48a38aea31b20acc69916421f543f981590eb12186250875a80c7018c61b485d8e4e212e2ff865a9083263434289828fdf1f3421b86688ed3)) (q (ReplayFast.packedGroup 6 0x7640e784b319aa1d5a046c1470282012c085808d02ea06322b7c0dd031215bc0a38cf10096300604880930eb9060e06e84cf020e30042798183028138ae2d2847a9c5307340a04e278cea1a5c32584211305389600b841498131a7c6044d49886e3522565c7ad1595388e049808f0bd1346e68d85169c4305e42b14e1f821e38763df85190a3a34e43c2842d0e3e0e0c12d86571c3719b44c64e1986be2e6270bc08500bd3856217851c9c2707940a24e1184c6097c5084e0f8af21792706c2270c95382e3e1810f085e382a40cc4371031382e1c187850a3538260818a9c9a3334640a24e07878a1efc5414e0581ea141a701cdc9131d3806393898e9bff15a45b74dfd877e07341ff4dfb839a058a2d9c5b90b6629326fcc103073522be37188ae9bef101c4c14df58aca13ca6f9c2390c6137c63478239053537be2de87bd0e4e20326e7c6831b9d37b62b2857d1256376c6f5c5070a12107c6f4c4dd001d379e3958723149937962658de381c62eca6f0c023005e0b026efc4ab0d022b226eec24900de0bdc17686cf8d9e0b526edc0f101f2003a6ecc25b0cbd375e20184489bab2c6c4ae4dd38aca03346aa4dd1808612bc6e54dcf8e521d6a6e6c0b10231372e340842f0899372633b87bb0e4e2e3a42ec67710b92e463de87271721371e3bd87f49b8b1e843ca8b6a9b87040c0e6816a9b830da43e78285073d356e400879b0c8d294634b840714a208bc5a58781099a356a6dfc4ab0bd136f6203898a826714a429181c7017604ca6ddcc47101936e62f0875a9b6f187c3bd86589b6b1d4c5f387db101d36ce2d18bca9b630fc44098ab103ae07a439587230fba29346328be7091217926d7c5250a522f643d281c9032936b6217865e9b0b36143224d9f8fb6367a6d5c239131536a626585169b4f096c13f896f0f7e0f14569837e902b0b0c162825b04fe092c4c68815131536961e3832707e1327e36c8c9e816b02d408c4da389b214126d0c7270c3e204c3ed8c469b3f1f745264d9d920e0dd26cdc1030a49366618e82ba9b2f1e0432c4d958c261e9a6c9c0f70a16009c0b44d918b1e14226c7c7dd1019363620f8afa97cf12c45f34d8b821e2e643c285189b13036c5ac4c81847232026c3c42d0a3931ae2b3857318d5361601984269b0710bc32c4d81882635fe50288b49afb12ac34d875a9af7079c1f841018efa34e207ec0fd001204026bcc59308f535de1958c2e9aeb1c64382847a9ae7202c2f44d71866230ba6b7c70119d935b6306866e9ad7260c34b8841131e18345494d69987a179a6b3c50d0c862002549c6ad1525359629e850a9ac70e0c1bf8845036221b408d4d61907a357e45c84309abb08fc1ba43578f7e35721a2c357068935761af83c50701356e67886289ab310c46abc8bb16dd354e32d865904ca354a6aac141180a179a6a9ca23086135460dc81329a9f1424018842881b300e406c81469a9b1dfc4074d258746307c1cb8399050e2c2a370c6e11a49352e26884d3141535263e881291485351e08681091421351611a832b1645350e1b28367107935063d6841d0c9634fe3c687a10a1534f62db85e49a77099c14f4d398f7a16dc4064c858f7a145c642880c9a6f0c5c1444d358c521e042784d33825e13845474d2f896207945504d058d861e1a527c75d0eb212c42538a4e82b334140ac86750d261a644c289151316263c0718d2f13120ecc41889809a630ee44ae4d2f8aea31bc1dc84f7044e1004696c15712b934ae03c81a29a53133c27a4d27885a1132692c6011425348e4c58b25130534860d381b30bcd347e18282ff0535347659b81a716a9346e3c0865c99bb0a6c12d83968adb2dbc301884282b334144c283b3130215b40ac898f077225745d1c34f00c505664c0891501c61bac451895d1312018c414831d13261ecc0ac87f3174515b648a83b31302038c614898f0772228c4ae898900c620a418e8b9713261d743ac81a50f662bfc66787230e5605642b68a4d06de337268cc37b053d30a641888271851345e5b788bb149a16fc2184d15881e08ec5af4d1391260cea37ac6f508e623d2688c095028d343e391880e8b07231c2c14ac387b22b0a686c0450899342e37487f49a1304f414e422d8c0608b2683c60d0d42191a682c1d31289340e3908658967f00e459f4d0186fe2be41c04cff8c22193267ec03904760a820e9c1d3132133ee0ee814099f30c1414f4cf7844e0a82650cc97194233d637288d699e70344082814099e31b9436c862717a2281426780d109e9074e0e9898495531ea46458aa899d733b46754cef88f61c344d04ced8e2611ea675c9dd0e1a11ea665c70f199533a63db8ad899cb25a4383896699bb00fc1504cd984720dd2647c32b0662257a0e9c91501c6074a452c3cd07962e4a0e9c91503a6260441189930f6620b44c78699105e262461f88a5191e0cac192895d19b2337440087a9131608e42cd8375192e15cc6238ad299bb1b5c38a898b194708e46254c8f99ba339467348a5922a260461f83bf191e328c18e832507fe02041d588a506ee0f3a651cce51946339e3d4898a99cb325434c8239179e324c2cd8375007215cc670c90716dd328e34c8ca30e563304181875913060a6c36b8227047220044c5879b0fc61f94326841908f5328e34c8c8f0f66325461f808118ca) (q (ReplayFast.packedGroup 6 0x251411c8693155226240ee837516b203643c1878506c20d8c315862d18ea0612072c945152603944c182390d260ec44c0882f104620b44c48993131e12ac64b8cd51a460dd43c18bef0c5a1b942058ce09a47061c0c585ea99ab15ac2da85e498531f3c69240e59552262411c86930776264407285650aee261429e87ab17be1e746148c31979618aa614c2390f06062c1ba4bdf8a0a142420080cd186218b20c2c487167903963498239155226241dd8991030a26143d5853d087e0ec44c08823105a264c4c787b3192e0394315878306ea034e0c389f301a506160738ba481cb1a4c11c8aa913120eec4c883b1130220b44c786e5087e325c41189930f66261429e87ab01a60dd43bf878306c20d8c3168b3d002e0a8419983250ea236ea069c0cd01a60614072837117be1dec3c0860311fa210c2a88b6e97bf18b420084110a1622ac264883b0fba1e1a59ecbf311561042554c3b1130220bc549c3bb13212a46373895c951b0e9454841b982da06e40b44a5185fa17ac2f38099036a2122525c2ff05f6196a45bc39b0f4a299a3b1c22f10851ce634f86fe8e1b039c5dc46ff8c1a19b63d4864483c31694386880083b30bdc17686ff05a9073e39a86130fdd063639a86130cd5047e33a811f0f621ed43db87b90f6626344c3896f132606344c78737039e18344c586910d26260c4a2843704fe19b20e7c6750fde19ac4c1827f0d3a25120c6c69903b209fc4a2411f8cea06344c8811f039e262c34586910cf21a4c4c78983131a25140f0878d0f121e2c3c787ab119626141d88aa712561ce439a87ef0cd220ac40f8987187a10b46d4473986961c3c50a84b700ea01ac23d8089103e05e44c98563149616c42e78da7130e2f7c33741e1931e07843878aa683c326340f0879b0c26200455784b78b2638aa0f0c98d1306263c0f088010fca1f8c23d84b7155e2a9c1a580750ee21ce450a449b86962cf20f0c98f03c2126c2d283b506961d8c17b41e1931a260c4c7882b103e264c0f0898514960ec4495859308f61cd43f78987187a369c28b842d0cd907864158989103e159450785a30e6a24ac3f781e11ad11d8e4c7881f105615943b189850b462aba3b1c993131226344c1898f149613c4200840d0ec6261c61e85e70bca145c0f484b5086622dc46647638f9a10dc3f7866f0ec60a9c2334a4b8efa132c4c387cd086e1fbc337871f04fe203c2b7c3c512dd073e08f818d132219d43d4856f128a1a64343869d131e26344c187070c1a341c6488acb0c8a26142008421155215943fc86bf09e2261c26487cd164a1e9c10a8ac1039d15be3d486750ade263c34b867f1306263455387150496341a2becb25130d15be38387a907622a9c495824b06962cf45498d5b0c1e35e208fc18d132226042b78945023e263433f845c8adf1a6422e411f930206344c8811f04b609f413c827f12de2a0c1df856f131615f412582a3054a25741ff83b710eb24ac3afc1f5040202222bec60d0f5219d454986471ad6192c38a87010e2635bc4628401084225743f28985001e0edc271892b0b2605ec41788230ac61d1c3f789870bb2295404181f50ebd15be4c0857d1321047e4c0818d132215bc4ae83b71256047c33a882f104620b44c48993131e1a5c34581d91306262c4c38c3d0f5218344628d071c4e192c43a89850e261ff420082bd0582295405383fd0ebf0334695411f8cea089c4178823105a26244c9898f0d2e1a2c0ec89831316261c61e8245049a003c43a8a4b05860d0c1a983fd07ea0224528896f141a1d7c0668915023e058a528c7cf02560e72525c87500b6016448a875f12de1f3c60f836b072d21d61d083a712de24543afc10f1c3a1df428c456f930206344c8856f0496262c2bec68b08b915be4c0834705ae06344c88675057a0afc1d083a7006e25bc48a835f0ade0e0c1c0814502860c0c0d480db077a20bc44d898903ca199a2b7c675068e0af41d38915074225bc087898703b21176416898e83b31a5c3458d22831b06340ec898f0d161a6433f898b128a26341d98981077225741258347118a261461b8063039a07d410081fd0112245413e850f006e297a0ecc1d905c30ecc4c041d9831a19d40ec898b0cf21a4c4c689451a620d541f3845d1062262417084a1096e12f441389930ade261c3e684370fde19b43d0861304fa11ec04485cf0a4614b429881b900c626122b7c7d50b6e1d7c0e685e885c30d5441889890ee2209c36b899318522bfc3ea89850afa24ac2b78987187a2ac41df875f07f607d41008089149609f417082bc8ebf2ac41df83ff154a0e8448a8e1f12dd15be3f785310f1a18546f6445d86aa0f9c38f87350e721cdc4c987d5101a16c4418875f187a28543e6843708ba018c4c28531145d117604f808903ea30da0ecc18d0cea07644c68687128a0d541dc895d0e16092c22e82ef0da20c4c413874a88bb0d54385824b0ee2055c177845d057e28041d088c283b30f9c3068d31069e20c438589891596261461b80630aea07340fa82010bd602242508a8c839f18345928d370fdd063633a898310821a4434b869d1316263c4a283b313020d5469881838c1a1c2c12586490c8e0bdc0bac02d0f5a125c213408d81ba2834117835f1aba1a2c528818317e6211442788cd10ea15bc27984f7099a1034313808d03ba) (ReplayFast.packedGroup 6 0x29163d58a449c731f2c71c4b6b8fa22daa5bcc60d16f132a63ee8ca89923183464845af8e1216ba5b9c7d116e533963e88e4c839f1a940e747398e0e1ce2645c7a91915332e6658ce495cf184c5734af3848e2bca73bc7930f2a0c4418c86d4996b0ecc1d78cb513d9340e26684cf140a340a73ac21d0515340e45f8bd10862340a739c68306620a6a634c56509e119ee2ff867b18d12ba63c4879515d139c6052806080bb02a402e4e6f883a142a736c10f19f539ae25584489cd310bc4da4e67881608fc31646c98eaa1b22732c48b0989398e2ff867b0c5539860e485590bad365e340842f1b2e146a717c7950f12191a0dfc6af084206fc717864e9adb09fc3e78d6c9ad70d4c6b54e598a5a36bc26c854694cb1c5417b4639849218e202cc6a90f9e09fc21b80590cde0d4c1a18e5880b309fc354805914c935662db85b51ab12c763578b1c80b31e8c3ca827f0d52016272fc0f917ad3976212864d158e183c5074d6d8d4635b2046c22f0119396e63a893c9cb31e8c72a4e57924609ec1a18e57004a0af272bc08500be248a72acc1f032a0222729c0a700be0b02728c6e71c05393e30a82790cd52e6e0068b9a9c9b1384097852c9c9712b40f485ea9c9312b42f44e47895a113a722c5b715621df428b41c5873607141cb4e438062109a720c7d5101938fe0818c0e89cb13943d34e3d8dce08f4701413586d604d26ccc2271b3138ee2858509092610a271cc27b07be0e5a71bc2bd004a0b0a5cdc36917352d0e1b48b42837f014c2108466818303040df4059872e0b0c02c8c1e946f10dc3f78a370a4538d63938d389c67014c718c24d058938be24784c69c5b1f5430f4e2b8126289a713c8cd0969387e21b84689c3b1efc4528b931c1316ec4084e038bfe19dc3154ded8f7621726ddc6e311d9369e2ff86770cb535e602d82c49ad7016416246c997ce1d4c3644d6983ce2d520dfc1bf0269115e33584570ce5358e06f803b028d29162978a449a970da4142839a9a6301840b5402382ce008c0b54d2b80160a2a678c369001d3386004800d04a9029e15e80a70581306e07380db12312dce1b58b7296f709345acc245001d29fe4f089b516c2270a1caca7f07292c0621787bd0b6e19643bd880c95531ecc58046718f9a1aa421b867090bf0c4418a8224902b12745bd47fd975e1fd22b5c23906c60366067837481a713d43c08628811b189c67884cd09e901ce1dd89911552262406c828f07622604039891501b607740a080d312de1ee41af8a0d020e043c6ae8823105a08bc42288431326263c04689f30ad62dbc30081848ad715ac2da85e6830b2dbc42f87db0f0d034e0398915155226240ee80db028e00dc0a0810301b20ec44c083b712ba0d1c1dd89910c360e8406987fd030a089c162882d0d65061606c83b113020edc4ae834700e6245406d8aa9131207740a08103028e00dc1d087fd131a034c4c183bb030a264c4c88a59105a110c70147fd84fe1f3c15d839b044e0d741ba40d3876226041dd83b712ba06144c987b301b20e840398915155226240ee80db023e051c01b8347132210fc416898f13e62054354898d0bfe034c39382270cb6096c15d418590462642069c0db14b20dd400b878506c20d8c63a8b3c80e703641d88981076e25741a383bb13222aa44c483a700e6034c02d87fd16b220b44c788150d5226342ff8184902b0b0c40a827f183506161d38185068e1c9c32d825b05762afc124800f06d604841ca839b077e1f44576898696b32644567c82313251ff633a86790586056e13f898c81a70ec44c08aa9131201cc1dd89911306034c5b0898481a7260c1db895d1312208c416898f0956034c2b281891a56056c6df85b1187a04a454e40d3931233842f285b1187a1f4426c8ace80e703641d88981074e0edc4ae834707762644554898912de1ee41af8b59130a01cc411882d0aca263c67080d313062dd425581cd0bca0ffc2d88c3d077e1364704838081a72aa44b78b59130a0ec44c083bb1322208c416898f00e615943dc868b19c2283c35d89930ffa1eac06c83a7076e25741a38989087e016c698822701a62832698c2ef05760b1435488c296b30d7c3dc80d9076226041d38139076e25741a38aa91312039c2bb8a5b16fa2834203840f044e08bc4c184f300b6133c15d825b1ac501ce1db895d0776264455483b113021eac411882d131e2d646708d2b00e61412695c7ab0f3a136c692cd75100133864c485330a7a30f44c18bef89561792039c401077626441d88981105a263c34587ab01b20e9c1db895d068e186c5ef8509044e03dc0778073001e200436b87190c522fbc2144b598f720eec4c883b1130220b44c7868b10461eac1af80d9074e0edc4ae83471552262430d857b0312062c6ae8375044e08bc5ac807310021c64382847b09b6056c284850501ee03bc2008429001e18a45f7c05b0bfe0aec5c6c2791319056e4c485330a7a30f46df898280e71eac3ce87e50fc61fdc23d82ef05ee01cc24b850d0a0a03bc0ad800f043a0aea5acc2270f561b5c31086d910020bdc3ce87d30fca1f8c3c3847b1a96125c5c689868adb18042b6439d874e0d4c1a18c1f011204941ce4a43824229722d5c1290fa214cc52141858f621ed43db87b3131a261c4c9827f025216aa072c82b131d0366072891501b6))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc6b8438f827221343ba89ad076208e466c862d125e033479141db82721ee43db87ab0fc21ec4306838f133626ac4bc89c5008a13643d3836906d6003c21281db1cbe24d21c7c9810c1a1edc3d587e10f620e3c26c87a7103e04e43dc88db12a626c44bd8d6906d20dac06680db001e24ec2128bd692a7079c3d5833107620ebc4a785650b462dd4497494f900232cc36b8c0d12c1236e34e869913610e3e21c89a91812272c1988c2f06e635a21c2c5ad0f620e144a3894f0f6a1edc54a81e712a6253426c85310a52148c08185cd16e2254446d868b103e25521c2c7ab0b5a256426c85310f6a0e3c4cf89d31572276c1c28f1d19b2168c06d89389573079c29884d90f561ec420e8f171ba6142a1c7c7b90b5a256429884d90f561de43d88437151e28bc08185cd16e22ae41c78b9d13a208e478e85a3171624d21c7c7ab0fc21ec44ce897104723c742cf847b0e76184c339838f0f4d2e760f388da9573207c42648db89b21eac3ba8141019a036c55c850b126e236c6384b71886e136478b86a10b3e2916573847a92b31eac3f087750f6a1edc4e4899912b2271c11c869319b2036c49985a31861256630d86a10c1a2b2c1d78f0a8b5b04e41d687b3134a25642d685db148a270c65a8eb4948b1ecc2d68eb50f661edc4e7852f09b21cf45b887b10f56165c5228f21019a2d4c56087a71e2618345ce4cb58f662d4c07183b119b23d0465a45ad8f661edc4e787b90f6a26945b881390f6227640f385ad1e8626d42a3869d008a35a40a280cd01b6033c49f8eb50206139c3f68bd70802113c22584a3085a10d472c88b9117e16c4469886f0bce161c08e8549034a175a7a1c7b30f6e273c39e85311386038c1d989ed19b227843d48b2f8d42183470645ad8f6626944ec81e70f6e273c2d689b5008a35a428780cd01b6270c49f8ab91d6916b63d989a513b2079c3db89cf0e7a2dc43d884371b5e040c59785ad13852cbe3d987b7139e1cf421b8b710f6213645178b2f0aa624244f082391e3a1eac1d989ec93731ddc4dc8f0713a13d064ec859d127d3cfe0d88144987303342008c389e7b15940cd4f3b8c1a092c3254f3984b63cde1df83949e6b08541444f338e6e19aa61cc5650a0d307660e8c3912813cc62f5854b0b852866125860d14313cbe2d188011e42141438c84289c3f136478b441b8c1a1c2c565405380a6106c70f4eb79d6e25f2796c1990346155c0be4f2b84723ca6371862a9e4f2b6c2934f258802141a5b1c0e316c5394e3518e529e4710045eb4f218a0a00c42844f1f94e60fd409883949ca718345bd8b1d1ca5156e2ad87a69e3b1de42848f1b819a0dd278cc3fb07ee0e6278bc531121133663bc8cd89e2b15944004f138ef20dd25dec68f0c55076e0ed8bbc9e2311e42c78f089e1f10742834f0d92c632cc4dd4f0b938e1c544b244818bce12042f44f09938224f42d0859108f538363bb877901c62d2c1ba84011c193c1e2038b4a9e0b0cd41f84f0381261d6a66dc4b119b5227e44f83bc9e03096c08183949dff281445f4efd83fa2a9277dc0cf01be281277cc34700c53bde1d083949deb1004318418b8316061c2f340d981b2210a779c86f18cd3bc60cc802100c13bbe0ef85e89ddb0e8c0fe83fe9dd722641de4ee983ba179a773c06f01e6068a772c77d19393b8e11682729dc33a245b74edf8b6e290276ec60304253b6e10e82889db3040c28e4ed784720a8276ac12107353b4e3bd865a96b71f445ad4ed18092214c4244bc1978219ca767c1e914413b36133837c9d97144c32e4ec984620a6a763c2fb053937f62db8ab11bfa179a762c23905393b0e3e88a2e9d830d9c08383829d7f0b645064a3b92b2254c51d89549d7b26ec071891c870b08e44ed437d870a1de41be435b85da0894185835a9b931e0c3ba837e8b1b372464e842d0b193016602881097e7035c41e48f597e6213a239c47311ea1be275dc7d3101d3ae63718afe9d6f0ecc4b841938326255275acbd313d92d06123871716813ace4a7833113a93ac63ea8ab09d5f1d34757868d12a13abe757868f0d3626b2757c9dd0d2a26c2756c6e30c613aae20b85a10a093aa620f80f90a153a9e0218bbe9d4b06740d0809f00f13a8e38a87e5100102360718d5d011a0dd2750c0d117d93a7e1998325188d3a763ee85b5101a1d3c2f24e9b87f60562205c699008a30bc14e8e030c6208b4192840b1d3320f444182729d2f10944734e958d223a4e20380d29d232044183880c8df71bec3234e8f838205f2596c4e116593a36333886d02393a2e0e28397044a0c441f14e89846e08ac4214e878e121bec23d4e8590ae22fa741c3a30731243648681ec9d032b4c50d4e7f86be1f0c13383829cfb2b2c20e853d1a7d39ee345875a9cf30e9c02a81629cbb00fc7094e5780822efa0c1c34b03052bbe3e88aee948b13645224db18b6e36c251bc7cd146d39361af8b48998f1a3c6634e458f7a39124fac7c513e9362e3e28d8a9acf1ea46b34cc18d3633020dfc24d037d01661d080589bdf1ea472e48af8d0622ba0c1c69f030520663e388189bbb002c6ee4c778fba37ba0e9c28f03a52cbe3e88c76963b2c745974aef8a6e2bba6e7c3a11cad2e461928dce8e2319dc5c8449b8e22126a6adc7a91ab52b1e3d48ac695e71c0c5794639869218e2719c6af1c65) (ReplayFast.packedGroup 6 0x2734499895f12c935de026891494ef0e8c618828714ed064e1b581929ae3015460f49ab874a09fc4d58ac1073533be1d2827f07292bee2128afa998309fc1ce4cb584fe0e741614c71884a093c4754c31840a07e40444a978f52092c54b4c098a662aea5f1c16702da049c02a808897bb07ec0444bd78eee1dd427a83730c592f561a289fe97771d043f04bb78b4638125bbc7150c9921de43b81ec963b0a143374ae7982e25fa54dc277153501a6126806900692b8650f89d4938b015c4e249e580ae02224e2c1fb02d926e61988d7c9357013c1d2827f072a0e6c5ce8de112f329ec0b149598d462c723bcc04f004605a453d802f05750d463ba83508d2b1f944ea4351880e1a54316404d809a0d443bc47e18ce62b843354779870a013402ec7b31042264a029caaf130101363da898d009a1ee43db805301fe017409c87b10ef227144bc827f07b20e841cb8b730f2201644d58e5313711de602687b90f6e014c07f805d0eee1de44ba87e11bc625f23f0c0ff104601323bcc27f07b20e841ca8103130a038c4c38f1f1c520ffa026c9890f6a01344c6473d8fc20e12026c04d00a61cf4071877703b6256239ec99707662702026c7b912de014c02689850ee61cf407f805d04fe206c338404d8f7225bc3b98053130a1cf43d8805d04fe1aa421b866f0f460e7c098812f0c2a03fc3388741001e022402687790692276655389808e7b1ddc39e8b4b1b7a260a39ec05d0d46183439e477981c601743bc8b4f057d275e0818be280a7014c52248e78e021932029c9e501fe1dcc3dc88e712f2208c02989d691cf1ee43b989e501fe239c4b7805380ba04e43d8827f07b2014c1d0839516e6040c09889d914e6209c592877507fe263c4c581cd0dc605041b9862a91cf1ee44f280ff16ee1ec402e80ff13ca1dcc3dc8ae704fe0f6402983a1072a0e5c081813114e6209c4734b9d84fe38dc56048e7964a1dd41ff8823039a26cc4ef89e902822dd406683730aca31c44734ae78d4618345898ae716ef208c4be4ae784fe0f641d08ac1072d27964c083b313c9014e13f84d90a6234cc21b86a90a4619bc57385cd0c2a003c029847a93cb27944c04b7195821e9a4f2c0ff13ca207c4c84b2596e2277434889b093cb1ed44c6898901fe1dcc4f281e70f720ec426c87b709ce01743d981390f622c945bb80cd06e6263c4c88b710eea1eac4c5862d08022f5c5ea892f171715945ba4b7783ce263c5b881410206260c2558b751b7e16c4657854b0b8614b4470842d11a6161c242844896e31a5c34589ac964b1a8c30687ad03b62c4c3f087a7158225ba4f2c1e70762136402e87b10a62291421b86a913ca148c57380cd0b9a2c942838b2f882e11ea592c4e7141e3c22522c7b51319279626c853117762a3a4ecc7ad1ca5274e26c85311d551cf63d48e0c832713843d3405d928a01740c98351905203fa02ec77700ba274c39e8de306a11cf639e89d9032627944ec89d300ba064c5228823127a2ddc4d94a4580ba274c52287b50eee31d449c4a4593a6017430686a10eee38343d48e5a93b3274c02e87b30eee276463a893e93a701744e980e3148a262255cc717192129163bb8bb293a7274c39ec05d01c61cf466c89de8e7b291439e49d38e7a064c4e989e59046275a4e9c73d00ba038c3db87b50326279455c88231366209c4e989e895eb08c46bb49e58f6a208c4f24ab98e7a017427387b90f6e064c09c8777104625f44e68b25050e1d7c501856503a51cf602e80e30f6627b439e8cd913c11cf602e87b313b2038c3db87b503260f9c39e89b513a632e239ec7a9165e1cf254ac7e11321278e34e869313591dce3db898680bb261407f805d0ee5267e25a85e480bb2a5402e8699133e262a02eca95186e262407f805d0ee52756211847a8ee72bd40c9405d8f6a263454a813900ba1a643d6861b0f6e1ed455c80cd01be1dcc26c89e313051dce09c87731352151402284ab1642113c21a84011172141c45689d49573260c4e9ccc113a62c8202ec7b700ba261a54ac0ff13222916411819293c7011434e87b70f6a1dcc2558cc11642113c21a8401117222b44e980cd01be14344eac4150aca121c3fa49d3987e2d540ea8aea933f1dd4795495f8b4632ca4a9c6110f4d24d621187170c9d064e0c989808b5b0ec449c4193832616b441081da832726240c985ad0eee24d44cb894701c6254c4accbb31345254e07187e112a633644ce495381c61ddc3bc8375140608c42b28cb312bd24d64a281db032616b449a8193130a038c66c898a926b1f843da877707620ebc4c6893512a61594501898492a71ea430d81e71e1a32cc4008961176e332a49ac7a90fc21edc30686a1126a38344db8931086e16942c98a44926b1ea430d8e0d1e1924b608181448d4b1a945ee44638cea2f74426438f883e141a0c9c193070b076c4c0405d89b21eb420e86a10a6210dc23484631d5201720edc3b31321064e4a283850b5a076c1c787b5133e064c4e9438f83b60e142d687e10f6a28ac4cf89d312a6207c4f141db870a16b40ed838f13a2266c4d58239103e3acc61789d4871f16b41c281db0fc21ecc0c9899d132a0e3c65c440b93421bf4677438f84721ee43d58cd901b6033c4968db30815064e40f81390eea21341c78d69019a036c49a89dd032624ec791862c926b)) (q (ReplayFast.packedGroup 6 0x1e9c40084c90aca27f2647cc8f155d33662498800991f05740aa853708761a540b0815d0fa2323c5538ccd80de003a647cc6b1e5a0e7c043828a98d73cb40e0819898d316dc6744c5b901e204c3ea85b7139930662bb8c1882ab26044c4815500a52ece039898a837b16dc13f87cf156220341df871f072e1e8c3f04155932606f44bc8bb3130a14f421c8155106d2ece1d2827f0f9e19441bb813909ce150421f805b0d522ecc54682c304920cf41a48ac1038a02224bcc3a504fe04a45b98cef13362a9c007824901e6013c4bc82ba98a3077c7244bd791be24042c384710e61102e3a6840a837b26040de8988971316dc6d441bd837a264c29e89850a6e10fc32883770272261c61e8b8897ab16dc5588e450d7e17943ed87dd086611fc6ab4bb3875e25942db8b89899633a428b80b5886622e445f88bb10de2e242f384810ace235c3ed8d3915621b0c1e480b50f0d2e2626581d707d637345588c9519761f6c5b741bd837a2aba5c2c84919060c8c1f84b658aca2c925aec5b71c9617942f384a307de075c1f58ab11c8a204c6cf844519f106f60de838486a31a7c64241bd932625141a887cf03792cd659c819c9657168c07a81a30fc61f945458b8913aa125c21441bd930a2a9c29987ab0b46047c21c8987106e1c3c400879b0f3a1f4c0de8ab11a72262c1f4871f04722d943394b2590022c76387883686a30e141a88b0d8f52299e4a289e31306299c4c549b98bae14b21a8c4e70a8204a41a8815d01da03cc007899b8f9e352a1a8c38513360584273854102520d446e089b915f700343f187e51d1e205a4dcc28506d218542a087cf15f61e9c28f80ff0ce61d8435c435193360584273854102521f3c4dc836b09c20d44065817b08f616940d18075154d26e64cd816113712bee30687a709be35bc40088370b4a1ce24dcc9451372003c545c7e50fc611ec038c5a500e2068a533c239080e18b45228c510c0318043018c6a948b101c5c28b5c93a3075c2f3499b870a139c2a0812913361e7c4a289b99306139c41b869d03c21ce44c58aa70472101c628870f184a31a440047398e721c1c213803316f1266e3e7895b07360e640b1828707c6020c0e08ef082ab0e9413f87cf0d4e19bc3d1839b038a05545ea4961938e3b7c49b495b82a21dca45bc0ed105303cc0074817896e06723d8c1610ee707ec53c469589c204bc0658adb19c9118e1b584e1025e3c9c06543518fc636520dec7390e0e140427e8b791ace322c34a40ff8c2a2c7202ecbd90a4a070c0de8198809b291407f846310521ee4026846300ba3ada026c46301fe1ec4026827f0ee617246bb8129074a14d445b404d88c60d4407f87b7009a1ec4487894d0252172429a852514ce1e943ce8a8b10420f641c244638f7225bc3b980ff009a205c13f846307b20e841ca812912291dd61d7895a88c735dc1a880ff0f6e1ed402687b10ee604a43ba83e1102e0e9413f8b7307361e8c3c887a506d22bbc40c894f137225844cb899b001e26544ce8011009e101c60b8bd501162684255846292c309fc1d280ff07be0f844b049b98cea3ccc5924961875e25664ae80890c72003a4a7c1290a66364c00748198f221e8c13f89591581205e1a889448eeb35dc3b9812906a233bc4a244638892113c21a8e85008d0d461a880ff1052316c07f835107b235dc3db87b1130e04a4741879f1aee1edc1a8846301fe0f641d189870f6204a474187a515de29dc40b898507fe0c741ca825b0eee209c46d8775053608e41b989d11766277a40bc1290a662caa3bac35101fe209c6bb87b707b20e8c4c387b102523a0c3d28aef11b629dc1ff831d072a096c3c887a30eee1dd44c2829b053e089c118837309ea1004326864b0dae198c40e85d3172e25a43ae844712c11dd629988168e7b00c4325446381fe208c1a8c04d08c61dcc1a8853512290d461a889808d4b2bac2244351870a1a946d5877308c635dc29b86a50a6626144c1835113151a963b984631aee14dc29983af0f6603fc39e87b50eee1ea46f089851312374c198894f0d4a15941b984f28d4b1ea41d78331129e0a842b28053130612dc4dc804316ea1aec68f81d71999118e1c2805d070a2064231899d0d2635dc57d89970d4a26542038bd68d4b118c4cd8819133a08e43498d770f6e26643dc8971025203fc3ba8437188637142d886a5134233640668bd70c5613bc2f385e5039a1d545864afb8f6e266455d805288c72bec3b988191aee1ee44b7898908c6262c11c83511305118e09480ff086e310c6e284630b62262c11c8cd917ae033427785e7039a0fbc5864afb870a1dcc6bb8aaf157626124afc3b3139920664af877315f6266c07f8d770f7225c440c89950e7a0e143dc897102521ecc65c87a90d3a1ddc2558c8f100215942798b750bca03340e685b102ca149401b8b34991f1b5c38a8c8f0eb92bee3dc8afb12dd378e05487709bc3207c46d4afb9aee257c3b980ff0e7a0e1409480ff1312206457d8dd3903e263a57dc7a9075e1ddc1988699129e159427980cd06e60a8401b8165130607345ba481982521a8440c495f9aee03fc3dc87b70f62257c4cc8971102e265a4afc95f130a374c6bb481789b22bec3d6860d0252149c56088170f4d2bee3d68afa9ba7076c6d9cabb155d257e07f87b7136e1cf41d983b1075e) (ReplayFast.packedGroup 6 0xd401b8051061a20ec22a8ac1001e08541cf81c90a4e137c11383b3128a264434383af18460a844ae8d75131e0c74123877113161c7c5c7483b82521f445b585250f4a003c7308215073d0c3602881290fa204645ec89e508aa2b040078281073e0c3418c86f7876625144c88687075e308c4ae898f0e1e1dc201ac6511a561f44231812902ca07340f981fb0112089c3e886f71582003c140839f077e0fc44a28aa7023e0ebc1988247006a262a37bc7d1006600ac23684a10bd217ac2d885650a4e137c35ac17d0341117e3288d2b02521f442168b6b1b8a2f6429287a50f1e132426f8087010607cc56d8e6102ca0e7c01b805104b60a2c10a81530d6a1146228845b928a19f44c541538c96191c2008419160e13c403c8f3c802304643288d2b0fa2118c0948011006e014422f845b16d6371429287a50f1e137c0078e61073e096c10a867502a6114435acdab1289114614e894482a719345838aa6802304643288d2b0fa2118c094816503e607ec5ec842d01120044560800f05020e7c53d83110cea2a9c1c283af1846263c38786ab05de262c113803582a6103c52c40118fa22f64228842d0cea194400889690c361ad43a686f7006a01bc60e83af02a51bde3a6861b0022089c12982d702a717fc1d98a090cb22964396840d0dee23cc477890710761f740a949698fa22f64228842d1c6e00d40378969075e259a4b4c6750d5625a4611c7270fa2196432f877b04b6187c40683bf0b62308c1cf4e379316093c5534969875e25a2695c1290fa210ec5b58bd90a4a1e94043808303e639840b2839f1a56018208cc119132538ce12182bb1c530cf41a480889c2b27ac706ce3d12d938162b28bee9c03104c2784d678b6e359a4b0c961137537860278a41067a09240dfc27b0575046608c898880d3108403481bf068a38ca678c83d110609ba61dc5170efa1e044088f390cb9046608c898087c7290400780ed07c5290602780f307c72d940b181f3011105563968d3882330e141f181550232040c0948a41187a26344c18e15130d04661f18119148314f44c2411982aa263408c8aae924f204c39383af0762200449d870f124d04660aa83e302320e9452085410f5603d42d18b6518760dac529817719e130ee1d280f516ca30ec0b181f319e32a7c4c18987077e10bc7224c3b874a00dc027800f150e1e5c28684011306261c4208bdd885e112a5b2c05503f6058a520c53313091a560f98bdc87c70e1434a83e30a6e040c61d895b99d2261a1dac21b0b6e179c1da856502c10f8e1f181190d2a016c29b83a5130e30f426583af12ba05842b284f30bce03346fd43e38d2a14dc08c895b14820da41b5811900b60e941f1882902c50f8e08c805b0a6e0e940aa81fb03e62a7c1f1898d077e30f45b24a9f953e0e521f1c38b07c60c341614b658d623804409495b8a6e016c1d2839b04ee256c520c21b0b6e2904495495b92b622dc0b1469582aa046455784e70a8204a41d2869501da03cc67887d1073609dc007469589ce150421d81290fa20e9434a87a506d60da4296800f154e2b6c027806f02c606840f98b648d2b04a43e883a50736256c34a827702c6013c0074d95885e2e226b3c5751acd35de04b89109acf2fe46a5c3eb0bcd33e671182a0823304641c24ccd9b3e1e1a08cc119130132ee69c86550f0d2d962c985d6829b1ea44008707106d04664c48aaf1326251408c8129020632ec08c8151029a04a40aa83770f56168c5b2819d0fca2ce265dc987187a323e6748984823304644c441c1811e243208cc99302aa0ddc0e081190f221e7c4a28aaf16cb04e45b285a3164a2a9a5b2c541075e10fc65d895d130e26145b2881682330464557493992722cae217892e8f630ec44984323899616dc5768ab110261f6c3ee872f191e057210dc3b11265046608c8aa70b461eac07a853d17ee05843d881a300de01840b18b2b164905761f8848113fa0c8c217883e823307044a28541087e05541bb8139075e257465d83bf079230f44c3898519d2205c2b281610f620e7c1cc815d0232068c5fb819d0502085410e821f00ea02240bc8d7508f60bbc3f1821a82c31e243c98b248233159409c815d02c2068c0ce806f00ea003c057817b08f6046435d8ef29977261c2db8ab1102626344c2877d0fb61f74393872f19d227f4647c1d703d231f66cf8667197621b46e649fd87e212042f4832f18f9250619886991b61205e1e485b716fa33a42f38dcd03d221ac64142eb8e0e1aac32341c182aa1f4429985370876070417587910f3e1e941b4852d154e2abc40b83950516021c2eb85931649205e0e485d70b2626146598a6685d70bac55747ff8762249218ac3af12810bae3e881c1073605541cc83150516087c10a8e750a6e10ec55383e3039214b43c7879d15f507060aa853708761f440ae816103821e941b583690a5a2a9c5578adb199a06620e0caaf191e05840ae81550a6e10ec29987d1154e0bac0e0878d0f1e1ea429685b115b6067440b85650ffe0b3c36a871f101a1df44fe41c18fa20bac0e0839f042a087410f8afa85d71e743f182ea95f71e9c26f8d7510020bbc25b821b906e1d9436a41c18d2a1f441c48c6b15f6086c67c83e30392070429688170f422ec267cc311061a217c17787a10d9a0bae2968adb102d086e123821b05d6))) (q (q (ReplayFast.packedGroup 6 0x1e1c403865a88ab3c542f3441f8b6e250c4a583c515521dfc1bf8b890cae204a191c5b715623914569877d143614641918974868b04e41a2853712ee25341dac687078a086a1a2c97312920f14515821b84ce286c76689fb06ce2b4c39785bb023621a44368d430cce0cbc66b41bd9c7600cc28541b98cf627820abc85100910046008899282ab196c3bd8c9c82333b9428c401193120e14008898080d303dc00740518d462dec546401182320044028806904fe1f3c1d289870b6e06f43be8519020633bc543839b0ef228d2034c27f0f9e0e940948b7319de2a1c3bc800e80a32abc03487890022046402889870b6e1eac1d2815500b6055c0818c8e82af1e243c8877302d5055667385b7131a0e9433c881680a30e9402880ed0ded01a620f815500d21f443c98797002204640ab821b087a16b42db83a50cf2115421783b1125e016c1da81030242049428c877d193a24ec3588345143a06e21dac05b074a29746c9816b001e073453e85e7077e1594493421b82aa20a4034415782aa1ec403487d102aa00441d2815700b6086c2db8119076a370c674445980b6210220fc15500d21f4421e80110232107c41d805b08b2210620e86af08d120ee2d683a5105216dc1d8892f12721a1422a48298fa2086a20fc15500d21f4421e8011074a04644b0815700b61abc2348a9b0842003c090816b039a0ed20abc15704350556034879702320c640aa80111052016c1d28119083e16dc4c28aa719d20584081856502d203345be4829931a00441d28679083e16dc40bc455085e260a20fc7d1130d055603481550f2a00444c586af075e0d4654b895c82ab0464034879702aa0c6607a8bc482ab01a43e88793063226f44ed89c9135e16dc0aa819686331f444c389851b2a260a034c069155d06e6551800e80d300441a8805b00d2186c1d28119102e1bdc41480f50b462edc05a89c5037205b42848ad1155a107c20b80890f4a136c007827b12fe11ec7458a7b06220c641138a6f0daa19d436b8ef5176d20a61d2805b102e261c2db898519d2040c543882902d111ae71e896286a300441d2811908760d441d289870b6e26344c1884108d501a6034805288b30ec449b415787621162034c0110232055c034898a8def0e940948051150e20a2034c3a500b6205c3578a9b001e1bdc079843d037201a240bc12101da05a237bc8b700a112f6076800e82af00441d2811908760d440ab89c713b626b42db849b8d0a11ae217845482af00441d28119154e02d441b824b0d5a280424d8157009e109a231c60f0da9116649889391711115676c8c3a871312f42354387973e05aa1a8c1291b5d00460088988816b03d458e845e814b06c428c40118022260202ece23053d00464a28385014a01740088139016a03d455740a580ba1154094805d019a004408c8aaf01e603b4007898d1b820efc4c28aa7039220442d88c430149065e26588c10d7d01764a2805d02a705fc029405d92560e1402e8011023204e41c380b586ee26343e78985131a30f44c38ad91712132c0a9843f0169054e265811f1306299c5ae860d0aca053441b87d306a101761c28119157626145578119025200443e88463154e26340528a8f086e310c02e8e6100de370400740a5954e299c58d87a90e2a2de441b4011931200444c040518fa204a46d780a502d2014421d4011802211541c2801109ce0e22008c011032e26141bb813902a5065e22c81190252065a2e7c9911ace261a008c011130a194408c837702722abc2e78153928a054c4c345cf825234ac052816900a3014456040a58fa204a40b48167014a29e2008c0111301117e3d585a315a22002228c6ab1cf90046008845108b3261422ac0f500a511462288384870f0ebc1c3445180220e2608c83af130a014c1c3c7ab0b4625745688b24861b02642f4421f8f5a39ba008c9810022052c08c819782722abc07980ed001e0da410580cd06ee0ecc4c889450d0e054c4c387d1043e0efc1e483c7073e096c10a821d154e065c4c787271ce60cc43ad8d7d1b4e08dc2588ca6832f1c3c17782f5063a065c14d82390eda356c4c5421f875e25740e488110c3e16c44c785270e1e1e3c264879d1bea20020e4c77f0fa61df41ba84f3047215940afccb3131505562b2814c802326040088377027225140a9cb890b6e33a4265832307920f1c40b83e90ae6159c0a98e2318fa055452641538ace15cc343842f0b6e0a8414f8239046e195c40687db18ce2dbc4378bf11b9a3312008c011130d00d62da8cd080232abc08c801108be04643288d2b10760144560830d00ae057c01a87d108c604a40e486510fa204a401b83b3010e0464695805700a20e7c12d828b1cea087c0a98453070e0e244c585ff0cf219721c4c64f0c962c1c2e78458870f26441ac8c1d08a10d663d4864a82a7194469581290fa22dac5b685250f1e132426f8adb02a6114460e8afb12ae08e44ef41c9810e1f441c383890392149c29287a1001e11541128359059e2f9403a8c6a86b30d6416886d10ded0c3608c86511a5620ec3e88463061920ee01a81190ca234ac3e884630252139c0b281cd03e607ec044883b001e2b04140839f10be1e8430885270b62175c23a842b193611b241dc385128a1a1c1d78c2312ba263c03783410e1e0bda01ac1190ca234ac3e884630252) (ReplayFast.packedGroup 6 0x353c6d140118dee29e4008805315760c5237bca79002214cc18ac9870b6e0f14703831513ee391440981e907de195c182882918be1a5c6d84011870a26140088980883f19e45c7437d841a09c2120c3f1048217aa19cc5bb13a1090617d841e802329e47038011130e0f142db83150ffe27dc5c4881303d210bc18289611051004653c83570206381c1e2824100220a3c09c85110dee1e243c787a902ba149c1d787db0fba16c440983050ee60df44098c67107e22544fe872707e20c3419c483f8ae6204c633883f13fa257a37bc51114f20f14120801102722a9c37b877306fa15940b08b250f3a1f4c0ae437d878a381c1ab892f1a42046c1be886d04d2199c41dc1e907e202642f5477381d21dcc506483581d235723ffc3c50b6e20ec5c4881315a6195c1bf4241930a09044c0477581ae34a21beca05108a20f4436811b00fe01ec6908e1d0fb6319a120c0110482150421f8a79078a0d7c4ec813906fa1ffc50687730ee91ffe1e2843f06be03a43bac987062a20ec4fb81e915310df637b85b706f9090629b851114f2276400881390dee1dd43b989831c0e0d5c16b828f0272090406b84cf1b7a13d23b9c23f131509061068773000e1a4444082408eeb381c1ab85370a220d7c1ba80e901ae260c16b828f0272047c3b9c3c50ee601fc03d85bb03ae34845548dbf07e21f6c19c889518cd1dce08d886910da21ac41e88bd04d209ac21a884915ba2efa37bce0706ae0f1416b871504961bdc1068373095215944978d2109ee046c00e877310d11bde7038357078a0d7c147837501d2035c25485651a420df408d85b510d221b45f982690cce07a41f8841f0bd512a66ad86ad106d102e1d78980876b0f14449401180222622034c0ef00d10d16344842f1a350c662db8bee82bb3014584401180a600440ae8345106a1eac18c879d09b6168c3d58801081620da18ac5b7078a2aa43bf877d0fb61f741bf89f70a2e204c2f483050cae02d65f38731107e24042548a20802300444d780b5127204e475b83c5076a0ecc4e685b715522c243be87db0fba045c4a08e070a2e297462d40b582ba0d1437b8315016a1ffa37bcaaf068a05744d78775075e21045db80b50802259c4b28c1d0d2616dc37b477580220ec449480b50ee9210602980f50b46277a1dac3c510820ed24d7c38502ba0d146d941558e4e05524b0c81310221cac65e8d9e92bf32641f849378996133c08d492f81ae2fb2449c61f0efe286a425c2670d0e197c5128817885a366a3d8c26710951ce611c8bab01ae03a4300c4ef0ada18b20aec15d1301173e17d82ff08d335341bf441f813202046da8893067105761d8815d1255086e3cc821a86fb0f144088ad310261f4c3be87db0fba0dfc0a683050aca17942f384f108fe27f45e8432394d600cc23442eb8476205a10dc35d0f4a302c1c041e1853e065e66b804882bb29e41e28011043605744a5894d0b6e107c41d8aa90fb61f74541819710260c142b98c67107e27f46df415d843629e4008813903c205742e741e1878a26dc2db89f71c8a2ac4191894114dd057653c821b02720df40f089e305d60f146228a830c02098c4e385b713ee25044e2815c86fb0f140088139087e258449783b5139107863d483c5188a2a0c131837d124e1e4c0f0883686fb28ac4e489af0b6e2ac44a08b5d10261f6c3ee8573107d086e1c2894514f214441e2834502720ed410d898d0f9a10dc1be810318862a3c2d887a115a6204c55a837e86fb1f341be838104b61dfc569880f0b621c7c5e0421b930a29e410d8a6685d70f144d68a8304722eac3d880d701d20cbc1f78e110b76257a10dc1390a220ed43d4801104360bac4c6421b8a220ed410d87a9078a24dc4d7421b8f5214441e2869d126e086a0f0c1e10e710bae21b87cd0d42183463688ef05d529e6008896e82bb16dc1e28cc915521df43ed87dd0a2e05744094a6f95a6204c3ed87dd14ba0dfa51ac0e7174a13cc2678e8893fb075c767495f878a332455487db0fba27f21a2c053131226041a28533002228d44af8939928625344ab85b71271257e75b895f078a16dc554877d0fb61f744208e0713ee145c409894114bb098c41481e902b9257e299895e946b251400883450a6614f407a896f0b461eac4c389df0b6e28d43e98aa8946b0ebc5928801183a259c36b8aa913c62cca4efc7ab029a322c3ce87e513aa14324edc02d08510d164c48945068a26024dec5e71aee17921a2c345002215ba49cc7d515510d164c08011068a194449c843f0a6e26f44ba89b70b6e2aa44a087db0fba2a0c4fb89fd04c627160f48828937b14dc4b049699dfe10ca4b0c43f0ca220ec4c34939930a24e458683848c0308e42038bab148a18043164939870a00444b78a67068a150449bc7cd124f1834541825b106e1a7c39c866b03c21c7c75d4345802204e4493843f0a6e0d144978323137924be191883a868b0d144e44927945600444b785410a2204e410dc21b1319243620686bf11e7122431848ef8cde19a410a8d3690bf025c486484184ce1a1c7408ecd1b923182186c095061920ee5c48ab108661f6c3ee8bd5117215cc46b48299552204c3ed8bf4902f103c31647b18d260fc414d82a103ae07a4131884910a61de602480131a291dce41e8d43099e0e0405884f28def18b43bd8aa88b5b)) (q (ReplayFast.packedGroup 6 0xe941d8874d03b61fb44cf85db02960f9c0298aa70b3a201433d8335064e057c4c68979130e2a0c2df85bd172623641b98ca113161616351880882bf1fb430f85850fa6057a402c6750cfe1a2c4c68809131519ee3a6814b07e2076c4cf83e700a6167448a821d074a0ec42ed867b131a25e44c38a830b7e16f4402807d0e5607b43ad8759101e21e424181c8900b201443b4a8384fe1f3c409871f0fc233a43d18df8900b06ac402885f0eb521de13f87cf074a203c652871f10be1d7436b8a8310021e343c88876950709fc3e783a50f361e7c43bcb270fc119ee393861f0eb61d6440987db0fba120c04b81ab10ed08761d88915133e1d340a581db07ce014c553894503fe167434c81571316322c5418cb308f61e7c10e80750346067c0768e8e8b0b1c9c2ff861f1052204c3ed87dd0b0a0dcc315867b0dca345a3bbc4cb0eed212e3e1884a966b03a45f94b0d8f9e2c324d5c7cf135519f63e1867c95cf1f2c573471b8d521c6a541c7a91505276e3d689da8eef1ddc68148178f76205a0aec04d02b929be3ea8a6e93c70e944f143458f820d1258ec7ab1e5d2c361d08cb496130a3c74d41558f760552414c7bb1051253e26c894e93571a8c4d547b18f82365a0acc28f02b119f633e87b095f71ef45c44af98f9e330238dc5370e352bbe0268bc882570dac0954add8a7a363256dc5311a9113e63d684f894331a7c50c4abb8d463cea20dc69f08352a0e2c98ea294cf081473c49db8c222d024e8c04d161125863e889608fff1ea43ff40ff8f9e03fa4adc4e71e21220621f8eae861f125c4ed42eb861e3b6a0abc33107e2267c2ed82391be22f3c56e82eb06ea20d406b8a67194a1dec3ee862d1942101c0ab42eb8efe1e0c1b18ca505d6299a404c60d152d0d6e02a82ba82970f144b783b1077e076c0a58915074a0d6c33f868b131a2a0c4c5435b922a24ac4cf81ff0b3a0f241e383e9154e0d6c1d283bf135e2d6c4c689870e4e1d6c40489d1094232744c185b10a7e17ea0a5c3b103b6267c48a892b0b3a07fc1d7895d02960d6e1b4836b1dce003a0a5c9450d320cc41df821d1966262c5e78df104b6052c021809313061d6c3ae872710161b5c4c688010f9e1e3c1cf8aef0206256a0a5c3311be2096c11c83c9078e0f141df8c83172622146508abb0a921b5c400878911020e7c0a58b34843b0f9c3cd87930fc61f9423d8075033e068c59c80ed01e60e7c0be800f0106085410e835a8ff31ea43fc4abb99023b8a55cc699053d2ad63ac875b090612ca554c131011129ae5378811195e29aa54dc0e307d6050254ccd43070129762008a5c951b204c414877f0fba0e0428a85c090131c9c1df877b1012196c7808118950720644d74a79995e32b452641e383c63c12537c7db0fba1612535c80f197e2042533c1c103da0974421887a8b0b1df42c24a5d8aca1afa346cc87028903863e88b2681a3101c34680d30c520344070856c902f20a440b83809407012447a84b293fb011414f412b825605dc06549e399de29ec0b549df80aa05b24e8c42f0e4e1a0463b875b0eb2196424184af0c0a29324e4c49b0d0a10bc405865e938b08d472849af8f9e2e024cfc80307ce139c48e4967803a13da016c02d084d218e070886292c31384097852692bf011434e82a0924f0c4c50a47f98b4a249a2c2c585175d074e3fc81d29283038c64a8ea11dc123465108c4711a2267a49cc3030cb524a62bb8ba4924f1c4c400491d823a2602480c4f70bd6051c0498ccf088e12d402588f590ae2342479ce230289224e48384d70f0d218e01c814690ab202c3ab483b881a13da39cc573094e17aa2f7cc95141512a63078646875316941abc7191001047608e8384867300540718239007e01141158ca68483012c08288f482c31e141b083631e0e053641e8851009504764c4814d023a26142b280110ae6159c48a8945154e079c28780e3006e09044c5816106ee0f147038a0d07520fc412d8d988483092c38a84a882c3079c0718b630a1e058441a8375045e0ce41e485ef169609043118e2310121e1a19cc0e306ea08bc41a81e716c6143c56e82410efa38242f742419e0e2d2c025862310a21e1c0e4c7db11ad05863c2836106c63c1c5a5840f107a2144434804b00f632ac711411d829a0ebc0088893023a0f14703816103ce24520b0c339048104760088339029a24544c281e70a1e2d8c0718ea10b362df42f58015012613dc08e844710da2154025414d876224ac0088161039225bc1e28e0706ae3114131825f029a1e2c3c987e50fc62614553898d08f61ce455c8926829b097c1318565075e053439c89191e1a35ec5d5832f01be2be239cc5730ace20ec34987389077247475e81e70a1e00e461641c9867224542b7898503ce3a8441d859b1d122e120b0c37710c61594008828f075a24544c2811f154e079c071850f02c207246b48c3f0072260c479898b04720dd41ae8907110238245c248f38f5205347518c8b0f3611ec2d7883691cf1f742da8810912b1214479486380220ce448a88631309224e3ee85b51a962042440c3bf07d23372431c59b16c6280c11b822b0bdd210607b8a68907f010c70840118022264a414c7271b6d09e61218279057d004600889888fff183c47347738f56136c6c840118022260237bca0510c500460088384862b) (q (ReplayFast.packedGroup 6 0x1bc37d4bf3991610945f6c25908f52f9607a81a2978b12b42f247b7960e33fa378c1e5007e17ac04c82a0868b1a743db8267085e0d143788bfb0cbe16e43c186070c0a37241c18307022a2f12160c05b0d520b025a6c60d16992f66022850e970f15745c34bd58d4e2e744d74bc9864a0ccc3334bc789c2048c2944bc59d4e29345c984a3107a00f42264bc1804634c25dfc38306fe06c408d4bbb8f122f1a5dbc149017635425d0c38f0d5e2c4c5ac4a61847a2982129c253042a1f821bec4111166221a149c29306f904663de8118971f1ca4132865e9713010c5c2c333053d147e28f8438970301047094b6d81b639b24fec68913f92d8e199832514992d763eb86df0fe9233e5f888ce968f16dc28e486190c2119a420c72110812d063458eac89cb003430a843709c92c9e23a84790e392c7e26589690b7a2dbc50588bb022a10cc28d4969899633a428b811512d12a5e28c8517022e317a364c32b0d912a0e406881305fa367a53cc2771c6529163f2817c9043101c3488b5f01ae03a41ae8a448ec709f45dd474594b2262a384c21504320e5a37ec1b313a10e2635583888de31edc21786850cb91b4e0d48f3e8c03043c4e644a989b611ea22ac70309510f4e12587fe869302141a48ddc8483275438441e3974236fa0b0c10313a105363cb850c81cb1bc411e8e62809703940258992820b08fc3b1404b87ce014c0ed83d303b61154410804a81a31744710404b82c2332455382d701ca047c4c480e302820fc40f1850f064e012c3d481051315012e0b0811f07e20c9c39c80e3192a143c0f1814119920b5c0728b53029a12dc4008cb30dae262c0688c4b00960054117824088ab374c0ed43d383ce2a6a163c96f130e0aac5cc414d81ca2d4c35d870514f21152082c04b020a06cc6df85e90eaa034c6258017045e0532025cc9510b62e4c163884f19422ee400a804a86bb15cc2b38600867308dc50642b19b8e18aa155c35f12dd0a966b78ceb0dfa27720b0c16101ca264a0b0c3eb02c109fe33f865a82c3038c13f804d09962a0c07281db16a60fa4287814116fa29540878565002e2a9c08f8cb3103e262c4c7882113120f4c03e8307198e0584046875884ff0fac4c380e503b62d4c071804d077e0f9c09c87c9164e0fa419c8a6b0282040c40f8aa712de047c4c7888d096212ac58f8983060e0c0c3ac86d704fe1e8c1ae879106d20dac1ba808d001e089c4c584210c9909fe1cc839f075a0a94158827f05560bbc4c68b3b1b4e1b4c54b898a86732c9c1f483bf01ca076c5a987c901c60f041e18a0d0a1e325419c8015103e047c4c7888d0e8a12c45134b2783b62a6e41089888e8b36fc0208744951b03742bb8b7c942f12c42f5488d8eb617a438f8a1687a70fac58f83d309622b9445385eb0db2319a429cb4710011d1656285c286271b4418987448d931a3c11a829a858f0204446866711ca21244298147192a1b242e182c71b7e000c02546c98cce239464a81470b8617a46df8a27002e13d43be87810d9120ee2b9883a950706d40524a6b835231ea4cfc7b71b510b261648edc925b00dc49640e58f66267c08e80e503b500b624b802c92f3361432348d9930a076c46c882b11d124761b980d291d304744c748d98f66200c1f38011133e246243bc5b71b15218e597850490bf120471385e883db1e743f187e503d91c2638486449083181432c483f8d021a0c4a44817809a2472402c25b1bd919c633885088df703e40d1467b861e141a338cf210afb03c400743c989a214621e3c60f0df50e3e20e86af151221046a040f781ee0e3a1dac60d0d3e2de432280ff043b00cc00741ed93aa14120e0c03d107d064602d804f1c75057e013816c829727340948920823b052c08e80e30762057a08ec1db0fda052c40184e707ce0efc1e483c70ade0134071811d07622a6c2ed8aa707d20fac08f81030a1e29bc0c8898d043a25142c281c113160d7441a81ec843b0f241e383eb0296143c0718ce30672218c6ce8b8483db02343ae8e931c5507063e7827f073d06463938c9d0eb6024c46c415f82961ecc0f1899f0bb6076c3f68a6a82971ecc0a54157931a262c2be89828297076c43b88e9029620144ae414b8e9a076c0a5899f0bb60ec4557891511d2057c2ce8aa7032232cc0ab807d00fe0c9c6d2872b03da262c407875910f2324c33d4157933e1d340a5891502be076c2ed815706be274440b8aaf11d22a9c2ce81911966381c12d898d1316070419a821d0366045c4088813130e1dec38f87510ce237dc31441c1933e1d340a5891502be076c2ed83b106be274440b898d11d20644703825b155e16741f883b508d2217c0e086d70eb6200438f878d0f121f843398671085a11344c148178e4e20a440985150b62261c29a88168323381c12d89d102061f4c30f8811101e16c438f898d0f361e743c981910fc123a60ab894490ef0b5c5534809841a283210ec0811442199c44388e910da087449b8271000a0834108811b121a333233dc7dd19e90ed6234885f0eb9055e1d8899f0bb61d340a581db07ce0cc40af83b50d3206bc1f8846910be07043ae82a10dae089c029859d02ae26344c587a91a0e2b1c4c18401089d057e0af896e88d3069c652877f070106be395826308d106b60d781ad15a60e0210ec727151a187a0afc915043a) (ReplayFast.packedGroup 6 0x1ef45a343ad8d620eb24c4c3a713bd218e29b8bc6906f081467d4833874632623b7c5390edd17b635685ec81ef14f407b4011905a00422edc5db106515062ed85408a8f176c2a345438bb6150a104c5db041116a62ed85a88b4f176c2d345458bb61512418c5db106d130e2ed84c2898f176c26344c18bb613022ebc5db0bad17562ed85d48bb3176c2ec45fb8bf626220fbc1f7131117162e289888b17162c4c445898b122622103c207131114be29789888bf317e44c445358a6a262229fc53f131117d62fa89888be317c44c444b98972262225fc4bf131117de2fb8988897712ec4c445cb8b9626222e4c5c9131116562ca89888b3316644c441ff83fe26222cec59d131120be41889888a7714ec4c445978b2e2622415c82b1311080e10189888a7314e44c44011903e20ac0084825905e262240bc7a90e2632423b7c79d0fc61f94431476d8f9a10dc33747658f5a092c5a6457d8d3a34321d6c35517d50d2e4128988868329442bc8dfe8157291404480ab033d00460088980832b29ac704401180a60b844c88993075e2e0c40b85a30f562624026801117b6079c4ae8b25106e1e6c3cf87930fc61f943fb847b00ea15f418e834b0eda0d043b2876f07e20eb4334849f077e15bc0ca841708712e0e40b85a30f56013400883af12ba2c9441b879b0fc61f943fb847b00ea15f41a5876d0ede2514120849f1316100411c87448afb01d42d18b8305e6285410b8085010e082437d857d03452f6e026801112291bd662d86f4962f203c40683cb17b5110e2218a58834f051c0a181a71d1929a620e853d14d1110e58b844318a934064528d00968b30c413d8b45150127fe69b89fe9aef1f3421b813298d70024079806f18d535d63588d789ae30dac76a4d6d8d562a22467c47f0822233c25949df840a277a185c30b1e6928de3548a3688b31aa402d8b0c871f10743d6838f08b20914126843d001e1364077850a9a8318440074beb874e2faa27cc7ad083a350427c850c9ad318343d34bc7886e2f1a6b3c70716f1357619383c107e1356e3538e1a9aa314c454748638f56283c4314a63847a298a6a7c7ab10012e8629e8ba09a9b30c40b54d4b8c2a1f3c1b487a69a93033412c4c7982b61f3c5ce89ff073600dc63c4d379ae22f52699c32b1d910b7616e82d90eb134c61d38d2b87ea29cc694c12507292636393867f085e37644c64d1b874a26ba68bc7910f1a1f1c0ad83a507360e5c094881b0fc10b061d2815b0581341e5858a409a071dd4074856c9647099c1af804d070631140d88b231d8a0bf40488ed099f70d4c6084cf58f9e0e7a677c4d90f9a1e9a011cac102520e8c0114ceb971a386a673c5bb194a179a671c5310a45301606d8cfa96d70cac3ac49b98fa22dac09485351371263621786850e4e1ec40818f37105119463288c048627194418947638ec62632129c25313192d365a6898c85830b044c64bd597aa2632272c4e513192c3e587898c93c7278c4c643b5876a263266ece4f131926be4d7898c99a335b44c645858b0a263213cc27913190146028898c91df23bc4c64adb95b626324cdc99b13192be657c898c947f28fc4c64819903226325cecb9d1319286650c898c999f33bc4c64a7794ee263255dcabb131903fe07f898c8e371c6c4c64b0d961a26324d5c9ab13191f863f0898c9477194451d441b88362632666ce531319016602c898c946f28dc4c6445788ae26320c1c18313191fbe3f7898c8dff1bfc4c64cc79b8226320e7c1cf131906360c6898c96f32de44c64c85990a2632614cc2913193316699898c992332444c64cc19a0e2632465c8cb131928ae3288a2a956f2adc4c646498c922632581cb0313192316462898c96632cc44c64a8f951e2632143c287131909f613e898c8ccb19944c64285850a263221bc4371319198e331898c8e831d044c6473b8e76263239ac7351319185630a898c8cc319844c647c78f8e26323e6c7cd13191a9e353898c8d471a8c4c646a98d5226323e7c7cf13191a86350898c91871944461428b8ca20a2a146c651051919ce339898c8cd719ac4c6466f8cde2632334c66913191d0e328874293df19444f747378e6e26323a4c6510e91186632886188c27184c4c6460d8c1a263221ec65108791d2e328874a8d671944359443b8ca210ea4ffc9ff13191a7e34f898c8d6f194435b44918922131265fc29b01220a722f9c0450be505363c4814c91e707944794cb5941200743144caf81be3572655c769021e2da2644c10b19110b1e1638914817b02f45c34c9b8dce32025bfcb7f0a31326602d8129182a2a046184b9f87460ffc18e8b97024a058c5cf8394991f023c2264c87849e1932641c4b106661d72640c23d18952f862ba86e317c215d437187fc98c321246308a4c98fb12ac66a83190b6e15ec2f48c5103a2379c541875a96ef092c5bb41519862054454044598a7a116263dc05b074e0b12636cb5f16de103c6ce4c61820a325a62dc10516dd310e1388a84987b379c5418758982b14dc60a4c3b864a35f2616c04f1c61308e26c85330a11224e026889294671eac5194c1d8d562b2a3ecc7d90ad21fd259fc32b167d06be1e581ae981728f42924b958aee2e520e9c7ed03a516062c08b7c980b19d45448a2a86b70e941b4827706b62b9a5fac3a502420dac5b28ae68df7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c08a877d0fba1f6c38f837f0a2e096c182842d0cae386c05a86750bca202442d8081152e367c4278887090a113c0e08047000609c2404c5b70f722ac43ee88130fb627d408b8ad306fe0c143be85170cae02d42f285e904b61c7c2168e1b0cea04547588a8b1c46077c2278485108e2dbc46e858709de102440488429567025c2f24a8b80f616dc558881314221df43ee87db0a2e02d421985e5117222ec46b88fb09121d743984a8989562fbc6f38485089d01762db8a1100b9284e61883fe942316dc18649f1865e34ea038c14100e2050a4d5c23701be283211dc23b1841249e01f8b8492130d7c7628c410705233e008883085b71d6c16d8756918f1abc54448b38fa2307c6098e54915b1a9c0ad818c825704840768b6502560222370c25b0cd501464d5812100a1162e3428d828aa71f442c5855309be279c29681290a8d126e2db849a8cd310b433942359a8a0cac11a868b0dce0c443ae87590542347c37086310956129c00b8733082222cc47f4447865608d434586e7062206bc3ae82a1142618c425584a70962005c3bd8411115a3872188c68b0dce08d419582a10c621d746008017088e233a0ddc4390cd1027e17b82ef013e06ec18848bd924e0bca408c6e30fea1dec5de479b918e161a194c267008a17cc4fe822904660c7c1948bac898702142614311862202223bbc6ed11ad1c262ae85d68b5f136c2c489088a3722f4472447d8fce27c2184cc8b0ff211ea154c09d057509463e684d9162d07b6792863083a710440d3cbf116dd05be2008d48817710bc2558dcb0a36147401d84d30b722842055c71f0cd101c604781f080db02ac3f287e308f60aa405d830900da089c3c9879f03a60734038816f02063c64559416f82822452038cc53130901b6412847d16a601b43dd82a9051e02ec18482270fca1f8c3e9879b0f5207b4155868706ea03340d385a503fa1c240d1807102de01d44c28ca904a22a2c06b80e9176a082c21f87870eee16ba384c5a503fa06720f6c06d05520a3c18487930f3e0e8c0f68103025204844128b5300da0aa414789870b6e2d4c3dd8be506121f4c3c9879b0f52204464e83bf0e1208743228bdb0022301a0f6c3a307363a0c1ea8b5080db2f943d48aab19222d6415480bb0612089c5a9879f130a209423e83e70fda260c0368375174a32541b0836303da00442bb8409131e241c50588990e460ef41958d7c80db038c0d389150b4a30a40368b4e96b31f943f1847b17ca1ea464882a901760c245a9898515172094155847d051e089c1ba80cd01c6035c07481a7122a16940fe8b4f00222a2c0ce8075131e09440b7895d041632a41958a0b0e4635f44c14b51842a0a2a2d7c47b0b5e263a154c2a9155513d6004800d04a1125e668815b16e610e2154c945017626145f2882516a60c2405d879b0552038c27a866d092e124c5a7c0cd034e2d4448a44f5849619d435186af0d5a25744c18b1b131d0aa65f2830916a61f4c3c9879f0f361ea45a78785055613d41d084010c8a1a8c35682a9131e156c1cb4b4f969e0c224ecc6971291205660f8e828e2712ac224844f00862baa184c0ab16a61f8c3c9879b0f5220b45558713102a19343238401083220941848675130625744c784ab13b22c6e25587271bbe0b6c3ad49d98cea1a8c4a283219a660cac12d8b30861319d43c9879b05ee0bd418e834716761adc4c1898f056f12ac59841ed8f0a13d44c241a7930a039c49540fb8706281c48a40ab81f62602029c7e300a60bdc17a8011191a0c2416a800d015503ee05d8b53002223a44c240bb8fca1f8c3cd87a913aa03ec05d81ed0f522aac2cf87e30fca27543ce850d13022a9c02980f1163502ee3f187e513aa1e6c5d187e30fca27543cd87a9017603ee676864c81771ea43f187e513aa1e6c5bb824d048a0aa415b80bb141e0c8205dc7e3141e1f8c3f289d50f3a1ea4286822713b203343c9879f034e05fc07d80bb07362aca2adc3bf0c3d0c863f187e513aa1e743d48a570a1907b60d387e30fca27545e3855b17d62e3a0d3c7e30fca27543cd87a918aa24ac3d487e30fca27543ce8a0f0a1a03c407a8b59178e156c21f845d019a07b441285450a22089c506837506c624544a28b1b008a30bc61f895d0642069a5acc92b0f521f8c3f289d50f3a283c286879b16b231566b7864c96b303c407c8b58971f1f8c3f289d5178e139c5c7869f0ab620944c787e30fca27545e38675122a2d4c3f187a9009a283c0f6853318fa261a5f5c8251b1225122adc9830d421aac273855a97cb1f946b74bdb97b620b435b4bdb8d56156a5c7c7e30fca27545c78bc78fca1f8c3cd8ba399da19b25c7c7e3141e2d4c3e987a9104a20b435b898503da387c29e891b1c6a247a2adcb530fca1f8c3e98b8f0ab611ea5c7c825130a387c4c78e35130d156e2cf89848ab315642ad455f8abe15843d34b898ac205f25c1c72906421d6a5a3c5c311c6238445d88d70862210218ac4d906292b2e350860d15952c5e21b8ce292d31efc58b47c58f8a25a24e4c7bb13912d163538c7889371eec24d498d8f76263254bc7c5152d2c961f38ba28d130f9c77c4469835211a22f9c6890be506be3df81ae848311d412041ad8f7e06b2528c3a7168927fe1d389fe871f14f41c74a4583fa2f924efc683171d1a6e34d8b888f7b) (ReplayFast.packedGroup 6 0x27fc22c820703fa05240a8850b131e013427c8a7f127d13e627c8931134e31f44db44f998d224cc4d48b61138d04de283848b1cca10a404180a90f5a05b40b28a2d18460e8c09b44d38c261b2c67787e089a3165c12c84290bf21bea25ac6af09f10cee243848308910a6623d85a510a508a602584e711b22d4a109c615171a1db20f0c0690a1507063d588d8827f227c5e840b59d12212200fc1c107760a4c00f80b501d707f449540b5816a0f144c0401f803e0e1405a8293003e0efc401822907921d3425a89450f7228342db837903820a4c09c805d09ce39041dd80b5078a0f341e583b9027e229442d821310ce223c34e80eb0676004c150413f827e1ee42db81c11c821c7c05a8e231422019414c867503c112d640180b5077e007c14982290792089c0e0805d077225744a2813f0472262c3d6870b16f10f2640185da86f3134c08a8518845308cc2ed41c1803e264202ec29306be1ee400f80b507960f341e285b70382268c4e08c1919d224f41bd81fd06f2040426582290b6e267c1df88030ae6159c0e48a4d079227a411989570d3a01721e4c74d0bb508a63ed8d051a71072611484331a72072445c43798526007c05a83c50382268c4e08c19127a07f41df8877027e27a44ab8233874e08ca114c8070f0e19542d641c1845207044c2422987761ee42db8e41045215d44c242938f7202d41e583cd0b6e0a4c72083bb0e3e0de425a8919021e23cc2bd8aef0a32147404083c90452096c3c084d1085a195c44388ff051e15e470d82711bce08344a844b58526007c2db84b5088207021bcc6531229084e1e583cd078a16dc1bc891117f6120410946538d861ee42db82931c821c7c1dd80b50a22043c2bd8aef0a32147421f8229085e096c264842d0a8a159432946c385261ee42db8e41016a03345068915021e1b0c1068aee8d8716dc28c84d311e615ec0a188a5007620f2149c7b9003e02d41e583cd0b6e1444490810f0ed22db44798aef0a3214744e0808104b613243be842d110e23fc69c871f0af6195c21f85450d86194c0668a0d0526050a361c5651e120c6435d87308ca7142455687890ce516b63618d57086515ee2db810f11e614741bcc5b706f20f2c1e68c5f0caa194c32b85ac8883267c35f84410bc912d63b4857512410f263dc85b7016a0de400f83cd1382252c48c82290d3a01140878143028a23cc28c83830bc6134c227801b1c2108ce1aa83fe845302d41e583cd078a16dc3dc8aff0bce06242f286bd1222128c08783c91499084e2db885b1442379c52688cd117e1cb425a84330bd21ef4087891083831f5405a83cb079a16dc3dc84cb0aea0de457d8cbb133e062462f413f816a16dc3dc8a8a803f02d41e2801f101104060c484cb09e2230454b401f8f72047c09f89f5016a0f2c1e683c5077e16dc401874d020228440c484b10aca17a43ae81df1062007c0e08914803f007c4a241c18dae24ac77e895d0dce262c0368cb083132acc2f3401f827e27d43f680b507960f341e285b70f72007c34c869d0382229442d808118be2a5c46988cd11fe06220e0c01f0f7227d405a83c50b6e284471182131a721df428c837b03820a62109c01f0b6e388c50887b9016a27d433a871f03c20a641e281c083c3096c1bd8d871c35070611382310d321a4c33a8ccb038218343d4864683831a4c426882d1339062e3068646803f1ee409f89f50fda02d41e583cd078a16dc00f810100ba0ccc258837b0eb617943ae8ce90a321af424484d1108e23740e041018b6e062c62f8a9717f604043918de717ce12042f2857b1221062e2db8c7d122236fa00fc01f0b6e1ee409f89f50fda02d41e5818b00ba388c1bd825f19d2146428e877d09a634e40f088b911f210cc3988c51178a391c2378bd7003a28120f0c237107907062f285e903be161a0c5c5b706f20f2c1e683c5114a216c44781c103c2146428b811506f6062c66b829f107a111410785e50bd21e1c488857b1b3d078642484d31d1107061e683cb10b6223c42788a5078a16dc62f8a970f7a134c1bd81e103170a5c19d8233045220f200fc7b90b6e02d41bc813f13ea1fb41e583cd078a0194452885b0102234c46688ff003e0e0c14e829b022a062c62f8a97031336a45fd877d1a721cc42378955096a06220c5c5b7010223fc01e883d0316145c3be87811a72084c3638730831716dc28984450bca17a44888cd50af6367c46b8d051505007e05a83cb079a16dc3dc8065010223fc09f89f50fda0dec67485190a3a1df426984d11a72317c398846f003d01962db8a1119f1007e05a83cb079a0f142db81c105422844452885b1c22234c447833b12aa01940c5801f088206262f281890bd1255648885870bcd04fe05a83cd0b6e1ee408783790a3223cc1c184d3027e26ac708413f8b6e043c3dc851d085a02d41bc838304b627d428c877d1a721c7c70d867507960f34479808111fe221c62f84d10f0209c410689511b7e2a2409f8a0c92a319d439886bd0c5625544a886a713b92556351869f12a92a2e13386870caa16b41bcc78506f214622d6c5ad070519562db87810caa145a2d6cecb0b5919563bd86551a7121de05a85b710ed27d605a83c50b6e202443bc1190cfe0dec0aa480988ba2602383c05b0a7a05b2242c707100102d643b85b70f7227d4558881315a6)) (q (ReplayFast.packedGroup 6 0x39a2102c9c7189a26a20dccc3107ee0c6a0a8c151093606e20a8cc69136900c607283a501ee29cc1618029033600c412284bd006203941d280f714e60b0c3588029048a19d40cd8227104a262c2ff857b131d00c6014802b074a081c0b6802f071a0484007402b81ca0e9407b8a73058619d4019819b006200ac1b5812107160e5456180cd01da0efc0a882050a7e20941ce82af130d08160a880e5074a00c40158121072a0efc1c5836b158600cc273819b131e261c57684f882a3039401984e702a100c6072803309ce00c40a8c3ad0a8220ba018c029048a090c0a880e5074a03dc53982c303361acc29f83ff077e0f644c589871c2a2bb44c7402b82a203941d280f714e60b0c01984e7033600a40078031049a00ac2308541097e1aca072c3a500520a8c072839104f6284a015c02b1205039613b838b01ca22dc1df825b033605ac10a845d040908563da8342840b30dc4c8416b87b2264a072c3a5005209ec61882a307fd00ce0198985040a248c6188029074a0394017838b024a29cc0b582c2840b00a41d282151a562a8a07bc3d71a5103961cc800e8067066c01483a50cea0ad407288330d621abc21e8033130a14f452180f708ca12841fa846b091a003c01482270336090c10283bf091e262c4c786e712da0e6e3da87270735123e50489e115922772102c2050a39123660f84c7001e12345dd8b4287eb066c419843d0a7a11941d28a430976307c2fa8bbb07e90e361d2838c88d70e941ec87cb07eb2d0c00740f78d5e10040cd8029044e1d12019c43d006600bc124846b0a7a03dc1fa898908ca1234263446b937e11ac4dd40e5930a260c1cc848f0972003c0cd802904860914359874d104e039225cc48f033610ec2d58983130e0e6425c800f0052066c12284bd905e1aca25cc19b074a126a247c98300520e9401783f5033600a412686b3104e1d34124848f01cb27844b68cb701ca27b2247c19b087616ac1d284598936261a1fac2070a7605b21ccc12101de0e2a1c6ca811a990e2e1d28a811862058a153c029074a0a9c02a8c1f07290d0e33f87271da6187a034c7890f2a01a2156c5b702a905ae1c883fe805300a41a1827b18620e941c5816b00aa0ab4018438b868609ec61883a5024a0e4453983fe86a730c41d289891616059a1a1c3a51a62294415d82b980aa00c660f83fe805305440cd83a5005214d4639882f0a7e14ec412803107fe0efc60f805505760b1413b83910cea058c066839d130e22dc15789a7137e26344e142af8b020abc49f882912750abe2c08b2a806300a4412853b0a7e20bc639853502a20ae40cd83a514e60d4c69883f5024a25fc12d82af055a058c1c587950f12033401880698e7a2ba2018c19b074a0e741c684b90b022ee41cc89e08053054415c83a5068600a453983531a6204944598277055a058c0348540805311640cd83430876054415c83a507fe307c1eb83d900aa176c15d82c504ee0e441c986b302c601b43d48029001e02fc3d386330c6a2b1c07785410aa626e2014c0310052240c260848f091a2b1a22cc3430336054415c83a506aa08cc413882d183e0f5c02a82bb058a09dc1c883930d5a1dac0b18c110052295c21d85410f5e003c05f8ce5137211e430c855886870e941a183551ae90d0e0cd8833087a14f402d815105720e9428c831d14e60d0c1a98d3107ea0494573897f04b609dc15781630f2a1e2406684591396273c4db88b70cfe1c9c49988610aee2d5a22cc0cd024a066c1d284590cfe27bc4df8af70c95116627c8459148212f228cc53d1066016c0cd815107ce0e941ff8c7b05760efc60f83d907221abc12d827714ce176c25c84f915da202227cc9c3116e13e225cc9cb0972273a27ccc19127d12e66f689c688b316dc0aa89bf183224ea1ccc19b0f6a0e94217898d181e24ec0818a81073229f452087970256003a1c6c9b1135a37b44da438b96b62b0c1ca85db04b614ec4e189c1134e26fc4db87d51392187a15cc3a505720e3415d8a5107160ffa1cec9e913da26cc4c689cc871b0ae41b487990f221e8c0cd83a514e60e740fc8125055e058c1c684b90c96116225cc03115811166034834706aa263c4c58e3d0cee258c639882317c225aa1c6ca7303f20ae41d2812502c61e641ce82af068e0d543c887a303362b04018864b08b21eec1c6445993d638344f0438d8f320e7412d8355131e262c42e819a85731e6415c82ad07390ae602a8c1f074a29441ff419b874a056c57c819b0576013c02a8253958230a20cdcaf9074a066c02a82b9173a30a20cdc051044e056c3e783a5071a346c07083bf07b2066c121861504a61c7c0268b0d0cea014428c898b13260e6e4078a911665066e0ad83a5071a038468d83d90f9e0e6c09084f9040a0214586867500a22be44ff8459043a003c017802b0492240c0b684a109721c7c3a3847708f2130459c853b0be2066c32987571522262a329c9b113ba272c4df870d127512e610283a502da2be44ff815b0f9e11643f084b9098217da2bdcf29132112e63d0878d091a12e42868540871b0da41b584f9040a0e942bd838d02c616b6017800e8af713e41028af90a3b0e941ff44f995f21f3c1d28c29183e1e8c3c887a506d60da4667821d024a04a4044876309f20ffa28ccaf913fe263a27cc12902062c3433a805115f2) (ReplayFast.packedGroup 6 0x25bc126806d0f9e2b042548218849b168c70f806d10461eac2d18993056a261a0efc2450499053e41689851046095c4ae814f00da10741598a33019a03e407886d7131e2834113823105b2231433f8a3b049a003a0a7c377105a261441187ab0b462574149829913ba272c11e85311812368c0a781de853325744c2882305260a641bb882d07ca0ddc3d585a30a622f0c60481df019a27bc39382b985ba283214cc3770f56168c65c89cf13c238f42988bc309b230246bb429386ee208c1c942898526246a12bc98513021eac4e988251046105c4ae882d05120a640668993131e261c3938d3904ae1f4c3fc429988ee11d43d585a305310a264ae84170f5611dc23a85a3102e0a2414cc50d0f3a137414c8a3303ea127435a4289905a033412bc98b131e1a2c64d41a18d16320202ec9b700ba25d204ec32b14e10086010898480f314342d785068043260441186090f56168c21f8619105a0084519879d0f2601b43f28ad10a1a100418781a3034229140fa875f04020fec1fe846b167215145c4852d00120034216843b00be095c0428079131d021613e82ba80f312ac3194021887e208c2d187f7051200846458bf31d4a0acc4ea864309b605ec007809d1812291403c808505a20ae41f2c9870727264c169c01f12dd0ae63d582b906d20c6c1c98c56813b1eac2d1843f051200845f98ea519160acc4ea817b001e1dcc0bc84db0c8618ec3fb882d12ba151416981a300f20214050809d07ca10a63e8831a87cb1b5c41183e507fe0eac15f8b8d131e12ac3408ac913250b4e2d18c8b087e0a2415989d50ee615145f984db0c8618ec411846b0fee20b410083fb07fa017c162842905a610b44c784ab122a15f44a244298dae1f344c7868508510b4e1698a3d0a590ace2d18c8b17d90a263d585a3092a12744828507148a16ba010c43f105a2c9c3d585a30e3a0acc28685070f2e136426e851f0a8a29140fe819d004201e4041817c804307f40ce86cd0d962c9c36b800b004205f459c8163010e0e8c1d382890ce6263c342895d085312ac5788944856710fc2d1830f0852068c0d08009056518ce44084488c3303c407c800f1302208c304895d0c3218cc51986d7105a263c34b84ab019a1eac21f875d0eae1c7c75f896f06d2264c6ef8615050a1f3c339843919de18ce036898a8c33033411e869118961b9c22e4609904a26022f8c4af0eb9176e5c3819e8bab02340718e948b5f13642a242b186e6033c158862b0af215b2242c6990e4e12122d6c67f0e4e1ee430f877f10520e044eb8812890b099c24242178f72085a25dc1d5079a12ea2c0c1dd16e9077e26c8d770ee6077a102c1c30ba9077e3e6820483a3077c0e883368aff20f4680415d89b21f340ae457b89b214bc28445538a7216ba28ec67f149d14663628d0489f324bc41e8b3512ce2832263c9f904da0f046e444bf9a420f0c1c042c986be2bbc54281b117262124445883d020a0b2225ec1e9142d065e0cb8ab88977042c0d685bb036d12e602588d8820324dc2f185e1020213cc058811a891f1cec40e416182c2058a246c4d90a662a72242c1550b62212a235c1c30e1111863ab82ff066d10ae5ae87f50dde2f421fac88510910f660f38ae5175a05021d6ca3d153902ae36b863b0c6e02ac3ab42918fe21e1a00cc01300320a7208bc86906660a445c98bbf022e0e0a1cec7b90d0e28c21b3c3670c110e6e3138a0c873332ac5be43918afe330a1c6c69d19a50e2e036821886a70734287415182b61aa40a8420589b214c41024343890e120c22741bb8a7214bc35c81ba867b1d643ab82fd10c90c6e1b4895285a71eac2868bf30c6e2dc215cc5a3148a03d477680a117e601e215ac7270cfe200436b882515921d642db8aed1a72026425382fd023206c46cf42b383ea05f2157c9af100a0e5a154c52f1b450a9e21882a38cb21974182826e84271aa4109424d8c22231a124c40d027d00d62da87dd006a3a440c48ce7122108663d48d68840b10dc5478205145d085e3418c4e840b071c2eb41bf8b1e2c120dcc0b7021e135a0cdc24b055229920a8c3a107ae307c5398bfc829f100452c41138b72044c674412b80aa013c5608ae681cb37ec2f34031930e00c4014898081c31ea4036848480630e943e88129150e2a9c55780311bc2003a019c3a51a0d00c61b583a501c2138413d812a80570cf40df4029805200ac15983a5054e053c15c402b80520e94072802b02521f445b9838b150e16b2015c02900560e3409081b90b5a06e4015838d024200a4018824d001d00c601583a502da07f40dc803300620e34090810301ca066c0148227040a0eb4413800f0492054449983b712c908160158989074a05b40fe81cd06a600a41c68121037208740198031033610f407280f714e60b0c35984650942131c23b800f0492081441185eb0aee15d449e420587aa1d0c169831a837300c4015819b087a03941d280f714e60b0c01984e70052002c10b8219048a06e4358820506a626241ea8e3906361d0c23b842b098e1192102c0e5074a03dc53982c303721ac40148245048600cc018802b071a040c33a819b044e05241ff83bf07b2262c70a839b18d2272a0dcc029048a085c019803100560e3408180e5074a03dc53982c30cea066c3da82270d66209c3b081b902da03341028c0f18d2))) (q (q (ReplayFast.packedGroup 6 0x2c1c0f042478f5a1e8456e8a6883c31eb44758c71048e37a40f043458126099c34387b9105e0d2c73f839d0cbe1dec28a880d17a50ce6049833913d220bc4d18093069605d41e289ec8673263c049882a865f08e400c8b2286531edc4ae41758d0e27ea05ac9cd1366387c4e0409384ce1a1c3dc8a25073a197c4fd81b10c0e02d41e08093068a045428a817506620cbc1f6885b10bd05d666b829f1086388c42440938d0e27ec05a8267144a1ee432f83c1078a06c4133868707d6024c3338a2111ca22fc08b8431088a0fa414f409393e2024c02181170a3610c208bcf310bd102d61ce87830d0e27ec1338a2503621ee401c8139016a045c14d8cbf05fa199c4368175003e2efc0588ebe82eb1a1c4fd8267022e0a6c17e8cbf144a04f60d88c5c822f08c405ac39d0c0e1e0c34389fb04ce28940d887b9007204e405a8227053604f45e4886d022e2efc0588a0c822f06c408a8328816b045c4ae86c3073a181c2fe868713f6099c51281b10f72197c01c8139131e05d408a8329016a0a6a194c2fd066621244218019067105d6343828f06520c7417e8333144222fc218843f09561adc3ab86d705ee191c0ba864e816b0e74302877b0d0e27ec1338a2503621ee432f867d007204e405a811506520bf419982971442111c45f88f7086212ac3ab83430df1111e20b8a7505b22d8a194cd7d0eb610c425888bf10ae065a05ac237073a181430387810ef61e0c34389fb04ce28940d887b90cbe19f401c81391d1220f44398869016a2efc20b83bb0a2a2ed40b885690aa1045e0088116827b0a6c65f82fd0949045e4ae8991070a30dc01c87b903fa209c5928993003e39042d88985130e14cc42540b58f7202d417e811682671b5c38a86b90eb102d66be829f0eb21d6c0498483032e1be446a88508073099c3438a25122a1ee409980b50cbe3b04085839d0c0e27ec36382fd0d9210c42f980450072131c5d4801d088d04ce1338687021e289205ac915016a04cc13386870f723b04512839d0cbe27ec30380398d0e099c36382fd021604f421888b9117e20f451080390032344209ec2fd0216099c34385f30652131c09e84a507da2d52263c09506e62d52252c0811a2504ce1338687098e28941ce89fb124e1bac085877b0c0e181402289fd0be604f40a3832503e2111c00e844f094a1d5452685710fe902d60998687122a099c49387b90dd63b0451289fd0be6042c19280b48dd71a1c13389270f723b041ce865f144a181c363843102160c945114597904a2662099c6c30c36245414783770e121eb4375843f0be610ec11389910b2e20ac4e586b709b214bc2bd81331c5e0a942e28c0b11511c2648a8709138227a4025882f13451c2648a882b137e012c41289a08dd71c242cb882b0dd51c263d689b3139a27a4355841d0aa6387c57e859508f51bae4e58e1f13611b2645c88bf107a288400c8c3e898f0cc413384c7124e335c22346c793fa335c6b0413d827a04ec00c8d1905fa2eb2361c67d13151ae6195895c8d6b08642e346b38bd624440478bfe8d630ccc488468581d23452341c85100922e4c7638bce8d0337a41b587a68afb0d7c3458835009a325c4868a090c56180c58f40b9822a02e20a8c1510af906fe3d581be8cef32cc4ae465792ba165c31b83570dae1c1423d8629080206fa329c70b12b918de2cb880085ff1d7417f8756883f1ed420f46358f96305c1cf424b8d5e092c63d46338d061c9c25584b1094e0b6430c815510262034132877b0efa1f6c6cf865911ae02946af46198d061c9c25584b1094e16dc2dd8d530c0a311c6ac89de836f11347128448835b16ec1e68d21035a11a40db4615848e257224cc21f1e1e136c24c847a8c13185400745af84962572146caa305190a1e14380888b3b1bac3ac458d97ce1d5a2bec819135d147e34b8c0c835316e40d485e8814b16e40524097812e323a0e4c5b71a720b64409877f0efa072428b44d397a2229c1e744ad8dca1b6434c87b309560114227862712be1d4474f83331b7e204c0d48a82893b15a474e87d8882f15e468540918956235c52688b9086a2b5c2268091002e023c20b8aa1034d0c5630d852f09b2163464e87890fa22eec2d8857b062a2a742458bb70bf512567488189172511ae643895c88af125c0ad8ccc888f099c3e18a31144a181c5d640bb885e395c3e08e0b021e09ac13680ba882f1b8c606434f869e25721fdc1891d2223421f2c9cb16ea26a20d3c1a708290e4e2978a2e8613146446b42b5856a17aa16cc5b51b1d0b4672584ad056b152c2f442b383ae07a45c942938ace13c212bc957129a243c4928c09129508d661984f084330c1c49c41ed80da1674659416982ce39c40b4414f888e08d2010c021029e260a0d0c973005225220a7c257130a1eac2d1895d029e20943b7882b146626840d0899d0e3a1a2c36b8539047a07b411e86d7019a376c5068971062228241b489470f9e0a1426941a18ede168c2a98308829f260412b89850b462574416814f043206841268a330e3a263c2d1824d14661b2c36686d705261e5c4c585a314c238f4200850712de115c12d815b0d92251214cc32d15c50a4e3d5850d080229844c5424d8f561e743f187e5165e14320d0c21915562574416898f14661b5c06681a113150866416898f083a0acc07c85a31916) (ReplayFast.packedGroup 6 0x325c25882c8809f181c13f403397ea0e94007804f069200ac01941c58f960e94121836904ee0d6c0e286c6890711fc24186308d9f212451a89108167159c059425584aa05d436782f68b13136c29d85890a1120ce0d1892a83fb04e40fe8c36904f0f1436444c3825e13642af8559019614044b0430b8616130c79a482385d61b52152c2a51d0e27a240cc9cd003e25f2404c42d15f5201e2c9892a8b23164449543ad8b8a0eb42b145958f5a165458c446b884211aa402c87f169112e625c89848ff3337467587e18f9a10e23b0c2311419172e29a878f0f12172c58842d1881e101c3b082d0812706b404987e1101631123f8c3b913651f864de8e910e5e1dec10c881282d304840b447d789b214c410f4553883a154c19447c3803e253238dc71b12ed1ef61dc899088d301340cb84691b7d07fe0ff892a8f6f12cc17b47af843206d4448479981ea24aa338c92b1bd219c23cbc3e7119d1756644835f06ea32bc2ea808d045e1d0c2878bad144e050a287c1e51802143a3cac1e51802051a3bec06d0ced1dbe115825f141a3424577476b91f621243998c5880430ebc010476988421c6a3b2c7ad083a2e8407784dd1ac9084e3e6821285a308bc1af804d020a281441e8849117e220c1e184bf13ee2a146338431108209c20f4c35f106a1a2c3ba834b045e281448e86d90dca319c11a40478d16101c4108ba90eea08bc082883d10a2011c0f482d1193e2b92010c3b7004224aa3b0c6270e85134626887728b33166449541ed919e07b2140c2810596315a3afc1ed1255080e101892a8393379c0e447518e4602423a2c3cd11211d0e10b875905f60bf454240ab8802318c055473d877e38b21ecc1e71aba0f62398c65316f11c7626c8d5084970d1c12542138426218c007471987f22f0238bc7d70db623b214ec29d039a018a38acd211c211c3e5758b2112211c361938db91ab91b4e0718c3e852b0b745a442658cf21ed43938ded0c660b641328e7b15920ccc14a86d90dca36843698a4c8e170dd46f98c390fe91c264938bac841f083c2b688388deb013467386f511ce16d416c8307092a0624040883d0b8e23fc164826b0e611bd65b78907009a339c46b84950dea166c47e41fd877219f40fe89148e0b239c2da8e910b8d1c0e41389928987130c3b843298c2a0ca237ec35507422d1231bc7ab0c6d135e26b8b6e8df70b34044428d851a0b0a30bc84303aa2122167c617059e1b521e3c6ad078d035626780d509e518b60f288a48697325c3188b5f0c5a1b941ae860304690b5e1a5895c83c307844ae424b849625720cdc19b12b9008616b8020805700ac4ae46f994ca25720f6c1ed12b90d5e1ab895c8dd722f44ae46c998e22572268c4d112b9027e04f895c80a7014c4ae46c79c522572361cc6b12b913d616b84f48d731d944ae468995762572324c64912b909e613c895c8cfb2c944ae441b8836257231cc6fb12b918165cf895c8307060c4ae45f594f225722f9cd2512b90bb6176895c86930d244ae43d387a6257222ac45512b917b62f6895c8b0b16144ae43a9875225722e4c93512b9165e50c895c8ae32c744ae4551960e2572295caf312b9146e31c895c89db276c4ae41d983b22572263caa512b912ce5cb895c80c7018c4ae44a589da2572242cbf712b9119655f895c888f28044ae444594be2572035c06b12b90b36166895c85c70b8c4ae42df85be2572165c2cb12b90ba6174895c85cb0b944ae433f867e2572167c2cf12b90b9e173895c87db1c144ae43c58e062572037c06f12b90d1e1a3895c873b28544ae42f585ea2572178c2f112b90bce179895c80eb01d44ae434d8e2e25721a2c71912b90bbe177895c85ef0bdc4ae43398e1e2572197c71512b9090e121895c849f093c4ae4309869a2572176c61717610a760718c6f0aea143c00a8900852f0ee40fcc68912b9021e1d3808703f22f8a10bc305060e2a120cbc1b50df90606133832f175505d6176895c82e31f3443184370d52084c50e800e82ab00c44a2411792e200c44a340b38b6a1f743d98ca919ce125464a85e710e206040598170822b1c9c00c40e18fb6343a058c10f022e17ac15a88e311c215e42ba81b90611023e488808f012a0a7a01cc4cd126e21bc5e84019816200e404980190a6a1ee433e839d10961dec2d885c9101a27844f580e1105e2692070c9eb07ce0ec475a8f4101c102c601c8093003214d4242884b0b92264a00cc09300320ce4343826701620a7c198811502e902c619c8093007204e413386870f7202c432f83c50eb611140cb88f5156902c601b867d00320ce421e809300720cc4195895d02ea02c40aa89a3133a265438a87a900da14fc40086370aca17d44cb852b08c90556049801906720cc40ba82670d0e209463989ed042e39fc28a815482eb165c4e640b184ce1a1c3dc8dac80330ce404980390272099c34387b902ea0e7432f8a250f0606c414e83ed179221b400c842f177e02c41a2401982ea099c34387b9144a06c41e2865f007204e404983ed064a216c42782970092006450643ed878a1d643ad86e9088a12cc47a8196878b0ccc7814345888a1d6c14b8a0c853b261c343826706720a7c08ac32502ea28940d8833310920a7408a8e8886730ce41a289cb01260ecc4178998869701840138d3f18e10d161a2898e83c3)) (q (ReplayFast.packedGroup 6 0x144421c404f81de05a2024c7ab0b3e0d5a00ac01507ce076c1d8892b009e012c2d183af119e00444c781ed0092262c345807b0fca1fdc23d807500a617e42fb81a30a02127a029c0750f3a168c3d5845f17be1414078822709160bdc02986c703ee176c2fd407b875e00544c981db009e012c1d8892b0022263c1f381ed13161a2c02485a30f56233c02683a908f6136c03d80f101f2003c0408bdf0ae2195c11c85fd0ef617fc4a28d4b146e01fa040c52f0a72261c4c187111a9601fe2b782c680f71dcc29c84d0802b076c1d783b11256013c1d98a9500f60cbc1f6834508f6164c025898b122a136c0688a9b0f560ce436b83e7131e047c00a850d080218c46f98629045e0dcc11f89450bfa17fc1ec87c712de1e9c56086390692082200ac3b11256076c1d7804f07662a5403d83ed068a11ec2c9804b1536245408f8339131e0cbc4c581e709b603443d586d7019a03c407c8141028e328c625800f020600544a28227045e1b1c1ec896f06d209dc3e586350f4e01ac111817480f728cc025c98500962452027c1db076224ac1d7804f0272012425b848501ea00cc46c8046809f04e40ed83b112560ebc1f38049009e264c0e088d901ea233c29d858908be0d1423d404f83b60ec449583af009212dc1d98a95103e19dc4c7898b0d162a6c01987ab181203d451983a90dae11ec26d825901a210040448df30c5225142fe85ff0f8e1d8a024c7e307da28cc4c28033105623a4023ca9b132500e63d68477048100ce1d780490066261401c804712de179c0eb804b06e60fac2798a8513a224dc10684f910d1011e01c81db006601244c287970452013402585650ace15cc40f898f12de0b241af822f047208fc345804703d2189c31184e915ca1d0c1688379009e2a144e881111442020452688bf110e1464218865904e1013e1f483c30eb2146452640498066076c01c83af12de28344c280d701d20d7c026804b0092179c0c485e5097e0fac54289d1009e13e443482b3023609b422087c4809f09a4135884910d60402024c9850f2e08a42b284ef103e0b240f4898e806726140ed87970072012c48a807b006601fc2b285e7031217944978ba5039a033407480b9128a013c02584ab0d320cc414d82a100922144427883d04ba216a05cc3a5006233a4081812b02c501fe4c283af0f2e012c48a807b0452207c164898f0d1632f464b882100fe25141d2803119d2040c4c1805b0172033407480d706ba039205ccc9518d901fe025833105363b5c711868500921a0c4278ca110b6325412e8b348067076c4c28039075e08a401980b90072076c0198985076224ac2b285e5096e00444c78cbd128a1aec497822b046e08d435d801d08fe282c1b98c948067089c1d7898500961e5c48a83b1125600c40e28ce900fe15945be80cd006501fe08189850f2e0ec4495881f131e012c48a83a5038a0a3c1138229059208fc023898300b600ac1f1407b875e26140258797122a0ddc114804d00fe075c2f384810bd215942b3881f131e36fc03d82c9017208bc11c823f0062132c6d48113014a20f4678820f07e222e43a9827f086502e61648239128901ee0eb8985009a0ebc3cb85e70aca207c4c78dbf0452159c03d804b122a0b243458ca11172214405c8031128a0cc43bc8ed68173075c6df85e9099636a4052843307e21d5470140398766264401c804f8022263a01cc3af130a0ec4495804b0f2e00e448a82290b62013c05c82c902e6164c4c584b71ade1cfc39d86d1103608441b58369001e375403782f484231ea43e5847d099213c420087ff07a637545a88121073d05ce2c987cb103a262c25b8d6f0ff60f7c60b82cf0d2a01ac361800f01da0dac0cc80c908f902e601c804f130a02e43c2837109e502e64c282290f2e00e402587cb122a0ec4495804f02e6129c2f0868b009a24bc25e85b1106a084405c832707e20efc1838303103a1d646d38df10dae1cec4a284b71a2e2002108c985009600e448a85b9036a00c46648944817301346308471017105ce345804d097a0ec449587cb0b6217ac0e681d707de39ec3ae871f0d7a1b9440e86c302e629342668c950a9e0a4c1b88c2682e71f2c18287291be225141d281c502b635c400740b99726293441e84cd0a9e23c2027c985009a1e5c02587cb122a08a42b285670ae6177c2ee82c90d1602e44a28031099616e40278327066a16cc63086d906c614643ab404f809e0fc205cc3311992013e1df888c80731e5c1d980390022263c1d7896f130a065c3cb8803045202e41648565097a13e45c9811f009d02e61af819707621a2c0f48835009e02e425e8ae509de0e6a05cc35f10922e4c333884310e213e447284cf01ae159c2e181730171013e10b870c80730d844c2804d100600444c78039041a08441ba896f032e09a41ad8787048611bc36286c1023e000c0278ae50eae21242ee84ab17e238021adc4cd099613ac2e184bd1589090e2a787df0cce211c2b984bc809f0d840028003009a07a464b835d184a103425e87870a9e293201cc011131e25bc1d7880306c200144c282290b6201341d8892b0096065c5428aef07d60fa41e0873904861f1c33f8607009e197439085150072046c3c3886b0a9e2322121ca85077e013440e871f009e123c12184b7059319dc4c54243800a000c345822f1cf6) (q (ReplayFast.packedGroup 6 0x20d406b80b303c5167605885810e9a0d5a298c7bf114a2fe2274c7ef09d21db418b83048a0314c4662850087e303ac1f84593917222fc46b8a210fb616ec64e458b89b214cc5234589816e05021facec1020e09c45c083f4881b15cc379840c8b030ee4220457f8f660d7c3b789ab0afd14a61d9836f04a11106220898f105a2642220c0150882268228ec0211321129646b88a488c30f2c513436f8b2215740ce420583aa07942f18460816314a4252898b040a160428c836f0a3a02c411c8571174d02c6381898f016205ac4a285150ae207340fa8201044e022454f892d005514761b78205094a262c28c8ba70a3a08e42b8451d8a3214744c5836f040a129428c858101632e9c1f380b08ae31b8c3ec868b1896037e06f85528163013437187d90d1625bc1558743195e154c11780b106e63222058c8910a3e07942588c010162051228fcbad0ae114761d089448707099c50d8383036229d428e44a593160814252869306de08e42c48be10dc62d0440888af192e18ac3ec85790f06235c5b7837511f22fc400d84110a3e12ac19287330ead16265d38518830308e434981808a530eec10244a5840a0eec2c0851906de12942948703122a26144a280eb098e1e641f88293097e130403588368a53245428c83a7128912964c582050b0214641b784a5122a0f9c075806317c2051a252c5190e060f4a0f1c56d0c5504ee081813b03c5110e0a08107175a210c3ca84b1056a327a203c2410c260b1c3354181888606021bcc23907d508162038990837b090423b82c70a52169c1688205033905860758029074e131c4be83bf05262a1402a825b02c2129428d83788323103c4838eea810f0efc1498a8513a2022c38a40858a6606f40c8808702da29cc0428c308b03101c3de457198ba2a645c9446d8aee037406a85ee88cf1c0c4f44407959e14621f8c7990e0d0fbe23683ef08cd054620381511a6a15cc1f841f383e605e40ce456f81c61a2c2ea45679a4216e456c41fb83f607cc044440d881a34d22a9c2b118951186230875c82df1a4c6f9816f1945146600a898087d7039c4944397808a1a341c6439580d6242a09ac397026a0e521e9c98b0d16263a1b7c2c90a3102f603583eb017a20ca145c12501a20a2c1b48e828503084414041ff83fe0f4a140c27b05010bc659d82f0852301341b782908a9f10e424645298c2610dc246451985c2005402389a287e3101c34883f11d2914561a383a107fd0f4e2cc853b0f320f4a281c0e31692166c1f4836106c615cc6c0450186e21eac26c8bc3076603e43f28d4b001d13ae61f8a21116a2cdc2488b551a8e10540f884871bbd13a636686cb0fdd134650286dd0dda2f42267cca7175a2cda266c0eb1066058c0cc88071671130e3ea85690b6a0fea25fc35d00ea20ca25ec25f141501c60388ca5028112de33f87270b390a0e3dc828285030a041cb43fb99ce0fea24fc4fb084a2b0457044958c1e185436486811ba912460228168891b09041638229104619ca079c06f01e620ca0a5c921139a052c246448f89b22a72245c7251875084e3b48212890319ec41943d389020f4a242c7ab0f321dcc2f941c792de007c4c341718a6205c40e34481861e20ca23fc5031c8506363538d5b0fc20632152c957003225f2149c2a50526022223ec235045211ea238c00b06d911be60c898688c71e343c4866e87671c741d9825088bf139c010445b87420d545ea445780ea0e72220c011134510f64d0882b13450fc6681862887df14dc21e43eb80d6067a1f4cad506e90f8e035883287c314ec3cc85990a11004e00d801302d10f7e3cc8c2287bb03e46f443db81e203e400743d98b2229b21e9c799034f1664283403b834e293401d801b18690f0e2b2858106e1071e26c871d04a235dc0e3877306710f0629483b3838e0ce21cfc35b073d0ec6071894117490ebe1b9829a87532eb44e88a6b00e10e7e403847a873703cc1bcc0ed001d05fe0bf85a880ef05fc03b40fd82fe03f20ccc1991255067e0cf892a833b067449541f383e624aa0fac1f5125501ae035892a80df01bc49540f381e624aa07cc0f912550806100892a83f707ec49543718b4624aa076c0ed125503c6078892a80eb01d4495435d8b4224aa1adc5a5125505e60bc892a82ef05dc495418f831e24aa0bdc17b12550d5e40188308693200c3f543399006175a19ac8030bb10cc64018748864f200c3a5430590061d1a168c81d13250b266398992858f1cec4c942b38ba2264a152c3dd13250a4e1ed899285030f7c4c9427f87c2264a13bc5cd132509a62e9899284bb1d044c942438e6e264a120c7c7132508d63f4899284531f9c4c942238f92264a108c7cb132507c638781f0841f08e4385420d99ce12520d6c7bf035908263dd863283ef1eec30c41ed8bfe32d20f4c36b0985079e3d9880c83b70f2c2e740fb8f7e03ea027c009009d075e34c8b6a838b00c422b419b868e066a0e0c7bb0ca9068e3e0858a82e71ed413f41698d2e2ea204ec68f013905462668292828f0d3c4c7412b8faa203a08dc65108b5044e3d685528223185414041018742054204fca7b013d03de0148dce80f71f8c03d40f58c1e209a072c61b054903461d180f681731f3c45640a38f9a218a040c7a91acd01fe051849080f71c042314053848e1d92018c03119a2) (ReplayFast.packedGroup 6 0x25bc4c580b100821a4c069835f0f321f5407583e7013a10fc4c3853309b21f340ae820f0902053c1e683cb0dbe1bbc3f9842d137a3a9c623409d931602c43d980410d2602741af87d501ba083c36f86ef0fe60fec2d8898304a2261a06ec53d0a6626a204ec98b04720272069c0591309027605887d50082262c37181af192e105c24e8c83188e0532046c04105a602c202cc1a100b21102039c3bd113221ac04e884280b302c42738191047a0ddc03980b10f66262c020868b09ce12e405980590aee077406e8c7514b6336c5d789f30f0a103c6738de7101e171c18182fd0602324c3ac846d0c4e3b7202cc04113161a2c05880730342139c25c80e3011a20ec287880501a608bc11f862300b2262c05887b3008220ec059807303aa06ea02cc98b0082001c05887b30d1607fc0a88983128a02cc11e84e7097230f46f385b711221d644c38a4b00b108f60ff898b00e601042b7896e83ff07fc11e4099841234f448d4073931601cc04c41ff93160de402040998162139c25c8981122a026411e80291289027612f8365177d02660ff824912de262c11f804101621ecc3458c951076068427384b9013202743ba862306cd09264c5804101621a2c64a883b0342139c25c8007192e04fa0ffc37301d2035c0ff423d93161a2c11c868503fe08b61b180d706e907fe02080b113161a2c0598c970342139c25c800704920d2a0d0c1ff122a06840208575131602c457f86ef0dbe0ec20ffc7ed03fe0e120d0c0b10faa139c020898b1b7606820ffc3bb008202c43ea898b1b76139c25c800701c303ac0a38062808301044c281ff01c207f45d98203000e19f44c740e183fa02c44c580e10dc62bfc3498df309de328a0ffc0b10082064625c8980811b262c003808d0f0a06445a540e18162010425c8981128a07f45d98203000e07e204cc98b045e02c4082883d1416327c39180e119261d5c04c88a483a7001c058898b0bfe1c9c4fc8890837729ac67980e11415010600a80411301053646b8530821733d40bb828681f70ccc2f8404183fa075c020898b0d2602c43ea82390f660a3c273874d10221b8c1dd8ead115e325c2b28895177a10042c185fd0f06152c1ba820f101a033438f814d037502a64c580cd19bd01064a28041015214645d9801a815314640fe80fb03a6262c37183e7008214e400380b115fe0eec2b280bd015103ee0e9898b03fa1b8c0588007068e0f9c020853909ce0aac57f83bb122a25bc2b280bd02161aa438f81ff07b62ab46f587ef0f121b8407d41ff8d5233ac13c8cdd08a62eea085c98b01621b8c34580070e861d141af898b0dc61a2c05887b307762bfc1c08bf901c23864083810b0a9617042c188e3020a2252020c041176607fa020c015008226040fec825132101063f68041070902f64c580b10f661a2c37187d5000e17fc3938e2d0f5e3272020c0b10faa074c3d9898b0776080c371868b15fe15940038915130607f4020852f130e01fc155896f17321d0c08783cd00e222441b9880b16fd01fe1d087cf0a2a056c5cd83d507ae307c4ac806b01e220ca020c1d301621f543d9898b0dc61a2c57f8565130607f448a83bb04061d3400380a9055625bc6578743017a0c3c03f806f0a0e2eec2fd80cd01e216c40388c4b0c12003c0f3810b045e2e3438f80170ce601042578d26817b1ecc419819f019a03c451e8071170e043c24789868153080c1d0851502b6307c035851b017a20cc2fd80f10152119400741fd81621f544c58711062a261a0e9c1d305c2075e417898e83a7263c00a882f087906e6058898b06be32bc3d985ff0cf206e42b485790fe628241588629045e074c59e872d020e2da472041b986be02c43ea898b0f6617fc3c38aff16ba1bbc26183fb16de35640dc841f10160e020d3c9850343068422080b10972069c4c78007069e0a7448a41a7834211040fe898e83430b84220414f93ce045e1e08522813b001c05887db027d006e1d383f0800f0ee400340179726212441e888504e23b02003c0071316160411e8b670a39001e0a785810e9a0f4c4c586e7047a001c1958311100a02742418bcf14c6300400b8a02800f14740a78007131608f400a85810e9a0f4c3738805122a006c0d089948037262c2c086e70e9a0f4c11e8805122a00544b7801b022e05c60148155904a255a08bc98b047a16043a683d30dce045c4028914822f251c354815b09ce02c43d98117058214fc02d83a506460b0c2168e3f13c5006e4c5823d1ca21602003c98b047a160450680cd076e298c2008007004226cc4e08539034d001e4c585810e9a0f4c11e86e701621ecc3158603141a298c00d874306be38f407180d70afa001c422888710da09c45df414f82aa262c2c080b1138a0cac3a683d30dce075c04e872b094e37c45e7822d14c6005c651814f1d3209cc06b837c829f16044c5840d029d05564c185a10b3a1604058898b0dce08f45048155086605c4010895700b227320b8c94312fa25d40b889768867262c2c086e7016208f4504874d07a61ecc2db8b3303ce1cac558862b05321e0428b80a518bd05564c585810dce08f43a683d30c561e0c0aa8b49122905564c585810e9a0f4c11e86e70162298c2008a090166328445c843315f6055438d89428b431474206c98b0b021b9c3a683d30162103411e835f141a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c14423407f8162001c00d8041000611743d9898b06e220b41e987ab07ce01fc2ff8727083e02342db8aed023234e428980a504321f4c5e58890811b02c43d980410e4e0b6441683d3131617fc0b9841f130e1f4404686d71bbe2b243ac8431094e12c417d8592811b1eac4c580b1100225143cf87d30742156c157407f8006001c1b8801b001a04e43e7808d0a2225141a383a102b601fc1fb8004811b000c003801b011a0fb41a286d708ba02c40068041105a0f4c3f683e7130e14044c184ab0eae1d740428723063a089c4a2847b0742056c2a482bb006e0572046c7ab06e220044a2879f0fc61f941a383a1135e11ec1ea84568037000c3f6800d00b20104058898b0f66006c349808d12ea15ac11c8bab0ede15fc77d8e5d0de232fc46f889506f6239c2c3408d9316006c3498003000e0dc43d5808d02de02a46f98401032102de5908982811b000c1b8882d0f56003400d86d710021f94058898b0082263c4b784ad04ca007c4c183b3130d006e069800308ba006c05b80b10f66262c00680410d161fb41f38085011a08bc11f81e503aa25bc3a181d3002d02de05887b31316010400187ed000e0f9c37286d91d3a04fa00dc98b001a0104001845d0d160f9c003801b040a0236058898b001a0104001845d0d161fb41f3808512de12ec0e9898b047e08bc05887b300821a2c00384bb0e86110c00b8891019e12c441e85e91106202c62140859316001c43f8c4b0c5632bc1de80cf0c06227200dc0030f560dc405887b313160034020845d0fda016436b84890db220043cd87d30b6a153416c8e910e9e0ad40f281d50556212465787870c06188406c400587fe07d409a4003932201644c280b10faa003402087b31316006c1bb83e700061a4c11c856b0ae200143fa8b5d19ce1bc40d086ef0e0a293467e82fb047500164c58693008208e42b487f301be328a001c01b011a25144c580b1008200343ea83e706ee02e43fa86ef0dae2d7400385ff0f6619e405e898f069e0e840428dfd08562dbc46b8987111222ec10684d90fa216c400181a1120e02bc00280cf0f0e0dd415180b7044e10b40a182f70a5a00dc03781310bea003a001c5ff0006399c15340b9931602c402085ff0f6619e43ea85690af21fcc50481ed056208bc1488195020a079c5fc8e910e5a134a046c00d0036041c0a8898f128a023405c835d029b164423d4107801a006c2b2808d1289041602080b100b216dc2ef85890ded02360588041000e0f2422d86fd183e0fdc06683e2810b010400380b10b6a239c2f383bf039a145200dc991030200341f3896f016201043ea87b31316016400f84bb06be32bc00d85ff0cf202f40dc8787010a15a42bc87f314120ac411786f7020e3b040a08b8104da177c526872d03cd02161af80b10faa262c3d980410bfe1e1c02c81b9195e12ec57f8b5d03421bbc0838ec109aa2e041368a4c80370104046801b020a15a42bc87f313161a44058804106be32bc25d801f0faa1ecc02c814d045e0dcc30e8787010a1bda0a6c98b016201041af8caf003e1ecc02c8a0d019e15b4449862f030a22c42084105931602c41af8caf15fe068431280cf1419006e046898b016201041af8caf0976007c3d98059003606340d085690af21fcc2a9856d045e04140a641a1931602c402087d5000e2bfc5ae86ef0de9063602080b1000a041c1fa83cb13a1006e1af80b11316010465784bb031a15a42bc87f30562006c2a9418d931602c4020835f195e1f543d9800715fe2d7437786f50986033c08388d7028218b44e8408d931602c4020835f195e12ec00f87d50f661a2c371849d082e02342b88373003708bc00d4181816200344c580410d2608e42b5896f135615fc37885690af21fcc0f1414d908a061200dc0410162006c042c107028227440a181e508c1006e02c898b0ada2cf4314400d8342245400d8007008202c407583a30052034c3cc83c9069e0ffc1ea8c1f07ae01ac41981990b2205f4004800d04a9006e48a801b00b2063200dc915010a053405887bb000e01040758799030225bc00f801b06be255c4e683a7098e14cc1df8766803702c43ea898b008203ac3cc87bb0bfe007c1af8787034e006c2408533130d006e00d8944834f001c4c580410162007c07580590aca2bfc5ae86ef128a131c1df838111ce02dc26b4181810a262c0c0896e829b01644c5897503020532042c059010a24540c6c18d1309021604280d3122a001c02080b101d60e8c014879907920d3c1ff83d5183e0f5c03588330332164459c817d133633840ec4085810a06860698915031b1eac1b8800701d61e64419818d061e09640c8c50d0f3a17ca0c6c79906e214f4126848482bb0104255898b089a05a421a84051aad02160428914811b02c43ea804113161b8c255849d0e86105c23487510ead0216046896f029a1e640758059008202c400f815d04ae273400d83a70a6613641e48be3119602120aec0b10082007c0a68987000e03ac3cc84bf008202c42998529090215942c8847b02a2263c39a8945031a0e9c13e8be282a302c475c898a829b010405881a701bb1d341e4409d8b221432046c915011a262c349804101621ecc00383e700b203ac04e89c112fa27343cc853309b21f3429489b3090215940a78909035a10b41de82631d4e199c44d409d811a) (ReplayFast.packedGroup 6 0x1364120830f0162143409b8249034e08a4163848d03da0b3c290800f05a2031c04f819c8107136418780b1046a164413b8cef0a1a158c20281a7018e05e400784b304420bba00bc385002e264202cc53b0f3216641608058802f020c00b816903160ee405883c1049e37a41dd83e083170ee416183bb00b105de21e898e82d3020c1e441438aca0f7a04ec0b1037209b41244083802e25bc1dc830f01620ac406f83fb074a0f541e0882f001e0eec00f80eb130e03bc05885330f9a048c59683d902ca0ce404182d6802f26441dc8017132101c626d809c802f0eec00b83c1049e0fd41138421084a050c0388675131e02be4c1800f12de251448a8c2f015e0ccc2bf41438782093c6f4842501621b5c0a18aff0aca1434078843280e3005c1fa83ab07821084212830f016204d4200821d01e2110c2cc82030af60674419843902f605dc03582e511de09240448e7707fd005e21084250faa0f9c026830f0162139c13c83bb0852082c0c5867507521b5c0d38273131e136c2c8896f0a1a1d0c0668915002e0aa45038070802f28343a183e7009a05a425d87951306007420e80168753082c1f380b1024210044c7896f128a260c48a81af13561244022844f095e0ea20c5c0b10842109413c83bb0852082c1f3830f031606e436b8401131e10f44b7874302d2260c4a2891501f626ac1d4c57f019e0ea20b4c743003e260c255816908d211246008aea887b236c4ec44298842109413c8429087a100409b81a7001e03c4221859904060674419817b02ee01ac12484b301120b341774443931e110648a89830922251221ec4250faa0c3c05881e30dae1fd42b2843309ba03c428644338856080c1ed800f00de20ca215c3db00f110a618780b104da06e41248137001e16440bd80f1033a0f241014279861e02c419481d3068e09b413c800f077610a213cc3290ff209e470b8304885303c405883b1065209b41248347061e074c2c8817b033a07d4100805f011209f415f4425816202f41c082c30dae089c1e0824f1bd22bfc2b2850d05563c6a211cde9017a02c423d800f077603c404e4421905e10843e681c6884302c41fd83c1055e0c3c06f8135043a02bc1d2882f056223bc216841f92de245408f894513063a9c2bf4003893e000a109cd410005010610980028077010401d441d808213aa20dc0410a05106624a8002882b1d7c00144138082133a01cc039000510462ca800281eb03d4001440f8852000a206c46b00050396072800280f701ec00144059d2e000a018c031000502ae0558002878f0f1c00143fb8e62000a029c05300050fde3eb80028227044c00141118222000a16bc2d70005093e127800287eb16bc00141018202000a125c24b0005091e1238002826704cc001432f865e000a1f8c585000506de02081b687db192400143e38d72000a1eac6c900050f4e2e4800283c3078400143c5808211ca1e0c61500050ed624c8002816b02d400143b38efa000a10fc21f00050ec63448002874b165c001438f9ade000a0cdc19b00050c6e18d800283bf077c001438b8df2000a1c4c38b00050e06565800280db01b4001437d808220e21bcc4b5000501a603480028317062c001405180a2000a1b3cc2d00050d961c7800286c72bf40014359892e000a1a8cc1d00050d366b680028697205c00140818102000a1a2cab700050ca63518002864728fc001431599a2000a188cb4d00050c3e306800286171bfc00143019606000a170ccc100050b4e35080028587231400142c19e1e000a15acbe900050ac620d8002855f1a7c00142a78652000a151c66d0005060e0c1800285230ed400142878712000a139c551000509c667f800284db115400142658bda000a12cc9790005055e020815684af114400142558ffe000a128c359000509361a880028493275400142459c3e000a121c52b000508fe2768002847b38bc001423b9bde000a11ccb7b000508be6ea8002841f0104653420d8082182a0ffcd2d000507b650f800283c723ac00141d99806000a0e9cb130005071622380028387111400141bb878a000a0dcc64b0005069e31d8002834318f40014195848a000a0c8c63f000506363558002830b108400141818082104a0b7c041082905761a6800282a3108c00141438c86000a09fc641000504de2128002826b191400141318c8e000a090c64d0005042e3278002820f184400141058c1e000a06fc65300050366356800281a71ea400140c18832000a05ec41d000502e6357800281631eb400140a983860ce2052c2ed060a19ca046c0030f9e18343d6869f0072106c32984390d920ed45608b0f01de0484529855f08f501e600187ad00f1021600187ad0af6080c0ce8833018201bc0358c1f198e003c1b5810a80ff000c08083a10389019600182410c1a1eb434f865304861cc401c830b0cd5016600182070a761eb43cc8599033a03cc5168b87026e17ea027c263064a2ae2020c61b0005006e01483a30a662b6c094804f1336253a003cb8b1001000e5d98003008202c4003800d80220d5a003c385000701644c2800d008202c44c58003105a01fc0038265131d001e00d800d00fe02c43d9898b0082000c0038371105a0f4c3d583770fda0f9c4c78239192e021436b86e5095a20044c187d30a0209341de8987019a226c0328ab114d6)) (q (ReplayFast.packedGroup 6 0x23400b84750072002c127804e8017000c187800b024101c60018479061e01c43c4878f013a04fc06b801b01de05640fa84b3066a158c0c782f70dd60bcc17581910cd503be1dd8c050c0225f206bc47900060ca41fa834707da0bdc177802d1676118c22981c2813b01c43c48479013a027c06b83c8801711e423a802d084e0bdc17a800b067e0b5206bc2ab00061e2418782af069e02bc11388ef06ea10b44c280d7083d02be0ff80ab805a0bda04fc30f05a61fbc15a8317061e0b4c3f78437056a0c1447782eb069e0bba04ec47900060fd41a383ed05ee0bbc0168b3b056901c623a801700e2023609f801b011a000c04e8159009e07d4127806f0f6d02761dd8d891365023600182e1044e0aac1ba80e3130901c600b8475061e1f3426f87a70072013c0048470809f0c3c0018259055e263c33a8017084e048411383c1015d00e63e6830f05a610dc47782e0802f0fd41884003802e117c001401b8f86250a001c017065e006c3e7806d01620c3c00183b28037005c00d81530261006e00b83b30aca0c3c567804d065e02a40368825105a0e041f88039016205dc4a2898f12de260c507801f035e12ac5f784690d76261c66d8cd50b6229342998cef15d60cec42a821a802f0e144c883b91322013c00b816b00e21c0c01c801b02ee0eec4a280eb0f321812038c039074614f41c082c30782093c1738de907fe087c0a48a7680a709f4191404f8f7a264400b838500721c0c027870300a602340bb8241007202c41dd879901d612fc4c78983095601c404e842d0872162c224407180721e6405881bb015601c423d409d80721e6407584bf00a60904058830f091a11ec26d823506de16443d38563106607cc0bd806b096602241b6822f05960bba046c0390a7a0b4c161814d0782093c26d800f01de087a029c241007202c418783a70652074c1fa8347013a0b1415e84db046a015413e8b8d0f4e0a4c0448c31001e031c06182b30395006e01c80530061005e1c289910772005c01c80b1003602341e4804f8776016201cc04f013e24543de838500720b24058804f00fe00e44a280f102ba06ec0c3818b08ce26cc23d8d890922136c11a895b0802352c215418b80720eec0c584a9009e1f3c058830f1a961e9c1b5847b001e16440d041878f9e02c418782c30782093c6f481bb02ba061c0c5c23508f5061e3d3836b045d03c6058807f128a1f3c273830f07020f5407884671366124420081211b120f0400783db1bd20dac28687a704523c22078c30f07aa0e040b587cf01620eec56081870f4e08a411a824902420a9c113800f130611ec1cb80f1039a12fa0c3c4db1bd208fc07cc28507820bb423d4039809e00e404fc45f013d02a603680b106e22002052c2270241027e18787cf07660cbc03680b10007163c2cf80030242106423d408586d60e2201cc9150f7a264401c804f070a1f3c058830f013e1b5c57f85650776021410180f901e2003c1398369050a0f04112855f05c6067a04fc3bb061e02c405483d5158220bc03f8599010a03c400783c11306251409080a5080210b404f40a987020b0c089815d0376093c2114039922a0e143de8039132101961b584d9031604bc67280a9019500e6058804f00fe01941dd80390dae037c0ae81bb15fe15944c781a1030e151421c847b14da136c0788505001e069c07f41878342013c3e7830f030e062c139418786d2061a0d0c13701f201e20c3c1bb01be04441428983060a2514590842d068900e61dd8065009e02c418783d5030e151421c80390342137407885090aca261c4c7831913050686560822f014b1f3c187800f02220a1405240398f9e02c418782af00722c3c148847b01e20f620c3c04f00ca061a0c5c0b1001e164407881e900f1061e18780b107aa2b0403f87cf07920abc1fd8135044e0f0410e8945025e260c1c6825b07e50206117812080cb1ef415883c8809f0204027804700ca245206cc02107e1019622f832f07e20e04032898f002a2b3c4ca83c301b1013e0278990827f0a244894081802e117c197806d0c6e0204113813f122905a60c38b74827f0cbc1c083f1016e250c4b98d8902630dc41d940b7941a036406d837081030cbc0368637061e0cbc0588121080204c433a808107020fc405b8913128625cc248897a816f0fc419783810802007c06c856506e202dc0d6890f122e247c25581af19b61a9206cc32f00da353a05bc56509fa13ec1b880db03ba0f943e68d54813f1a74022844a809f1fb4027408381b2263a027c017009e0b241c2404f92de0e1400b830f009e089c1dc8a0d07ea0f0412780cd07761c0c041898f013e053409f81a100f20d7405b847a829b0fd418780b104e604d41248229058e208c203409f9bd202c411a859107b2003c2a2817b04ee158a041c24f078237a405880bd070214340ae81bb0299013e00b83b905860f9c05883fb0776020c066891501f203c44c781ed19120134007820b128a260c02289ab009e30fc28f408385860c3c0c581ed0372020c04f816906ba088412481a7016f12342168915016e251204fc30f058606e42a2809f06ba13f4110c1e3037611ea041c2c301620f640418544837302c40dc8401088107b6161824101620f8c1d8811f130612ac055418b81620fec4c74169861e02c428385090492069c26c854e813f) (ReplayFast.packedGroup 6 0x261c265878700fa010404880870419024612f822b053501f620480e914a9019e29a81270e31010642c887b109207bc02184af066603ec04d86e900cd00e61c287bd00e6002c03e899105a620bc29f820307ce000c4c28063096600e41f382030006261403184b3025a263c18e8945130e1a6404f809102ba06ec174804108f5027e11782e501da20ca048c4cb0faa0c3c085823d0802321435f85b10fe631242fd40398b9600e2043c6db0e461d6203ec00b00e6264410183e70006003403dc12d02b22512039c3850016080c0068297132101c62aa817e807b01b4069880101a6000c187830b09260962005c00b007901be52d822708020482030c32f07662974185403d800600cc4c0400b80162b3c4b7803d1321013e060810a807b002c001804f009a0f9c0068575025a0eec1dc8703131e01c40bb8717128a09d406680e313062dd401e81cd0a22018c0ce88330a82028456f806f00c2059448a403d89562dd42f281ab007901c61dd857507721c0c4c7892f07ce04b4001894504ea033407480e3010e2454075806310660ba425982e500ea0b840f9878b037a11ea029c47d05a100f601e8435117e22ec43e876b00fa07aa01ecb291d4e00f40f881eb04c60c9443c8d7d1a860c1c1bf404f8006002c029804f12ea25f41dc8034809f002c006804f0f7a014c01a89cd1832058449080e30731014e120825d00a5013e3de804f013a060c36b898f152626442ba81f90ffa073407580e316ea245a027c329061e1fbc12e8991006b0eec43a81f8801b000c4c2400b806a00340054039809e00e2020c179033d00d64b7801f130e002c4168035009e007c19786d7013e263c4c18697095611a4059874305321d5c5758dd71bcd00d63d9800b013e20b403680d30082028c01a894312f602cc03889770b6e32f440085650632159c0c481c880e320b44bd8699016601b40698003061e1f340388973095601cc11383eb01d620042b2880706b62fbc5d2847b04b216c42dd80cd00f634cc195825b05421d743ad8b310086121c6f3407b8f9a08bc2708123012101ce25587cd0d32034c187812108020c8401340358272010404f882d07ce01b4069830f003e00d400d89cb0d3206bc05988010aca06b403989a907ca1c4c05281f10802010c1998cf7024101ce2b2869901a60d2c170822707d6201c23d86bb17ce1aca01ac13900821ecc04f882d07ce01b406987cd00e205dc22e8073076e20042b2892f035a00d403d81af046234cc1958a0d04be319407484d080f7034c03688010aca06b41db835b100e0c3c4a4847b09562dd416d871f042e01ec48882eb0cd2025a039c45d003e04e43d983e701a61fb4001830f0766009c2b28227125e283406680e701d203ac403835b04b201cc12783c10f9a2524007847b17de138409185b101230e2429680c70cc20664016c2df00f5009e03680d31002000c1878121005a124c213847f0716009c1fc83fd012212ca051c00b0082027c416806d01a61fb4051891312f6038c05980ab12ee3c545be40ab9286038c61f86990a2200e44b984ab15ea2c842488d1d15d6100c17f848b0789028e0058041013e20b400f80a3003604fc4e589ab0d3206bc3b780e3097630fc20940a38016000c02087b3013e20b41f3806d01a60c3c3e680390a8e05dc1af80a3076e20042b2880706b624bc05584010242089c23d8b49141a1aec48b891f121e00d40748403097a34ca055c56509e213dc4c784c901c6053c48b842d1cd5028e41680d300721f341d985650146089c1e0824f1692245c007891f17de13842d883890186149a051c3b30aca000c416817701a60c3c0908401005a13dc4c7838b05ea038c18e82eb056e245a020c09f00da034c001830f06520c441858227080202ac05188010aca124c35f8259008225da051c09f0652034c180830b061e07640078311044e1004055801f130e0c2c03680d300060c3c0518cd904b102ae055891301c60fa2055ce4d1229027e04f8021065d027e0018975003e20b44df805d07ce01b4069809f00e2269c34b84ab08d203644a581af100215945ba85e50b6a029401080aa814b12ac1878cdb15d611246918401014a2832055c7ed073e07c435d804319060d0c1e2409f800625d400f882d137e01741f3806d01a6246425d88010aca03644a58039035e269c6c48b7503ca07c2005c00b07090246093816280e3010401c40178802042a005c7bd001609cc0e3809f0016005c048851101e205dc4c789910006261405980708123000c19483f5068e0e9c1f68091057a00b423b82f0802f1f3429b8437002e1e3c08b409f801609cc001809f013a26444c28575125e047c48a896f128a1b4c2bf409f8f9a002c18782d30fde02ac04f81cf079102ae1fa834707da0bbc06086d108f5027600183f5068e02ac1f64017802e00e2005c7bd013a1ef400581c68123092c06b400b8016152423c847509be03bc06b851101e205dc4c7899100e3000c3ea841700e21b6c4b78945130611a40d7809081e3000c4c883bb01d619f44c240d780060ca41a383a701ad03be187853705a61fbc21b82b5151e0c5c093830513ca0a1c04440d787da0d9c213409d81be0f22005c00300160f9c4c8808d825a2612005c00b0dae000c4c880718faa23b44c2404f861e0b4c274400b8f7a11d4038878b002e))) (q (q (ReplayFast.packedGroup 6 0xde00483b9040600e401b81f900f500de01c8037129500e605880bd0a721664089850707ba141201bc003105e263c33f87b507ce0b243ea87271c5a20340da80370dae0cf201bc3f50172042c05e898480131ef4004402387461f440948c150a6e015c01188148013000c004803702720f9c125803d0072255c4be82a50d0e099c6228e7f042e06c4047804113d2045439083d114ea2284453809118ce13e2020c71f01be0d3c0c68771094235cc381403d8006002412580eb074600f41e4821102d600fe1ff833f051612ca01ec3a301d60d3c1ff8395183d00e60018037049603ac1f389450d0e018c18e814712de09d413383ae806f000c075803913820d9429e8799007a255c4f48687005a08c41958d330542099c01b897d074605b2016c0eb005900e61dc8038807b063405880bd0a7a1e6412b8363076900e60758985005b02c405e853d0f32091c10f84bf07b213741178220801326441dc802d0012264401a843f0aea24bc48a894501c6166c3fe8abd072208dc1158d7f030100d605c834707ea0e8415e8d6b04f6307c43a8514805b1ef400483e7005a26444b78033922a00c60058944805b26440018347051e1ed421f83e70aea07e401a896f122a073417c8de501c60a742f3811f0ffa32541c887171a5e065c6238b46804f000c3438040801300244c2401187ea02e40ae804e8017000c3da868713561dbc1338019188a39fc760821703622eb441e8843007e0794450829f06821cb41e84009801200444c8800b0772000c08380bd01620f04153834d03c6046c26d86d7131e25140138211046a0c6a013c00304122b22005c3b907b6002a012c0030f6a070435a8eb0801702f405883f7001615941ae8591004a0844006847b037608a420c8120804b000c3ea8aff0dae11ec4c381050b6e0d4464e898e8023000c00480bd016210fc008892112fa255c1af82670506273405a83f70b2203341ed8761054d00461dc80030f6a002405e80b10022041c4b783c1054e09c41af834d0a921b5c4c78945022a0e0a008c91507b6000c1fb896f128a0aac4c3826705050036082847a801702c428687a109b637a41ea80f502ba11ea004c9910772077c05c80b107ea0f4c136847b0b220f6c1bc4003800600242054003801200e4069832f001600340238011000601ca006c003130a039c187806f07d5002e01c832f00060024005802500da034c3e7830f082a00cc400801106ae32e42b2839f100e0b1c36a82cf059a0e6c0fd800d132a12ac2f285b105a209fc044806b033205f40648084801b000c4c2830f05a61fbc03089988013002c01c8009076e034c3e7830f065e0ecc2b2800d01ce13cc27b84c9080202041c44009807220b4005802500621f3c4128acf005a0024010817700da034c187898f128a08c41958d330542260c12d8043095635f4598875d0e561c8c20186d7188e381440040098016009401c802d01d620941d9800906b608bc197800b0746034c001830f004e04842a084271c86057a016c825159e20b4016802105a610fc3e7830f131e00f434c8d3304b619bc4048156807b00c44a2402d85a60e8c069830f065e0c2c170840d04a60f0410e806b00ae03b426640258006012c4c08915004a036c01683b70072002c41680030f9e24541978acf104a0ecc01e81dd0a8e15940a081030bce28e42d883e5153a14943d2866507e500b60058039004a0edc1a580d30f9e000c187832f104a0ecc206807115820e22012c0390016009401680d300fe20b40bb8003104a24541bb80510136038c118809d07d22cfc20489b0813b08c4116841b1692257c1c68361063e3a62028c9a712962bd44df402d904a20b4069807f122a000c1d98565100e0d6c004805106d203e2004c3b306b6201c197803d0f9e000c004836b08f6109c1c48255018a032405f83f31e320664331802c80a30144007824f08f609542008c2a80a3269c4a589bf001e11ec248824f08020952012c039159e002c01c80d300fe000c3e7882500a20274169806d004200941b4828501fe0ad4524842d09ca2bec4038b091299027606987cf06d613d41c482e109c60e3a012c00b0072000c412805105a620b4187898f01360cac34c800f030a0a8c12886d709d200943ae85431629026e069807f1289014616980d30f9e000c187832f07660c2c206856508022b041c484c909e2261201cc039070900c6018805b00a100e654980390016264407583e7001a04b41dc80f307ce018c184825280730e1401c899080832cfc118841a8073002c01c809b05920104381808d0019026e0058039001a0b240808703011b228c4c740399526000c02589810072080c4c88003001a0a5c03d408186d6020203dc04b00f5021e04681588083056c194831500fe03dc1d084390f2239541ac808680730e1401c800d00822642043c239014d01062ba800300960ee4020812d1306251448a804506a6056203ec185049e042a01cc9910006261416987d511da1b5c48a85750b36038c11380171579002e0058039008e002c01c882b00062094039c985131e04744c0404d81be02ba01cc991077600e2020caff0dae027201cc3850072002c1644039870a1ef44b780730016013401c800d13220d7c10183e700061f54096867d00c605dc18e8309096606944c78983128a05640d7813900ce) (ReplayFast.packedGroup 6 0x6e0128986801f02c4338400d8006002406f843b09b21f4400f801b06ba16440a7800d09fe0f54032800e803f1f4426c80df069e02c40838369003d006e00483db0035007e1e0840f0486044417b834910ea01ac2b08559183e022455481ca8037000c3e884d90876068403c800f02a22b04032812f19ca00342ae80ca8033002406e898f00320d544e083b9002d0066008800900520e844c7808306aa03dc3de800301620fd413281c501be0f1c09b805f064e378a008c9850006004400d80210012008c3a686b70006002441f8027003200d44a1401980061c9c41f8019003e2522013c0030e4e034c004813107661594507826d044e25bc0018019141a05a44a4402388ba0042010c985074e0084001806d065e04c4024834707ea0e2c11d82ef00ee230c0cd401f80061eec39382d90956377c3ad8b830dda1b7419684a51b41006e00180110036002441686b7131e008403080d300120cbc1d98a0f020a09b409a82270802007c4b989130922250a00fc003022a02dc487401b8022006c001806d01a6002422e801f12e6244c6ef81dd179a2dd200fc45d0042000c33f8727051e1eec00483e7076615944c184ab16ea1d6c0ed81d080370a3c008845d00061c9c008806d01a600241f3867f0072269c4ba8547123201742558ddf08d216b43ad86d7079620042b2839f16ea2fbc35d81e5188e1bb419b40119526000c00d813900221eec00483e71456007c4e089a712ea252c62282670032024c40583cd07961cb42b48579011e3924526401f80061eec0048a2b016204e41f3896f003e25144c381430125006e008801a803b0eec4d989211b12255a00dc003001228ac00d89b312fa248415289570ede26ac3978c451cfe099c5d6880b061a27f200dc96f07ce00ca008c0111309005e1fa898f01060132008ca9301ba004400180eb074e002421d801701061e64058881909b214cc1ef83d90a16053c0b380e5047a048c0ca821c802f263c1aa808301d60e9c4b78233077e2a1412d82bd07720fd2008c0dd1526263c04187bd00060d5400480df04ca0fd417b813705de01ac461805f057d0026004882500122b3c02080110036005c00e83b7004611bc4c2402380120cbc069802302521f4478c87a3081a2b0200ec0030cfe00a4004804300061c9c33f802902720f9c01383b2802f005c004401b8022006c0048acf005e0edc00e402f80060074020867f005e010e4a2803580061c9c025402f80060e9c02d80b901d60024566828d063a007402087270cfe1ed403680d3087e0b643ac875b0dae1b7437684a11002235c1f78565117210044c284f70d7e1dd40748431176a196200ec00300821c9c33f87b50272002421f83e704960ecc0308565005e039c66d8ba514b62ebc279801d0c3e339c3c082190b8e083c1358172805f000c393867f004f15944a28209172217ac2f2875b03561ac200dc0090022005e05e853d002e06fc12383b703c1005e3cc83710a0d0046004882500122b3c001801b00221eec1f3801706ee261c2db80410cfe32743bd87db0fba046457681b10432171c5f38eee802f006c008802f002e04fc546805c80370044017801b00060ddc02187bb07ce263c393867f05b2009c4c385b7055a2bb469c8119060606c41e787db0b1a1ddc450402780060024021898f076600d42b280271a7a08244a24027936e01bc48d401b8006004401783e70082005c39385b7193a04fc00d805d0cfe1dfc14a80468023144400b8915005e010401380fd076e009c00483b30aca01440088944804f000c3dd87270cfe0b643a6800900da034c013802101c6013c2b2857310021b5c56487950bc617740a08813036230f2027c0030cfe013a025c20906561d6a013c00901a60cbc1d9880706b60034206802700060cbc036839f001e0da40888331059d009e3e8806d01a6064a00bc02f0082000c39387bb087e19fc01380fd1836005c030857714b60edc5d28baf09e6035466d801d19ce1e046a9837d0cb609ac4a140179836002405c801112320edc52d832f07ea005a008c0b9001230141db8103065e09341d9801100fa1e843d1821302fe155c065402780061c9c02b8061004e243c08a8912804f002421f80e300de009c025894280df038c069832f07661594403835b0b3613dc1138401001a0482030c003129604544ba4057922a000c02380090e4e0084071804b12dd013e16e859a8097000c33f82b8808f02e4004824d07660044403800c8083010c4c7402f801201040218047005e000c4c7872709ce01b4069867f0096013c0998f1500060264028c00303ba3ba40fb85ea809f243c4a681dd147200842b283b28097000c33f8727015204cc4a2402f817a01b406984d9048a0fdc3e8858f0b3e003423d87a704aa00bc5604047808601041f380470096006e0018727003604fc08a89770b6e082440985e9172206a40f285c68097272c00f897a808f002412283f7019a02f45078c7f04a9010e41680088083002405c84e700da00841d98049049a163c0064039804204c201bc743112100264c883bb13220ee4004402d865612da004c003001200dc01c86870a7e080c1f3802d00820e8c4c28063063a12cc0688125070d01064b78009105e00dc01c82c9000604544c740398772092c4a240379322002401b83b9007200f610183e7010d)) (q (ReplayFast.packedGroup 5 0x3c84007824308f617141c98ec30f260eb2002c98f105e00060038acf0016001c0028001152608440b587bd001b000c07583a3007d000600680050016001c00f80030956002410883770e9a10ec4a28915132212445908b91011a10bc0008985130e13640088b55166e30fc0ea810310b614b445585b11c1e05ba008c003008a033c1b9813b071a39740a282610c2d0006000801316aa2cdc61f81d51d190016549800d0016001c00f87bd000612ac1d08029042205ac004843b07ea0d1c1ff81cd040221d42f58dbf050209ec01585650b621e94002805f0a4606842a3400b800e2b3c00680070016004400f800309560f9c4a28b9112de006c001401195261ef4008400b801a001c1f38017001612ac00c80031226243c5c8801b84ce39fc622869b02790066001867f002e00644be82a512ae1ca41338e7f13561dbc384401992de0f9c018400b80120f9c4d9891712e6002c4a4401795261ef400f8915000612ac1a383f5051e19fc3a6800907ce0064149808b040201ac17b86d702ba1d7417f801709820cdc05681d5036628a200cc96f000612ac1a383f5051e19fc3a683e70176261c11180190dae05740dd8757002e11ec38f85b1046a0b4200cc00304460bdc177806b00ea0c4c029827704d21bec23d4017800612ac33f8dbf040a1792008c003068e0fd41d380eb098e0a4c02a806b0576230c0ba400d974e001e001800d000e004433f80170032007c58d8002803304e41f383b30aca007c001867f0e4e12ac5f7875b0bd616ec04a80190d9e0cda00cc00305f60bf410a40178006004433f80171636007a00bc007001a004400f84ab002e2e5448a401780de2452008c45d001b03743de8007001a26441f383bb01c1003606e87bd000e139c006801f1322139c03d8915128a07345ec400d8012263c1aa8016800f261400880070006002421d85ab074611644c14007801a000c03680d308ba007c6ef86d7015224540ee8006801b261406e8011001a006400d80090fe1006e0018009087616ac1d184588033000c00483a3087616ac00c83bb1366126c4e640198006002421d85ab074604e407583c9069e0ffc1df83d7066a00644d9849b029500667588986801b1ef44c78019001200740018011003200245158945001a006c48a80030aca1eec0048021136627347848045085e2f745808a391a7a1aec5fd872f03aa128c01d402180060ddc3dd83e70faa339c00f8003130e10bc72b8024803f00244c1401b8012151406f834f01620ddc0d0800f020e0da41e0823f048604441ce81e308f601ac20083d9011203340d28915000600241f38c3f003626cc4e6804517b9) (q (ReplayFast.packedGroup 4 0x1c9c3da80090faa00444a4842f0c3e1ec4009c65f06f6250c1d1898c801f002c0008005001e05540018727122a004c4128003001226cc4be83a11319004e0018009021e1ec441289b2801f0ee4001800900161ed400083e7104a0014393867f001e255c4a4890f025610bc63b87b10346210432f810f021a181c181826f1122220c37488d6801f000c004800b000a1ed400088250cfe1c9c0078915136610bc3d888290cbe040c08783bf04b63bdc4be400f8016001400083bb000600243ea8c9d0b7e16f439387b50cfe04ac1df83e704061454007891312e610bc3d881a30cbe0424303830319e2171c04b8d62801f000c101872703f21f5433f800907ce00dc36d86e912d22dbc5f88983085e12bc0db400b800200140058987001e20944c883bb0006209429a8207002605c44ab897d098e0efc2d640138e9a0164103800907ce00444a580630612019c259401180061cf4263400b930e0004005800f904a1ef2005c00b00022094549400b8006000441280050e4e1d34101800b12ae1f540f385b1000e01ec4a540078406002429784d90b32001c20885fb06121312005c003104a1c9c00483e7068e001c00589211382038c53781e70c3e32b40da85c111c2225c1de400b868e080c1f380631309001e001843b016214bc26c85990822) (ReplayFast.packedGroup 3 0x1513020004164800103fa000c002800b051e000400481d70e9a1adc016800303ae045471683bf0776000c3a682070d0e0a3c004805912de003430280ed045e01a2002c00103fa000c004800b000e00143ea8c9d0b7e1ed4716811507ce260c2178dd113be171a003c00300161f540008005193a0eec1dc85b10e9a00f400389868017000c3da80010012002c00781d70e4e19fc0088017129210bc3d880131051005e0eb8003005219fc3da8009104a000c39389b312fa10bc3d8882906f6197a008c0010016003c1dc8207104a075c4c880030cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455375 : (runProg 6 (evenMask 217) (s2455375,get4 s2455375 0) p2455375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h29 h30 h44 h58 h60 h64 h90 h93 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2455375 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3209 u94 94),(R u1 Z5 1),(R u1 Z5 1)⟩,Z798,Z1712,(R u57 Z2493 57)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3495,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z954,(R u37 Z1907 37),Z2653⟩,⟨⟨(R Z492 u90 90),Z3825,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u7 Z1143 7),Z2158,Z2784⟩,⟨⟨Z653,(R (R Z4050 u29 29) u93 93),Z653,Z653⟩,(R (R Z1364 u28 28) u155 155),Z2348,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3293 128),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z854 65),Z1754,Z2548⟩,⟨⟨(R u71 Z363 71),Z3608,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z996 u28 28) u148 148),Z2011,Z2676⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,Z1186,Z2201,Z2807⟩,⟨⟨(R Z703 u94 94),Z4075,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1425,Z2373,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z159,Z3321,Z159,Z159⟩,Z887,Z1819,Z2583⟩,⟨⟨(R u65 Z424 65),Z3661,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1020,(R Z2058 u103 103),(R u37 Z2708 37)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z3980,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1212,(R Z2270 u124 124),Z2850⟩,⟨⟨(R u71 Z745 71),Z4138,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1558,(R Z2404 u39 39),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3386,(R Z190 u67 67),(R Z190 u67 67)⟩,Z921,Z1861,Z2626⟩,⟨⟨Z455,Z3752,Z455,Z455⟩,Z1109,(R u121 Z2106 121),Z2760⟩,⟨⟨Z591,Z4005,Z591,Z591⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2322 101),(R u128 Z2890 128)⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,Z1598,Z2444,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3227,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,Z1727,(R u57 Z2506 57)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3506,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z964 u67 67),(R u37 Z1913 37),Z2657⟩,⟨⟨Z497,Z3869,Z497,Z497⟩,(R u71 Z1158 71),Z2166,Z2791⟩,⟨⟨(R u30 Z668 30),(R (R Z4058 u29 29) u93 93),(R u30 Z668 30),(R u30 Z668 30)⟩,Z1372,Z2356,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3300 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z865,(R Z1761 u97 97),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),Z3613,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1000,Z2026,Z2683⟩,⟨⟨Z529,Z3963,Z529,Z529⟩,Z1194,Z2220,Z2813⟩,⟨⟨(R u7 Z713 7),Z4106,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1443 u90 90) u124 124),Z2377,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3325,(R Z163 u3 3),(R Z163 u3 3)⟩,Z902,(R (R Z1839 u44 44) u164 164),Z2590⟩,⟨⟨(R u65 Z431 65),Z3668,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1047 u5 5) u29 29),Z2064,(R Z2722 u181 181)⟩,⟨⟨Z573,Z3987,Z573,Z573⟩,Z1220,Z2276,(R Z2857 u103 103)⟩,⟨⟨(R u71 Z751 71),Z4142,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1563,Z2414,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z284,Z3424,Z284,Z284⟩,Z928,Z1868,Z2641⟩,⟨⟨(R u26 Z460 26),Z3757,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1118,Z2122,Z2767⟩,⟨⟨Z596,Z4013,Z596,Z596⟩,(R u121 Z1276 121),Z2332,(R u128 Z2899 128)⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,(R u30 Z1608 30),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3234 u64 64) u191 191),Z35,Z35⟩,(R u1 Z827 1),(R Z1734 u33 33),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z340 7),Z3548,(R u7 Z340 7),(R u7 Z340 7)⟩,Z971,(R u101 Z1935 101),(R u60 Z2661 60)⟩,⟨⟨Z505,Z3941,Z505,Z505⟩,(R u71 Z1169 71),Z2170,Z2795⟩,⟨⟨Z685,(R (R Z4063 u29 29) u93 93),Z685,Z685⟩,Z1384,Z2362,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3310 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z875 26),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z389 1),Z3637,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1005,Z2031,Z2692⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,Z1200,Z2251,(R Z2829 u39 39)⟩,⟨⟨(R u7 Z722 7),Z4110,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 (R u26 Z1512 26) 30),Z2382,Z2999⟩⟩,⟨⟨⟨Z182,Z3352,Z182,Z182⟩,(R Z911 u90 90),Z1847,Z2594⟩,⟨⟨Z444,Z3696,Z444,Z444⟩,(R (R Z1073 u69 69) u93 93),(R u57 Z2076 57),(R u101 Z2742 101)⟩,⟨⟨Z579,Z3993,Z579,Z579⟩,Z1224,(R Z2299 u173 173),Z2863⟩,⟨⟨Z762,Z4147,Z762,Z762⟩,(R Z1577 u29 29),Z2424,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z291,Z3443,Z291,Z291⟩,(R Z940 u3 3),(R u37 Z1885 37),Z2645⟩,⟨⟨Z473,Z3811,Z473,Z473⟩,Z1125,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2771⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z4035,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u30 (R u26 Z1294 26) 30),Z2339,Z2908⟩,⟨Z782,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2472,(R u30 Z3168 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u128 Z3245 128),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z845 65),Z1750,(R Z2537 u97 97)⟩,⟨⟨(R u7 Z344 7),Z3601,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1939 101),(R u60 Z2665 60)⟩,⟨⟨(R Z514 u3 3),Z3951,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1175 71),(R (R Z2193 u44 44) u171 171),Z2799⟩,⟨⟨(R Z699 u94 94),Z4071,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1390,Z2368,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z155,Z3317,Z155,Z155⟩,(R u26 Z879 26),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2578⟩,⟨⟨(R Z410 u137 137),Z3644,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1012,Z2052,(R Z2699 u124 124)⟩,⟨⟨Z546,Z3975,Z546,Z546⟩,Z1205,Z2260,Z2839⟩,⟨⟨(R u71 Z736 71),Z4133,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 (R u26 Z1518 26) 30),Z2389,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z186,Z3375,Z186,Z186⟩,(R Z916 u90 90),Z1853,(R Z2615 u179 179)⟩,⟨⟨Z451,Z3742,Z451,Z451⟩,(R u30 Z1087 30),(R u121 Z2093 121),Z2754⟩,⟨⟨Z586,Z3998,Z586,Z586⟩,Z1229,(R u101 Z2313 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,Z1586,(R Z2433 u103 103),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3470,(R Z296 u69 69),(R Z296 u69 69)⟩,Z947,(R u101 Z1901 101),(R u60 Z2649 60)⟩,⟨⟨Z484,Z3820,Z484,Z484⟩,Z1129,Z2145,Z2778⟩,⟨⟨Z629,Z4043,Z629,Z629⟩,Z1353,Z2343,(R u57 Z2922 57)⟩,⟨Z790,(R u128 Z1650 128),(R u128 Z2480 128),(R u128 Z3187 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,Z1723,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z320 71),Z3500,(R u71 Z320 71),(R u71 Z320 71)⟩,Z956,(R u37 Z1908 37),Z2654⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,(R u7 Z1146 7),Z2161,Z2786⟩,⟨⟨Z656,(R (R Z4053 u29 29) u93 93),Z656,Z656⟩,(R (R Z1365 u28 28) u155 155),Z2351,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3294 128),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z856 65),Z1755,Z2551⟩,⟨⟨(R u71 Z364 71),Z3610,(R u71 Z364 71),(R u71 Z364 71)⟩,Z997,Z2022,Z2677⟩,⟨⟨Z523,Z3959,Z523,Z523⟩,Z1187,Z2217,Z2808⟩,⟨⟨(R Z704 u94 94),Z4077,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1426,Z2374,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z160,Z3322,Z160,Z160⟩,Z891,Z1822,Z2586⟩,⟨⟨(R u65 Z427 65),Z3663,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1021,(R Z2059 u103 103),(R u37 Z2712 37)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z3982,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1213,(R Z2272 u124 124),(R Z2853 u103 103)⟩,⟨⟨(R u71 Z746 71),Z4139,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1559,(R Z2408 u39 39),(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z247,Z3388,Z247,Z247⟩,Z922,Z1865,Z2627⟩,⟨⟨(R u26 Z456 26),Z3753,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1112,(R u121 Z2109 121),Z2764⟩,⟨⟨Z593,Z4008,Z593,Z593⟩,(R u57 (R u26 Z1245 26) 57),Z2325,(R u128 Z2893 128)⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,(R Z1603 u93 93),Z2450,(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3231,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,Z1728,(R Z2511 u33 33)⟩,⟨⟨Z334,Z3519,Z334,Z334⟩,(R Z966 u67 67),(R u101 Z1932 101),(R u60 Z2658 60)⟩,⟨⟨Z499,Z3870,Z499,Z499⟩,(R u71 Z1161 71),Z2167,Z2792⟩,⟨⟨(R u30 Z671 30),(R (R Z4059 u29 29) u93 93),(R u30 Z671 30),(R u30 Z671 30)⟩,Z1378,Z2358,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 Z3304 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z866 26),(R Z1763 u97 97),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z3632,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1001,Z2028,Z2685⟩,⟨⟨Z531,(R (R Z3964 u29 29) u93 93),Z531,Z531⟩,Z1195,Z2221,Z2815⟩,⟨⟨(R u7 Z714 7),Z4107,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1444 u90 90) u124 124),Z2378,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3327,(R Z164 u3 3),(R Z164 u3 3)⟩,Z903,(R (R Z1842 u44 44) u164 164),Z2591⟩,⟨⟨Z436,Z3670,Z436,Z436⟩,Z1050,(R u57 Z2067 57),(R u101 Z2729 101)⟩,⟨⟨Z575,Z3990,Z575,Z575⟩,Z1221,(R u37 Z2278 37),(R Z2858 u103 103)⟩,⟨⟨Z754,Z4143,Z754,Z754⟩,Z1571,Z2415,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z287,Z3425,Z287,Z287⟩,Z932,Z1869,Z2642⟩,⟨⟨Z462,Z3769,Z462,Z462⟩,Z1121,Z2124,Z2768⟩,⟨⟨Z597,Z4015,Z597,Z597⟩,(R u121 Z1277 121),Z2333,(R u128 Z2902 128)⟩,⟨⟨Z779,Z4164,Z779,Z779⟩,(R u30 Z1609 30),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3155 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3235 u64 64) u191 191),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z833 u145 145),(R Z1735 u33 33),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z341 7),Z3550,(R u7 Z341 7),(R u7 Z341 7)⟩,Z973,(R u101 Z1936 101),(R u60 Z2662 60)⟩,⟨⟨Z506,Z3943,Z506,Z506⟩,(R u71 Z1171 71),Z2185,Z2796⟩,⟨⟨Z687,(R (R Z4064 u29 29) u93 93),Z687,Z687⟩,Z1385,Z2365,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R Z3311 u124 124) 128),(R u65 Z71 65),(R u65 Z71 65)⟩,Z876,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2568⟩,⟨⟨(R u1 Z392 1),Z3639,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1008,(R Z2033 u39 39),(R Z2694 u124 124)⟩,⟨⟨(R Z540 u67 67),Z3972,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1201,Z2253,(R Z2832 u39 39)⟩,⟨⟨(R u7 Z723 7),Z4112,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 (R u26 Z1513 26) 30),Z2383,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z183,Z3353,Z183,Z183⟩,(R Z912 u90 90),Z1848,Z2600⟩,⟨⟨(R u26 Z446 26),Z3701,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R Z1074 u69 69) u93 93),(R u57 Z2080 57),(R u101 Z2745 101)⟩,⟨⟨Z580,Z3994,Z580,Z580⟩,Z1225,(R u101 Z2304 101),Z2869⟩,⟨⟨Z764,Z4148,Z764,Z764⟩,(R Z1579 u29 29),Z2427,Z3105⟩⟩,⟨⟨⟨Z292,Z3445,Z292,Z292⟩,(R Z943 u3 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2646⟩,⟨⟨Z477,Z3813,Z477,Z477⟩,(R Z1126 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2772⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4038,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u30 (R u26 Z1305 26) 30),Z2340,(R u57 Z2919 57)⟩,⟨Z785,(R u128 Z1639 128),(R u128 Z2473 128),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u128 Z3246 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z847 65),Z1751,Z2541⟩,⟨⟨(R Z360 u136 136),Z3602,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1940 101),Z2666⟩,⟨⟨(R Z515 u3 3),Z3952,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1177,(R (R Z2194 u44 44) u171 171),Z2800⟩,⟨⟨Z700,Z4072,Z700,Z700⟩,Z1391,Z2370,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z156,Z3318,Z156,Z156⟩,Z880,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2579⟩,⟨⟨(R u65 Z415 65),Z3645,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1017,Z2055,Z2700⟩,⟨⟨Z547,Z3976,Z547,Z547⟩,Z1206,Z2262,Z2843⟩,⟨⟨(R u71 Z739 71),Z4134,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 (R u26 Z1519 26) 30),Z2392,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z187,Z3382,Z187,Z187⟩,Z917,Z1854,(R Z2616 u179 179)⟩,⟨⟨(R u26 Z452 26),Z3743,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u30 Z1091 30),(R u121 Z2096 121),Z2755⟩,⟨⟨Z587,Z4000,Z587,Z587⟩,Z1233,(R u101 Z2316 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z770,Z4153,Z770,Z770⟩,Z1588,Z2435,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3471,(R u7 Z304 7),(R u7 Z304 7)⟩,Z948,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2650⟩,⟨⟨(R Z487 u90 90),Z3821,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u7 Z1135 7),Z2148,Z2780⟩,⟨⟨Z632,Z4046,Z632,Z632⟩,Z1358,Z2344,(R u57 Z2923 57)⟩,⟨Z795,(R u128 Z1651 128),Z2483,(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3225,(R u1 Z15 1),(R u1 Z15 1)⟩,Z801,Z1724,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z321 71),Z3501,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,(R u37 Z1910 37),(R u60 Z2655 60)⟩,⟨⟨Z494,Z3866,Z494,Z494⟩,(R u7 Z1148 7),Z2164,Z2788⟩,⟨⟨(R u30 Z658 30),(R (R Z4056 u29 29) u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,(R (R Z1366 u28 28) u155 155),Z2353,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3298 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z859,Z1758,Z2554⟩,⟨⟨(R u71 Z365 71),Z3611,(R u71 Z365 71),(R u71 Z365 71)⟩,Z998,Z2023,Z2679⟩,⟨⟨Z525,Z3960,Z525,Z525⟩,Z1189,Z2218,Z2810⟩,⟨⟨Z705,Z4078,Z705,Z705⟩,Z1428,Z2375,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z161,Z3323,Z161,Z161⟩,Z894,Z1825,Z2588⟩,⟨⟨(R u65 Z428 65),Z3665,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1022,(R Z2060 u103 103),(R u37 Z2714 37)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z3983 u29 29) u93 93),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1215,(R Z2274 u124 124),(R Z2855 u103 103)⟩,⟨⟨(R u71 Z748 71),Z4140,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1560,Z2409,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z264,Z3390,Z264,Z264⟩,Z924,Z1866,Z2630⟩,⟨⟨(R u26 Z457 26),Z3754,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1114,(R Z2112 u97 97),Z2765⟩,⟨⟨Z594,Z4009,Z594,Z594⟩,(R u57 Z1250 57),Z2329,(R u128 Z2894 128)⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,(R Z1605 u93 93),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3232 u64 64) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),Z1729,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z335 7),Z3524,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z969 u67 67),(R u101 Z1933 101),Z2659⟩,⟨⟨Z500,Z3939,Z500,Z500⟩,(R u71 Z1163 71),Z2168,Z2793⟩,⟨⟨(R Z674 u142 142),(R (R Z4060 u29 29) u93 93),(R Z674 u142 142),(R Z674 u142 142)⟩,Z1379,Z2359,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3305 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z868,Z1765,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z386,Z3633,Z386,Z386⟩,Z1002,Z2029,Z2686⟩,⟨⟨Z532,Z3965,Z532,Z532⟩,Z1198,Z2222,Z2817⟩,⟨⟨(R u7 Z716 7),Z4108,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1446 u90 90) u124 124),Z2380,(R u121 Z2980 121)⟩⟩,⟨⟨⟨Z179,Z3328,Z179,Z179⟩,Z906,(R (R Z1843 u44 44) u164 164),Z2592⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,Z1053,(R u57 Z2070 57),(R u101 Z2732 101)⟩,⟨⟨Z576,Z3991,Z576,Z576⟩,Z1222,(R u37 Z2281 37),Z2859⟩,⟨⟨Z758,Z4145,Z758,Z758⟩,Z1572,Z2420,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z288,Z3427,Z288,Z288⟩,Z935,Z1870,Z2643⟩,⟨⟨Z467,Z3774,Z467,Z467⟩,(R Z1123 u94 94),Z2126,Z2769⟩,⟨⟨Z598,Z4016,Z598,Z598⟩,(R (R Z1282 u90 90) u93 93),Z2335,(R u128 Z2903 128)⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,Z1614,Z2463,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3236 u64 64) u191 191),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),(R Z1737 u33 33),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z342 7),Z3551,(R u7 Z342 7),(R u7 Z342 7)⟩,Z976,(R u101 Z1937 101),Z2663⟩,⟨⟨Z509,(R (R Z3944 u29 29) u93 93),Z509,Z509⟩,(R u71 Z1172 71),Z2188,Z2797⟩,⟨⟨Z693,Z4067,Z693,Z693⟩,Z1388,Z2366,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z87,(R u128 (R Z3313 u124 124) 128),Z87,Z87⟩,Z877,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2570⟩,⟨⟨(R u1 Z401 1),Z3641,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1009,(R Z2034 u39 39),(R Z2695 u124 124)⟩,⟨⟨(R Z541 u67 67),Z3973,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1202,Z2256,Z2833⟩,⟨⟨(R u7 Z725 7),Z4113,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1514 30),Z2385,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z184,Z3355,Z184,Z184⟩,(R Z914 u90 90),Z1851,Z2606⟩,⟨⟨Z447,Z3703,Z447,Z447⟩,(R (R Z1075 u69 69) u93 93),(R u57 Z2083 57),Z2748⟩,⟨⟨Z581,Z3995,Z581,Z581⟩,Z1226,(R u101 Z2307 101),Z2875⟩,⟨⟨Z765,Z4149,Z765,Z765⟩,Z1584,(R Z2430 u103 103),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z293,Z3446,Z293,Z293⟩,Z944,(R u101 Z1891 101),Z2647⟩,⟨⟨Z479,Z3816,Z479,Z479⟩,(R Z1127 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2776⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4041,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2341,(R u57 Z2920 57)⟩,⟨Z787,(R u128 Z1641 128),(R u128 Z2475 128),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3263,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),Z1752,Z2545⟩,⟨⟨(R u71 Z361 71),Z3603,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1941 101),(R u60 Z2667 60)⟩,⟨⟨(R Z519 u3 3),Z3954,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1182,(R (R Z2195 u44 44) u171 171),Z2802⟩,⟨⟨(R Z701 u94 94),Z4073,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1392,Z2371,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z157,Z3319,Z157,Z157⟩,(R u26 Z882 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2580⟩,⟨⟨(R u65 Z418 65),Z3647,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1018,Z2056,(R u37 Z2703 37)⟩,⟨⟨Z548,Z3978,Z548,Z548⟩,Z1209,Z2264,Z2845⟩,⟨⟨(R u71 Z740 71),Z4135,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 (R Z1524 u29 29) 30),Z2394,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3384,(R Z188 u67 67),(R Z188 u67 67)⟩,Z918,Z1857,(R Z2618 u179 179)⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,(R u30 Z1094 30),(R u121 Z2100 121),Z2757⟩,⟨⟨Z588,(R (R Z4001 u29 29) u93 93),Z588,Z588⟩,Z1235,(R u101 Z2317 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z771,Z4154,Z771,Z771⟩,Z1589,Z2437,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3475,(R u7 Z305 7),(R u7 Z305 7)⟩,Z950,Z1905,Z2651⟩,⟨⟨(R Z489 u90 90),Z3823,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u7 Z1137 7),Z2154,Z2781⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4048,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1362 u28 28) u155 155),Z2345,(R u57 Z2924 57)⟩,⟨Z796,(R u128 Z1652 128),Z2488,(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3226,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z803,Z1726,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z330 71),Z3505,(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,(R u37 Z1911 37),(R u60 Z2656 60)⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,(R u7 Z1149 7),Z2165,Z2790⟩,⟨⟨(R u30 Z664 30),(R (R Z4057 u29 29) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1368,Z2354,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3299 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z864,(R Z1760 u97 97),Z2560⟩,⟨⟨(R u71 Z366 71),Z3612,(R u71 Z366 71),(R u71 Z366 71)⟩,Z999,Z2025,Z2680⟩,⟨⟨Z526,Z3961,Z526,Z526⟩,Z1191,Z2219,Z2811⟩,⟨⟨(R u7 Z710 7),Z4105,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1437,Z2376,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3324,(R Z162 u3 3),(R Z162 u3 3)⟩,Z897,Z1831,Z2589⟩,⟨⟨(R u65 Z430 65),Z3666,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1044 u5 5) u29 29),(R Z2061 u103 103),(R u37 Z2716 37)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z3984,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1219,(R Z2275 u124 124),(R Z2856 u103 103)⟩,⟨⟨(R u71 Z749 71),Z4141,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1562,Z2412,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3413,(R Z272 u5 5),(R Z272 u5 5)⟩,Z926,Z1867,Z2639⟩,⟨⟨(R u26 Z459 26),Z3756,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1115,Z2117,Z2766⟩,⟨⟨Z595,Z4011,Z595,Z595⟩,(R u57 Z1251 57),Z2330,(R u128 Z2896 128)⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z3233 u64 64) u191 191),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u1 Z821 1),Z1732,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z339 7),Z3545,(R u7 Z339 7),(R u7 Z339 7)⟩,Z970,(R u101 Z1934 101),Z2660⟩,⟨⟨Z503,Z3940,Z503,Z503⟩,(R u71 Z1167 71),Z2169,Z2794⟩,⟨⟨Z680,(R (R Z4061 u29 29) u93 93),Z680,Z680⟩,Z1381,Z2361,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 Z3306 128),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z873 26),Z1773,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z387,Z3635,Z387,Z387⟩,Z1003,Z2030,Z2689⟩,⟨⟨Z535,Z3968,Z535,Z535⟩,Z1199,Z2250,Z2824⟩,⟨⟨(R u7 Z720 7),Z4109,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 (R u26 Z1511 26) 30),Z2381,(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨Z181,Z3351,Z181,Z181⟩,Z909,(R (R Z1844 u44 44) u164 164),Z2593⟩,⟨⟨(R u26 Z443 26),Z3691,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1056,(R u57 Z2074 57),(R u101 Z2736 101)⟩,⟨⟨Z577,Z3992,Z577,Z577⟩,Z1223,(R u37 Z2290 37),Z2862⟩,⟨⟨Z759,Z4146,Z759,Z759⟩,(R Z1574 u29 29),Z2421,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z290,Z3430,Z290,Z290⟩,(R Z938 u3 3),(R u37 Z1876 37),Z2644⟩,⟨⟨Z470,Z3810,Z470,Z470⟩,(R Z1124 u94 94),Z2135,Z2770⟩,⟨⟨Z599,(R (R Z4034 u29 29) u93 93),Z599,Z599⟩,(R u30 (R u26 Z1293 26) 30),Z2336,(R u128 Z2905 128)⟩,⟨Z781,(R u30 Z1620 30),(R u128 Z2464 128),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u128 Z3240 128),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z843 65),Z1749,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z343 7),Z3599,(R u7 Z343 7),(R u7 Z343 7)⟩,Z982,(R u101 Z1938 101),(R u60 Z2664 60)⟩,⟨⟨Z512,Z3948,Z512,Z512⟩,(R u71 Z1174 71),(R (R Z2191 u44 44) u171 171),Z2798⟩,⟨⟨Z696,Z4070,Z696,Z696⟩,Z1389,Z2367,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z141,(R u128 (R Z3315 u124 124) 128),Z141,Z141⟩,(R u26 Z878 26),Z1799,Z2573⟩,⟨⟨(R u1 Z402 1),Z3642,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1011,Z2049,(R Z2698 u124 124)⟩,⟨⟨(R Z545 u67 67),Z3974,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1203,Z2258,Z2837⟩,⟨⟨(R Z728 u143 143),Z4132,(R Z728 u143 143),(R Z728 u143 143)⟩,(R u30 (R u26 Z1517 26) 30),Z2388,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z185,Z3359,Z185,Z185⟩,(R Z915 u90 90),Z1852,Z2613⟩,⟨⟨(R u26 Z450 26),Z3706,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1076,(R Z2086 u33 33),Z2753⟩,⟨⟨Z582,Z3997,Z582,Z582⟩,Z1227,(R u101 Z2311 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z768,Z4151,Z768,Z768⟩,Z1585,(R Z2432 u103 103),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3469,(R Z295 u69 69),(R Z295 u69 69)⟩,Z945,(R u101 Z1892 101),Z2648⟩,⟨⟨Z481,Z3817,Z481,Z481⟩,(R Z1128 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2777⟩,⟨⟨Z626,Z4042,Z626,Z626⟩,Z1341,Z2342,(R u57 Z2921 57)⟩,⟨Z788,(R u128 Z1642 128),(R u128 Z2478 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R u128 Z3292 128),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z853 65),Z1753,Z2547⟩,⟨⟨(R u71 Z362 71),Z3604,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z995 u28 28) u148 148),Z1957,Z2674⟩,⟨⟨Z520,Z3956,Z520,Z520⟩,Z1183,Z2198,Z2806⟩,⟨⟨(R Z702 u94 94),Z4074,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1393,Z2372,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z158,Z3320,Z158,Z158⟩,(R u26 Z884 26),Z1818,Z2582⟩,⟨⟨(R u65 Z422 65),Z3651,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1019,Z2057,(R u37 Z2706 37)⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,Z1210,Z2267,Z2847⟩,⟨⟨(R u71 Z742 71),Z4136,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1553,Z2401,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3385,(R Z189 u67 67),(R Z189 u67 67)⟩,Z919,Z1860,(R Z2619 u179 179)⟩,⟨⟨(R u26 Z454 26),Z3749,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1108,(R u121 Z2102 121),Z2758⟩,⟨⟨Z589,Z4002,Z589,Z589⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2320 101),(R u128 Z2887 128)⟩,⟨⟨Z773,Z4156,Z773,Z773⟩,Z1597,Z2439,(R Z3129 u29 29)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3488,(R u7 Z314 7),(R u7 Z314 7)⟩,Z952,(R u37 Z1906 37),(R u60 Z2652 60)⟩,⟨⟨(R Z490 u90 90),Z3824,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1139 7),Z2156,Z2783⟩,⟨⟨Z652,Z4049,Z652,Z652⟩,(R (R Z1363 u28 28) u155 155),Z2346,(R u57 Z2925 57)⟩,⟨Z797,(R Z1653 u94 94),(R u57 Z2490 57),Z3201⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455375 ok2455375)
