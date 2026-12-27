import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2459237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 102815948431523) (lf 102157552558725185994768402) (lf 62129722499121)) (node (node (lf 647215) (lf 15435874368) (lf 647215) (lf 647215)) (lf 12550824083) (lf 53332555767837) (lf 17181941996)) (node (node (lf 17593863946260) (lf 126459138850916) (lf 17593863946260) (lf 17593863946260)) (lf 565315) (lf 1876069) (lf 3178789)) (node (lf 87046201075363972919820304) (lf 8560262142083443769480) (lf 15772442795) (lf 10469212167))) (node (node (node (lf 872488965) (lf 117659287601196) (lf 872488965) (lf 872488965)) (lf 130303739125901) (lf 50583239688212) (lf 9445818464106941382832)) (node (node (lf 5435957257) (lf 16107724912) (lf 5435957257) (lf 5435957257)) (lf 8254906427) (lf 53332690001951) (lf 140203773386943)) (node (lf 837756402579759250) (lf 97926090784102505085681668) (lf 61029942616135) (lf 3244349)) (node (lf 15235113123) (lf 1925339) (lf 110016382146554406048989228) (lf 1695879))) (node (node (node (lf 319495) (lf 14362001462) (lf 319495) (lf 319495)) (lf 11745452199) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 5570207763) (lf 14362992726) (lf 5570207763) (lf 5570207763)) (lf 1423205656265441308) (lf 1843297) (lf 3195139)) (node (lf 4228128799) (lf 8412670172895966150788) (lf 62129454243941) (lf 3244363)) (node (lf 15369281669) (lf 647239) (lf 130307497500845) (lf 17046683655))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (lf 11216124826914795126800) (lf 6241869907) (lf 17114783959)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 9445746397715736690848) (lf 3260687)) (node (lf 14966841503) (lf 468418346611163204) (lf 132506789388489) (lf 3277151)) (node (lf 1450149) (lf 101553310987325458780586000) (lf 110621361578709332567638062) (lf 15435874328)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469965852) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 14698602707) (lf 508967238012370992)) (node (node (lf 1433745) (lf 17046683712) (lf 1433745) (lf 1433745)) (lf 34638307680279) (lf 68725718556749) (lf 2089087)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 1614019) (lf 468429893160960036) (lf 3211559)) (node (lf 1335331) (lf 876621) (lf 62129722712109) (lf 442375))) (node (node (node (lf 4630618117) (lf 131952938975276) (lf 4630618117) (lf 4630618117)) (lf 1062946280693907596) (lf 118761551708356) (lf 974931)) (node (node (lf 2951695242168969035784) (lf 16913031292) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 102816283967642) (lf 69825364418591) (lf 1153061708313116862)) (node (lf 18143888236565) (lf 125907840344261) (lf 61029808136231) (lf 3277119)) (node (lf 55528357404677) (lf 6241787981) (lf 132507057873069) (lf 14362402902))) (node (node (node (lf 1368199) (lf 16107044918) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 9076798002144061472918) (lf 2023543)) (node (node (lf 3025491222364862709779) (lf 15436734566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35738356244527) (lf 53332622934096) (lf 3285391)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3178833)) (node (lf 15369281669) (lf 1695943) (lf 9298226494919463764140) (lf 442392))) (node (node (node (lf 95118293082253) (lf 12483231802) (lf 95118293082253) (lf 95118293082253)) (lf 16174686381) (lf 6376087579) (lf 8389615723)) (node (node (lf 47830836387863) (lf 139652204838996) (lf 47830836387863) (lf 47830836387863)) (lf 96114251522628260181950494) (lf 7181475939) (lf 3195157)) (node (lf 35736342749209) (lf 468418346611146760) (lf 1925227) (lf 3309933)) (node (lf 1908913) (lf 123709085556881) (lf 140203907735783) (lf 17046683672)))) (node (node (node (node (lf 1597573) (lf 102266124582956) (lf 1597573) (lf 1597573)) (lf 3288703019) (lf 1744981) (lf 141303419363537)) (node (node (lf 1695903) (lf 14362001475) (lf 1695903) (lf 1695903)) (lf 279253416822489110) (lf 105181121531399715726917660) (lf 572024230805094494)) (node (node (lf 87421711769747) (lf 16107110512) (lf 87421711769747) (lf 87421711769747)) (lf 1613893) (lf 130307766132933) (lf 3326247)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 62129722662989) (lf 524295))) (node (node (node (lf 13221568645) (lf 12482723894) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 52232641470535) (lf 1007667)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 3959791645) (lf 123710025195735) (lf 141304358904033)) (node (lf 88521223397517) (lf 125907571875973) (lf 131407143526599) (lf 3227973)) (node (lf 15369281699) (lf 7315496973) (lf 139104396091621) (lf 15301927012))) (node (node (node (lf 40133315338245) (lf 12482773050) (lf 40133315338245) (lf 40133315338245)) (lf 35737416622125) (lf 123709622509769) (lf 8121147447)) (node (node (lf 945853788618670227) (lf 1695864) (lf 945853788618670227) (lf 945853788618670227)) (lf 35738356211743) (lf 141302345490649) (lf 3178761)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 66527500738633) (lf 3227987)) (node (lf 10846928735012479320070) (lf 53331750395977) (lf 62129856929839) (lf 1597464))) (node (node (node (lf 112711552835717) (lf 1597504) (lf 112711552835717) (lf 112711552835717)) (lf 3691405347) (lf 122060489244826) (lf 8523833435)) (node (node (lf 84023517438318590189256710) (lf 14362280022) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139650796044462) (lf 7181459491) (lf 3227927)) (node (lf 53328528777241) (lf 119310502125705) (lf 7449960547) (lf 3285391)) (node (lf 32438613270563) (lf 132506252353681) (lf 140203773452463) (lf 10469507100)))) (node (node (node (node (lf 1597587) (lf 109962706092076) (lf 1597587) (lf 1597587)) (lf 3020201997) (lf 51132995510293) (lf 141303419347121)) (node (node (lf 1140957193) (lf 15301640259) (lf 1140957193) (lf 1140957193)) (lf 531458844581478422) (lf 53332690034775) (lf 572022031244836926)) (node (node (lf 120409073885339) (lf 17046683768) (lf 120409073885339) (lf 120409073885339)) (lf 46734143692805) (lf 1044961022799544484) (lf 3309873)) (node (lf 11476967587) (lf 1794255) (lf 62129722466349) (lf 1597575))) (node (node (node (lf 882795696314450053) (lf 13422362678) (lf 882795696314450053) (lf 882795696314450053)) (lf 7449600047) (lf 531476438915366934) (lf 549504032302579762)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (lf 8389140525) (lf 140202699612375) (lf 141304291786976)) (node (lf 10537353356) (lf 8412670172896167502018) (lf 9076843046387410583718) (lf 3293511)) (node (lf 11611185285) (lf 13758931085) (lf 139104396091565) (lf 983047))) (node (node (node (lf 9740205138888510980100) (lf 12482895930) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446957) (lf 123159866687688) (lf 7986798679)) (node (node (lf 46731190542357) (lf 17047347326) (lf 46731190542357) (lf 46731190542357)) (lf 34638576148527) (lf 1153045214564909264) (lf 3178765)) (node (lf 10671579287) (lf 40136939708425) (lf 15638257893) (lf 3244381)) (node (lf 15503515811) (lf 62128917192777) (lf 69826438324327) (lf 14227767320))) (node (node (node (lf 253969) (lf 14227767360) (lf 253969) (lf 253969)) (lf 1532083) (lf 68725718605909) (lf 2072701)) (node (node (lf 18143619768341) (lf 131956428636256) (lf 18143619768341) (lf 18143619768341)) (lf 4362592289) (lf 15369789603) (lf 3244315)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 16040960235) (lf 3187075)) (node (lf 10994520702001000833058) (lf 6107603027) (lf 1974385) (lf 10469629980))))) (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 129204227498147) (lf 14430150867) (lf 62129454063665)) (node (node (lf 9961593105864873607174) (lf 16107044928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466533) (lf 68725987057741) (lf 17181941996)) (node (node (lf 13745371906056) (lf 131956697071716) (lf 13745371906056) (lf 13745371906056)) (lf 581699) (lf 59930162274341) (lf 3227941)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 1071986469458690218) (lf 10470088732))) (node (node (node (lf 1409359877) (lf 123156845821996) (lf 1409359877) (lf 1409359877)) (lf 130303739076749) (lf 119311307530437) (lf 9445818463007429755056)) (node (node (lf 3288604689) (lf 983107) (lf 3288604689) (lf 3288604689)) (lf 4501284809600976371738) (lf 69825498701855) (lf 1153061708850118878)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 61029942616103) (lf 3277117)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 110016824881924623630434348) (lf 14227767303))) (node (node (node (lf 581639) (lf 15033172022) (lf 581639) (lf 581639)) (lf 12819226795) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 1812127763) (lf 15033172047) (lf 1812127763) (lf 1812127763)) (lf 1423205655862673436) (lf 53332690051153) (lf 3227907)) (node (lf 6375612447) (lf 1630279) (lf 66527500755045) (lf 3260747)) (node (lf 11611185285) (lf 778319) (lf 139104127393965) (lf 17046757502))) (node (node (node (lf 9887797112474236461060) (lf 125356808634426) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702701) (lf 8255152219) (lf 16577781975)) (node (node (lf 30238247673875) (lf 131955623329876) (lf 30238247673875) (lf 30238247673875)) (lf 69823216672815) (lf 1153045214162190496) (lf 3293455)) (node (lf 1318945) (lf 360328107062231048) (lf 16175145189) (lf 3318163)) (node (lf 1351817) (lf 101553901283135817486237712) (lf 110621361574202983892762670) (lf 16107044888)))) (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 14430134419) (lf 508966138500743216)) (node (node (lf 1302663) (lf 1597519) (lf 1302663) (lf 1302663)) (lf 30239992635415) (lf 51132995575837) (lf 69827243663455)) (node (node (lf 50031738724379) (lf 131956831289446) (lf 50031738724379) (lf 50031738724379)) (lf 1630403) (lf 486444291670442020) (lf 3227943)) (node (lf 2617548835) (lf 745551) (lf 68726792478821) (lf 1105974))) (node (node (node (lf 2483200005) (lf 11543707692) (lf 2483200005) (lf 2483200005)) (lf 1062946280693858444) (lf 14295908548) (lf 974899)) (node (node (lf 10805715085) (lf 17046683715) (lf 10805715085) (lf 10805715085)) (lf 4362559533) (lf 105784551419033653416149022) (lf 1148553160883421374)) (node (lf 2214830101) (lf 112713432342661) (lf 4353927054535982596166) (lf 3350935)) (node (lf 1315075282931302404) (lf 7315529805) (lf 139104127639781) (lf 15033171975))) (node (node (node (lf 1630343) (lf 983094) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 9076798001593970114710) (lf 8523817079)) (node (node (lf 10403111059) (lf 16107044943) (lf 10403111059) (lf 10403111059)) (lf 35738356244511) (lf 53332622934048) (lf 3293443)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 66527500755017) (lf 3211601)) (node (lf 1368103) (lf 1827023) (lf 1957999) (lf 12482723864))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 16174686353) (lf 4501428942933745877018) (lf 8389615707)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 140200551866543) (lf 6778806307) (lf 3227925)) (node (lf 53328528793625) (lf 114912455614661) (lf 7449976939) (lf 3162479)) (node (lf 1908873) (lf 132506252353737) (lf 132507192058031) (lf 94568469331996)))) (node (node (node (node (lf 1204359) (lf 11543248940) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 51132995625029) (lf 141303419363505)) (node (node (lf 1695919) (lf 14362894422) (lf 1695919) (lf 1695919)) (lf 531458844581576742) (lf 105181121517887267174711324) (lf 572024230805094462)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 55530505183301) (lf 130307497435301) (lf 3309867)) (node (lf 3422871587) (lf 1695949) (lf 62129722662957) (lf 1105984))) (node (node (node (lf 11074117765) (lf 524342) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 47834326425623) (lf 811091)) (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (lf 8389091373) (lf 140202833862875) (lf 141304224686305)) (node (lf 87971467575436) (lf 125908377247941) (lf 9076870068535266394310) (lf 3211591)) (node (lf 11611185315) (lf 14027432133) (lf 132507057823949) (lf 15436144742))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (lf 62125695688749) (lf 123709622493385) (lf 8523800679)) (node (node (lf 15944596496403) (lf 16912449615) (lf 15944596496403) (lf 15944596496403)) (lf 69823350956087) (lf 123710025179297) (lf 3211529)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 66528037642313) (lf 3342675)) (node (lf 10847144907794593103878) (lf 62127843418185) (lf 69826572574823) (lf 13422362648))) (node (node (node (lf 112711552966797) (lf 13422362688) (lf 112711552966797) (lf 112711552966797)) (lf 3691405331) (lf 53332555817045) (lf 8523833403)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139650796044446) (lf 106993846205060452603936802) (lf 3277079)) (node (lf 53328528777233) (lf 119311039013061) (lf 8255299691) (lf 3309935)) (node (lf 58826892337187) (lf 8265082710607389065360) (lf 8855513644349823500462) (lf 10469531676)))) (node (node (node (node (lf 1597603) (lf 11543371820) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 50583239802948) (lf 9445818464107210014928)) (node (node (lf 5435957261) (lf 15302418532) (lf 5435957261) (lf 5435957261)) (lf 1531963) (lf 69825498701915) (lf 141304358953151)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (lf 55530236715013) (lf 1062975421309026468) (lf 3326257)) (node (lf 11476983971) (lf 1925327) (lf 68726792429645) (lf 13422362631))) (node (node (node (lf 1105927) (lf 647222) (lf 1105927) (lf 1105927)) (lf 11879702699) (lf 531472590289027094) (lf 2023651)) (node (node (lf 1543675923) (lf 14227767375) (lf 1543675923) (lf 1543675923)) (lf 8389140509) (lf 140202699579551) (lf 141304157569248)) (node (lf 10738704524) (lf 7822338331541218279556) (lf 9076870068535266164902) (lf 3342663)) (node (lf 15369347237) (lf 15906480269) (lf 132507057627309) (lf 1106040))) (node (node (node (lf 9731907717) (lf 13893058618) (lf 9731907717) (lf 9731907717)) (lf 62125695672337) (lf 123159866671304) (lf 7986798647)) (node (node (lf 46730922074117) (lf 117661971955796) (lf 46730922074117) (lf 46730922074117)) (lf 34638576148511) (lf 1013431976446263456) (lf 3162383)) (node (lf 12819095707) (lf 44535120453641) (lf 132506789404873) (lf 3277149)) (node (lf 15503581351) (lf 53331750363153) (lf 69826438324271) (lf 14362001432))) (node (node (node (lf 647185) (lf 14362001472) (lf 647185) (lf 647185)) (lf 1466531) (lf 51133398294557) (lf 68727732019293)) (node (node (lf 13745439023113) (lf 15033368672) (lf 13745439023113) (lf 13745439023113)) (lf 4362477601) (lf 15772475619) (lf 3277083)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 15906726115) (lf 3219847)) (node (lf 10994736874783114616866) (lf 5704933395) (lf 62129856946257) (lf 13892812828))))) (node (node (node (node (node (lf 286725) (lf 126454307012636) (lf 286725) (lf 286725)) (lf 129205167038635) (lf 14698586323) (lf 508967238281003088)) (node (node (lf 1187975) (lf 983104) (lf 1187975) (lf 1187975)) (lf 1458340) (lf 53332555702301) (lf 2097405)) (node (node (lf 17593863946248) (lf 15301804132) (lf 17593863946248) (lf 17593863946248)) (lf 680003) (lf 486445941139456068) (lf 3309861)) (node (lf 123705863938193) (lf 647245) (lf 1941613) (lf 11543085063))) (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 792728653582860428) (lf 118761551708356) (lf 1007735)) (node (node (lf 5436088337) (lf 1597560) (lf 5436088337) (lf 5436088337)) (lf 104466155454634) (lf 69825364451415) (lf 1153061708850118846)) (node (lf 981886983952621714) (lf 97926681115943859833552900) (lf 61029808365639) (lf 3326269)) (node (lf 1351717) (lf 1679437) (lf 132507057873125) (lf 14228185172))) (node (node (node (lf 1122439) (lf 15301640246) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 3422740499) (lf 15301640271) (lf 3422740499) (lf 3422740499)) (lf 1564735) (lf 53332690051105) (lf 3252619)) (node (lf 2080595991) (lf 56630687899719) (lf 57731273498697) (lf 3293515)) (node (lf 15369347237) (lf 909391) (lf 8855504637150434525356) (lf 10469212184))) (node (node (node (lf 86321394720901) (lf 126456320278586) (lf 86321394720901) (lf 86321394720901)) (lf 16174686383) (lf 6376087635) (lf 139654554501334)) (node (node (lf 47830433718291) (lf 14228062292) (lf 47830433718291) (lf 47830433718291)) (lf 69823216672799) (lf 1859683) (lf 3326223)) (node (lf 18144022470681) (lf 468414498119122952) (lf 15638241481) (lf 3342687)) (node (lf 1908901) (lf 132505178579145) (lf 132507192090855) (lf 983064)))) (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 14698569875) (lf 141303419363565)) (node (node (lf 1433735) (lf 14227767363) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 68725718556701) (lf 69827243663423)) (node (node (lf 10404224882845128286226) (lf 15436021862) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1728707) (lf 486445941139210276) (lf 3260711)) (node (lf 2885984291) (lf 876623) (lf 59930565189677) (lf 12482723847))) (node (node (node (lf 4630683653) (lf 138550008840236) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 14497259716) (lf 1007715)) (node (node (lf 11879456909) (lf 17047249022) (lf 11879456909) (lf 11879456909)) (lf 4362559517) (lf 105785658228184424664121374) (lf 141304359002353)) (node (lf 6241361941) (lf 125908377215173) (lf 4353927054535982596134) (lf 3178821)) (node (lf 11611185315) (lf 6241755205) (lf 130307900350637) (lf 15033491552))) (node (node (node (lf 1122313) (lf 16912449590) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 123709622509781) (lf 8121147495)) (node (node (lf 12013756563) (lf 16107823216) (lf 12013756563) (lf 12013756563)) (lf 69823350956091) (lf 53332622835744) (lf 3326211)) (node (lf 6375858207) (lf 127008023060679) (lf 66528037642341) (lf 3244369)) (node (lf 56628540137507) (lf 1958095) (lf 62129856929895) (lf 524312))) (node (node (node (lf 112711552868493) (lf 139650460008506) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 14967070875) (lf 8389615675)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 140200551866527) (lf 7181492323) (lf 3277077)) (node (lf 53330676293663) (lf 119310502125765) (lf 7315742819) (lf 3211631)) (node (lf 1044931881714614408) (lf 123709085524113) (lf 140203907735727) (lf 10469425180)))) (node (node (node (node (lf 1335431) (lf 11543273516) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 51132995624981) (lf 141303419347177)) (node (node (lf 927837191354318982) (lf 15033172035) (lf 927837191354318982) (lf 927837191354318982)) (lf 531458844581576726) (lf 105181121531399715324264476) (lf 572024230804963390)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 42336097181701) (lf 1062977070778040516) (lf 3178801)) (node (lf 6644097059) (lf 1794253) (lf 68727060930637) (lf 1597447))) (node (node (node (lf 13221601413) (lf 548918) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 52232641372183) (lf 811059)) (node (node (lf 14027202705) (lf 131954818023496) (lf 14027202705) (lf 14027202705)) (lf 8389091357) (lf 140202833862871) (lf 141304291885296)) (node (lf 10738704538) (lf 117111747289221) (lf 9076870068535266394278) (lf 3227975)) (node (lf 15369281699) (lf 15906513101) (lf 132507057823917) (lf 16107044871))) (node (node (node (lf 40133852274697) (lf 13087752250) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 123159866687700) (lf 8523800663)) (node (node (lf 46730922074131) (lf 16913129596) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956079) (lf 141302345441489) (lf 3227913)) (node (lf 12819112095) (lf 1646665) (lf 132506789404901) (lf 3178845)) (node (lf 10847144912193109417990) (lf 62128917192781) (lf 62129856897071) (lf 647192))) (node (node (node (lf 918820095555379332) (lf 647232) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959840803) (lf 68725987057755) (lf 8255266875)) (node (node (lf 86871553228934) (lf 139652339056726) (lf 86871553228934) (lf 86871553228934)) (lf 139650795946142) (lf 15504023779) (lf 3326231)) (node (lf 53330676293661) (lf 114912455598217) (lf 7449960491) (lf 3342703)) (node (lf 58827831877675) (lf 1728595) (lf 9372026984762365821102) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 13892943916) (lf 873787397950718084) (lf 873787397950718084)) (lf 3984712917445207425036) (lf 50583239802900) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 15436636262) (lf 2214731785) (lf 2214731785)) (lf 4228341811) (lf 53332690034719) (lf 141304358887647)) (node (lf 120409073901723) (lf 55531042086981) (lf 1062977070777794724) (lf 3178813)) (node (lf 12013854883) (lf 1794243) (lf 68726792429613) (lf 13422878792))) (node (node (node (lf 73735) (lf 1695798) (lf 73735) (lf 73735)) (lf 12819243183) (lf 531476438915268630) (lf 2023635)) (node (node (lf 1812111379) (lf 14228774996) (lf 1812111379) (lf 1812111379)) (lf 8388976669) (lf 8265145767599913156766) (lf 3162371)) (node (lf 1302559) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 3162443)) (node (lf 1351813) (lf 1062963875027648652) (lf 139104127590605) (lf 16912449543))) (node (node (node (lf 13490004101) (lf 116560715481146) (lf 13490004101) (lf 13490004101)) (lf 62126769446929) (lf 1794139) (lf 7986667575)) (node (node (lf 10182728842672787832836) (lf 123159530176596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 69823216705591) (lf 1153045214564909216) (lf 3211535)) (node (lf 14966579355) (lf 44535120437257) (lf 16175145191) (lf 3211615)) (node (lf 1368229) (lf 62127843385361) (lf 69826438291503) (lf 15033171992))) (node (node (node (lf 385055) (lf 15033172032) (lf 385055) (lf 385055)) (lf 1466515) (lf 53332555767885) (lf 8389501021)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 35738289045536) (lf 15504007331) (lf 3326235)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 15906726059) (lf 196615)) (node (lf 102816082665643) (lf 6107619411) (lf 62129856946225) (lf 116558702215196))))) (node (node (node (node (node (lf 286739) (lf 131951865233436) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 14295916691) (lf 508967238281003056)) (node (node (lf 1302673) (lf 16912449600) (lf 1302673) (lf 1302673)) (lf 34638307680295) (lf 68725987057693) (lf 2072812)) (node (node (lf 17593863929864) (lf 138553766936676) (lf 17593863929864) (lf 17593863929864)) (lf 811075) (lf 486445941139456036) (lf 3162407)) (node (lf 123156108132496) (lf 745549) (lf 62129722712165) (lf 11543830572))) (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 1062946280693907620) (lf 14497259730) (lf 974947)) (node (node (lf 5436219409) (lf 16912449603) (lf 5436219409) (lf 5436219409)) (lf 104466155454618) (lf 69825364451359) (lf 1153061708849987774)) (node (lf 1286173) (lf 117111747322053) (lf 61029808365607) (lf 3244351)) (node (lf 55528357404707) (lf 5436448837) (lf 139104396091627) (lf 14362001415))) (node (node (node (lf 1237127) (lf 15435874358) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 9076770979996205891734) (lf 135255098540210)) (node (node (lf 5570224147) (lf 15435874383) (lf 5570224147) (lf 5570224147)) (lf 35738356244535) (lf 53332689952801) (lf 3260675)) (node (lf 6375596059) (lf 98530627489893313900199942) (lf 66528037642343) (lf 3342667)) (node (lf 125905692565637) (lf 1712335) (lf 9298240007368015970476) (lf 11543085080))) (node (node (node (lf 95117487743109) (lf 131953878499386) (lf 95117487743109) (lf 95117487743109)) (lf 11879686289) (lf 8255168603) (lf 8523849851)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 96114251527134608856825886) (lf 6913040483) (lf 3178773)) (node (lf 53328528793629) (lf 468418346611163144) (lf 16175145161) (lf 3342691)) (node (lf 1450121) (lf 132506252353741) (lf 140203907735787) (lf 16912449560)))) (node (node (node (node (lf 1335429) (lf 11543167020) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 8043744303020015894674) (lf 141303419363561)) (node (node (lf 1433759) (lf 14228676692) (lf 1433759) (lf 1433759)) (lf 65425170161703) (lf 105180088500219139439820828) (lf 69826438225983)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1859779) (lf 130307497681093) (lf 3309863)) (node (lf 3422855203) (lf 876635) (lf 68727060930661) (lf 12483354682))) (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 1761367) (lf 1007699)) (node (node (lf 10805715081) (lf 13422420040) (lf 10805715081) (lf 10805715081)) (lf 8389140539) (lf 105785658223678075989245982) (lf 141304359002337)) (node (lf 3394345040695296950284) (lf 117111478853765) (lf 4353900032388126785574) (lf 3195205)) (node (lf 1351843) (lf 7315628109) (lf 139104127639725) (lf 15301640199))) (node (node (node (lf 13745036271621) (lf 17046683702) (lf 13745036271621) (lf 13745036271621)) (lf 1450033) (lf 119311441764553) (lf 8121147479)) (node (node (lf 14161240211) (lf 983119) (lf 14161240211) (lf 14161240211)) (lf 35738356211759) (lf 53332488618016) (lf 3350935)) (node (lf 3468267126628559306774) (lf 7896134315035445444742) (lf 62129454227529) (lf 3342673)) (node (lf 56628540203047) (lf 1712209) (lf 69826572574827) (lf 548888))) (node (node (node (lf 95118293049477) (lf 548928) (lf 95118293049477) (lf 95118293049477)) (lf 3959873587) (lf 14698569883) (lf 8523833451)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 105015844126878) (lf 6913024035) (lf 3211543)) (node (lf 35736342732825) (lf 128107668906183) (lf 7315742763) (lf 3244399)) (node (lf 1400875) (lf 132505178546321) (lf 140203773485287) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 13087637548) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 46734814781461) (lf 141303419347153)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 531454995955236886) (lf 1826911) (lf 572024230268092478)) (node (node (lf 120407060603027) (lf 16912449656) (lf 120407060603027) (lf 120407060603027)) (lf 55531042054213) (lf 1062977070778040484) (lf 3211569)) (node (lf 3615787041520735256611) (lf 1925325) (lf 68727060930605) (lf 1105987))) (node (node (node (lf 13221798021) (lf 1597494) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 531476438915366982) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 13422755912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362444829) (lf 140202833862815) (lf 141304291885280)) (node (lf 87971467575436) (lf 125908377182341) (lf 8781695141208057757862) (lf 3260743)) (node (lf 1417381) (lf 15906480325) (lf 139104396091597) (lf 16107233392))) (node (node (node (lf 9739988966106397196292) (lf 109963645616186) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416605713) (lf 119311374647496) (lf 8523800631)) (node (node (lf 15944596496389) (lf 17046683727) (lf 15944596496389) (lf 15944596496389)) (lf 69823350956063) (lf 141302345441441) (lf 3326217)) (node (lf 14966595743) (lf 44535120453701) (lf 128108608659657) (lf 3195229)) (node (lf 11745419427) (lf 53331750395921) (lf 69826572574767) (lf 1695768))) (node (node (node (lf 918828891648401540) (lf 1695808) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959840787) (lf 53332555816989) (lf 8255135803)) (node (node (lf 117658348609670) (lf 125359358771296) (lf 117658348609670) (lf 117658348609670)) (lf 4362592305) (lf 15772459235) (lf 3195163)) (node (lf 35736342700049) (lf 128107668906181) (lf 4501501009324950700074) (lf 3252619)) (node (lf 58827831861283) (lf 5839167571) (lf 9372022478413690945710) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 116559775957036) (lf 1089541) (lf 1089541)) (lf 130303739125925) (lf 46734747664404) (lf 8892402629997261095088)) (node (node (lf 3288473609) (lf 16107044931) (lf 3288473609) (lf 3288473609)) (lf 4228341787) (lf 69825498701911) (lf 141304358756543)) (node (lf 120409073868947) (lf 55531042021381) (lf 1892455) (lf 3195197)) (node (lf 12013887651) (lf 1925315) (lf 59930162339885) (lf 1105999))) (node (node (node (lf 188423) (lf 14227767350) (lf 188423) (lf 188423)) (lf 16040468655) (lf 122609976631495) (lf 2023603)) (node (node (lf 3422724115) (lf 14362001487) (lf 3422724115) (lf 3422724115)) (lf 1423172670513840156) (lf 9371954918371161129118) (lf 3187075)) (node (lf 2214846487) (lf 8412670170696942895236) (lf 1908841) (lf 3195211)) (node (lf 1876133) (lf 663631) (lf 139104127590573) (lf 16912539772))) (node (node (node (lf 13490069641) (lf 117660227125306) (lf 13490069641) (lf 13490069641)) (lf 11215908654132681342992) (lf 6376104027) (lf 17114783975)) (node (node (lf 10182981046450943836164) (lf 125358553464916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 69823216705583) (lf 1153045214564843680) (lf 3244303)) (node (lf 14966579351) (lf 57729796874249) (lf 15638257865) (lf 3244383)) (node (lf 1450151) (lf 62128917192721) (lf 110620845065368920025317422) (lf 15301640216))) (node (node (node (lf 647199) (lf 15301640256) (lf 647199) (lf 647199)) (lf 12550824099) (lf 68725987057749) (lf 68727664902236)) (node (node (lf 18143619751945) (lf 139653010145376) (lf 18143619751945) (lf 18143619751945)) (lf 1597507) (lf 15772442787) (lf 3178785)) (node (lf 87046200935750735069642768) (lf 8560262138234951729288) (lf 16040943787) (lf 1105944)) (node (lf 129204361732267) (lf 5839151123) (lf 62129856716849) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p2459237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1a1f0c3bf07c103ce01f80f281e300fc078433b86120cea1e3c3c707e503d602380f481ef011c07b45f3879a17ca25fc3cb097d103e186840e86730c2419c433d86120cf219fc309067d17d61e685f4897b0f2c25e435386160d4a1a7c30b069d17de1e685f686a30c2c1a84a4b848a292a4e1c3cb1385032e02380ca950721942a588569503198c1a6853294ff0fdc07584388dc31b8404149978ab2265a53ec4f50a2d29ee0ed824c92d312ac1c889690eb91b06360800894f30c5c1b2498b892e1aaa3b3c47f0cfd02c6058898a8d9b12d41f5845109b113ce00484f30d9a1cac3b34a7784020a92361c26701290bce08780090d861be2178c2f3011e0bc239fc3910bbe1cfc3bd876c8f1f216c3c74a75840a0a92539c6670cfd29c62da851c94df048c1534a6d895212944b54a6b882e106a37fc6ff010529a633086aa8dff1b6c3bc86fe94cf16d40dd851c889307ac1bd4443888618f42244a658cc60d3422449e585ce279404146e18ee21b82504c64b1411298e430886d093e217a1a0c309068129862ad85e90c41297e02f80b694bb01341c044178c66105c2844a5b8376265a52cc55f0a6525762e5895c94af158c52ac5a509ef13dc28b4a538c5e106a528c3f70875293e1ec860a949b0384222478f8f1e0252525c57f041529260d682010449291e08a8134948b0ff424c84369487199c34a46bd8ef21af400447318eee1cc236ac7770da92906215842d080611623a3c747072128fe2bc8620947b09e41424a3b8b0a1a1a51cc403146f113c2134a3587b60d9a519c57f0c3d0dc62228371089528c62148a2f8c8a0a12516c6410a7913be27684ef128528ae317841c9453039c0718948944f0c5c5024a2587b20da2511c3110b0a146a510c0eb0cba0a5250fc3450a5d1c5612f87150105287615d8888943703ac08046dd8dba020a50cc345142f139c2954a1582ba0492509c0830e921de436d4a1187ee1072507c1c5050928362aa851694170f642674a098ca2213a3a0c7410721281e1fb841a940b139c2824a03898a0402500c3170a9e14324ffc17b020127f618b89fb92f614224fcc48113ef0c5c21049f5862210824f9c125026927c6039813a8e871d6c364c3910d921d0a4f7c073045527b62c9821c93d70cc428c41b189ea15640d849e989ea198c1a685570a71279e01f8041052d279637087710e51278e058809493c30ccc21249df880a10aa4eec4f5065a155c28c49db83820cdc28c49d98bca13ec29949d7880a10920d8c1b10a2d0996132809493ab169427b85148e7b159c31146bf8d7e1cf41c849d389ce141a4e8c25d139f0f7c30549cd86a6157c1a749cb8af217d412582450549271e04f809d05f927162b585710a09270e0ae846d097d26161fb84388d330d9405083608d2f1a64312869692fb18ac31886949273195c16e82948d8b1acc4c4404f865a1452000c04f00021f320acc5d30c0901461a6844a8003013c3bf87d1003e00043f382b9138a1f1a000c04f004a01443e98027000215944be87de8003013c00f80e10efe1f440ac80010fb2270c4e387c7050a0aac49c87cb022a25c2000c04f003e01340118025013a027c02887d3004e02843f2877f0fa201ec03c8003000210443e489cd130a272c3ee8455085e03c437886c508420bf4266875f08e60b4c25749cd82b226f24c2c411130226143ed49cb8d0a1abc3f489c985a60bf24e3c7d10efe27160ac89c093871dfc3e881590f8a0adc3e389c1836e0a124dfc73f072126163e887df130a26341a687e0937b06fc14249bb855621aa4dcc8fd0572208a4dbc2eb05da02524dac6af136712d433086a69363080415449af858a0a9a4d6c403084d26ae24f8694935305444cec2a7055205544ce49a788fe10824d2c47f099d268e1008226934316e44cfc6ad0d0526761218094933706cc1424999838a16fc28b499789ea14624cac5b10a2d1cde3b8873693270adc4114991869a198c223498f865a14624c6c4e70a8614224c5c23d02aa02524c4c5b90d05261e2028426930b0e041bf83b30681260e196851a93030fdc20f497f8cc211124bec53f0abe142427387e08def1dec37b497b8c66107a4bcc81304d2220a4bbc4810841223e447801c92eb06fc28e49738f4a22f404a4971880e034242ac8550f1e00724b7c6af10f91c363b8870c92db0b7434a45d58baa17344b5c08307221b744b4c77b0e7d108e32084230a31259e201844692cb12040ba84ca92c713d42ac853482b309f413d801c8197056406580f492c3174c303495f893e132a4aec4970d21256e201844092b30fd431c495787ee123420e49558106016436d87790da1254e32d852d0c6a0a5a4a8c06904551b9639d86cf81061b3c372494f890e132a4a6c5b5038a145a4a5c22b0452066410649498012020c360877b0db9251e00486c38d8a1b0a4a2c08701120bba4a1c00907221b0c3bb87409283002436786cc927f09a430e493d8106098438ac6db0ef21c5249dc1850306025249cc1af037a007249bc31708350e7e1cf801c926b14b431a829292671974498c0eb087524be0e785d50a5924b607784a105a224ae21c8637052924a61ea8485099d249e23b84990995249642385471091248e1968424924324844808547120524862a685431215247e422854d1091247643482ab1055) (q (ReplayFast.packedGroup 6 0x2d86073810096bf01bc09d4b5d84de1da25adc2dd0d251da616e82a28b4316841c8c3910ed12d66142827d04f600725abc3f908352d562ed869296a705ac073810496a3173c34947438e86123a5a7c489169b165433f4b4b877e0f0c2644b4984fa1e1a5a3c3050602106a4f3c9e70f112d161df83c50c0927d62c2867d13ea146a5a1cacb15f625aa5a0c81b0f0a20544b547af918a22643d7896a967f102432340518cc60142591c9c716452cf62e6852a967705dc3654b3989f2146a59bc9cd15ae12ba59ac64d0a550b6e16d829495cb2b5c57285910ea12cce303860b046e284c1f048bd91aa006c00880190f4907fe0ff8226911722f44454b3187ce137a597c5b90b86233400d801100320072586c5b9161926163278984965b0fac26f4b2b905216c44124b2985ca0b8c36e4b2782d62c960a48100964705dc0834b2195e2107458fc98109212c76119869295d72bac1378834963711cc2654b19807e00f4082496f92de222258bcb15122a1acc47f4b158d5e1ab447c4b13877e0f143044b1187520e9c2104b0f8ee612ba586c5bf12052c2e186830f0c8d2c263a386bf12821cb4583c27511360c8a582c3bf07861332581c5710ada181a580c3d508fa13224c0c41d075a107a248c6c90eb612423aacaf10db61b843aa876109560fdc4c0841d075a124257fc6c10e11042e1fc810b08f62bc42354afd95e212aa57dc3050602107a57cc8890d5a220a57bc5bf0d0d2bd63ae84aa95e705a40a5810095e30fe422f841c95df0fe4239849b08d5030e23480c285c319cc0a582e085e705040a1869483031bfc0c040c381860bca576c3c507861a42575c305060e18e2574c67309460b8216fc67305be2b9e2eb869295cb2b5c286831d0ea12b8e2e5853495c316443a04adf859a1a5256ec2cd15752b6e2e986530d212b6626685ff0d2d2b5e2c384e90a0d2b561fc847308390b86170869486530ca42ab851495a713942834ad18b561a1a445c01111152b3e3f58823159a2082554c87715512b361fb8abe952700445494acb807e00f40814ac985aa0b5c3654ac787c61afc3a44ac58af217ca561c17b02de2002560c83d0036004400c8786957f0364240841c957b19cc4d54abb8ce62aca55cc47308fa1d1a55bc3db07a22ab255ac34306c126ae32a89aa9567194c2e9869295631b2c39a8348955f139c2974a9580222a52548c15b02c211c237dc011152107ee04186e10e261bec0fd810f05452ab624d84a312d528b6516844a81930fec07180c89533004454c4aab87f61072554c01b003200443bd4aa78d2a11a40874aa58e3e1b72551c7f510bd28062c98a008dfb11a408784ab0dfa1d92550c0830ee6177a54fc3d512d52a7624b834308852a6e004871303f52a6600c801b0ead2a5e3208440952b006c00c88549527006c00c87709117006c44546f98df2043a548c01b00321e52547c31908411b961e086e506952a3612c860a95132a243f58a8b85561fba19dc5190a2e0edc19d4a89855a0adc4084a878cae0a4a542c0690449252644a88c30f56252253fc6cf0ec929d617f8753129126fe1408a75003126a622184450cc60d424cdc28104fe0e724b8c3b9085522b61db842a9153223c15348a580b602da450c4e90c71227631f82a6913713ac31c4897850225c2449c27f055118ee322842a8a6f14dc31d853a911f047c1ce488b80321e0a438c64504fe20de184842a902f022c4d447f58cba29fa00ec7b700391f463d688368f4b1efc40b47a18efe1f423cac7bb0fe91e1e3c587948ef71e4c3bd47838f4a223a3bcc7a90ef11dde3d987768ee31e0c3b8476b8f621daa3b1c7c30ec51d5e3c387568f330f244cd43a38f420e8a3a9c79f0ea51cae01d872a8617012c18542ff8f2e0bfa1a9c3c906a50d3e1e4834e86a30f241a8434b87820d2a1a4c3c106910d1e1e0834686970c0c1a5434986060d221a3c303068d0e8e3cc83a28037006c1d1401180220e8a00cc01907450076450801c906f225c00e4817915200723e8c7d100391fd6452801c8f2b20dc00e477b90e200723bcc89300391dde44e801c8ee31fd400e476b913600723b1c8ad00391d5e40b801c8ea7222c00e472b8f2a00721cec39d00390c2e185801c85ff0bfc00e430d861a0072184c30900390c3e187801c8e4b1cac392471b8e561c6a388c72b0e211bf639586fc8deb1cac37a46d78e561b5a1c8c7630721020e3b1808280131d8c00447398ec61ce2363c7710d8d10063bb84008e171ddc38547038eee1c0a378c7770de11bae3bb86ea8e6b1ddc39a47518ef626fa360c77b0d811d163bd87568e5f1dec397471f8ef61c7a374c77b0dd11b6e3bc86da8e0f1de43b546e38ef21c1a200c75108011b7e3a9840087231d141c840838dc6020a36dc6db01051b2e36f808280131b2c00446c78d8e0022514c03f145124b632e892c8e7f0f1439f44ef860e13ba4e5c3cd139526a604889a892ab00f44aa492f8cb624ba4e9c40508e127362a189d293370c2c4e6493984f6266a2f1c26f1271074602081d083a701040e941d580820752200c305080117861e285e087c70efc1f1432386020c8a2efc3c50bbd12be1e285e2895b0f0c25744ab878612aa1f9c3c309590c96180832486430c041904059807a016202bc03d00ad0d2e021834a8693010c1a443478086) (ReplayFast.packedGroup 6 0x3196041877298c706f43c34c6183fa089262fc119054d31762be82a498b70ce401c46ff8dc21bcc079417f8dfe05fa571c1cb15c531662dd85a91179315e08c8138988f04642384c458c8214525dec3bf17792d8e32b8b62966701045994b2195f62c825c6c3031719032606a80c89153004c4544c198092012c29b4b0986022c225b1caed16c52fc61df8c1896672c4c599475587861d524aec66312b9175658985d496430f0c5904bd58602311a55bc3c3156d195632a8c4497970f145e54a9f877e2a7a5d0c3c317a924ae32e892a94eb19745d04a6d878629b2085c67702151cae3958a74955b0f0c5564ba78cb22e9a5c6c3c317192f261808bf0970f003c5e44a27860a2e1a50cc541143127be2dd89ee819309cc0644871850221c22a2c545144d2fe63308bf8941b13d45064b2f84fa0a12577c67115dd0ca627a83288dcb010c3724817810e205a595c5af165d2c365868b2a9533207454c4a9590b62a5237dc8d10df52fa613c8be88f33012c3cc435380960d4a1a8c04b06a1308e46c801118452cf61fc83fb12821cec3a383471679315610282a8973303ac5cc4c5387b20d82611c8d9003600643b14c198c023062454c11f0502005c00683a11152308c1544ba7974e10ea628c24504492f062c28bc086df112c1b78444971b127c24d8b8c84a7164c1298606972b15645ca434f80960d3a627c4fd03b214d2557c545155d31361ed817d099d312e1ed84cc9893045409c4a1f8a8a139c50f4c4786260c6c4a14c45893e26ac31784369887270c2254c418cce1a4261fc3450a5530f60d781bd061930ee08a889698730ae43ab495d869a2a044ae8440986f194c16a85dd0d2530d60d781bd0ec530ce52586aa98630ae44264c2f856e1f124cac1bf132930b615c881e985721ec12c8820985321e412c881e984f21fc12c8824984b0b7455d4c238486082a610c57d0415307e32b8b290dba128c34a4c1d89ce15042834c1b84fa1dea60cca9f0bfe15da018c03106812a4e13c82a68ff71fec5494c178c960b4c34a4c15880611342134c1391a216ac2de86fa93c705444f14c1191a216dc2d386fa8a77198c2af834d0a75303e121824703452cfe3308b3e981b0e8c00c801b061a0c2c3bc84b50cc203d42254c0b945619fa604c41f0c661412603c6350a0d301623b849b0995300e1ec84c896cb13a45b2412b825604b42674c0188ee126c2644bf18d7a2dce3968320950708cc117852c94c715545b946178b6e1a1a1c1c22b044a16a4106433189f614d20f1c86903c6194441841e38a7e21a4541886b10a20cc4431854d0aa2150c432885710ce216c34385850b7216dc2d38811152a1a1435986ad0c1a185c41887cb10c221b4169817b05fa08540f18a8110be298c5f841e389ca190c2858311050a277c0ee81e30a6e0e0c1a6845493df09a44f74331950621ac5ff886710d2151c43284f5037e0cc25ffc5b10d0d2fc60758bf10c5e10e2541ca8310ce2144434854d10c6151c43284f5057220440e2833186622fa41424a8390a20ae440882bb0fde2a0c29f8869036e09a45ff88630a8621940db8c0104f60a12600c1b7050a2fa45e4805d03b607b25ffcbdf17fd2a0e29f886910ae2a0c2a8855310c6219c27a885117ff0ae44a6881097fb027c5fdc0a10c150cc6434853f0aa61464198885697f312d435886a297ef028404e84cc97eb159c3104bf380be0df25f8c657087210f45bf86370686172c14b81cb0a5214dc4324bef8eba0fca5f6c15f01e92fae32d80eb068a10ec31b829697d309ec13e885497cf05ec5f14be589ca14125f1c47f09952f8631b843a97bf190c1424bdd8cb603ac1a28a5097b7040c5ecc0d501b61b02517ca2f084d2f5e31e842897ab128424c896a97a7163c3054bd1978614125e7c2d505ae25aa5e6c31108552f2e2eb85cf12d515261ec854902b12f260dc806f045608942be820c929f05c44a74bc78a920d141b34bc58a82194c2e98a16943319542e98a18978718b433f4bc1862214125dfcab30c5a14aa5dec5ff153e19bc3494bbb8db61b640314bb987b213325d5c66f17552ede39d87350d9e2b242eb8696976b0fdc21b4bb392fa0a4a5d8c2d504aa0bf2570c58715c12ebe2018424975b174c55986970cde2ab25d5c67112d52ea636e871f05852e9e319852a974b13ec3234ba38ce21a4254fc3df153d2e860758a210c6e10e211fc6230c3608fc2fb4b9f868610f25cec5930c0d27e606c89f8973724bc5144b9982e204025cbc1bd035e21525cac4f50a712e4e070849713512e4632284268483158c4ca419b8482066a53bc27f14ed09ae1408115054d066e0cd820a84cb09ac1324b8f8ce621aa5c6c34717171cd43a04a598c7e190c52c4b898c621a4a5c3c3fd07fe250a5c2c27104e61b025c1c3210e5e1b4a5c0c32d0a3219042144b7f8caa127c3484b7d8a0a18cc20d4b7b83921d5a5bcc27d04f61e525bbc5710c711756305860707be0f542ea4abd85ba2af2206c40d04fa191a5bac5cb0d212dce27a894c96e301a409d4b6f84e618e2551c497096a2a8a44dc13f0296132a37ac6f50ec909d613a889a84ef09dc5b6c3fb0c712dae119873e96d313a428242db84de039c16d4b358bce1a8a463c3c50782139427a8b35118d2d9e06d894696cb1d04275894696c71d445948ae712d5))) (q (ReplayFast.packedGroup 6 0x1bcc11b86e08dd3344405d80f10dde1bcc37486e101ba08dc0168cf89a230f141e1869699cb0c5c2a88ce498c3098c6304c63835e318a687c49f18052e4e5c9869498ab0a9462a82a89a1b127c1698c170c6218bc3378671052624b421b8697099a08dc2948a9f953e177c39f877507ae1b3a685c82d055e20421c8c3ab0721342618b83609a0f2f2c5d586929a0b1a5c34a867117952c0634b86950bae2c045d54d0395b20bf2680c3f707f603c262ac15b02452ef6140811518aa00624d1c22f04662e241494719814e020c5de871904c11a2e0d989a282ab0bd40aa808700ee04ca2d1c4e70a86126c4c68317063a1a2c3498ab3186e17642d18c7f82fa095c17e468b8cde1a2c63f4cff94762732526c63f04da19145268294971f0b4c5218b8f182d0c660e18284800733dc62680030dba0a545c28637063133f611b82928b4727344c6831d07230e442d14cfb89ea266262cc16d18b133e6529869299ef00fc020829099eb00d419e4ce5931a33924a0c941069105560aa82f499e71b1c37680dc99c70e9c20d4003989a226c36e86cb19c61bc400180f099e30c745038cef875e1432676c119026905fe052817e99d709e466b828509ca06942844cd784f2191a051c0a319ad33a655b836099cf106c3a0802b07f61bac06e4ce5862e14344fb8509075e11cc31684e909d609fc3a08693046e1c2c0e94cb38b96072c29b4b8b885e32cc65a89ab07820d24337867117161ccc23e87509543305c4be86970cde279c1e28aa099c72d1c3608b8507f60a5405d841c99c318e4346852c99bf0b4c166883099bb0c5c4c64c438816310c0684ca78816329a66dc3f5086d103e237840e99b30cb42b0837899af029c2664b1b89362c6a66ac5b90455332624f8cc899a706bc0de87d099a31b0438481d0999f06bc0de877a999b06bc0de8778906f0c3441b4c378d2630dc2ec8aac999719cc56f4cc988fe331e5218cc585f2132a182c303060a224424f843699872eac31c4cc18d0e1a142d886b8997f201465ec3450fed32ee01f8043087932e63788ac8989705cc62547398e721c3a65bc4cb033e11cc3a84cb5893e2ed2558c3c1156132ce1818655112132c601f804314a21e9a5c5c49f1356195450384c90cde19c41a483a7171529ae34286870b721ae24fbc31714d627da18cc319083532be0b684ca985b30b44734cad915a1712655c405188d32a660886868f2b06bc0de8794994f04540684ca58022006c652451b89721aaa0e3c337038e146a49fc55d127d329600c87a09947004400c801b0ed520f6008883c9943208c2d78a68816b186c05a861c993f0b142e584970d51327625e86aa8f3314f43cc8534952f11442af834d152e14e264dc5ef09f614f264cc5af0df528265048918992f004c0058776992b170c1054a9d81c22a721b6c42706da10aa649c6ad0d0922d664889030aa222d2648c5530a9a22ca647c1350272054c606c0ab030d2fb6008801900361de2534c0190022006c3e849e387c613224dfc33706660e8c4dbc01900360c224cec019003600443bb493b89f2191a28ec3330b82147246cc5e917f1235635786b1122523463728364919b052408248c98bd214d2460c765095921de5f684408c57133c22f84ac8753100c1d44091812218aa0d6c0910359003e048800e90b702444f1483d81223032132c09104c9004604880108033024400c481d812226fa00dc091003502c604880b08faf02444db43cd8122267204ac09101290f2e048893a87931fb432e87fe8753113c491439b8812311a1c9c81f15ee237a0cfc4cb07521332049c6f101e5024646888cd0126024443b883d07260bbc42d826f058e1f5c510819f11820f2c46c419f858e09bc14981cb052a03840cf8add11920f244608a210fad0e4e40e88d50d0e26c413c8393033e17e41cd89bd0b890f2e1e583cd14d1323601b833c9283250439d489d8b1e1d9a382c2c51139002600487050355322e1a28436945b01bc09c43c987920f2c1e68a2c9913161410e49698cde19c41d58968990f06d40e48407061932160df824092630be434a419f903a23540cf8686903b21dc15c8931103931ae0e28a3c98b305f43674b2b837231aa543c26f150d10ce219852e919b194441e4399862e14320cfc8cd033e0e645958c59126324c44d8c2791381067e40e819f136223520cfc8cd033e321442d82ab10ed321613c82a50126024434286ad05e9087e34482f4833f0e64049839b043e2cac105819f181f0664142421f91aa087c40e89b1857221da10fc21f147a26c2542c27301c60a5a524c29304da0a12516c663145926c646a893190ee0abc42d462b802a02540898134853318c41494291853218ac14846c387ee24c213fc6350c4e0a4a007ca77002a003c11e827f02b61b0a449c667135509fe1008892835b16b4642400f8402005400789b104fe06b45248a8500e6006c27f8893181e056c04a4c858b82006a641c58f0a19320609a8139015601da543c2dd150d26c608c899b13612aae06a8aaa8bf719c424d86910bf6132263fcb8d0a5531f619b863a876b18841da861c988b10ac5208561188931ee121822498f30b145214c778ac607b263ac55118e70c5c6044c71823204da637c1b5050931b631d828498d701bc1154b4984f62d22634c69504721a42633cbe90509) (q (ReplayFast.packedGroup 6 0x292c105823b0c3d2ea60bd84cb0d1e127c2678b0515562d1c16a82d705a62b2436e86f10e1603cc4ff810501b62f644aa835d156e0d6c1af841b03e613c41fd499584f20a921fdc52b0c6e07540cb40018cf21ba40bd8363059a0b5c16a8b19132a12045828ba908fa0b4c16188a30e421c9439886f118222bec0808107157201545fb8001093e03cc06283fb0c72107c274832298232c1423e84731632036c06a84191982351a4cac6e902f62c641b1867905ae0b4c0bd8aab160a132c267849f132a0364080810701e6028465c499582f6132c24f84cf15560b5c16682d3132a028408280f305861c7c377499582f62c1416a82d7059a2ea21b1c363132a202415b8c111a7130de119893c932b0d8c374817b0cf22c6417e8995186e2d5415b8259100d30de58d8d11090211f43f98ad9100d2d560bd8b1b1a222d1c2678b5507aa2b624cac6e902f62c6c17e8d1116320d8c60882b7042e094412b87f3132a2ffc4018cff182f305c33784e90d2a141c25185511a81305e23e8aad182d26563f985f91a2205ec5c584cb099e08444fb83d110062eac4ca8c37100930462fc86e902f62c641b1867916aa120453587ea96ab05ec58d8d11168e30445c584cf15d203644bb8b11020e0d745aa436386c634e2654c25902f60bf2608c17b099e2e2c5a38b1b1a22347438ccb470c5e338c69f436386c629ac608871910553046339868710d2304413c88a907111c6634a89ab092e23c41558869073632a21b1c71917fe11f4374817b163217e40938d1105fa0d8c6a58c7f0556085c1288d3b092e128c24f8d430d2635146a48aac9a8b15a42b88d451a83142c20c831f12aa041a69dc6951a7618b46a04d4b82f60bf46888bff08e611f458c85f911461a5434984a3046624f44e3810701b6035420c8d4794d620545358687104a16145b2850a99471c8439186f1128e1b24079827109e218e21b1c6e902f60bf4688871917fe11cc23e8b190bf2049c1aa845b06c631fc155821704a2328c2518d431a8e35261838d409a8f1a4c24f84a3092e34444b585690ae2351418b85510a09350e3168d411755328e5ff847308fa17e434b86950c5a19bc30b86870b4e350439f8ca319fe218a6a0c3010a162262651c2790d2a19bc34b8d1108e611f439f896b19fe04f4651811915260aa412182f486c705ec17e8d1108fa2c64451869513561a4c24b84a3098608cc49e89c7020e041420c80e106d20d8c2a88343088623b2451c6791a7e29ac40a47198dd2228c38c4ca784f2329c1c4471982f62c642fc821087131e54142421195d205ec17e84cb093e133c5c58b1b1a222aac5a38b5507120e9c588841b01b618dc31786330d2608cc38c86cb153e255410886f1128e04140cb81cd01e5228e374817b16322c6c6a1817b0996127c47888a3099e0f4424b8d11024e19e417e8d41055609444348ab7073615a430b86fa9a87133c1e883cf0996127c24b8c4d171634442fc81270cf227dc17e8b47049e2c741558251156e2eac2b486930b96350c6a2c8ed10c60e6c30b8ca29a8716c42b1861e963b34fc58e893c9a832e2c38c86931a7f19cc337867105861c943a34d3d855621a269dcb05099a1a541f1866f196e1d2a5aac3e30e961d243a886db0cde2d52014c029084134d612c82fc805300a436b4d3385ae0b4c0bd8bb10996133c5558a0b093e0f7c56486f101e60414080802312a92b6617e825d15b1339606c8a33890225dc08380270dad168e2d38a3287232c6c4e685a3042e133434b856b0721310e61b87e08dd334ec3f187e51a6e1f743e787d50dd212043e28bff0fbe33fc3f08c43196a0a14343826d0f920a4c3428aa119ca072c30687db0a761f4a65ac1af037a1e82621c7dd0f9e1f5413e87c9154233943ed87d30cc60d346218c8f8196323a374c77d0f9e34d469987df035e06dc0de87c70f420adc05c87c9196a1ba269dc5f91a731ae43424d3785a61f2269ac1bf1a670a1413686e90f91278e3678aad0e9e278a2cac595179534c611a852c9a5f170c5544d2d8b7a1a1a36bc421099e041c0508b1106ba0f8c02c86d70e9d34ae5fb81049a531cc41904d278b5e08141134d2588fa0f542674ad997620bf468384a315b1348e5d5896b179613a42bb4d218b861a1a68fc6c10da6016268ec7190d25346e317866f164133be338849b0d2933161d68cee990f19c424d8cc50d2928c61968a31190e10a268cca510e660d225dfc5d3177d345e3178d1593022eaa689c1950c7134362a889c49a0708dc5d549958aba2652679c80b05721faa602c917057220aa5d9c54f0b260f64546499589ea265250bc543142d27de2a889f69603062c0e946e985a6344467b8bb3168e2e2c57486e9056e2c025d9caa10602281a580c2d315d22e2c14986e902ea301417e8b01099d2a86169849f15422eca374c2930dd20a5265ac63704e2107420d831f19e532be2e986969717128c657471985fa133c1198718960308bc38c4aa185a6344467b849f1a1a2e2c4968cb50d2e05f41a2823716022a8260bc47d0d2e344455c873f18b2340a574c17d05fa029c26740038aa20c5c1698d1119ee19cc5438ae9182e1a4c0c58237138a000c55b8ab906d2271c3674b8b85a6127c5c58cb50d2e25f4294829299f30adc404421b84361412374cd110dd210743178d010d26) (ReplayFast.packedGroup 6 0x40257ac33b0fcd29f634b8bbf0c6219c414a843509550cee19d8b1e9437199c33f85d90a86139c2828a7d0832286a53ec5c10cfe141423c84190ea22bcc57a45fd8ab229f219dcc49032e199c34982af15da290c5a785cf0bae328c2e58ab3057210445a181e31a16214c3c68865036e29b442f88310bfa2d1c2ac84f508ba2a0419d4b43832e325c62482b9147a06fc0db88250a9a17f63338aed14862d3c34985cf0bae328c5a180db01aa2acc65c8cf7198222645a38479094e19fc36e85fd170a0bf4663c0f90529330667b85d70b1e29bc5398479168d32e641a8789108a163c539847908322d942824b4395e62bc45a14ca382ee026a64bc1d519130ae4643c9b11055312666f82b905a626c44074197832e0ae4621c9b10f8d30c633786710d05305e34986950bae1d52341c62f0d052c7e15d8b1f100d228e4518864963f0ae4157882911f2219a2e0c489163d0cee28b833b0b8216b40084c1182de0bf25dec3170a9e302428280d501b62d925ddc50516d213ac13f8ba98ea21c240e94b478b9e2f2c3a880e70e122d1c14a43fb82d20fea5cec2d315652e2e15d882c96ab16f454c4b47852209c40e94b1b8f1609e458d8119026a2cee0c283cc963b070c51e4b1b8fda203c0078a3d03861e1c571cc4900e62ef2451c279100a228c4134ad982d22cea47cc279001e23e2550ccf70f1129be18083070a09264e1e5813691f328f40e1801d0e6f004c39b48a3801e325c51e81c30eee1cde08a8719989204d403483cc8e1b244437fc6b30d091bbe12c8b9c8c330f3c1bd4615834a000c1eb8593139916860d787a48adf0c0c183852a8ad30fdc6454503874229ba001c1b7035e06f43ab4001800615a400082ab10c100060018689082215bc47e8503000115c615b88008adf0ae42b4c0030d12208c2b48a6b11f915a600185690adb0abc4304569800613ce4d8882289df0edc01c43fb82ee1b721b1ca8715c61a4a049c6d100b1000e344809307f613bc001856902f62c640d2828504da0d8c06c80d501b634442b68b1b09e611f420a8a6b1146330431c881516ca20921b1cd110ada2bec1b1456d82f6085417e456982f62c6445388d3122e0bf458d821506c6036406a80db109a2a84279847d082a2b6469f86950d26128c1198b1d138e041465182c304de2a1c31c85270ae21cfa279c4f30e32133a1b1c17b16360bf408389c70ad2120423e8d3f15b21a5425183628ad328ac279400389de0fec04981a50d121f9c3e787e5050a09b413e827904f61f24343829319821a143e587a11542072c3ef86b90c2a000c30c81ed00ba1f4a281c1a514790fee23f866707f605ec58c84ef057213ca277c093034a28f466f43fb88fe19e404987cf0faa16543e38a7305760abc3e58279190e283c3ef85030b16166c673842081271a242088092807f00fc37f435f893e1fd216aca0f0c86253211fc5b50c45084615c891683ab0abc4344197855e1f2a049c0010d6e08441698c3105a61f240bd8b19072211fc333817b05aa0b5c169876715da331c6648b47155634cc3478093032e337a049c47f0125065e0bd84cf07560f3c58d8aab168e161416a82d705a616842b4856d0ade0d7c0508c4d020e041406d80f30dde1bcc3978bd90e1a1cdc1918347083618dc0cb81d50a3e14ac29f823f105231ac481435f95562d1c0bd82d505ae0b4c56486db0dba1bc4385874901e60f8c08289ff06ba0d7c1ad8bd907f6106a1c8c2d310990846277859502f60ae458c88a711a6245c155886b18fe0bf458d827904b2094410b8211137a241c1c88c16842308444fb89bd120d165615c87e689df16540bd8b1909de199c23f84f38d2a126c1e18b4711f113be0bd8b19114e234c5aa848108fa11cc4c9869313561a5417e8ad909460d8c04f8107020a036c06a841519460b0c426826f150e18e40ca84ef0ae22d9427945958f9e1df43f387c70cce11fc15787670f96161413c8a430d262ba46438b8b0b96165450787e30fbe24fc2cd8c4281272c6c2678ba90b36162c0508741012604125d4c47f0cce2c6c58f896b1643162c33f4b1f8b3619fa4c9c667114e2d5423e8d3e91f32e2c68e46e9855a2182278c2451295000600084f114d6264a36cca7f095513c600086e90f562254461867909e2210c16986d902ee05a447c89490d261a543aa82370bb60a4c31b8b20929318c43178d1b05262604681869691f3036c06a80f9052a0a4431882710d2608dc4a446d990860b4c107880105fa096415588f910c2185c13c828519a605560de811504d60aa412181548d072c7c51544f1800229ac41143d7837a06bc00e43639a222c7211dc1ef0545026e12e82fc80c7041c013842080c31604105400186c61ba40bd8b190002026c17b848100c60b4c1628cdf012e083c13c823b054a1a1c142806118ba0664105808f030e04ec3f6406382f62c1423e848105aa0b5c1628063020e0f5c010c0211775018e16b82d50db61b6416280db00c60f5e66f823b84f20a9434381ef1911026e00086e906c6083c0bd8b1905aa0b5c16682d3058a2d1c5558b051636132c267849f0d1e0f3c5d48c4d07ae095c050809b020e041406d80f30dde1bcc397875117b21c3439b856903e613c40c48347043a16142c68323083618dc0cb823b0a56075211dc53f03c609e434182a50d72)))) (q (q (ReplayFast.packedGroup 6 0x36c32581a5036e06fc40888250ce6178c2a6841704ea28a211dc259049e1a241788cdf0fda20c4407867315ba06dc59789390d26211c14287870b9609b45168b8714f6042411d430799be0bf40b180f9060e0aac2f1880f0fda06dc5978939076304ec0378786860f3444429847b10610b5e07481470c9603c40b780d9055a2c6457d885919be25a441840e9828e09e416b8285034a06fc1838aa101d10c1e18083071132153428440e982fe09e40a380e905ae0cec14281bf036e03c406d864b1946344414d80010cf20ec45d882fd04b2309c1618b1b0a9a1c8c3708145094e039c0a743b19a22058c07c83b108f70a545c2863115ce0fea1d8c279050a318c52387ec867703c45658afb01e2192c6518d11000213040bf867906750b5e0748279058a0b4c3f6826b02bb318c14240e98ade05fc0a3864b01e200042fc816f01b22c7c5d88b1915f603840ae8d1119460bf44b4824f04b203a44078841168606dc422891f1a4e1a1c2c285c318e62b0441c84b10db103a606c80e9091628420aec0f1028e192c58f80e101b22bec0b7810716322ec42b7817f04f2000426085f9058a0b4c16b8a93054a04243c5883b08f6210417b82b7101e2d0c0fe891f0762025c02a80951072057436cc45114c911ee169817f01e2051c1628279054a07bc16b80d915f605bc0838b19176215bc1fb8a11130211ec343858505ee20ec2fc82b7101e2d0c422891f17f6348a2b7c17f04f20a6c0a3864b01e200043dc890d19461b642b788051146096417e828502c606f40d78135022a1dda2b7c64b19ee34442e989350a8e15ba486c2d30db32c6c12c86d88f73051c32580f102de036458c8afb0f720b4c68889688f7303c406c8afb02de2c645d887b91a22328c42385d312191ee63dc842f01e2051c32580d915f605bc0838b191762000426085f9058a0b5c54981091076249442385d305ee182405083b0921b2acc34b8af31a2d1ee60788147163e1ee42fc8925108e210432985d3086a1a5a3dcc2f702fe051c36cc6870bf216144928961108d051e0bf884b05a6195c0008b65121a198c0a38b6110d219cc36c825910562d0c34389050b5e170c37d84b1081211c40658051089622dc1a186930a9e17fc68446d981e205fc425865700022d940a38b6110d219cc21784c105a6233c3dc82df0d2a34f441586870b5e170c37d845d19460bf40b486d896c320243dd82790f2a06141e680cb194d1e5651e8a470f29051e0a38b6104b2321a5b0c0f116e2212a486c90d16c205fc4258b89121a2d941698687190e09642c288090ba61a5c5c78497120a0e6c6094b8f8a8225825c4cb65085e212c48688cf0f722e2412e82550ba6195c00084c105a603c455986970c6219c414a80e70db12e260788b7185a630425b2c84b01e205fc47880eb16ca2dc42f1886896e3202413c8687050a06dc3ca81af022a09ac154824318412d9607880eb163d2d8656e8868968f195c5c48a20961711441a8440f87962dc2067c0cf081d24de008801b16150b862c7893709122ef20bfc5f9027f03fc3258657109503c607886570f9103c62fc80ff02fe2d843f287c701e2151c2a687e116861f7a078c17f0f961f2413787e50bf203fc69b800109822d1c5b087c70efa2a1c2f182df15ba0b843f08b430fbe03c412e82fd147604fa5b0c2ab0f9529f629e87768de72d0c401417f82fe310a078c54d0f9e1f543be80830d9e1b8438787650de629f468081d3000e062c0ca80f119e2330a0bfc5f901fe2d1c000877d0f9234dc3f284c104b20bf413c86870b0a05fc30385d7027d05fe2a689bd0fbd04fe09f817f0c1504fe09f82f30c620a525a3cb47169f0ab43e54147855a21a20a2c147028a25f414a448b88f6122c57e4b4b83160022253c14b094e0a542c8831d0c6a1412253cd11094e052c14a82910c6209c43498ab30b9e2ea25a3c2b7188529f62e98a7d15652d0e2ac8cfa967b0fdc59e4b1b96361fb204dc17d013500f62a88398804300f401049e39696278a59ec62916792bf66888d06953f0f1454f4af5960a32da0bfc3bf02fd194e3298bbe804302640104ab1860e2d922b4c6590ad12a5e0218ab0943f196450f4a5b8ab2296a28dc6610a3529e632f8c9a92930ee467a446b8c0e18241d583e087631b843b08d1715fa1a442358bcb09162c4409783b10c1511ae1fc847b08d50cee618869515e6305a07fc33b15ea244c46988a70f7a0e44651884d12d2252406d80ff01d628844958631170a12a434985d70db903fe3de88a711a6245c1c889691292036c6518001098203fc07380f905fa2ec412c86dd14521b8438f8b850ec20b0c149829b0ce606545c7863907f212aa07fc7bd114e234c48b8ca3126a243c479866312d2252406d8291052a072c1388b8501fe1c2412a81d294572e1414a496999460004260816f01b22c7c5d880eb01ce1b843b08afd0d2a34142458a2a9293328c00084c1129205a45b049499292305a49ac5d30a8e2acc49a86310c5e073c0e682951452039c06d8d1481ff245c17e8169121e328c46988a70f7a000447989690d2a1a5c6828bb70c5e172c4c0834b0a76258c07f88b919220f4c1b3496991e6243c46988a70982125c54b88b90aa629e4349860712d2182253cc553121e1ef42e585d712c61b943aa890701fe29e258fc16f01b2) (q (ReplayFast.packedGroup 6 0x19c4c280c9015a041404b804d00aa025401c87f7023a0cac3fd40918cc212d44d986ab10121ac42e585f3100e1b643fb85530c0e163c5078802803b09e416282a701960a9415c867918be09ac089809102620654075811114ee08140fe80af04f20b141538091000219e415c80cb032a03ac32e8111141e0a940fe820514ee0fdc1358c5f05a20b3c08482f905ee321c1e58985001600ec3cb83a30f620324080810501b602b4050800313de00742a68bd2822319e415c8279054e032c0ca811304d60a944dc882b030a261424b8111002a081c04a419584f20a9c098811304d6317c152819514ee08140fe822d015f1eb43e88a69030e216c0e180af09de2542116c3cb0016012c3bc84b51366135c22141959372208433084b50d56091452580150795024613c82c5054a0be416782d1032a02440fe82050cba03ac1fb842f054e044c62f8109057200046438985019232c421d81010606036c0568097012a27c41d140ad8dc21b2c36e8761128e2e141f980ad0cd618e2048c0eb04d609e41538109054a0ae433c89b90f0a20544158985092e032408080db022206241038091128e025c36541118572292c3ab86ab0d52044432f86b1104a0a1430a8826832b09e4153811304d6317c08482a5057219e4064819514ee08141168b5f0fa108b64f8883c832b2c644dc88151042198425a86ab048a15fc5258a99002a062404a809707d21b2c36e84db128e2f64228810700a62062088c1c9050903fe44887a712d502c62bf819a815b189c0ca829681272bb433388d280cb2ac42844001828e192c00080e900ca05bc15b80d9163e024c05686ff105102b60a381071632192c36288cb10920b4c07382fd138e24f4056822f0531024e03282bb056e29ec48388d301b22bec0b78107163203a41c882fd138e02b4317866f0ce2107c4c086bf062e0c7c04940ad828e192c3498ae70d2901960a3864b000203a403280ad100e1fbc15786ff101502b603281470c96000407480b10dfe219c16682ab0ce61a4c41480ad01aa036c07f8109036e1ed444f828504da212414982a3046e15d40c88a9a81ff24e45168139003a2cbc1118686815b03a40a3864b0002019405886ff10ce19cc16686950d261ed433c84c115e602b442440b180ca2a840db824d00ca2a840a3864b01fe02c400084c110d60b3433986950d26172c49c82690f7e08b45c383830f4a01a40888094849b051c3258065016221ac33982cd0d26172c34a87bf154203fc00084c104d204d41e5822d90d619cc3258689109a09bc54385e305b60bc451081cb01c609340f786fd054502b65438237015907fe59787a481630194550893900ca2a840a3864b01fe06dc4f78269016204243338a7b055e218c2e0885303c61e34576820f0002130466f883114861a4c06481ff070608ac11685850b5229cc54a84790276045c0b188551436007c5dd8ab10826141c31c818f001107fe037806910aa004c08b8111012a2a542d481fe81630abc0328aa1036e28b46334065828e192c00080e900ca02c437f88068163019413c8a7b028e192c00080e90d0a1acc47c80b1022a090e1eb828481631a14359868704f22a4c15487870486171410583bb002a264a032c9b119e626c40328115016205fc51e40b185720454058875704f22c32058c27900d706bc142406584f2051c325800101621efc0328b3b0265019605887bf04f201ac03283f080d726c4058806a815b2c8c3aa406b94f609e4056806b120d02b63c383bb0b9101ae0a3864b000228f40d787a5115206943df80ff04f202b403583f1879a04d2056c077117a0fc405682a90afe28bc30f88b90aba337448740b1936209e453d80b10f0e17241dd8138816309e40588b0d837a0a12058c139057226c40a3864b01fe199c000864b0d1228f4001801315260b1434985cb161a01dc1f381350162079430f4b0d8112021c17a4ae795e630da038c2d30fd9019e005806700e2025408e87fa95bb000c51e471984f2004c38c4a7b94f6051c32580ff154e158c16ac2d515412a9e13c89bc9543342c4ddc2b9137529ee07481470c96000437f81bf14f60aac51e886694f714045868686926b24d43ec4a658576239a517c3eb0ace187a4e4c47916ad24d649a80e90fc61bfc4b4c1970fcd2586009800b0f4124d60a3864b00021f6248ec293052a073c0e68a28921b127c53a48a38ba61bba0a3c147094e1a2448e8d3d028e129c4518689121a0adc48eca6b105524364048c8f194d228e478814711f6127c3f2884b05a629d20a3c4a7028e228c43482ad123a20240db8685145e0a1426b8b790c7600d409d4147894e051c47248a3894e1f9437f8911136220ac12c88a302c605bc3ca88089147272442547b9892e29323c3c57d05511c361378a208b43112c06584708adf0a145af8b78894f245c25381d48a2b0abc48b44a79912245a245c5b30a2911ee276852a860f03ac18343638cae0d8a19dc6731726178a183cbe114410b5e0758b4719660a4211dc037061105fe0de85a08087010c020852e828f03a438640f1834e13ac28340e981d2337c55081470c9603c4074817f05ae337c19d848b01b6328c33c830704aa096423d823a8917214c3398aea88f7036c06a864b1a2211ec142826d05260a5451480e703221b7437b871f058619cc55382a288f7) (ReplayFast.packedGroup 6 0x1bba058cb1900020bc418188071196026616782d1157e0364240896507f2041c09784ad013229fa014c661058a1a143568a9302120a9417c853f0052151c2a9854d0532270440c88270162209214cc20f056e20143fb880301630d344f484f5016214ca014c303100e03642408029025d07a640482b7138220aa01fc001058a007408f822d05f20bdc14c829b05560b2416582c70646190c31f880f10821e2c41d88350f12210c42582f1048a17e4131826703d20ec404a89990976211435585cb0afe181c36785870eca2ae401f43239382203a067c0cf19390a6616282990c7e198442f826b199a0a1214cc127058a007408f822d05f20bdc14c885f1062218442988590f1a0b3c16881e303aa219c692843f04fa2fa400f857f0db61c7416183230b961aac28d84bb024a04d4606813886471b6c39686cf0c0e1bbc304858907b225ac55c832316ad15fe51d89d0887f0a140d281b7037e2e5c40888630816103e2c98ad30c8d0a66162801d023e08b4135840f0342087613c815c8343047c16282791526044c62f82a505f20bdc00e82cf05a204c4048821d0d5612f413585c904f20a9462f81a1043b15fc1a98d21181e292a0d0c2790d0a1ab415281ef1526044c62f826b024e1aac343858518ba0d4c6968d210776066c0d0821d012e0a6210ec6db043a1c7416141a18342082c0468b0d061d087636e8497099611cc0cf8cd7087e14f449085d514de2bd42748b690a0e10640d3821c8bab226448185d51201172613c853199a60a12207c2c51526032c65388f0843b041c0808021145206a410e422d936a08b208fc11f003a103c4058b1f01d621321f8ca7f0959047e00e88f307e2103c40585c9056e20b4156886b058a09e415281fd040a0a9c06c88d30f7a0be417b8001109a032c16782d1020e183c08f88fd09022b544b284cf095a028453f411f91e6198435585cb10d609e408f86b10be61b6445c85530c120d7420f83f50c8e14c4225460f892e12d44b288fc8b93198400e82c513661a9c47e849712c913be0d48506881f0074162884d058e21ac13c826b03290fce163884c87e3007448b43e987ee1ab458a8abf100d0b565d08af4848b0b545a440cf84f22a4c1528c5f019e15fc1228cd70342082c690835284871ab41fb82c5162a212455f82c7100e219c13c826b04850f8e0758984877b15fc12285f286a70e8c1a9403f9416132c55584ad007e0ef456a43c987f210721dec10501b625521d8c9251686247a1bdc5af16550d4e00c893686072c5434242f19926212216acb8700de0224047c08f0533061c09d41f981061c4c37087610d961b540838ad5049a12b40fc8bb9000a0162126c6e10ec22b540838afb095a13345dc8955004e107c317863317e108b647982078d5e1a120eacc9310d506560bf828482631eac0bd8b18823f23544d988f3192623ba08dc1411649044606c895681ff05240a68984815f22fc07f40ad892e1fd2039c867058e212200ec01d00e60004157886c80e70abc05780ad003a19e4162883110c219440bd847f099e2f9c24b82bb03c602e433080730d761a9a05cc3cf0822115442f83f701d6281c499810506220d5c1a1804d06f6215a039c7ef1542125c16888530f1a0b14000842f0cc21a9c355860f0c1a184c2e585e90bda179c16a88651296218c03984e7152a14b422e828d039a12b44ff8bd90eb902be1578111003a0b14418885f0fea0aec24b811b017202bc2e586ab0c7e270208dc7ef0fea125c35886a70d52197c2f6886517ba215c5968183030a1e3a088c2c50cc226cc25a86b10d56172c15780b9803a219c00e80af036e0aec3f782f703c6181c2c2858f10c60a143218be90a2e07a459540af8cf22a82056c01d03a9019e1328a5e803b0074467801d058a019c048c8c300db05ec58240678002235c1e083c300ce22fc330838d07160e14040807f00f612d435582b9168201b415d87f880db1e7c13c82a7054a044c122840f0129019e3278bb480c706dc597401d85720aec1628001003a20bc4068a7704d62c743b1401d8576018c3f68063003a11fc26082bb05f2104403386490cc2197c3ff845506a60fdc0758a07062210ec08284cf197e013430c406785a20b3c13c82c5054a0aec15c80630fd607f400e84c1082219e43c082a708fe0be4033800d0026046c08f881d141e02541d2806d012e1b3c3a78be3099e125c1e786ab0d4e1aec2fc860d07c60ef41aa833e80cf09e416282a505760ae43f581fd040a29dc15384c105f219e43b881c300ce2f8c24b86ab0d4e1aec30686130455018e4d882b9101e09e416282a7022609ac084801d05720be416782d1015a024440a878508fe00540c48095012e1b745ec80c900c61b02056c27904d60a9415c820701232c343ab401d85720aec13c82c500020a9400e87c311fe20bc406820503fa317c61183cb13e1007616282bb003a1fb4421826b04f20a9415c880f14ee07f43c583cb0761007613c82c5054a0a9c15c82bb05f20bdc00082cf05a2032c00e87f30f021fac400820503fa02443ff83c907ee03ac05780130172046c04a80970dc21d84643898507e627240568027020902be15d801d058a09e417b82a701960ae43f58801054a08140fe80910ffe03ac1fb83c914ee1e043f982d1059e042417c80010ee2321c005801f0386))) (q (ReplayFast.packedGroup 6 0x1b64228890f12fe149c4ac41ad8f7a229c2c28323120e13e459f81ac8163244c46a80b0845b1e9413d822c848713043de88d3117211ac36c8749121e073c36d422d86aa091c59c8907062e0d9420f8343048500861508aa1036e016c05c884d003a0bf4127822d06e21944435826f052608bc51088f309821ef43df88a711a6083c0938b2f0f4a062413d80211226328c0fdc65105b6020c38786cb0dba09bc14a80e305262f640e981e3043a1734293863907f207ea130c5470aa60a2c487422d80b60a8455080b9109a1944435826f003a0a4c17e822f049e288447984b50cc20b6c0db87bd114e234c35386ab11aa172c1b78ca301061b74365870f03c606240ff41e38e6a194414a80e3052628845ec894703a6041c1168547004e0d1c4bd852a8173016c15788310ca2214c3c6820f003a10440db81e310c205ec23f8be705fa2ba4267849705aa02e406d866104c20384142885910a609b43228a4d123a112c22d834d10c9078e15781e302c62d7c19f43238c16194463a8c0916220c8a19fcbe91381078e157883103c606dc00e82fd049e0cfc1b8c06f18f62e1a010c6b10041078e0db81e306a718fc14241e3855e016c55181b70ca2078c00e86a70d561ac42e5886706a60bec303858f10c6283c321826d198e27d21a9c1b7003a0bf4127835306df01bc6288b8686a706dc19fc2af18cd0ce610a82170a0d0c8e599831f07c20a4c5c2874a860f164c63a42618ca20a4414a8a2b045e18c438b87670c02098216ac47f099e10846058107004e180436b42cb827202ac09a42a1936209e4047828504c604541358139026a02ac3eb426382fe0ae4001424788220c4419f841f09f20fd4323408f8026002c00a8c390f7d016e253801d040e324c47d8911109605ec02d88f1011e321c386886880b7129c02d8661054220ac64381b70d0a3484165869f0d0e16bc37d840908e2032c0ad837106de0bbc1238262859734840db866119260b2437d8687081212e40f4851b08e20d340658ac506e20dbc124826384c607b2164c5af0d0d0a86253820711f6324c488817b011f007469a405b894e1044150886905560ab441588091a4206dc1038af706720a140db8b7900de016c01c81e7011e2e1a150c4a7003a081c6498c8711f632a4488429d85da03da14cc25512a9016e02d81b900710a2e36c88b884870fd4225414991b2243c5fc85cb0486052431a86510a9614b41458b1e8487229c46980d902de00741168149829222e2116c6510459088e1fa822316161112116c0ff020d088e00e83f50c6e112c0708294843b19d433b868283d3102425c85a08343197418341498d621b3208fc3770c4503fe02a80531239033e08a871880e716cc2b0861a804312d43308bf90bda0bbc1e5815b00e60082058c9b3096a19843df86a30496179c17783cb02b62cc445e8073881211c2010c6a30bce2cc41a9401d85f20bdc000801d0042246c03985850f86235c3e082c5123202c440682ad01b20adc436882f152609e41528c5d15ee29ac2dc85c303fa242426089151846153408e8101012a052404b8c0918e6182c303831d07c208e450940b180420004162884f058e21b413c826b013330d414240738002008400e8687123500fe342891a805316dc3fd40218052047c0108279007e02c43f78acd034100fe01082790c7e047c103822d03d21a1401f86ad00e5008608f8029013202c417c81a107ee033c10e8abf1a4a2c1407f84c105ee1fbc16282a503de10bc3f682cf01d604141428021034a06dc0df8acf13da200a10ec1a1101203645cc884a8343081c4008b1f01d6210a067c3e90d09026608f802907ee10bc17c80990c9e03fc6588223160a090c2fc8d25019e197c0d082a1053a0b241638aeb0c72211c49284ed0afe0b5436e41a1819e197c08f80290132090c32782f904462c142178cb101fe06840f1883110ca15fc16780eb17ba1b6c08081050da2036c02c41a185f20264014811f058a088c1218d25160a03fc09382f704d6087416282a503de0b3c075810500420a140d281bf035e000c0de89ed0ed5033e08f8029058a02641218223040e10bc20880cf007f0be4014864f1a4a17e4582842f196203fc08f83f705ee00fc15082ab053a0b241638aeb0c72203c1d8857f0dba2c0c16a403f807e20c2067ca930226033a01fc029023e081c21782f905ee0b140d087f503c600fc26180b88487090c34240cf98be033a111c207058a088c116c861058e210a111c20704d614c204cc09903d321a4163884a83ab088c08b8138825f0f7c2674099858a09ac1c4403f8c1213342e5898a8053000408f801d058a08b401f802904f202c404c40f387ea2afa014c03f005202c615682c70fd900a601f8001058a007408f822d0052026643087ef10b21e3441881e301b20b3c16881d510ce2b544b2857f07e100a6162811f00020074116803f05f22a4c08480290f4e22fc475884101321ffa014c2c5023e000400e822d007e00a442187ed01b2120458f8965164e2b5455580f30dea12b2014c11f00020b1400e822d007e0bdc0f48a9300520be408486850d5a02c40978b1316320b3c16882990afe1b74367871f0eca0b0c06c896515aa12b214cc9c1104504be17b8b1305f22c6400082b70fda200416782d10afe1b3c3ba8285034a06fc4018593166e) (q (ReplayFast.packedGroup 6 0x1820b4c2cb0799055613782c71441054e0008c2c826716b427b40fb890e282a07cc0cb01ea054c099401d81f2129c357801d136227044348b79055a202407d8a2d029305440c381318112099c5c340fd8b86326207dc1b70add03e634284a6819f159c0dd832d14e102c64df848a803b007467c882a812318f4215405b8002013615c88e680430d6c02c401d980a20ac10382ab10d209e43ca8389102e061c08a82ca80030004010805b10da0abc48d801d055629ac417401d812200740008021109e016c436826f009a0abc48d868509822c5c155882f15ee2424504829505b6328c343858511561f0417d80f902910246000802100b621b4427826f009a0abc48d868509822c5c155882f055a2bdc484854d003a282414982db1946348434385af1846117445588d70f820bf412a86dd03f6062c572405b8042000402d880d056e26c4417405b8002008402d80210002024448d8279003a20bc05888ff02f60bf412c89150c2e0a140aa8c3481630084000882f0122246c00e84c10d0a2c5c12c82fd02c6026e13c8285026a045461a40918002008415c882f00b7003c13c80cf06321d8a026c0011232008602680911512008402d89a1040e2b0c544801d000202c415687f30f021fe4403880105fa328c3f6825501fa194413782db052a0a4c36e80db145207340c5880501361bca058c01d10c2219c3f780d902620bf2048c04d0042016c00e8207012205a40bb817b05f621844218303055619441378823052a03e43d588950d0e2bdc2c2814911ed02460008021040e049c026867900b600740488d3501620bf46518b19049e095407d8189035a2c14321826d0c7e191413d827d03f2000c122824f0ca2288414a829303fe03840e580db06e20c2c3bc82ff089624743508a7c83132c6409388611086225446181fb036e062459783710fa103ee048805b003a00840268001040e02c417e8255049e2c646518d35024e19e407d8b05035a09b40fb845d15ee1a1c2c281f9048a2c14692865105b6288414a829301c61b843b084ad0996133430181ff01b6105410e8a6f1131087636e896b0d8219d468941ff95f603f20fcc8310586194414a80e7154907de00e805b009a0244010820701f606b413e80b10c7e1a1413d864504da190c58282fd049e328c69081f703f2036c122865114420a4c0e581ff0b5e2cac18582ff073e29e448e87b283ff0a4c0e5829501c200445f6830b05fe112c48e869d14f907e6582801d05fa2c64651800115f60b2407e8ac083ef21541bd8a94835b27040584131803a34d4098883081f7008402d804d040e02440588d21003a34d4093867910c2210c44a88c30f5609bc32881b7165e288414982fd194623ac117824f03f606243e8836f1656146c65040b1803a34d4000880f10461e1440a881b1022194413782db14420a5414982fd194630ac0e5822f01fa1b7436580db01f62f6439a891d03160d2c413809b104a06fc4cb89e9062220642a983648137153457284170cee09d2048c021040e049c026805b003a0bc418186511632024417e8c9310ce227c155826f05b6288414a829301c608bc058893c809b0084026809b040e2b0a04dc29b009a06b40fb89b1013504c612e8255000204c4048810101ce03ac0fc409b803a34d4000878510461fac40d880f01b2026c17e8255163e2e6407381f883ef06b402689b1004207dc4118ce50fd507de15b8c93100d06b61038020809b008402d801d009a05a40bb817b05f6081c4d883031086194413c8163104606b407c8285052a06940df88f70a9a164c60341ad99da0c0c3d588951476052447b8d2d15a229a20a4c54d064501364d8804d0042081c093829b0cf2016c00e82fd003a096412a825d10461e1440a881b0586203c39087230ca21b84073829513fe09cc1388b66809b007417e805b04f2008414281a5037e06bc0ee81e5192620a41eb8903042e045413589cd05520bac4858a4b0416197c1984021804201340a4886b055a202a0a4c2bb01730abc3f7404d804206b4426880b01b205bc469801d009a23f424082fd163e041c4bb8ae9099e039c013835d05321b5a026c021035a202c15b882d036e016c426865101b205bc3de88a711a600740a48ca305fa2c7c083824f04aa038407380e301d6013436e88f30cc212d413081f7170a1b044aa80b90526062c4fe890683ef194406c8053004e22e420f86d9044502e63de88a711a62e14149891d039602e44874149804206b4426880b163e00840d689131016016c075814911e5078e15c89c10fd506b615d82b913621faa05cc55903d900861508aa1024e016c00e80010172234c45387bd10d62134328826f004223f40bd82db14420a4c14a82fd01c602c4328886b04de0a4c11787bd11a60b6c36e8a2111e6198412788fd114e083c0db893d0bf21aec07e8bd9031207fc1b8836f0d4903f6692865104de0a4c11782db01061c3c36586dd14422b54126896b03ee15d40f140b182f6007417e800115d2271c051847d08e6041c25680db0ebe1d744a386f70ea206440878675054500861508aa1036e130405c886b109a09bc02d8651114e234c093801d05b62884149829511e6038425a802102c605dc17d80f901fa08740588261048621ac1378651052a03845978b5f0cc21e94116827b0359090e25a88b90486) (ReplayFast.packedGroup 6 0xee00a800b00261f443c5865112c203ac010842f08b2115408d84390942125c49981b30ec610443cb879f007606b411787b109ce0504048829712a618c4138827304de2e1411c872b0d8e0b9c1fd80a10dda0404267812d017d024627382c506aa1e2c3cf8235050e14a44aa863902f2027c05084cf0c121edc2b38091062214142c2867b133e1efa048c04b008a0df404886a70c221aaa117c01512c21e2c32880eb004210bc22c84550016004c3e881b30ec6046c49981ad0872128424b8355009601143cf832d045e08d429481410aca25541be809f049a1edc622842b0b4a0f941bd422f865a0b1400a800b00261d8c3c589530b96024435541ad8a3e005400580130a7e151c0d687b7065a299c1d880610ef5046e3c58651002a002c00987d103661d8c1aa80eb07ea18dc510829702361284218826102f204040828023013e0284267822f01f207341fe81ad065a10aa1fec63307ea1e7c01d8ba708560c4419687b1138a14141d78a26845f008402580490cbe08bc5ca85cb0bd21ec43db854d0c11098611a879f00761b6c368812302020414011805882371e2c3288637144203ac14b823507fa0ffc31983f5002a002c00987d103661d8c1aa843d04c207341dd811b0e5605041f4c1230209050601181230201046e3cb803b023605040118d1e877705e46954377939a00bc2824261846a0d54010804b00921e5c3cf87b30692197c39d87350e2208bc2f487b703a62e540c587b10a9a2b84283422f98320ddc21541b38f1603ac24f8261087218dc317829716fe14a42e587b30abe3062010c0210f52002c00980150fa225840d9804b008e110c24b84cb024705ec3c9402183661e2c328801512c2002c00987d1011a022c04287970f3e00ec07583a312e61e4c0bd892d12be040408284cb099e008c24c80a100420a4451582fd045e1b72010c78b011a022c042800b058a0b1c167878f17d200843df8987040e048a173c7970f3e00ec4f282e702f21c9c08081050046251a1d1c015082a25820d9c78b0ca200544b0800b00261f440d987a907d20eec1d1863d084e105a1ddc0150016004c3e887a90f1603ac3cb803b144229d41388273098a041401186c70dda105409680de87470054005801312c20e8c4c3841687470b140058085088a1124235812302761a1c1dd83a30b5e01da091c08b0026048c549446b802a002c00987d10f16258432881b3011612f422282c5011a02143df848708fe1dc44b9877b085a0b4c3b186a70d561aec2f3813b07720e8a224c78b002a002c0098855058e1e4a222c08b010a061a21fc58f0c0906ce00a800b002606cc20bc783082b00043c941b38096011c22184970f160234045808512ce2ebc3318661062203e43e189c307121e3c3828a43036625f434a86970f7e1edc149862d0d0e148c2c285b10a0a1ec21f4c78b0ca20234045808501d60fa40808973098a0fc621c83f5084d0fa63fa80eb14050f2e073816b02010ec629f85b112e90dee20283a286e706fc3d84207811a005434382a518be317464a83a28367198c33080f9195e1f0a0b3c3d91802343c24f8485099a312c0b38bcb040e182207cc3730762243c3d986870796201407c8283037a06ca141c8ad080e30f20d9c2830762243c1e588050d0e06cc07c8c81022a0dea019c39518ae04640198c8087970a0c4408279056e2704413437386e622021d8c88107620ae441343b193620a0e4408865055a219444082af100a0ec407c41b3921e201407c85af1a420a0c0d9899c876322040db82ab104d0e7e33584750cfd0e26339896c83ab177c3ba849b09462a7c39f8483099e05e436741b3850a07540d9414381ce040408d814312550596073816502010dee0d78776836706cc142437391c200043f040f98fc2243c440800111c20a1451e835b0c7e191413e84270d0a18ec3bb832f006a0d4409c80f902760cc426b844b08b106ce0e181b30eed0dc6568833713be00421b7c58f0a9e14121adc27b00d50a86326854b068a0a8208fc42708560dcc08f42818cbe2e920b4c281022a05a21a0cbc30a0d0cfe2a88884866311b450a4327806a0ee41a0432388920de218ac32f064e26da181c825131a209a164c2c910250bfe1d1801b00220064184830d08490bee16e833a85e319cc5ad42e9891a19fa16ac66d0c710b262d78d2e8587036c54742a181d606845d38c9f08790a763368850853319a4590428b8e621d32130c49f087909361be83cf0c11091e2e6847a848b15346414149863201bc5168279029204ea121c55110e508fe2ae82318cbe2322116c39507421712111c3f7130a10dc0768940843b10e421b80ef152d081e348869704622eaa060c563047d02fe08081050046037c06080bf0c7100860bd84cb029a2c1458c86e10e521d8436586eb0daa133c15d8001095a0abc17480eb0202041401180df07fe008449941ff839206d418641fb82a204920fccaa1110e204c0fbc2b310a106b63bb85430ed505060a088cc8313014c18a836882ef0f4c1ee8afc82a70f1463285e080c3054c030882d15420adc13c880b147a06bc1318407022a09ac44b82a905da0bac07b820b0cc21604323406182a6018455082b905761fac51e8263022a09ac14e889680c3054c201866105722a8415d82790fd6191c51e81af04c6045413582a905d6))))) (q (q (q (ReplayFast.packedGroup 6 0x11622d0c4c10d71138626086ba878f13041e344bf898212fa25ec4c10979002e270800a89b7136c00544df89be002a26ec4dd0015136626c800a89c7138c00541838306002a258c4b10015134e269800a889b113400544d789ae002a228c4510015135626a800a87db0fb400543eb87d6002a25bc4b7001512ce259800a896b12d400543e787ce002a2bfc6b1001506160c2800a89a3134400545718d66002a2b7c6af0015114e229800a865316f4194456d8036006400887528abf050412680848abb06ec07c455b8aa62d122acc3c3078a3102049c09311ad155e21b85558c660f041e2852a8a7b30a447143d187a2120c267436385ba0d8a29bc68f0995002e005887c85970b2c1e68134801714dc0db800b147a15b229dc67900c108fe0d981d9047d0a2e1d3832105160f8229cc62d0a0d023e2e5808e8a6f002c33c89b910f914d62b289ea85ab09bc16a43b182360ec2279cb3f137d08c601080470461108e1968b81084610aa1a9c5b106a5052602586a28017002c41181b709e624e459781490fa113ce43e88010dd213cc005c87d0ae2083c43e87dd0002237447e82ab10c228f434381bd19a6002c08a8c808a67095416782fc8a6304b40464527889e098228fc2170a19146e2278bae85df01240e28582847b2a1c2f181d301c62bfa05ac1ad016905861b6831117ca021205ac04b025a1a94351861d016a058424c823d05dd140e07585e289fb015451a4017802e08040078c548507100c0a086468017002c1414169801605a20ffc00b03fd0c56005831485f7002c17d423b801608ea19dc00b0675019e005806689f7002c51844f7801620da27ac00b18790996005826489db002c44744c38016266a25dc00b10e10c260058308861f002c187439d80160e72186c00b0619129e00589a88933002c3eb43cd80160f3204ac00b0129122e0ec808c88f7128c17984ca88db113c220446b8f42002c3bd8001106e1e0a22ac56707de2fca224c3d30311111e43b8446888b192c0a343bd8a3e0ef207cc5fd01f10a0614080f8847f08fc07c43038a3e0c0a118c23101f10d8e1b180f88887276407c42d785ae03e2218cc4f01f1107e5a180f8882f265c07c441592c603e21fec93f01f10fa652d80f887731e6407c405180a203e21d8c95d01f10e8e29d80f886fb2e5407c437b94c603e21b9ca8101f10d4e50680f886a3296407c4329865203e21a6ca6101f106c60d880f885cf277407c4261932203e20edc1db01f107660ec80f8849b0d3407c42358bd603e2117c5f101f1081e2f780f8838b179407c41b389fa03e20d6c65f01f1050633180f8825b157407c41238ab203e208dc55f01f103fe2ab80f88123156c07c408f8a7a03e2046c53701f1022e29a80f8810b14e407c40778a6603e2025c5e901f1012627d80f8808f13d407c40458a3e17da01dc51f06a100862aa80f8802b147c332400b80161eea009c5a50c35002e3bf8021010a023404587930f1600ec3d481550f1e002c5f480131382023a009c08d0116005400986850d5e0bd41038503054a2704105403b80420214046808b074630544b9402181160214046878b008a09bc3c780150016004c3e88961004210544b9804b00761ea43b18661008e100c2258a3d09721dec0bd80768043022c042808d0f160114137878f04e609c431b863100761ea4328801512c2008400580130fa20244634869505ca0a241dd872b01fe036c011802d12e6113c51e879d0092046c46840ff811a022c042810300a6009c3ce841f089e25ca048c03b0f520084042808d01160e8c4b9844f0096125c02384030896198c07c804504da2904188811b0509011600a800b0026258420b8091008a048c03bc08b010a061c01d87a90042113c3ce8403002a258400580130fa2012c02380ff0896125c25f8bb90f6e324c3df894f0ee204ec52083b91292071403b4123811602140c38015008a00ec3d48021089e1e7404889610806005400580130fa2022c025804706a6112c24b84bf17721edc64987bf129e1dc451e89f2823706944c6837281ff0694009866301f206fc00187b1139a16142ce86870f7d01161ca803b0f5200540058013011602143bd8187024601141ca808d0116021400a800b0026000c0db82b7055601dc3b88c710f1d01262a88372808b0054009800b0ef61e2c4b0865101220bf4127803b0f520084227879d08061f44024804501fe046c29f81ec81ff1e2c0258049008a1e5c3cf804701fe1ecc33181ed0896157424b8bb90f6d046e00a801300161dec01d87a90042113c3ce87d1009201145208311067a0da41ec87b70236093c63b41238f16012c00a800b00260b4c3b1866103d1046e3c5800b05fa0b1c6334091802a2584005801302461f4201dc0150016004c3c587d112c203ac1f480150016004c3e8878b0ca225840758021085e116422a811b08721264250893303661d8c208803b14420a4413882730122050439589c70f2502fe1a4873903a502461aa878b0096012411b81cf0f660d2432f855f0e661cd429b872f012100ee00a800b00261f443c5865112c203ac010842f08b2115408d84390932125c49981b30ec610441aa82c500761ecc1a4865f0e661cd4355872f0b9602462f487b706aa012c02487970f3e157c5ca85390f6213942a68ae10282141430283a70641) (q (ReplayFast.packedGroup 6 0xc1433c82dd05a6074c0c5843302ce0b02219c53f0bbe15ac2838123025a240a077c005093e194407780eb051210e421e82970c5e14a45bf42898c6e0a2421c436986d20a5a0b9c49f0c6605cc21b4369886633820b9c62d0a4a2dfa077c005014b0b4c3e6407989ea0a1202bc3530fcd0016486849f085e194467b8305125626ac34b897d01de18bc338866f0b960a4c21b81cb046e0d0c294808d153e14fc26480790752020c10e86010da21c3c1d6836900ae00140e94079893e19444d5867119ee10bc18286970cde24ac077897d052608dc31784370a522a7c26484cd0396172c1a1808d0a7e224c55e807917ee05cc0be8369075a0f1439282c081470294264407980f2127c217830513561a5c051862f0ce219bc21b8a9f069213243998735084a1dbc1d7860b0bbd028e24f80a2830304040c0810286bb011c045428b870a2f6c1df42418c8a09f4223409b8aca263a04cc00d084e00fe21584530679008e4448023055e1ac44364023848223d43f48889109e008c0b1816f101a026c33b4023848223d43f48889109e05544368023154e2422011c91b0d4a02643f4884f007e222448c824111ea2c5c0aa886d0d0e161413c80eb0a9a040408289b1050a2ff4011882f034a0964546850d06ba0a2a04cc24111ea1fa4444884f013219de0aa886c8133246c01f80990b41090648d86a511d200fc33b81bf0d6e16845ef82408cef1a9447486770d6f11344d64677807e246c2d086b710da026634382790b72169c33b88a901311ade427803f0d4a23a444487e902f6168420182c705fa0aac1278a39105e10ac4a481b719a91ace0df832d008e146201fc889007e21b4342891b0d631a944748a1d101a28f44d881bd186a1abe20381150cc900fe157803e8d4b1fa400088888d4315342c78c088a970ae4157881f18d62172145c50d0516182a278c54b187d0bd60c28094829312cc0a4408785ea207c43c82b9010d1106134873c879b12d4220422989e208a217ac08710f226c42ad40ab85a620fa043c68511cd018e08c8c5f0156018c1e68c7080c702ac031881f057204dc473808701120b140b182f5192614f417e40ab80c6207c155885d04f204d405583cc80c724e40318a2d0f051a7e2b3861c8ab70abc42e43198ace156a165c00f04f20b2c57183190f051a0e3338ab285970464165467b880a248a33bc6171845004e0e28012829306b40a44665990225c409c466395a234b400c446d8282100c236465f8e620e32324cb8300b1189e4c681ac8c470d141ec8bc7087610f402983ff0942251c1c541d58b9601da0c0c09d030101b603681d482cf01b40b3461980da2b8230ac06d158d124603684908c2701b44a1406580da01922d9c06d0b6518460368bce8c1f01b45dd42e180da0b821fdc06d07f518260368ad88c0701b449e460180da2eaa2fec06d156117de0368c588be701b459e45f180da1c522f7c06d17a917960368c1e8b9b01b45d645c980da2e6a0c0c06d030115b60368ac88abb01b4594455980da25aa2abc06d16111556036874289e701b4572446f80da1afa21fc06d0d9110960368750878b01b43a343c380da1b3a1e0c06d0dc10efe03686dc810701b404143a980da1b6a1c6c06d0e810e2e03686ca870b01b4514428180da2552123c0190036004423540af88de191a049c7c70002204a040c4ad00da1d7c3ae87350ea20d1c123407f849a11441bc406d90ea01b42f288ba80db1724036407b88060a0402384f280db024c2e688d70afe232c467838d07160e14040807f00f60f141df806d0f5e0ea430288c70b0a10fc0df8983115d01b603688d3078a0efc2c7854d0c09024e4678093015e155404980af07860f0445f84250fa9155603688d3096a156446b443f837e0f141e083bf118e0d845118604815f0e341c58385010201fc03d864b0c9e02bc46b43e7837e2952049c557115e024c21f88cf07ce17cc46b89870ada2cd40d686610aa9155e049843f07d613621f3c3e709b110fe1e183c1089a233c45f87d50c9e109621e80eb1075024e03688d31196024c21f88bf084a0f141df86050b0a165c40d85570ab910fe462806d11a6232c2c78b45084b0ea4462854d119d0ea61d48547119d0ea61d488af0aa6233a1d4c1bf05cd013e07f8047009d024e03683a90c92198404943a99196233c226838d07160e14040807f00f6256c2f88425007610fc1d487ae887f01b446983c5077e10fa212c8cb119e17c42268403049a22bc21283110bdd17ce03688d307860f14333864b0d2111b6126846c8be3151c2a9824d115d02ce26e80b309b117be1e083bf06c117262e488748aaf19641e183c10aad156e1f586228aab22fc2a58659078615541f240af896a02ba036c8cf0d0a173446b806d115e1ab44658a3b0ab51736688883b05a621d2036c06d0be222fc43a88cf0bde22ec2e6864b07860f0466d84268be321d403685ef117617344d645ef90ea10442f5c001126917a60d981d90abd179600087d480db235c3ea806d0bab15bc342406d80da21d22e6c4530b9301b43ea42238cba088a2d9c65b12390cee32b833a843b197410e404180823342058c3950161051632b814487cb19646454067810e019a178c65705e10e2632b838880e70f9403945a58ac6299a260c4c10d6d116e260845a830f13040c344598982) (ReplayFast.packedGroup 6 0x17c20f4c40308b105ae2a385d30ca22acc3188653052a2a7434b407b82d60b9403d409382e2282a006c00d102501e61978428806f17e44bc869e801b01e40068811006e0b141358adc806f024c40f8079001a00dc40840798fd601e45c541c188a619ea0dac57316ed06c61678cfc833b05b416882fc829f0fdc2a689d10ca20c7418f814f0a660b3c12a86070c1608dc263829304e2088a0a7cba10439051649781cf059e09fa097c89b05a20a52095c17d025d01e6049881f0d0a01e44148571001a204440786ad105e0b4c01b87eb02ea20ac32887850f8e0bf44d1807b0c06026e0ba82fd138e029c095810680f7039c0a284a3029d01e640f800d102201e43438ad1080216f403d88a906e220640da809b0ead01e640f868700f217e42e283b7001a204413c8285086e10aa092c1a50509037617b8606819b0c840168027020d01e634386850bf20034408857b072e09e462e80150c8e1a6c2d0809915b900562038078801b0a6c55082ad0fd603740068ad1002a20640df835c801b1f1c14d800d019a2082006ca3908062064215807b12920e5c1d0813b02720cf40a8800d02490376049881e81770004574889b07161bac3788d010836107401680bb01b906662b88684832315443288005155a0b8c24d8693071a08dc2ee8735150a0a4c1a58271128e17bc029836482130a6433f859b078901ee00a86850d0e0d5403d8821021220bc649856f0b8a11641db842c8213203c3e380eb1056194440a8785000a15c440988290b8a0b4c65183a512562d1c14884a5095208dc57e407b80f6204413c80150d0e0d5420180fb885622b4646828480f71f1c00a80cd1042100c03d882f0f8e203c4158651104a0334410840306aa0bec2268a8705e208dc1c482db0aa220543c28813055a1fac21583111292343409d8139156e05440c38361012e14a4372407b8d0e324c65640618c8a07fa00ac4bd101e1f1c1aa89bf00c220bc03d810901f620a400a8141004220841a782d705a6204a00ac82d0c7e00540cc81911021066641682af10250646407882b0f8e20bc1aa8651033206440b887eb1956125c63c8c5e8323203c415882f0cce117432883d103221fac6558497148631a434884cd05ca17641ed8b40833310140cc41918576204a07dc80f0f8e26fc030882f021220b4333807b080a0cdc19983550bf2171c0c880150ba62b6c1788497102211c462380cb0fd6129c226817101f506464078141104203ac2f1881103620642084c07b0c7e01844178355021220445ff8687115220a42c289cb033a05041a781c0833b10141aa80150a92066622684b113a6032c25341098f8e203c13782dd0ce60664410814115662ffc414407b80c220bc202833706221f1c03d8109105a191c287868682131f1c1888337080a0184417807b0212204432384f9032322a43ab4109901e1f1c333835504de0b742f183890332038424b8821089600ec023812306c501ee13684c31022203c16e8199104219cc4158651102a0a5454386930d2a03841448237092e11c4225810906861da434c83650322014c1c24061866e1f1c4c3807b033a06b415088130ade01820cec7c7130e11344108405096611c40f484ed033907a63e384f90c8e12ec0cec811019b203c0aa881280f7101419b831110560d5422c84b90cc211c40f48343007601ec0668757033a08c4414855318a512f631d842b080e07fe0ff828483ab1614288850f03aa1812257c50516d2139c25742a1901e20ac226882105421f1a245c0d500c910ce30384330c09115e2468a72889309cc5b6444787522dca219c0a70be1108e2268bae869b15fc1a643af8a5614bc11b81d086070ebc2824037806e28f2160c453084e0b0421641b5836a2dea07bc11b0bd1026e27c809a806f00dc0da81c90d5e1d5a01bc0f7080610ac01b8665022a000a07bc0f7086e206441588250aa220840d2842b0622142431a87c70333288440740f7834a20ac07b819909f62f5c41283110606189c0a08423105d06660df80f7086620bc0d681a5105620944e685850d0e0662219c44f0847108c41040f79056111c229844f104210cc2278453006609e407b882e833306644164447884e10de20384f4884720ac2118453086700144074423884e101c0014199902614ec3e340f781ee0a9c1528113033212f461940f785da03dc61d8002880316ac5aa43ef818e03ac200406787de019a1f8c0490b050f3640382ad10cd0eee4c08af106d310945f7435f889a100c33083cc86bb15942114305880e0c32005c3ed00150b06203832f06190a260e5853f0b96148c0a0835c83c7137c26e83eb08ad05ce22983eb09c50296052880b0f8a03ac2f187ef04f2078c3f840a58fe21f1407587810fe6001432882d303422d1c148892b068614a411b84a9094a1a1416b85710a7e201c65183bf17962a5c2248a2a800b127c00282d3014a0b04443865118821f3424f80eb077610f424f828905c60b9454b81730a4214a41b442c1800a0d5405282d3093e10bc344865109821f3422c80eb06be0fc404341c1808e048c4ed848b073903be0e085348147028c26540a5800a03bc052416783960a345cf808c81df127c0758651087a0d0c0028289052e072c07784390c5e2dfc2e5808d0a7e0b8c1728cbb0776020c3b9870f0aba1c7c54b8633085e))) (q (ReplayFast.packedGroup 6 0x80e101800c8717083c2e3436b8b5e0032134c5ad0019099e10785c480df01bc006420184020032105c20f041508c62e1800c844f089c006422b84560032112c5a9001908262dd800c83fb16e400641d78b7e00320e1c1c3001906de133800c82d309a40064131836e003201fc285084e22b40df81bd007d04a6345800c823b220c094811d100e26c415b800c8253220c1e6811d9092047451e83d702d2291a08ec8830252219c08e88830fc6000447181b716b20dac516813102a2061a094c7e30002238c1ad86b711de04a448982c103ae055443341d786b609e44d88a3d0d0e08c40de830501f504a63f1815510ce26c415c800c821b13fc0eb8209034502f60fe800c81470894006402d87f2126c33883870c961a442eb8aef08f60a3456a829b1806028c265838b0e5e1bdc0168129017a251c583810c86e319bc5a8436b96be24e459784f686cf1f1407587fe86c718ac266425f997a1ffa0acc27b18dd054e27385d30cae2f144978153068e056439d87350e361864302860707be097a047ca870d26072c04741c980661f32063c6850ade1fa406387cc81ff072407f89ea84bb0c7452985c0806709743f380c70d120d8c10782ab056e1f2c3e28a3d0d0a00cc34385a106cb169c2db824686bb1a241ae800c86c7003412e87e7018e1a241aec6850d0e16e42d043599362003212ec9350572003e15782bb001e0032063c25d001a031c3f38935055e0aec007c7cb0f8a003c58e82790e6e13da12ec595018f24d406387df0d0e16fc0068231185d0476155800c818f031c0cc87e2818f031c15587cb0b26051c2a68935147a069465a850d080e2f32063c00d088a051c2a6893508221df43e786871a4216142d7824708ba04743e58673059a0b7c34a86930b9e0d6422980c70fa612a41ae860b04ba2bf418987c906c210d42f14359926a1a1c2d78d21130e091a08ec935001a1a1c2d78d21048e1614342811d0fa606e62298986823b24d4202842706aa117400681470a9a24d4208877d0f9e134426b80c709aa274c08e83590c5a13a40dc86070c16175c1ae41b9926a1014280824f13be00fc4a481b918c2229404a435d888a0f4c1ee8a6d0c221a521acc935028e15341abc5050622277a19ec6871a4216142d782470a0a0c444eb43258b6a0032119c60b04661812185c64d142d006e0758bd91a31006657b800c8023006c008801906150c0600087de85f7253400642f98fb6000446d41bb83760032167c5970c0d09462a98a4e82db11d42fd839e813f120c5a6409d87b210942ac873306961a641b3809f004e027412889a502d90a865d78661096a15bc4ad836b09b10a3663480a3077d0a2606d80d50bf90a1e06a84890bf9073e1a284fd0cb22fac07581cd039e188a128c58f149d06360c681aa843712bc3034219814631a44f1407f87d6024403f41d189ce0c5c18e85f282fb100c144416d8602197c19240c78fb211343ed4041856e19342a8821b06220c5c020825109ce08e417e817b015308743ec404184360c4c18b830109ce15443268043018e14ac1ab835900821c2414384cf02960ae4249875b087e16344e681a705ea086417e80a9051a0efa020c64d0aa2086c27380c70a560d5c0208313062e0c0402182a103a21c2c38882cf078a052c0b6817d0715052e0a584ce859f139c17c41d18c9a1544273804304360c0418b83130082031c2958357054214b418d81d10c720b3c21282f98b1a15dc10989cc85431d1415084250cd219bc24984cf099205b42fb88c0859f119423084c883a3064c5c281d08543119c23184c882a7126c5d140c7976619342a884e70086031c1c782a102da05f40a9849b0ce224c2150c21b17660a8417a82fc854319342a882a1071e139c02182cf0e160be40a9868f0d1a0b4c26584cd08c20d5c31c8aaf03260eba17cc64d0aa2139c24e828d09961334231846106ae18e40c98aae859f1dbc2b685e0854331341ed814b88be1332063cbb30c9a154410d830106260ae418b84e700860bd40638425087e1db4143875b0bc20bf424982a0818f086c18b80410c9a154418982b905ea0c6c27380430b1a17644e681a70432031c384875d050e0bf414683bf095a052a146c14d05a213341ab83ae850f05b40be83be818f176418080430e8a1b042498c4d050e0be40b685f707161d9438584ad018e1322143c4cb05fa0534139c3c31181031e1ab83af170a28ac06381b482970f6c5fb80a880830ae432685511766139c021821b06020c5c18983450a56291450f823705f616344e681a706360bd402084a1050e1d14360849307fe31340da827302950a1e11b8709077e0744626817d09260bf43ac8287059e251a020c3450c9a0f9421e83ff0d820104496828d18fe0efa17dc425087e0f143b6875b0bee178424985370ca90bd610b821513990b3e1ff81b4829719341a2852b046e010c1d780410e1e0ffc041843b0296322a150cc4d0c21086e27385510436142214dc473083508e611c8d30816b1ab405a4289889a0bea135c18305e9095612d89ce82b3174c1a3873b0e6a09540ac8607014e0f541e182e50b9909562c48599171a2e8c1c642318d0e2b446968371046232044df8513022e0a1413d84f683d310ac0f4842c84630dc456889df0856198c00d830c844719cc1b1421d885618ec00a41ff89fa) (q (ReplayFast.packedGroup 6 0x6641af841d05fa08e405040f191ce00cc05580a703320d7c20e8147023a192c44687a30a9a164c17e86071146175c41f83fb0c121c2c13f80f103a509fe149827f09de2e12165c2cb10b908e6166806310b9029e166885d11ce0d9c11c83cf028e192c34487a3010e09e405585a1006617e430b817b107e0e1c46f807b05fa093c05389a300c6180c1b2824705ea0bbc09685a2870f239c344808717fe16821b3c00d11ce1a2404385a1069b0adc0fe4239859a2174473834d126a0d7c20e819902f6133424b849f0d0e236c1b2839b047107f60fe868686bf0b341ac885c869b239c0a3834d06ce237c49a854d023a0d7c0cc4367869a239c166885d028e0d9c2d885bd0b56047444585470aa6011c45880ef098626f21b3c68711cd0d361a6893506bf05ec05582fc869b239c0cc811d1476182a19dc20507e10b36019814705560ab40068087059a19cc473864b0d121e8c098883f165e006446f833b023a168455982db02aa2a1c56f82df19460f0c04187650e1e12ac0e9846504e90cee0b481fd07ba0e342354301823a0b2c006819914c907062bf802281630704229832d07d6158466c89d5002202c432089e0820b113c201809108da0934130849701c2133408283cf14b9040e1f581030c3e2dd401142d1896a008a016c47300590a86322830084e7109c5c88300827704ec006408f8c7a1904339808e838b07141fe425f85ba0cea0fac445110d07c60f881f50c2508fe18b831d063e155a11cc2b70019075e220887283ab0be443d41c7846a18fc32181db025a022a0d9c833107e03a4424414d828e2212087c26f09561d7437b8425021e15d43b4414987b60642081c3eb0699037e0a48022818b08e40a68432816b2ff414040a58502040a050c16f001901c63f388f30e1a21aa020c311156a0752014c27b127500363f880b5100600a4406800d10120ae44058041014a150c4518199100d0106404800d016a200c05282f50fe200a440687c502f601c417e4029801a02d440187f10572202c06f8809016a200c05284e70a861fc40628505062212c43fe800d00821fdc28d87ed101203143f8800d016a200c052804109ce150c28381a90a0a00a425887c506ce05ec08284cf074e028432440c5801a1fc415c85d5101500a601480c5038e003440480b51006029427385430c9a1fc425887fd0fe61e04283850506ee069c18883ad0366108c2aa848f06aa1ffc3ac8cbd09e21c2c4a383af0ae60ffc5b741c7801a202405a8803014a139c2a187f1096201042838505035206ce1d683210e621d6415c8492818b003405a88030b26031440340298366202c25887fd016a200c3f880a5101200340148403038e010451b87f6838f0d7c22682a1007506ce3f882b90019031600680b5100616142ce899f101500a62308463014a02d440184e71012193431c845f070e00342a184b10f021ffc645802908ea202c21c80c50172037e2c28593133e201a05cc5070a0a06a40d38bc880530e1c22e800d101202d440180a509ce150c3f884b10052201c2c989cd057206a424a87591a521412014c00d0fe215fc26a86810b4e00a200bc405002d003605c80df0d0e07f400640df86b21fbc3f887c502f62024258838d014a02d440184e70a8619343f987810fda100413782c704fa0a5417e82930ee2038c54181cd003e0e1435e89c70dce037c083400d8d0a1754006414b87b205ec2d98bb902960b44139400d900e12c43fe8809016a200c05284e70a8620342d0800d178a1134229825e816b02d425887fd0fe20f343f782af10160e341d281d708ce1dc432181c6816b1fc40df828504f22a2a052c4b10ffa202420780b5036609ec11f87ed101a029414187fe816b1fb4253840f071e13240fe8359025a10043f780b50c86088c40644c9871e02e63f8880b06b202e21c7c7f1081e132413c838e89931fb425887fd050a06f418284c909ab0ae440544c989621ff414281bf1012324c40680a50ffe28e425dc0fb0d0d103e25887fd0fe2201c26482ab0fde0d6c13c8285034a12ec0de81bf0fda0c1440184a7081d13263f88809100e12c43fe84bb0f8a1fb432883590fde0b1c137815505b6328c14a87ff01c2100c29387f70d6e0f640bd85330dca0d84263c311067912f62018526897712c43fe88090a7e15342a988030d661fda258c7f100021f12256c1a51905129e40481ad0282203405287fe8947020c58744a18cea228218cc1690631127615f8725078909c6326854309ce2734282844906ee104c00482710c71119e13e83a481cb03940698100888b1f9c00088e688831f4c00088b0840713fc1018582886f20cc41f80010f9108b611688de83a30c7c0e840db863e036c4fd433d8c760c042154017883e005c1824301871a0a140e18304845b0c0443f400d867a0032107c20f04590b2e165800c886b11040064229845200320e3c1c7001910a64c4800c883f2c740064017802e003220ec20f0a790fa61f4800c87fb0ff400640c1818200320fcc20f03f110064e0800c81fb03f40064133826600321f2c5a50019033e067800c87bb2cac00643d7883e00321e9cd2100190f4628e800c86f70dec00643cd98d600321d2ca0f00190e8653b800c87070e0c006419b841e066a1c7c20f15110e3649c800c80d301a4006422184420032102c2050019) (ReplayFast.packedGroup 6 0x252411d831110ce05de0b4827b04f208ac1c18585140a071a0b7c16302de04ea0bac6850775057645a811d120a153c45b40d1865e18ea038c07110d60b1c443408d80ee0eb41a74017817a0a9200ac115054d000e029808d02ba000c10d801704f21a1c00a80fa802f086c0ba801701a2215a0bac685024205ae3228014824310ac213894909ae04ea00bc01701a30aac1ae409b938a0f0c1e28ab719d2133c37285250605005e10d814710c6214c2a8803302f60bf4127801710be100c2158311129204ec09c8151030e022403a838d02621a141c183da80eb085428f401782f6051c3258cef093e26ac32a819f17721a5c337834516d5000e0ae808d00a6000c15b80170bf206640ba81470c960ab417e878d169e20c404d807b0602180a00bc423002e01d41e9824680eb0dac3434017843604740a388b50c960e5422e84050d0a026421384d1089a11c4019812102de04f41b882ad1762328c58c83bf10ae214c42f842502ee20c40c48b851441000e0ae805304360adc20f801707a603440b5868507b61a1c04c836b006611ac001824702de080454882fd049e028c03a8089043d05ae1a6805281a309e454982a5074208142768246811b014c04680d1028e064427385430066057419c835c82bb0b141698cdf152609e40b58279022a05720c8c0d1028e086c4228005147223b20b5c2b708010236068821b039202341628cdf15260d64342868707b60d9415b8118811b05ec17e811b02d60d6c235830504fa1004142825903ba04741b686850d0e1834046416b837a0cbc63640d1843601ae22982c1172201aa05fc45304e5014e10d80bf00a6213416982fd02c61f9c0b781930856016e4a4813a80a70bdc05f80d1120e086c45c81470c96229c3de884d0fce0c04029891300b605ac1ac886b00e20b6c54382f102fa180c29484fc82d72134096849280b7085412b82170a1a141c603831b09d60e1414a4053828e1f9c325884d060222e445387bd04b2328c1b8805306b221ac038867300b6140c16d817d0dca06441898ce880a7229c0a38a19173a23cc318816b0b66113418d8053059502fe483821b109a0b4c1c882fd017e047412c8194817f0d542b38263017d0e463f3817b0326114c2134263828e0bd417b8195909a051c3258359080221ac038805b089e1ee20c9c645080e0652068c147120e086c29f85430aa202fe45c848f028e0e44325884d0fce124c4dd8279050a06bc0de8263060a045406880e1052a0a44318819312fa1a4c24b846d11e608dc05f81a089270d64200886b0c8618fc111448f855a0adc1ac886a803b000400e43ad85a20d1c1d6446388c6239206fc1c90002037a232c2b510a1118e3f280011109118610d80df94e6221a008c1c101be06b40084439857a221a008c01100ed057e227815e80630de40188380867305ec19c82fc88470f6c34242a38a9a1bba061c6730546030c34a42e190fe0c5c442858f0aa221bc3c889c90a0a18cc17087cc883b012c298440f8b1e15345108125180d0ffe4a4813887f7125c0708050877709e40fc415f897a11b40af8987077502de08a877a80bf017c1f68069016d0fe61a1824d0d8621ea1f8c49705a215a443d40b389ba02cc1f3c18301290f7e0c284de87bb09945fa42cd8b96012c27382cc82af0ddc04a413787d605cc2b384d902ae02841328a3f0629049e537860e80eb049c03a4121824e0482006c137001904e609c800c826b04d40064183830600320c2c185001901a6034800c80df01bc006411982320032089c1130019045e08b800c822b045400643db8d1216821e6c68909810eee34484be808b1a2402243af8d1217d2011c6ab00450eb6351802287531a9c011439b8d52008a1c9c4b70045081e103802285d70bac01142ed85da008a1c7c4b9004508be1178022870f1a6c01143778bda008a1b3c5e70045012e025802286c71a74011435f8d5a008a0d6c1ad00450d1e3308022851b11ec146401b8cba006a081c6330be502460488102851f2bec1dd4181959606020bec65702f9059e14781668617139c1bb430185c6268a177ccf714550976244825c859b1964278406384de018a165c55314490a6e1fc829a84ff009c32442418c7e090204cc407013103fe333869280b7016c0a34021808e03fa009c021002509ae2b183e6818305a40604239860a109a00bc279002d086e2f5801c82ab007443c40f1910e02ae0cc811c814f09ac00640a18966008a043c56f0045018e163829280b7192c665404d8932008a00ec01d009a007402d885d0a020aac1c9405b80c600743ec805b0799018e00e801904f2007415b800d1a5a2b44031888a809b152c473401d91ca013408e801d0142008c15c80f111cd013600e804d0fb2007446f859304b2153405080230f46021c2b7817b151a20fc1ec83df07aa0674041c5330752020c3968773019a086a00ec7d90142008c00e88df0142008c05388e7015603c63568086815704741ac88e7147615340508023010e15bc0bd885d0f46274441f865102aa0b1c137853305b60bf414983a90786020c396873b0eca1c3c1b185ff07aa0f6406683470a0a0c2c27581d2814f0aec00682af0595028605382b90141029e05086790d12021c35a85f909820c042ad40a191ce0b3442e80f111be029c56886870b7a091c01980ab04f2)))) (q (q (ReplayFast.packedGroup 6 0xa140bf81e103ca0ed404c40b58b261534050c35b050a06940de850d060a2f32043c009028e0132033c009009a017e15c8146809b1f9c00482b900121f9c007800a802b080400a82110011005600481470fc9002e00481550016000415c82148017057400481550002085400582bb000208543e78131002a047415781690f96005c0c2806900ce08ac22085850459005600082150f9e163c157822d0f96110400b8185036e017a005c0010fc90026004800b04761a1400584390011002e00580870382005408e400b8d0a002c41987cd02ba005444186b7009a114c0b98987084e10b45c88183030a101c27a832f062a02540868238809b21ec07588850ca221cc1a782cd009a0e6c16281a105220d140e58530809b125c1c980a1087a09941a28208802b057400488870016221441987cd03f21adc13c887b081e0a141628015199d002e004800b057a062a005c15d00121f34442883302aa08fc43787910016021c0e08887023a16742a6825d03f202b423c806506220c7c20c804d10f603ac1f1814303020da42e88252809b2214328854d10e60b44228804d09b60c8c0b183f90202041c273892f01ce02d2026c2d1068e0f3c1f686050b96013401140ad84ba16745558b7d06820a6433f831f034e19ac309400b8d0a057400487cd1066055411f8873110e002c43d819311060fac05681e3030606140ab83dc832722142fc82b307c6214424b827903260bac1768095030a0fb426f400b85a2114400581af03ed002e0c2800a847f22143c8818b007b0c5c2a8859d139200f463a8b7d0a0a06a4143423b810e10e210fc54d023906be1688347075a06bc1d44209835a04b40258443076a2aa2004c009031708044434009824200220b7c13100b5048609880c9856a016e51e8850801304c40048273089a0a1402d81210f9a21ec419826d0c7e134c0b78a2080130554004848d02ba062c0e080c90239062e0aa8009091a05740c58883042e21cc1f58319044a08243e68aa901b2028450884d908a221ea10bc48d062e1f3406c842083170554004848d02ba03263e680b381b2085a004c15d0012070408e88850a9a163c0aa886f0f221f340e9825d08f210dc1ac865110a219b413780650826128411f80c901c60a7c14a40658a9a163c35082890a0900260ae80b3110625e400488730ace0fac18c821f0c41005e13c80168013055418b88850aa21f344378791045a166c33e8a0710f60d1c16889c915560b0c20d83a900ca002431b8629058a062c1498436845b0c5c2a88b7d13921224089421f844a08241bb8aa901420f7c1f384de81670554442886f02ba0b842c7854d03a60d6414e8155086e221432888730f9a21bc3c8835910a202cc10f83e281672214437879110f609c41688451075a08bc059421f87ee09bc16a827505b61284273801b051d08662298987062a10b210bc58f1815085606387e68403021c3424113862e154463a850d0a0a2da401584eb08de1c040d54017802e044c04a41d397a219fc14c831d0cd619b424e41af84960bb404a419f80d204ea0cac24d0282046c042807703b615e41d7415d82ba21fa07ec66708ea126c07e419387360a941d483bd0359005e13c801680b709cc19e845300b5048613982a108a604820c8c18105e604020c4c5470ba60b3a0bac65101d60a5a0b7c2c5075105760b78285045a05bc0ae81bd035e0c140ba890700061a1c342842b076e0d7c133857d0af6191c1c382ab054a218a0bac2b902b905be02987de82270bb4089401785d6005a0aec7df028f014c200411382260a9a07ec47b043103760b884ca80e30fcc435405384f609f4235800102aa09e432284270c7631f4188832f00a601c40a3886901ba021c1af88b708b20574155891107b2051c322863f0d0e03f41c784710196052e55a844a81bb145443440718002055413d827d08d618ec1978c7d01ba052c038816f0aa20abc45c40718296037413d800102aa09f42358c7d02de00040aa827b04fa11ac322842700a609e463e863b065e03740a58071047625241888279137605da038c4e1089a0abc038884c82df0abc483414b81ba014c000815504f609f4235863b066a0cbc1888645084e31f400f863f0cf2000c043835f08b222d4155868706d60474123838f08e2032c2258343027a314c459413d8d0e16141b5811d0a0a14345b48a6f048e13ac0d5845d0e021c1c23783d5046612bc30240dd80a609ec000815504fa11ac63e827901ba04f4001835f10d504f615c816e81bb00040aa827b04fa11ac31d832f0c8a109c06e8459085e05ec13c8c7d10c6215c2a8883110a61e340298311003e18fc136886707b614cc16583d9177201541b0849702960d0c372844b027a03d206ec00102aa09ec13e846b0c8a109c13c8c7d10c618ec19788570aa220c4029863f04da1344226885f14420b1416980870382008c43588670b96163c06e405384f600040aa827d08d631f431d832f1292191421382790c7e09b4342817510d6014c42682c714420ab4479813b027211341988151030e25141d4417582ea0abc0b7c00102aa09ec13e846b04f231f443188690c760cbc42b88310ca2214c3c6894902de0c4400f81890a660dbc12284e709d600240d58a850e021b8c0e9418984f200040aa827b04fa11ac63e886310d218ec19788570aa2) (q (ReplayFast.packedGroup 6 0x139c4e68505034a0c446364059802a010c04c87cd004e003c004815d00b206b4419854d0b2621bc3c8825500c606940d381a9009a0c5c183829b16fa2da406a847d0c2501362c9854d04aa1944437879110e60fe40348385009901a612985cb06a20a12033c2810515018e328854d0b2621bc6038a010a0e036c43984e509d6046c1fc808500ee072c2e5829704a60e1202cc54d0b261f34437879109ce141c2a281a703520954419892f0b9201360268bd90da60efc02c8b52809b0f2c052404382ba009c00a800f001200e408e800b0b2601341ad80430f92014c1428a8d034a06f40f281dd07b227341828839035a01e2021c41104b2164c0ce82ab17660a8c4e8860b07aa010c03187d30f3605ec041406380c6069414280d117d1018e3288c0715ae279c09b40438ca2139c18581450086111c282404d807204742c9815500022a341ec844105560a8c3e585cb04f201340d68285034a077428383a309ca0ee2026c125183900e61af8684804f0054007888501ce17e43f2800100a60554342868706b60a1410781bd060a10ac07d83150afa15ec3238387054a34f200ac00f0012057400a803905721f9c222817b00a6013417e89bb05ea0d6c14281ad037a05fc1828026809b01c414289af022a05fa01cc039023a0054007800902ba221c026859d0566214413c835b050a069466789cd080e06b4013404d82aa221c3e681f9106609e423f859d10de1e443288767007a18bc43980ad0ace106c2a18311035a0fe420e844308aa076c0cd8095132a056c154403982ba0054007854d00720ae43f3844500a60a141ad81a5037a0c140334039802a05742a68009001e164c44387cd007207e413c828506b606940de8305009900e6437879102ba15340aa847f0159009e08a8647054e0aa41758581041500564428211001f003c00a811d06be00e200ac015004e051c3e44015804e00541568131147a007c3e54055947a1f2a00fc053050900560138147001e009c004815d002a139c2a0801f08221a1c5e080a8803f1f942a081450efa1f3c32d8155026228f43e582c704de018c14a81cd017611cc23e86870b0a273402a830b0356040c38084a108dd005600780090bf2057400a841107a61f942a68401015209f413d83110612007c09e4015801e009c004815d02aa1f9432881310f9e1df400a8a3d0f9601a43e986870ca209bc163829501c2018c0aa854d0b0a08c4123808105f20fdc07684a1029e3024286802b169502060d68409071e093422540698a9a28ec02ac31705362df423e8112802b04c40d6839706d60124103801504061f2c0318285039609f404587a1023607ac0378c5a804f003c0138af9007310a408e402782ba221401c84e7001e009c0aa854d0d0e16141ab82c88073057400487cd007221ec007802702aa1a1c164840500d2046c02a883280f3058421540558d0a2214327854d06b2214413782db0e1a05d416282d900aa125c1b1816680d31164213403980121f34013815502ba003c41988850a9a01a40b88403035a04c41ac8851007221cc2278079028500e644284030f222ee424b86870b0a0b2401c89d280d3100c0d688850f221a1c2c282c9071e274c236811910e62144419803987b21944065844b06860b6c305823303fd009e442815d0a9a0024437800f0f9a20cc328802702e212044fc80d917322afc0b28d2501ba0f24439810110f60fd4040849707f203841a3844a804f22142a688330ca21e441ac885104de0b6c01387f501d628840ba849714a20b1416c80550a5200e202ac791035a008c2e58039947610ca013c833110a1534328835910a20b6c4378791004e139c497805510e622142a681310bf2050c00f806f00ba00e4188832b0279015618b854505360b2c2c3859100aa1562013c87b02622214437802710e6046c07b82850286190c037855f06e6077c0ed8207041a028a013c54d062e0f6414d82cb06c201541a586e50e6a18641194017863a2df200ac36b0169003e01381470fce009c004815d0166003c00a8585026204740b482af05761f2c1158069002d00563f2815508fe1f3c12e822d055e0e7c14c87cb0576005c00a809702c6185426740b3804e00240ae800f0efa1f3c2c7815508fe09741578767073e0a6409587cb057618c431284250f92005c097819f021a0efa013c15d110a221c3e68027016604744bc8131029614fc2a181ad009610c4064813108020d640a181c700de0e0a0a5c131023a03240988401028601bc26381768167221c0ae80090f9a009c442854d0262048420082a106b2050c31f827d084e01bc19e80d102720c44439845901960cc41ec814a804f00240ae8155016605cc0b880d908fe041c36b8027134d05ce4428155026204740b9853f0a860cfc41981ad009621cc32883f917be01da0b9c15512f204c423f886f03a616140abc22b00de050e1ad8c1b050902ce23f815d0166163c442854d10de074a09bc1b1094504360b1853281cf1a141af8910809b013428340b5840e0cea04ccaf90d09021e32f80cc80cf01345e68508809b139427381ad0c8d00560cf80168017087c0ae40098402021c0058009009a019c00a805302ba02d408e81c1013222e422982190ace0fac2168367026e186a04cc15d0012002c00a804d00a6019c04386b7016a04740e088f3059a) (ReplayFast.packedGroup 6 0x192c33982df0216140c16e8a8707122acc255875f0eba1c2c58084f2809b002c0048037043607240988155091a19e40ae80df056a16142c78851023a25e410b822b044e04444398327017a081443d83eb0ace01fc022861e80930aec2324033828e00ca021c13b026a01bc05b403d82ba0024325854d0b1e199c00584e70ba61a0c0628ada806f002c05f80090392002c0a3800b02620024016ca3d1066010c428401b844a071200ac01708fe00540048667023a057410d800b10de006c1aa831708b6085c503883308360a6c43d83f50212097c39282be8037002410d81c90cf20f343c8886f10e620cc23f80090c9605740058a73003609742c2858b02f203f421280370aba172c07f401b88fe00240058a73099e16141e78434802f002410d800b023a07f444340158012086c442400b802a005c01385f90016057400d802d05720acc4288279043a0a1418884ac805b005400b800902aa086c170401b8036005401682b900d621ca016c0090392006c00a8667002e009c0ae859302aa086c15e879110e629cc12e8479007a01941888419005a00d60e4864b086e064407080eb10f6114401a864104c100b60048015004e057400b82f50311006e00480150cce005c01385f9001605742c9876702aa006c128821d062201d200dc015004e057400b85930012199c3b38155057221cc51c887b000a20ca00ac009002a000c00d8887042a00b40aa8355106600fe021803e807b005c00480270bf2002c01e815c807f21443438279050a00fc2038cce8087140c0be887a805b0024013864b02ba005c2fc800b002a000c00d8593042a1e44437835508220e6402881a5034e06a4142843704f2214416f823c803700240018887002e17e421140158012000c4198009000621cc00a801b02ba009c00b80090c9617e40058015042a000c439879110de164c016811b07f2010c43d83e301d60b5c254868f14a20b8c303825b152d010e2288241024a005c00480270bf2002c325815d0b26143428385390622139401a4015802a00240018832807b175c12940158012009c0028003002e17e4005815d10de1e44439887b0392054c0af8155002a06940d381a9009900d608d8451049a03dc1d8837f08160174186402d804e005c004815d0bf2002c32585930ba6139c4e6830b125e181c3028505034e096c1d383e10b92019c3a582e505dd0056013815d002e164c2fc800b001229bc0168255002a14e456b84f316c601f42f240318cae15745214017823a0124004814d002e00c415c887302ba01242ce855102aa19e40fc8279014100c6004814d002e00d4024815d00021e4401e8872802f010c00b801b80d6055200bc0490012199c0ae859d05d200d400080430062114443d83f700b2135c00480490cf205742ce8411002e159c3c8886f029a0d543258667086e01a423080eb094a12a424483f908760b5c1a482e30d1e1ccc0c08425003613a40f985768063010c02480090cce00d400b803080d300042088009029a10dc1f1887b00fe0c9c09d40318ace0004004814d08220fac325843707f200c41bc8381076e079c30f8091046a125c05384da80b3005c01a8009008600041f5814d00b2138c26f8451092e21ec1f1883280b30fac0538183046a0f7200bc03500120574000879110de0534024864b0cce167427389cd14e6084c0d381a908f2122400b8613089220ca028c15d0012104410d854510e501260218009000603c2021c11d00860af4004800310660024001888700a20554021805902e2009c002887b0806012408282b110a209e425d404982ba05542a1804880b3002400187cc80a3010c01a80d902e228ca021c05100860554013800902ba167433c821d057207e4188883304f20014142887b034a28e4121850c80a30024021866702ba16743b340438012000c4438027006a20cc004815d00f6001443d879110de192c02181551472100c10e8873062225242a88139027605440b18187012e01240a08ceb10a20b741c482f1150e33bc11b809a8093057451d806280870024002887b008605040968049034a0a14321827904462142024c04300120574002887b0f22192c02488730aa227dc18b801501b627f4239848a80930fe4024885104f21a1c342828503ba18341d1404985ba0e242f1808f07f5010e004815d00f61e44437864b09ce150c00a8049034a069c0d4828504f2214416e8cef0085012667f815c808719cc13782dd04ee178c0f880c2806b07240044027829a002200bc5d90aed005623e859f002d003e0d68049040e022a004c00902ba003c00a8027008621cc01a8051110a1f344fc815502e206b41ec85930aa220cc0498477090a13343028233092e172c01182c5024e0c4410e405190e60f64442815d0b26154417a860a8087009c00a800f0012057401a88850a9a164c1aa87910f9a05c40218155147221ec4948927106603945cc80b901ae17f2021c7cd008603642408171159a0374080887b092e03840798050808722141aa886f0f221f34273854d0b2605c44e681a70a0a24a412a8043017209fc06981068087074455f403984f60c2201ac027002a003c21c80390239009e00a82b7001d0056007815d002a009c02180990072164c2a6805902aa1a1c107821d062214340d28285028609f413c80d1006a0ffc0fd813a80c7))) (q (ReplayFast.packedGroup 6 0x400481f4801f09f4200400180120014000815500c601f40238015006e0edc1888437001e123450381d50022091c15e80428023011c0d684090c8e09e4024400f8ca2018c03e8047002a00dc1db8011035a00ac1c58207001e10c403b81cb00420d3c1688023058a2922010c07d008e005401b8021165e0c22015c03f014e018c03e8047002a00dc1db81ad00d2091c206802b01260e72015c063002a011c13d81d9005d0006015800911ce0054443800100ae04fa015c02b0012018c2c2845702a900ae0028009086e00240aa866700c60054023807d006e0edc2c2802b00ea01a409f81c9048e037c437845d09120172015c015002728f40fc4011808e012c09681c100560fac0358013002100ae0d68047009607040464005800a00242314005805600140d68009086e00240238059023a00540318039006a022c0aa8651009a010400082ab00a901060238aa910e61f34206800902aa00841fc877b03b201ca015c07d002a00240aa804703ea00dc01583110b0a11fc5298766807f06b4117803e800b01c40048155008e01f402c801500c600dc0d9811d000a03a443d8141009e21cc2a9804080e300240aa81f508fe29cc2c28063802a01e2027c047032900fe0ed807a805f068c0578221001900a601781e8801300fc0148008809b0f642a9804e805306b4023807d009a005403c80710072018c202840d0051013e03e8047012900fe00a800900fe031c01f801f106500fe004807f018e013c00f803e809f013c0dc8453010200e417f407f802a002403f8422802f005c08e4097860a261c1ce8459022e0e3c238404187b2010204ac079008200da049c06f027500a60148308800702c4001409198fa000a020c0410005023e52b8002805300a4001408b87ae000a00cc01900050086010800280c30184001404f809e000a02bc0570005021e5ff80028027004c001408584d6000a041c0ef00050206194800280ff0d4c001407d8246000a03dc415000501e607c8002808f011c001407586f6000a039c37d000501c620b800280db0304001406b80e6000a034c1330005019e1f2800280cb033c0014063937e000a02ccc85000501465688002809b276c001404384d2000a01cc5ab000500de28c8002806b16f400140338666000a018c513000500be19b80028057145c001402789f2000a012c2fb0005006e1928002802f158c0014015837e000a005c32d0005002600481c9002a000c023812313b606fc005851904fa00e200ac1c90029002e0018047037e002c1738283069d005600181bb035a011c09189db07d20f440998247080a103401483088017000c0d68047024606fc07c851900ee0ccc02582070715002600180470246276c0df801f0285001e001815908ce0e9463e84f68007009c003886f0005001e00380088007000c004803500160d72001c887006a00240ae8003002a199c24381550f2207244198171000a133c539887b0756162c4a78a39029221ca001c009029a000c4378007801600ca001c035001600241ae8007000605742a1801500c60552001c0090392002c0a3800302ba163c2c2800b12f204c40ab40078012072400b80030016051c3c880071065005e0018009006a0f340ae858f002e0472001c0090006221a00bc585002a0554005801b02d20ff4150821d023e0d644a48228800f05740158551006e00d400b84750086120c00480050cce005400582bf0e421c8c38f87250e621c0c21f84e9000e00bc06680250a1500be01a800902f2131401840078012192c0ae801500160c8428581ab000e063c36f8638805700dc01a801708ea010c241867d005d0096012802b020d00be004803500f60014325800b057e1c84391871f005e1cd421f834b09fa0f042ae85db01fd010e004803500f6199c325801504de0bc42f180430aea06d40718b5d07de1be2017c01502ba1c843918731087e13a45b48507005e0c8200bc15d0532005c021c009006a0bc45438389046e01b201bc009006a057403d80050cce192c00a800b0a9a163c028816d013e016415f82dd05be0e24341837119ee049c262809d010d005e0048667006a192c005815d14e60a6415f859b0e461c7c01b843e802b104400a8017001200d42fc80150822086c2118886806f126c14640158012199c208803502ba227400a4035801200dc10d8885006e00d40aa403d83860a1201ac009009a002c01b821b0392057401a80f104ba199c4bc813110de10dc032867f0b0a089c0f7803d0086214201ec389007a11a45ae4065806e01340058009043610dc0e4815d006a03c412e866710de11e402ec03d02dd010e0948227017a029c021403d8c96017201ac009009a002c01b821b03921e44325815d0a9a019c33382e10b1e09744398a7308f2019402c831108320afc16f803d0069019e004800b039205742a685f9006e086c44381b306b2214416e8a8705e21c3455d80670396172c43d83a310e60c5c51d8b7c80cf00240ae854d006e086c437804d0c960b7454383890e1a0b6c55d82df06e2117c25584910ebe33143858b0080bb140c16d85e307120bc4071810e80b30574537800b00121c843918703087e13a456b8b690b9e15dc017818c80a300240ae858f14e5013601b80090392086c005804d01e217e40d9816f006e055406c800902ba05942a6821b10de) (q (ReplayFast.packedGroup 4 0x1615d8001801e0004002800d0871003e002800303160484000400d80060802000c0050006005400988870056000400180150f9a003c419800702aa005c200814300c2075c01d863f00de0fc45ee81d50896032c07a81830019004e4b78684800b000444280130f9a00142a3879110de0054419801703ae00ec22d81cf03aa09041424017802a0a140a186430105004e00a800b0052050a002c0050006026444380150025001644180170009006e00c81f480130a14343816b006210aa001c1c9002a007c00a8003023a006c0d9800900b5006e00a82850122050a001c5f9002e001400a80030436006c01580f0800b0014012401b8006006c04381f4803719e41e68015010a006c009c6790025006e00085f9002e006c033816900da18741d98045004202240f68375078d000e0018015003e0722001c0270006072400a802c804f07240138015003d009e0138087110d009e0e4805f0cf20f34013801500570acc02d4027800217e400b801b00da019c098816900ca00cc047861d078e0224022402180420002005c00b0439008e3438051006a3292010c249008900266128000800b003c3218027007a0c3a000c00908c600140008201000a00040048199036602ac0aa80e900fa011c063801110a2088c281814103a9004600a8a3c8003) (ReplayFast.packedGroup 2 0x280030002007415580110f950016001801b0006000400e8196800700040038003018e25a2001c00100060adc00480190fce001400140098002000c15b81470001000e0018007001a1f9c00480230122002c1ad8096800f001c000805300120034155801110d5003600082b9000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459237 : (runProg 6 (evenMask 217) (s2459237,get4 s2459237 0) p2459237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h74 h84 h90 h92 h110 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u94 := (R u30 Z1500 30)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2459237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3973,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1054,Z2086,Z2875⟩,⟨⟨(R u7 Z316 7),(R Z4074 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1280 121),Z2342,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4153,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3488⟩,⟨Z782,Z1869,(R u101 Z2745 101),Z3897⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4009,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1112,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2910⟩,⟨⟨(R u7 Z341 7),Z4096,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1451 30),Z2389,Z3257⟩,⟨(R Z646 u69 69),Z1734,Z2600,Z3601⟩,⟨(R u65 Z856 65),(R u101 Z1901 101),Z2776,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4042 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),Z2217,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z396 1),Z4117,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u30 (R Z1523 u26 26) 30),Z2435,Z3319⟩,⟨(R u7 Z713 7),Z1763,Z2648,Z3665⟩,⟨(R u84 Z906 84),(R u37 (R u7 Z1971 7) 37),Z2798,Z3937⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,(R Z1205 u20 20),(R u37 Z2281 37),(R u121 Z3037 121)⟩,⟨⟨Z493,Z4135,Z493,Z493⟩,Z1569,Z2486,Z3386⟩,⟨(R u71 Z751 71),(R (R Z1839 u44 44) u164 164),Z2685,Z3754⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2033,Z2830,(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3977 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1062,(R u121 Z2102 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),(R Z4078 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1353,Z2346,Z3211⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u58 58) u178 178),Z3500⟩,⟨Z811,(R u37 Z1876 37),Z2757,(R Z3905 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4013,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1126 u94 94),(R (R Z2167 u74 74) u122 122),(R u57 Z2921 57)⟩,⟨⟨(R Z360 u136 136),Z4100,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1498 u94 94) u125 125),Z2401,(R Z3261 u125 125)⟩,⟨Z653,Z1750,Z2613,Z3610⟩,⟨Z883,(R u37 Z1907 37),Z2783,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4046 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),Z2221,Z2999⟩,⟨⟨(R Z410 u137 137),Z4123,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1555,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3324⟩,⟨(R u7 Z722 7),Z1788,Z2653,Z3689⟩,⟨(R u90 Z910 90),(R u101 (R u71 Z1997 71) 101),Z2804,(R (R Z3943 u76 76) u91 91)⟩⟩,⟨⟨⟨Z287,(R Z4062 u124 124),Z287,Z287⟩,(R u84 Z1221 84),(R u37 Z2291 37),(R u57 Z3110 57)⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,Z1579,(R u57 Z2493 57),Z3413⟩,⟨Z764,(R (R Z1844 u44 44) u164 164),Z2700,Z3816⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2052,Z2837,(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 Z1078 30),Z2117,Z2893⟩,⟨⟨(R u71 Z331 71),Z4087,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1362 u28 28) u155 155),Z2353,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z626,(R Z4162 u124 124),Z626,Z626⟩,Z1712,Z2579,Z3506⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z2765,(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4034 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),Z2181,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z368 71),Z4105,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1508 30),Z2409,Z3298⟩,⟨Z680,Z1754,Z2632,Z3635⟩,⟨(R u84 Z894 84),(R u37 Z1915 37),Z2790,Z3928⟩⟩,⟨⟨⟨Z154,(R Z4050 u96 96),Z154,Z154⟩,Z1184,Z2254,(R u57 Z3003 57)⟩,⟨⟨(R Z436 u74 74),(R Z4127 u124 124),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1559,Z2467,Z3351⟩,⟨(R u71 Z733 71),Z1814,Z2661,Z3701⟩,⟨(R Z938 u20 20),Z2022,Z2810,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z292,(R Z4066 u96 96),Z292,Z292⟩,(R u57 Z1250 57),(R (R Z2325 u110 110) u125 125),(R u57 Z3117 57)⟩,⟨⟨Z515,(R Z4144 u124 124),Z515,Z515⟩,(R (R Z1601 u91 91) u96 96),(R u57 Z2506 57),Z3425⟩,⟨Z771,Z1853,(R u37 Z2712 37),Z3823⟩,⟨Z1028,Z2057,Z2850,(R Z3965 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 Z1093 30),Z2135,Z2900⟩,⟨⟨(R u7 Z335 7),Z4091,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1366 u28 28) u155 155),Z2383,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z635,(R Z4166 u124 124),Z635,Z635⟩,Z1727,(R Z2591 u122 122),Z3550⟩,⟨(R u65 Z843 65),(R u101 Z1895 101),Z2769,Z3914⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4038 u91 91),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u7 Z1149 7),(R (R Z2193 u44 44) u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z387,Z4112,Z387,Z387⟩,(R u30 Z1515 30),Z2420,(R (R Z3315 u96 96) u124 124)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1759,Z2644,Z3649⟩,⟨(R u84 Z902 84),(R u101 Z1938 101),Z2794,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4054,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1197,(R (R Z2274 u76 76) u124 124),(R u57 Z3013 57)⟩,⟨⟨Z453,Z4131,Z453,Z453⟩,Z1564,(R Z2482 u110 110),Z3372⟩,⟨(R u71 Z742 71),Z1822,(R u84 Z2677 84),Z3745⟩,⟨(R u84 Z947 84),Z2028,Z2817,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4070 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2335,Z3158⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,(R u30 Z1609 30),(R u121 Z2523 121),Z3445⟩,⟨Z776,Z1865,(R u101 Z2729 101),Z3866⟩,⟨(R Z1044 u5 5),(R u57 Z2070 57),Z2859,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3974,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1056,(R u121 Z2093 121),Z2878⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4075 u96 96),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 (R u90 Z1316 90) 92),Z2343,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4154,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u37 (R u1 Z1672 1) 37),Z2560,Z3491⟩,⟨Z788,Z1870,(R Z2748 u125 125),Z3898⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1121,Z2145,Z2911⟩,⟨⟨(R u7 Z342 7),(R Z4097 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1473 u157 157),Z2392,(R Z3258 u125 125)⟩,⟨(R Z647 u69 69),Z1735,Z2601,Z3602⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),Z2777,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4043 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),Z2218,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z398 1),Z4118,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 (R Z1525 u26 26) 30),Z2437,Z3321⟩,⟨(R u7 Z714 7),Z1765,Z2649,Z3666⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1973 7) 37),Z2799,Z3938⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4059,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1209 84),(R u37 Z2284 37),(R u121 Z3039 121)⟩,⟨⟨Z496,Z4136,Z496,Z496⟩,Z1571,(R Z2487 u110 110),Z3388⟩,⟨Z758,(R (R Z1840 u44 44) u164 164),(R u84 Z2686 84),Z3756⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2034,Z2832,(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),(R u121 Z2106 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z327 71),Z4083,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1355,Z2347,Z3225⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2566 u58 58) u178 178),Z3501⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),Z2758,(R Z3906 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4014 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1128 u94 94),(R (R (R Z2168 u74 74) u110 110) u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z362 71),Z4101,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1502 30),Z2404,(R Z3263 u125 125)⟩,⟨(R u30 Z664 30),Z1751,(R Z2615 u179 179),Z3613⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 Z1908 37),Z2784,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4047 u91 91) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),Z2222,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z424 65),Z4124,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1556,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3325⟩,⟨(R u7 Z723 7),Z1791,Z2655,Z3690⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2806,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,(R u84 Z1227 84),(R Z2299 u173 173),(R u57 Z3111 57)⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1594,(R u57 Z2497 57),Z3415⟩,⟨Z765,Z1845,(R u37 Z2703 37),Z3818⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2054,Z2839,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u30 Z1081 30),Z2122,Z2894⟩,⟨⟨(R u71 Z332 71),Z4088,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1363 u28 28) u155 155),Z2354,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z628,Z4163,Z628,Z628⟩,Z1724,Z2586,Z3524⟩,⟨(R u1 Z825 1),(R u101 Z1889 101),Z2766,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4035 u91 91) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1139 7),Z2185,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z369 71),Z4108,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u30 Z1509 30),Z2411,Z3304⟩,⟨(R (R Z699 u74 74) u94 94),Z1755,Z2641,Z3644⟩,⟨(R u90 Z895 90),(R u101 Z1932 101),Z2791,Z3930⟩⟩,⟨⟨⟨Z156,Z4051,Z156,Z156⟩,Z1186,Z2260,(R u57 Z3010 57)⟩,⟨⟨Z441,Z4128,Z441,Z441⟩,Z1560,Z2468,Z3352⟩,⟨(R u71 Z736 71),Z1817,Z2664,Z3706⟩,⟨(R Z940 u20 20),Z2023,Z2811,(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4067 u96 96),Z293,Z293⟩,(R u57 Z1251 57),Z2330,(R u57 Z3118 57)⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,(R (R Z1602 u91 91) u96 96),Z2511,Z3427⟩,⟨Z773,Z1855,(R u37 Z2714 37),Z3824⟩,⟨Z1030,Z2059,Z2855,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4006,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u30 Z1094 30),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2906⟩,⟨⟨(R u7 Z338 7),Z4092,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1447,Z2385,Z3244⟩,⟨⟨Z637,Z4167,Z637,Z637⟩,Z1728,(R Z2592 u122 122),Z3551⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z2770,Z3915⟩⟩,⟨⟨⟨Z88,(R Z4039 u91 91),Z88,Z88⟩,(R u71 Z1158 71),(R (R Z2194 u44 44) u171 171),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z389 1),Z4114,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u30 Z1516 30),Z2427,(R (R Z3316 u96 96) u124 124)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1760,Z2645,Z3651⟩,⟨(R u84 Z903 84),(R u101 Z1941 101),Z2795,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4055,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1198,(R (R Z2275 u76 76) u124 124),(R u57 Z3014 57)⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,Z1565,(R Z2483 u110 110),Z3382⟩,⟨(R u71 Z745 71),Z1825,Z2679,Z3746⟩,⟨(R u84 Z950 84),Z2029,Z2821,(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4071 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2336,Z3166⟩,⟨⟨Z548,(R Z4150 u124 124),Z548,Z548⟩,(R u30 Z1620 30),(R u121 Z2525 121),Z3446⟩,⟨Z777,Z1866,(R u101 Z2732 101),Z3868⟩,⟨(R Z1046 u5 5),(R u57 Z2074 57),Z2862,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3975,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1058,(R u121 Z2096 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z319 71),(R (R Z4076 u96 96) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z2344,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4155 u124 124),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u58 58) u178 178),Z3495⟩,⟨Z799,(R u37 Z1873 37),Z2753,Z3901⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1123 u94 94),(R (R Z2164 u110 110) u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z343 7),(R Z4098 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1495 u94 94) u125 125),Z2394,(R Z3259 u125 125)⟩,⟨(R Z651 u69 69),Z1737,Z2606,Z3604⟩,⟨Z864,Z1905,Z2780,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4044 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),Z2219,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z401 1),Z4120,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1553,Z2439,Z3322⟩,⟨(R u7 Z716 7),Z1773,Z2650,Z3668⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1974 7) 37),Z2802,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z284,Z4060,Z284,Z284⟩,(R u84 Z1215 84),(R u37 Z2287 37),(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z497,(R Z4137 u124 124),Z497,Z497⟩,Z1572,Z2488,Z3390⟩,⟨Z759,(R (R Z1842 u44 44) u164 164),(R u84 Z2689 84),Z3757⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2049,Z2833,(R (R Z3957 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),(R u121 Z2109 121),Z2887⟩,⟨⟨(R u71 Z328 71),Z4085,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1358,Z2348,Z3226⟩,⟨⟨(R Z620 u5 5),(R Z4159 u124 124),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),Z3503⟩,⟨(R u1 Z817 1),(R u37 Z1880 37),Z2760,Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R (R (R Z2169 u74 74) u110 110) u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z363 71),Z4102,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u30 Z1503 30),Z2406,Z3292⟩,⟨(R u30 Z671 30),Z1752,(R Z2616 u179 179),Z3632⟩,⟨(R u84 Z891 84),(R u37 Z1910 37),Z2786,Z3926⟩⟩,⟨⟨⟨Z141,(R Z4048 u91 91),Z141,Z141⟩,Z1177,Z2250,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z430 65),Z4125,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3327⟩,⟨(R u7 Z725 7),Z1799,Z2658,Z3691⟩,⟨Z932,(R u101 (R u71 Z2000 71) 101),Z2807,(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨Z289,Z4064,Z289,Z289⟩,Z1235,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,Z1595,(R u57 Z2499 57),Z3417⟩,⟨Z768,Z1846,(R u37 Z2706 37),Z3820⟩,⟨(R u84 Z1019 84),Z2055,Z2841,(R Z3963 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u30 Z1087 30),Z2124,Z2896⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4089,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1364 u28 28) u155 155),Z2355,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,Z1725,(R Z2588 u122 122),Z3545⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),Z2767,Z3912⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4036 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1146 7),Z2188,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z370 71),Z4110,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 Z1510 30),Z2414,(R (R Z3312 u96 96) u124 124)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1756,Z2642,Z3645⟩,⟨(R u90 Z899 90),(R u101 Z1934 101),Z2792,Z3931⟩⟩,⟨⟨⟨Z159,Z4052,Z159,Z159⟩,Z1191,(R (R Z2272 u76 76) u124 124),(R u57 Z3011 57)⟩,⟨⟨Z444,Z4129,Z444,Z444⟩,Z1562,Z2478,Z3353⟩,⟨(R u71 Z739 71),Z1818,Z2674,Z3742⟩,⟨(R Z942 u20 20),Z2025,Z2813,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4068 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1253 57),Z2332,(R u57 Z3123 57)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4146,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R (R Z1604 u91 91) u96 96),(R u121 Z2516 121),Z3430⟩,⟨Z774,Z1857,(R u37 Z2716 37),Z3825⟩,⟨Z1032,Z2064,Z2856,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1099 u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2907⟩,⟨⟨(R u7 Z339 7),Z4094,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1448 30),Z2386,Z3245⟩,⟨Z641,Z1729,(R Z2593 u122 122),Z3598⟩,⟨(R u65 Z851 65),(R u101 Z1898 101),Z2771,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4040 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),(R (R Z2195 u44 44) u171 171),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u30 Z1520 30),Z2430,Z3317⟩,⟨Z705,Z1761,Z2646,Z3661⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z1957 u110 110),Z2796,Z3935⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4056,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1202,Z2276,(R u57 Z3015 57)⟩,⟨⟨(R Z461 u26 26),Z4133,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1566,(R Z2484 u110 110),Z3384⟩,⟨(R u71 Z746 71),Z1831,(R u84 Z2680 84),Z3752⟩,⟨(R u92 (R u84 Z998 84) 92),Z2030,Z2824,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4072 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2340,(R u30 Z3178 30)⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3449⟩,⟨Z778,Z1867,(R u101 Z2736 101),(R Z3895 u76 76)⟩,⟨Z1051,(R u57 Z2076 57),Z2863,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1060,(R u121 Z2100 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z320 71),(R Z4077 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1352,Z2345,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4156,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u58 58) u178 178),Z3498⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1875 37),Z2754,Z3902⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1124 u94 94),(R (R (R Z2166 u74 74) u110 110) u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z344 7),Z4099,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1496 u94 94) u125 125),Z2398,(R Z3260 u125 125)⟩,⟨Z652,Z1749,Z2607,Z3609⟩,⟨Z871,(R u37 Z1906 37),Z2781,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4045 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),Z2220,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z402 1),Z4122,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1554,Z2444,Z3323⟩,⟨(R u7 Z720 7),Z1787,Z2652,Z3670⟩,⟨Z909,(R u101 (R u71 Z1988 71) 101),Z2803,(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z285,Z4061,Z285,Z285⟩,(R u84 Z1220 84),(R u37 Z2290 37),(R u57 Z3106 57)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,Z1577,(R u57 Z2490 57),Z3412⟩,⟨Z762,(R (R Z1843 u44 44) u164 164),(R u84 Z2692 84),Z3774⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2051,Z2834,(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2112,Z2890⟩,⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1359,Z2351,Z3231⟩,⟨⟨(R Z621 u5 5),Z4160,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u101 (R u65 Z1704 65) 101),Z2573,Z3505⟩,⟨(R u1 Z819 1),(R u37 Z1885 37),Z2764,Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2170,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4103,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1504 30),Z2408,Z3293⟩,⟨(R Z674 u142 142),Z1753,(R Z2618 u179 179),Z3633⟩,⟨(R u90 (R u84 Z892 84) 90),(R u37 Z1913 37),Z2788,Z3927⟩⟩,⟨⟨⟨Z152,(R Z4049 u91 91),Z152,Z152⟩,Z1182,Z2251,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z431 65),(R Z4126 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3328⟩,⟨(R Z728 u143 143),Z1813,Z2659,Z3696⟩,⟨Z935,Z2011,Z2808,(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4065 u96 96),Z290,Z290⟩,(R u57 Z1248 57),(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R (R Z1600 u91 91) u96 96),(R u57 Z2503 57),Z3424⟩,⟨Z770,Z1852,(R u37 Z2710 37),Z3821⟩,⟨Z1023,Z2056,Z2843,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u30 Z1091 30),Z2126,Z2899⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,(R (R Z1365 u28 28) u155 155),Z2382,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z632,(R Z4165 u124 124),Z632,Z632⟩,Z1726,(R Z2589 u122 122),Z3546⟩,⟨(R Z833 u145 145),(R u101 Z1892 101),Z2768,Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4037 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),(R (R Z2191 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨⟨Z386,(R Z4111 u124 124),Z386,Z386⟩,(R u30 Z1514 30),Z2418,(R (R Z3313 u96 96) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),Z1758,Z2643,Z3647⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1937 101),Z2793,Z3932⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4053,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1196,(R (R Z2273 u76 76) u124 124),(R u57 Z3012 57)⟩,⟨⟨Z451,Z4130,Z451,Z451⟩,Z1563,Z2480,Z3359⟩,⟨(R u71 Z740 71),Z1819,Z2676,Z3743⟩,⟨(R u84 Z944 84),Z2026,Z2815,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4069 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1254 57),Z2333,(R u57 Z3124 57)⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4147,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u30 Z1608 30),(R u121 Z2519 121),Z3443⟩,⟨Z775,Z1858,(R Z2722 u181 181),Z3854⟩,⟨Z1041,(R u57 Z2067 57),Z2858,Z3968⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,Z1109,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2908⟩,⟨⟨(R u7 Z340 7),Z4095,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1450 30),Z2388,Z3247⟩,⟨Z644,Z1732,Z2594,Z3599⟩,⟨(R u65 Z854 65),(R u101 Z1899 101),Z2772,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4041 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),Z2207,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z395 1),Z4116,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u30 (R Z1521 u26 26) 30),Z2432,Z3318⟩,⟨(R u7 Z710 7),Z1762,Z2647,Z3663⟩,⟨(R u90 (R u84 Z905 84) 90),(R u37 (R u7 Z1962 7) 37),Z2797,Z3936⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4057,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1203 u20 20),(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨⟨(R Z465 u26 26),Z4134,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1568,(R Z2485 u110 110),Z3385⟩,⟨(R u71 Z749 71),Z1837,(R u84 Z2683 84),Z3753⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2031,Z2829,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4073 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1279 121),Z2341,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z557,Z4152,Z557,Z557⟩,Z1659,(R u121 Z2532 121),Z3469⟩,⟨Z780,Z1868,(R u101 Z2742 101),(R Z3896 u76 76)⟩,⟨Z1053,(R u57 Z2080 57),Z2869,Z3972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459237 ok2459237)
