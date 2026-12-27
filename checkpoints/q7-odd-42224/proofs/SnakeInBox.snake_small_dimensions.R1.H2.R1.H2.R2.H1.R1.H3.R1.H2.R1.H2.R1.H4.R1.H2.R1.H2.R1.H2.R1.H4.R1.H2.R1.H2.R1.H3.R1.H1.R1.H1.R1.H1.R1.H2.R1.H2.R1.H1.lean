import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2076605 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 21878079559) (lf 3522861) (lf 141839281831940)) (node (lf 103914654638229) (lf 68725987057741) (lf 139648446742556) (lf 103914654638229)) (node (lf 102815948431523) (lf 16040943843) (lf 102815948431523) (lf 102815948431523)) (node (lf 12953526453) (lf 208915598884956) (lf 12953526453) (lf 12953526453))) (node (node (lf 9740205152083120300036) (lf 7315529805) (lf 3227975) (lf 9740205152083120300036)) (node (lf 53330676293661) (lf 121510330736797) (lf 1409068) (lf 53330676293661)) (node (lf 12819243183) (lf 7449927727) (lf 12819243183) (lf 12819243183)) (node (lf 103916399665309) (lf 141304358756543) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 14027071633) (lf 123709085556937) (lf 3514795) (lf 14027071633)) (node (lf 8338730055520019054755) (lf 141302345490653) (lf 123158187999296) (lf 8338730055520019054755)) (node (lf 97318390276241) (lf 13651140118577370775602) (lf 97318390276241) (lf 97318390276241)) (node (lf 69823350956079) (lf 3252619) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 116558702747780) (lf 14899888326) (lf 3416479) (lf 116558702747780)) (node (lf 11342766243) (lf 1071984270166769830) (lf 126458870415456) (lf 11342766243)) (node (lf 169328347742228) (lf 8523833451) (lf 169328347742228) (lf 169328347742228)) (node (lf 175926223028272) (lf 3424537) (lf 175926223028272) (lf 175926223028272)))) (node (node (node (lf 4630585349) (lf 114912455614661) (lf 3473717) (lf 4630585349)) (node (lf 8117414157133615939724) (lf 68725718491165) (lf 105564391079976) (lf 8117414157133615939724)) (node (lf 11068532859376786292772) (lf 1941613) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 11585104751532957909034) (lf 1153060609606910172) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 9887797112474236461060) (lf 15906513101) (lf 3244363) (lf 9887797112474236461060)) (node (lf 106113677893777) (lf 9298167940976811278492) (lf 105565196386356) (lf 106113677893777)) (node (lf 1450033) (lf 139654017663206) (lf 1450033) (lf 1450033)) (node (lf 139100906021021) (lf 17249067261) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 3556941843) (lf 6107603027) (lf 3285391) (lf 3556941843)) (node (lf 29139809902597) (lf 1153045214430625952) (lf 139650862661696) (lf 29139809902597)) (node (lf 3557187619) (lf 1859795) (lf 3557187619) (lf 3557187619)) (node (lf 11732696719070832476190) (lf 3449251) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 153933775536136) (lf 6376104027) (lf 3539325) (lf 153933775536136)) (node (lf 15503515811) (lf 7047028777) (lf 2064508) (lf 15503515811)) (node (lf 846776247694688404) (lf 16980599019) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 175926222913568) (lf 3391773) (lf 175926222913568) (lf 175926222913568)))) (node (node (node (lf 13221568645) (lf 1044949476249747652) (lf 3277119) (lf 13221568645)) (node (lf 4228112411) (lf 139103053766869) (lf 1376296) (lf 4228112411)) (node (lf 8707709976289488486540) (lf 8389500973) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7010609527555859234970) (lf 1153060608667254972) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 253969) (lf 15906611405) (lf 3211601) (lf 253969)) (node (lf 123158188531856) (lf 69825498701855) (lf 1474612) (lf 123158188531856)) (node (lf 3288703017) (lf 1657385143260479536) (lf 3288703017) (lf 3288703017)) (node (lf 103915996946589) (lf 17249050849) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 3556941829) (lf 1794259) (lf 3482023) (lf 3556941829)) (node (lf 99517413499043) (lf 128658297348258) (lf 126457259802696) (lf 99517413499043)) (node (lf 12148170915) (lf 2097384) (lf 12148170915) (lf 12148170915)) (node (lf 12953575599) (lf 3178765) (lf 12953575599) (lf 12953575599))) (node (node (lf 14631010459) (lf 16846135515) (lf 3539327) (lf 14631010459)) (node (lf 10920940892388331929608) (lf 128108541313192) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1466535) (lf 17114816731) (lf 1466535) (lf 1466535)) (node (lf 9445602264933595545776) (lf 3227943) (lf 9445602264933595545776) (lf 9445602264933595545776)))) (node (node (node (lf 13221666949) (lf 1794253) (lf 3440961) (lf 13221666949)) (node (lf 4362346527) (lf 123709890928797) (lf 98967589650476) (lf 4362346527)) (node (lf 4228243499) (lf 130307833036972) (lf 4228243499) (lf 4228243499)) (node (lf 9224218816401005428890) (lf 14093884496544902529086) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 1425552) (lf 5436448785) (lf 3277151) (lf 1425552)) (node (lf 15235063971) (lf 17114603743) (lf 123157785346106) (lf 15235063971)) (node (lf 4362477585) (lf 1007735) (lf 4362477585) (lf 4362477585)) (node (lf 9298023808194401632412) (lf 3162371) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 117108525670533) (lf 120960574963908) (lf 3187075) (lf 117108525670533)) (node (lf 99517413499013) (lf 108203214782563847118569510) (lf 1736788) (lf 99517413499013)) (node (lf 1482805) (lf 8523849851) (lf 1482805) (lf 1482805)) (node (lf 17114325167) (lf 3244303) (lf 17114325167) (lf 17114325167))) (node (node (lf 88521223397525) (lf 68725987057755) (lf 123155772080156) (lf 88521223397525)) (node (lf 10994736874783114616866) (lf 7449960491) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1515701) (lf 9372081034554964132026) (lf 1515701) (lf 1515701)) (node (lf 117111478853765) (lf 3522857) (lf 117111478853765) (lf 117111478853765))))) (node (node (node (node (lf 1335429) (lf 15503794375) (lf 3375413) (lf 1335429)) (node (lf 121506840682637) (lf 68725987057693) (lf 94569274638376) (lf 121506840682637)) (node (lf 129205167038635) (lf 16040943787) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416622761) (lf 1711436586065690716) (lf 12416622761) (lf 12416622761))) (node (node (lf 92918464454789) (lf 5436448781) (lf 3342663) (lf 92918464454789)) (node (lf 4362346513) (lf 139103053717661) (lf 138550008840236) (lf 4362346513)) (node (lf 11745452199) (lf 8523735087) (lf 11745452199) (lf 11745452199)) (node (lf 139100906021045) (lf 1153061709118554302) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7674638256168252833928) (lf 123709085524113) (lf 3359079) (lf 7674638256168252833928)) (node (lf 1351717) (lf 1153045214564942032) (lf 1572928) (lf 1351717)) (node (lf 106114751766673) (lf 2056419) (lf 106114751766673) (lf 106114751766673)) (node (lf 69823350956063) (lf 3285391) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 116560313360516) (lf 794709) (lf 3441021) (lf 116560313360516)) (node (lf 127004935774371) (lf 1908841) (lf 138553498501216) (lf 127004935774371)) (node (lf 846777897163571364) (lf 8523833435) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 175926223028256) (lf 3490073) (lf 175926223028256) (lf 175926223028256)))) (node (node (node (lf 2483134469) (lf 128106595147973) (lf 3506485) (lf 2483134469)) (node (lf 8117414157133615890572) (lf 105180088500219139439820828) (lf 109962437656616) (lf 8117414157133615890572)) (node (lf 11068532859376786292748) (lf 8389501035) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 11585104751532957909018) (lf 1153060609606910140) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 95118293082253) (lf 14832738501) (lf 3260747) (lf 95118293082253)) (node (lf 123705863938193) (lf 9298167940976408625308) (lf 109963242962996) (lf 123705863938193)) (node (lf 35737416622121) (lf 139654017663150) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115557138605) (lf 141304359002337) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 29139004465171) (lf 5704933395) (lf 3375473) (lf 29139004465171)) (node (lf 10773096719422698307588) (lf 7181492323) (lf 116561655005256) (lf 10773096719422698307588)) (node (lf 3557187603) (lf 1728691) (lf 3557187603) (lf 3557187603)) (node (lf 12953575611) (lf 3482023) (lf 12953575611) (lf 12953575611))) (node (node (lf 1269787) (lf 6241869851) (lf 3359103) (lf 1269787)) (node (lf 1035923583082487970) (lf 15638257865) (lf 2080894) (lf 1035923583082487970)) (node (lf 846777897163456660) (lf 16980599003) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 141300197744801) (lf 3440925) (lf 141300197744801) (lf 141300197744801)))) (node (node (node (lf 10000375941) (lf 936859236700815496) (lf 3350935) (lf 10000375941)) (node (lf 6375596059) (lf 121510733455517) (lf 126455112319016) (lf 6375596059)) (node (lf 8707709974640019669132) (lf 13429788191944845393964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9224227824150620029098) (lf 2089087) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 385041) (lf 14832738445) (lf 3342673) (lf 385041)) (node (lf 2617548835) (lf 1576312652513886238) (lf 126455917625396) (lf 2617548835)) (node (lf 4362477613) (lf 1657385143260282928) (lf 4362477613) (lf 4362477613)) (node (lf 139100905971885) (lf 17249050817) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 5704687637) (lf 1744981) (lf 3359091) (lf 5704687637)) (node (lf 99517413531813) (lf 1892455) (lf 138551887888456) (lf 99517413531813)) (node (lf 1532083) (lf 2097336) (lf 1532083) (lf 1532083)) (node (lf 140200686117039) (lf 3195149) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 14631256219) (lf 14832853147) (lf 92369446043676) (lf 14631256219)) (node (lf 10920940892388331913224) (lf 1925227) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 104465954128038) (lf 17114816699) (lf 104465954128038) (lf 104465954128038)) (node (lf 9445602263833815416992) (lf 3408169) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 13221798021) (lf 1925325) (lf 3473729) (lf 13221798021)) (node (lf 4362346525) (lf 139103322218701) (lf 102266124582956) (lf 4362346525)) (node (lf 7449468971) (lf 1957999) (lf 7449468971) (lf 7449468971)) (node (lf 9224227823600260169882) (lf 14093884496544902398014) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 1187857) (lf 6510223433) (lf 3318163) (lf 1187857)) (node (lf 11476983971) (lf 139653010940122) (lf 1523770) (lf 11476983971)) (node (lf 97318524526761) (lf 974899) (lf 97318524526761) (lf 97318524526761)) (node (lf 1564735) (lf 3187075) (lf 1564735) (lf 1564735))) (node (node (lf 117110136348821) (lf 120960574963860) (lf 3219847) (lf 117110136348821)) (node (lf 1368103) (lf 131407277777095) (lf 138552693194836) (lf 1368103)) (node (lf 169328347856932) (lf 8389615723) (lf 169328347856932) (lf 169328347856932)) (node (lf 1144019871287689390) (lf 3260687) (lf 1144019871287689390) (lf 1144019871287689390))) (node (node (lf 121506840682651) (lf 68725718605909) (lf 1277980) (lf 121506840682651)) (node (lf 96218878664867) (lf 109412288176133265261609002) (lf 96218878664867) (lf 96218878664867)) (node (lf 12953526441) (lf 2072701) (lf 12953526441) (lf 12953526441)) (node (lf 117111747289221) (lf 3195179) (lf 117111747289221) (lf 117111747289221))))) (node (node (node (node (lf 1327236) (lf 15436677319) (lf 3391797) (lf 1327236)) (node (lf 121508719763613) (lf 68725718556749) (lf 98967321215016) (lf 121508719763613)) (node (lf 1053944579064422562) (lf 15772442795) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12953526441) (lf 208915598770268) (lf 12953526441) (lf 12953526441))) (node (node (lf 92368641532036) (lf 7315628109) (lf 3162443) (lf 92368641532036)) (node (lf 6509830161) (lf 139103053652125) (lf 139649520484396) (lf 6509830161)) (node (lf 16040452263) (lf 69826438324327) (lf 16040452263) (lf 16040452263)) (node (lf 103916399599773) (lf 1153061709118423230) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1812111379) (lf 123159329734856) (lf 3359083) (lf 1812111379)) (node (lf 29139809902627) (lf 1153045214564941984) (lf 126456722931776) (lf 29139809902627)) (node (lf 864788446912512144) (lf 2056403) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 69823216705583) (lf 3293443) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 270357) (lf 696393) (lf 3473789) (lf 270357)) (node (lf 11745435815) (lf 7047274569) (lf 139653010145376) (lf 11745435815)) (node (lf 846777897163571348) (lf 8523833403) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1441187619047604256) (lf 3244315) (lf 1441187619047604256) (lf 1441187619047604256)))) (node (node (node (lf 2483200005) (lf 128107132035271) (lf 3522869) (lf 2483200005)) (node (lf 4228128799) (lf 123709890978005) (lf 116559507521576) (lf 4228128799)) (node (lf 6936768500368374268044) (lf 68726792478765) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 11585104749883086422042) (lf 1153060609606779068) (lf 11585104749883086422042) (lf 11585104749883086422042))) (node (node (lf 95118293049477) (lf 15906480325) (lf 3342667) (lf 95118293049477)) (node (lf 123708011454621) (lf 1826911) (lf 116560312827956) (lf 123708011454621)) (node (lf 4362477615) (lf 139654017630382) (lf 4362477615) (lf 4362477615)) (node (lf 106115557138589) (lf 17249067233) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 3557007381) (lf 1745107) (lf 3408241) (lf 3557007381)) (node (lf 95119098552483) (lf 15504007331) (lf 123158724870216) (lf 95119098552483)) (node (lf 1482931) (lf 137454121795762) (lf 1482931) (lf 1482931)) (node (lf 106115691405487) (lf 3547567) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 10404368998033204142098) (lf 6376087579) (lf 3383707) (lf 10404368998033204142098)) (node (lf 1384489) (lf 15638257833) (lf 138553901154406) (lf 1384489)) (node (lf 1564857) (lf 16980598971) (lf 1564857) (lf 1564857)) (node (lf 141300197630113) (lf 3522845) (lf 141300197630113) (lf 141300197630113)))) (node (node (node (lf 13221601413) (lf 745549) (lf 3375425) (lf 13221601413)) (node (lf 1318945) (lf 123709890928845) (lf 138549740404776) (lf 1318945)) (node (lf 8707709976289488437388) (lf 139104127639725) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224227824150620029082) (lf 69826975227967) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 148437157003280) (lf 1712209) (lf 3424597) (lf 148437157003280)) (node (lf 2885984291) (lf 15101321435) (lf 138550545711156) (lf 2885984291)) (node (lf 35737416572945) (lf 1657385142991847472) (lf 35737416572945) (lf 35737416572945)) (node (lf 139100905971869) (lf 17248821441) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 29139004465157) (lf 12544200348022960848916) (lf 3252619) (lf 29139004465157)) (node (lf 95119098552453) (lf 108203214782563847118798918) (lf 139651399532616) (lf 95119098552453)) (node (lf 1466531) (lf 1900728) (lf 1466531) (lf 1466531)) (node (lf 12819325103) (lf 3162383) (lf 12819325103) (lf 12819325103))) (node (node (lf 10478164982626875818004) (lf 14967070875) (lf 94568469331996) (lf 10478164982626875818004)) (node (lf 6789194545579406164104) (lf 7449976939) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953526453) (lf 16846250171) (lf 12953526453) (lf 12953526453)) (node (lf 117111747322053) (lf 3424553) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 2751602697) (lf 1925339) (lf 3522881) (lf 2751602697)) (node (lf 6509830173) (lf 139103322218653) (lf 109962706092076) (lf 6509830173)) (node (lf 7449600047) (lf 8523735147) (lf 7449600047) (lf 7449600047)) (node (lf 106115557187757) (lf 141304358985951) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 3288473613) (lf 6510223377) (lf 3342687) (lf 3288473613)) (node (lf 15235080355) (lf 1843297) (lf 138550948364346) (lf 15235080355)) (node (lf 106114751783085) (lf 1007699) (lf 106114751783085) (lf 106114751783085)) (node (lf 35738356244511) (lf 3195139) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 117110136283269) (lf 117112082825364) (lf 3375485) (lf 117110136283269)) (node (lf 56628003282983) (lf 1071984270166999238) (lf 139652204838996) (lf 56628003282983)) (node (lf 169328347856916) (lf 8389615707) (lf 169328347856916) (lf 169328347856916)) (node (lf 1581121) (lf 3326223) (lf 1581121) (lf 1581121))) (node (node (lf 121506572230805) (lf 68725718605853) (lf 126454307012636) (lf 121506572230805)) (node (lf 102816082665643) (lf 15906726115) (lf 102816082665643) (lf 102816082665643)) (node (lf 1581241) (lf 1711436586065690716) (lf 1581241) (lf 1581241)) (node (lf 112163609419908) (lf 3309867) (lf 112163609419908) (lf 112163609419908))))) (node (node (node (node (lf 2483101701) (lf 1646665) (lf 3424565) (lf 2483101701)) (node (lf 6936696433977169445004) (lf 68725718556701) (lf 102265856147496) (lf 6936696433977169445004)) (node (lf 1417261) (lf 9224444023324234498218) (lf 1417261) (lf 1417261)) (node (lf 1531963) (lf 141304224768221) (lf 1531963) (lf 1531963))) (node (node (lf 109960827576452) (lf 14027432133) (lf 3195211) (lf 109960827576452)) (node (lf 6510092321) (lf 9298167940976811344028) (lf 102266661453876) (lf 6510092321)) (node (lf 8781505959783715651750) (lf 140203773485231) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 139100906021037) (lf 1153061708313116862) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1220629) (lf 123159329734800) (lf 3195245) (lf 1220629)) (node (lf 29140078370853) (lf 1153045214564843680) (lf 138551351017536) (lf 29140078370853)) (node (lf 3959857203) (lf 2056371) (lf 3959857203) (lf 3959857203)) (node (lf 69823216705567) (lf 3350935) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 270345) (lf 794697) (lf 3506557) (lf 270345)) (node (lf 15503532199) (lf 7047274537) (lf 1884262) (lf 15503532199)) (node (lf 828761849185206420) (lf 17114833147) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1441187619047604256) (lf 3326235) (lf 1441187619047604256) (lf 1441187619047604256)))) (node (node (node (lf 4630814725) (lf 128106595131529) (lf 3359035) (lf 4630814725)) (node (lf 6375612447) (lf 139103322218715) (lf 123156577386536) (lf 6375612447)) (node (lf 8707655931444491223180) (lf 8389501005) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 138001528610971) (lf 1139548160517701820) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 112711552966797) (lf 13758931085) (lf 3178833) (lf 112711552966797)) (node (lf 123158188531868) (lf 69825498701915) (lf 123157382692916) (lf 123158188531868)) (node (lf 35737416605737) (lf 1657385143260479568) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115557073053) (lf 17249067201) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 5704491029) (lf 14698586323) (lf 3457393) (lf 5704491029)) (node (lf 99517145063587) (lf 15772442787) (lf 1638472) (lf 99517145063587)) (node (lf 12550840499) (lf 8523800679) (lf 12550840499) (lf 12550840499)) (node (lf 140200686117051) (lf 3227913) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 120409073885339) (lf 14967087323) (lf 3408255) (lf 120409073885339)) (node (lf 26940786647049) (lf 15638012073) (lf 139654889193596) (lf 26940786647049)) (node (lf 1515687) (lf 17114816747) (lf 1515687) (lf 1515687)) (node (lf 7121298999747529801888) (lf 3178789) (lf 7121298999747529801888) (lf 7121298999747529801888)))) (node (node (node (lf 11074183301) (lf 181426532859980) (lf 3408193) (lf 11074183301)) (node (lf 35736342749213) (lf 139103322218709) (lf 139649252048936) (lf 35736342749213)) (node (lf 4228259887) (lf 139104127393965) (lf 4228259887) (lf 4228259887)) (node (lf 9224227824150619963546) (lf 14093884496544902529118) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 1433745) (lf 6510223437) (lf 3277149) (lf 1433745)) (node (lf 11208532131) (lf 140202833862875) (lf 139650057355316) (lf 11208532131)) (node (lf 4362477609) (lf 1657384043480219696) (lf 4362477609) (lf 4362477609)) (node (lf 139100905906333) (lf 1157564759124213952) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 99516339626117) (lf 121510330785989) (lf 3449251) (lf 99516339626117)) (node (lf 99517145063557) (lf 108203214782563847118798886) (lf 123159530176596) (lf 99517145063557)) (node (lf 12550824099) (lf 2056315) (lf 12550824099) (lf 12550824099)) (node (lf 17114325179) (lf 3211535) (lf 17114325179) (lf 17114325179))) (node (node (lf 10478164982626875768844) (lf 1810525) (lf 109961632350236) (lf 10478164982626875768844)) (node (lf 10994520702001000833058) (lf 7315742763) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12416622761) (lf 16846119099) (lf 12416622761) (lf 12416622761)) (node (lf 112713432342661) (lf 3457321) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 4899282953) (lf 15705260236) (lf 3547567) (lf 4899282953)) (node (lf 35736342732817) (lf 139103053717709) (lf 123156845821996) (lf 35736342732817)) (node (lf 11879702695) (lf 8523735143) (lf 11879702695) (lf 11879702695)) (node (lf 103916399665325) (lf 141304358985919) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 11879587985) (lf 12396644407632368042000) (lf 3490145) (lf 11879587985)) (node (lf 15235113123) (lf 12986944728738600452128) (lf 116561118134336) (lf 15235113123)) (node (lf 106114751766697) (lf 1007667) (lf 106114751766697) (lf 106114751766697)) (node (lf 69823350956091) (lf 3227907) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 98966516703364) (lf 120960574849172) (lf 3391869) (lf 98966516703364)) (node (lf 1324114368627269666) (lf 1044962122311188646) (lf 1835104) (lf 1324114368627269666)) (node (lf 1387137825643986964) (lf 8389615675) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 35738356162593) (lf 3408153) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 88521223348365) (lf 68725987057749) (lf 138548935098396) (lf 88521223348365)) (node (lf 129204361732267) (lf 15906726059) (lf 129204361732267) (lf 129204361732267)) (node (lf 1515689) (lf 208915598884972) (lf 1515689) (lf 1515689)) (node (lf 116561924366468) (lf 3391789) (lf 116561924366468) (lf 116561924366468))))))
set_option maxRecDepth 524288 in
private def p2076605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x98c2474243891a090c197c2650915090e02983b30912128c27d8409078a100c287835105c60bac2498263091e0b2411a8243097a125c2ac857907120e8c184832e897b06fc2d544a387620ea424785a9092d0ece1d9859e88db11b425e84db0b6605e41a984a309de0eb42df44a38b8204c409b84a3098e06ac2e5c5c70a4917060bc85c1098e167427685c98b3217122e3c0d90b87034400245b3897a136c25a80530b66167c263813709f616c420280a7082e07840df85c28b8b099426945c389de161427145b389b612d402984bd0b6613bc1d783ad098e138c09b80a70b6116ce26d84b500a612f42e184c7026e13ec0df85b28b870ed4271826309b517061da85bf84c6138a2dec00300c50aae17482aa8b770c7c1a783968b73018c045451185ce0c7c288444b88960cc2236c46d09b116de294815a8ac306fc2b045b586360e8a253c04d013616c2236c46d094d12a60be81f3827a07ca236c46d0952167c26144b989f606fc25c45b38a5207822c7c0c7094112a623685b309760b8c09b805309f6102420283c5082e07840dd81bf0ab20e24184833106360e8c2c784a88b6711b41a845b188c213ea2d4c1bf09f6029c25cc52903c511b623683a90762014c09b84a9097113960638534896f07040e18034895313ec202841703c207a40df84e4894f16a425385210b3e12a2253c4b70a42129a2c8c0a703d112de09b8521096e106c1e285b10ab20e241318591095d16c609b859d096615ac13284aa896f07a40f080a7037606fc25784b70ab214fa2d7c0a7013611e225cc263097116b615d826088db098c23644e184c613822d5c3650b2d16a61d885a784c6137a2d2c263095d168e0b782de8b4305e41aa452582f214922cfc17d06a516761b281bf0b37078423585968b330bac1aa4597869e0c7c1cc4595855e0ac42914593803e0ba407945918b1e0d421fec05302b903e60a880d102c5000600083fd01f1163e1718309059208d419b458d825e0782109c2030425162e1c6858987220da41b58317043d161e13184cc887310e4159446d87660ec4260445b868a096a22ac12d0616148a1f2c10107ca087a228c1570009113e0a4814b0781111e0a981d700870dcc0c940238046010a222c27306ee001421dc1570331109e1a2825c8827040c10f41d5834a07521f3c41307cd000621d800087e311541f8442188aa108220fc45b084d0ef622d83bc8803116c22343d388b60f4a1fcc41f07f10f6620f8400878b114422742fb88da111417d403587b200d2000c3c5000107560a981d48adb0a542b6458585720b120cbc197006914b60a5814901920f0222cc05309f50ef61de8000881f008c07a43ef88da103a1dcc03f0a59032e00080cb077211641f7434188da0d022c1c10103250f961ba8192877f01b400083bf07c908ce1188233022116061c084fd02c115f60a981a50af915fe0a9857d86ea040c0c944498276050401c432f86360cba1edc3590701065e22483da8323065c1a3819084e309c4139819483a3074401c457b818e12422bcc1d900710aae11d8336854f0aac10c82a68aef0334080810c8aeb0404060457386b20e6a1e7c455079d10b61418380842f10b410b4169829e067c0b4420f876e0d4a013c011041e009a1fbc54f07db0fb41fb4457876a0d4a0a1c1ef027b050c09e803887c3115c1f0457182fe0d4a1ebc3d7006915be116825889cb029c272456d868a0b2411382588ad70bac1a8442f805e044a1e5c3cb07ed0f5601a842f08b20f522b4c1830acf0bbc1aa456582ee039e07381728ac705d40b144f5802e01821fac0f309ea0fd2214c429042d158604d81e28abf0ecc2aec18106a5156e09b81e88ab30d9c2754557862e0e4221bc0e102e510ae21b83c3842e0f0c2154441805e0452212c34508490f8e22083e28a4f13dc0f0433f867e0cec2934555832606441bb80708aa7029c28a837e8aa30a5c12f454f80a6058215ac03503920f6c224841084a30ad41288260884b07d412c43bb8776109410b454d86b20dfa13ac2750575152e1b28188886b115c21a4549867e0e020eac03901fa0752124c24904f609522a3c31f065d109e21382168a8b067c0ca41d583aa064a2a1c3a9071915061d5853f85720e9229ec101033114ee1518539849a096a29bc1a907190afe1a4825a84d709b413582be88c314a40f443e988c20fa229ac1e90a6714a40b04531845a08ac1c4452f86be0e02296c12100710fb61e58408879b0f341f6452b84060b7a1ffc46107fd14a6202841687f7116c1fd45278a0607820f2c46b03c914960a681628a4700d410b83d708b6109a154c21d055114860bc83528a3f10740f4451d8532096a28dc2a3071914661b3838a8a2f0a5c12d451589ee07a221fc441087d144e22f844c8a230cc41cb844b8a1e112a281c39908d7140c235450f88da11aa286c36d0699142e04d81e88a1309341a6450785460e3a282c24f0699140e2368414881b0f342064453849a0982211c28707010d06229834087bb108c1e3c035078e0f72280c0c702b513fe054803889fb0f2423144fb828e057227cc1e309ef105c22fc46108bd110e236844289eb115c20c43c180020efe1e083be89e7051c0ad441d879a1072203c29707110f261e4840689e30d7c1bf440588c21012055c0ab0071033e06780d70009) (ReplayFast.packedGroup 6 0x58c1a181570186044c0608231007e16e2031c1290006018c0a280950115051626184b10a6a049e02984d881570694080802b004a04840dd821b088e0ca4044844b077201f40868233016e034424881270b7a022c04a80ab028a12fc13184c0828b04040888309026e0f9c26f827f09b104860d2802b0202112c223802504360ee41948089092207fc2614089839604040d2802b027a043406880b7004a08cc03e8003024e13fc2dc4025834a000c0e781010056087c1f282cf06ea009408883070242038c1964025834a00ac2258491034a00ac22581cd028a022401284c2828b073418481a50006073c1f281bb0772040410980e3028a1312109c003039e06940e583e4839b0694015844b039a12420ffc42709cd07360d2802b0202000c0e7844b01c602241dc81dd06120f940dd84e7028b111c21740c1821a030408f814481c7038c16680e90991038e0808157059a03a406080d1096204040ab82cd01d2030403e80c3004a038c24884d909860fdc267404386b2140c1f8402580fa00ac0808003039e069409e810d01a200940e583e500c608cc0454025834a000c0e78101027a038c015807d022207fc0ab8043015a13fc05482bb048e00940e68163068a084c26682608427098c133821309950ee600181cf077209d427443b9877213a2196c44706591326175852a87730694080802b02220db4089815703260ee403e800301a216e403e829d095f169c26c44ab8956099c25740e381c615d2225c4490aed10be2178427099110be1ac844b026e130a213c3f1082a143c27583590b2d075609b848e80fb093403e402b8006073c017802b043e0dd40ea4275862e063e18a821e80fb000c0e7815700fa186c10f82cf06ea0d32044c49105ce139a03ec4270202000c0e781a50c0e022412c82a100fa09d410f4089820206940ab800303fa08b4115822f085e044405c83b90112063c1a644278202000c0e781a502c60f9421382a1005e011c02d8259045a10bc08880c3019a04f4261861d0921187e17484ce8c3b18741f983dd099d187620281610961186e0fa82a104b107e60fc805904b91866026809b0a69185e1d483670a7b0e2c118838c88a30eb4252443b880a117c2a4815c8553086c154405580aa113a0e7c1a500de0ddc228853c8087073c021427586ea10ea0cac37700de0652032c4e9092201941c0419b82a6093422985ad04ea0ddc282826f033602fc307461587921064059461385020e12308c0c9018a0f022bac157059a03342ba4517849a145a2f0c1390bc114461a785108c1f0d242894115800604521f2c15707c918360bf835481ab050406a442182fe17f205dc0bb01d5103e0bf8566855f072c15740d581aa103a157c15302e5043e1578420820b0414087451384b2144c12d460b8b6611ea304c37303ae0e8a303c25d04b608ac0fe40e581ca07640b9443786020d320aac155086d0c0e181819a8c0b0c442a642478452091a301c1a102c907fe11681fe8c03130c09984a089af0adc1b883a4899b133413284d68bff01c40cc442d86b210b22a2c14f0a8917f617683548ba3093414b85d08bdb09f42f645fb85720982025c04b02b90c361ad830d06fd17e61d685708bef0bb4177820488ab04e418784548bd305742f483808beb06042e945f380b614722f8c27b0a4517be02380688897165c18f844a8bdb0d741c045eb87020dfc1128279085117a6023827704b5179e0b0815b00a2113a1dec3d7006a0ef4227804902b917960b6853e8bc707040e185228a8f0c2c2a345e1825a1154291854786b60dfa191c323063a148a1bcc23b05ca151a08ac0d5005a045408682ff0209086610c821b059a0de41a645bf82ba14b40b0455b8a9a0e042d4830b04f616fa1fbc3f707b902ce053855a811b02cc25b406588ba11a4287841d081a10ac09585e301920314032815d0676113c01a84b7011a078a032c04900ca0f042f045e382c2056c0288065089e178625b81e286c70c7c17b40df8356037a1b0c36106c5177e126825886c70d8c29145dd8522096a2c5c52902b9126e2c5849a8bb701340b041e7814e079a2ecc52907f9175e1d883528bab0ec41a845d3875e0d4a2c1c41907c201a2289c01900090c6e18d83a907450fd614b83b107190f7609b859287070fd40f442d78706144c19940d38306034a16ac3ad06a5058e0ab858281a7034c0a7819f02c5080616b82d501ba0f7410045d184b2096c00c81fc884f109c115845a8a2b055400243e78a2a0e12193c32707450bde2a685130661085e27e852e80db06240c582f700da0f9c10b445782fa115a2e5c179029a059a285c1b10b950cae09b850a85bb09fc2e6412584060b7416f85ad024a087419545c38a4a059400b85c28b9f12ac17584b28b9b0d7c05381370a2a0e02266c203099916fe21585be8b8304bc2c845bf8256148c04c81c303c504ae09581c103c110862148421040110ae09a80a303d10a2e215828a8b67015c00245a9850a0c3c1be44ef8266120a263c0a300690f561ea823e8947029c0f14439837e0fc609b81e0832f113c21440df829a158a059c0f301e20fc405980de82eb05340ba8164811f065c21c408d811a023c1cd446d86ca07141918398848711b412184948917015c06c816a890f014c25c4243890e123424582430a421212245c3b10913)) (q (ReplayFast.packedGroup 6 0x10e02982ed0256010c1f8854f063a105c064845f0b520572176c1370382070c17640eb804a05e407542bb87e611342c980f3066a00741ea40eb826e0b9c18f82f706b20cb40e081c3026e03ac258402589220094273419784ca1342091c45f0a8e057208fc09b0575009609b859d097613a418f82e706b20cec0b18343004903ae17080c9018a065a012c2e7063e058c1ac833b026e054c1c984b108f6128421381a5004a06ec0e081c305ee05cc2be812305c20c2407583770186047c220821e868711ec25081a1004a182c183433b865613dc211432d826e166a194c27b0701033e1888362816f033c2e38482802f05e4292830702e6005c05b8004864706c42e1431b860e13d42924317871a0db424d431382f21662183c14d02f20592180c36d0a6d0aee14382ba82570d6420183c90a1e1064231839903c604ac215854d07b602641eb822505ea09ec20f42ed85c2031406481970a9a11a420e840d08560ef20cbc053061e0c2c0ae841708560ef429183c904f6118c1ed415d880a10ec0ae827b032d0b861ac80530a9e14d41e480a308c60f6c2d485470be10a9615282df862e0e3a0fdc24f0bb901f603e81a506960d141278005032607ec20942c781b2001215dc4f907b5005600a81fc84eb0d642d483228037181c00d825c812f13a404b847a829704dc2ce4097885a11a401ac41d081a00d202ac0c70a66163201ac035009701540a5804a806b04ac01a81e3012e07a2128c2830875022613a8088819b033422480f482b70db4128413588d60222091c153032605cc05dc1230175027e09781e8812f04d425b4035812e027c01a40558c2201540ad42758a5213ca139c12f09c9059e0b380d70c0d09c60bc820e84df0174002425b858e0836106820484a3069c1c54241849a186a0fdc2a103f5038e1b981530699018e071806306a508ce26a82ef092d084e09384ea80c7018c1d684df01c608cc0eac56704ce133a093c3ad09bd038e0bf80e281df04cc2c840e382fa130c248821301de018c0ea837b06720cec09b80e309be049c0ae83c90832118c0f48381012a09dc2c241d5842603bc03184e909b20d9c13185e509bd03be077817d0985066e13b825e81df05fc077821300c609340ea8417092204dc0cd847b03d2164404a821189be0a642c241d586720cec10840ef82fe09041098063067607540ae815b009a0944271847f053203ba128c24704a211ea0eac2410426018c20483c9078a10641a882e309d20d9c0ea809b04b60c2413781370266120c128847284df0d9c0f0833103760c6a12dc389080e0a8c2d741d586ce07a40f181d5026e04cc0dd84070906135c13a42418426018c19d824102ba056c026817f08f6091c274825186ce06dc28d42478af6163c2414241814e0f2420c81e9026e05fc248421382fe08ca0e6c2770a71038e07182630919038e19c833b014e073409b85530b22084c1858417080a117c071815c839b136c09b81cc8467018c1d784c30922018c1d684df00c60ea4274861506720cec0ae815b00a2012406283c1026e154c2c8830b082e117c2f5408784ce134a031c06309d501ce043808b04e601ca0fdc05903f6097a116c271043d0846202845f0bd1006612c801904b5073623083fc80c70d3c2738063039a07fe1768490839b018c306849082df073410185a280c70d3c2738063098605bc22b81f784ce137a0b7c17d0b32133a040c29701020962092c24d0249057e13184be811b09942c34065869e139a031c06509be05bc03183c9048e0a640ff406382be081c30f801f00c60d3c20c8463025610ac1ed8277048e10241e58137011a0fc20f2c3b706a105be0af826509b1057e1a784e700ca137c031833b02be066c23b816f09960a6429c804700b2057400283c90832118c21c854d09760c4403e849c82df018c19c833b07fa0f2420c84630ab5057e175835502de080c12882eb05c20b7c18082cd000a087c0fb82410421018e03184e881df011c02981e480c703bc1a784e700ca137c1d8856b0466133c0cd847b02be163c0db858900c5057e19d815f07da0f72040c5170ba2006411685310ada017c040839081df03bc274829d03ff11ec0cdc33b009a162c19540ef89be019613184d900ca098c13382bd069e0e4c0cd80ef03fe093413741ff843a0a440ff426f85760a8c276826f09a503be053833b009a0c1c0ae840b07920f8c20c81e901de01a2183c0a7026e084a15dc47d08ee09be10185ac83370af413380a7049a133c1a7839304b6011c25c84bb09ce080c2cc816d033501961318267014e0af41a7839300ca09dc12383c90832022425184bb0376139c26c84cf0406066a123c33b04660572032c37b01da0ce40324233808e14e40934213867616dc0f44125839a04920ffc4db08fe0a84149821e83cb14e426d41cf86260cc20e6c2cd0692080c22985ad04de183a0b1c13306220bda0a2c30f0c2504a6187838480ab01540b0412186da0e3a089c1bf03ca16aa071c5eb00921842060c52d0a9d02ae0638160811306fc0f1406387620a741c6403f84fe0f9a015c0e3004b069401280d10a4900961dc81a50202111c015802504360ca404480ab024206ec0b1835700fa00fc031827709620e04234840d024e058201fc101034a000c015844708960094055807d04360ca404481210376) (q (ReplayFast.packedGroup 6 0x6406983b10ad6033407584bb011e06dc0e7815b010d023e04784e681d7069c0d480f701c3091c09b81c2800f001c06640d38032103c066804389d2034c25d8491008610e2069c491006a11a42a68605061e128402a81a508f501562a3832b0bda105c02a8428806b107401a83f0819b12c409c8064811f052c277859c80cb12c4032808f0976033425081b108f5033600c8561082a143c25e831309cd023e0cf84a100cb006420784e9003212440bc80650113166427340818342067c23a401d8266044a00cc01903ee133a00cc019076204e400e824d0101007626c8265003a132a043c4b90112011c047824680db001c08f4055880a009a025c08709c5010e021809b009a12e2021c147037e018c1ac8415082e0fbc287840508be062c2b984fb0a9a14bc049826d009201b201ac41d081a10ac25b80278bce184402485be80330064274401f837606fc02184ba8033009c031815901920e4c0ee8359049a007c248817f08421834107835309ce08141718453063e0ab41608163072e14e400c84a108e2011c02f8005081a00ac27d84ba803f133c0fb8027019209341c9801f009611ec0ae851d008e0154250813b0056073c25d401f849a0d640ac81bb037e12ec00f858f008611ec01a812c803f0704267801f0c3e04dc1c180f301d60fcc20285e6808701f40b0402789d203241c981dd096209340b284910306083c1aa83530bfa0b8c2fb84e708a60b042ef85130086055407080cd01a6076c01b802682cb03241c984cf003e09340ee82710b4217cc171847b01360cac09b841907060f8406185ef0b95010e02184a082c300ac0aec2990a25056e04d84728277093414c85df003200140fe851500560862096c469070209dc29c81238032017a003c063000d047e00e84ac8193007426c4007800e1362025c35900c600d423484710a9a0e042f68399044a0bd4214804b079210641f8408f852e0ec40fd855108b614c40c78406811b0bac0b7406d844a01b2032c2e700870c7c0b1401d803a018c003401d808616940218007069e007413285cf0ba9015e18280bf05a1010e00e800702f20d3c02185d70b320232021c5d709c100760038063096205e400e80570842010a02bc01d02f2001c1a784930ace065a00ec00702f2053419c806500ae12ec0df80c90b32099423b84d30646007424e405780ca05e42cc811f011e0684183805704ca134c002801d00561272047c0070672019408f80c908fe007404740c98676032208fc06502f205340dd817301d2047c0d085b3060d047e003833900ca05e42cc811f072a11fc23b82e902c6023e0478474823f0cec2e2406580ca001a00bc14d002d01c60db82a4802b08bc00a405380e20c0a012c13b0071007609985270c09003e1d88570800f001c2d383b10ae20072003c025000e12ec1b281bf09d212c40a3848708b20264051840307920fbc287846303160e642b9826d04e9001e012801d0b4e061c27484b1000e048c0298359063e165c238846f083a117c21d81e1001e078a003c2bd000e048a012c01d004a12ec274811f02471084273411f837e047c0ee859d011e1802012c18303ba034c0a784e9094218043028469083a07840f481bb0136055423d860b0c05007600e85a7004a0574242812d079210641d8837b04a603dc25d84870ac202540b0847281ef048c07b814988e6120c12381330c3104b61d884590a9e12ec12380f786da069c0ad8149062a03dc1c6401d8b4e009409683b102ca15ac273837b0039070e30c847a825b00942d38165025a12ec2d383b1040e04e40e141cf8296139a096c3b106da048c0e7838d071614f41478221025a063c10a41c38296070a10ac31905fe0852110c10706320bfc2588215829e17fa0e7c1a30961070e2e7835082cb09942674161853a090a0aec5a7027200920a4c29b0aad04e61d88520825b12640c3836d02b60c5c29e831501ed048e14e830081ef0a3c10f40f181b205a2075c099098d009601284e8819305e42e44025804a1242021c599065d00961ac80430049019e23483f900ce03c2060c47b094200ac30582c702d100960128359067604dc0f0841708be181425884a1011f142c23d4025804a06fc25d83590676054c0dd84b108f605e40d0817302ca03a42d94025804a023c24a84ed02f212d400ec31f026e00740f0833f0bb10076029831f05ce04dc0e081c3003a12dc0608409078a0cc419a822106c20322060c0c107f90076051842b003a160a064c5a7057a04dc173831f00a607040e180eb018a032406384b707ae1004308844f077a092c201840906820f1416581ce81d7058420282ba811f00942d382bd06b203ac249831f02f2121402980070b2e11c4237841d081a117c21d81e103c61164007c5a904f604b404c808e800f0d640e081c3000e04e425b83c7087a003c22a854d08ba143c15985ba811f115409c83d707f604cc2f0841f08ba11a416582fb081a03dc0a483fc801f014c13d800f0b01001e0e181c100a60c7c1ac8007042a0a14187843b05ae11bc11c808f0b75001e0e181c105c2014c0ae80a303d2105c20c812307c2001c034415d83860704170831f06b212dc1e38433001e178c185854705ee119417283c5025708fc199400f80a609ec1c0846908c6103421a83fd0492003c22740eb86b200940bc80eb0966) (ReplayFast.packedGroup 6 0x6e1b2801a80430b9c01040a3857a0a9a04fc2c509bd026e16184de81330b2426f4097851a137a049c2b709bd024615c84de811f0a5426f408d8532137a043c29709bd02161d584de81030ed426f407d815a137a03bc30909e101ce02e80f080db05ec0f7406981da0042033c0bd02e5003e03e800e80cb040401585fe80c307fc273405f85a602ea02bc0e909cd015616684e6809f0b4c178404b85a60812022c0c70bb500361b2800c807f072c0a98192807b06dc283403780ba05aa00fc283003d00d61b38542801b004c006854b03160e6417c80b5008a0002019c36f086e0e8a012c36f064d008619080dd05b1007e18883848037071c0c5809307350056003800909b9004e0e2818902360e62008c4910042000e0018490801f054c01581a50afa144c150822c800700cc01a802902fe159c16a804b02fe0d4c1aa85f708a60e840aa824d0976159c16a801f020e0774001800f0022008c026826708ed004613b8512801f16bc0078478800705fc1a983550bee114c1d08155049a159c16a851304ee008c023801b04ba181c00a801100260214001817101aa009407a40358052007c0bf81d702aa054c07382d5049a038c30782d10afa0aa2007c035009a003a019c02902fe159c16a824d06a60d542fb84530742055401984aa802700b42fc8013006e050408a400f89f606f401185b107920a2413e800e806b051c1af81e3082a105c1f784050312062c27d84f3016a011402880ca806300c41094033829a09bc0b3403189d20a0c00b402980121362011c52f09fa13ea00bc311002e03ba00fc01f092200861d48570803f1284248801f062213a200fc17f0ace007c077841b078a04cc0bf835505c60cdc11d84ce803f05fc00cc2d509bd002e214835d0bd50026004800a802f13dc1c2400984c6137c1d68265001215ac2674009875a14842588009082e101422c84bb06e6075c00f40098012078c04a83ad06a20ae412d83ad06a617ec1a2816d003d00260058263000e06ec00485590a82137a004c00909d1004e058807280130024005c00709d500262d380090376002c1a2835706e612ec22c83c908c60e0413b83ad05720d442fd83a705860b6c106400f88c61782004c0090961002e0dd801e801306ec005834706ae00240bc817301b6004a004c0090976005c00c800f091100660bc82d4802f002c0dd834702ee15941a28567040a14841ce8260801700240dd800b029a05e40b980db09760d7c009c00706aa0b8c009833b026e120419184a506220dfc23480670a3d004e00382650465002e00484bb0376007c005800f85ba137a005c01f0016041c0bc814d04a6077405b85250b9606c403080af00261224001c0030ace039401c814100460914114821b0209002e00f837b04a6077400581b90635002e244817902aa00142d980d70b950026004809b0376002c0408016801700240ef80a70146026404d80070622061c15a81190062003c1868019083e0eec21883d100160ffc22680208017042c084800b005100c608c811d062211a423283d9078a042c08483330016088c01483d3086200861328033023a04aa004c031050e0024010831107cd00c6004802103d2105c22f8311007e0dfc1ab80070376005c0d08481003e11e2010c133001306ec0608021082e002408b81e88043013c003826300a900260c380c1050e013c0dd800704c6015420b81e9001211a41e6807500ee024401e82b48013001c0dd80c1009e098c02a841703d20f7c132842306ae0cf41ad8137050e003c0278187037600d42a2801900d601d41f5843504aa0f0c2148411079e072401880690012008202ac28707d2117c03a842300d60d5c2a284a5093e114429f4035890615a424e401f875a14fa00cc2850251003e1ae8328800f006420780350032003c00f8007072601b4032848f0926029c02b824d0032015402f84bb026a16aa036c08d0b31019600f8019001e00d4126800700aa019426f805f097604dc0f384150a1e12f4273405f849a054c286805f05460904090851305fa00ac18c405f82a60db403682d1000602fc02f81fb0bfd01b60a9821d060a17fa032c007001e00d400c80578a4214940a6830700ba001412680b9069a0da41b58387084a087a02ac1bb037e12ec1b681530a1a015c0c94035895e007e00780070032032414b83f5068a0da41b5801d84b207d410f400f89d200641c981dd001e12bc107808d003a003c257801f09220d6401a84df0946105420b850f080a117c25884e7004e018c2f58325073100d6126801903f2090400381bb037e12ec0a98195043e0dd41a682cf0009007e248800f003a137c04b84b0803b003c1c981dd04e1003e00f8253003a12c42488063001d007e036801d80320c4c064824d0be600742488359065a139a00ec14d02f2001c0dd81bf02e612ec05d8554801f0af401a846908e215342a383db0c0a0c3c2508055051611ec134801f0ae5001e00c840f0032003c00e8007095e01941c98087097606fc1b284a3082a143c25e808f00c60e6c15684530406139a047c2070966173c0924087834e06a425880870291007600781a30976001c0da85af036600642d082eb039e120c00e8492810f069c0d480e080cb001c26f40438a52027a007c019001e0bbc1c9800703ba0792007c04300c9001e069800f000e)))) (q (q (ReplayFast.packedGroup 6 0xdd4070803e801700b4261805502ae036c005834506ee0dd410f802f01d202dc06a4007898601540be8006806300b402a802109d2000c258827700d200cc0328073043e030c07280a2804b130c00884c30062010c02a802501d205f40f8403189860154077402d8032098c26c401d81ae01b200ac01500b2001200ac091002a01f200cc019042602040434019800612c400c8055003a03ba015c4c3004f000c0154021800612c41d980198012130a00bc033005e01f200ac02d0009001e079804301d202b2001c007098602ec00384c3003200dc001805b02e9000e00384c30302136402b801509d2005c24880030622001c261818106b2008405f801f88ca0f140278089099d006600a84e90006005c24881310622001c2618181003e11941e2804f099e02241738331063e015a00bc007098606040ea8018802b001c2af84c2800f005c0018179000e0d4c00a8030802f0774025801709d200f40208034802f07740258067004e000c1bd81dd0096019c0e6801680cf016c0254017802e13a2009c0630026006c1de4025804a00e2015c0090961002e04880db001600ac0cc4065810611ea016c02d08f5016602c847a80bb01e423d405380fe11ea021c0a908f50106151847a807b06d423d4037835a11ea017c02f08f500ce150847a805701bc23d402980f611ea012c1d309d500561d484ea80230ebc275400f85ce00da005c15700c90026005800f000e13ac00484d9007a0044063801508120f2c1ee8085099d005600384eb0022003c005800909b200f403380aa801f029c00384eb001600f4008812f018e14d4023800909b214ec00384eb0022002c01e847b009a00a2005c4e9001e001c275800b0021003e274800f000e13ac00484d9024e0104012821f04560052012c00709d6049c00484d9001e009413b8257011a11ec02680230976075c0a98032804b001c2758127004a02d401c4015844e027a007c02b002a003c00484d9009a066c011402b80560054007800909b2010c0cd852e8087001c275801108d210740594015800e13ac00884bb002a013423d8053014e017413b808b0b8201c4021408b8012136414982a1043e001c27580cb011501c620b845f0a91017600484d9001e097a029c015009a00ae23d800f00121364046825e802b12ec00780070012136400a84eb06e6049c12f825d00820234047834b03ae1824029821e802b001c2758011001e002426c80b3082e066c21d400f8012136400384eb002204dc023800f024e029c2c882730b62105c25d801508f601640158004801f001c00484d9008e13ac008805d018e01c427d84bb06e6075c007847b0656105c00a80ae80e3002426c835105c604dc20483c9078a106405983f1065607a40dd847b012a023404c8259046a0d142da833480bb001c27580110012136409b80470c3214d423d8095014e084201ec00909b20d9c01e8291049e05640ee803501b2048c0fd403d80ba00f425d847b000e13ac0088137094d0176069805d043e001c04584ea80bb0a7c07a403d807a01c402e4091819611ea045c1d701cd00d601a809080fb022c23d4069852611ea033c047009a009e0138538804b07640124041812e024c1b880408087010c280405b80b611ea02bc5d309d500860988359062202fc28882e7063e0d3c22e846508860f14010833480ab033423d4027811a11ea005c1370b22105c202845f004e151c0a2800a809f04c418882aa80530284139401d80fa11ea00ac04d04a1000e0bc835302f2000c00c801d0052098c00a4029819203c407b80de803b0ebc00e80030051012e07c84d8803b000c0af80188007007400185f50985007602b801d04de172a00ec151012203242b14003800e13ac0a680690032019c001804b01360154126834d06de007402785a081370dc4282406781360ea405880350c2e0a4402ec0dd043d012e0bc835300aa00641d48003057e09bc2ef817900ce16841d084530416012a02ac05500af033c068800480ab05e40a685cb00ba0154002805702e614241cf8352803305e400c40f7819e001200cc01901ed03e600484c281ef03dc2904015802a12fa07bc0810121003e00784a0816302c425040f585be1282032c065094100f601e84a081e707cc25040f181f21282038c071094100ae01584a081bf037c25040ef89521282075c143094103a609e84a081cf15fc25040e581fe1282071c0fb0941038608184a081bb0c54250402d805a128206dc101094103660db84a081af04fc25040d582221282017c02f0941034e0d384a081a3034425040cf81b21282066c1af0941032e0d284a0819306ac25040c181fa1282051c10d0941026e0d984a080430b9c18f823b047a08dc1588201059616540878020812313ac043c007098501ce10b84f28007000c250405580aa001201bc131019d000e01b85c700e612ec00184e904ee1732001c003006d01ce0a7819f02d201cc1b9826f020211140324037898606ac0c080f90aba020404382c7006d021e0d580f90146122c0024085810e177c048808508a6082404d40bf84fe0df2007c1d7001d02f60ce84a0817702042ae4099811a026205cc0810b3d02de118856e808301042bc83a4816b02440204037806e0012058c1b30a3102be04883a4813f024404d4041813e010404d40ad83a207c2009c3650025) (ReplayFast.packedGroup 3 0x13a400184b1008e016402984fb000a0f24071846300ee0352006c4c30002010c01c800703da002c01884ba8003008427480030962002c25d8147004a130c02a801900c6000402384fb0046100c1e4828104f20fbc2878463003611b42a3852302fa00ec0e880ea800300b42618055002e14e401684c3004213a400184b1001612ec0a3802506b2015400c806304ee01a4297802300e6087c22e846908ce012402882f307de143c206843f0036003423681bb003a12440628013000208f4052818d04d60efa005c007005a130c02a800b03d6010c01c80c1032200a402e8538801700b42618055001600540348033043e)) (q (ReplayFast.packedGroup 2 0x642002c26700110006004800b01da001c01084e9000205fc188800508ca0f142b384cf06f201841aa400b805600240008491004213a4003817d000a003c00f4009817200aa003c027098600442cf4005804218142744001800612c4004802d001a14e42618001008600e400381ed001612ec01680550042) (q (ReplayFast.packedGroup 1 0x6140ea4001800a133c000802109d2000c2588009000e10b423483cd081a00ac2488283013a01340228075004601ac25d817d039602f4157808900be) (ReplayFast.packedGroup 0 0x1580010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076605 : (runProg 5 (evenMask 217) (s2076605,get4 s2076605 0) p2076605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h56 h58 h60 h64 h75 h91 h107 h114 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u12 := (R (R (R Z3954 u50 50) u76 76) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u124 := (R (R (R Z4155 u50 50) u60 60) u114 114)
  have good : Claims4 f s2076605 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z3534,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z690,Z2343,Z3979,Z690⟩,⟨Z1054,(R u101 Z2738 101),Z1054,Z1054⟩,⟨(R u124 Z1433 124),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨(R Z164 u3 3),(R u37 Z1908 37),Z3645,(R Z164 u3 3)⟩,⟨Z774,Z2373,(R (R Z4011 u50 50) u114 114),Z774⟩,⟨(R u71 Z1163 71),(R u56 Z2813 56),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1532,Z3247,Z1532,Z1532⟩⟩,⟨⟨(R u71 Z369 71),Z2048,Z3763,(R u71 Z369 71)⟩,⟨Z859,Z2464,Z4072,Z859⟩,⟨Z1220,(R (R u57 Z2929 57) u58 58),Z1220,Z1220⟩,⟨Z1562,Z3322,Z1562,Z1562⟩⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3875,(R (R Z488 u73 73) u76 76)⟩,⟨(R u91 Z945 91),(R Z2645 u123 123),Z4148,(R u91 Z945 91)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z3116 57),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3434,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1845,Z3568,(R u1 Z39 1)⟩,⟨Z702,Z2349,Z3984,Z702⟩,⟨(R Z1098 u30 30),Z2753,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1469 u30 30),(R Z3205 u122 122),(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨(R Z269 u5 5),(R u101 Z1934 101),Z3665,(R Z269 u5 5)⟩,⟨Z798,Z2379,Z4019,Z798⟩,⟨Z1182,(R (R Z2853 u103 103) u120 120),Z1182,Z1182⟩,⟨Z1536,(R u124 Z3291 124),Z1536,Z1536⟩⟩,⟨⟨(R u12 Z443 12),(R u57 Z2070 57),Z3823,(R u12 Z443 12)⟩,⟨Z878,(R Z2487 u108 108),Z4078,Z878⟩,⟨(R u57 Z1244 57),(R u121 Z2942 121),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1579 u27 27),Z3333,(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R u37 Z2278 37),Z3879,(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,⟨(R u91 Z958 91),(R u56 Z2666 56),(R (R Z4156 u50 50) u114 114),(R u91 Z958 91)⟩,⟨(R Z1339 u122 122),(R u121 Z3136 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3452,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1865 u108 108),Z3610,(R u65 Z65 65)⟩,⟨(R u7 Z719 7),Z2361,(R (R Z3993 u50 50) u114 114),(R u7 Z719 7)⟩,⟨Z1126,(R u56 Z2768 56),Z1126,Z1126⟩,⟨Z1494,(R Z3210 u122 122),Z1494,Z1494⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1939 101),Z3690,(R u7 Z304 7)⟩,⟨(R (R Z809 u76 76) u79 79),Z2392,(R (R Z4028 u50 50) u114 114),(R (R Z809 u76 76) u79 79)⟩,⟨(R u56 Z1195 56),(R (R u56 Z2881 56) u64 64),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1543,(R u124 Z3302 124),Z1543,Z1543⟩⟩,⟨⟨(R u12 Z454 12),(R u121 (R u107 Z2102 107) 121),Z3830,(R u12 Z454 12)⟩,⟨Z895,(R (R Z2537 u97 97) u114 114),Z4109,Z895⟩,⟨(R u121 Z1270 121),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u91 Z1584 91),Z3372,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u101 Z2310 101),Z3886,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R Z995 u28 28),(R (R Z2696 u114 114) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R u121 Z3143 121),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨Z1654,Z3501,Z1654,Z1654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1891 101),Z3616,(R u65 Z70 65)⟩,⟨(R u12 Z764 12),Z2368,Z3999,(R u12 Z764 12)⟩,⟨(R u7 Z1143 7),(R (R Z2802 u114 114) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1498,(R Z3233 u64 64),Z1498,Z1498⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u56 Z2027 56),Z3754,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u65 Z847 65),(R u107 Z2414 107),Z4058,(R u65 Z847 65)⟩,⟨(R u56 Z1202 56),(R u57 Z2919 57),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1550,Z3317,Z1550,Z1550⟩⟩,⟨⟨Z484,(R (R Z2164 u108 108) u122 122),Z3866,Z484⟩,⟨Z907,Z2619,(R (R Z4134 u50 50) u114 114),Z907⟩,⟨Z1288,(R u57 Z3106 57),Z1288,Z1288⟩,⟨(R u91 Z1597 91),Z3385,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z679,Z2332,Z3973,Z679⟩,⟨(R Z1046 u5 5),(R u37 Z2716 37),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z3155,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z1753,Z3515,Z1753,Z1753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z1799 107),Z3563,(R u65 Z22 65)⟩,⟨Z693,Z2345,Z3980,Z693⟩,⟨Z1058,(R u101 Z2742 101),Z1058,Z1058⟩,⟨(R u124 Z1435 124),(R (R Z3182 u30 30) u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨Z179,(R u37 Z1909 37),Z3651,Z179⟩,⟨(R u12 Z775 12),Z2374,Z4015,(R u12 Z775 12)⟩,⟨(R u71 Z1167 71),(R u56 Z2815 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1533,(R Z3259 u123 123),Z1533,Z1533⟩⟩,⟨⟨Z386,Z2055,Z3784,Z386⟩,⟨Z864,(R Z2482 u108 108),(R (R Z4073 u50 50) u114 114),Z864⟩,⟨Z1222,(R u121 Z2939 121),Z1222,Z1222⟩,⟨Z1563,Z3324,Z1563,Z1563⟩⟩,⟨⟨(R (R Z490 u73 73) u76 76),(R u44 (R u12 Z2236 12) 44),Z3876,(R (R Z490 u73 73) u76 76)⟩,⟨Z947,Z2647,Z4151,Z947⟩,⟨(R Z1336 u122 122),(R u57 Z3117 57),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3437,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1847,Z3569,(R u1 Z41 1)⟩,⟨Z704,Z2351,Z3987,Z704⟩,⟨(R Z1100 u30 30),(R u56 Z2755 56),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1470 u30 30),(R Z3206 u122 122),(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨Z287,(R u101 Z1936 101),Z3666,Z287⟩,⟨Z799,Z2381,Z4022,Z799⟩,⟨Z1187,(R (R Z2856 u103 103) u120 120),Z1187,Z1187⟩,⟨Z1537,Z3293,Z1537,Z1537⟩⟩,⟨⟨Z446,(R u57 Z2074 57),Z3826,Z446⟩,⟨(R Z887 u50 50),(R u57 Z2499 57),Z4105,(R Z887 u50 50)⟩,⟨(R u57 Z1245 57),(R u121 Z2944 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u91 Z1580 91),Z3335,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨Z599,(R u37 Z2285 37),Z3880,Z599⟩,⟨(R Z966 u67 67),(R u124 Z2681 124),(R (R Z4157 u50 50) u114 114),(R Z966 u67 67)⟩,⟨(R Z1340 u122 122),(R u121 Z3137 121),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z1642,Z3454,Z1642,Z1642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1866 u108 108),Z3613,(R u65 Z66 65)⟩,⟨(R u7 Z720 7),Z2362,Z3994,(R u7 Z720 7)⟩,⟨Z1127,(R Z2778 u50 50),Z1127,Z1127⟩,⟨Z1495,Z3211,Z1495,Z1495⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1940 101),Z3696,(R u7 Z305 7)⟩,⟨(R u1 Z814 1),(R (R Z2404 u39 39) u43 43),Z4029,(R u1 Z814 1)⟩,⟨(R u56 Z1197 56),(R (R u56 Z2883 56) u64 64),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1544,(R u124 Z3303 124),Z1544,Z1544⟩⟩,⟨⟨(R u12 Z456 12),Z2117,Z3833,(R u12 Z456 12)⟩,⟨Z901,Z2594,Z4112,Z901⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1588,Z3373,Z1588,Z1588⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u101 Z2311 101),Z3960,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R Z996 u28 28),Z2700,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R u91 Z1389 91) u123 123),(R u121 Z3144 121),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z1658,Z3509,Z1658,Z1658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1892 101),Z3617,(R u65 Z71 65)⟩,⟨(R u12 Z770 12),Z2369,Z4001,(R u12 Z770 12)⟩,⟨(R u7 Z1145 7),Z2806,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1499,(R Z3234 u64 64),Z1499,Z1499⟩⟩,⟨⟨Z334,(R u56 Z2028 56),Z3756,Z334⟩,⟨(R u65 Z849 65),(R (R Z2432 u79 79) u103 103),(R (R Z4059 u50 50) u114 114),(R u65 Z849 65)⟩,⟨Z1209,(R u57 Z2922 57),Z1209,Z1209⟩,⟨Z1553,Z3318,Z1553,Z1553⟩⟩,⟨⟨Z485,(R (R Z2166 u108 108) u122 122),Z3868,Z485⟩,⟨Z917,Z2626,Z4138,Z917⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z3110 57),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z1603 u79 79),Z3386,(R Z1603 u79 79),(R Z1603 u79 79)⟩⟩,⟨⟨Z682,Z2335,(R (R Z3974 u50 50) u114 114),Z682⟩,⟨Z1050,Z2722,Z1050,Z1050⟩,⟨(R u91 Z1425 91),Z3158,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z1756,Z3519,Z1756,Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3564,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z694,Z2346,Z3981,Z694⟩,⟨(R Z1075 u69 69),(R u101 Z2745 101),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u124 Z1438 124),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u37 Z1913 37),Z3661,(R (R Z188 u67 67) u76 76)⟩,⟨(R u12 Z776 12),Z2375,Z4016,(R u12 Z776 12)⟩,⟨(R u71 Z1174 71),Z2817,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1534,(R Z3260 u123 123),Z1534,Z1534⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z2058 u103 103) u120 120),Z3801,(R u1 Z392 1)⟩,⟨Z866,(R Z2484 u108 108),Z4074,Z866⟩,⟨(R Z1233 u120 120),(R u121 Z2940 121),(R Z1233 u120 120),(R Z1233 u120 120)⟩,⟨Z1568,Z3325,Z1568,Z1568⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z2238 12) 44),Z3877,(R u44 (R u12 Z559 12) 44)⟩,⟨(R u91 Z948 91),(R u56 Z2653 56),Z4152,(R u91 Z948 91)⟩,⟨(R Z1337 u122 122),(R u57 Z3118 57),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z1630 u30 30) u64 64),Z3445,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1850,Z3570,(R u1 Z43 1)⟩,⟨(R u7 Z713 7),Z2356,Z3990,(R u7 Z713 7)⟩,⟨Z1123,Z2762,Z1123,Z1123⟩,⟨(R Z1472 u30 30),(R Z3207 u122 122),(R Z1472 u30 30),(R Z1472 u30 30)⟩⟩,⟨⟨Z290,(R u101 Z1937 101),Z3670,Z290⟩,⟨Z800,Z2382,Z4025,Z800⟩,⟨(R u56 Z1191 56),(R (R Z2857 u103 103) u120 120),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1538,(R u124 Z3296 124),Z1538,Z1538⟩⟩,⟨⟨(R u12 Z452 12),(R u121 (R u107 Z2093 107) 121),Z3827,(R u12 Z452 12)⟩,⟨Z891,(R u121 Z2529 121),Z4107,Z891⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1581,Z3339,Z1581,Z1581⟩⟩,⟨⟨(R Z621 u5 5),(R u37 Z2291 37),Z3881,(R Z621 u5 5)⟩,⟨Z970,(R u124 Z2682 124),Z4160,Z970⟩,⟨(R u91 (R u75 Z1373 75) 91),(R u121 Z3138 121),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨Z1652,Z3458,Z1652,Z1652⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1875 37),Z3614,(R u65 Z68 65)⟩,⟨Z758,Z2366,Z3997,Z758⟩,⟨Z1128,Z2788,Z1128,Z1128⟩,⟨Z1496,Z3229,Z1496,Z1496⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2011,Z3710,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u1 Z817 1),(R u107 Z2409 107),Z4032,(R u1 Z817 1)⟩,⟨Z1199,(R (R u56 Z2884 56) u64 64),Z1199,Z1199⟩,⟨Z1545,(R u124 Z3309 124),Z1545,Z1545⟩⟩,⟨⟨Z457,(R Z2142 u58 58),Z3854,Z457⟩,⟨Z902,Z2615,Z4113,Z902⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u91 Z1590 91),Z3382,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R Z675 u30 30),(R u101 Z2317 101),Z3961,(R Z675 u30 30)⟩,⟨Z1017,(R u37 Z2703 37),Z1017,Z1017⟩,⟨(R u91 Z1421 91),(R u121 Z3149 121),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z1749,Z3510,Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R u101 Z1901 101),Z3619,(R u12 Z158 12)⟩,⟨(R u12 Z771 12),Z2371,Z4005,(R u12 Z771 12)⟩,⟨(R u7 Z1149 7),(R u56 Z2808 56),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1528,Z3240,Z1528,Z1528⟩⟩,⟨⟨(R u7 Z337 7),(R u56 Z2031 56),Z3757,(R u7 Z337 7)⟩,⟨(R u65 Z853 65),Z2435,Z4063,(R u65 Z853 65)⟩,⟨Z1210,(R u57 Z2924 57),Z1210,Z1210⟩,⟨Z1556,Z3319,Z1556,Z1556⟩⟩,⟨⟨Z486,(R (R Z2167 u108 108) u122 122),Z3873,Z486⟩,⟨Z924,(R Z2641 u123 123),Z4139,Z924⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z3111 57),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1606,Z3390,Z1606,Z1606⟩⟩,⟨⟨Z685,Z2339,Z3975,Z685⟩,⟨Z1051,(R u101 Z2732 101),Z1051,Z1051⟩,⟨(R u124 (R u91 Z1427 91) 124),(R (R Z3179 u58 58) u64 64),(R u124 (R u91 Z1427 91) 124),(R u124 (R u91 Z1427 91) 124)⟩,⟨(R (R Z1761 u97 97) u114 114),Z3524,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1818,Z3566,(R u1 Z38 1)⟩,⟨Z699,Z2348,Z3983,Z699⟩,⟨Z1076,Z2748,Z1076,Z1076⟩,⟨Z1447,Z3187,Z1447,Z1447⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u101 Z1932 101),Z3663,(R (R Z189 u67 67) u76 76)⟩,⟨(R u12 Z777 12),Z2378,Z4018,(R u12 Z777 12)⟩,⟨Z1177,Z2847,Z1177,Z1177⟩,⟨Z1535,(R Z3262 u123 123),Z1535,Z1535⟩⟩,⟨⟨Z440,(R (R Z2061 u103 103) u120 120),Z3811,Z440⟩,⟨Z875,(R Z2486 u108 108),Z4077,Z875⟩,⟨(R u57 Z1242 57),(R u121 Z2941 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1569,Z3328,Z1569,Z1569⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z2241 12) 44),Z3878,(R u44 (R u12 Z564 12) 44)⟩,⟨(R u91 Z952 91),(R u56 Z2654 56),(R (R Z4153 u50 50) u114 114),(R u91 Z952 91)⟩,⟨(R Z1338 u122 122),(R u121 Z3132 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3449,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1860,Z3589,(R u1 Z45 1)⟩,⟨(R u7 Z714 7),Z2358,Z3992,(R u7 Z714 7)⟩,⟨Z1125,(R u56 Z2767 56),Z1125,Z1125⟩,⟨Z1489,(R Z3209 u122 122),Z1489,Z1489⟩⟩,⟨⟨Z293,(R u101 Z1938 101),Z3689,Z293⟩,⟨(R (R Z807 u76 76) u79 79),Z2385,Z4027,(R (R Z807 u76 76) u79 79)⟩,⟨Z1193,(R (R u56 Z2880 56) u64 64),Z1193,Z1193⟩,⟨Z1540,(R u124 Z3297 124),Z1540,Z1540⟩⟩,⟨⟨(R u12 Z453 12),(R u121 Z2096 121),Z3829,(R u12 Z453 12)⟩,⟨Z892,(R u121 Z2532 121),(R (R Z4108 u50 50) u114 114),Z892⟩,⟨(R u121 Z1268 121),(R u57 Z3010 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1583,Z3353,Z1583,Z1583⟩⟩,⟨⟨Z635,(R u101 Z2304 101),Z3882,Z635⟩,⟨Z982,(R u124 Z2693 124),Z4167,Z982⟩,⟨(R u91 (R u75 Z1375 75) 91),(R u121 Z3142 121),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z1653,Z3488,Z1653,Z1653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3615,(R u65 Z69 65)⟩,⟨Z761,Z2367,Z3998,Z761⟩,⟨(R u7 Z1137 7),Z2799,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1497,(R Z3232 u64 64),Z1497,Z1497⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z2025 56),Z3746,(R u71 Z321 71)⟩,⟨(R u65 Z840 65),Z2411,Z4033,(R u65 Z840 65)⟩,⟨(R u56 Z1200 56),(R (R u56 Z2885 56) u64 64),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1546,(R Z3314 u120 120),Z1546,Z1546⟩⟩,⟨⟨Z483,Z2148,Z3861,Z483⟩,⟨Z904,Z2616,Z4133,Z904⟩,⟨(R u121 Z1279 121),Z3105,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u91 Z1592 91),Z3384,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R Z678 u30 30),Z2329,Z3968,(R Z678 u30 30)⟩,⟨(R Z1044 u5 5),(R u37 Z2710 37),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u91 Z1422 91),(R u121 Z3150 121),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z1751,Z3512,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3620,(R u12 Z161 12)⟩,⟨Z772,Z2372,Z4010,Z772⟩,⟨(R u71 Z1161 71),(R u56 Z2811 56),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1531,Z3241,Z1531,Z1531⟩⟩,⟨⟨(R u71 Z368 71),(R Z2033 u39 39),Z3762,(R u71 Z368 71)⟩,⟨(R u65 Z856 65),(R Z2459 u64 64),Z4070,(R u65 Z856 65)⟩,⟨Z1219,(R u57 Z2925 57),Z1219,Z1219⟩,⟨Z1557,Z3321,Z1557,Z1557⟩⟩,⟨⟨(R (R Z487 u73 73) u76 76),(R (R Z2169 u108 108) u122 122),Z3874,(R (R Z487 u73 73) u76 76)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z2644 u123 123),(R (R Z4147 u50 50) u114 114),(R (R Z943 u3 3) u27 27)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z3112 57),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1614,Z3433,Z1614,Z1614⟩⟩,⟨⟨Z689,Z2341,Z3978,Z689⟩,⟨Z1053,(R u101 Z2736 101),Z1053,Z1053⟩,⟨(R u124 (R u91 Z1429 91) 124),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R (R Z1763 u97 97) u114 114),Z3528,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076605 ok2076605)
