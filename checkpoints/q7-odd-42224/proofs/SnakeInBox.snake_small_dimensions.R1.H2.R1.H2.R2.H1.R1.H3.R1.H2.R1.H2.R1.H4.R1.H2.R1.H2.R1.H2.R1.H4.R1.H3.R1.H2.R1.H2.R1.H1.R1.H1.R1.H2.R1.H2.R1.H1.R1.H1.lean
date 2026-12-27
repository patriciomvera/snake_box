import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318390276241) (lf 7047274597) (lf 3441021)) (node (lf 1543675923) (lf 15436677319) (lf 1657385143260479536) (lf 116560715481146)) (node (lf 1286173) (lf 12618104422856248672326) (lf 3449251) (lf 1286173)) (node (lf 30239321546787) (lf 121510330736797) (lf 3342663) (lf 30239321546787))) (node (node (lf 13221601413) (lf 136901614297257) (lf 8121032745) (lf 94568469331996)) (node (lf 86321931657349) (lf 8560262142083443753096) (lf 974935) (lf 125358687682646)) (node (lf 10805829783) (lf 123709622509721) (lf 3227927) (lf 10805829783)) (node (lf 10920688686960707141640) (lf 53332690051105) (lf 3539285) (lf 10920688686960707141640))) (node (node (lf 92918464454789) (lf 105015844126878) (lf 109412288176133265261609002) (lf 123156577386536)) (node (lf 10256777044239291965458) (lf 13758931085) (lf 1153058409375531192) (lf 10256777044239291965458)) (node (lf 87046200935750735069642768) (lf 6376087579) (lf 3326247) (lf 87046200935750735069642768)) (node (lf 129204227498147) (lf 9445746396616225063072) (lf 3539297) (lf 129204227498147))) (node (node (lf 148437157003280) (lf 117111478853765) (lf 139104127590573) (lf 1736788)) (node (lf 1261025489527668744) (lf 1744981) (lf 210014909153374) (lf 1261025489527668744)) (node (lf 1351843) (lf 68725987057693) (lf 3391803) (lf 1351843)) (node (lf 12819226795) (lf 1062977070777794724) (lf 3482023) (lf 12819226795)))) (node (node (node (lf 1204357) (lf 1499299) (lf 7047274569) (lf 3383707)) (node (lf 10403094675) (lf 12101532530700077023300) (lf 1007735) (lf 116561655005256)) (node (lf 720662262378037388) (lf 119311441649815) (lf 3178761) (lf 720662262378037388)) (node (lf 56628540203047) (lf 1826911) (lf 3457353) (lf 56628540203047))) (node (node (lf 7231862348606289805445) (lf 1531963) (lf 128108608659657) (lf 109961632350236)) (node (lf 702645114753925252) (lf 1925325) (lf 7986667575) (lf 138553498501216)) (node (lf 1318945) (lf 123709622493385) (lf 3424537) (lf 1318945)) (node (lf 101716168335497) (lf 12986944728738600452128) (lf 3539287) (lf 101716168335497))) (node (node (lf 92919001391241) (lf 46734412161093) (lf 1941613) (lf 138549740404776)) (node (lf 118209782161559) (lf 53331750395977) (lf 1007707) (lf 118209782161559)) (node (lf 123705863938201) (lf 122060556427418) (lf 3506473) (lf 123705863938201)) (node (lf 7315234853) (lf 59930162520101) (lf 3359079) (lf 7315234853))) (node (node (lf 1187857) (lf 1026937276964864197) (lf 909419) (lf 1884262)) (node (lf 6789122479188201341064) (lf 1531274456545771588) (lf 17249042680) (lf 6789122479188201341064)) (node (lf 55528357404707) (lf 123709890978005) (lf 3326269) (lf 55528357404707)) (node (lf 3288719401) (lf 61029808136231) (lf 3375481) (lf 3288719401)))) (node (node (node (lf 2483101701) (lf 1499191) (lf 57731273269289) (lf 3506559)) (node (lf 46731190509587) (lf 128106595147973) (lf 1007699) (lf 126457259802696)) (node (lf 990879889489035404) (lf 118761685827734) (lf 3260687) (lf 990879889489035404)) (node (lf 127004935774371) (lf 6510338079) (lf 3244363) (lf 127004935774371))) (node (node (lf 40133852209157) (lf 483373) (lf 128108608430249) (lf 126454307012636)) (node (lf 47830433718291) (lf 6241787981) (lf 25233924214) (lf 47830433718291)) (node (lf 2214830105) (lf 119311307448473) (lf 3359007) (lf 2214830105)) (node (lf 8560118005452542083208) (lf 141302345490649) (lf 3277151) (lf 8560118005452542083208))) (node (node (lf 15944059559941) (lf 55530236715013) (lf 7315693645) (lf 116559775957036)) (node (lf 963857191877664914) (lf 53331750363153) (lf 1711436586065690716) (lf 963857191877664914)) (node (lf 1008894837821472912) (lf 53332555816989) (lf 3309867) (lf 1008894837821472912)) (node (lf 1062944631225090188) (lf 13134568226422340206628) (lf 3539303) (lf 1062944631225090188))) (node (node (lf 5436088337) (lf 1026937276964839556) (lf 7449927727) (lf 109963377180726)) (node (lf 7969822190145161560200) (lf 1531274456545656852) (lf 3195139) (lf 7969822190145161560200)) (node (lf 95119098552483) (lf 121510733455517) (lf 3440961) (lf 95119098552483)) (node (lf 3288703017) (lf 128108608413863) (lf 3473785) (lf 3288703017)))) (node (node (node (lf 10000343173) (lf 101717107859607) (lf 66527500738633) (lf 1245208)) (node (lf 10182728842672787832836) (lf 7969930299079227113608) (lf 8121147495) (lf 125358553464916)) (node (lf 2080595991) (lf 119311441764553) (lf 3490065) (lf 2080595991)) (node (lf 127005875298467) (lf 123710025195735) (lf 3211601) (lf 127005875298467))) (node (node (lf 40134926016521) (lf 1024045) (lf 136904835670185) (lf 100066832859176)) (node (lf 47832446984211) (lf 14027432133) (lf 140754200363224) (lf 47832446984211)) (node (lf 2214797329) (lf 136903761928345) (lf 3326245) (lf 2214797329)) (node (lf 10994520702001000833058) (lf 141302345441441) (lf 3408225) (lf 10994520702001000833058))) (node (node (lf 112711552966797) (lf 117111747322053) (lf 139104127639781) (lf 126455380754476)) (node (lf 18143619768329) (lf 123159329734800) (lf 16980476124) (lf 18143619768329)) (node (lf 6644080675) (lf 68725987057749) (lf 3473719) (lf 6644080675)) (node (lf 7449485359) (lf 129757943210148) (lf 3375473) (lf 7449485359))) (node (node (lf 14026940553) (lf 179227241021511) (lf 7449944113) (lf 125356540198966)) (node (lf 102814874558611) (lf 120960574849172) (lf 3285391) (lf 102814874558611)) (node (lf 125905692598437) (lf 139103322218701) (lf 3547567) (lf 125905692598437)) (node (lf 401449) (lf 127558852591782) (lf 3219847) (lf 401449))))) (node (node (node (node (lf 286725) (lf 97318457409680) (lf 66527500755045) (lf 3473789)) (node (lf 1812127763) (lf 15436792007) (lf 1657385143260282928) (lf 117660227125306)) (node (lf 6241361947) (lf 12618104422856248672278) (lf 3482023) (lf 6241361947)) (node (lf 30239724216359) (lf 139103053717661) (lf 3375433) (lf 30239724216359))) (node (node (lf 11074183301) (lf 136901614297241) (lf 7047028777) (lf 1277980)) (node (lf 117108525703317) (lf 745549) (lf 974903) (lf 126458199326806)) (node (lf 12819112095) (lf 136903762043081) (lf 3277079) (lf 12819112095)) (node (lf 10920940892388331929636) (lf 53332689952801) (lf 3359063) (lf 10920940892388331929636))) (node (node (lf 92919001325701) (lf 401441) (lf 16040960235) (lf 125355600674856)) (node (lf 100615582834835) (lf 15906611405) (lf 1024123) (lf 100615582834835)) (node (lf 88521357631641) (lf 14967087323) (lf 3408169) (lf 88521357631641)) (node (lf 129205167038635) (lf 6913040483) (lf 3391845) (lf 129205167038635))) (node (node (lf 1302673) (lf 125907571875973) (lf 130307497500845) (lf 1753174)) (node (lf 119307817394327) (lf 51132995624981) (lf 210014909087838) (lf 119307817394327)) (node (lf 1351717) (lf 68725718556749) (lf 3506491) (lf 1351717)) (node (lf 16040452263) (lf 1892455) (lf 3359091) (lf 16040452263)))) (node (node (node (lf 1335429) (lf 1499283) (lf 7047274537) (lf 3408255)) (node (lf 1220629) (lf 12101532526851584983048) (lf 974947) (lf 117661166649416)) (node (lf 990879889489084564) (lf 122060287959238) (lf 3162383) (lf 990879889489084564)) (node (lf 10847144907794660253730) (lf 53332690034775) (lf 3490121) (lf 10847144907794660253730))) (node (node (lf 1122313) (lf 1414197357163397146) (lf 128108608659625) (lf 116558702215196)) (node (lf 1237015) (lf 15705260236) (lf 2039929) (lf 126459138850916)) (node (lf 2214846493) (lf 136904298930389) (lf 3522841) (lf 2214846493)) (node (lf 6789194545579406164104) (lf 1585320401457250336) (lf 3178845) (lf 6789194545579406164104))) (node (node (lf 110512261243017) (lf 55530505183301) (lf 7315742821) (lf 1409068)) (node (lf 118209782145171) (lf 5436448841) (lf 1007675) (lf 118209782145171)) (node (lf 123705863938193) (lf 1810525) (lf 3522857) (lf 123705863938193)) (node (lf 130303739125901) (lf 57731139018789) (lf 3424615) (lf 130303739125901))) (node (node (lf 2214731785) (lf 954875284611965060) (lf 909415) (lf 2031736)) (node (lf 7969822190145161576596) (lf 1531274456545771540) (lf 17249042656) (lf 7969822190145161576596)) (node (lf 55528357437477) (lf 139103322218715) (lf 3350935) (lf 55528357437477)) (node (lf 3288719401) (lf 108203214782563847118798918) (lf 3408249) (lf 3288719401)))) (node (node (node (lf 4630585349) (lf 170432221601830) (lf 8121032805) (lf 3539327)) (node (lf 46731190542357) (lf 119310502125705) (lf 811091) (lf 136352864600136)) (node (lf 1302559) (lf 999917878962077846) (lf 3293455) (lf 1302559)) (node (lf 100617059377319) (lf 6376087639) (lf 3260747) (lf 100617059377319))) (node (node (lf 40134925950981) (lf 483357) (lf 136904835899593) (lf 136349911810076)) (node (lf 30238650343447) (lf 7315529805) (lf 206716307161192) (lf 30238650343447)) (node (lf 2214830097) (lf 136903762026649) (lf 3490079) (lf 2214830097)) (node (lf 8560118009301034123400) (lf 141302345490593) (lf 3318163) (lf 8560118009301034123400))) (node (node (lf 86321394720901) (lf 55531042086981) (lf 7315693613) (lf 117659287601196)) (node (lf 963870386419851410) (lf 5436416017) (lf 141304224653533) (lf 963870386419851410)) (node (lf 1335331) (lf 68725718605909) (lf 3359031) (lf 1335331)) (node (lf 1062946280693858444) (lf 13134550210374361710628) (lf 3391851) (lf 1062946280693858444))) (node (node (lf 5436219409) (lf 1630279) (lf 16040935598) (lf 116560447045686)) (node (lf 1269787) (lf 120960776315076) (lf 3227907) (lf 1269787)) (node (lf 125905424130211) (lf 139103053766813) (lf 3473729) (lf 125905424130211)) (node (lf 3288702993) (lf 130857454854342) (lf 3506553) (lf 3288702993)))) (node (node (node (lf 11074084997) (lf 12819292327) (lf 66527500738601) (lf 102264782405656)) (node (lf 86321931657363) (lf 8560226109437932765320) (lf 8121147479) (lf 126458065109076)) (node (lf 6375596055) (lf 136903762043093) (lf 3195157) (lf 6375596055)) (node (lf 819750800968704162) (lf 123160269373598) (lf 3375445) (lf 819750800968704162))) (node (node (lf 40134926082057) (lf 1024029) (lf 1925227) (lf 109962437656616)) (node (lf 47832447049751) (lf 15906513101) (lf 140754200363192) (lf 47832447049751)) (node (lf 53328528744465) (lf 9150593986187843240136) (lf 3211559) (lf 53328528744465)) (node (lf 10994736874783114616866) (lf 9445746397716005191888) (lf 3440993) (lf 10994736874783114616866))) (node (node (lf 918820095555379332) (lf 125907840344261) (lf 130307900350637) (lf 1490998)) (node (lf 18143619751945) (lf 5839167571) (lf 8255299679) (lf 18143619751945)) (node (lf 2886000675) (lf 53332555767837) (lf 3506487) (lf 2886000675)) (node (lf 7449468967) (lf 1062977070777794724) (lf 3408241) (lf 7449468967))) (node (node (lf 11879587985) (lf 179227241136199) (lf 7449747505) (lf 126456051843126)) (node (lf 120407060603027) (lf 990910679573102740) (lf 3293443) (lf 120407060603027)) (node (lf 125905424130181) (lf 123709890863261) (lf 3178821) (lf 125905424130181)) (node (lf 3288670225) (lf 1071984270166769830) (lf 3375485) (lf 3288670225))))) (node (node (node (node (lf 286739) (lf 97318457376912) (lf 57731273498697) (lf 3539325)) (node (lf 5570256915) (lf 1646665) (lf 1657385142991847472) (lf 123157785346106)) (node (lf 2214830101) (lf 12618104419007622332438) (lf 3547567) (lf 2214830101)) (node (lf 56628003282983) (lf 139103053652125) (lf 3408201) (lf 56628003282983))) (node (node (lf 13221666949) (lf 136901614182553) (lf 66527500509225) (lf 100066027552796)) (node (lf 117108257235077) (lf 181426532859980) (lf 7986798679) (lf 136353804124246)) (node (lf 14966579355) (lf 119311441666201) (lf 3326231) (lf 14966579355)) (node (lf 10920940892388331929608) (lf 1585320401457348688) (lf 3424599) (lf 10920940892388331929608))) (node (node (lf 110511187370117) (lf 21475229728) (lf 16040943787) (lf 126455112319016)) (node (lf 118207768879251) (lf 14832738445) (lf 8389615707) (lf 118207768879251)) (node (lf 123705863954589) (lf 14832853147) (lf 3424553) (lf 123705863954589)) (node (lf 1417261) (lf 7181475939) (lf 3424613) (lf 1417261))) (node (node (lf 1433745) (lf 125908377247941) (lf 139104127393965) (lf 1835104)) (node (lf 101715094462601) (lf 46734814781461) (lf 210014640652382) (lf 101715094462601)) (node (lf 24741763391523) (lf 51132995575837) (lf 3195197) (lf 24741763391523)) (node (lf 16040583343) (lf 61029942616135) (lf 3391859) (lf 16040583343)))) (node (node (node (lf 10872832132) (lf 1532067) (lf 66527500755017) (lf 3441023)) (node (lf 15944596496403) (lf 12101532530700077023240) (lf 974931) (lf 123158724870216)) (node (lf 990879889489084556) (lf 999917878962077846) (lf 3211535) (lf 990879889489084556)) (node (lf 10847144912193109418018) (lf 6510338139) (lf 3162443) (lf 10847144912193109418018))) (node (node (lf 22541129293829) (lf 12550758555) (lf 136904835915977) (lf 117658213859356)) (node (lf 17044108140563) (lf 1679437) (lf 206716307161192) (lf 136354743648356)) (node (lf 2214846489) (lf 123709622493337) (lf 3195163) (lf 2214846489)) (node (lf 8560118009301034123428) (lf 1585320401323032608) (lf 3277149) (lf 8560118009301034123428))) (node (node (lf 756688309946753156) (lf 55531042054213) (lf 8389501035) (lf 102266124582956)) (node (lf 118209782210711) (lf 6510223437) (lf 2072701) (lf 118209782210711)) (node (lf 123705863905425) (lf 53332555817045) (lf 3195179) (lf 123705863905425)) (node (lf 792728653582860428) (lf 59930162274341) (lf 3457383) (lf 792728653582860428))) (node (node (lf 3288473609) (lf 1026932878649892996) (lf 909359) (lf 2064508)) (node (lf 7969822186296669536392) (lf 1531270608053633044) (lf 17249009888) (lf 7969822186296669536392)) (node (lf 55528088969221) (lf 123709890977949) (lf 3375425) (lf 55528088969221)) (node (lf 401455) (lf 108203214782563847118798886) (lf 3424633) (lf 401455)))) (node (node (node (lf 4630683653) (lf 170432221601814) (lf 7047258185) (lf 92369177608216)) (node (lf 46730922074117) (lf 128106595147913) (lf 1666398940256026706) (lf 117661971955796)) (node (lf 2214846487) (lf 122060220711062) (lf 3326223) (lf 2214846487)) (node (lf 127005338443943) (lf 6376054815) (lf 3342667) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 1024059) (lf 136904835899561) (lf 94569274638376)) (node (lf 47830836387863) (lf 6241755205) (lf 25233924200) (lf 47830836387863)) (node (lf 53328528777233) (lf 136904298930377) (lf 3178785) (lf 53328528777233)) (node (lf 8560118009301034107016) (lf 141302345474265) (lf 3342687) (lf 8560118009301034107016))) (node (node (lf 95118293082253) (lf 55531042021381) (lf 8389501005) (lf 123156845821996)) (node (lf 1253401) (lf 6510223377) (lf 17181941996) (lf 1253401)) (node (lf 2617548835) (lf 51133398294557) (lf 3408183) (lf 2617548835)) (node (lf 1433647) (lf 13134568226422339960868) (lf 3195245) (lf 1433647))) (node (node (lf 82209907429036952849055752) (lf 56630687899719) (lf 7449976913) (lf 117659958689846)) (node (lf 50031738707987) (lf 120960776315028) (lf 3252619) (lf 50031738707987)) (node (lf 125905692565667) (lf 139103322218709) (lf 3506497) (lf 125905692565667)) (node (lf 401453) (lf 130857454854310) (lf 3539321) (lf 401453)))) (node (node (node (lf 13221568645) (lf 855785096552431766) (lf 57731139051561) (lf 116558433779736)) (node (lf 117108257235091) (lf 8560262138234951729288) (lf 8121147447) (lf 136353669906516)) (node (lf 10551960966121102983190) (lf 119311441764505) (lf 3277077) (lf 10551960966121102983190)) (node (lf 1035927981531652258) (lf 1843297) (lf 3391829) (lf 1035927981531652258))) (node (node (lf 9740061028098951421956) (lf 1423205655862673436) (lf 7449976939) (lf 116559507521576)) (node (lf 10256632915856673923090) (lf 14832738501) (lf 140754200232120) (lf 10256632915856673923090)) (node (lf 6509830169) (lf 1794139) (lf 3227943) (lf 6509830169)) (node (lf 102816082665643) (lf 8302034753247350751392) (lf 3490145) (lf 102816082665643))) (node (node (lf 918828891648401540) (lf 112713432342661) (lf 139104127639725) (lf 1523770)) (node (lf 1261025489527685140) (lf 6107603027) (lf 1720442135784570974) (lf 1261025489527685140)) (node (lf 6644097059) (lf 68725987057741) (lf 3522871) (lf 6644097059)) (node (lf 12819243183) (lf 127558718357668) (lf 3441009) (lf 12819243183))) (node (node (lf 14027071633) (lf 127008023060679) (lf 7047094321) (lf 136351656640566)) (node (lf 120409073885339) (lf 1761367) (lf 3326211) (lf 120409073885339)) (node (lf 125905692565637) (lf 139103322218653) (lf 3211591) (lf 125905692565637)) (node (lf 401425) (lf 130857387475110) (lf 3391869) (lf 401425))))) (node (node (node (node (lf 141839281831940) (lf 1532087) (lf 8121032807) (lf 3359103)) (node (lf 10134659219) (lf 44535120453701) (lf 1657384043480219696) (lf 126456320278586)) (node (lf 6241394717) (lf 12618104422856248573974) (lf 3383707) (lf 6241394717)) (node (lf 56628540153895) (lf 9298167940976811344076) (lf 3424585) (lf 56628540153895))) (node (node (lf 13221798021) (lf 101717040758936) (lf 136904835916005) (lf 102265050841116)) (node (lf 117108525670533) (lf 1794253) (lf 7986798647) (lf 126458870415456)) (node (lf 14966579351) (lf 136903762043033) (lf 3375385) (lf 14966579351)) (node (lf 10920940892388331913224) (lf 1585320401457348640) (lf 3490135) (lf 10920940892388331913224))) (node (node (lf 110512261111941) (lf 1613893) (lf 130857723322538) (lf 136350717116456)) (node (lf 100615985504407) (lf 1712209) (lf 1007723) (lf 100615985504407)) (node (lf 88521223381137) (lf 14967070875) (lf 3457321) (lf 88521223381137)) (node (lf 3288703013) (lf 6778806307) (lf 3506533) (lf 3288703013))) (node (node (lf 11678236816) (lf 125908377182341) (lf 1957999) (lf 1867876)) (node (lf 119309428072601) (lf 51132995510293) (lf 141304224751841) (lf 119309428072601)) (node (lf 55528088969251) (lf 105181121531399715726917660) (lf 3277117) (lf 55528088969251)) (node (lf 1450033) (lf 61029808365639) (lf 3252619) (lf 1450033)))) (node (node (node (lf 1089541) (lf 1532051) (lf 66527500754985) (lf 3473791)) (node (lf 46730922074131) (lf 12101532530700077006856) (lf 1007715) (lf 125357748158536)) (node (lf 990878240020267148) (lf 122060287959190) (lf 3244303) (lf 990878240020267148)) (node (lf 100616656707747) (lf 6510338135) (lf 3195211) (lf 100616656707747))) (node (node (lf 22541666164741) (lf 104466155389082) (lf 136904835915945) (lf 123155772080156)) (node (lf 30238247673875) (lf 5436448837) (lf 206716307161192) (lf 136354877866086)) (node (lf 6509830175) (lf 136903762026697) (lf 3244315) (lf 6509830175)) (node (lf 8560081976655523119240) (lf 141302345490653) (lf 3211615) (lf 8560081976655523119240))) (node (node (lf 1155085) (lf 46734143692805) (lf 8389501029) (lf 109962706092076)) (node (lf 819742003801809042) (lf 6510223433) (lf 8389501021) (lf 819742003801809042)) (node (lf 1008894837821505680) (lf 68725987057755) (lf 3260715) (lf 1008894837821505680)) (node (lf 1062946280693907620) (lf 13134568226422340206660) (lf 3506535) (lf 1062946280693907620))) (node (node (lf 5435957257) (lf 1026937276696404100) (lf 7449960551) (lf 102266795671606)) (node (lf 7969822190145161576584) (lf 12544200348022960848916) (lf 3187075) (lf 7969822190145161576584)) (node (lf 10773096719422698307588) (lf 139103053766869) (lf 3408193) (lf 10773096719422698307588)) (node (lf 3288703017) (lf 108203214755541699262988326) (lf 3449251) (lf 3288703017)))) (node (node (node (lf 9463472261) (lf 1396180759362191382) (lf 7047258153) (lf 94568200896536)) (node (lf 46731190509573) (lf 8560262142083443769540) (lf 991351) (lf 123159530176596)) (node (lf 6375612447) (lf 123709622509781) (lf 3457297) (lf 6375612447)) (node (lf 127005875314855) (lf 12913153249393756520478) (lf 3178833) (lf 127005875314855))) (node (node (lf 40133852274697) (lf 368669) (lf 128108474212521) (lf 1376296)) (node (lf 47832447000599) (lf 7315628109) (lf 141303956185305) (lf 47832447000599)) (node (lf 6509830173) (lf 136904298930329) (lf 3309861) (lf 6509830173)) (node (lf 1400875) (lf 141302345474257) (lf 3375457) (lf 1400875))) (node (node (lf 95118293049477) (lf 11953940561512800755716) (lf 110016824868412175078228012) (lf 125355869110316)) (node (lf 18143619768341) (lf 12396644407632368042000) (lf 17181941980) (lf 18143619768341)) (node (lf 2885984291) (lf 53332555767885) (lf 3424567) (lf 2885984291)) (node (lf 3288719399) (lf 129757943210180) (lf 3285391) (lf 3288719399))) (node (node (lf 11879456909) (lf 179226167279687) (lf 7449976881) (lf 123157516910646)) (node (lf 10404368998033204142098) (lf 118761551593620) (lf 3260675) (lf 10404368998033204142098)) (node (lf 95119098552453) (lf 123709890928797) (lf 3522881) (lf 95119098552453)) (node (lf 3288670225) (lf 1071984270166769830) (lf 3187075) (lf 3288670225)))) (node (node (node (lf 11074117765) (lf 101717107875993) (lf 8121032777) (lf 92369446043676)) (node (lf 117108525670547) (lf 8560262142083443769480) (lf 974951) (lf 123159664394326)) (node (lf 10805829787) (lf 136904298930391) (lf 3211543) (lf 10805829787)) (node (lf 1384489) (lf 53332690051153) (lf 3424597) (lf 1384489))) (node (node (lf 9740205152083120300036) (lf 105015911309487) (lf 7449960547) (lf 117659019165736)) (node (lf 10256777031044749778962) (lf 15906480325) (lf 136904768684216) (lf 10256777031044749778962)) (node (lf 6509830161) (lf 6376104027) (lf 3309863) (lf 6509830161)) (node (lf 129204361732267) (lf 9445746397716005126304) (lf 3514795) (lf 129204361732267))) (node (node (lf 385055) (lf 125908377215173) (lf 139104127590605) (lf 1638472)) (node (lf 1261025489527685128) (lf 5704933395) (lf 210014909153390) (lf 1261025489527685128)) (node (lf 11208532131) (lf 53332555702301) (lf 3359035) (lf 11208532131)) (node (lf 16040468655) (lf 129757741613220) (lf 3457393) (lf 16040468655))) (node (node (lf 14027202705) (lf 14362935495) (lf 1657385143260479568) (lf 109963645616186)) (node (lf 120409073868947) (lf 52232641372183) (lf 3350935) (lf 120409073868947)) (node (lf 1368103) (lf 139103053717709) (lf 3227975) (lf 1368103)) (node (lf 97318524526761) (lf 1908841) (lf 3416479) (lf 97318524526761))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x164e01d8423059e164c14782e70759182621e87870ea602ac11886530f8219622ffc2310caa17e609e86ea8a8700ec21181f90ee2150c0d345f78c9617be118865c8bcf08c432845e58946175e3a985d70425178601d828c8baf060c2eb45df8b3616dc17883ad048e0b1c15045d783021e322eac51504f5174e0fa84868b9b109c1ee83d9057e09aa2dfc0ab0f8116ce25182128b5f07b422687048b4f083c006458f895216ba2b5c1e50f8513f62b584fc8ad315ac2b445418ad6150229cc56b0a7114962b5852480c316cc03040078b66001a27bc5d709ed14f62f3853c8a43179c290457f8bce15fa2c5c5f90b1d13c62fc84f08af317e42ea45658bf2159228dc5f90a35142e2fb850a8a9715e42a545878bde161a24ac5ff092911062ff84408ac317fc2b045138b7e144a287c5bf0a1d16262df85a68a6716fc2c540758bc201d2298c5e10bbd14662f085cc8a2f17842c4411d8c12047224ac5e5092911062e98440823b14c408e45138a66047203ac51700e9143e28c807480c3144c030450b8a16018227dc50f00c1001e27d800689ef13dc00344fd89fa001a3e1c44308e51ace25486b28f27107c3c947c186461cba3acc3310eb11c0e23583c307d91ae613e83f28b5f0b6c05b83028a23144403042a5854a1c0c2d744f189e2001a2f1c0410355157e304855e80f701ec35c452f8c12178a279c0f7000e13cc29747bf8dda17a2387c4210b191aee261858d0d76134224cc4990e1d1ef61ca83930e090b9617282e88a6b14d403047bb874a0a1c18045358a1617dc29a47b988d61a1a0a5c60902950c4e13e83128a23175c28847b78d0a0e3c34145a585b6169425842e589260b941e943db82f20f6a3dac0c9061d1ece16d82ea8f63091c14b440f881e10942068644881f18ec20786908f5f168c2f447ad89220ba23d5c2db06091ea616784868f4f10842574761808e1d823d2c0ab061d1e8e05587a187120c3a3cfc17b07b11e7626184e08e43075c10947178936104c25645ed8bda17bc2ee45a58e2e0ba2162c3a70e42169202dc2c500b516562ca82a48f3713ac25e4799889213623cbc31905e91e561b783488f270b3c25a87238e4617b23c8c3390872012c14e4789853e0fec01587888f1f1244175478d816602bc3614775849a1dd23c5c31f09791e260bf81a48f0f02dc3c2c4a9042914ae13a83ee8a5317bc29445058a0a14aa286c50d00c11e0e1e183ea8a0f141c25480b70295151e21684b88a07140c2a3478180c2165c2fb850a8ed711943b5477f89360b6c259871705d515162f785448efb1bec1d646c5834e091436285448ef70b3c09e828f048a1de636285868eef0b3c1d645918b220a922a1c7250a851dd61e183ce8ee703241884771849a10541ea476f849a0bc23b6c4330971164e01d80e089f30a9427c85928ed701640e947698306084a3b3c6c50a511d963af817b03620f641ee82bf003a09aa146c423059e0a323b1c27d08520fe22d1c6090b451d860bd81b08ebf05ec13383dc8ebb0e64185475b814a0bda3acc04504c20a722c6c497095d13be277858d05491d5e235838f09111ade0fe82d5090d1396141843104fd10f625186b680db01b40358244868f10f421f83ce824b04941a3839a89c70b6c181448989ca12242714755892e12c20efc1e303be06ca2cfc5ef0b3d1d4e25182148ea3097c1eb474f88d611fa3a6c727090d163e2c782a48e9713b426b474981461cea3a3c38f09c11d1639c865c8983089421c84c08e87126c25847418dda17ea0dac1b302be06d239fc35907591cf619784be8e770e0c17a44c18672130239cc20f0e6f0834006473582e606c2399c46107b11cc60cb81b08e270cdc389472f84fa0c4238ac09d05ed170e39685c30e291cb61e1840307a51ae60ee812300cd170e35c85c28e57097c1ee4729890e0f54393c5db0e4b17fc2e145018ae214042f684b084e30a7c14e82b904e11c8e1d687218a0216ea38fc2db05d915de20985768e3b1b1c12246cd8a0217b42574577848a1b342bb46f784fa0fe2296c5f90a59167637b859c8e37118426a471986620274076454d8bf2153238bc6bf0bd51c5620184ae8e27139c260471186720cc434e470f880e12ba2e2c5ef0b89153e2eb854e8e1b0ce419286a48e17109c25c47098dda16da383c31b09791c1603082a50a1a1c0e2fc858e8e030ddc17a46ff8706135a37ec37505e91bee2ba85bd8b7e16f237cc333097d1bde2ff85b88deb17f42ed46f389021374378c6ed0bb11b4e12286078da6181a36fc5770dbe13822e5c5ef0b951576282855c8ddf0d6c09b83a68ddb182430346eb83f20912374c5ef0bd91b9e21583f48dcb17242f446e388d61202370c38f074d1b7e28286128dbb0e0c26c46db8c1a155e2f785568db3183436bc5ef0b491b5609e82448da718242b646d1813a0bd22f1c5e309291b3e030803f0a1617dc28445158b0213fe03084ff0a291b3625985050be917f62ff85fc8d97088c19984bc8d93154c2f445c98c1217222a9c6090aa51b1e2f686c58bde15c2361c00700c213c42fc850c89eb001c279c4f509e51b0628285768d7f17fc2ce46bd800e0a9427985e70b211aee2fe86b98bfe17aa0a5c553042905160a5814500cd1ade0c382128d6b02dc18246b3817608521c5c35107160e9a358c25f05e5) (q (ReplayFast.packedGroup 6 0x1746253818707de17442ae843c90271bc423f481189420e3c26e480f87f20fcc0f1c1e30335203618f84b89017093420e83cf09260ba2404c5890ab5201e3788484887f10fc29748058db61e1a401c65f085a19a2400c7bf09c11ffe08a811b074d1ff61e384948ff70b7c24a47f9878a0f3a3f8c0b304291fae23484de86c70d8c3c0c45509a11b1e1e387f080b3016431b461d806e03820b2c1650302068a02cc0590cd9179e017816d034d179602b80288a9b1b1c3aa4503834e05540d241bb806a06860c681a481eb114422583cd0b2a13f416f808f05d902163c082d680b3068402c861d010a135a06cc38909c10216210868109b2021434c84610bcd02162f38449038a125c25785e90dda1f842f885310bd61c942fa854b0d82168c2af8553099612ac0fc87c309da15dc3f584e1090e1f5c1ce812d0a16165c042850307aa0abc16b40858a2216c4286854d09f614f42bf84cb02da059c2f284f5031a06ec0d2822b0076036407a808504f20c141cb405980b2135a3fbc49b09c51fd622e82aa8fe7127432d405980b219723f8c16707a1016602c86188e8f121c3a382d50a190d9e2d683668fdf0d341d347ed85620abc178471d884207e438e84b483d707ac242848703b60f340d1471f859a0d5c1d245ad85d60ad4176436789f216b41b345ab867e142c28885ab0b620e5c16d871f05d60ad41b347e7867e0e5a3b6c4290ed901660d08497096217d436085e90dda08cc11886230c961fac3f3808b011e0254088810b00b2015c3f684f10fde04b437547ef8fc214323f6c153001a03ec155845d09b11f9e24b84b10bea1b043f584cb0bd21bb427085050fd21f9a3f5c1f7027209123f4c12d023603723f3c497096217ac35f84cb0bd21bb4270833f09be12ac0fd84210fc211a428685110b1616c41cb877f056a1c7a19fc2dd067e0baa0fdc39d09d904ee09d81fa8fcb132c08d84e08a1f045c27041fb806a07ec16a850e8fc7132c1c884e08e8f121c24082cd0e8d1f86265846d09bd1f7e12a84f0834318dc0d0866c8c9b0cd432641a1834219aa3eec3ab08f612223edc44b078a0f423ecc2dd069a0baa3ebc4690896120212dc25b08520f5a379c40b08d61bca3eac6f109011f4e01580e08fa3116426c41a1834219823e7c6ed0d0d033606683108f9b119c1f947cb8ada1bb424447c988c213623e3c7250b0906860d084d68f8b117c22c82aa8dbf1a1c3314653827a04c4317454983f204f43298244834319740d08548819b03341cd830a8b27024c1ad82ea8a9318642a485928d0f132c3424607884e0f622a4c54903f2139c3328663099612841c786df0d0d15262a486068f87132c30d477b88660c8c25f460783f219a424f846b0996137c30386868a9307e427386650d0e194c32f842d0a91194e2ba85bd0ae2161c29486528a9315240fc84e7064609f43328667027a105c12285710ae61514298877a8d0f139c122813d0cc9152627384270cf2197c2a4816307ba091c12b86648cf319fc191876304321cba2a4c42703f2139c01d8423034e15242a285330bba1a1c16786648b2707e42738677027a132c122856d0ae215cc2ba86ed0a5215142c385310b7a186c2c9867b0ce219e434286748cf310b4191827d0eda19e420b877b8f321dea3c6c3f307f21e260f184728ef712042438467058e1e223b6c27d0ec60fcc0f184730336110c0af83d88e53137436c830083e307c422982cf0e511b8e1a683570b290efe16383be8bb71c942ed86e285930b44164857a8e8f11a42c545178a2e14c4343c487090a112423383d707e6091c13982888d0b12843a3467f8646193621684be8c37127c23584de8c2f13ec2bf82788bff161c2ee45bf86461db200fc01f022115ee1c683910e09140e01d8423034d0c3616f82ea834319ac0d0866c8547114c3b8428d864612e212bc03b03f2108c3bd41a18bfe0684340861b09ae139c342813d094607e42df41a183421862127c423059e00cc127828e8343135c27381a1096e199409e81f9048a15b42a98665027a07e412286610f0e10f425184cb042605fc2b685710aea1bb429485870b7a137c233859304ae0c8c1fa86a284af0fd434841a189ce071414685550ab2156c2a985570ac21afc28185170b1215b4306830d0946132c26f84e10bf2132c25181f908da11ac2348245025a04e428580610a2213fc2bd85510b6216040d083970b2a0b6c05b830504f200ec211824905960a3a0d0c2a3067e0d0411581bb000606040ab81a1034600ec06d841704ae0bc2186c5f90d2d0a3621e878709ce128c2658753042602ac0598183051a0c342fc84a30426060c3a980b30156132c21e87870d3e1a9c3e081f90d1a091401d84230272035c2f285110baa093c2d8828b0b06161437686bf09c20bc419f8396861b15b42b986ed0a62137c2708389061a0e3426c844908c207e4234830f0d42105c24386b70c130b34382430d89ce0c3c34f428d8d2e1a5434d813d03f21f0412286890ada15c401d86ed0b0e1384146838904e60c322ffc5ff0c9a1a0430d81ef09ae139c342813d094616fa2ffc5ff0462185a2ffc4d709ce17fc2b685710aea154c29485870b7a1824118864f0bce1954329c13d0b2519463e0865e8b7f09142b685710aea154c29485870b7a10f434385930cfe1e1c10a85bf0d05) (ReplayFast.packedGroup 6 0x1d92469c01905f520be276882e804b0bcc01282f491a30094010810e919f1f443c648cd80f201fc0d948cb88be136210cc27d04311d9618c86b084330c4410c83f887330e641b6876491930c6c44f4343884e0aa2066c0cd06860bcc17a802510291bde21686f6918f097c17d42b1874e0ac41d548c586de0dfc15548c3885e089437c455b871e156a460c221097d1c9e202872708fd22fe273878a904320841224897912e17a245ec4ed09a91bfe27686fe8a6f00443674007800e14dc0b748bb84a60f3a45cc1370e3922de103865c9043208424248b5827e13fa0d6c221035922ce01b828e91630dcc3b2474d882a0b3c3a648af911e1992456c335063e09fa455c2cf08fd22a63338637083619aa2edc5db036921f6094824484ab105c0b6825510f9229e36086d4914b128433146b585b61ad2451c48b04251e8e3a987a309c10a661508299085a0a0a450c1f90c6d227e27584b8913b130c34248999132091244dc83f082a190a44cc13d0c31225e376875690db11943fa46158c8218ec31f86490c72191430a838f04ea02dc43648958c8218ec31f86f50c89224e30d86689107220c20b840b0d55220e32184010c8920fe20b84230d1d20c6193833904fd1dd641884d488eb0cbc358430d811e0c321f5c4c9071a137423a83a483e309340f8427784ee0faa29ac24d1031043607e810c8283015c0e940c18a22148c06040cf8a6a0502004c30b010e049c22a8009019d1d9607e834883e305ac0f845a5893616922e3c38f107d102620485c683d7105c0f541f1884607c22b5c48d110509be250856a84d709ac13746f3893e1bca023c17b008d1d863b0876483c710a40f145e38402178a202c4050ee9224611085ce802f088400b458590fe16123b3c25f05ed10463b380dc842f061c2088216911f197c37a8662808f10dc131804705760f8243ac1970df9204e40984888bc705dc2f148738f32120213bc38f071a09da3b0c4370ec120f612f843707ad1bf621583f885530fcc3c682a9088620f237ac40908d6124a168c2d1027e0eb235ec2d1075514ae20283c30a55094612582510d7915ae1c7868509220c0222ac2f705ea0af4136429b835a006c0d94047808e098c14d43f1889e0d6424086f509a10ece24f847109bd0aee15d82d88613130c22784548527113c0dac3c310e906760da819c84070c5c37e41e5876603ae075801901dd03461f8828080c708240064017832e10bc25f8017041611140f2821d04120fe4006827f05260ce40d881b303be018c06841e5885e12fc222819703ca0fe414981b1040606ca00bc20b085e12fc2228197002e06c40d981df032e0fe4184821d04070824103800d10e6018e0bb8063040511160cb842f07e901060bd81730019005e21784bf032e223c184821d04120fd4006856b03ca006c0208017035a11cc101844503a1223e0cb8729885e0fe2149c29304fd16762ce83a48b9f10bc25f449384ea12841c785cf091e124c3944801892e20043aa43fb886209f41fd4883892203641a4408981120d2240cc2ed0ec7124c1e7435186a20e341d34731859e0e92361c21f0e610486078812101d9078e3b181e30d7116be037806b075516a618d84be894f0c6c17a44558802220a182c1fd08aa16ba0c1c18303021b0a10bc4a7016e09d42d483050926085c40c83ee8b53129c2d4855d042d223604383af05e9222e402868481bf04f434280df0a0a184a444c4e10e120e9a443c31b103e0c44043812705ea0d0c1cd47ab894e02dc13a87aa8fab1f5426f4885811e025427845ff890e17fc14748838c3611ac3ea47c7879e1f1c1444881886a12fa43fc6bf05d121f622783d490f7109c25f44bb844210d425d473d88721cf243cc46d08d21c1243bc019004606c243ac40107a121ce0f2824090e30c8c39fc439097d171e22782cf0eea1cfc2de85c6817b020405e486f8b7a1eec17447838802127c23587828e071004381486d8f3a1b64183426b84d6117c15e84d890d70b3c1d5408786220c2c0938087019d21a623284d88de31224378883890cf1224432c7a30429218e30d848f07d5218623d8609098e137a41fc5710b761774306824509121a14097813f08da11a426487050e8e182415b83a48ab7156c2ab85890c1a20fa41ec607107a0f5a42fc5b70b821bb4360848908f2091242ec49109c1215e230885690b709144108482900f11b40f6880709111c7e1ab82490e3e16762ce82e8909b131c426485985b60c0242bc1790c0d21560f6824490a70d2c3cc4851815603ba427c46b0c361224263857a909b1324382484b8a1a159411e484981560852423c5530f4b1e9410a48458056079c0d5401d814a0bdc00e80ec90870dbc17a484184c21d6a304c2d50c1120fe18184910d0920f6013826a907710bc25d46fb8df6091241cc2cf0846121241bc453090120d61b784d690670cbc2a348318586135a417c34b09ad173e1f585cf0b961624306830109222042416c47707a120ae1be84d6905304f40fc803b01c214a42b88244904f139c40645d184ea1742412c37509ce135a411c2350cb920862988572903f0c6c185481d8aa610f213bc277103715fc2c840f582ce03d228ac3ed07d6061428a8276903314642ac481785e60bd4012826c902b0824404c20b0019174625384110ba2124c21e88090601))) (q (ReplayFast.packedGroup 6 0xd341478347048a16bc486401b885a088c02980c904161dcc03180d101d60874103814f0246028412080ed0036078214ac2950cd2088c25f82070cba132c33086630dbe223c16d860b0866199c1e18494852b088c25f80c9040e1dcc32e8281052a132c077812911421b4c44946918cca1a4433547b785b61eec2d246918c6e1e9c10385e90dda1a4436fc6df0cb91a462f4805301921a42388c7770cbd1bd606488e901da011440a46918dda103e1038811061d08061c687ee83c301ec0f0823f0bee015c0e641ab82e206ac05ec1ff0402019a029c665081e02ac0298333064e02f4348869b0af61a8a348c05306720c9c4574687891e186a207c20b081d0b16331865f0cc2188c1c782c4881f103c492414f8246053c120440f881e0824103821f001a17dc18ac0430afe07fc0bb80d9832606aa029c0d90cc9011e1318053008d050e18a81428c671bb42d1885d060115fe02180a1062a03a40a1c14300cd036606c857f0d3a0c7449580bd0d5e1c4437a86928aff15fc4894631911e19a22bfc0d90c620c941988695096217a437686870afd18c606c8631071e18cc331463181b202f43db869b0d2212c42f985bd0dfe18c409b886a8f6f0364319865f0cc61ebe13a840d0d07247c25685e90b4609ba319c31d0cc10c56024814701d1077611d866c81b3244c06c81dd01560c54386857b871e2424271431581b2077405e832501560c54351838f0fee1ebc258431589320c541c78662862b17a437685a30fee081c496868283bb03643358325017a081c0ee86630cd20e3c16d8633026e0d6c18a83a683bb0824105840f0096087c0ee890b01d10776103840f00960c9410f80bd028e050c3dc81dd0cd20ffc25685e90dda15ec3e187b68f73237410e41dd840e086c12081dd036515ee1ff84ad0bd21bb41f2c46b09110c562db85bb0b461bb4374830109120f942564125912e12c206cc2e10676032405e8125011619ac14086690cbe103425685e90bd61bb435f80d9105e0baa06cc49101b20c52092c0bd081e0494170833b01920a0410f820b0412081c18a83890f720d6c31143b389be0ecc237857a9237123c26d83ec824b246c170833b05020492496c4cb09c11ee6006865d0086132c074812911110496064821f041608241038315001a17dc092804300ae03a408781430f71247e366860c858b09d409b835b058a1602319c7550f7e247a207c665081e02f43358669064e0ce4447462b8c660ccc315492b8d4a0ccc34a48ef8386111a3dcc3730735103e332840f019202f43dc440f881e1992035c06b019d103e05e840f0f73081c25885e90dda198c1c786870f72122242cc1f90842171a207c0bd064a0a0420784b50bd21bb4103831510230e2427084cb0cb9202e02b800c87bf11841ef47298466197237ec64b046e188a354c37302151a0611d86a8817b199405e81970e521a043118137040e1974265880b0cc60e3c444835b0cc20cc437e480b826e087c18e83250cc2197c3b0835b0cce106425685f30b7a1dda37ec6630cbe09fc43586fd0b76199c37487168d031ca434080bc8d7b12b448885e88d031a0433189110bd21d52340c21f032e0324105875b040e08242fb800d02ee028402188ef035504d609a86bc817b199439483e3042203544058285064a0cc43318661071e0b6c25885e90bd617cc2d186ed0d7e16f405e4581871e21622bfc2070d0110fe2f985bd0bd21bb42d1838f0d0a09bc2d283a5098e132413c82af103502f63fb830104f215f42c0857f0a4a02f41d382b1069a162c263843f102102f616d812f017a1a143ec85ad098e1642494c66d124f08ec311480b9016249610389238cba24861198622923f18b43438626923b197c09b835b0f25202e4058729040e18dc32f865d0cc2109418e84b50cc61f3e3e785e89237026c48cc0a100c5245e33682390c950b9612687250d7e0b943b74915825e0e9a405c80b1227081c487c8230cd9202e39486370cbe12c42f587250d7e12ac27684d709aa0d2c1b9844910161f14333489b871e1a1c36c84e28e53226c394866a92131b5c306890e8e53065c41887289137242444d866a92231bb4487c687116d226e332833310620ce43318661071e0b6c0f8878d840e208a0f8c6610cbe18dc3368343059e199c12681f10b3a192c1a584d908ba135c25b878c90ff093443f486f85b6182c30886bf0b1221ba154c3ff0552226a486c12f0e09242e050800c92130c9c3354907822200a41c28268920b13b438d48bd88ba22f2481c37107020aaa480c5490c6d1d860cb8761102923fe23281d290ef21dc40a48fd884a12d23adc21f032e08721c3c2670eb50af615e838691f7099c47cc17d07bd179605085e48e6705e439948f78142026c00648f5843e08740118814833306641fc4735831e1cd2029c17b00a600a20a7c065029d20e60fc883891e7127c251867a91e3019416c48e18946128433a48778086087c0cb821d11c221dc477c07b01d11d8621587608047010c07580ed00f6008c0d548ed864e2242475c891044221c4474c2810ee5239e18888e5897e238e217843905010076064801d102913961fe84e507e923860cb829b1029237e20f84130d1d23760c9806691b7109420d868e84cb099415548d984c200320d4c1a9053d235e0bc83dc8013002418848d586ee) (q (ReplayFast.packedGroup 6 0x9c414f829d00160974478819a8c530bf445083e50cd21db432f857b8846174416786f1025e04fc403846b08d2175427f82cf0dc61cc42db85bb0dda161c27082890492213227bc6db0f490f961f2843c81a3006c068813709ee18e431e864706b612c42f485f50be6154c37686c10b7a148612286ef06a20eb41c8872110c113de06885210d3a1ab42ba85bd09ee01d61c786ee805b00b403a44f78a421a94068805309ee1a7435685750b7a15b42a988650ddd148645c80d089ef006c45c867c81a3034431142778786100c25885eb0e4a17a437685c90e5a093412982770c35136e09f81f3048909de26384db04ed0f962ab860d07c913b625783ef8bd20c4e2a986ed10ca1e72143c4cb0f4505f62a9817c83c7052c2f4417d90920c4a0a7c5e90aa6148410a40d183e2006c068814f0c7a191c31f8755071e0fbc1a285e90be620042a985a30dda16f426382130f6e12240ed86e30ce221aa0a7c66b01a212c437488590cc5034631b866b01a207c400d814f0cc203540be80530eaa17a42a982870eaa17ac46d865f0cda13dc333414f82fa19842bd866903c6083448740d18c6e19ac0f88053096217a40a7855301a20a1e3348241842a02ac39740d18cc2034432f88db096217ac06a8240808f0114023406f80de0eb20f8c01b0cb5014e02981f106660a1c3178681046e195420ec8bd118a1d2a143c1f106660cc418e82e100a6006c143841d0c72191c31f863b071e04dc40084b10bd217d42f985530d8216f410986b3048a04d415881d7109910760f88333063a0cc402982e1050e04dc20e84ed026e187e1c785d183f21bec43544ed826e1c74352441d8e3a1a4a143c62b0c3e18b431484ed11f907c6332863700a6006c0f8883106720c9c3118673026e1a2c34a8689071e174434d815f0d321074356856d0ade15d42a985a30dda1c942de86b30d0a09bc09a83ab087e123c143816d07a51ab609b86ea8d1704dc1ad86a90aea16f4377838f0eee1a2a354c1370d2322841224673826e19cc33a835b071e1a3e1d385c10d821baa338c12f116907c602981f0896f1eb426f41f18cd607c417e833b050a19c433041f18cc60c94330891d0c45014e332805303e212da324c38f0d1d12de19982a985520e3c335868f0cd90aa618e866283e3014c19986fe8043008413640538cca014c4188339064e07c444a863b0c7a18fc2e686490686190c12682a9059e0e3c16d859d06961364224881308ce0fcc25b84d683e3014c00d8339064e07c433186610cbe1734336415f884e057a0f8c65b10620ce41938661099a198c1c782db0cbe17440f886688a7b1cb429e405380a618da347c4c3100113de1ac812480a7014c27b83250d1e1a5434e84ed0ea91a3e192866b050a0f8c1a2866289ef198433584f7084a197a290c5f30b7a148227bc4f70af71d542f985bd0bd617f42f486ed0cbe19b426183590f3a137c168838d07221476261836310f113de32f87550bd6040406a80d10483199c4178125849a1afc172876f05d2059c0b682df09ee147404c40538036014c1428325048215ec34e81250d3515ee2bd86710d5e10f42ab860d0ead0abe15782e88ce304941a2424184821a8a2bdc67d0cea049433d40538036014c2bd84b10cd515ee0a786688a430b443ff850d09f615ec2908001017d014e33d80530ce11a0e12985a5056e0f52319c0fd0d5101c603880ce8b9b0e3c1ac886f1139057e40783f90016057c2e645e585920a2229ec24d0e4a0f5417283d3056e0d3424783c5078e228c2c884df03b614f40c5443f8426085405c8182868b1d542f485a30dda16043428279098e132421f857d06ae162a15ec057120d042602b8111021200a41a282bc8af717ac35f85e90aa613c416f821501020baa276c6e910b10fbe1c786390c7a191c3aa85e90aa6168c3768295842616041f4848884830904192870d0cea05f431f42418ce218ec349817d8eaa053e40e85e880a711ac41c85d90bba154c374843d093219f2023c26302fa179200dc0530036011c44886650036087c023805311d61cfc31840478cca011c48940ef8e3202940064047808e2492020c42b00821b0a023c0530036011c0778197029e23d435280ab0af61d2434e414f843e198c48885e90ec21c5c33340ef832e087c064820b0eb60824011800c8137012c12f84370539011e02384ed0136006c120804b008e087c02980c90ee603bc139814f02fe19ac33483c3080612bc37283ee829f081c0a7821c8137006c120804b008e087c029809b052a13b633586690cc6100c35e4241808e014c14087730cd619a432f8663080609d43414047924a006c0298241008e199a14ac21f12321bd2023c21f0096026c21b8735001a0a540508283008d026e061809b01d90a5647b86f48483014c140877301a21a8435686ab0f5e1a3a075c75504ea18cc2f440d189da1d2c26a83730f89006e332869100361b2c275863700a61a4400d80d104461be41ff80eb07c6198c40188a1071e0b3c10386df0c22183c2de853110d6121c09b84490dba188a0f0c8ef055503ae334866311420e3c103865d09961bcc22486dd12410346111801c803718dc029869104460a5443d84bf07c60ffc00d82070cc2200c45086670cc61b7c16d824d0b8e0b3c1c786130c2221bc2c385c5100e1c7c37886c10b7a) (ReplayFast.packedGroup 6 0x197a00ac0010036196c06a866d0cd60d6400a40018002198202fc2d900ca01fc0ce88cc80a3105422982cf0ba500b633188710cbd0006000800b044a00b409b835b00a2173c334805f0cc61d5c384807480bf21c4440865f0cce1ddc12685b70b721bb435f87ad112501461ad8101064e0ce441882c50cc6197c33482db00ea0d0c2dc887f0ccd00b60058001044a006c02f85cf0cd2188c01682830cc618c41c78757009610e43c88611053e162415c82d909c6051c428402d844a11ac4388051097e220432f83ff0cce0b3c393824d0786114c22584510c9601b4016865d001a132c3e181530c16184439287fb092a14cc1e982dd051e165400884fc80db0144106800d005b05dc016405f864e0ce4418866305b60e3c32f8631059e10bc1a18667049a10542ce834b09b211243e68812805309ac1f040018002198200ac7550bd21bb42a985f30b7a17ac35f85f50d82026400a400183e200a4005819f01aa19ac04c8663029e071403689050cce198c3aa85f30b7a17ac35f85f50d8217a437685530426085405580d30dc6149429c805f017e03940028001010205bc176824d0cbe01cc1c4827702bd01ce24481db00e5017e02f839100e5034e26387a1100101b633587550be616f42f586bf0bea1b042f486ed0aa6005603681430426005409b8351048a034c1d6414f905e053a0afc17d0cd1053e17e866b0eaa17d4360864b09b608dc2f985bd0bd61afc2f486ed0aa603540a180158426005410a414387222452071c245075a076443040d383ae218204cc7550bd21bb42a9838f0746050c359813f02c901ce371867102bd01b609f824500e60eb2014c6610cd607c4014833b050a0602014c1f10eaa17a437685530be616f42fa86c10052188c09b835b0a4100a6192865f05fa07c43aa85e90dda154c2f580990016067c06a89050cce0934069816300da197439c804301420af4071802880db106412687550bd21bb42a985f30a6617ac39285f50d82132c2d987e31002137c0aa81db068e053c16486e3051e01b427f409983e2026419d82850cd6060633181438eaa17a437685a30aa60e3c14a8344813307c419280990cd5039e0e483ce81331bf417e80d50202039c41787550bd21bb42a985f30b7a17ac35f87ff0132005410940998be616f42fa86c1027e0b4412281f30c9d005600a82eb0922039426f852303b6144200ac081017e147c291851b0a2202640ed8015096d039e0f18754805305dc021805700520af4073814304d207fc3b540d388321c9429e405388a607d43a682a280a3089406288e6805b089444080430142015c09080f101da00a40a380d300ce21c40ff88ff04d1002e332802d1252014c016800b00a219b411c88230986198c325889d0c1617f410680a305ea0bdc1a5890309a2070c224820f001a015c01381d080a3006c029800b053200b432d866d0146129c1b8838105560d2c11c864b0986028c17b8823041e08340e1800d00ae009c0e8844909a20c4c2fd402d8c6e0f7400580530036198c32d838f0e920b7c311856d0ae615d409b85530dda16f434284890426085426384c908da07e40c080b9017618241d4835f10f2164427a805100590f9615587d10cad0f7600580530e920a6400d865b0c4604dc16f856d0aea154c376881d0b7a19a4120865f059e0f742538025013a003410682870cb90f761a5886507510b7e354862285330b7c14c83b38cd619b4324866287470e3c3a188010bd217cc26384c90aa61bb42de82130d6612241d581db0c110b7e14c800b00a6006c335865b0cda0b7c45484ec85bf19b41c382bb8e72208a14cc6370cd6002c02982710f4e04dc2fa86c10d2109c63a4862280fb01f41f2425d8ab60852127c415049a1614144419b90f2213426f400b801618da0c3c48909c2132443c41658912138423684910e3e21320afc7dd04890496426849481cb0b6c16f80be8017014c00581f101ca0e241c781250d5a1a54423856c824b03941c78389026e0d6c03e86690cc62284122856d0aea05f42de871081cb19841ad81370d1d034623581f9071e0e4412288210ada0b3c16a82cd0b921bb428a848f0765007e0fc846b0f960912005c6230cc2002c0f880d101ca014c1c8838d03f213ac33684c306b201f400f8667082e113c1f884d108da180c298874680fb01f421e40e5801607c4068805307ca13ac336866909860d643ce860b0bfa1c2c2688045889e199a00fc70b0cd1002e330801f071e0e2406881f100a6006c06a866311420114333841701ca15542a9807d0ada002c12283a1024903963d28662808b0e3c33188a107121e942ac85530ada09141d1807d0cd2109c3b680450cbd01f62ab860d0ab214640c3840b1236186a022c4230a2d007e06881f1003e197426584e10c2615743a980ab087a1da430885890a661b040fc8245025e04fc02286630b0210fc1278616808b0bf40fc86690af6194200fc4cd03e20344029801b045222841f2866901ca198c16d801f0cce105c2e385450aae1b5c2e286b30f0a160405c804504f215f42b2823d082e05ac22981650fbe0f52022c5d1059e0934378871f027e16741a68878803f057c39c84270e160284131804507ae0a641ee84d3057601f400f415f84fe057a072c62905fa07e41f2857b001719a432f880304fa1cbc37b867f01ca)))) (q (q (ReplayFast.packedGroup 6 0x15613b866d0036000430c801f0c6e014c3118099027a058c11780550ada15d42de8201074e051c068c1430eee0e241c7865f0cc600b419182210312196a02ac2290c46186409e866d048a075c0f3811302be0aac1b9805480a718dc09e809306b6014c0da85b90346060a00fc2770cda000430c801b033e04f44508549003e1b5432f8669100615b42b8857301a2168c37685290a620d2c1a68357039600bc26c88cf0892199c0b384170fae1adc371812709fa02b604780ad04b107c60f884b0838f131c3f5406f827a01ba080c13d038e0912032c5f30b7a17ac35f806502020eb20f8c13d0be616f410085f50d8217a437681f106ae04220f8c5eb0d7e1e3c0324183827a08bc0c188550a1614241228889071a0a542db85c10b721bb428286bf09be03840f882f0852b04f4117818310aa1ddc0a381090c26141429b80e084ef000426183590c3204f414a82770cd50a56266829880370b8400d82a705290aa6191879a805f025401742a78cda0a661ac84c30002186409e8889071a0e4427582990cda130c2e085b90d8217f444c830509a10a6633684c30c320d6409e8889071e198c0a387770532197c2df86668547032c18742958002006c14a4299898622241c6822f089e038c3a084d0852b1864336866b027a130c1ac8277896201962f485f50be61bb436085bd00ca01fe0a1807e84d71c7431b4269840e196a12ec3851195096620882448493154c3b4424186ce1e3a037c06f030715d42de813d030501be2b885750a5216f403780e0845f07f416a877d048907c600981f910f2092401f41e3899622241c6814701c506d61c88143111216e40d1c6bf0f1d060e1d682010ada15bc37686bf0f1e1fb4071416f88f6137a080c491055e01d626584c7099208f42b48594803719940b781830c6e068c09e801b0c46024c1ad80530b6e17042dc86ed0d821afc12286fd05e207f412380750cce164c3ec82530922038a03ac43508c20f6a029c35b012604f410086ef00ea050c1d681470eee0e24331802d05aa197c19182210872196c0c485270fa6177a00dc66502de060c31b81a3027a006c1a58357069a014c2db85c10b721bb43608725048a21540fa81fd0336192c07183910f92123c42f8489105a199a029c66502de060c31b81a300360d341ab834b020204f4029865f0282199c0da865d033a184c360855d048a07c4331838f11360eac05a847d03c507c609e88710442196c3f8875303c602ac20087c10cd106d6332813d099a08a426c844903e215b42b785a30dda1c940da866903e6198c1c782db06061a141d58489016a131c236860883e7154c43883230442090432d41f1827a091408481f503fa182c11e81d70e4a159c1c884f9075611f43ed41418c6e10e4332813d0f92002c32581f5048a15b42d186ed091211ac33481cb119d014e332816f030618dc0d1801b069a0d5c1a5813d059e21ac1c483910016199c20a824d00a6192c0a0865d0996078c2b685710dda161c45980e283c7091442a810903fa1c1430587250fb5050626c88b101321fd2005c3890c6e002c3e485f6801710d410688b10015006e080813d099a078c2db85c10b721bb43608725048a079c0fa81fd0c96006c142819d0452075c1c884891112217c2358477091e19a41e888570ccd006e32f81f1003611840bc814083e3199c20a82e483c704f41008143074e0eb40a3877707120e3c16a865f005a198c19182210cb606242b684f7021106262a986ed02fa066c10981890cd1075e09e824510aa07d4425400b8f8a13641c282ab0016169a0d1c66502de04f433587550be616f410085f50d8217a43768147021309140fe8108833b197c32e86df09961f0c26f88931006119c35c40d181a219920c1c18302de19940ce834b033e228409e86d50a9215b42b8865f0b461bb42a2801f0cd2200c0e588cf0cce105c0d1817f07ee119c410839f0911072e139827d0b02198a0cec66502de060c068c19f114204f436a85490ada15bc2ba865f0dda1afc2de8201075a0e9c16382cd05aa0e3c06880e30cc619a44018491064609f43d882e8830719940b781818cd612c42fa86c10bf105be000861882cb038c01f84c709de1422071c4df01c61382017c02f01c1007e068801e82a302dc12e405581fa18cc087805502a1034620580d082bf11740e181ce82a710e4460410d86e604320a7c415082e1b3a0a3c357059a0eb2093c8790336061c0f6839f10b5042642a824503360e443ee40e3872221e2069c84d0e0a21e41e2844081330e14434408181fa18cc087805503960544091822e80ff038c26f406d81c22114122406589920e34270405f88660f6201cc039030500060008664805311ac2e486ed10c5006e21a846102f200a2005c4590f3d000603280010016006c0368225118601cc141805e80e713ac383406d80ca0ecc00d800100ca0aa432d866b0cda0fbc25840658002002c00d80650666089446188e5002a017e02f863080cb000437f8623046e1074325405f844a0ccc02584390f220a7c12c805e802b2394438881f06222204093839b054e0dbc40b40018cc20004336823b00160054000806d0016000400a80650c46245c3368823044a2204336820f041a197c333800d008602840bb81090252173c204866880db13ac260406586720c9c33686630b9a) (q (ReplayFast.packedGroup 6 0x19607180650cbd0346068865e806f0f8c013806d086a002c1428281006e0c7c3ae866d0472192c0bc83d901ef118c22d82aa806f00dc489866307c619b432d84c30f561b644494037804e038c036800b006e1862069c4e70cbe19a419a8546815f02dc41580ad0c4607d4098809304b101b6057890f0cce01b433640d1866a054a036c0d10452009c00584c3089e01b411080f7047219a432d81010c26182c308860f0d8215742fe85890a620d8c268834b06a604240fe81ed0fe2018406985510372056c1094127879e1fe41e388a30b1614ec0c5410989860d8c110865b085e113c1ce8245025204b409c851d0902120c20a82c70cbe0b5c19a85990b2e0ef42c5850b071210ec0ea858f08e6198c1fd827d0351040632d802701ee19a4217823b0c4608e422784c309be1e74233846908da0e24084836309a20d2c1a9858b0afa004408081fd08f211ec28e87bd0236198c13d81270d72197a093c24d0512052c2c141018cd2009c00582450ada15cc2d18531024e105432f82790201049e217848702820b1c1de8145032a0fd2008c12d002104261c4846d08ce196c0138669085e067c00585fb0c0a180436085870b3e1714093824503fa11e423d81410062197c084817d072a198a018c24d0ee20a3c1e7881900620f1c0478006828322b41f941278c0217142cf85fb0cd2002c0968139021214341268415079e20641e388848213168c32d865f0c2e040619a817d0d6a198a07bc44f0986009c005846b08020f0c30d860b0c1e1c9428c8531080a0f3c3c1847f0cbe091c13982c708720cd414b406d81a2009c005806d0476245c33486230c9a20ec2e7801b0cbe0c7c1dc83b50cb60934331808505b6022c17685070b3501b622784c3004e0f8c20083c30612224c12186130c16183c36085050e4a17f428c8293079e1344381816305ce05fc03640d1804e0344071c2250c3103463368027001608ec30c8623066e08340a488f701e2010c2d3407589ce01d2040c0810e1501d626a84d70eea116403a4027804e02be005809989ce0264056c64b09aa135c3ba845d00e9026611b882b0c4501d61b582aa80df140c0d040278cda18dc01380d500de0f8c00582e10f1a01d4113809880eb07e42618667089e105c05687d5048a11b4096813900ea14741a984d0815b07e420b85730a62121c2b787250d8e09542b8854509861f54236807509a20d4c1b1846900160e7405685950b1616442a08599015e06ec16b4075882e07e4005839d0c0a180430186c10a96167c2e28531048a1b1c243812d027201d40d280610a7e03440c640af882e15b42b785530e4a095436384f5015e0852068c5fb0c0a154c360854b048a179c09c85d6815b130c0fc84170faa11b4234803b049a150c2ff816705960b4c06884d106a6164438284f5025a02b2068c5fb0c0a180437686c10b0e1e74122828b0f7a04b42ea409990f60194040c8ad068501d606d87ed00e9009e31b806f00160e7430c8239046a08ec32e80270c460524325820d11ee02141a5820f0102003420b84230cce011c32f4085841a0444085805701f20032013c449089e199c213860707ae009c39c4081898613440fc87d508da17ec30286030dda1b042988245090e143c038406f8c6e244c037407f83a607440de820480eb00d401d808480df19a403e865a80cb0cd421984be80ab1d8c177405383ea20da01bc3371101007e30d87bf0931006e0cb842f112222b41fc401182721432005c6650002006c13b8619001619ac00884b10bea1b042f4813d020207c4049808f012a0194003835705c6056403a852e8023000430c81810017000430c813d04ee19b400d801f0c6e015408081f50ada15c42b985750dda14a429885bd0402051c037834b0f32002c070801100a60b5401b85af0906197c1c7846b0cc607cc334405381c6049c263839109de21ac284803e8017000430c8095011e04f413b801b0cda007c31b8055020215b42ba85bd00de0d2c2b9853103ea014c311807f05aa120c1d5846900161b8c333816909f901fe0008619012a023c09e8277003619b400f863700aa04042b685750b7a01bc1a5814704021bb4029862301c6049c26383910dc621ac27e865f02d20504333406f828e080411780d1074d015600082770cda186400f801b027a192c02a806f0cba132c03f834b069a0d5c3e48667010215b42b886ed0a52067430e80e28103132c31b813d048a21540fe80e30c26184430785050aba16f429880dd01c2004404083910fe202d4435865b005b088401640818e0a21e4367814f089622aa03fc13d036a060a037c0550c96006c000861904ee19b400f80530c4604f4114809900de0d2c1a6835709b21f24224845d0cce0aac07e807f0ada15bc2b885730dda1afc29485310ad603841768011049a0f2c35b816480ff04f41228855047a01d40fe856701c6153c27c860b08d20f142208157037101be09e81b500de08bc0eb40558c96006c000861904ee19b400f8053027a022c047809500aa1974265807f06960d341ab82e30f92199c00387fd0ade16e4305810880ff04f4117807f0ada15d437685bd03c501fe265813d11120e341c8822f011e2154286852d110a03dc0ab822b0ac615842de860b00fd015600d80010c3209dc336801f00a6188c04c80550696136422e80810555) (ReplayFast.packedGroup 6 0x154c2f5837d0cba132c2d987530fc2224c3f2816d000a199a035c05b0c6d017e2f484b0800b00140fe806b04890176013866b0a9a18640058027008e016c335807102920df404083ff080e104c20f8077015e017c32c86570c9e017409c407786fa05240e286370cd2199c32f80d300bb09740258633021a23dc05081730322017403b81ae8103011c038800b06fa1864081802700aa19ac1ce8081010502be02f86348107052408a406b8f3201aa040c58d0be214c40fa82450f3201ac236848080e3015431140058e4a1bb4209806109fe144429f85b50a46038c072818b000a05540ae80bf0d060492035c58d0bd217c42a98531020e01c4243405b80aa002c1ce8047033e07e408c80af00ca10842c685e90bea17c42a9855f0dda0924360854b0a6209140838071019e01ac0408485090e01a40d3850308ce11240b181410c42189c265875309c213641bc836b0556111c0db81bf045608141a0808303a613cc007805a815f04640fc8055015e002c1ce8047004e189433e84b10cde0df421085e90bea17c426586ed0d8214c427087e1048a045c0a7411983f20154005839d008e009c081866b084216342f485f50be2154c12486c10a9614c41228129020e020430c81158c46192c1be805e820f045410a408180e201ac040848680bf083c10688f700bd040e057865a80ab1ca40c18054812f154c08c821481230d541b2819a80ab011c11b806500aa183437484af0842062202ac065015e1864048824502660152048c237008e002c0f381f902ce06242c685e90bd6154c392812b0206024404b865b020a13842448213091e11dc1e88155000d040e0058047046e079c0fc812b031216342f587250d7e17a42a981670486046c081865b0c6e0414244811d0426119c2358477017605fc3348535020e198a095c6370286192a08dc04703f206242c685eb0d7e17a42a9865b020a05ba083c3fb0cbd041608d821480ab019411b800b073a011c1228105020e04ac0c281890b1a1dfc02a85f108da14c40c64189829618da02ac58d0efe17c4298818d08d6015431b864b0cd205b433340558b1a17ac39286bf0efe015427f81870b6a06220c2c12b00160e74210858d0efe17ac2f886bf0a62063423684ff0b6a06120c6c48909be120424284c709920acc152839683131afc3f341858fce05be3c784e080ab094c22880548297052c3254167808e07d40f681fd0016228432d864b02960e742c685e90bd61c9427f85b501c619a40b6866702ce13842448187091e11dc45d4167873a06140b384c902dd059e1c4839d0b1a17a427f85b501c619a40c282dd06aa0e4c33185d50642059c127865e830b13fc2da819b072e0d9412985a481c7154c23580e30c35060e2b886e9004e06063aa866a82db10ac39940af840e1864057800b008e009c335865d0bee132c0a584af0bd21bb426f889308ce065c27283210192103a0a5c3ff0826052a0a7c0710f32121a057c0650a02019410388a1048a18dc32e85f704621084023800b0302188c1be82070cba132c4508065042213341ce84af0bd217d42f585f10b921bb42a58531015e1f8426f850f08d201c40358487034e140c037853b0af205b433384570fa2053c15682aa82db05b41e487fb09e10606103872880fb127c03e401d844600720bac17507bd05f6479861482cf128c0be4165863208620afc4010bb500a624f8028802b0c6c00a415b885621da00ec32700390566198884082af1294295414f86e61f22010c2c1004102be34380ae82971ccc33341438cce1f240bc837906d6057c155414186fa136209cc3e504ba195a069c7c509b1034606884e10fd2034a084c2dd072d040606d800b073a04c4049810110aa02dc05985110b621f9c270818706ca1e3a080c13101260372023c0470cd9038e24480290992085417f839680db10ac1ec4047898601b4023823900ca12c42f485f50bd6154c37686c10a0a1afc39285fd0f3a137c1b1846708d211b406d80e3011e025444987bd0cc604040bf81970426196a080c19f07f61b9c46f865f0cce09342278771079e0f1c00340e38fd20cfc38240db827207f412240478c32243c11c8027047619ac06d8413083e188c32586670cbe083402385a681b7002c013823b0cd6130c25785e90bd61bb42fe84df0472119c311864b0292083447b808506960db41bd84d10556112447740d1898e132406840d389be138423685aa81a3124412040af88d60fb42448485030a045c03840818392069a036c66d0c6e01b426180650f4e10842f485f50bd61bb42a586bf0bfa1c7426f84e108da04e409681f90022147419f80db0a062212036c6370986009c274800b03f201943d384210bd217d42f886ed0d8214c411d823909be13841228467071208d4094806d0892186432e864b0c46083447b808506da0dec0f0406d8d76121c1a583be80cb009c335405f9016044201bc63f00fa19d2013c03700da002c170802709ce034c33482850101009e01b802700da10d400586690cda08ec3118823122e05e446b8607057e116c155836d01fa234439c4037804e01b4005803709ce12ec21a88270cc6196c05780e30e26186201bc02700da002c01b80650cda197c11d86230472192c4118179073203dc02f40658016009c036803701a20f8c03286630cda196c26188051125))) (q (q (ReplayFast.packedGroup 6 0x198c3ab8668809b09bc2448685056209e423480478992206a01fc6a700fa19da01bc099003319b4004803b003a035400c82a90f1a089a00cc0090076007406a802d003200dc45086690612199a01bc323085a20cc13e872f006e01c40cc80cb11b1006619184330ef616fc12f876511aa089c17b83af076e0a8c1508019015100ee336801d0076208c332820700b900ee336802d00120cd4411823b00aa188a01bc29d052e01e402683b711a50096275828c802f10b40b24009801219aa00ac1ef02d61b12004c009003a035401d802d002e006c00a8221110e0a04471802502da1d7c39c85f6804b007406a8009007600b400b801b0636005411088870502011c13980250cba199c32f86650cb6105416784a3007208cc2c1862305120e0c01f4025806e194c32f86650cb6188c25182370c9600941a5837f06de134c3bb82ab0b6e070c22385530dda119c433402585e6136401282bf04d9006e18d84e70f16088400d401780760074040805b0cbe005c3318665027a0e3c43585b70a0e196a02dc6310cc9011e21784b8807718dc01d80650012007406a806b06362094023807304e6197c02d8664808f0c6c113804680d70074004803b00ea01dc005869703f2108c167805b027a2084139846b06861a6a01dc637003a019400480810076197c18d806b0e76022c414866480d7194c0fc82450aea16f4332805b10d609cc035403b907e01dc01d800b03f21a6434b86d5027a0b3c12b85730d8a1744410824b079a14c41c8838d0d6e21e2040c099001101de005868880cb002400e8027104a197c032863680df1ef40c340658cc6199409e861e808f21ec1408886806f0e0c1068046801319ac3368009003a00b40378037086a2324032866500bb130c32d888b0cc500de037801d006e01744114073819a207a02ec0d500b900de037802d00120074411831b04fe081c03980d5006e05f2039c427041a203a01bc2070636130c03980370d0a184c2ae87870cb500de18d820711c200dc35140738d1a1a7c33b82170d4d01c6195881f111a2032037c02d00b3208c11d80590c4501ae1c4881e80cb13ac25d40278cc22294013405d840e089c3cd4047808e0bd201fc24705e50026004866c80731bb42a98286801300b400e80d5046a08ec32e803900ba0c6c31b862300b201cc110803f0011017611d8663114a188c103865b016e0164332855b0f0d01661068058807308d432e823b005a007406a819f0f1a00e418d82270c461e6c02ac20d00a9016e0fc85e10ef21b5201cc23b0986197c331865b0c4600ec10680390cca0166195805586ee1c04023c025013e003201fc8e3113d002618d8008807302dc06f4033886e1caa00ec01d0cd500c613380a505f5007630c801d005900be0198038803b0074000802f104a19b200ec4a3114a007432d402f8472192c411823b0c4605240518377010900b6005866080570c9c19b88a50001006e101882711c6021a009c86d09b10046025804308a9002e0098047099a001406a82e10cba132c00d84970962002c00f85e90bea17ac1ce86690aa61bb436087e109be138406d823308ce188c035837d005600b409680d7002213fc3a988850b6a196c0cb86e70cce1ff416d8108805b0b8400280d5008e1334009801b092e12c42fa86c100161974119862306fa00ac0cf84cb0bd21bb426f84670be614cc2f587250d7e154c00f8669048a07d423b847b08f217dc0b686670062197c016865b0a0e16cc331817f07f500b60cb805b09c900ae450887d00b1006e002866b004e127c25084a30cd2196c015801b0442065c016842f088a19943b0820b059e119c09e8667082a20840f381f5035a0a6c3258171001900ae33580270946196c24f8669114a122c00288a10c6e00bc332813d12021b54401865f0ade15c42b98575064619e413e86bf0e4a14a42a285310b7a00ac333402f8cd602640234013808e13340028229002600bc24b84b1001617a42fa85eb0be2154c36087250a6201ac06d808b011e0254311837d007e192c042814502520754103865b00de08f201fc0db03ea1e641228129025a18cc06986670826014c23684fb09ea05a41e383d0805f01540324013808e0014098809300ba067c0388497096217a42fa85eb0dda1b0428286bf0e4a215407080dd01b609140fa81010296192c01787e909c2122424884c709921e3c23b85ad05da13bc1a580130a121f2401f85350ccd00be0178091061a0302038c05d0cd6009c24f84a30cb6005c334405d800a04c413580470cd6009c31b805d046e199427380ac80df159c2888097020a02cc08e406b800a125c25885f50d82036c2f486ed0bd61afc282800b073a011c26680d0805f024c05a80910f6500ae01781470402105c3eb858b0a7600ac1e780f507a500ae20b8247053a0a5c01582c703d601ba02ec005091a07e42c988a70b41016e13e83fc808f243c0238055894609a2002c0050916123424f84a3092e186402d866b0cb619a445280550446032419388bf0cfe21ec18886650cbe20fc3338273059e093412788530f8d016e00284970cd6186400284a30cb6229411180c9064e20543cd84bd03ca0c3a02ac66b0cb618dc33488ed114900160c1805d008e009c2f7866b00d6052c02e804700b6009c005839d00aa188c335810300d616342fb85e90dda) (ReplayFast.packedGroup 6 0xdfc03c40ad892e24b2052c097015a0bd2003c415000e0f543ed8250813f0444311406986e2188a026c09f124d00be131802e806f01a402680368137026c31140a386960d8417d809d8146188a046c09f0c4501ae004806a810302c404680dc80ff0984049809505e501f615f82c305e501ee07b864a80f321a432540778196192a036c8fb0c9501ae06b864a80d302f4325406780da192a009c0130c9501860e2891680bf05d4325405988ba192a02bc0570c950146232864a809f1184325404d82ee192a025c71b0c9500de0e6864a800b00dc034805d000a1d6400640498f92192a023c09509b1010e00481808083107c02085ed0f51010620f84b2807b17cc2de85eb0bfa17a4376834f07d600fa01dc35d0f0100be47c864a8057130c30085dd0c1a134423f84dd069602da014c12f027e143200cc019090d009e104865a804b024c06740238ffe085200ec07909b1006e05482f280230adc1e7400580ba009a000c02d0002029404e80628003006c0008097000a004200dc001012e087c076812101e2030c04d801d001a006c37e401d843e000404b80f1013600740bb86fc803b087c0008097024203c40578067013600f437e4005802a010417e80d5000a1984017827f0cbe020401485e9093100060168001005e010417e827f111e0202000c041001219ac00080c70156199c01280670056008c032804f0e2e09cc00e402b80820024335849b005500960208667001219ac24d8001018e030c012802b87fe1af2012c04105fa0094025804304fe197c00680c100f900960c9804105fa087c0ef81b10366058c0f380bd0c96009403b40238cce00243358041093600b400080c305fa013420184ad0bd217c42e485310056197c0ab817f00460144325402b8092087c1988759053e00340c788cc8047031c061821f0092178c00d800c8003087c0118209043a064c01d802d0412202409b8041004601fc10f8043014a03a407683310666197c335840d005616ec020838b00fe129410f8001071e124c3dc82b1026a11c423781130e0900ee10f86230afe2022015c4a50d99008e10d8815043e008c021804105fa2294015802d0cd60294074807b024600040d9806707fe08fc01d865c8083198c10f80c9041222dc11489210bee082c18a800c807b07fc06c403b812e1f3c256402f809600ec023804d0081009e0358090803b17a42d180268007127402f80bf071e12742a985a30dda1e143428489017602e424884c9098e119c10984b1060205fc0ed85f304e60fa429985bd00b218241ff83a501be142c030801d109a142429f82b5051e00bc01e80030315037e1c7849d0dda1a1425885f30b7a13242a98489098e1e1405d821303b6182409f83aa81af1c6c3e4807983f60252020c0790186010205bc389058e02da069c2cf006903061c780c08107020c3ce40d1807e1822067c0ad0d6103361c480868197070422e81ce816b02d428940c580b61d42043c069010d00e625180388183127c075401d8952007205fc4a902a100ce1988032804f12840134037864a00da05bc3bb0cc902ce1e08664815f053433240ad86d21992054c3170cc902861dc8664813f0ddc332409b8292199204cc3b10cc9025e1968664812b0dd4332409386521992039c45f00e50246034804e80db05e4036403384be00cc0b9817b011f1c54006403780d200da038c31900e1021e18c830a810b0e743a5402984ea10340144083892e0052036c06d0cd1020643a866880830104334407f8eb619a203ec1990cd101e60ad866880ef139433440758d7219a2039c25b0cd101c6397866880d70644334406984fa19a2032c1970cd10176218866880b710a4334405987ee19a202ac3f50cd1013e1fc8668809b0f8c14140478662026a01fc4c5069e134201dc04b063a087c064820901de03b201bc0c5062100d60fa84b50bda121a013c38f060d00262558008804b114c0af401d86060c0405d86168037063c0d54001829a000200cc2cb05a6066a00bc6c90f0d005633580098012005421c8017005a0a3400c801b0eca134c41e401b8012005c00e80d5002a0c8c01681530032006c443827d04e619a43338665027a11ac20087830052172c2b685d90c1a036c42a884f059a114423f4019802e002400a80190872009200cc0270059005e016803b104a005c470801d003219940a88662804f016433640198cb6005e004801504421cf401340158012007406a8037005a011c00b888704e609f400a86410032089c3bd4019827a191432188830f0600a42e5856d0bb2183406d8855109e0b34228874e802b0024023801d01aa00dc0168017110e09f41398019065e00fc113877b0b520a441798383124604f444188f303f21b542b685710ae615d42a980290a8a14c433d86ab0bce175c034803502761adc00a86c5009e112432c816300fd005e01680470012005c0268636802f005c33f404d803a00dc33282070cba132c0fc86d50ada1bb444940478c6e00b40048055106610b400c804704be0f5c2698474808f007402d813d00aa0f8c004828503f21b542b685750b461bb42de80470d420e3c02640478012016c00e81f90daa15b437685750b7a15cc29885a3027a01541f18285082e1f5c331838f04de1a14158804704f1016e01b866480ab00dc31b8665003a07e436a856d0dda)) (q (ReplayFast.packedGroup 6 0x25c002809505f6004c00b4005806a000c3368061046a08ec32e808d0019000e00a8003046e000c002866d0012001c32f4009826e00243c94007806a00dc0038331005e007c0474003800600d404e8407001e004406180190f32034c32f4019806a0cc40104011800a19b2007c005004a19b2002c015006a001411d809c800b003c0fc8011000a197a008c035066200aa007c003006a18dc01382350cba223c01a831d00361ce2004c34b0061000e01680090006004400c800f008d006600180110046007400c85ee8023000c0fd883509aa003e0078010804b030c018401d800600dc00e8032804700a4012802300230044155400180d60002017c02f000100de02780008067012c000403180920002015c767000100a60628000804b0094000402780660002011c073000100864638000803f017c000401b870e000200bc2650001004e3e8800080231164000400f88be0002003c25f0001000e4898002800b125c3d385f10a6217ac2fe84c30076010441c844d007a11b42c58029099e1e4a001c66d001e005430c865b0fe601840008003012e08d4026865d00621b4439b400380020054001823b000a198c04e8637063a033c03d8066800b000400a80030cc60c741c380050cbe109425985e900721d12002c001018a016c00f4001802a001c01a800b0cc2001400086370cce106c24b84af0bd21bb426180170d0a020c3318389063a1ed2002c005000e130c0094005800e005c24b866700161984002841b095e17a42fa85eb0be61bb436087250bfa14cc01086bb007e003c30c865b000602dc041866307120e441d0831d0036091405181e903ee091c00840058042003c30c80070986005c24b86670016198431b865b0006198c18e8005015e12bc35d85e90bea17ac1a7835d014602c42a986ed0d821c9412383a1016e049c0ec824480430114003401b8cc6021c32f4017805a0054003801b0152025c3c680168037006c04684ab000e13342748667089e008420d870f0be214c40fc8487058e02cc04d8034804318dc01080071046199c22780150826009c35d823b06960274006c09b041a0032010c0150042001c25584cd09d2199c2278413092e024c2c685e90dd21bb4015846708d60174011806500a9008e0118016801b027c063805701760032010c0350042001a01ac00f0c31008611d809b0041005e30c86630cb6005c02140278472001a011c4c309be119c03a401f80ea007c3c480908043023404b809d00a5007e2218074803708ec0034013803e0052007c00f0cba08cc010801b099a002c33080c3002500862f7800f8036081c007865a8037010c2f985bd0bd617f42fa86c10bd2154c00a800b0cc219b415d81dd121e0184103865b0fe6006c1a5806901820234011806d055604f4333843b10aa02e422780d08037005433682bb121e01840ee805700161984053809f019204a408f822d006e09aa007c4cd001e083c00680430bd2154c3c386630012002c330800704ce0084042801a8043002c330836f018608dc036400f80161984108820d02c200543f9865d008617a42fa85530dda1b043c38663001e04f412281e71046243c1188077118a004e0248006801f02a414340078cda004c01680070186136400a8497015e12bc2f486ed001e19740568389000e08c401680c30aa612ac02c80510556135c1a481fb0042035405e806f014e1864331800d0f0e009a007c02d000e030c00a8497015e12bc2f885310bd21bb432f86670956018c26c81fb0892003c0378663006a025c04e809b00a703640654035802a186401a82d300a501be054807c801f00b406184d900c601e400780bf102e02643ca4053802a125c0e381f500a600d42bb846d059604b4037400f80f2038a003c015092e02bc25785eb0e4a17d428286c10bd21bb42f9865f0cce00b4255823701ca07ec04a872909b203a403c844905560cf440b80970152026430c8663069204c404080f301fe21540e380db0e3a0834006800f000e0f1c1e7824b0e0a1ef405a40638186135a009c071002600b403f8738802717bc0168667002a02540498497082612bc2f485f50aa61bb4360808b0cba198c05687e1038e0e241c983950026186406d82330f0e1c1432d82ad01d20aac067808900fe018a009c09501261ca404e88430025022e32e80ad0f860332038c02d0142186433380150eaa17cc2de84ab01c2035c00a87550bd61c942fa8505027a125c06f83190f2e0bcc045824701ba02ac03884030786039c2e140e1827a005425580e10cc5035e0fd80e48143028401681590e710286016865d066208cc138402185f20bd401080a1013d00461a384ff0b2a0b242f280d70baa0f9c00840e980b2011a072c07909aa20d4071c05905550386370834b0109037e11b80c281b3008404f40d7892e02e639184b08033197c19e800b0cc20dbc103865b008617c42988015083e07d424b85e90bea154c37686c101ae11b412280b90f32006206bc015083e07d443940538826014a06ac097013a023417a40cf80d20bd2065c09d011a0bea03ec07d102d03260878622818f042c311405780ae188a053c0a70c45030e1c1862281830e0431140bf81fa188a05ec0fb0c4502ee07c86228173128c08340b78986137a058c801002902b60568014815f237c00a406d8016198403d806c80f3) (ReplayFast.packedGroup 1 0x16198400280350006027411b8000800b00d400181dd0139000e01a8003014a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h26 h28 h30 h31 h32 h44 h56 h58 h63 h89 h90 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1220,(R u56 Z2648 56),Z3876⟩,⟨(R u1 Z389 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R u56 Z2881 56) u64 64),Z4056⟩,⟨Z652,(R Z2191 u44 44),Z3333,Z652⟩,⟨Z919,Z2373,Z3651,Z919⟩⟩,⟨⟨(R u65 Z68 65),Z1429,(R u56 Z2665 56),Z3961⟩,⟨Z477,Z1870,(R u63 (R u57 Z3011 57) 63),Z4141⟩,⟨(R u71 Z736 71),Z2256,Z3425,(R u71 Z736 71)⟩,⟨(R Z991 u28 28),Z2439,Z3715,(R Z991 u28 28)⟩⟩,⟨⟨Z179,(R (R Z1603 u96 96) u127 127),Z2722,Z3992⟩,⟨(R Z519 u3 3),(R u101 Z1938 101),(R Z3104 u122 122),(R Z519 u3 3)⟩,⟨Z780,(R u37 Z2291 37),Z3506,Z780⟩,⟨Z1056,Z2487,Z3764,Z1056⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1753,Z2797,(R (R Z4025 u26 26) u90 90)⟩,⟨(R (R Z572 u28 28) u44 44),Z2117,(R (R u63 (R Z3234 u31 31) 63) u64 64),(R (R Z572 u28 28) u44 44)⟩,⟨(R u89 (R u65 Z845 65) 89),Z2345,Z3591,(R u89 (R u65 Z845 65) 89)⟩,⟨(R u71 Z1169 71),(R Z2593 u122 122),Z3830,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 (R u89 Z1276 89) 121),(R u56 Z2653 56),Z3881⟩,⟨(R u65 Z418 65),(R Z1839 u44 44),(R u57 Z2919 57),Z4105⟩,⟨(R Z699 u94 94),Z2205,Z3351,(R Z699 u94 94)⟩,⟨Z935,Z2382,Z3656,Z935⟩⟩,⟨⟨Z87,Z1447,Z2676,Z3968⟩,⟨(R Z487 u90 90),(R u101 Z1892 101),(R u57 Z3015 57),Z4151⟩,⟨Z758,Z2260,Z3434,Z758⟩,⟨Z1004,(R Z2459 u64 64),Z3724,Z1004⟩⟩,⟨⟨Z184,Z1723,Z2753,Z3997⟩,⟨Z529,Z2022,(R u63 (R u57 Z3117 57) 63),Z529⟩,⟨Z797,(R (R Z2325 u105 105) u125 125),Z3514,Z797⟩,⟨(R u30 Z1094 30),Z2548,Z3784,(R u30 Z1094 30)⟩⟩,⟨⟨Z334,(R Z1759 u97 97),(R u63 (R u56 Z2808 56) 63),(R (R Z4029 u26 26) u90 90)⟩,⟨Z593,(R (R Z2138 u44 44) u58 58),(R (R (R Z3312 u96 96) u120 120) u127 127),Z593⟩,⟨Z871,Z2356,Z3604,Z871⟩,⟨(R u32 Z1187 32),Z2613,Z3858,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1341,Z2657,Z3885⟩,⟨Z447,Z1847,(R u57 Z2924 57),Z4109⟩,⟨(R Z704 u94 94),(R (R Z2220 u105 105) u123 123),Z3386,(R Z704 u94 94)⟩,⟨Z947,(R u63 Z2392 63),Z3665,Z947⟩⟩,⟨⟨Z156,(R u32 (R u30 Z1502 30) 32),Z2683,Z3975⟩,⟨Z497,(R u37 Z1907 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z497⟩,⟨(R u32 Z770 32),Z2264,Z3460,(R u32 Z770 32)⟩,⟨Z1020,Z2467,Z3754,Z1020⟩⟩,⟨⟨Z258,Z1728,(R u56 Z2765 56),Z4008⟩,⟨(R Z541 u67 67),Z2029,(R (R Z3179 u58 58) u64 64),(R Z541 u67 67)⟩,⟨(R Z809 u96 96),Z2333,Z3524,(R Z809 u96 96)⟩,⟨(R Z1127 u94 94),(R Z2563 u58 58),Z3792,(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1763 u97 97),(R u63 Z2824 63),Z4038⟩,⟨Z598,(R (R Z2143 u44 44) u58 58),Z3319,Z598⟩,⟨Z891,Z2362,Z3616,Z891⟩,⟨(R u56 Z1195 56),Z2630,Z3862,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1375,Z2661,(R (R Z3942 u26 26) u90 90)⟩,⟨(R Z461 u26 26),Z1866,(R u57 Z3001 57),Z4134⟩,⟨(R u7 Z716 7),Z2251,Z3397,(R u7 Z716 7)⟩,⟨Z958,Z2409,Z3690,Z958⟩⟩,⟨⟨Z160,(R u32 (R u30 Z1515 30) 32),Z2693,Z3982⟩,⟨Z509,(R u101 Z1932 101),(R (R Z3099 u122 122) u123 123),Z509⟩,⟨(R u32 Z775 32),Z2269,Z3496,(R u32 Z775 32)⟩,⟨(R Z1044 u5 5),Z2480,Z3759,(R Z1044 u5 5)⟩⟩,⟨⟨Z293,Z1749,Z2784,Z4012⟩,⟨Z551,(R (R Z2061 u103 103) u120 120),(R (R (R Z3209 u94 94) u122 122) u125 125),Z551⟩,⟨(R u1 Z821 1),Z2341,Z3577,(R u1 Z821 1)⟩,⟨(R u7 Z1139 7),(R (R Z2589 u113 113) u122 122),Z3826,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u56 Z2866 56),Z4044⟩,⟨Z631,(R (R Z2168 u105 105) u122 122),Z3324,Z631⟩,⟨Z903,Z2369,Z3620,Z903⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2644 u113 113) u123 123),Z3868,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1232 u96 96) u120 120),Z2649,Z3877⟩,⟨(R u1 Z398 1),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R u56 Z2883 56) u64 64),Z4057⟩,⟨(R u30 Z662 30),(R Z2193 u44 44),Z3335,(R u30 Z662 30)⟩,⟨Z922,Z2374,Z3652,Z922⟩⟩,⟨⟨(R u65 Z69 65),Z1430,(R u56 Z2666 56),(R (R Z3962 u26 26) u90 90)⟩,⟨Z479,(R u37 Z1875 37),(R u63 (R u57 Z3012 57) 63),Z4142⟩,⟨(R u71 Z739 71),Z2257,Z3427,(R u71 Z739 71)⟩,⟨(R Z992 u28 28),Z2444,Z3716,(R Z992 u28 28)⟩⟩,⟨⟨Z181,(R u32 (R u30 Z1620 30) 32),(R u101 Z2729 101),Z3993⟩,⟨Z522,(R u101 Z1939 101),(R u63 (R u57 Z3106 57) 63),Z522⟩,⟨Z785,(R u101 Z2304 101),Z3509,Z785⟩,⟨Z1058,(R u57 Z2490 57),Z3776,Z1058⟩⟩,⟨⟨(R u71 Z320 71),Z1754,Z2798,(R (R Z4026 u26 26) u90 90)⟩,⟨Z579,Z2124,(R (R u63 (R Z3235 u31 31) 63) u64 64),Z579⟩,⟨Z864,Z2346,Z3595,Z864⟩,⟨(R u71 Z1174 71),Z2594,Z3833,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 (R u89 Z1277 89) 121),(R u56 Z2654 56),Z3882⟩,⟨Z440,(R Z1842 u44 44),(R u57 Z2920 57),Z4106⟩,⟨(R Z701 u94 94),(R (R Z2217 u105 105) u123 123),Z3382,(R Z701 u94 94)⟩,⟨(R Z940 u3 3),Z2383,Z3658,(R Z940 u3 3)⟩⟩,⟨⟨Z141,(R (R Z1473 u25 25) u31 31),Z2677,Z3971⟩,⟨Z493,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3052,Z4153⟩,⟨(R u32 Z761 32),Z2261,Z3439,(R u32 Z761 32)⟩,⟨Z1017,(R (R Z2460 u44 44) u64 64),Z3742,Z1017⟩⟩,⟨⟨Z187,Z1724,(R u56 Z2754 56),(R (R Z3999 u26 26) u90 90)⟩,⟨Z535,(R u56 Z2023 56),(R u63 (R u57 Z3118 57) 63),Z535⟩,⟨Z799,Z2329,Z3515,Z799⟩,⟨Z1112,Z2557,Z3787,Z1112⟩⟩,⟨⟨(R u7 Z339 7),(R Z1760 u97 97),(R u63 (R u56 Z2811 56) 63),(R (R Z4031 u26 26) u90 90)⟩,⟨Z595,(R (R Z2140 u44 44) u58 58),(R (R (R Z3314 u96 96) u120 120) u127 127),Z595⟩,⟨Z877,Z2358,Z3613,Z877⟩,⟨(R u56 Z1189 56),Z2615,Z3859,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1363 u25 25) u28 28) u31 31),(R u56 Z2658 56),Z3886⟩,⟨Z453,Z1853,(R u57 Z2926 57),Z4111⟩,⟨Z705,(R Z2221 u123 123),Z3388,Z705⟩,⟨Z948,(R u63 Z2394 63),Z3666,Z948⟩⟩,⟨⟨Z157,(R u32 (R u30 Z1503 30) 32),Z2687,Z3977⟩,⟨Z499,(R u37 Z1908 37),(R (R (R Z3076 u28 28) u44 44) u58 58),Z499⟩,⟨(R u32 Z772 32),Z2265,Z3465,(R u32 Z772 32)⟩,⟨Z1021,Z2471,Z3756,Z1021⟩⟩,⟨⟨Z284,Z1729,(R u56 Z2766 56),Z4009⟩,⟨(R Z545 u67 67),(R u56 Z2030 56),Z3198,(R Z545 u67 67)⟩,⟨Z811,Z2335,Z3572,Z811⟩,⟨(R Z1128 u94 94),(R Z2565 u58 58),Z3803,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),Z1765,(R (R (R Z2856 u103 103) u120 120) u127 127),Z4041⟩,⟨Z599,(R (R Z2164 u105 105) u122 122),Z3321,Z599⟩,⟨Z894,Z2365,Z3617,Z894⟩,⟨(R u32 Z1196 32),(R (R Z2641 u113 113) u123 123),Z3863,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u89 Z1378 89),Z2662,Z3944⟩,⟨Z467,Z1867,(R u57 Z3002 57),Z4135⟩,⟨(R u7 Z723 7),Z2252,Z3413,(R u7 Z723 7)⟩,⟨(R Z964 u67 67),(R (R Z2432 u103 103) u127 127),Z3707,(R Z964 u67 67)⟩⟩,⟨⟨Z161,(R u32 (R u30 Z1516 30) 32),Z2700,Z3987⟩,⟨Z512,(R u101 Z1934 101),(R (R Z3100 u122 122) u123 123),Z512⟩,⟨Z776,Z2270,Z3500,Z776⟩,⟨(R Z1046 u5 5),Z2482,Z3760,(R Z1046 u5 5)⟩⟩,⟨⟨(R Z295 u69 69),Z1750,Z2786,(R (R Z4017 u26 26) u90 90)⟩,⟨Z557,(R u57 Z2067 57),(R u63 Z3225 63),Z557⟩,⟨(R u1 Z823 1),Z2342,Z3578,(R u1 Z823 1)⟩,⟨(R u7 Z1148 7),(R Z2590 u113 113),Z3827,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2869 56),Z4045⟩,⟨Z632,(R Z2169 u122 122),Z3325,Z632⟩,⟨Z906,Z2370,Z3632,Z906⟩,⟨(R u56 Z1201 56),(R Z2645 u123 123),Z3873,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1233 u96 96) u120 120),Z2650,Z3879⟩,⟨(R u1 Z405 1),Z1818,(R (R u56 Z2884 56) u64 64),Z4058⟩,⟨(R u30 Z664 30),(R Z2194 u44 44),Z3339,(R u30 Z664 30)⟩,⟨Z924,Z2375,Z3653,Z924⟩⟩,⟨⟨(R u65 Z70 65),Z1440,Z2667,Z3963⟩,⟨Z481,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3013 57),Z4144⟩,⟨(R u71 Z746 71),Z2258,Z3430,(R u71 Z746 71)⟩,⟨(R Z995 u28 28),(R (R Z2456 u44 44) u64 64),Z3719,(R Z995 u28 28)⟩⟩,⟨⟨Z182,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u101 Z2742 101),Z3994⟩,⟨Z523,(R u101 Z1940 101),(R u57 Z3111 57),Z523⟩,⟨Z788,(R u101 Z2311 101),Z3510,Z788⟩,⟨Z1076,(R u57 Z2493 57),Z3778,Z1076⟩⟩,⟨⟨(R u71 Z321 71),Z1755,Z2799,(R (R Z4027 u26 26) u90 90)⟩,⟨Z580,Z2126,(R (R u63 (R Z3236 u31 31) 63) u64 64),Z580⟩,⟨Z865,Z2347,Z3599,Z865⟩,⟨(R u71 Z1175 71),Z2600,Z3835,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 (R u89 Z1279 89) 121),Z2655,Z3883⟩,⟨Z441,(R Z1843 u44 44),(R u57 Z2921 57),Z4107⟩,⟨(R Z702 u94 94),(R Z2218 u105 105),Z3384,(R Z702 u94 94)⟩,⟨(R Z943 u3 3),(R u63 Z2385 63),Z3661,(R Z943 u3 3)⟩⟩,⟨⟨Z153,(R u89 Z1490 89),Z2681,Z3972⟩,⟨Z494,Z1905,(R (R (R Z3073 u44 44) u58 58) u64 64),Z4155⟩,⟨(R u32 Z764 32),Z2262,Z3443,(R u32 Z764 32)⟩,⟨Z1018,(R (R Z2461 u44 44) u64 64),Z3746,Z1018⟩⟩,⟨⟨(R Z188 u67 67),Z1726,(R u56 Z2755 56),Z4001⟩,⟨Z538,(R u56 Z2025 56),Z3158,Z538⟩,⟨Z802,Z2330,Z3519,Z802⟩,⟨(R Z1123 u94 94),Z2560,Z3789,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1761 u97 97),(R u63 (R u56 Z2815 56) 63),(R (R Z4032 u26 26) u90 90)⟩,⟨Z596,(R (R Z2141 u44 44) u58 58),(R (R (R Z3315 u96 96) u120 120) u127 127),Z596⟩,⟨Z880,Z2359,Z3614,Z880⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2616,Z3860,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1364 u25 25) u28 28) u31 31),(R u56 Z2659 56),Z3940⟩,⟨Z455,Z1854,(R (R u57 (R Z2929 u25 25) 57) u58 58),Z4132⟩,⟨(R u7 Z710 7),(R (R Z2222 u105 105) u123 123),Z3390,(R u7 Z710 7)⟩,⟨Z950,(R u63 Z2401 63),Z3670,Z950⟩⟩,⟨⟨Z158,(R u32 (R u30 Z1504 30) 32),Z2688,Z3980⟩,⟨Z500,(R u37 Z1910 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z500⟩,⟨Z773,Z2266,Z3469,Z773⟩,⟨Z1022,Z2473,Z3757,Z1022⟩⟩,⟨⟨Z287,Z1732,(R u56 Z2767 56),Z4010⟩,⟨Z546,(R u56 Z2031 56),(R (R (R Z3206 u94 94) u122 122) u125 125),Z546⟩,⟨(R u1 Z814 1),Z2336,Z3574,(R u1 Z814 1)⟩,⟨Z1129,(R Z2567 u58 58),Z3811,Z1129⟩⟩,⟨⟨Z360,Z1773,(R u56 Z2862 56),Z4042⟩,⟨Z618,(R (R Z2166 u105 105) u122 122),Z3322,Z618⟩,⟨Z897,Z2367,Z3618,Z897⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2642 u113 113) u123 123),Z3864,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1392 u123 123),Z2663,Z3951⟩,⟨Z470,Z1868,(R u57 Z3003 57),Z4137⟩,⟨(R Z728 u31 31),Z2253,Z3417,(R Z728 u31 31)⟩,⟨(R Z969 u67 67),Z2435,Z3708,(R Z969 u67 67)⟩⟩,⟨⟨(R Z162 u3 3),(R u30 (R Z1525 u26 26) 30),(R u37 Z2703 37),Z3990⟩,⟨(R Z514 u3 3),(R u101 Z1936 101),(R (R Z3101 u122 122) u123 123),(R Z514 u3 3)⟩,⟨(R u32 Z777 32),Z2276,Z3501,(R u32 Z777 32)⟩,⟨Z1051,Z2483,Z3762,Z1051⟩⟩,⟨⟨(R Z296 u69 69),Z1751,Z2788,(R (R Z4018 u26 26) u90 90)⟩,⟨(R (R Z569 u28 28) u44 44),(R u57 Z2070 57),(R (R u63 Z3232 63) u64 64),(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z827 1),Z2343,Z3579,(R u1 Z827 1)⟩,⟨(R u71 Z1163 71),(R (R Z2591 u113 113) u122 122),Z3828,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1799,(R u56 Z2878 56),Z4047⟩,⟨Z635,Z2170,Z3327,Z635⟩,⟨Z909,Z2371,Z3644,Z909⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2646 u113 113) u123 123),Z3874,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 (R u89 Z1274 89) 121),(R u56 Z2652 56),Z3880⟩,⟨(R u65 Z415 65),Z1819,(R (R u56 Z2885 56) u64 64),Z4060⟩,⟨(R u30 Z668 30),(R Z2195 u44 44),Z3341,(R u30 Z668 30)⟩,⟨Z926,Z2376,Z3654,Z926⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1441 u90 90) u96 96),Z2675,Z3964⟩,⟨Z484,(R u101 Z1891 101),(R u57 Z3014 57),Z4148⟩,⟨(R u71 Z749 71),Z2259,Z3432,(R u71 Z749 71)⟩,⟨(R Z996 u28 28),(R (R Z2458 u44 44) u64 64),Z3722,(R Z996 u28 28)⟩⟩,⟨⟨Z183,Z1712,(R (R Z2748 u113 113) u125 125),Z3996⟩,⟨Z525,Z2011,(R u63 (R u57 Z3116 57) 63),Z525⟩,⟨Z795,(R u101 Z2317 101),Z3512,Z795⟩,⟨(R u30 Z1087 30),(R u57 Z2497 57),Z3782,(R u30 Z1087 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1758,Z2806,(R (R Z4028 u26 26) u90 90)⟩,⟨Z591,Z2135,Z3302,Z591⟩,⟨Z868,Z2353,Z3602,Z868⟩,⟨Z1182,Z2606,Z3854,Z1182⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u89 Z1280 89) 121),Z2656,Z3884⟩,⟨Z444,(R Z1844 u44 44),(R u57 Z2923 57),Z4108⟩,⟨(R Z703 u94 94),(R (R Z2219 u105 105) u123 123),Z3385,(R Z703 u94 94)⟩,⟨Z945,(R u63 Z2388 63),Z3663,Z945⟩⟩,⟨⟨Z155,(R (R Z1497 u94 94) u125 125),Z2682,Z3973⟩,⟨Z496,(R u37 Z1906 37),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4159⟩,⟨(R u32 Z768 32),Z2263,Z3445,(R u32 Z768 32)⟩,⟨Z1019,Z2464,Z3752,Z1019⟩⟩,⟨⟨Z247,Z1727,(R u56 Z2764 56),Z4005⟩,⟨(R Z540 u67 67),(R u56 Z2028 56),(R u30 Z3178 30),(R Z540 u67 67)⟩,⟨(R Z808 u96 96),Z2332,Z3522,(R Z808 u96 96)⟩,⟨(R Z1124 u94 94),(R Z2562 u58 58),Z3791,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1762 u97 97),(R u63 Z2817 63),Z4034⟩,⟨Z597,(R Z2142 u58 58),Z3318,Z597⟩,⟨(R Z885 u26 26),Z2361,Z3615,(R Z885 u26 26)⟩,⟨(R u32 Z1193 32),Z2618,Z3861,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1365 u25 25) u28 28),(R u56 Z2660 56),Z3941⟩,⟨Z458,Z1865,(R u63 (R u57 Z3000 57) 63),Z4133⟩,⟨(R u7 Z714 7),Z2250,Z3395,(R u7 Z714 7)⟩,⟨Z952,(R Z2404 u39 39),Z3689,Z952⟩⟩,⟨⟨Z159,(R u32 (R u30 Z1514 30) 32),Z2689,(R (R Z3981 u26 26) u90 90)⟩,⟨Z503,(R u37 Z1913 37),Z3095,Z503⟩,⟨(R u32 Z774 32),Z2268,Z3495,(R u32 Z774 32)⟩,⟨Z1023,Z2475,Z3758,Z1023⟩⟩,⟨⟨Z290,(R Z1735 u33 33),Z2778,Z4011⟩,⟨Z547,(R Z2033 u39 39),(R (R (R Z3207 u94 94) u122 122) u125 125),Z547⟩,⟨(R u1 Z817 1),Z2340,Z3575,(R u1 Z817 1)⟩,⟨(R u7 Z1135 7),(R (R Z2588 u113 113) u122 122),Z3823,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2863 56),Z4043⟩,⟨(R Z621 u5 5),(R (R Z2167 u105 105) u122 122),Z3323,(R Z621 u5 5)⟩,⟨Z902,Z2368,Z3619,Z902⟩,⟨(R u32 Z1199 32),(R Z2643 u113 113),Z3866,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1428,(R u56 Z2664 56),Z3960⟩,⟨Z473,Z1869,(R u63 (R u57 Z3010 57) 63),Z4140⟩,⟨(R u71 Z733 71),Z2255,Z3424,(R u71 Z733 71)⟩,⟨Z970,Z2437,Z3710,Z970⟩⟩,⟨⟨(R Z164 u3 3),Z1590,(R u37 Z2712 37),Z3991⟩,⟨(R Z515 u3 3),(R u101 Z1937 101),(R (R Z3102 u122 122) u123 123),(R Z515 u3 3)⟩,⟨(R u32 Z778 32),(R u37 Z2278 37),Z3505,(R u32 Z778 32)⟩,⟨Z1053,Z2485,Z3763,Z1053⟩⟩,⟨⟨(R u7 Z314 7),Z1752,Z2796,(R (R Z4022 u26 26) u90 90)⟩,⟨(R (R Z571 u28 28) u44 44),(R u57 Z2074 57),(R (R u63 (R Z3233 u31 31) 63) u64 64),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z840 65),Z2344,Z3589,(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),(R (R Z2592 u113 113) u122 122),Z3829,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R u56 Z2880 56) u64 64),Z4053⟩,⟨Z644,Z2188,Z3328,Z644⟩,⟨Z917,Z2372,Z3645,Z917⟩,⟨Z1209,Z2647,Z3875,Z1209⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
