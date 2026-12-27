import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 16644751446) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 16040468655) (lf 136904298930377) (lf 3211591)) (node (lf 46732801122323) (lf 105015911276715) (lf 15504023779) (lf 3219847)) (node (lf 990879889489084564) (lf 811075) (lf 138554371768524) (lf 11274936360)) (node (lf 11611218085) (lf 53331750363153) (lf 3293443) (lf 117660227125306))) (node (node (node (lf 22541666230281) (lf 138553901154406) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 53332555816989) (lf 3473749)) (node (lf 30238247673875) (lf 8389091373) (lf 61029808136231) (lf 15301640199)) (node (lf 1318945) (lf 56630687899719) (lf 13577312605488510795824) (lf 109962706092076)) (node (lf 56628540203047) (lf 119861130461395) (lf 3326223) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 3557187619) (lf 123709890928845) (lf 3440993)) (node (lf 13745439023113) (lf 34638576148527) (lf 1044962122311188646) (lf 123155503644696)) (node (lf 123705863954589) (lf 128107668906183) (lf 1859763) (lf 109963242962996)) (node (lf 1333091880732508168) (lf 1761367) (lf 3227943) (lf 123158724870216))) (node (node (lf 2214731785) (lf 99517749035156) (lf 1843297) (lf 3195245)) (node (lf 972865490711134344) (lf 140200551866527) (lf 1941613) (lf 13892812828)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 8389615725) (lf 13893025846)) (node (lf 97318390292621) (lf 123709622509781) (lf 3408183) (lf 16912449615)))) (node (node (node (node (lf 1220749) (lf 126458870415456) (lf 1220749) (lf 1220749)) (lf 12819226791) (lf 8265118743802991411352) (lf 3408201)) (node (lf 46732801187861) (lf 104466155454634) (lf 1603340847750594628) (lf 3441021)) (node (lf 1302559) (lf 55531042054213) (lf 1957999) (lf 123156577386536)) (node (lf 15369314469) (lf 114912724066449) (lf 3482023) (lf 12483166266))) (node (node (node (lf 9740061028098951421958) (lf 2080880) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 97318524526761) (lf 68725987057749) (lf 3408215)) (node (lf 47832447000599) (lf 8389140533) (lf 13208400238163494748198) (lf 2080775)) (node (lf 53330676293663) (lf 127008023060679) (lf 1007735) (lf 117659287601196)) (node (lf 127005338443943) (lf 1531274456545771588) (lf 3211543) (lf 17047224384))) (node (node (lf 253969) (lf 3691405331) (lf 123709890863261) (lf 3539297)) (node (lf 1261025489527685140) (lf 106115691405487) (lf 128108608659657) (lf 16644243480)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 7986798647) (lf 117659824472116)) (node (lf 792726454291169416) (lf 65426780905495) (lf 3408169) (lf 16644636744))) (node (node (lf 11879456909) (lf 65425170161703) (lf 1585320401457348640) (lf 3441009)) (node (lf 102815008792731) (lf 1581121) (lf 68727060930661) (lf 125354795368476)) (node (lf 1351717) (lf 663631) (lf 2072796) (lf 125356540198966)) (node (lf 792728653582860428) (lf 123709622509769) (lf 3277119) (lf 117661971955796)))) (node (node (node (node (lf 1613973) (lf 17047486560) (lf 1613973) (lf 1613973)) (lf 26941189365801) (lf 6376104027) (lf 3539273)) (node (lf 117108525703317) (lf 4362559541) (lf 130307766132963) (lf 3383707)) (node (lf 6375858207) (lf 13758963909) (lf 140203773452463) (lf 16644374568)) (node (lf 15369412773) (lf 5839167571) (lf 3211529) (lf 12885450816))) (node (node (lf 11342585993) (lf 97318390276241) (lf 68725718556749) (lf 3539287)) (node (lf 84023517546408279781031942) (lf 3557138461) (lf 131407277777095) (lf 98966247473176)) (node (lf 53330676293661) (lf 1646665) (lf 1007715) (lf 11543642156)) (node (lf 126455515512999) (lf 1531274456545656852) (lf 3424537) (lf 15301640259))) (node (node (lf 647215) (lf 1482805) (lf 139103053717661) (lf 3457381)) (node (lf 88520954929301) (lf 106115691372703) (lf 128108608430249) (lf 94568469331996)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 2040024) (lf 12080513076)) (node (lf 1044931881915957384) (lf 12618104422856248573974) (lf 3522857) (lf 14228774996))) (node (node (lf 14027202705) (lf 11437512780695877238806) (lf 123709823844512) (lf 3539313)) (node (lf 1286173) (lf 12953567408) (lf 68727060930605) (lf 138548935098396)) (node (lf 55528894275619) (lf 1712335) (lf 17114710206) (lf 138550679928886)) (node (lf 3288719399) (lf 119311441666201) (lf 3440961) (lf 14227996756)))) (node (node (node (node (lf 188423) (lf 138553766936676) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 120960977617050) (lf 3178833)) (node (lf 14295474325) (lf 3959857197) (lf 1044961022799544484) (lf 12482723847)) (node (lf 12819112095) (lf 14295867589) (lf 62129856946225) (lf 100067101294636)) (node (lf 30239724216359) (lf 5839151123) (lf 3211535) (lf 116561118134336))) (node (node (lf 110512261177481) (lf 864788446912512144) (lf 123709890977949) (lf 3318163)) (node (lf 117658348617879) (lf 1564735) (lf 127008828350631) (lf 109961363914776)) (node (lf 53330676293649) (lf 12101424440460528091144) (lf 811059) (lf 100067638165556)) (node (lf 26940786647049) (lf 990910679573217428) (lf 3440927) (lf 2080835))) (node (node (lf 1433759) (lf 99517816152213) (lf 53332690001951) (lf 3408231)) (node (lf 119307817394325) (lf 105015911309487) (lf 1117020816129425608) (lf 105563585773596)) (node (lf 123708011454617) (lf 7315497029) (lf 8389615723) (lf 102266795671606)) (node (lf 12483674283) (lf 118761685926038) (lf 3473717) (lf 917583))) (node (node (lf 1220629) (lf 100617260679318) (lf 7181475939) (lf 3539315)) (node (lf 88521223397517) (lf 12953452704) (lf 139104127590605) (lf 100066832859176)) (node (lf 55528894341157) (lf 53331750395977) (lf 3162371) (lf 109963645616186)) (node (lf 7449468967) (lf 123709622493337) (lf 3547567) (lf 123159664394326))))) (node (node (node (node (node (lf 1220745) (lf 138552827412566) (lf 1220745) (lf 1220745)) (lf 11745452199) (lf 123709622395033) (lf 3227975)) (node (lf 29139004497941) (lf 105015911276699) (lf 15436906723) (lf 3375485)) (node (lf 990879889489084556) (lf 1613893) (lf 138554371768492) (lf 13892911144)) (node (lf 125905692598437) (lf 62127843385361) (lf 3326211) (lf 123157785346106))) (node (node (node (lf 40133852274697) (lf 17047535718) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 68725718605909) (lf 3490133)) (node (lf 47830433718291) (lf 8389091357) (lf 65427854647335) (lf 917511)) (node (lf 53328528793629) (lf 98530627489893313900199942) (lf 13577312605488510795824) (lf 11543371820)) (node (lf 88858040197222780681601030) (lf 1744981) (lf 3358995) (lf 12885819456))) (node (node (lf 112711552868493) (lf 3557187603) (lf 139103322218709) (lf 3473761)) (node (lf 18143619768329) (lf 34638576148511) (lf 1071984270166769830) (lf 125354526933016)) (node (lf 106113677910169) (lf 7969930299079227113608) (lf 1728691) (lf 12080242740)) (node (lf 1333091880732491784) (lf 65427317907527) (lf 3309863) (lf 125357748158536))) (node (node (lf 3288473609) (lf 12148048020) (lf 53332690051153) (lf 3285391)) (node (lf 972865490711117960) (lf 140200551833775) (lf 62129722712165) (lf 116558702215196)) (node (lf 8265006124671490523280) (lf 15906611405) (lf 1711436586065690716) (lf 116560447045686)) (node (lf 130304007577771) (lf 119311441764553) (lf 3473719) (lf 16913129596)))) (node (node (node (node (lf 1351821) (lf 15033303136) (lf 1351821) (lf 1351821)) (lf 16040452263) (lf 9150593986187843141784) (lf 3424585)) (node (lf 10182981059645553156114) (lf 104466155454618) (lf 1603340847750594596) (lf 3473789)) (node (lf 4228128799) (lf 55531042086981) (lf 62129856929895) (lf 125355600674856)) (node (lf 12148121765) (lf 123709085556881) (lf 3514795) (lf 16644522042))) (node (node (node (lf 9740205143287027277830) (lf 16913465468) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 106114751783085) (lf 53332555767837) (lf 3424599)) (node (lf 47832446984211) (lf 4362444829) (lf 13208400242012120989734) (lf 85772107743256)) (node (lf 18143888220177) (lf 117661570236615) (lf 974947) (lf 123156845821996)) (node (lf 127005875314855) (lf 1531274456545771540) (lf 3277079) (lf 14227767363))) (node (node (lf 647185) (lf 12282405043) (lf 139103322218653) (lf 3375461)) (node (lf 1261021641035644936) (lf 106115691405471) (lf 128108608659625) (lf 138548666662936)) (node (lf 106113677893785) (lf 647245) (lf 7986667575) (lf 123157382692916)) (node (lf 1044931881915957412) (lf 12618104422856248672326) (lf 3424553) (lf 138551887888456))) (node (node (lf 10805715081) (lf 11437260579116744491030) (lf 1585320401457250336) (lf 3457393)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 62129722662989) (lf 126454307012636)) (node (lf 24741763391523) (lf 647239) (lf 16980476124) (lf 126456051843126)) (node (lf 1062946280693907620) (lf 136904298930391) (lf 3350935) (lf 123159530176596)))) (node (node (node (node (lf 1613989) (lf 126459138850916) (lf 1613989) (lf 1613989)) (lf 62125695688749) (lf 14832853203) (lf 3195211)) (node (lf 12147957909) (lf 4362559533) (lf 130307766132901) (lf 10469212167)) (node (lf 86441664369572614550798358) (lf 125908377215173) (lf 131407076245678) (lf 138549740404776)) (node (lf 1368103) (lf 6107603027) (lf 3227913) (lf 109964048269376))) (node (node (lf 13490069641) (lf 106114751766673) (lf 68725718556701) (lf 3211615)) (node (lf 100615985504407) (lf 8389042221) (lf 131407277777063) (lf 100065759117336)) (node (lf 35736342700049) (lf 44535120453701) (lf 1007699) (lf 16644407340)) (node (lf 126456052433063) (lf 119311307530437) (lf 3473689) (lf 917571))) (node (node (lf 9961593105864873607174) (lf 3557187621) (lf 139103053652125) (lf 3506533)) (node (lf 88520954929289) (lf 140200686117047) (lf 136904835899593) (lf 98966515908636)) (node (lf 123708011454621) (lf 1794253) (lf 16712007896) (lf 16644472884)) (node (lf 1044931881915941000) (lf 119311441748119) (lf 3178801) (lf 14362001487))) (node (node (lf 7674638256168252833928) (lf 11437512784544503480342) (lf 123709823778976) (lf 3359091)) (node (lf 2214830101) (lf 12953567392) (lf 68726792429645) (lf 17046929436)) (node (lf 29140078370853) (lf 1695943) (lf 2089150) (lf 17047142454)) (node (lf 4228259887) (lf 136903762043033) (lf 3473729) (lf 16644735060)))) (node (node (node (node (lf 319495) (lf 17047519332) (lf 319495) (lf 319495)) (lf 35737416605737) (lf 1810525) (lf 3375445)) (node (lf 117110136348821) (lf 3959857181) (lf 1062975421309026468) (lf 12885426183)) (node (lf 10671579287) (lf 15369609413) (lf 62129856716849) (lf 102266124582956)) (node (lf 56628003282983) (lf 14430150867) (lf 3244303) (lf 117660629778496))) (node (node (lf 110512261243017) (lf 1466419) (lf 139103053766869) (lf 3342687)) (node (lf 117659959230615) (lf 35738356244535) (lf 131407143297191) (lf 10201194520)) (node (lf 87046201075363972919820304) (lf 1477220814650114056) (lf 679987) (lf 102266661453876)) (node (lf 10920688686960707141640) (lf 972894631594852500) (lf 3178785) (lf 13422420040))) (node (node (lf 1695903) (lf 12148162724) (lf 52232909938719) (lf 3457383)) (node (lf 720660063086346376) (lf 105015911309471) (lf 1049465172316979368) (lf 10469531676)) (node (lf 123708011454609) (lf 14832771277) (lf 8389615707) (lf 105565330604086)) (node (lf 1417261) (lf 972895731106496662) (lf 3506485) (lf 1695856))) (node (node (lf 15944596496403) (lf 104465886920854) (lf 6778806307) (lf 3252619)) (node (lf 121506840682651) (lf 565315) (lf 139104127590573) (lf 102265856147496)) (node (lf 10773132750418941878306) (lf 62127843418185) (lf 3195139) (lf 12482895930)) (node (lf 7449600047) (lf 136903762026697) (lf 3178821) (lf 125358687682646))))) (node (node (node (node (node (lf 1351817) (lf 17047404630) (lf 1351817) (lf 1351817)) (lf 12819226795) (lf 136904298930329) (lf 3342663)) (node (lf 46731190542357) (lf 105015911211163) (lf 1876069) (lf 3391869)) (node (lf 990878240020267148) (lf 46734412161093) (lf 130307430383788) (lf 116559507521576)) (node (lf 12148088997) (lf 62128917192721) (lf 3350935) (lf 125356808634426))) (node (node (node (lf 40134926016521) (lf 2031728) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 51133398294557) (lf 3539285)) (node (lf 30238650343447) (lf 4362510381) (lf 13208400242012121219142) (lf 2031623)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 1657386792661942320) (lf 13892943916)) (node (lf 88859811084653856798556166) (lf 46734814781461) (lf 3522835) (lf 16644571200))) (node (node (lf 11611119757) (lf 3959873587) (lf 123709890928797) (lf 3490145)) (node (lf 18143619751945) (lf 11732417495893935505438) (lf 1071983720075411622) (lf 126454038577176)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 15168323762) (lf 13893009460)) (node (lf 92919941079177) (lf 52232641372183) (lf 3326247) (lf 126457259802696))) (node (node (lf 5435957257) (lf 1499191) (lf 53332690051105) (lf 3375473)) (node (lf 32437673631771) (lf 140200551833759) (lf 68727060930667) (lf 117658213859356)) (node (lf 2617548835) (lf 14832738445) (lf 16980476124) (lf 117659958689846)) (node (lf 130303739125925) (lf 136903762043093) (lf 3506487) (lf 2080847)))) (node (node (node (node (lf 1613965) (lf 16644833376) (lf 1613965) (lf 1613965)) (lf 16040583343) (lf 9150593986187708924056) (lf 3457353)) (node (lf 10537345173) (lf 104466155389082) (lf 1603336999258325028) (lf 3506557)) (node (lf 4228112407) (lf 11953940561512800755778) (lf 62129856929839) (lf 126455112319016)) (node (lf 125906229502117) (lf 1008921229322191048) (lf 3547567) (lf 138550948364346))) (node (node (node (lf 9740205152083120300038) (lf 2081016) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106114751783081) (lf 68725987057741) (lf 3473751)) (node (lf 47832447049751) (lf 8389140525) (lf 131407277777123) (lf 92369177608216)) (node (lf 35736342732825) (lf 126457663258823) (lf 974931) (lf 125355869110316)) (node (lf 127005875364007) (lf 1531270608053633044) (lf 3375385) (lf 14362001475))) (node (node (lf 385055) (lf 12550840499) (lf 139103053717709) (lf 3391845)) (node (lf 1261025489527685128) (lf 140200686117051) (lf 136904835915977) (lf 17046896664)) (node (lf 123705863938201) (lf 745551) (lf 16712007896) (lf 125356405981236)) (node (lf 8560081976655523119240) (lf 12618104422856248672278) (lf 3457321) (lf 17047289928))) (node (node (lf 11879587985) (lf 11437512784544503578662) (lf 1585320401323032608) (lf 3482023)) (node (lf 119857371906203) (lf 106115691323553) (lf 62129722662957) (lf 10469900316)) (node (lf 29139809902627) (lf 778319) (lf 16980476124) (lf 12214730806)) (node (lf 1062946280693907596) (lf 123709622509721) (lf 3375425) (lf 125358553464916)))) (node (node (node (node (lf 882795696851353736) (lf 15301738596) (lf 882795696851353736) (lf 882795696851353736)) (lf 35737416622121) (lf 14832853147) (lf 3244363)) (node (lf 117110136316053) (lf 4362559517) (lf 1062977070778040516) (lf 11543085063)) (node (lf 10805829787) (lf 14295834821) (lf 139654017433774) (lf 17047027752)) (node (lf 30239321546787) (lf 5704933395) (lf 3326217) (lf 12885549120))) (node (node (lf 13490266249) (lf 106114751733905) (lf 123709890978005) (lf 3244383)) (node (lf 118209782161559) (lf 8389042205) (lf 131407143526599) (lf 102264782405656)) (node (lf 53328528744465) (lf 40136939708425) (lf 1007667) (lf 138550008840236)) (node (lf 1384489) (lf 121510599237781) (lf 3490073) (lf 2031683))) (node (node (lf 1302673) (lf 3557072917) (lf 8265136760400524181660) (lf 3539301)) (node (lf 119307817394327) (lf 140200686117039) (lf 136904835899561) (lf 100066027552796)) (node (lf 106113677861009) (lf 14631420108) (lf 16712007896) (lf 138550545711156)) (node (lf 102816082665643) (lf 119311441649815) (lf 3375413) (lf 15033172047))) (node (node (lf 1543675923) (lf 104465887019174) (lf 123709555343520) (lf 3391859)) (node (lf 6241361941) (lf 106115624206496) (lf 68726792429613) (lf 94569274638376)) (node (lf 55528357437477) (lf 1958095) (lf 17114710206) (lf 105565599039546)) (node (lf 7449485359) (lf 123709622493385) (lf 3506497) (lf 138552693194836)))) (node (node (node (node (lf 581639) (lf 15435956326) (lf 581639) (lf 581639)) (lf 62125695672361) (lf 53332555817045) (lf 3391829)) (node (lf 14295670933) (lf 8389091381) (lf 1062977070777794724) (lf 14362001415)) (node (lf 12819095707) (lf 15369674949) (lf 1657386792662171728) (lf 105564659515436)) (node (lf 56628540153895) (lf 14698586323) (lf 3260687) (lf 123158187999296))) (node (node (lf 10537279629) (lf 3691421747) (lf 121510733455517) (lf 3375457)) (node (lf 117659959279767) (lf 35738356211759) (lf 1071984270166999238) (lf 116558433779736)) (node (lf 88521357631641) (lf 1477224663142154248) (lf 13651140118577370775602) (lf 105565196386356)) (node (lf 1333091880732508196) (lf 990909030104334484) (lf 3178789) (lf 116561655005256))) (node (node (lf 113261375897744) (lf 12148162708) (lf 12913153249393756454942) (lf 3506535)) (node (lf 972865490711134356) (lf 140200551866551) (lf 1117020815994978472) (lf 109961632350236)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 8389615675) (lf 109963377180726)) (node (lf 7315267629) (lf 118761685827734) (lf 3522869) (lf 2031695))) (node (node (lf 29138736029715) (lf 855784546461073558) (lf 7181492323) (lf 3449251)) (node (lf 121506572181645) (lf 581699) (lf 130307497500845) (lf 105564391079976)) (node (lf 10773348927599370608674) (lf 62128917192781) (lf 3227907) (lf 13893058618)) (node (lf 11879702695) (lf 119311307448473) (lf 3227973) (lf 126458199326806))))) (node (node (node (node (node (lf 1613961) (lf 125359358771296) (lf 1613961) (lf 1613961)) (lf 16040452267) (lf 136903761928345) (lf 3375433)) (node (lf 46732801155093) (lf 102816351084699) (lf 59930162274341) (lf 3416479)) (node (lf 990879889489035404) (lf 55530505183301) (lf 138554371571884) (lf 117659019165736)) (node (lf 125906229469349) (lf 101553901350691461298487312) (lf 3449251) (lf 126456320278586))) (node (node (node (lf 40134926082057) (lf 16912449648) (lf 40134926082057) (lf 40134926082057)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3359063)) (node (lf 47830836387863) (lf 4362510365) (lf 13208400242012121219110) (lf 16912449543)) (node (lf 53328528793625) (lf 98531217821735768159698950) (lf 1657386792527724592) (lf 116559775957036)) (node (lf 100617059377319) (lf 51132995510293) (lf 3195157) (lf 138551351017536))) (node (node (lf 112711552966797) (lf 3691405347) (lf 139103322218701) (lf 3514795)) (node (lf 10330320810210796666888) (lf 106115691405495) (lf 136904835916005) (lf 10201464856)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 7986798679) (lf 116560312827956)) (node (lf 128104447385737) (lf 65427317907479) (lf 3375401) (lf 13422690376))) (node (node (lf 10805715085) (lf 34638307581975) (lf 1585320401457348688) (lf 3408241)) (node (lf 32437539397651) (lf 7084410014100092207262) (lf 68726792478821) (lf 123155772080156)) (node (lf 6644080675) (lf 8707854109071898083468) (lf 2072812) (lf 123157516910646)) (node (lf 130303739125901) (lf 119311441764505) (lf 3522871) (lf 2080975)))) (node (node (node (node (lf 1351829) (lf 138553498501216) (lf 1351829) (lf 1351829)) (lf 1450033) (lf 1794139) (lf 3490121)) (node (lf 99516339658901) (lf 102816283967642) (lf 1603340847750348836) (lf 3539325)) (node (lf 6375596055) (lf 11953940565911115702338) (lf 62129856897071) (lf 11275206696)) (node (lf 15369347237) (lf 1728595) (lf 3178761) (lf 17047175226))) (node (node (node (lf 10268844169) (lf 17047715964) (lf 10268844169) (lf 10268844169)) (lf 106114751766697) (lf 68725987057693) (lf 3490135)) (node (lf 84023517438318590189256710) (lf 8389140509) (lf 128108608643239) (lf 94568200896536)) (node (lf 53328528777241) (lf 126458200178887) (lf 974899) (lf 126455380754476)) (node (lf 100067236446375) (lf 12544200348022960848916) (lf 3408153) (lf 15033172035))) (node (node (lf 647199) (lf 12550856883) (lf 121510330736797) (lf 3424613)) (node (lf 1261025489527668744) (lf 106115691372719) (lf 136904835915945) (lf 92369446043676)) (node (lf 106113677893777) (lf 876623) (lf 2040040) (lf 126455917625396)) (node (lf 1044928033423917192) (lf 12618104419007622332438) (lf 3506473) (lf 14227767375))) (node (node (lf 14027071633) (lf 11437512784544503578646) (lf 123709823844560) (lf 3506545)) (node (lf 119859250970779) (lf 106115624206496) (lf 68727060930637) (lf 16644276252)) (node (lf 55528088969251) (lf 909391) (lf 2089198) (lf 16644489270)) (node (lf 1062946280693858444) (lf 136903762043081) (lf 3408193) (lf 126458065109076)))) (node (node (node (node (lf 73735) (lf 16644866148) (lf 73735) (lf 73735)) (lf 62125695688745) (lf 14698569883) (lf 3342667)) (node (lf 12147990677) (lf 8389140539) (lf 1062977070778040484) (lf 12080021511)) (node (lf 10805829783) (lf 15369576645) (lf 62129856946257) (lf 98967589650476)) (node (lf 56627600613411) (lf 6107619411) (lf 3162383) (lf 13893107776))) (node (node (lf 92919001391241) (lf 797232803100295312) (lf 139103322218715) (lf 3277151)) (node (lf 100066162573463) (lf 8388976669) (lf 131407143526567) (lf 105563317338136)) (node (lf 53330676293657) (lf 1477224663142154308) (lf 811091) (lf 17047060524)) (node (lf 22542605918217) (lf 990910679573217476) (lf 3522841) (lf 16912449603))) (node (node (lf 1433745) (lf 1387137825643986964) (lf 53332690034775) (lf 3359079)) (node (lf 119307280507017) (lf 140200686117023) (lf 136904835670185) (lf 102265050841116)) (node (lf 123705863905425) (lf 6241755205) (lf 16712007896) (lf 17047126068)) (node (lf 11678351531) (lf 118761685926086) (lf 3391797) (lf 15301640271))) (node (node (lf 82814444134824463330082835) (lf 104465887019158) (lf 6913040483) (lf 3424627)) (node (lf 88521223397525) (lf 106115624206496) (lf 110016824881924623630434348) (lf 98967321215016)) (node (lf 55528894308389) (lf 1712209) (lf 17114710206) (lf 12482797626)) (node (lf 4228243495) (lf 136904298930389) (lf 3522881) (lf 17047388244)))) (node (node (node (node (lf 1122313) (lf 16644882534) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 68725987057755) (lf 3424597)) (node (lf 1237015) (lf 3959791645) (lf 1892455) (lf 15033171975)) (node (lf 12819095703) (lf 1630279) (lf 1657386792662171696) (lf 11543273516)) (node (lf 56628540137507) (lf 14698602707) (lf 3293455) (lf 125357211287616))) (node (node (lf 11611021453) (lf 3959857203) (lf 139103053766813) (lf 3408225)) (node (lf 1253401) (lf 35738356211743) (lf 1071984270166999206) (lf 117657945423896)) (node (lf 106113677910173) (lf 1477224663142137864) (lf 1859795) (lf 12080144436)) (node (lf 1333088032240467976) (lf 990910679573102740) (lf 3309861) (lf 117661166649416))) (node (node (lf 1187857) (lf 99517749035156) (lf 12913148743045081579550) (lf 3539303)) (node (lf 972861642219094152) (lf 140200551866543) (lf 7449976939) (lf 10469629980)) (node (lf 8265006124671624773784) (lf 14832738501) (lf 2072701) (lf 12214460470)) (node (lf 97318390292645) (lf 118211594469526) (lf 3359031) (lf 2031823))) (node (node (lf 46730922074131) (lf 1531963) (lf 6913024035) (lf 3187075)) (node (lf 720662262378037388) (lf 680003) (lf 139104127393965) (lf 109962437656616)) (node (lf 99517413531813) (lf 62128917192777) (lf 3252619) (lf 116560715481146)) (node (lf 12819243183) (lf 136903762026649) (lf 3342661) (lf 14362214486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2418c313076d 0x9ba210c42108ae 0xafc419c3cd0a76 0x129a056c0ad08b2) (w 0xd5215fc1a10a1e 0xf3a41ac43f08a6 0xea241bc54b0152 0x1e143bf88398612)) (q (w 0x50402e483b8ef2 0xa140f6414182a2 0x165c33f85d2907b 0x20fe34385d68ba7) (w 0xd442be867b0c29 0x15c17348418002 0x111c1aa484380aa 0x1a1c30e4845886e))) (q (q (w 0x10ec2268354908f 0x17de2c685f69093 0x1942425c39f07bd 0x213e2ec884d8cda) (w 0x15fc2be48518916 0x1a042cc457f8002 0x214e00080530af6 0x177a42ac67d0be1)) (q (w 0x21662f688578d22 0x192c42dc6910cad 0x217e1ff855090bb 0x188a342c6870d09) (w 0xfcc3df458b8b16 0x218603c825c8c47 0x218e0a3815b00b9 0x161602985850b41)))) (q (q (q (w 0x1040f745a18c0a 0x219e20d856290cb 0x1524253853904e1 0x21ae04d826090d3) (w 0xb42cb867f0b1d 0x19cc29e486d80a6 0x55e0ab805c8ce7 0x15ca437c58b0bb5)) (q (w 0x1a1c2d7487185a6 0x175e06585d710e7 0x177243ac39b07ad 0x13842b345dd8b1a) (w 0x21e633e862a90ef 0x179a43dc24b04ed 0x1a1433345e78b1a 0xf6e1cd83da90fb))) (q (q (w 0x191243fc6870c7d 0x22062fa86458c8e 0x15ca441c4c70a9d 0x11442b448858572) (w 0x22264248568910f 0xece29f83b30931 0x9d413c811f0171 0x141e1b185069117)) (q (w 0xd442cc86810c25 0x1a442d6488d80a6 0x223e06485df8bbe 0x15a2448c6910cc9) (w 0xf942a84893876a 0x225e42b85c6912b 0x150424c489984e2 0x2276263854c9137))))) (q (q (q (q (w 0x227e20383f11001 0x193a450c4d30aad 0x1f4402e464f8cfa 0x229620385569147) (w 0x15b2453c4d70aad 0x13ec2b348a989f6 0x1cc411787a289f7 0x8bc0bf81c89157)) (q (w 0x21fe43f861c915b 0x135c45248af88da 0x22ce0c181cc9163 0xeb245ac41b0ad5) (w 0x161c32048b78722 0x22e616685728b0f 0x22ee15b829f0f19 0x199c326c6870c99))) (q (q (w 0x22fe293848f117b 0x199a460c22d00b9 0x1762461c61d0d0e 0x46402e48c58b12) (w 0xb3c13d48c783fe 0x19b431048c9834e 0xb2c02e48cb8ca2 0x233611e826c8597)) (q (w 0x233e12b884f0919 0x95a468c2d30ae1 0xfec2ab48d3847a 0x2356336868a8aaf) (w 0x22d225dc4bb0aed 0x120424a48b589c2 0x2366102805c91af 0x1cd246dc2b90515)))) (q (q (q (w 0x1b2a46ec2a50552 0x21bc1d648df8552 0x238e0d3805c91c3 0x195a472c2c704ed) (w 0x10a423646579122 0xb5416b805c9123 0x1bc2474c2f311cf 0x112c2b448899112)) (q (w 0x23b620d856891d7 0xa2c147811911b1 0xbc2477c11511b3 0xb2416548f1845a) (w 0x11441cd83b88597 0xb7c170805c91e7 0x23de11782f891eb 0x153a47cc2930f19))) (q (q (w 0xb6414448fb89ae 0x184e309835091fb 0xf7a45ec8bd0a4d 0x13842b648ff8652) (w 0x125618984949203 0xa2a47ec1d511f9 0x17416dc0e905b6 0x19f430f490391fa)) (q (w 0x205a482c6890c3f 0xcda483c75302ee 0x58a484c33b00ca 0xcaa0afc15f00aa) (w 0x122a0b1c32f09a2 0x80402e490b88ee 0x2cc02e490d80da 0x62418e8498921f)))))) (q (q (q (q (q (w 0x244e1cd85449223 0x120418984c90931 0x245e036805c922b 0x17a62ce86630bd1) (w 0xbda48cc24d04b5 0xd5248dc155046a 0xb1c145491d86c6 0x1a44313491f849e)) (q (w 0x24860ce81be8c4f 0x2012491c19d0379 0x67413649258152 0x132426049278a92) (w 0xcf2494c4810652 0x5140ab492b86fe 0x73c0038498828b 0x14c424541578312))) (q (q (w 0x215642a85b0925b 0x16d2497c3170931 0x80c0ec45b58c8e 0x664160826c9263) (w 0x24d602381ee9267 0xbba069c0d30391 0x21c1d64937841e 0x24ee20285509273)) (q (w 0x4bc49ec027019d 0x25061f98550927f 0x22da4a1c3090761 0x14dc1d649458612) (w 0x13b42454947891a 0x10ac4a1494988ee 0x3224a6c0891297 0xc24247494f826e)))) (q (q (q (w 0x119623280c892a3 0x17224a9c4770911 0x21cc30e49558c9a 0x173433685b28c3b) (w 0x9c0e180cf10e7 0x18541a849578442 0x25661bf846c8c2b 0x24fa440c88108d9)) (q (w 0x634130495b810a 0x257e0c3825a92bb 0x9d22e5c67d0b95 0x16242e649618356) (w 0x258e20385508b13 0x9724b2c4cd0a99 0x166402949678136 0x16362c685b68b33))) (q (q (w 0x25622dbc67d0b61 0x16c62d8867d0c82 0x158c328c8d50ca1 0x25a6097846c91ab) (w 0x14a328c6510911 0x8ac02e45d38ba6 0xc84254496b8466 0x2a42a5826e92db)) (q (w 0x25c61f5855092df 0xeaa2e6c8c50b99 0x254a462c2570a76 0x5dc46949538612) (w 0x294050885292e7 0x403d813a92eb 0x19ec33f857d0b76 0x4ee029859b0b2e))))) (q (q (q (q (w 0x15522bec5330755 0x10a41d545bb8802 0x11f423f884092ef 0x25ee285884092f3) (w 0x25e425484a5033e 0x25fe465848892fb 0x26061c88309075a 0x20ba4c1c64108d9)) (q (w 0xaa43d44985910e 0x10f41aa4987905e 0xa5c3c74989889e 0x26362a182609317) (w 0x15a24c4c7e71311 0x1f9c14a86f3106a 0x26461c0833c931f 0x264e3f388450ad1))) (q (q (w 0x122a4cac3fb0aa1 0x10042a84997916a 0x248c4aa848a9333 0x5dc0e1499b88ee) (w 0x267e1268260933b 0xd424d0c2b5105d 0x6ac13d43518c2e 0xefc1cd840a8c2f)) (q (w 0x8bc17849a3877a 0x159c209891c934b 0x161c315491d8ad2 0x181a234c4690b0f) (w 0xcdc1e5862b8c4e 0x164e33d8592934f 0x17f24d4c0a10195 0x15e400045fd8cf6)))) (q (q (q (w 0x52408345798cfe 0x115c1e549ab8082 0x27c1ec49ad872e 0x26c616e8572935f) (w 0x26ce0d48511097d 0x20524dac37f0a4d 0xf3a4dbc4f509e2 0x239c2b949b98722)) (q (w 0x26f605a80e09377 0xb8e17182e500b9 0x1c2a4dfc2351181 0x249a4e0c17902e6) (w 0x1724e1c5750572 0x238a4e2c2d1059e 0x238e13b82750166 0x12724e3c3910755))) (q (q (w 0xe9424649c9862e 0x17340de43a58a6e 0x11407f45cd84ae 0x273616682f49397) (w 0xa2a4e7c2b905e9 0x10544e549d1882a 0x274e11e89269397 0x16724eac1770e59)) (q (w 0x17a4029459d8cc6 0x85c11182c5858a 0x198e12a81c28bd3 0xb2a4ebc8e70f1d) (w 0x1b5a4ecc2cd0fce 0x14924edc2b5053a 0x54c17c49dd8a12 0x27860c1849c93bf))))))) (q (q (q (q (q (q (w 0x3fa4f1c04503dd 0xe941d449e5882a 0x27a645c882893cf 0x240a4f5c2cd0ae9) (w 0x5dc40a4903849e 0x1ab40bb86c293db 0xb4c3f389c493df 0xd8c1b281ec93e3)) (q (w 0x27ce438873686cb 0x19ca4fac08d020d 0x1144fa46738d22 0x122c29c825693eb) (w 0x12ee25d827c93ef 0x231a4fcc00f020d 0x7640f448c780da 0x15ee2bd800093f7))) (q (q (w 0x16ac2cec59d00a5 0xe4405483cc8b57 0x27fe19484bc93fb 0x129a500c2d305ed) (w 0x81c0eb4a0388ee 0x14561ba8514940b 0x6ca289c3750a25 0xdc41c64a078406)) (q (w 0xe361ba890c86e3 0x2c2057c019015d 0xda41c340b18032 0xc8e00e8322870f) (w 0xc9a192c01d0649 0x5c0144327803a 0xae00b802a8053 0xc3a016c0170059)))) (q (q (q (w 0xdb422e430f85f6 0x117e1b6845e88bb 0x692186c2fb0619 0x6c0d141a58036) (w 0x23f612788fc8347 0x9da15fc549057d 0xb942b9490d849e 0x5e00b886c85cb)) (q (w 0x25e202dc05b11dd 0x152c056486d8602 0x23be00c8974815b 0x25f22f4c2210bd1) (w 0x160c0004975860a 0x62c080008b07 0x14a2c0c59b00a5 0x167c02945978b2e))) (q (q (w 0x166e2d1807680a7 0x44a03bc5a500ed 0x19d429e41138b72 0x168e33b853c8b3f) (w 0x166a29ec6790a79 0x19b4306459b8d22 0x16e6336865a8b4b 0x183a306c66d0cd5)) (q (w 0x191c317460f8c8e 0x167e343859e8c5f 0x168a305c67d0c15 0x17e42e845a38cfa) (w 0x1de2fc80768ba3 0x169a2cbc67f0b2d 0x1a0433045a78d02 0x15ee340857a8bf3))))) (q (q (q (q (w 0x180a309c6810c25 0x19ec2e046038cf6 0x631c80008b83 0x1652029c63900a5) (w 0x17ac2e245958bd6 0x160e2f585828b8b 0xc92191c2fd0645 0xbf4193432585fa)) (q (w 0xc8e1b5832285fb 0xbf2192c36b0649 0xdcc19642fd86d6 0xcae1b9832a864f) (w 0x58a196c373065d 0x152c4fe416386e6 0xdce3708888865f 0xd522f5c54912e9))) (q (q (w 0x1f441aa46398f2e 0x196e11e826e8c8f 0x198636781770dd1 0x2f2335c5430779) (w 0x19b607180db07ce 0xb2c02e80e90519 0x1c2c274870e8ceb 0x8ac11986748cef)) (q (w 0x19e601880728ceb 0x19ee12782dd0511 0x19f612082430afd 0x178233fc0eb123d) (w 0x14040f74681907e 0x172343c31d0026 0x2232348c2310452 0x8da3cbc21909ca)))) (q (q (q (w 0xaac38d423780aa 0xa4c36b47d1852a 0x25223e8c7d10da2 0x168417e488982ea) (w 0x5ac0df497586d6 0x8440e0416b832a 0x19a2108c8ef0332 0x16dc4c149798b96)) (q (w 0x260e0ba899a92fb 0x117a4fec19511dd 0x6644fe4a09883a 0x282e013892a93fb) (w 0x1f2a506c3290685 0x1e32507c80307de 0x9b2508c6f1052a 0x16c44ad4a1393fa))) (q (q (w 0x149a50ac12f0856 0xe9c2364a1789c2 0x9c1bf893d067e 0xe9a50cc137074f) (w 0xf721d3c60b0c8a 0x16942d94a1b863e 0x287e1f7854c943b 0x20843e58a21899a)) (q (w 0x289627689509447 0x1842513c2910f19 0xe541d54a298ba2 0xe54050859a9457) (w 0x28b601381c28b37 0x28be0108135019d 0x23a2340c68104ad 0x251a518c2f90466)))))) (q (q (q (q (q (w 0xfbc4504a338612 0xcbc23283aa946b 0x49c0cc897488cb 0x9c49e81bf1256) (w 0x16d43078589145e 0x21c12b85db0bb2 0x17642c480271242 0x6fa51bc08704ae)) (q (w 0x11dc2544a398326 0x28f630586689477 0x189c2da858b08c9 0x2a41c885d50bb6) (w 0x15240ce8a3a88cb 0x160430183249477 0xb040ce80270042 0x9c41e780cb0586))) (q (q (w 0x215c31385b512de 0x152c12285d50bb6 0xddc2394a3f8152 0x107421383509483) (w 0x290e184848c884f 0x22fa522c2010a25 0x22fe10e84ed06fe 0x1452523ca450ae1)) (q (w 0x292625e84c10416 0x2862525c24b04b5 0x19142f8860b0b6e 0x131c24b4a198bea) (w 0x10ac1d544978902 0x19143374a4d810a 0x19bc2c683a6949f 0xdfc29286710cd2)))) (q (q (q (w 0x9e410481b0874f 0x294e31385ac94a3 0x28641754a55879a 0xd5250cc221026e) (w 0x4b43734a578ec2 0x14242b74a59826e 0x32a52ec51f14b7 0x97c13c8079013e)) (q (w 0x70c0e081690326 0x5d42454a5f8496 0x1d163a2835494c3 0x250a531c84d0915) (w 0x1822532c5af108e 0x29944ad4a678c9a 0x1762532c0850856 0x5cc5164a698b72))) (q (q (w 0x27560b989d494d7 0x29b626684770f0d 0xbe417982d112d5 0x95c29d893894df) (w 0x195432985dd0b16 0x15cc3fb4a71891a 0x10741d54a738572 0x11e4245441d8726)) (q (w 0x21c44164a7589c6 0x29bc39a4a778ede 0x228253cc7e30532 0xa443d348a18802) (w 0x292c0c5873494f7 0x10044b24a7d8526 0x2a0610782f894ff 0x28ca541c2d305e5))))) (q (q (q (q (w 0x62c1314a8582ee 0x1c0e3818354950f 0xeac1d683570619 0x16642fd857b072a) (w 0x43c064430d8b2e 0xbec1d645fb824a 0xd5c1d64a8985fe 0x121c0de43578756)) (q (w 0x85c292852703f2 0x6f4243851e9517 0x7ee10b81f703f6 0x12a2546c24b04b9) (w 0x143430a4a8f88fe 0x2a462bd857f0b32 0x1c72549c16f0915 0x15c254ac21d0442))) (q (q (w 0x183452e4a978572 0x1a603482f894bb 0x13fc3edc7db06a9 0x8409580ce9533) (w 0x2a763f183549537 0x160c1ca807f0759 0x13ac271848706a2 0x138e161826e890f)) (q (w 0x702275c50d0a3d 0x52286c1c302ca 0x25c1314a9f808a 0x2a8e09985809543) (w 0x5f2509ca1304dd 0xe7c2a2417d8b7a 0x1ec4350888c8b7b 0x11ec54946a18fae)))) (q (q (q (w 0xda41b7851c8f63 0x2a9602281069527 0x2a9e1b4836d08cd 0x2aa6125819104b5) (w 0x10c4555c4ef0ac5 0x2abe04b86e6955b 0x2ac609380a50199 0x249a559c3930751)) (q (w 0xa7439e4ab5848a 0x63412d4ab7852e 0x99e13381c09573 0x2aee30a847b0afd) (w 0x5f2275c21709d5 0x294271417d8af2 0x91449944e3848a 0x2af623c84889267))) (q (q (w 0x1e2255fc0970da9 0x2192560c78509d2 0x187c1d84ac38466 0xb042c04ac58d12) (w 0x13343a742c18586 0x3c12e42c38e82 0x1a22563c24b1496 0xdfc2b1833f0c16)) (q (w 0x13a401383090852 0xe1409a88909593 0x2b362d286209597 0x158a567c24b04bd) (w 0x1caa562c429158a 0x6441314ad192e2 0xeac043875695a7 0x10a42b186890c3e)))))))) (q (q (q (q (q (q (q (w 0x47c1794ad58722 0x24f256bc3df016e 0x32a56cc085025a 0x2b761d68adb8c3a) (w 0x6ba56fc3eb0a99 0x130425e81af8416 0x2b8627a8a608983 0x2b3c0c981690375)) (q (w 0x33c04f807904f2 0x12920ddc24b019a 0x62c5504ae38a12 0x1cec38d86d715cb) (w 0x2b9e15482ad055e 0x25f61bf897d1279 0x28c05381971521 0x12a425283050706))) (q (q (w 0x197c19d833d1372 0xc8401386110c62 0x1224533833e9523 0x13a456483090a62) (w 0x126a564c37f004e 0x98c574c5410022 0xcba575cab9031a 0x156c1a8432f88d2)) (q (w 0x15ea234c5630ab2 0x266a576c2470492 0x2bbe0ba821d09da 0x2bc605380a310a5) (w 0x15fc30a845b0b01 0x116e1e783d10732 0x2bce1cb83991081 0x9d413b81ad121d)))) (q (q (q (w 0x441dc490f938a 0x2bde2dc85e295eb 0x283e4e38943141d 0x2b5c57cc117016d) (w 0x1f2c4ac882695f7 0x10ac054880307de 0x4bc064861f0c82 0x20ba57ec6250b1a)) (q (w 0x22bc4a14aff85a6 0x1f2c26988189603 0x1634423893d141e 0x283a581c6490c7e) (w 0x1f2c40c837f115e 0x22be41384d709aa 0x29d433e84210c29 0xdf61be817704ae))) (q (q (w 0x1d541258a5110f5 0x2134064809f06fa 0x189431085dd0b1a 0xfbc40c8803141e) (w 0xdfc3e584cd09a6 0x22bc3898b0308da 0x2143f087b70d4e 0x203c413842b025e)) (q (w 0x21457e8a0e86fb 0x28543e544218856 0x209c210881909a6 0x135421088188cfb) (w 0xdf43b8867d0e26 0x1684191437d901e 0x16d44d780c88843 0xdf61be85508b43))))) (q (q (q (q (w 0x12a4252819712f5 0x22be15387a68cfb 0x129c252819b0841 0x25ee0bb8a708843) (w 0x26be244816f090d 0xdf424f899909b5 0x95a507c485036a 0x25ec29c853711c2)) (q (w 0x25c440148e182ee 0x2142c588b712f7 0x109429b89ae94a3 0x2141d883ad1466) (w 0x297c3b849af8612 0x32c0908a810152 0x200c519c027127a 0x163456c87a712e2))) (q (q (w 0x173c32989af0c4a 0xc24470875514a2 0x283c41084cd0f96 0x2143f087b70d4e) (w 0x21ea4d7c82706fa 0x21b433e4a0f95fe 0x1f2c0428a328cfb 0x173c4d7881909a6)) (q (w 0x283c3b84a339006 0x189c4dc809f0152 0x151c1908a330b5a 0x20841be89711006) (w 0x206426987cb098e 0x1dc2507c755135e 0x7040b4819d1496 0x1e9c096822112ae)))) (q (q (q (w 0x209c0428755141e 0x1f2c01384c71042 0x173c4d7881909a6 0x28c4368a908b9f) (w 0x271c1ab89b9084a 0x2142a383910642 0x211c2d686270b1a 0x1a9c4bd83578b5e)) (q (w 0xf72212c7e10f6e 0x283e04f895787d6 0x1e34472c24f11c9 0x200c054877114f2) (w 0x32c090809f141e 0xa9c3d38425127a 0x209c1be80850b9e 0x9c26383271042))) (q (q (w 0x26bc40c84d30f96 0xcf420d8a40884b 0x200a2e7c321138e 0x48404f85cf12ae) (w 0x9c042893d0196 0x10942da860f0b16 0x134c41087cb064e 0xdf44d78819098e)) (q (w 0x173e0bf8918884b 0x16942528517066d 0x22dc30d862110b6 0x11dc2a383211302) (w 0x20644bd85178612 0x133c26a87cb1042 0x209c212871309ae 0x21d21bec08506fa)))))) (q (q (q (q (q (w 0x232c247442587ca 0x15c243ac3091286 0x2ada105c2090416 0x1d5245bc775158e) (w 0x17ca4abca7d0522 0xa5c573497b8c1a 0xaa414b873a935f 0x110e2218568941f)) (q (w 0x15ba519c5430771 0x181c520c85b15c6 0x28b2528c3370f1e 0x16943214a718442) (w 0x11b4527852694f3 0x70c43980cc94fb 0x153a540c02710e7 0x21641754a9189aa))) (q (q (w 0x4bc0644859924e 0x21263be884895c7 0x21ca573c2bf11dd 0x21242b44afd8152) (w 0xdfc0988a7c9093 0x25ec28f4a7d8856 0x2c0e1fb855095ff 0x2c161c883a31075)) (q (w 0x28b2470c08711c1 0x2c2632a8b078ba2 0x21162b4877d1089 0x25442458a6d0ef1) (w 0x2c2e46583a894db 0x144a4c1c21b1305 0x2c362b9856f041a 0x162c2f24b0f8f1e)))) (q (q (q (w 0x238618488e09623 0x25ca589c21d1459 0x18a2232c08708ca 0x177c0654b15908e) (w 0xf942a645df84e2 0x15a43be8834962f 0x1b5c50a8788906b 0xfbc3bf8779106a)) (q (w 0x21143c18551112a 0x2c6e438878e9633 0x1e40438a8d0e75 0x2c7e11a82f8963b) (w 0x23041784b21829e 0x10ac58048c1827e 0xdfc580c085025e 0x23a447388c09647))) (q (q (w 0x2c8c36b8b210f1e 0x1e243bc88950efe 0x1bec26a84d70f0a 0x21143c1877d1632) (w 0xb5428948c18a9e 0x1e3c474c5730ade 0x23044a086b49633 0x5dc12d873a9183)) (q (w 0x2942592c48b02d2 0xc241bf85470642 0x1e143c4878708ee 0x21143c184d5099e) (w 0x1dfc20387790a9e 0x23043c0855107fe 0x2c9e24f84da94a3 0x23043c088ed1609))))) (q (q (q (q (w 0xffc3bf8407090a 0x24c1314b298aa2 0x5a40bb873b1657 0x29b643b8a6c965b) (w 0x2ca4310884d165a 0x15441ff877f0a9e 0x2c62528ca510df6 0x294652887851106)) (q (w 0xcc458cc4090aa1 0x213443b8b249653 0x92c20d89c70c42 0x1ad43c08b1d0ad2) (w 0x13343c384770efe 0x23045288b290ef2 0x2c763c2854f108a 0x2c96284856f0f1d))) (q (q (w 0x9c44e3823b10c1 0x197c32c85e7108e 0x15a420d8b25094e 0x2c743ac819d0152) (w 0x1e042a3877f0d6a 0x1de4266878708ee 0x21144608a511652 0x29b232fc7850a9e)) (q (w 0x29b62a78621109a 0x29b458ec8ed138d 0x197c39d8177010e 0x1ad446087810f0a) (w 0x24f232fc77f14a2 0x1b5c042812f06ae 0x131c41a87790f0e 0x1ddc3bd865f09a6)))) (q (q (q (w 0x153c42287830d32 0x294435a88c10f02 0x2c621abc77f0f12 0x153c1ab86fb09ae) (w 0xd5e460884514a2 0xd5a32bc6570949 0x14e44b743579092 0x215c32682b90916)) (q (w 0x4842e385c905e6 0x197e05488730386 0x1cea439c13705d5 0x33c53881bb04aa) (w 0x149c338858d0ba2 0x4dc110837f004e 0x5dc525873a8377 0x2306326848b02d2))) (q (q (w 0x23042f74a518cce 0x1e3c2b882b910e6 0x11dc528851f0a12 0x134c26687850f0e) (w 0x21143c181bb0ef2 0x6ee1ab87750442 0x230653e88350dad 0x217c203877f0ef2)) (q (w 0x1e0c0dd86b50aa2 0xd5c3ba8221108a 0x1e0a0ddc8770a9e 0x1dd411088451182) (w 0x23062b384e106ae 0x1414528c3630ad1 0x18744a74a6d8ace 0x1ad40548085149a))))))) (q (q (q (q (q (q (w 0x287c3c08391114a 0x2c642668b0e9633 0x23043bc88350dae 0x6ec3ac88450f06) (w 0x25920ddc3570eea 0x21243bf435787f6 0x13b428f41bb8376 0x21161bf8524906b)) (q (w 0x2c3c424c4cf0a9d 0x10920ddc1bb0df6 0x284a460c4cf064e 0x242a587c53b0a5a) (w 0x20c49f4b1982ee 0x6ee0dd8788964b 0x972594c5370949 0x216c3034b2d811e))) (q (q (w 0xf2a597c337094a 0x21fc1d44b318722 0xbac4bd852290ff 0xcb41f783268a47) (w 0x2cce0bf825a92f7 0x172c2db8663019d 0x2cd62f386488cc7 0x196a59bc6630c81)) (q (w 0xdfc235488f911e 0x2cee4b582f09673 0x2cf654182d3027e 0x1d4182867d0df5) (w 0x20ec4bb83a909aa 0x216c42389b9135a 0x1dec30386090c4e 0xc842a386990eee)))) (q (q (q (w 0x1dfc21483910ef2 0x1dd233ec1bb0f1a 0x14d42b14b1b9636 0x187c42b868904e2) (w 0x1e45434b3f8c36 0x119439d8b3f12ee 0x67457780a90e36 0xe4427485470852)) (q (w 0x2d062c383ca967f 0x229a5a1c3210679 0x2b3419f48a787de 0x1e125a2c3b1159b) (w 0x13c4274871b15d6 0x2bae0dd878d09c2 0x2d1e0c0804513f5 0x60e26a81830395))) (q (q (w 0x2d26001800f039d 0x2d2e1c8808712ed 0x14922abc4d70aad 0x5dc0de4b4d8a1e) (w 0x1e344d78b1a837b 0x14c42b14b1b8376 0x21343448489169f 0x10a441d86210c3e)) (q (w 0xcc427484850746 0x271459d483b8612 0x2c1259dc14f027e 0x16e43104b058852) (w 0xdfc2f5833696a3 0xf3c4d680ab0f12 0x1884313885b0b4a 0x1a643bb877b0c36))))) (q (q (q (q (w 0xc8458d87590a96 0x22322f5c3910f06 0x119a5a9c45908ae 0x945a98b419682) (w 0xc841bf892b0a1e 0x12a4255847d0f12 0x1ddc3bd85a50b72 0x1d640ce854b0d32)) (q (w 0x2d563c183211636 0x224400f812101b5 0x1e2433e837f1256 0x190c1e7809f0a9e) (w 0xea41828b550c5a 0x10a42f5897700f2 0x2c6c3ac854b0642 0xe440dd878d0662))) (q (q (w 0x10143c183ff0efe 0x18ac1e845eb8aa2 0x19f618489a68c57 0x224626384810981) (w 0xe4441dc83b0f11 0x10141ff87830efe 0x15443c281bb0f1a 0xcac2f587871122)) (q (w 0x6d41988b1b0782 0x17ac4a087808bd7 0xcd425445eb8d6a 0x269e2a4819d1242) (w 0x23da5aac8470751 0x276c3ba871b0296 0x23de1288a0f0566 0x1e043c18b050efd)))) (q (q (q (w 0x1e341f9840507fe 0x2c162a88a910376 0x6ec3c684d51581 0x6ec4d7878c9583) (w 0x1e14465895296af 0x13543bf8b050f0e 0x153c42f8aeb099e 0x1e32582c3310f12)) (q (w 0xcda47bc1bb11ee 0x1cea5acc48914ce 0x17ac37d8b0511ee 0x258c3bc45eb8d6a) (w 0x3322f5c6b50bd6 0x99e2c685d104ce 0x23de2938a3d067d 0x9ca51ec07f0af5))) (q (q (w 0x26e2582c1c1112e 0x2d6e2a480a90642 0x2d76273816f1081 0x15ca5afc53b079d) (w 0x2de1ee80b7023e 0x16e413885390951 0x1524318862d0bce 0x9c457b84a88c5b)) (q (w 0x18b41e7853b0a6e 0x18b62a480a90642 0x158c0438aeb0e75 0x17ac423868512ee) (w 0x1e3421485370a62 0x7cc4774b618376 0x9c449381c11596 0x2d842f085c90c7e)))))) (q (q (q (q (q (w 0xf941f5877f0f06 0x6ec3c687770ef6 0x18b43c080270a92 0x2c6c3ac85eb033a) (w 0x1de42a8847f0a72 0x1cec04b825c96c3 0x2c6c3ac823b047a 0x2d960c88aa096c7)) (q (w 0x216c2c68a2f15cd 0x2d325b3c63d0c92 0x23bc42d82170cca 0x177c5b38acb15ce) (w 0x1cec51b808702da 0x1e1436b8b6316ca 0x1e0c564837f142a 0x15441f283eb0efe))) (q (q (w 0x1a643bb877b16c2 0x9c2a481bb0f1a 0x6743bc862d0f02 0x1e2458d87590bd6) (w 0x2d2c5888270946f 0x1e22588c0a9047a 0x1b5c5b28785167e 0xe442f08847149a)) (q (w 0xfbc3c08b110e76 0x10043c183fb0efe 0x15240ce8551146e 0x1e3458d87590bd6) (w 0x21841d54b3f8376 0x15d428488689697 0x2d2c30d885b0f1e 0x9c4139823b0572)))) (q (q (q (w 0x2a4588873b167e 0x1dfc3c083910852 0x10041fd83ef0f06 0x15240ce8a370aa2) (w 0x2c6c3ac81bb0f1a 0x133420445758bd6 0x2fc1d1854f0aa2 0x17ac1e085750f0e)) (q (w 0x28de43080ca90d3 0x1934245816904b5 0x9c5758a370b5e 0xd5c3c287790f12) (w 0x15d43c385eb1106 0x8f439d85390476 0x21a43bf8b1b0eb2 0x2c6c3ac85eb0152))) (q (q (w 0xc244308adc90d3 0x1e141fb80270efe 0x29fc44185510ef2 0x1e1c2f580a910d2) (w 0x1cec29d823b0aea 0x218658d8759047a 0x1e143bc883b0efd 0x1e344418a21112a)) (q (w 0x1e044b887830376 0x15d43c3853b10c2 0x1e2456487849077 0x17ac0dd878d098e) (w 0x153c430c5750f0e 0x1de42a883e50efe 0x1e1c4b887831442 0x32a434c7810aea))))) (q (q (q (q (w 0x6544294ac9836e 0x18342d948538332 0x88c575c0cd0a4e 0x11641624b11826a) (w 0x25bc19f8b3903f6 0x16242d2860d0c82 0x16b42d985b710ae 0x9c1bf8b11019a)) (q (w 0x17a44b741fb8152 0x19ac51b4b3f90ae 0x1e403e841b0e76 0x16b434180cb08d2) (w 0x16642c2857b167e 0x149c1818a8b060e 0x2134306833f0f62 0x1dfc3bb85890b4a))) (q (q (w 0x9c1bf8b1110c2 0x13a40fd81270152 0x131c3c281bb0f1a 0x1e1c3c484cd0ef2) (w 0x20ec434854f0aea 0x1a6458d875916ae 0xb12234c5eb0ef6 0x178c4b782710332)) (q (w 0x2c440fd812708d2 0x2d5c34c877b06fe 0x1d64054854b1076 0x13343bc80271636) (w 0x1e1427485eb10d2 0x1e1c2a78789098e 0x7ee0dd878d0aea 0x3340cc81950275)))) (q (q (q (w 0x16cc09dc2710196 0x175c4b944698bc6 0xc24581877e8baf 0x1694430c33f0d07) (w 0x1a643bb877b08d2 0x1d64054854b1076 0x17ac43480271636 0x131c3c284cd0ef2)) (q (w 0x1e0c2ba87870a9e 0x23da234cb5703f6 0x1de42f580270d06 0x131c3c284e9099a) (w 0x15d43c3854f0f12 0x7ec3c181bb0f1a 0x334085896e8d07 0x23de054858d0bce))) (q (q (w 0x11a447b861110c1 0x1d6441d86830446 0x17ac43480271636 0x131c3c284cd0ef2) (w 0x15d43c3854f0f12 0x11ba234c1fb0f06 0x1dfc2ac83f710ce 0x1dec199830908b6)) (q (w 0x2a42a586990eee 0x17ac4348b1b0eb2 0xdec1bb81fb0f06 0x13343bc84690706) (w 0x19543d8868f0c62 0x6ec3c6878909d2 0x1e1c2a784c70f0a 0xb54431445b8aea))))))))) (q (q (q (q (q (q (q (q (w 0x11be17882f90f1e 0x123c0ba871b12d6 0x1df4026810908b6 0x1e24263878509d2) (w 0x1e342ba87870a9e 0x1dd40fd87830376 0x1172026c65516ae 0xf3420886130c66)) (q (w 0x2af429885370ac6 0x1176274854b0912 0x116c1e784eb15e5 0x1ec4026845d0666) (w 0x18c432a86710d1e 0x152c34c87770ef6 0x21a458d87590152 0x131c3c284e90bd6))) (q (q (w 0xdec0fd81bb0f1a 0x13343bc878908d2 0x1362ba87870a9e 0x16342f388f70275) (w 0x1dec2348383009a 0x20ec5ab86990eee 0x2c6c3ac80a90a96 0x13343bc80270f12)) (q (w 0x21a42ba87870a9e 0x332026c1fb0bd6 0x4ee093845914aa 0x7ee11284ef0f2d) (w 0xdfc0668a1d1685 0x1e243bc87870242 0x2a42ab884905f2 0x2d5c3ba88950f02)))) (q (q (q (w 0x1bec2f58b1b0eb2 0x1e0a199c20f009a 0xcce3bf83331606 0x1e41bdc18504c5) (w 0x116e02686fb0707 0x10cc3c189df0dad 0x6ec3c689c712ee 0x117656d845b0722)) (q (w 0x135c3c389530ef1 0x13437d84cf1582 0x1d64054845c88d3 0x116c10785eb1636) (w 0x6ec3c689af0eea 0x48417c445d8666 0x18942c680cf09d7 0x26bc3ba845b041e))) (q (q (w 0x15d62f581bb0f1a 0x13540c3889b12bd 0xec44a183030f0a 0x1e0c3bc84290aea) (w 0x11743c08971114e 0x6ec3c6833308b6 0x275a199c04d0df6 0x276c3be82f11642)) (q (w 0x26bc3ba83330e76 0x1e34107804d0df6 0x11a43c243338376 0x11763be846e88b7) (w 0x64c0e884d508b5 0x25dc29d852d04da 0x16bc42b88470c9a 0x1b5c04280cf0b5a))))) (q (q (q (q (w 0x1e3c4738b2100d6 0xbc417c82b90242 0x1d640dd878d0efa 0x13437d85eb1636) (w 0x2baa22dc45d0f06 0x1e243bc812106fe 0x153c2ab82f91582 0x1dfc44a87810152)) (q (w 0x1d6422e878308b6 0x1bec19985eb1636 0x8d44dd4333809a 0x1df4199878f08b7) (w 0x1dd2199c04d0df6 0x6ec3c68333135e 0x212450381e88667 0x1cec38d817f115a))) (q (q (w 0x19c36b89db056e 0xbe417888e71642 0x1e3c4d7877508b6 0x2c6c0dd878d0efa) (w 0xccc00f804d0df6 0xb540d981c8809b 0x5fc13182f10006 0x11aa0ddc849045e)) (q (w 0x1e2a032c06500c2 0x6bc4ff4333809a 0x1720d7c4811252 0x123a22ec14f027e) (w 0x5c42bf446982ee 0x7d40f884a688df 0x38605980e08aeb 0x17ae28882d50ae1)))) (q (q (q (w 0x3ce07980f508d9 0x271402e80b304f5 0x2aea07ac235045a 0x14dc244447988f2) (w 0x1f412b4683875a 0xbc2121c1770486 0x15f42b1469985a6 0x1d6656482708df7)) (q (w 0x245a3bbc3750add 0x13e41aa4779822a 0x21fc233477b8fbe 0x1b8637083548efb) (w 0x251a3c0c24d0515 0x22ba3c3c8470c9a 0x10cc4e34789856a 0x1e3608d80b88f17))) (q (q (w 0x117a3cbc1371279 0xea22bdc57b0c66 0x13a448546338852 0x218616382f09077) (w 0x193c2c586890df5 0x218e274883b0ca6 0x16ea433c09706f5 0x24644d7486989ae)) (q (w 0x21f643e856290ff 0x226e14e82a10e2d 0x8c4018818103a5 0x72c00281d0915f) (w 0x23de15186d88397 0x147248bc1851319 0xf407f46578cae 0x251e258856e9253)))))) (q (q (q (q (q (w 0x15c24afc8710eb9 0x18bc329498d8a26 0xdfc566894293af 0xb5422e49df8612) (w 0x1ba24ffc2f905e2 0xc1c4204a37812e 0x25b623b896c94ab 0x11b2545c58707a1)) (q (w 0x254255dc3810272 0x2144a54abd9196 0x7f424081b29297 0x2d2400881d30932) (w 0x8b422e41b38006 0x2c5a560c2f105e6 0x5e44a448c19182 0x247c3c682769293))) (q (q (w 0x2b341d44ac9849e 0x69c16c8274959b 0x120452442d9849e 0x2b261638ac89493) (w 0x27165608b211389 0xd061ef834107b1 0xf66163824f04e9 0x189c42d8b29079d)) (q (w 0xd9c07d80ec95d7 0x77c0f2828b00e6 0xfe01f8013000a 0x3b63f9839b1001) (w 0x18b258dc5f105d5 0x21540644b29833a 0x2cfe1bf833690ab 0x332571c0a915c5)))) (q (q (q (w 0xe0409a833d143a 0x2d2e5aa86088703 0x27c00f807901bd 0x162c1e7833b075a) (w 0x192c32986270c1e 0xe4423b8309091a 0x2d441d640df8642 0xe4419083090952)) (q (w 0x106c1d4433b88ee 0x2d462f3853c969b 0x8f4043868104e1 0x2d5630e8a4c8d03) (w 0xd525abc7e706a9 0x1c941aa47df8fbe 0x16e02a805a8e4b 0x255a4bac01d12e9))) (q (q (w 0x26bc45b4957852e 0x166e124859a916f 0x2bca0d7c4c9035d 0x151c5754af385fe) (w 0x2bc600c8af095d7 0x214a17fc2ff161d 0x152c419401b8036 0x214e1b68b529067)) (q (w 0x37a52ac2fb14a9 0x3434340df8a8e 0x1dde3bb89ba8d0f 0xc324ddc3851621) (w 0x1fc2cd430d9512 0xe0601183808b37 0x22fa343c3190d0d 0x844dd48bf82ea))))) (q (q (q (q (w 0x2a2602b85129377 0x41220cc0eb0831 0x29a42544b0f81d6 0x11dc2a4819d12e6) (w 0x16e44d3848c94d3 0x17842f1864d0b12 0x8f42a4819d04e2 0x20ba4d3c17708ee)) (q (w 0xe9c15c85090aee 0x209c11081371432 0x13f41c58366874f 0x10407583550892) (w 0x93c3f189030516 0x3ac18d83549623 0x93c58887e30516 0x292a1d3c3a7101e))) (q (q (w 0x206447087550316 0xfb423843a7874e 0x2c460b6857e8fc7 0x2d4e0a7803d020d) (w 0x7a25b0c0eb0515 0x211c4624b6383aa 0x211c34286fa96cf 0x2da601080cc8df7)) (q (w 0x10a41d84b6b826a 0x2dbe18e866a96db 0x22fa5b8cabf04c5 0x3bc07f48bf8612) (w 0xe325b9c2ed05ae 0x2dd62b882f3027e 0xbb45b989e5020d 0x1d843b989ff16ea)))) (q (q (q (w 0x2dc4005824d04b2 0xb24146425981e2 0x1d86166828885db 0x3c412c8abf04b9) (w 0x279603f8a2a84b3 0x972515c0870755 0x29442b34abf849a 0xfcc203832a94a3)) (q (w 0x2dce154875696e3 0x148a5bac2a90ea1 0x237c35845238442 0x8f44b74b77826e) (w 0x2dde5bb82ea96f3 0x2dee3a882210ded 0x1e825bec2a90e95 0x2dcc3d44b7f8552))) (q (q (w 0x13a44154b73905e 0x1d425c0c817104a 0x28324f6c70f13da 0x14ac1364a0d87de) (w 0x187c4624b838a72 0x158c34786890bba 0x9aa5c2c0870852 0x98a135c2730a5e)) (q (w 0x225c4914273811e 0x2e2659487c6970f 0x2b025c5c10d0191 0x2d5a165cb210596) (w 0x15bc3f34ac194a2 0xdfc45e437586ea 0x10a446a89528fcf 0x23560bb81be917b))))))) (q (q (q (q (q (q (w 0x9aa590c18113c5 0x4e42c24b8d833a 0x2e460c6899e971f 0x164e01585930b01) (w 0x158a5c9c12105e5 0x13a41d48905920a 0x2c4430a4b958612 0x9c59b8b389623)) (q (w 0xbba59bc1370442 0x6c13842ef8296 0x2e660228104972f 0x5ea5cdc3210795) (w 0x22f2000c0010b7e 0x614595417b89d2 0x22f62c186048b7f 0x2cfa5cec3030689))) (q (q (w 0xc2449c4b9f8642 0x20ac44386ee9273 0x20aa5d0c2a9054e 0x93c13c4ba38552) (w 0x240c0c0886484f3 0x11343704ba586ea 0x2a725d3c4510876 0x2ea6378844f087a)) (q (w 0x11444154bab8fea 0x28aa5d6c7f30dde 0x2b6e296808715b6 0x1fc25d7c2a70dd5) (w 0xfac4014bb191c2 0x1b925d9c82b101e 0x2ed61f5844b054e 0x2ede15288a90e65)))) (q (q (q (w 0x1f7a5dcc9550919 0x15a45ddc447086e 0x20545d887c6977b 0x21be43782569763) (w 0x1efc3f488e10ff5 0x176c2c58976977f 0x238412b87cb0f82 0x5dc296852f010e)) (q (w 0x2f0e1cf84189783 0x95a5e2cbc11031 0x14bc0bb84e910a2 0x28e41ec48518a56) (w 0xa7432a83330ba2 0x5dc29584e90916 0x4fc16788a29473 0x1b8c17c82f1029e))) (q (q (w 0x95c4ce8083041e 0x5dc29785dd0ba2 0x20c61f188309147 0xee403c8303119d) (w 0x233e295852f076e 0x2f1e26784cd0dfd 0x2f2626784c70e15 0x188442689010911)) (q (w 0x14ac38589390612 0x25fa5e5c6ff0a5a 0x19dc4bfc9390612 0x1c1437f87130e16) (w 0x28aa33bc52d0a56 0x14bc043886f0a5a 0x241648289768e17 0xeda5e6c84d0911))))) (q (q (q (q (w 0x11343ef43b795ea 0x23cc3774af58876 0x253a479c0790106 0xdd41aa494f810e) (w 0x15a44e88a51179f 0xccc12782910666 0x10fc5ab4bd18522 0x15a43798bd394a2)) (q (w 0x2f5e14d833297ab 0x10fc16e8bd98db2 0x29442b486390ae6 0x10dc3704bdb8f52) (w 0x15a452888eb17bb 0xdd44e8835497bf 0x1bc415486d897c3 0xc6c24e47898f12))) (q (q (w 0xc641df431b831e 0xe9c3e54be38132 0xe9e15487130fea 0x29ea18dc4fd0635) (w 0x1c7253dc333116e 0x2f9646e87a70566 0x2f9e3b8854b1005 0x2fa636a854b0dc9)) (q (w 0x11c0f4836513f1 0x27e6043885086cb 0x1be43b687690ec6 0x5dc274848a97d7) (w 0x41c20a80ee97db 0xacc41740ef81fe 0x22e41994bef8e6e 0x2f4c2b44bf1853a)))) (q (q (q (w 0x2f561538bd497e7 0xd525fac7a9130e 0xdd42b48355887e 0x1d6c2a5879a97ef) (w 0x2fee5f482a717f3 0xdfc49c88c30a39 0x1bb436e86e70dc6 0x25fc3cc48c38dd2)) (q (w 0x230c153879f0f26 0x15341f2856f0a12 0x14ac2678a2115be 0x230e2b384e10a5a) (w 0x2ff636a85490dd5 0x2ffe3ad85490f41 0x2fec4618bfd054e 0x29442b484fb06aa))) (q (q (w 0xaa45fc435586ea 0x10a45ca48c397ce 0x3006296852917f3 0x1c925bfcb7f1041) (w 0x2d5a601c6d1087e 0xdd40a04c05886e 0x1761ba805c8283 0x2362481c3751205)) (q (w 0xdd40a248d986ea 0x24761ba891c828b 0x239a471c37511c5 0xdd447a48e786ea) (w 0xb8e1ba82e291eb 0x19d2463c375118d 0xdd4348467586ea 0x25ae1ba896a8d23)))))) (q (q (q (q (q (w 0x243a537c37514dd 0xdd4518490f86ea 0x11761ba845c9463 0x116a59ec3751679) (w 0xdd459d445b86ea 0x27161ba89c49677 0x1de207ac37501e9 0xdd44ff477986ea)) (q (w 0x26fe1ba89be93ff 0x117a165c3750595 0x1bd21bac46d0822 0x2082208c9c113aa) (w 0x152c3b349c18a8e 0x27561f283f70ff2 0x1cba3b2c5470ec9 0x200a397c7290a8e))) (q (q (w 0x152c3ff49c19382 0x152c3fe4c078eda 0x15243b2476b8ed6 0x1fec2a388128ecb) (w 0x20242a387f88ffb 0x1c342a387069027 0x30262a387fe8e1b 0x302e3b4854b0ff5)) (q (w 0x30363ae854b0f7d 0x303e37285470dd5 0x1f0c608c8770915 0x213e427852b0f96) (w 0x304e3cd85470f41 0x18e23b2c7650ed5 0x15944e0476b889a 0x1ff40bb848b09c2)))) (q (q (q (w 0x15243f74c158a56 0x15243b84c178ec6 0x10044094c199042 0x151c3f4481387de) (w 0x15243b347ef8fde 0x30762b48be69837 0xb7413b878d0515 0x15b43348a16983f)) (q (w 0x28745054a178cc6 0x9c1e383c3019a 0xf1e2a388048787 0x6c43c684af1225) (w 0x23f4486828b04ea 0x1e6438e824f05ba 0x157c15482b314f6 0x282c533848a921b))) (q (q (w 0x206c414817709d2 0x10941f2831f113a 0x20142a488230a56 0x11b2489c7730a96) (w 0x21343208953116a 0x4dc49c86210c3e 0x299e1e38822943b 0x23062ab88491182)) (q (w 0x1f32610c10d0199 0x1fdc47d881b17f2 0x20125fcc52d0a52 0x23841e187f707ca) (w 0x1f34414881b166e 0x15c21e1c1370e2a 0x93c16e82750966 0x1c3a611c2910666))))) (q (q (q (q (w 0x308c1e14c259762 0x153c2678883099a 0x221c5fd4c278aa2 0x154417483e51186) (w 0x13845314c29984e 0x21c4b985670bb2 0x1d743e587c302ee 0x1bfe29586ff0f7a)) (q (w 0x198c28486691089 0x4dc11080270ade 0x294421f87028cc7 0x1c4c38286cf1796) (w 0xaa415386ff0cc6 0x133c44184cd0786 0x30a461385510a9e 0x220c2668c29184a))) (q (q (w 0x1cda1e1c54f099e 0xaa4152882f09f6 0x1f2c27d872094c7 0x1c4c27d86f49797) (w 0xaa41528bcb0cc6 0xa9427d87308cc7 0x298c3318b75104e 0x198e2a7825109a6)) (q (w 0x21341d5841b1829 0x95c2ed85d90b16 0x1ff404382a902ee 0xfbc1fd87ef0e1a) (w 0x198c2a8852d0a5e 0x151c5bf4a638786 0xba415488871006 0x198c53184da96eb)))) (q (q (q (w 0x20ba331c3c30a9e 0x23043fb8bf9143a 0x206c41487cd06fe 0x2a441e1852d1046) (w 0x23062a7866309ae 0xf941538b75181d 0x2f4250ec3c30aa2 0x1c841aa8a6385ba)) (q (w 0x153c33184d70f96 0xba446082a50552 0x305a1aac2910666 0x2dd6148833314c6) (w 0x256440e89531029 0x188430f884d0c82 0x138420d8b751456 0x4dc29685670ad2))) (q (q (w 0x28743318a910786 0x30621aac3551182 0xa4419983551362 0xd5646083c30552) (w 0x29442b4843f0c8d 0x203a323c6e30787 0xdce5818373110e 0x198e408844b0de5)) (q (w 0x220c2668c230dfd 0xaa415383730a9e 0x2f2c26d46ff86aa 0x198c2a886ff1026) (w 0xa941aa82a70ad2 0x1b72331c54f0552 0x198c26b87c10896 0x15a415383550a9e)))))))) (q (q (q (q (q (q (q (w 0x1fac22586e28cc7 0x207621f8bce8dff 0x2b4439748c18cc2 0x202250ec88309f6) (w 0x2eba568c80712a6 0x2b445da844b0a8e 0x213450e88c11092 0x1bfc515870b0c42)) (q (w 0x15a4270841b0cc6 0x1544296856714a2 0xaa415282a706e6 0x308c461437386aa) (w 0x20bc5d983c11382 0x15442a782a906e6 0xf1a1aac35505d2 0xdce408882307d6))) (q (q (w 0xacc19989030e41 0x57444387cb053a 0x2a0c17882e500da 0x2fc1f28c0d05a6) (w 0x1f341aa87930aa2 0x2144427825682bb 0x5dc0ae87bd010e 0x14bc5e387c70f86)) (q (w 0x198e2a784cd1106 0x302c3748ac917ad 0x1a645f446ff8f3e 0x70c041820f0db2) (w 0x19542ee85d104ae 0x14bc01381770916 0x1bfc38187c38a56 0x221c270843b16ae)))) (q (q (q (w 0x2fc2b38a510ad2 0x213e0138a388dff 0x1c54414881b1226 0x133c1aa87a9105e) (w 0x2f9a460c8830a9e 0x2432489c7a710e2 0x230a486c54f10e2 0xa74199890d1172)) (q (w 0xe8c05f88c11226 0x198c2a883e50dfe 0xd54267888308c2 0x23843fb48c18a9e) (w 0x6a486c7151036 0x6fc3b182231562 0x174445182430386 0x122c32a85dd0b1a))) (q (q (w 0x1f3c3d587ed02ee 0x1ba20e1c52b0f32 0x18942c6893f103a 0x70c04388e11456) (w 0xd5429680271762 0x118433188c1099a 0x1384528854f1106 0x1eae2b4841b0ace)) (q (w 0x14ac5e4897f0e09 0x13843d584cf0a5a 0x1184331854f0ace 0x13a40e147ab9182) (w 0x24f20e1c7ed0fea 0xccc2c682cd1726 0x25dc3cf829d0c4a 0x70c0438bc1178a))))) (q (q (q (q (w 0x118429680271762 0x230448687ab0cee 0x133c23083550cc6 0x70e2a784cd1106) (w 0x198e3cf88711815 0x1eae2a883fb02b9 0x228e3c988e90f99 0x21ba460c54f09a6)) (q (w 0x1c3404383ab02ee 0x14b429787ef0ffa 0x1c341f784da8e1b 0x15a420d85510a9e) (w 0x1ff426b88a28ffb 0xd542a787ab1182 0x1d923fec1c308c2 0x303c14d83331592))) (q (q (w 0x2fc1f288871826 0x1c2a451c3550aa2 0x1c543fb873702e6 0x23065ed8bfe8e17) (w 0x2a4427d88e90e15 0x24e2385c5690836 0x1fdc49fc9531196 0x1c2c47488231036)) (q (w 0x159c270852d0ffa 0xd540e188c11146 0x1f3426b87148e17 0x134c214870c8ffb) (w 0x20bc3fb84d707de 0x70c2a8854f0f9a 0x1b7459e87209147 0x152415a82b30eba)))) (q (q (q (w 0x1d763c987c50f96 0x270421484d70e19 0x1d741f784d30fde 0xd542a8854f1146) (w 0x11843d5870b0386 0x1d7659d8a6e8e1b 0xad42a486f30ee6 0x1ea4417882317de)) (q (w 0x304c5f889c08f57 0x15c410381b08f8b 0x93c16e867b04ea 0xbc23f7cbff14f6) (w 0xa7419982cd148e 0xd543d587ef1832 0xd543d587ef10e2 0x1e640bd87a08fdf))) (q (q (w 0x5ee3d1879f0f4e 0xad419982cb17f9 0x5ec4388c19053a 0x1f1444a85291522) (w 0x1c2c38687ab0fde 0x24320bdc1c306aa 0x70e40887cd1606 0xd5458186ff02b9)) (q (w 0x153c2668883099e 0x18e42a5895e82bb 0x10dc3818bbf0f86 0x13840ae840911d6) (w 0x15442b38a510ad2 0x133c26681c30cc6 0x153c1aa888302f6 0x213c407415d817e)))))) (q (q (q (q (q (w 0x1c2440588070f82 0x15444ea8b030f3a 0x133c44184cd06aa 0x1e7a165c17b0a9e) (w 0x198e3d3879913f2 0x1fd237fcbeb17cd 0x1bfa385c81911c2 0x2ec42a5866310e2)) (q (w 0x5741658677177e 0x220c26681c306aa 0x5760bd854f099e 0x201c3e088e10fd5) (w 0x5744b888950e12 0x153c2678883099a 0x21c43b2415d82f6 0xdcc1aa8c130387))) (q (q (w 0xb2e2a8817b02ba 0x1524331c8710ecd 0xb2c4b8879d1012 0xd540bd815d06e6) (w 0x152c3b1415d8aa2 0x2fc4489417b8fd2 0x30043e642cb85d2 0x206c3fb88291022)) (q (w 0x2a2402e4355905e 0x19de15489c086e7 0x20b237fc4291209 0xe743ef470d82ba) (w 0x15b439988cf09fe 0x57415382a5175a 0x1f7a3d0c55f0746 0x1eae12782dd16c2)))) (q (q (q (w 0x15b4399833309fe 0x1bbc5d682a50522 0x1dbc2af815d054e 0x5743d288010a96) (w 0x2bd441847c38746 0x241c3d047c58736 0x9443d287c5102e 0x1c343e183e302ba)) (q (w 0x11362268bce8f43 0x1e860ae87a10e21 0x4dc110837f142d 0xa9c5d68825004e) (w 0x5743d2880d0f92 0x1c443d0855f0746 0x113c3ef47a182ba 0x2e8c3d247c3887a))) (q (q (w 0x1e863d0815d0fdf 0x1dd2404c24f0a89 0xc541df4831956e 0x213e27487a2862b) (w 0x207a451c2a90e25 0x1f7a460c76f0a92 0x1bbc467c453087e 0x24361538bb7120b)) (q (w 0x574489c2a91056 0x162c4768a2a92bf 0x257c48382570bb6 0x1fcc04382a91056) (w 0x14b429787110f4a 0x1e863d0815d04a2 0x22a440ec4531039 0xa9c47586ee9153))))) (q (q (q (q (w 0x1e943d0815d12ff 0x5743d28ba302ba 0x275657a85688f43 0x79433d49f982ba) (w 0xacc24a83330e66 0x120448a84c9053a 0x106c5a9805c892b 0x247c47e856301d2)) (q (w 0x1bbc19987330d12 0xa7415980790c9e 0x2e04428848b056a 0x14a424a8817120e) (w 0x20ac41682510a56 0x151c40f882502ba 0x574400854b0ede 0x285e2278be2892b))) (q (q (w 0x1bbc199867f0fbe 0x152c3b782b5053a 0x2fc0ae840b1002 0x1e844fc882b092a) (w 0x14ac608440b82ba 0x241c12b85d9109a 0x14bc3e288f3102e 0x12561f1815d04a2)) (q (w 0xad41dd80990ddd 0x106c18a43138626 0x122c32786890ac6 0x241c5c0885100f2) (w 0x14ac2948313102e 0x20940ae882b04a2 0x1fcc1cd83e3092a 0x1f0c4d1431382ba)))) (q (q (q (w 0xad4377831d0132 0xc4c4fc882b017e 0xc560ae87f30816 0x128c28484c3103d) (w 0x282c28e8193063e 0x17443078669037e 0x122c32a86530c9e 0x205c4838b8109ba)) (q (w 0x1f241bf80270a56 0xc4c4fc8251062a 0x57440687f30816 0x1bba189c15d104a) (w 0x1dec399843f0562 0xc562b4856709f6 0x2b0c26489031181 0x158c2708317093a))) (q (q (w 0xa7415a83330dde 0x95c0b4815d0a52 0xacc2ee86890e66 0x10a44bb86250c3e) (w 0x14b429783151056 0x20aa18bc08702ba 0x21344bb8a2b132e 0x95c2ed85d90b16)) (q (w 0x14bc18b8817120e 0x1e84128852d0a56 0x200218bc08702ba 0x282c18f83c907ba) (w 0x188404f85a5104a 0x20ac214897715b6 0x9c4708817062a 0x21c18b87c9081a))))))) (q (q (q (q (q (q (w 0x14b440683130746 0x2d5a189c15d017e 0xc5e2b48a510876 0x15a21e4c52b17d9) (w 0xc5441543e3903a 0x21c43b7440b82ba 0x2da24ac15d0a96 0x15241f4881f0652)) (q (w 0xb4c470876f0f92 0x200422185730fe6 0x2fc4158817092a 0x1e84386840b02ba) (w 0xa7419943138626 0xc4a205c2cd07d3 0x1c443d0870d17e2 0x10fc2b4431382ba))) (q (q (w 0xa6c4e286f28887 0x1e3413e44958f1e 0xccc16e824f0516 0x152c3b781ab0522) (w 0x1c3418980bf1002 0x1f7a24ec15d0f4a 0xccc2b684ff0832 0xa443778bad0e66)) (q (w 0x128e41582a7054a 0x1e941d1849d0736 0x3b4251449d82ba 0x5741d1881f0a8e) (w 0xaa40ae87a5093a 0x2eaa076c15d0f4a 0x9f224ec3a3174e 0x41a251c2dd049e)))) (q (q (q (w 0x7a40ea845d0f86 0x8bc04c8181008a 0xacc37783330e66 0x27e441582b5053a) (w 0x3b6076815d0626 0x2732261c1ab0395 0xacc1998733045e 0x1bbc22e87a1853a)) (q (w 0x1e9418a882b056a 0x132c24089b312be 0x1f7a3e1c15d0626 0x8c45d280eb09fe) (w 0xb7412789030516 0xa4437787330666 0x20ac18982a7054a 0x21460ae87c58552))) (q (q (w 0x3a414681e30ad9 0x74c0e781fd00ba 0x6042688035115e 0xcdc04f8a1a806b) (w 0x18842c685a5129e 0xdfc49c83090c4a 0x233c01a87c9081a 0x20343f980bf104a)) (q (w 0xa4419982a70dde 0x22ba01ac2a50e66 0x12220e7c8f509a2 0x95c0b4886509c2) (w 0x189431085dd109a 0x73c3e489390612 0xccc01a88f50462 0xa9414886ef0e66))))) (q (q (q (q (w 0x14b4295852f054e 0x1f0c40b80870626 0x152c40082a91056 0x1fcc3d288510ede) (w 0xd60ae870d01da 0xa643778b470e65 0xb344df83330536 0xd42f5857305ae)) (q (w 0xd60ae83130e1a 0x15243b787c50e19 0x3b60ae8035103e 0x1dbc07688710f49) (w 0x57401a881f0a92 0xaa43fa40358e1a 0xaa451340ed8f32 0x73c41887a6839f))) (q (q (w 0xa9c14886d6839f 0x9440e7440d97b2 0x5744bf87a4839f 0x13460ae87ef006a) (w 0x58e2628163097d 0xccc475829b0ddd 0x13164168573059a 0x1e8415a81530ddd)) (q (w 0x20b418984c51056 0xd6268803502ba 0x1ada0aec9ab1205 0xf8c355431391be) (w 0x2f543d444c5854e 0xd061a0832689a3 0xc9a297c52b1485 0x1554386c4cf09ae)))) (q (q (q (w 0xf761f980b507ba 0xc4a3d0c52d1071 0x88442247c3806a 0x1fbe0a480e28f8b) (w 0x6b4418c0b300b9 0xb8e171827504ee 0x2fd241cc0350989 0x1fba428c54f1846)) (q (w 0x93c171808d005e 0xefa171ca7b0f12 0x106c10780910d0e 0x158c293878917ca) (w 0x193c1ff86890cd2 0x30041e484e90f32 0x1e4c1bf8bdb0f4e 0x1bf43ce879f0f46))) (q (q (w 0x131c26688510d6e 0xf2601a85290a9e 0x1f0a294c9411071 0x250435b47ef9282) (w 0x1afc2a386c490a3 0xa9427d872e90cb 0x15442a7840709b6 0x304c33b803510ca)) (q (w 0x19da294c5290cef 0x19dc42885290fde 0x20e21e4c0350792 0x19de3e185299276) (w 0x14a433b840505c5 0x1ada171cbf50792 0xf2401a82e31276 0xb8c49d886485c7)))))) (q (q (q (q (q (w 0xf244b883c9006a 0xa44531804c85c7 0x212460982a91382 0xaa426286ca8793) (w 0xf241ee80350d6e 0xcca171cbf505c6 0xa94148873302ba 0xa9c37788cf011a)) (q (w 0xf265d180350d92 0xeba1eec51102c5 0x14b429584891196 0xb8c1e487a4875f) (w 0xf2647683a885c7 0x14bc18486530b16 0x14b444189ef0d86 0x1af435c8313006a))) (q (q (w 0x1afc2a883e507de 0x1acc2a4854b0d8a 0x152c38344c5806a 0xf8c5fd45298df2) (w 0x4a417546779186 0x1f0e21f8a988e5f 0x664012872f12e9 0x6f44ce833704d2)) (q (w 0x194c2fb85d10c1e 0x884184852f0caa 0x19da134c37f02ee 0x131617184c51282) (w 0x123233bc9cb0831 0x211c32683ad04aa 0x131212ac52d0a56 0x152c35f44c59092)))) (q (q (q (w 0x52402e46bf8d66 0x1acc2a486c48e5f 0x13143b289410d8b 0x1f7a262c2e3006a) (w 0xc245ac476589fa 0xc7c19487c906fe 0x13fc3ef839f07ae 0x2a7a1ebc52b09c2)) (q (w 0x282403247ef811a 0x18d401480491576 0xbf430286030b2a 0x182431f8337067e) (w 0xf5c3e14029806a 0x205c024c5670ad2 0x1bbc39987f3121a 0xa9c1528ba11056))) (q (q (w 0x152440f87a50552 0xb8c3b7854b1002 0x2bd41db43d7898a 0x2eec3f145958736) (w 0x1f0e2b78511028a 0x1bba41cc56f17e9 0xd6c3ef8439056a 0x14440a284750fc6)) (q (w 0x20343e1882b1072 0x207c2a5880107ae 0x1b24171876f0a92 0x5162628bf5006a) (w 0xf5e26289130f49 0xdfc13482550051 0x2094184854b0a92 0x1f2440683d7102e))))) (w 0xf9c1f883ed0fe6 0x1dbc2a58801028a 0xb8c26286c90f4a 0x29806a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163423802844818829280737902598),(11,23576710020819458187198473),(13,193138595433869481400909053968),(20,12885876789),(21,1188989885655154697),(22,1188989886728896521),(26,7986389017),(31,296760788041313190440128925168626721603729),(36,344406966077630530943648357816780452536405),(38,16711630906),(41,14942214005766452543494),(45,102816283893919),(46,11678236816),(50,1585320401456734217),(52,106113610686605),(59,130869245464505973024653331),(86,103374594995273491332653087),(87,10256777031044749778962),(88,10256777044239291965458),(91,9408812373322172383384),(105,53198971810228306418278551),(111,534836342184368728903346888740),(112,7969817686545936883848),(118,1135023667215499317),(119,6862909458232288379020),(121,1585320400517308437),(122,7121267468501817540761),(137,126940679326662691903455254),(157,292183168932578180672694435848),(160,123706736386205),(171,1044961022799323302),(174,66497819985342022083092628),(175,1008911880453062808),(177,8781690634858845773990),(181,10920720214357323309064),(189,963886880704618580),(190,247607957051759258753852129286),(193,9187509969790659010726),(209,10846928735012546469922),(210,10847144907794660253730),(215,8523427204579471048872),(217,8560320674582800662677),(221,77078208348276113032978601),(222,10920927384338698674214),(225,1148544363179548791),(229,127555161366694),(231,138551351525429),(253,20771479616322655426023469252228661254),(261,17114194087),(264,402907283746125264517656243943563952521224),(283,797232803100295327),(289,11363649242107258019859),(300,869294795788623926),(307,1072075116632156291904443719688),(309,1396149973036613654),(313,99516809453721),(316,102816619479190),(351,13208377720165357772847),(352,119686534117683002794442758),(353,9187527986383426224180),(354,193137991266184144307630505990),(357,9408974502358665846837),(364,102816619552937),(365,842273747578904733),(370,17114259615),(374,869297544165146778),(375,869299193499590809),(382,179227241136199),(383,767547912445664102907740626960),(390,462800636086621578477483275710846665359366),(391,1459221260487196741),(393,1135012669414613016),(394,139104865787957),(395,17047724245),(397,127558718431405),(401,179226167279687),(402,179227241021511),(403,15436677319),(405,14362935495),(406,15436792007),(407,240188780772717486579109855257),(409,1523770),(413,292184982837838984368496099348),(416,8597218684474540744854),(424,15053020595190753755202),(426,76776087731485976779358327),(427,136904701550793),(434,7563957798874498990237),(440,123159329734856),(441,131407075983518),(442,871615572245220233130392420382),(445,12148088980),(446,76171514163677233965932569),(448,3578997151557035933713),(449,12148088853),(451,12396716473473078755344),(454,131403519107230),(466,13134536690778379681813),(467,2810182487696561487142997516306254827893465113),(471,35969528085169284814766100),(473,8560320693827207323812),(475,120960776315090),(481,139102449279060),(483,139652338999399),(484,1531362967231807556),(492,106115422937254),(493,972895731307823254),(494,77077544414125838975705254),(497,2072733),(500,12483272757),(517,1148524020670373941),(518,105565599793205),(520,1026915284315185189),(524,990912328639144093),(526,1531277205727518740),(528,3991994022093142498183660141172383771250524166),(530,136903627808966),(531,123314344747336099095494722),(545,16980336797),(550,139103053758677),(557,140200686002345),(558,106114550341789),(559,1576312102422495262),(562,250093207596888775321025060889),(564,13134568224770857803817),(567,119989614136321549866778630),(572,250093812170447533426222448646),(579,3791280509492834387040904761724564253096222726),(586,9371815286439398416437),(587,1121526065091354788),(590,121510330073116),(593,1148520721598955670),(605,77077544292515455434113174),(608,8560329705973257519272),(609,1044962119425327273),(616,139654956843061),(625,11437512782895235981337),(629,12953452577),(637,16980418733),(643,138554371711148),(646,1333091880732483592),(649,16040902830),(650,17047609518),(651,34155954888303855178162196),(657,279807698323392388059248271392),(660,963870387090677800),(663,13134617764367899893796),(670,15938536383717355175986),(683,136903493492905),(698,13208400238163494576175),(700,1751936541212688390),(701,235235811468300818334424907782),(702,1531291499445788692),(703,1787965338231652358),(704,14610172612439680614406),(705,1842008533760098310),(706,15089787958356128956422),(707,2892119),(708,3481897),(709,3514709),(710,3547417),(713,193140408490507962174721302534),(714,1139547059663855829),(715,14351918195407746891782),(716,14462598659850004201478),(717,15237393441090730926099),(718,14794640053176776130566),(719,15385134061506068627506),(720,129665264115498192266797076),(721,15532708014095745040434),(722,3481929),(723,3219733),(725,10293634499191645536262),(728,10367579129515149434912),(730,3514649),(731,3449113),(732,3481959),(733,136904768757961),(734,124259512541362),(735,12148088985),(736,3252519),(738,3350823),(741,3449129),(742,16020112000496532172603412),(743,102816485318825),(744,3547433),(745,11252865191024542220294),(747,250080512621206049824081870856),(750,3547445),(751,292170473846215003929512673288),(755,3547447),(756,279798025256529416402686427142),(757,140203236270255),(763,3547457),(764,3219821),(765,10330604558978157584404),(766,3252549),(769,3252551),(773,3449161),(774,3481969),(775,3514697),(777,14499618272979467206722),(778,14610298737421724516418),(779,1040435979809530006),(782,2793753),(783,3449173),(785,9187455939787927240776),(787,3383639),(789,12138489076939800231958),(790,3800421132487614578713),(791,3514711),(793,12544348973407935283268),(796,119860459208768),(802,3514721),(803,139102448680988),(806,3416421),(807,3449189),(808,1715930838434857028),(811,292188005484523999757662289990),(813,11437512784544503603222),(815,32069816148638473915791608779144110088),(816,8412471988114417819676),(817,1148541063234584630),(821,990909029164671124),(822,64382015229984645896634504),(825,15237560108916392214578),(826,7121285482900595490973),(827,66196437098680154139631764),(828,7674638261117061832844),(829,140200283398314),(830,2393574425531799634104970014957638),(831,986394433817075869),(832,292179540974397115527594188822),(833,107606942218116409841975316),(834,3416445),(835,1135024217307611309),(840,97318390276254),(844,140200686051504),(848,564532698138107373520033136656),(863,963870386016935960),(866,1035927980054863896),(880,119860458913820),(893,15385147566806989971476),(895,37783433354953238615048212),(897,119860459012136),(901,623990696393527666154492207129),(902,136904835653801),(914,119860459044908),(919,783714856452989081),(930,119860459110452),(940,51513264203524986388969750141889331220),(942,106115154419869),(944,1148524020402372778),(946,1117023015085490349),(949,9335047916675745185856),(955,17114341520),(956,97318457319579),(957,1139547061073256666),(958,29319919527918515348176964),(960,104466155479194),(963,15385039467769938346004),(964,138551351279669),(965,12544348967910376710164),(966,117658147291287),(971,84628386370172851560062996),(976,12544321954009664102473),(981,9408956482462196097181),(984,1603340847750127651),(993,77078356169953623202783385),(994,111225344864155832655814697),(1000,102266125385793),(1005,14631403632),(1007,16644784332),(1011,13171484234766650777648),(1015,7231902889800170152072),(1022,1144051210186719272),(1028,124258908332215),(1033,9187514495932153389152),(1038,16980353181),(1048,824254399589310608),(1049,103374594981762692249214998),(1050,13577312605488040771629),(1051,12617964804669589348377),(1053,13134644792563942072356),(1054,71333670855769177309012108),(1055,3416373),(1056,262470492037476332791580999686),(1057,864796144299327633),(1058,13577312605487772540976),(1059,3416405),(1060,16711999657),(1061,120410953269398),(1062,3481957),(1063,864759855247564864),(1065,2150175607069896720337866078683142),(1066,1445673074249875476),(1067,3383607),(1068,255035295425001064963810598944),(1069,3383655),(1070,2941285),(1071,16711852185),(1072,106115422937264),(1073,309519165776233375328737984532),(1075,12148088989),(1076,136904298799273),(1077,959366238378950813),(1078,31133492715770148257153030),(1079,1535756613347213332),(1080,17114341559),(1081,11806353092076257017881),(1082,32644723786275776908001300),(1083,2072685),(1084,3449175),(1085,104465887043734),(1086,1661896990164615260),(1087,99516809191489),(1088,1445708812874547232),(1089,16711999717),(1090,2089023),(1091,16980287645),(1092,13134590743870720811049),(1093,963870937517965464),(1094,2150158270771006118235229424582662),(1095,292172589650934328110566522900),(1096,9187519006128649715880),(1097,139102785282197),(1098,16711868629),(1099,2548009),(1100,10957897434779428896790),(1101,98967590248507),(1102,136904701681880),(1103,119310501748822),(1104,136904567431369),(1105,1134999469436608552),(1106,136904768561305),(1107,136903627710633),(1108,139103590260893),(1109,797230050293841964),(1110,7121258459103539544200),(1111,127554960040081),(1112,136902687924377),(1113,70126146939162904623366280),(1114,16979435613),(1115,105565600014461),(1116,17114341563),(1117,138550947717149),(1118,1472713364315717638),(1119,34155881083312061513310249),(1122,102770058275970783453151252),(1123,12819243169),(1124,869295345141883030),(1125,2924885),(1126,11437512784544503603238),(1127,139104865722525),(1128,140203706032311),(1129,1387138925356941332),(1130,10920927384338228887560),(1131,1062977070912282820),(1132,842270997658943632),(1133,102816283836479),(1134,138550008356917),(1136,3726625148993387438105),(1137,7010587004609315938448),(1138,106115422937238),(1139,140200686117008),(1140,17114644673),(1141,16980385949),(1142,2072669),(1143,193138595433891996649931333648),(1144,106115624198313),(1146,140200551866512),(1147,864776898751234107),(1148,1135009369000779821),(1149,16711753897),(1150,102816619552941),(1151,1040449725517078678),(1152,16980344941),(1153,842273747243344016),(1154,139104865722396),(1156,1477220814650114065),(1157,1603340847884836900),(1159,8523265057399155925136),(1160,1044961022799683753),(1162,1040457422299799716),(1163,116010624819348),(1164,12550840484),(1165,869299193029795985),(1166,2072787),(1167,106115422937242),(1168,10920936392636995239944),(1169,10920936392637465042980),(1170,1144031956787470359),(1171,11437445230550093021225),(1172,720662262378037393),(1173,12101573072442572193800),(1174,1603349094557589540),(1175,1044961022799585444),(1176,12483649703),(1177,11437512782895236112425),(1178,8707786537483153735837),(1179,106115624075313),(1181,16711950489),(1182,10330505466592283009044),(1183,267426182052122370021991555097),(1184,16711868569),(1185,12544240884268099248148),(1186,12544240881519320178708),(1187,140203370799303),(1188,13134590743870720876589),(1189,102762421346442267177754649),(1190,102762421346442267177951261),(1191,84628386424216047893815318),(1192,13134568224771998818340),(1193,13134568225872584286281),(1194,2924841),(1195,138550746554427),(1196,12987016787981905764384),(1197,84628386424220445135052825),(1198,1031423832416952468),(1200,1040435979809603753),(1201,16711753881),(1202,136904701575369),(1203,117110136520861),(1204,12986944727638283100185),(1205,106114751766686),(1206,108203214751036999385817126),(1207,11437373172956055093273),(1208,16711950551),(1209,11363649243207575085076),(1210,3763523139640452431888),(1211,12544348973407935283220),(1212,3023145),(1213,136904634474695),(1214,279803768724151291762180300820),(1216,32644723813298474989461524),(1217,32644797613773472068378665),(1218,139652272201852),(1219,139654889734197),(1220,139652809531549),(1221,139650460000321),(1222,140203169136814),(1223,139654955802683),(1224,12101501001654192971784),(1225,17047724257),(1226,16711852233),(1228,16711950537),(1229,32644797613767974040444964),(1230,10920927384338698674184),(1231,102816485245076),(1232,139654888595485),(1234,106115624181929),(1235,31133566426172603503026198),(1236,10330424393002091962376),(1237,8117346601489669456017),(1238,12618104424505784590406),(1239,12483272769),(1240,17114292407),(1242,13577312604388260913200),(1243,125352715067437),(1244,12618104419007823659030),(1245,34156139337704900969807889),(1246,7969961814378463568008),(1247,106114751733918),(1249,93701159931524692765458473),(1251,1531274456680013844),(1252,1062977070777835684),(1255,106114684551231),(1256,995415926924337330),(1257,11437445230550093045801),(1258,16980574421),(1259,2924887),(1260,106115691405456),(1261,102265051390005),(1262,1657456062095818800),(1263,279804977834523939713377796104),(1264,8707908163811694452905),(1265,1062946280693858461),(1266,1531274456545304595),(1267,881516070392514679996881862677),(1268,12953542768),(1269,140203706032315),(1270,1026919682362179621),(1271,8412471985915394564120),(1272,106115691372688),(1273,106115154411564),(1274,990887036516016281),(1275,107605761626495690282926100),(1277,6862981524623493202060),(1278,193138595433869481400573550608),(1279,140200685994141),(1280,1148524020133920928),(1281,13208400242012121243686),(1282,16040427691),(1283,126456052408487),(1285,99136086609449551411879961),(1286,75264155635161002522738824),(1287,102266662002753),(1288,1135009371148746817),(1289,51509978354137316664319504237193273360),(1290,34155733455309677091069977),(1291,118761551667357),(1292,279803768465896887926399508505),(1295,136904768676041),(1296,136904701567177),(1297,9298280527662651588680),(1298,107598567364772951415431204),(1300,2695465),(1301,12544200348022960726041),(1302,10920801280799883427865),(1303,10330613552982870097937),(1304,140200685969568),(1305,990910679572963476),(1306,136904567349449),(1307,1026920230842826780),(1309,13208332683067693391913),(1310,118780098020886115820675078),(1311,51343196109873635959484802685452058630),(1312,15238159087667168165958),(1313,13134536697925339783204),(1314,16040902833),(1316,1144041864204951750),(1317,12282405028),(1318,12544222866021097381913),(1319,3023201),(1320,2072781),(1321,2810137),(1322,2150185509078721673959301611405318),(1323,119860459126838),(1324,1008892082800304153),(1325,2089071),(1326,1914170036949188656),(1327,732945134816641655683791659016),(1328,13134568224772871004201),(1330,30528955996465789566951449),(1331,139653413519479),(1332,31133566412661804620914708),(1333,89463204114834492072730649),(1334,16980410540),(1335,106115154419872),(1336,89464679944441726964629529),(1337,14227767359),(1338,1603343596932341796),(1339,16644579382),(1340,2892105),(1342,279807093454676733519435530269),(1343,136904701649097),(1344,22064667280065436634521622),(1346,881516070392483148201413910548),(1347,12148121748),(1349,13023932792477858709526),(1350,12282405012),(1351,13208400238161615437859),(1352,16711983273),(1353,202317723697231),(1354,864785694038827049),(1355,17114710079),(1357,10330361344806667583505),(1358,138553096503420),(1360,12148048029),(1361,980472087565787576298069237766),(1362,990887036516016276),(1363,193520556802127),(1364,15369429173),(1365,14020088513050473889869),(1366,14020088513050473832525),(1367,1008905832333312028),(1368,10330613560679854186504),(1369,1531274456948449348),(1370,11437445230550361497641),(1371,105565196886075),(1372,125906229543085),(1374,12581165902560712269860),(1375,12550840468),(1376,17047724250),(1377,8707732492637753811089),(1378,37783433354953238614933524),(1379,1499317),(1381,106390084321065884673318929),(1382,27808430166968156451012616),(1383,100617461989524),(1384,881482829618542760213879627849),(1385,15369412756),(1386,5152177735525100379534804260659225),(1387,64987511328616117458698392),(1388,84627943648315082530856985),(1390,25692699239097478362071048),(1391,136904768757975),(1392,13134644785966536302633),(1393,84628386433217747979804692),(1394,12148121757),(1395,487303126865555190616567892737137098022928),(1396,1062975418154647701),(1397,15237506057473788264470),(1398,1769950941131726854),(1399,4169428086949006385193),(1400,215425143324316055107249823760),(1401,32039744327098153717481478),(1403,2941239),(1404,100066363900055),(1405,64987511328616117458632855),(1406,215418191336747967437795958792),(1407,1445717610175758384),(1408,30528955996469640005132313),(1409,16711950549),(1410,292172589650911815061104410632),(1411,15975209156996300570649),(1412,13171304057792448725017),(1413,1607835650211070020),(1414,2089190),(1415,8117553783565471350924),(1416,17614096554156082120614530692296097798),(1417,89464679944430731848351769),(1418,2810197),(1419,136904768676053),(1420,13134568225872584024105),(1421,1891547581784653856),(1422,1531362967366049812),(1423,106114214789265),(1424,1062946280693899421),(1425,34155881083312061513179161),(1426,84628386370166254490329113),(1427,1049464070926041191),(1428,3800421132487614603289),(1429,12148048025),(1430,99517748977817),(1431,292187098531859823111512309828),(1432,12618104422856248696902),(1433,99517749108905),(1434,2892087),(1435,279803768797938281252567457817),(1436,12987016787982039982112),(1439,12101573072442572193860),(1440,292183169190877664491053121606),(1441,12101528030949210136584),(1442,27808430157957108569636872),(1444,127554691580053),(1445,1481734860644696132),(1446,1531345375045763140),(1447,1711436585126092892),(1448,11474424317879643684914),(1450,10367507065323370291225),(1451,17047437516),(1452,32644723813294625893433412),(1453,103366957998189880329822233),(1454,170159296240658023963203384199825284284422),(1455,12618104419006816870422),(1456,986392784549593245),(1457,6899875013320668119180),(1458,15369412765),(1459,126041880303552395066245140),(1460,10330361346455935041553),(1461,10330613552982870114321),(1462,12544348973407935168532),(1463,1031445275242553492),(1464,136903761911961),(1465,139654889734324),(1467,792357794110791564582921420848),(1468,11437373172956055117849),(1469,810740296265924657),(1470,1008905280966885441),(1472,138555109965933),(1473,1396170314471628838),(1474,309521886043776930732528926745),(1475,11474338714848751591460),(1476,60450423515322563741163545),(1477,10330460425648139870228),(1478,11437445230550092947478),(1479,1012664271464551554390421651462),(1480,1031427131153162388),(1482,309521886228262389718572482633),(1483,421969742677092895998300686406304982515728),(1484,990887036314665108),(1485,103367511472574634396368969),(1486,8560226109437932273733),(1487,99136086636484344456749124),(1492,1135028616427438108),(1493,1135028610454421532),(1500,1337624621243465764),(1502,16980574433),(1505,990912328974688413),(1510,1914089222039158852),(1511,1786060),(1513,139654957080733),(1514,139654955802677),(1515,12482682909),(1518,9335065932722917834780),(1519,16980385820),(1520,995407680587129010),(1522,138551351410741),(1523,1135024766056366199),(1527,139654889570357),(1529,17047724189),(1531,16980213917),(1537,9335047908976411115548),(1538,1144053408674324684),(1539,117659958960240),(1540,117655731044455),(1541,1026938374999433316),(1542,963880283634851912),(1545,1035945574925262912),(1547,1035944474742546516),(1549,1008906380075917408),(1550,990909577980510327),(1551,9408803350728748187800),(1552,10330460425648139870216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194c2c588ed0f41 0x1c541848177091a 0x14ac40d87cd0fee 0x220c2a78849099a) (w 0x51601a86cd10be 0x1014203888306a9 0x1b3442f81450aa2 0x21c435f4145806a)) (q (w 0xf2212ac035028a 0x18cc36042698a5a 0x225435e852d12e2 0x194c2c582690d96) (w 0x27bc35c852f0612 0x1af42a784cf099a 0xd43618255112a 0x106c60e42559106))) (q (q (w 0x14bc329858b0752 0x14a40bd830902ee 0x13344388c0b181a 0x14b42af854f1092) (w 0x9540a2885f1106 0x5ec165814482f7 0x299a0a2c2551282 0x21c40bdc6cd1282)) (q (w 0x95601a81450d8a 0xfcc01a81c302f5 0xa42a8814504aa 0x5540a1805c828b) (w 0x70e0c7849a82f7 0x3d40e84255863a 0x51441641d18356 0xb2e014887104d3)))) (q (q (q (w 0x15a2171c1450629 0xd563778315919e 0x1dbc2a585951001 0x9a21e4c1450596) (w 0x12437743d78ae6 0x205c14c829b0e66 0x152c40087c3101a 0x1b2417182cb0ede)) (q (w 0x5141e487f3006a 0x9a41eb82cd0666 0xf9c2ca40498052 0xbe21e4c8010fe6) (w 0x25cc38883e7937e 0x14b41d686250bba 0x3ba23ac1450052 0x1e404486ef00d2))) (q (q (w 0xb5c16688e708ea 0x227c3e4830907ae 0x1dbc2a583c90092 0x5ec17188170596) (w 0x1b2401482690bd6 0xf5a01ac035028a 0x20b401a882b0816 0x3d201ac1450052)) (q (w 0x152453b40498356 0xa40a28035103e 0xd627f8bce8053 0xf9a034c43714ad) (w 0x96a07ac57305ae 0x113c3a24145801e 0x131c5244269887a 0x46400280da8597))))) (q (q (q (q (w 0x283c0e7875485c7 0x211c4f389428793 0x1bda1ebc3090c9a 0xab438b43e79146) (w 0x15fa205c8dd0eaa 0x2244e3447582de 0x24c54644c58856 0x80e10181b08a53)) (q (w 0x3fa297c27d0512 0x1b4208ec0ef023a 0x741e84595854e 0xc8436e40198032) (w 0x1ae609e80fe8c67 0x1cba35fc2950665 0x594254413d827a 0x1cbe127852e8d8b))) (q (q (w 0x1ae23d0c47715c1 0x105c1d046b981d2 0x105e21d876a8743 0x9823b5c18f0fdd) (w 0xc2439047c38322 0x2ac00d47e38e5a 0x2f32055c26d04de 0x15123f7c6210a62)) (q (w 0x124c2b3481f849a 0x106c58584689073 0x21462b3856909c2 0x2ae2432c8bd0649) (w 0x4a45c748a3849a 0x22f6049825c8253 0x6744b648c1849a 0x113621d844c9187)))) (q (q (q (w 0x982467c08d1731 0x4c1a348dd8316 0x237e0ce8a02868f 0x2242479c08f157d) (w 0x133445249078656 0x24360498a86914b 0x244e1848b4b066d 0x1c6a124c2490035)) (q (w 0x2f3a49cc735052e 0x2d8a1cec39d142e 0x1f9c51242298452 0x6923f3c4ed043e) (w 0x10fc467495f82ca 0xaac39a48cf81d6 0x265e55f89ae92ff 0x15aa12fc54104bd))) (q (q (w 0x114e22989a389fe 0x1cdc3c788cf16ae 0x1bcc3d482a50522 0x249a467c7a9054e) (w 0xa4c39b49b3970e 0x23cc131878f0316 0x24c56949c1811e 0x2afc14a878e938b)) (q (w 0x1d5c04989c10de6 0x261c467c7a9119e 0x272e04a89969383 0x1bca4e4c4d31391) (w 0x1d5c1578997011e 0x1ea4467882f1382 0x270641f8b66919f 0x17bc41f864d13ed)))))) (q (q (q (q (q (w 0x89a4e6c22105d6 0x274422a42278ba6 0x274620d89c08ba7 0x174e2b48a510ba5) (w 0x2c424f3c4ff0c71 0x27be043841d13ca 0x2cca4fbc43f1785 0x93414449f98496)) (q (w 0x285e5768a129413 0x8941c2888105d5 0x220604b86ce870b 0xbaa50dc5b71635) (w 0x294c065485590aa 0x215c50b4a1d9372 0xfbc2a84a178b8e 0x5160a28996944f))) (q (q (w 0x1bc251cc0970ddd 0x29261318a47812e 0x52529c1330b31 0x5a448c4a5786c2) (w 0x6140c586f494c7 0x298623b8a6094cf 0x2afa53bc1850e21 0x2e6a53dc919001e)) (q (w 0x21345124a838722 0x2a6601b80e29513 0x2a8254fc5171031 0x10446c4abb94ce) (w 0x62c4cf48d98202 0x2a7256dc0971593 0x9c0e04af596c2 0x2c6e0a081029623)))) (q (q (q (w 0x22065338881133d 0x297e2db85cb14bd 0xc2453887870b91 0x299e0928aa28f0f) (w 0x6fa538c02f00e5 0x285e00d8599142e 0x85450b847514cd 0x494099801b160a)) (q (w 0x11d65948820842b 0x15a452884370e89 0x241c1f5889c942f 0x1b84155872494cf) (w 0x2a8e2b48a51086e 0x1a2599c2a717bd 0x268a034c56914a2 0x2f742b449a3888e))) (q (q (w 0x2a8e4758aa29677 0x141227cc4f90e49 0x1fc0004b3d83b6 0x2544244868308f6) (w 0x49452940018612 0x4b4042885488f7 0x2d2412f815694a7 0x1e020abc4d5030e)) (q (w 0x97e125852f0f1a 0x1ccc1998a391721 0xbaa297c2af0ea6 0x3225a3c133044a) (w 0x9ba5a4c12d010a 0x25c55f4b4b95da 0xf2617483c896a7 0x196a466c0291199))))) (q (q (q (q (w 0x151c4b6465b8052 0xb6e12782da92db 0x1a02541c5471505 0x151c19d46818052) (w 0x230e2a588c28677 0x6ca447c029111d 0x47c17141b38312 0xb8e1808478823f)) (q (w 0x4ea180c4fb1545 0x15401f413b814e 0x1562a580aa807f 0xe12055c54911bd) (w 0xd4c01f41398272 0x1b242df8752807f 0x103436943858e22 0x1a0c1c98486881b))) (q (q (w 0x5bc423864d075a 0xc2456c87870b5e 0x28f423d416f810a 0x28e40bf899e875b) (w 0x2d4449344798e66 0x5fc550447b88ee 0xe7422283b6890f 0x2d7c4b7439d87ee)) (q (w 0x1e1e50d80cc8d07 0x2a442b86270d05 0x11f623e84a48d07 0x61e0c3809d159d) (w 0xe1e2cb8619070d 0xa5c15482ad0a5d 0x165e126886a8a5f 0x1d122c3c5871671)))) (q (q (q (w 0x2ca437546198876 0x285a375c6e50daa 0x61448c486b9666 0x224e4498abe91bf) (w 0x16410480b910f5 0x15a205cc24b1116 0x67c4774209889a 0x21ee136826f0342)) (q (w 0x1d52211c4231565 0xab447c4a17854e 0x285a49cc93911f3 0x81458d4a17855e) (w 0x150c5b0828f008a 0x23640824a1b81d6 0x12345ae848891b3 0x1c2251ec42305c6))) (q (q (w 0x1a744464aa390ce 0x2b6c3794ab38f5a 0xab415788850e6e 0x2b6604b88dc959f) (w 0x2b6e1b58b310fa5 0x262e56788851315 0x2da3b2c7650e65 0x18744e340b787d6)) (q (w 0x2ace3e98ab28c3b 0xc1b381e300e5 0x11241c58aa50022 0x1045b081410e8a) (w 0x1b4c12788fd1206 0xabc507840b0cf6 0x2c5454143678abe 0x42c5c54a83928a))))))) (q (q (q (q (q (q (w 0x2b6e1b68ada959f 0x1a440c08a571269 0x19e249ac0410062 0x10c3488b2106ba) (w 0x262c4428b728087 0x5a348c2e90abe 0x1074067845f1672 0x203a2cec59d0c6e)) (q (w 0x144a31bc6f10892 0xf4c13e498b840e 0xd0c25684b30a8a 0x23740088003068a) (w 0xddc2bb85130652 0x2032194c42b08da 0x8842ce4343977a 0x19142c585b5010e))) (q (q (w 0x1f2a2cec1370bb6 0x21a45488821153e 0x3dc49a48699092 0x28344c640438086) (w 0x1a444c9882e91bb 0x3ac5604935910a 0x174e12687810ba6 0x174c3c0cbd50ead)) (q (w 0x20bc15c83a3126a 0x1dcc15d878f0d22 0x263c3c742bb910a 0xe8c15c89350ba6) (w 0x174e4428691105e 0x29443c7824f17c1 0x174c3ab82910ad2 0xaec348882f0572)))) (q (q (q (w 0x7c5ce42bb910a 0x1a4604b8a8c8ba7 0xb7c2b784b106e5 0x15cc56f80b705c2) (w 0x2284533832686e7 0x249c57b8a3a926b 0x2e605c81b0931b 0x98410a81691501)) (q (w 0xc2456e807900fe 0x9c4108a671032 0x1a9c15d87cb1652 0x1c4c11087b70fc2) (w 0x8563b880a90722 0x20845778ad90e69 0x16ec45084cd1032 0xdcc4018be7042a))) (q (q (w 0x209c38980bf049a 0x208210ac77110ce 0x24d440c898d128e 0x2fc56f80b7063e) (w 0xeb22ddc7130ee2 0x2c1428680cb0332 0xeb611082bb004e 0x2b41358b6b0491)) (q (w 0x200a124c0a912de 0x20842668249143e 0x25c443488028a1b 0x24d65288b3a90d3) (w 0x17ca4c6c8491619 0x152c341499394ba 0x28ee21f8744943f 0x201c3e088e10e11))))) (q (q (q (q (w 0x29764238b1c94af 0xd121a0c34107bd 0x9f42bb84bb0966 0x2dc4a38ade84fb) (w 0x1c1c0b787fa816f 0x1f4c3d687ff0f7e 0x29742d7416f8d3a 0x12ee04280a91692)) (q (w 0x1e2a01ac0350e41 0x8642cc4577810a 0x16bc42385768d3b 0x187630e8ae28f17) (w 0x1d9c3fc84bb101d 0x1db425d87fe8f5b 0x251e24f85128f7f 0x268e2b489a31809))) (q (q (w 0x1cdc52ec18b04b5 0x288440d88231112 0x92c38a8829146a 0x4dc15d88549113) (w 0x28e44cb4a678152 0x60400a4997855e 0x9340a240318062 0x2a7e1848adc828b)) (q (w 0x51614b81450665 0x158a560c219002d 0xdf42a7492d925a 0x85610a86f115b3) (w 0x219c2e7897f0de1 0x91c0108ae695bf 0x21645c68b830382 0x1434573c221033a)))) (q (q (q (w 0x189c42d85b70b96 0x1f2c2f685f110ae 0x1c4c1108a1910e6 0x854407813715be) (w 0x209c3db87e10576 0x5fc52442158ee2 0x286442c8a228a1b 0xaec2dd880f026e)) (q (w 0x209c38982210ee2 0x9c1d680cc8b77 0x208452d80aa875b 0x20864508a7f1032) (w 0x1f2c4108873101d 0x16e42da85ed075a 0x178c2f288570b12 0x200c5f380a912de))) (q (q (w 0x143438982210b76 0x24e41998295048a 0x1f8415d8771042a 0x20ac41386a70f6e) (w 0x21ea0a2cac7028a 0x1d0c34b854915da 0xc141a842158e7e 0x3042ac855b0672)) (q (w 0x2c8427086fb0ac6 0x1664301821505fa 0x1a5c05285810b0a 0x10a41e0873f0e86) (w 0x22ca10ac68506fe 0x13a4000433989aa 0x64c00f83390e9a 0x86410a826b019a)))))) (q (q (q (q (q (w 0x19343058b77041e 0x215c2fb858d108e 0x18f4324863f0c82 0x102c0ed80bf12b2) (w 0xaa4369873f0d2e 0x4e409b83e7142e 0x1d02000c2bb0852 0xdcc3a58001114e)) (q (w 0x1ce43a883c9017e 0x1062000c3e70552 0x1d1210ac4391436 0x11ca18dc4d50636) (w 0x7bc280835d0892 0x60402282290282 0xce647a85728283 0x85418d81410462))) (q (q (w 0x2d2c34e8b768283 0x192422c88570bee 0x256409c832f0c7a 0x5043a581370852) (w 0xf2415d80bf0e82 0x1cfc3a186970816 0xaa43a88a170da6 0x2dda0a0c54b0152)) (q (w 0x16b42f680cd1582 0xc9210ac137017e 0x2d2c30085990342 0x85442b8a1f04d6) (w 0x10a409c832f08b2 0xcc44cc874b026e 0x1d24054854b0282 0x1a5c15d83e70002)))) (q (q (q (w 0x1ce43a8873f0e86 0x1fc54f40018552 0x4cc483801b0e9a 0x1e1c582874f024a) (w 0x2a42a580271652 0x26643a487410722 0x1cfc3a182bb12e2 0x4960da82210e72)) (q (w 0x2b9c3a48a210e9d 0x216c2db85cb0492 0x17b42f888570c4e 0x4dc50c8b770e82) (w 0x411081250e96 0x1d0c15d80bf0e72 0x615487510e7e 0x237403c89c70e91))) (q (q (w 0xcc423803f002a 0x1d042f783890622 0xf9c5bd8a1916ee 0x1d2c3a284290086) (w 0xd9c5b0828b0082 0x19ec47e890305b6 0x1b4c000824f05ba 0x2fc15487530ea2)) (q (w 0xf2450b840b0576 0x21c4344001828a 0x11bc46941258eaa 0x29410c859d0b02) (w 0x21c15d888f0142 0x2cd459c4133826e 0x103c0b2845f119a 0x18ec2ce8a9d11a6))))) (q (q (q (q (w 0x864112858511de 0x29435387b70fc2 0x4dc04382bb111e 0x2ce40b2857a8283) (w 0x191446688d3083a 0x17d442b883f108e 0x206210ac5ed0bde 0x50459084fd0266)) (q (w 0x8545bb8b47041e 0x2fc44780a50142 0x1a9c3db87e10816 0x1d540438a170de2) (w 0xaec092880f026e 0x2a720a0c3c10f96 0xb6c5b0828b0086 0x10e12782dd1206))) (q (q (w 0x2a440188a70281 0x4dc0218771111e 0x209c15d8125101e 0x285c3788755010e) (w 0xdca021c40b0792 0x224423a41259362 0xe9a0a0c7cb0ee2 0x200c195814105ba)) (q (w 0x1c2c50c880f024a 0xaec1d180bf0f96 0x8f42dd4125904e 0xc4446e41418ee2) (w 0x2d8454e80330712 0x93c16e88fd1206 0x4dc44741418282 0x1dc44cc80a9101e)))) (q (q (q (w 0x12e41a242498eaa 0x20241c48311095e 0x2a7401984a30e5e 0x2d84145878d0742) (w 0x92412782dd1206 0xf9c09281411006 0x1d5437880870086 0x102c50b80011056)) (q (w 0xe8c05f81450792 0x3dc01840018576 0x2c841ae83610cf2 0x3a4022805d0462) (w 0x2d8414581d50e8a 0x240429340338512 0x183432289590836 0xdfc17585f30bea))) (q (q (w 0x2034412821f026e 0xaec07888eb08f2 0x10e3a980010f92 0xdfc58084fb102d) (w 0xaac3998343104a 0x43e480430dde 0xccc14a83548087 0x2021c0010086)) (q (w 0xa9c3778125862a 0x12dc0e640438086 0x16f42b78b0d095a 0xe42b384ff0fbe) (w 0x9342b988f50462 0xccc155873302fe 0x200201cc6ef052a 0x27e43b780390c3a)))))))) (q (q (q (q (q (q (q (w 0x214155842b0e66 0x1d4c09286ef0686 0x223a01cc0430002 0x1eac3b740438152) (w 0x4dc4fb88010086 0x23ac229880d0fbe 0xa9c37780870576 0xa4419982a50e66)) (q (w 0xe64c680010072 0x1f743b782ff0755 0x93419441418e22 0x97a0a2c2dd11fa) (w 0x50416e814504fa 0x11b4181801f06ee 0x16dc32283b1019e 0x17c42fa8857108e))) (q (q (w 0x1f2404f85ed0bde 0x286409c8a5305d6 0xd0c412842b0442 0xccc3a98733049a) (w 0xa5404282a70556 0x1c4409286ef025a 0xe400082bb017e 0x4e61f18000824b)) (q (w 0x506110899305d5 0x1ca05bc0b71619 0x78c1b8899f0006 0x23d40eb81e703ca) (w 0x57c22a8415051e 0x159c2b48a51016e 0x2de16e82df049a 0x2f7c03484bb02dd)))) (q (q (q (w 0x15cc05b82dd0602 0x401c81250272 0x1a605f82e90746 0x207c24884ad09b5) (w 0x1024209854d0ade 0x2fc05b806908aa 0x294401c83a305d2 0x15cc09c85670ad2)) (q (w 0x2c32034c001024a 0x10dc5e740b79442 0x1b9a0a2c56914a2 0x884533415f8f5a) (w 0x1b3c36a86ed0dca 0x1c1a0b7c1390072 0x33a0e6c6f90976 0x211c2db83b10ba6))) (q (q (w 0xbac1bb85ef0be2 0x1efc0e682210a46 0x12d403c815f02de 0x794289899f099a) (w 0x207c147850903ae 0x115420984150ade 0x1a405b814514b2 0x9342b982df05ba)) (q (w 0xe42af82bb0746 0x13842b4841b14a2 0x4e400081250ace 0x2de161854e80d3) (w 0x1d442898a19093e 0x1d2c2b9856f05be 0xaec03486f710d6 0x1a600081250072))))) (q (q (q (q (w 0x1b3c3768a590281 0xaec1998295126a 0x42b384e10072 0x273437441258272) (w 0x296427d86ed0cc2 0xa9459986cf0da2 0x4940348087054e 0xe42b384e10272)) (q (w 0x402000c2bb0002 0x1b4a01cc10500ce 0x1c5a034c2ab054a 0x1bda034c0690b2a) (w 0x268c39b40338066 0x1bcc157882f0556 0x208a080c00116a6 0x2a45738805141a))) (q (q (w 0x215c00087b90fca 0x17c42e585ed10b6 0x49615d822105d6 0x1dcc44489c71009) (w 0xc0c00f8377024a 0x19141d880cf08da 0x17d4423864d0b6e 0xbac52985ef0be2)) (q (w 0x1c5450c82210f9a 0x4b415d85cf1052 0x10ac1558737010a 0x2d4c37981011022) (w 0x7e000882d0002 0x1e3c14b898f105d 0x4ca00fc001003e 0x1ee43f286a9044a)))) (q (q (q (w 0x1cdc454881b1052 0x4dc15d8043054a 0x1bcc4758811010e 0x1d5c1748987054e) (w 0xb2080c001003e 0x18d42c7845f00ca 0x5c410a857f0af2 0x1914469841d019e)) (q (w 0x17d441f88470b6e 0x40417585ef0be2 0x223c02180a1014a 0x21c3dc86a90576) (w 0x23ac4088829026e 0xa9439b88a91036 0x1d5c4c382a70de6 0xb600082e9003e))) (q (q (w 0x229c3e688ed1285 0x22ba032c8a91036 0x19440289450ffa 0x240c38a88a91036) (w 0x109c2fd858480cb 0x86428d846d08d6 0x4dc3dc87e50d52 0x187c320890300be)) (q (w 0x22a440d8a030a16 0x186c42d81930052 0x27c13c81ab1046 0x194312858d129e) (w 0x1bcc4758811010e 0x1c54148878f054e 0x1cdc414802d0ee6 0x7c3ab8987054a)))))) (q (q (q (q (q (w 0x17dc175800105d2 0xb43b980650c4a 0xa443c780870576 0x20441528737026e) (w 0x261c15386f311d6 0x4174801f0eae 0x17bc4e8856a805b 0x8844e682eb09c2)) (q (w 0x22a440d802d02ee 0x23ac4088829026e 0xba44c380870576 0xa9439b82a70de6) (w 0x20b4000801f0eae 0x219c20540018002 0x1c4c15686f4803f 0x219c382401f803e))) (q (q (w 0x1d1a016c56908a2 0x7c01682a5110e 0x221c393402d8002 0x7e000801f005a) (w 0x1bba016c2ad0e25 0x196399801f0556 0x28637882ad0da1 0x7c05082af12fd)) (q (w 0x153438684248143 0x2214021410187ca 0x1a444985508087 0x437181258fa2) (w 0x4ce0508065003e 0x40409cc2ab0e4d 0x20c02141418002 0x1fa43e888df0e8e)))) (q (q (q (w 0x50409680010ec6 0x2840328133024a 0xaac37a4043803e 0x7c02180a18d9e) (w 0xdfc4ee856e8087 0x44ea87f2824b 0x409c86e2825b 0x120c2a24133803e)) (q (w 0x2a44125809d122e 0x10c00f884900d2 0x1c0a021c0650266 0x10c05040658876) (w 0x265c415401f803e 0x10c15487528087 0x1a609680439056 0x43a3817f10fd))) (q (q (w 0x4b61278c1e8143 0x7c17480ed0141 0x28600087f50e0a 0x414143877903d1) (w 0x2a940c080450452 0xce04c82690066 0x1d542e784871421 0x118c250851c8267)) (q (w 0x7ec2e08563034a 0x115c0f882270b02 0x2b41358535048e 0x1a14306896f1066) (w 0x16cc42b86270d06 0x215406485ad0b5e 0x2b6054854b026e 0xe740a0c2af0da5))))) (q (q (q (q (w 0x4043a480ad0e96 0x1d0c39f805d00be 0xb7c17087390d2e 0x1a400f81db0b9e) (w 0x4cc2b989af0572 0xe2056c0a1003e 0x7a201cc28504d2 0x8c402080390302)) (q (w 0x1d540a0803311ea 0x1e4050801f0b9e 0xe0c1e44033815a 0x4b2019c0ad0066) (w 0x255c1994039817e 0x28401988950072 0x1a1c00a403380d2 0x10f45874039808a))) (q (q (w 0x41c02d805c80d3 0xc6422780310cd6 0x2f3c0c080450452 0x7c04c804500d2) (w 0xcc17487890142 0xc601982e9039e 0x2202019c2af0d9d 0x7c01981db01e2)) (q (w 0xc41f380310e26 0xc60188713135e 0x1b8c2e782a70e8d 0x1b8c35f80010786) (w 0x15a2019c0010786 0xca050ca510c32 0x7e018801f0412 0x1c1452880650ad1)))) (q (q (q (w 0x7e0008031003e 0x9d2018c10b1841 0x43c32d40338496 0x2b60d483dc80cb) (w 0x1e7c38e81750df9 0x4ce4658944825b 0x15a20a0c3530a09 0x43664145882e)) (q (w 0x214571415f8fee 0xc245858a2482df 0x220c3d1879f025a 0x222a096c71d1092) (w 0x2c3205cc24b0172 0x2a5453541719106 0x13544f041a58e3a 0x11740ea82ec8353))) (q (q (w 0x239c01e811c839b 0x142c23e403d859a 0x75e2cb86aa823b 0x158a0f2c49f1619) (w 0xeda0f3c55909ce 0x2cb43cc854307fe 0x158c36c841b0852 0x23043ba855d0546)) (q (w 0x7ee427893b0f3a 0x2a1c476812d1619 0x15441f9879b0722 0x7ea096c7a90f26) (w 0xe441d4861f0d12 0x10a42a883f30f36 0xc243ce812d0f4e 0x1e7c049893b0f26))))))) (q (q (q (q (q (q (w 0x85c446412d92c6 0x5c409641fb8446 0x217c3cc412d8f52 0x19442b1412d825a) (w 0x86654b8b8c842b 0x123210fc78b02dd 0x11dc5348921066a 0x1764426858902ee)) (q (w 0x179c138422592e6 0x2d540b742278a7a 0x138c5cb42298722 0x21e40894247848a) (w 0x39622c80e507a2 0x44e01181350199 0x11dc1848bb91241 0x11dc0ce82268493))) (q (q (w 0x97e11181c0844f 0x66e287819b0955 0x2be20dbc1b712bd 0x434057426b81a2) (w 0x1fc2057c27104da 0x2174485427590be 0x2a1c398427992da 0xbc40aa89d884fb)) (q (w 0x170c0db428f85f2 0x18400b80530642 0x32456781f70eb2 0x9c44dc82570196) (w 0x189c2ee858d16f2 0xa430d862510ae 0x5e0548087047a 0x2a92029c9f517c9)))) (q (q (q (w 0x28c43240618132 0x1d6a0dbc3cd0796 0x12220fbc7a91362 0x5ac108429189d2) (w 0x8460e6810282d7 0x26fa14acb0d1045 0xaee17c82f305a2 0x98a161c42b12d1)) (q (w 0x134c2a742d1813a 0x153c20384da85b7 0x2af44a542ed8aa2 0x4ce0998a248603) (w 0x166a188c12b16d1 0x9343b0431581ce 0x156c20f85628637 0x75407c81ec864b))) (q (q (w 0x27620f6c45d039a 0xca617c82f30466 0x26f207bc0f70399 0x354464432f87e2) (w 0x162c2be40d582f6 0x1a34329892c866b 0x150400881c2868b 0xd8652d87c48387)) (q (w 0x2d419788c902f5 0x8d44ec432f8076 0xdc614782f306cf 0x1c3c3ff8b890ed9) (w 0x13a428e43738d8e 0xe2601389208707 0x10a45ca87ef0751 0x220c14a439d8612))))) (q (q (q (q (w 0xc9e24f83268743 0xcb21d3c49f09b1 0x120414a432d893e 0xede24f8482875b) (w 0xa521e6c4af0529 0x12fc14a43dd897a 0x6c624f81b087c7 0xa521f8c49f140d)) (q (w 0x133414a440f8992 0x10662678294882f 0xa5220fc4cb0529 0x12c414a4425898e) (w 0x6ae0d58294884f 0xa52228c5110529 0x6b414a44578966 0x117e44e8294835b))) (q (q (w 0xa52237c9150529 0x125c14a44759442 0x11f6487829488f3 0xa52240c4c10529) (w 0xd5c14a44839092 0x6be0d7829486af 0x25ea243c8d70529 0x127c4744491893e)) (q (w 0x12862f58294892f 0x80a251c8ff0529 0x58c14a4203893e 0x7460e8829482c7) (w 0xa52256c6170529 0x127c60b44af8986 0x12ce24f8ad08963 0x204a25ac49f1825)))) (q (q (q (w 0x12414a44b7893e 0xb2e16582948093 0xa5225cc9070529 0x259414a44bb92c2) (w 0x12fe24f86ea897b 0x2e21a0c49f0681 0x229414a40b9893e 0x2b605682948983)) (q (w 0xbb214ac49f1315 0x127c52242ed893e 0x138452d8520893f 0x14dc10a44c38ace) (w 0xc24274839d0a66 0xfc02e42158852 0x7bc41e81d5050e 0x3a407d896b06ca))) (q (q (w 0x3ee1ad8363008a 0x2a6c013816b0195 0x2a3a0b5c5d10b1a 0x109424c439d8646) (w 0x25ac01c4499875a 0xc7400980070a06 0x10543ed40078132 0x50c4b544c786c6)) (q (w 0x16120a1c329051e 0x18142ba88d50042 0x1764191885b0b12 0x173405480a50baa) (w 0x21c34088d314d2 0x67423b823d0052 0x7cc03185928993 0x274c086892311aa)))))) (q (q (q (q (q (w 0x67411e802904e2 0x15842b3882684e3 0x2c641d284e10ce6 0x9c42e385c90c9a) (w 0xa43ec86a30bc6 0x8f4128848513da 0x13da265c70f08ee 0xac2b085910bf2)) (q (w 0x178426f83590b3e 0xe9405581dd00c6 0x23541388b19091a 0x162442685b91246) (w 0xa43ec86a30996 0x8f4128848513da 0xae387819d08ee 0x4340f985ab015d))) (q (q (w 0x17444e988c31246 0x192c32a885710b6 0xc24124848d004a 0x11dc11e8029134e) (w 0x1a8c040802b033a 0x94424289ed0fb2 0x162413840258e1e 0x8942ea85d910ae)) (q (w 0x1f64351802511a6 0x1c3c128848513da 0x9447084c8804b 0x27b438787d90d46) (w 0x2c42012c251090a 0xae0ce85d1126e 0x7f408b806d00b9 0xb1c430806385e6)))) (q (q (q (w 0x2c5c38683da8103 0x21c441440af87ca 0x45e0118990821b 0x2a40eec10d0ed9) (w 0x2bc1ff87ff0d8e 0x27fa057c09f0aa2 0x254a0f9c2e91156 0xc842a389b913ae)) (q (w 0x256453c8a0a83fb 0x9265578262844b 0x202a138c209101d 0xc241d486211512) (w 0xe440bc89630f82 0x12ca0bcc9410ff2 0xec4310884d10ee 0x295c24185690836))) (q (q (w 0x21c40383310612 0xe96264847486b3 0x198c04380171639 0x1fac34f87d50ff2) (w 0x9c440886c10f3a 0x198c3ce43db901e 0x28d41d28806891b 0x132e34f87d50662)) (q (w 0x132c3e08b131015 0x5cc46985d90b12 0x1f020b9c0870e12 0xd6654888a706b2) (w 0x13ec24b847514ad 0x12341ac81730e56 0x1e743f586c107b6 0x5ce40782711022))))) (q (q (q (q (w 0x125c42884830e11 0xd6627d88070612 0x5e639588ed02f1 0x201c1edc4970741) (w 0x1f041c8835902f2 0x15444a084070ff2 0x203c3ce881102e6 0xa940b9c2710fd6)) (q (w 0x1cac2298bf682f3 0xd6415386e686b3 0x5ce407817302f2 0x5e60c989cf04d9) (w 0x20321acc9f105ed 0x4ac477417382e6 0x238a095c0cf0196 0x150c0bd8155059e))) (q (q (w 0xbcc1168778891b 0x132e43082c7123e 0x1d2a266c18505a1 0x2a34267c1730126) (w 0x203a26cc1730e96 0x133c54344db8ad2 0x1d2c2678ad289bf 0x76c53644e382e6)) (q (w 0x137e26f872a89cf 0x13de26d881d101d 0x1412281cb0912a1 0x159c52884930316) (w 0x5cc3a5880f04c6 0x1416406854f001e 0x213449987b10255 0x189431088570b1a)))) (q (q (q (w 0xc241d883af0c36 0xd02095c027010a 0x201c1d0849115f6 0x1d9c2b384e10256) (w 0x24645258543009a 0x1f54384850504b6 0x106c27b86e70f5e 0x153c3e087eb09b6)) (q (w 0x1d2c36082710812 0x4ae406880f02e6 0x1884426887712a5 0x201c18483b1075f) (w 0x153c09584d50832 0x106c406880f0f82 0x9c43f5808509b6 0x4ae27b86e70d82))) (q (q (w 0x91a248c54f1019 0x215c05483150622 0x91c05c8766848f 0x105c25b8a7b009a) (w 0x186c312858d0922 0x106c3d787d5138e 0x1fe437387eb010a 0x4ac47d8709144e)) (q (w 0x136c27b86c104e2 0x15440b9874b101a 0x16fc176412b901a 0x5cc3a5812b09c6) (w 0x5d45124247901a 0x188442684df04e3 0x1fac18483910752 0x130442f880b0f82))))))))) (q (q (q (q (q (q (q (q (w 0x1c2440387f9048e 0x4ac2df84e31282 0x5cc3a584db0836 0x47c173412b901a) (w 0x136426788c104c6 0x15bc10680010d82 0x2f3c21d85730fd6 0x5cc3a5856914a2)) (q (w 0x4ac3ce880f1022 0x7e0da801e8257 0x1caa0b9c1910765 0x91e09582a1150e) (w 0xb9e13181690cbd 0x934026809d048d 0xc5604e825c8623 0x92c18a43118622))) (q (q (w 0x10cc04283b08767 0x194c2c58aa30dce 0x1f0427483090966 0x4ac2a784d71016) (w 0x121438483110fd6 0x124454888068923 0x124638484830e12 0xa8c1998a63091d)) (q (w 0xc241d88621109a 0x10cc2a784170f82 0xc443f580850256 0x934123804c8967) (w 0x13a42598aaf04ba 0x2812123c12b1016 0xc6c178857103be 0xccc18dc919059a)))) (q (q (q (w 0x28f225bc55d0967 0x1f04184895309e6 0x1fe4423864d144e 0x249c1c883950bc2) (w 0x1d9c60d824508f6 0x1342b982b905a6 0x1a7c3d787d50636 0x204425b8491048e)) (q (w 0xc443f580010f3a 0x64412442478256 0x204418d804d0546 0x1fac000879d0256) (w 0x91e12388070622 0x1cac12682a10099 0x4ac049818b04ba 0x1b0459582470d82))) (q (q (w 0x3a41084247848e 0x92633a896b03c2 0xb2e22f8b710595 0x172188c1551531) (w 0x91c406445f81d2 0x124614e874a88f7 0x2322267c2cd05e1 0x34e0bd81a701a6)) (q (w 0x12420d3c03706b1 0xbc21acc12b08f6 0x4fc22e896b0592 0x77c33a447b8652) (w 0x11744b58b6283bf 0x19d40f44491827e 0x1e0c45c881089b3 0x91c5be435986b2))))) (q (q (q (q (w 0x4ac1ac879d101a 0x75433582888257 0x4fc22e81ed000e 0x2b22003c24900c2) (w 0x10b42364247813a 0xdbc252435986f2 0x7943f2437986d6 0xf2c29b837889b7)) (q (w 0xcf4303862710b6 0xdb41b58369004e 0x11dc1848b2e86f3 0xf2e1b7836b06d2) (w 0x195a26fc4e90fb1 0x1f5c271c4e908ee 0xdac1b484d50fb2 0xe445a044d586de))) (q (q (w 0x13de3e9812b0852 0x13da1e5c3cb0fad 0xdac1b483f3080a 0x136c24144f786da) (w 0x14361c8867c8a0b 0x217c4a087cf0fa6 0x105c21287bb0fae 0xdac1b480290a9e)) (q (w 0x1c8a288c4db06da 0x1b7c10e875f0eba 0xf445928a2d0152 0x1844313858d0ba2) (w 0x2cdc50587950c0e 0x2c0c44a812b0fa6 0x1f643dd88e10f9e 0xdb41b58029082e)))) (q (q (q (w 0x1f5c0bb85110d76 0x141438084db0742 0x1006200812a89b7 0x4aa26dc4db0a9d) (w 0x54c09543f587ea 0xfde1fb812a82a7 0x4aa1f5c3eb0255 0xfe40954405880a)) (q (w 0x112e225812a87f3 0x4aa0a8c1510255 0x1114095414d829a 0x111e223812a888b) (w 0x4aa224c4490255 0xe2c09544418882 0x100e201812a8717 0x4aa1f6c3ed0255))) (q (q (w 0x56409543e187c2 0x10d621a812a82b3 0x4aa21bc4370255 0x51c09544398872) (w 0x56e0ad812a828f 0x4aa238c4710255 0x1184204412b88e6 0x115623084548813)) (q (w 0x2e6a0b0c46102c1 0x135420c44618a8e 0xd16274834488e7 0x89a072c12301c9) (w 0x10dc5e741238a92 0x1f62113c569088e 0x18342b384e11526 0xda420d84670c86)))))) (q (q (q (q (q (w 0x1356113856906da 0x1432282c4170a9d 0x14361b6836b06d2 0x1542288c4050aa1) (w 0x8344a3451387d6 0x110421a8bce8a37 0xdac1b484e28883 0x148e26a87e106de)) (q (w 0x1f7229ec3f70aa1 0x2254559454d932a 0x152c1d9875e8ab3 0x15643ee84db0e86) (w 0xd2c028804f0096 0xece3ee834f069a 0x1f722acc8950fb9 0x19a41c1455b90be))) (q (q (w 0x109430587d90fae 0x1c040138379067a 0xdbc1b5836908e6 0xecc3ee84d50fc2) (w 0x15343dd85590fa6 0x1f742a7855b0d76 0x1aec27b855086df 0x1f3c26a87e106f2)) (q (w 0x2a441e5437986de 0xe0e1b787cf0906 0xc2429584df16b1 0x1f3c1b583690a1a) (w 0xece26a87e106de 0x1f643eb85470a45 0x1f4c2a784d3082e 0x2a343af43cb944e)))) (q (q (q (w 0x25dc21280790a92 0x18fc18488470d42 0xda42148aa70efa 0x144027804b06da) (w 0x1f3c1a7834d0696 0x1d0c26a87e106de 0x153c1e587bb09b6 0xe84350436d8a5a)) (q (w 0x1f4c2a383b308e7 0x12c1b6855107d6 0xd341a58051009e 0xdb61e587bb069e) (w 0x12c1d985131565 0xd341a58051009e 0xece1e587bb069e 0x15441bc83eb1565))) (q (q (w 0xd2c028804f0096 0xf2c3dd834f069a 0x12c1d9847306da 0xd341a58051009e) (w 0xdb41c18701069e 0x1aea025c3cb0f76 0x2b6c19e8941004e 0x18f432086270c16)) (q (w 0x1c040258429154e 0x1f841b583690706 0x1eec1b787cf09aa 0x12e3ee836d0796) (w 0x13e28782130a49 0x14635780010e39 0x8da109c2970d69 0x1724516405980b2))))) (q (q (q (q (w 0xcf602588ee846f 0x17a21a5c04b10d9 0x12c2c0434d8096 0xda60258614869f) (w 0x28fa1b5c04b13f9 0x12c2cc436d8096 0xde6025858486df 0x184a1a8c04b06a1)) (q (w 0x12c44643838096 0xc36025830c8767 0xb021e5c04b1425 0x12c21042c18096) (w 0x11ce0258af08843 0x2bca162c04b0589 0x12c17f44d58096 0x6e025801a85ff))) (q (q (w 0x4a226dc04b14a9 0x12c02a41298096 0xb8e02582e280ab 0xe1a26fc04b13dd) (w 0x12c42043878096 0x7ee02581fa89ef 0x5aa00bc04b002d 0x12c264416b8096)) (q (w 0x12e02583a48993 0xe6422c857f069d 0xc8431783cf07a2 0x5160a28798874b) (w 0x282a1b4c5fd06d1 0x148e516850d9452 0x191a040c08111c9 0x3b63cc80ed054e)))) (q (q (q (w 0xd2620384170691 0x9ea295c20500b9 0x226446a41b18362 0x1fd22a6c23d0052) (w 0x56c02e45598786 0x93452e455b828e 0x15ae21b85688ac3 0x15ba1a9c3530a01)) (q (w 0x5a45254501928e 0xb5446389fa8af3 0x8e40f4457b9462 0x1e6442181d9003e) (w 0x15cc2b7857b041a 0x292c13180090fee 0x243435e85610316 0x19c08c852a8ac3))) (q (q (w 0x6ea08cc1ef03d6 0x25ac17841bb93f2 0xbe20f5c2d305ca 0x239c17841198232) (w 0xb960a3815b12d6 0x14ae1d6800d0935 0x16063fa856114d9 0x16164f8815b0575)) (q (w 0xbc4179805b137d 0xab42ac405b849a 0x158439381390dc6 0x158415087268273) (w 0x156418d877e8ab3 0x4e63fb81390f32 0x156626b84010aa9 0x2aa409cc1390b01))))))) (q (q (q (q (q (q (w 0x1fcc54881388b03 0x1fcc16d81388b1f 0x215c539826c85b7 0xb6c3de8b110b8e) (w 0x1c9c10e84b1048a 0x1fcc1d0819d0ac2 0x163c38287f10272 0x2462136c5810ec6)) (q (w 0x4e4136877f0322 0x9b44e286bc84db 0x7e41c341398272 0x15a4417410f821e) (w 0x2141d8841b0866 0x211c136c8670de6 0xec216dc5bf0d9a 0x9b4366438791da))) (q (q (w 0x2d6c402426d8b7e 0x156428984830f9a 0x16fc3668773105a 0x1ff216dc2db0c52) (w 0x6d42a78829042a 0x1ff216dc2db105a 0x20b42a7848312a6 0x6d41d8c56709c2)) (q (w 0x20bc1368621109a 0x1ff42a7426d85b6 0x9b4184882d05b7 0x2a44416426d836a) (w 0x1fda136c26d1036 0x9b6563826d099a 0xf8a010c02104bd 0x201212fc425075a)))) (q (q (q (w 0x247c3b984650096 0x258c366829b0f1e 0x5dc04488750f9a 0x138427d881b0d52) (w 0x2d5c20a84370836 0x159c5e986f314a2 0x1dca025c82f0ad2 0x1894125858d15c6)) (q (w 0x20141db89c70a8a 0x1d5c2a78a27082e 0x104c21b841b0096 0x21427d8a5116ae) (w 0x20bc2b48bd30de6 0xcc416d83170fee 0x248c3b9404b905e 0x28ac03c8757151a))) (q (q (w 0x194c2e8858b138e 0x5d4530821d0caa 0x201440d88290722 0x153c51384d3082e) (w 0x12c39b89950fee 0x159c2b484e10836 0x12e417833105b6 0x13a41a283351709)) (q (w 0xb6e214808702ee 0x2e1429a886f0af9 0x108219ac429010e 0x201419e81af0a1e) (w 0xf2c00b8759159e 0xa43dc86a90ee6 0x5b419881b5010e 0x239451a878c802f))))) (q (q (q (q (w 0x14c42be8017123e 0x43d48087017e 0xc34191819a802f 0x187c24c8605024e) (w 0xc0c2c183ef0b42 0xe5440286890d1a 0x2b542b18ac5071e 0x5b412980170dfe)) (q (w 0x16bc517833502d2 0x1aa437d85e10cb2 0x10a404380290f72 0xb6c40d829d0f1e) (w 0x189200bc3310eae 0x11243e684df0056 0x1ee43548b571392 0x26243fb84790836))) (q (q (w 0x5b60e18b608057 0x5b4015808d0d99 0x1dcc11e819d0b9a 0x206c23c820307b2) (w 0x13a427784e50eae 0x20bc4168079012e 0x3a44148bd301fe 0x276438a81e1027e)) (q (w 0x8bc124867512d6 0x138410781df0466 0x77c0f682f48057 0x3ac07d8b5682db) (w 0x10400780fe81f7 0x3ec0e6816d13b2 0x1f3433389b482db 0x206c01589c90df6)))) (q (q (q (w 0x83c20d844905b6 0x278c11787151052 0x70c16d881a8057 0xac5ab8b610872) (w 0x20b43ab808d0d9a 0x20a407f8079012e 0xa3411781e10e2a 0x5b456189d913c6)) (q (w 0x26243fb8bd3105e 0x2c42015c0fb039a 0x1f34052836b069a 0x1aa400b87590796) (w 0x1dcc11e80290f72 0x60a00bc757066a 0x78c00b871502f2 0x18fc0b48acb09b2))) (q (q (w 0xcd42f085af0b92 0x20b41a988290df6 0x1d5c3668029047a 0x1e404b80fd011a) (w 0x2f4c417841b04fe 0x3ec0e689890fee 0x19fc3b9843909c2 0x19dc015836316ae)) (q (w 0xac1b18b570826 0x1fda00bc0fb039a 0x1c54417800705b6 0x13fc41487571036) (w 0x2d5c0c5818f0302 0x1b3407582c90922 0x54c0f6845d01f2 0x924552814b039a)))))) (q (q (q (q (q (w 0x1cc02e4007802e 0xc0f781d506ba 0x40c074800f06ca 0x114108402b808e) (w 0x3dc0158b5701d6 0x1e00b8249000e 0x151200bc04b0f99 0x247414083f1079a)) (q (w 0x1ac0f481c903a6 0x132c4d289d900ce 0x13da015c329045e 0x158c29884890616) (w 0x22a07bc1e70f62 0x1d405885a90b4e 0xcf4301839c80eb 0x22e05480a5069e))) (q (q (w 0x2fbc3c780070de5 0x1e2af829d056a 0x5d43d089550711 0x3cc1e28074814b) (w 0x282c235803104ce 0x19144398797019a 0x19bc2fb858d0c16 0x8841bf86710cd2)) (q (w 0xc844894031804e 0x36413e40758722 0xcca058c1db1462 0x239c16682331136) (w 0x5ea06cc2f905e6 0x96436a40f38942 0x3ee0c582d081f3 0x16140a389bf05e1)))) (q (q (q (w 0x8b40bd40fd8576 0x5b60eb86bc8207 0x69a0bcc51b0ae5 0x20b20c1c1c901a6) (w 0x2b40cdc1d10832 0x12b405980b500ba 0x2b623e89f10a82 0xb4c28a41a79236)) (q (w 0x15c0d58163034e 0x36a0b1c541015a 0x58c05a81a7801e 0x66a056c0ad02aa) (w 0x2b605684bb05a6 0x12405681c7095d 0x1260d580490306 0x5ec188883101b9))) (q (q (w 0xbdc07089be815b 0xaec08180d281bb 0x1fc419d881481a7 0x188c3e440e18f8e) (w 0x27c413d4155913e 0x58e06981c5006e 0x60e464817b034e 0x37c3f9419b81a6)) (q (w 0x4c0c483bb102e 0x34c0b480491002 0xaec0cd80d1091a 0x280440240d18aa2) (w 0x3540cd80b3137e 0x11dc52140df81a2 0xc844dc89d7034f 0x5a406f881b0fee))))) (q (q (q (q (w 0xf1c1ff809f01a6 0x35402489bf1402 0x6240cd80b301a2 0x64c13c40d181a6) (w 0x20941d384ed0396 0x5a402481810e66 0x200405989bf0662 0x66c0698189102e)) (q (w 0x2d40c140d181a2 0x37205ac0d301a2 0x34601d81590806 0x356464817b01b5) (w 0x188442689491049 0x1243f980d1098a 0x2d43e4832f1002 0x205c0da8a770ea6))) (q (q (w 0x1ccc16386ef0312 0x2b2068c0d30302 0x34400783fd05b2 0x2f5c05a87c901a6) (w 0x34c53b87530dde 0xb4c41640ad836a 0x35405989bf05de 0x2b405a87c90076)) (q (w 0xd1a056c0ad011a 0xcbc26b8407065a 0xee06980490076 0x1f32024c42910c5) (w 0x2b401d80b50d32 0x3c06a80b3137e 0x35c2a9403b81a6 0xec06981c702c6)))) (q (q (q (w 0x17141a8403b815a 0xa6419940ad8346 0x2d620084bc8167 0x1cca068c01f0e6d) (w 0x22d45ac40d38906 0xdfc39a891301ab 0x101410a83210722 0x25042a887310e52)) (q (w 0x11dc42f87270fc6 0x2a4439688b10e42 0x1cca06bc7330906 0x1cca06ec6af10be) (w 0x1c8420380df8aa2 0x1cd406e8727042a 0x56639986af0e62 0x1cda0b1c54f0e65))) (q (q (w 0x1cb40b1842503ca 0x1cca0acc73302b2 0x1abc0ac81838a22 0x60e0c186ae82b3) (w 0x56439b83db14d9 0x29f460141898e66 0x15a4528856709c2 0x101c3908731152a)) (q (w 0x1abc06b86f50aa2 0x37439381830e66 0x35e0c4871d02b2 0x2fc028853d0e4d) (w 0x12e206ec73301ae 0x6d41e083311652 0xbe410782e682b3 0x1e404286d102a6)))))))) (q (q (q (q (q (q (w 0x1c5c1c880a915ba 0x1c5c34886d08307 0x21342bc89508313 0x1c640c485770c42) (w 0x9c47087170306 0xfac39480dd01ae 0x1c841fb87270fc6 0x1cb427487330802)) (q (w 0x2a3438b419b8e62 0x145c0d1c93f00f2 0x100439080d70906 0x1ca41fb87270722) (w 0x120a0d5c73307d6 0x6ac38c80a903fa 0x1cb4274819b0dea 0x1004390873101ae))) (q (q (w 0xfac39483f70e4e 0x1ccc548819b8e66 0x2ca44f987188357 0xe840d586f5035f) (w 0x100439487210336 0x1ccc06e80d707d6 0xf620cdc7330aa2 0x15ac27c40818102)) (q (w 0x2a40fe872d0357 0x1ca40cd873501ae 0x1c9c200872107d6 0x138439980df07ee) (w 0x66c0d587348387 0x11dc0d189808357 0x70c38c81ab0e5a 0xe44200872101ae)))) (q (q (q (w 0xfac39483f70e4e 0x159c270873301be 0x1cd20d1c19b0e6a 0x1c620cdc19b0ace) (w 0x238438b8183158e 0x1c84013872d0fc6 0x34c37a80d7016a 0x66c27080dd0346)) (q (w 0xfdc39383eb0e52 0x68c1d0873301be 0x20e452540d38e66 0xe8424b873681bb) (w 0x277a06fca6d0e66 0x252a0c1c42b010a 0x10ec392419b875e 0x144393856914a2))) (q (q (w 0x14606f80d7017e 0x439389950e41 0x1c6206fc0d70e66 0x17dc52f887304ce) (w 0x34c09b86710cd2 0x102c06b80d10dea 0x88406f802706c2 0x35c06887370dea)) (q (w 0x1c6a068c05101a6 0x67438c83d9053a 0x5a40c983030932 0x28b40e0833f0e5a) (w 0x19a42e8860b133a 0x14439a87330ce2 0x34c1bf80d10e3a 0x1cda06fc0d7004e))))) (q (q (q (q (w 0x1c7414e833313d6 0x37c292850901a2 0x34c1bf80510e6a 0x68e212848681bf) (w 0x1ca20d5c3a10e65 0x1c743998895035e 0x6ae0d580d701a2 0x11a453a832509b5)) (q (w 0x193434282430f62 0x175a0d7c4e9107e 0x70e00d807d06d6 0x64c1ec87191562) (w 0x6bc2d785c9037e 0x1cb4208889b0666 0x14439a871f0d2a 0x1c5c01381b501a6))) (q (q (w 0x13ac49e41c581ae 0x137a0e3c0d70b5e 0x211c4e086fb09ca 0x1c7c34a8305038e) (w 0x1c9c2148087041e 0x37c11181c50356 0x34c38b80d10e3a 0x2d1406b80510e6a)) (q (w 0x6ac39380870852 0x1c5c06f8223038a 0x34438e80510e6a 0x35c01380d306fe) (w 0x26c01e82f281bf 0x48409787370da2 0x1c9c06980d712b2 0xf6068871d01be)))) (q (q (q (w 0x259c55080130cd5 0x106c21786d10136 0x1cd40698727007a 0x2b4a01ec0df00a2) (w 0x2db439681ab80f2 0x211c320803d042a 0x1cd419f86090c16 0x9c069837f00a2)) (q (w 0x1f8a0e2c0df01ae 0x1520e3c07915a6 0x1c6411d82b91562 0x88c546825d05e2) (w 0x1cb427489b5041e 0x182c3068b430742 0x190c39488570b1a 0x225431e86490c82))) (q (q (w 0x1e40e38727007a 0xcc402887350e3e 0x35c01380d306fe 0x1ccc06f80d10e3a) (w 0x13ac0634055838a 0x83c10b822308e6 0x1cb427487b1136a 0x182c3068b430742)) (q (w 0x190c394858d0c9a 0x2254324863f0c82 0x1cd438f8727007a 0x9c069837f00a2) (w 0x34438e873301ae 0x14640e0403d80aa 0x14b427b8197094e 0x10741d584e50696)))))) (q (q (q (q (q (w 0x174442386fb13ca 0x18f4324863f10b6 0x10a406b871f0d2a 0x31e06980510e6a) (w 0x31c16180970da1 0x9c069837f15a6 0xe84182805501ae 0x714198803d0fc6)) (q (w 0x1c6a01ec73301be 0x27fc16686d10546 0x1bd439b845b05e2 0x1c740288735007a) (w 0x135c0b1403d81a2 0x15601e87210e66 0xc6c09182450e35 0x35c0548737096e))) (q (q (w 0x1c641c880510e6a 0x1c5c0b184170312 0x34c06b873305b6 0xf439080d10e3a) (w 0x14439a80550dea 0x265439340c78e52 0x1c8439980c701bf 0x289c39940c7807a)) (q (w 0x1cda0c4c03d0e42 0x1c5c15183330636 0x35c028873505b6 0x62406380df01a6) (w 0x1c7439980550dea 0x14601e872101a2 0x14439684d302c5 0x1cc401e87210e66)))) (q (q (q (w 0x88c03e801a807b 0x9c29188d3037e 0x282c30885dd0ba2 0x15603182f080a3) (w 0x18e1cd83e10771 0xdc2063c42f12d1 0xf0a068c28f0206 0x29c1d940d3910e)) (q (w 0xc8423083d1072e 0xbec1b4830e81af 0x1d5c265849481bf 0x35403a410384da) (w 0x1d619084770612 0x35624184970de5 0x27fa0b1c8fb0db9 0xb54478418988b6))) (q (q (w 0x3da07ac0f502f6 0x193434289e5064a 0x86207bc429108e 0xafc01085090116) (w 0x178432c85c90156 0x8623b819d0a92 0x1d5a045c2df0511 0x12f43ab81790ade)) (q (w 0x10dc3a240ab8e82 0x1d542b48755088e 0x2dec018812482f3 0x1bdc00081370ea2) (w 0x1d1c00086b08063 0x1d02092c3e507e6 0x15441fb83fb0062 0x1cf4000801f0e8e))))) (q (q (q (q (w 0xeb421283dc8063 0x171c42b89c2826f 0x1ce4122819d1622 0xc44f5873b11a2) (w 0xc7c28681c0832f 0x65c12f81370326 0x211209bc0270ea2 0x4de3a881370a12)) (q (w 0x1cea0cbc8710e71 0xb4c1668739156a 0x215c01885730572 0x4de1d081370cca) (w 0x1b4c22e80d90061 0x12843378645018e 0x706018875106fe 0x704050c0a10ea9))) (q (q (w 0x182c19f83090e8e 0x9c3a8837f0cd2 0x26d20e0c1370e9a 0x130c3aa41c589d2) (w 0x1d441bf81c7838a 0x1d1a0e4c1370e9a 0xcfc3a4830907ca 0x19a40e0860b1686)) (q (w 0x9c09b874d0392 0x1d5209bc75106fe 0x70610a895310ee 0xc1c0e4c85301ad) (w 0x2cfc08e84a503f2 0xc842a3896d0046 0x1d1c08087491686 0x216c326860b0382)))) (q (q (q (w 0x199433386690c4e 0x1d441bf873f0d2e 0x2a443a6848308ee 0x1bdc548874d038e) (w 0x8e3a8837f026e 0x722080c4970061 0x151c190811d0aea 0x67c0d083a4826f)) (q (w 0x45c2a3862d0152 0x2ce20e0c3210c1e 0x91439d41c79516 0x72615c82cd04de) (w 0x1b4c2298a3b0ad1 0xf410a81830eaa 0x9a422e80608397 0x31c527851c839b))) (q (w 0x73436980a109d2 0x142422881cb0e8e 0x9c10e803d0ade 0xdfc08084830dee) (w 0x72e01180310ea2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(3,139650929762357),(11,9372067491862861643801),(12,1540295950055694343),(13,19949305350158516645675024),(15,140199074471961),(16,566272229990974578785269275542992919404550),(17,5172631008661607056332916527595545),(18,50779016958413228938289205),(20,974901),(21,9334921798841064038564),(22,1134999469436543016),(24,9408960979464282865689),(25,104465887043750),(26,9335119974268909715500),(28,623986161593759264404499759240),(29,106115154387097),(30,1409068),(31,4219248810406530769808042983989393),(33,16913465409),(36,309519165776233378077517053972),(37,9372067496265539092505),(38,16711630906),(39,13577312601638340780077),(40,153823748218502310211781579609212440526873),(41,76170444067893170131902517),(42,106115624132759),(44,97318323159199),(45,869299194237984937),(46,11678236816),(48,990909027621011613),(49,990910129816895584),(50,11437409201753074081823),(52,8080633273820288024716),(58,76468358574815876292935753),(59,130869245464505973024653331),(64,12953542839),(69,1148520721263485098),(80,117110068969524),(82,309516143387771241327747211289),(85,1121515066551238708),(86,2150158270166174219503245789028386),(87,9187437921542201016343),(88,77077027756654845328826480),(89,12482682925),(90,136902687375456),(91,1121495270107447348),(92,7896030721796574740583),(99,12987070831176628543513),(104,106115422822553),(105,16979828820),(106,1121502421430009884),(107,31240913386211602475054680489399876459901076242438),(108,1148524019932463229),(110,1139538814198800565),(111,3911160153072823009349),(112,564564738361775069973033828372),(114,2393564519895237873843224539537430),(118,116561118134325),(119,6862909458232288379020),(121,1148524018657337446),(122,140200685936793),(123,69288544848914773775552537743010766854),(124,869294795787780124),(125,14295670957),(126,106115154387040),(128,9408960972862045716505),(129,139650930237609),(134,12953510000),(135,18611443526168030075794052166996590598),(137,10330613570575056158737),(139,12101501001654193037329),(140,8707732502534163898532),(142,13208400243661657137222),(143,860278249208619156),(145,302088503152099492075334344726),(146,9187455948036076216372),(148,15089873537195483340806),(149,120960239009888),(150,1121501872479477824),(153,279804977465557526442846486548),(155,267918644973835445682101410525890890516797705836167174),(156,14228562004),(157,35666890738840109945397256),(158,95668317429913),(160,130307430506668),(161,106115422855321),(162,139101106503744),(163,106113677910112),(166,88521223381088),(168,88521223315552),(169,106113677893728),(170,119307279974472),(171,1121522213444722854),(172,616563357282299010553739550745),(173,106113677795424),(174,66497819985342022083092628),(175,139652205051969),(176,7084274890716094791777),(177,1121489226417373212),(181,8782464117576214327263309678714900),(182,56523960527012504185045016),(183,84628386433234242399084569),(184,17114800357),(185,8560320693827207323829),(188,98964368785460),(189,106114550341785),(190,247607957051759258753852129286),(193,279804977834492407915963686920),(195,1031441424938606761),(196,140200685936797),(203,1148524019931594804),(205,626428793444936694587533271065),(209,1121526064956866662),(210,6004068663643959567901621242634265),(211,13134545706773861965860),(212,9187541524126652276905),(213,15369412629),(214,100617059360870),(215,567611759503721874787141960905917011795974),(216,7010587002410225549415),(217,1044961019846533269),(219,465525886129820184124039995796830967504902),(221,9408960980014106779817),(222,10920927384338698674214),(224,8701408764934320588132643342852102),(225,16782842222007828006968939654095699976),(226,111225787599526601201098800),(227,2393604136999695111361822189682710),(228,6288178384889771638718668984451094),(229,5172631008661607074360510585929753),(231,138551351525429),(238,12952928310),(242,2089063),(245,140200686051501),(249,9408708765239223386156),(251,105565666148406),(253,2292174755704602402217194485432326),(260,2072789),(261,17114194087),(265,837753101963763736),(266,4612194980717128228937),(271,37782510923167361879220249),(274,279803768724151307705702940697),(275,2072672),(276,3579060210200169652249),(283,15348019858490175815705),(289,11363649242107258019859),(291,117110539198637),(298,1062975421309165741),(309,100066363891861),(310,17047134377),(312,107598567364772951415431209),(313,99516809453721),(314,136899466231892),(327,106115422879897),(328,13134644792563807830084),(330,16040419431),(352,14610105065593773359110),(354,19345137664821423367127046),(357,1144051209918947430),(360,14295670948),(365,309519165702428380784952156185),(369,3726688208735562776582),(370,1148524019462709344),(371,262728064048433174432869436918217962627080),(374,1121521662816362599),(382,179227241136199),(383,93694813458903413043699728),(384,267425577441638605167442239513),(391,1459221260487196741),(393,1135012669414613016),(394,14295670962),(395,17047724245),(397,140200686084277),(402,1711436585126076507),(403,13423403111),(405,14362935495),(409,1523770),(412,17114292368),(416,1049456924771401831),(417,16980574304),(418,15790975939177983213604),(420,75263307021876616808693862),(423,1783450743219552262),(426,16980574236),(427,136903493492838),(428,12987070831176427577376),(432,111230583752983565050585129),(435,869299743993766057),(438,6267479993880358082788650075193350),(439,1765436344710070278),(441,64684910866759646027055207),(442,871615572245220233130392420382),(444,1841997538375368710),(445,12148088980),(446,76171514163677233965932569),(448,3578997151557035933713),(449,1769972933713297474),(450,136342931832856),(451,1531362967231692820),(453,114912723607648),(454,131403519107230),(464,16711983206),(466,4783670475477783401700144525006956942692843526),(470,15369789542),(472,107603770031195062237044776),(473,262470491963644309505084358662),(484,138550948823105),(491,15385039471619370197028),(493,140204444524737),(499,1135006073418686504),(500,12483272757),(501,136903762042976),(502,119311441272928),(506,119311307448416),(507,136903762026592),(508,119311307055200),(512,136903761928288),(514,136903761535072),(516,8006850814871858249825),(517,138550546104385),(518,864793395117391900),(519,128108474212454),(523,136904835670118),(527,128108473950310),(529,1531292598890307652),(530,136904835899494),(531,131407277514854),(538,121510733455456),(539,139103053766752),(540,121510732996704),(544,14832803936),(545,16980336797),(546,121510330343520),(547,139103053652064),(548,121509793472608),(549,139103053258848),(550,16980353237),(554,8154442781860312612961),(555,131407277252710),(559,842268798367260816),(567,1031441426146426982),(568,120960775880800),(570,136903627710566),(573,106115422855325),(576,8560307172580884021350),(577,16711491686),(587,17114341479),(588,1121522214451314790),(590,121510330073116),(591,16040468583),(593,968389382095683686),(601,140200686035002),(602,963875881360351296),(603,1148524019999285371),(606,136903694819430),(607,529893348694783285178199670809),(608,136902687793254),(610,12544222867120810532893),(611,130306960220272),(612,17115859179572330054997606062190960646),(615,140200686084272),(616,139654956843061),(618,3911101602428839280646),(625,309520677302483313534431789126),(627,16980410413),(635,32039854976030798694727686),(637,16980418733),(640,17114185831),(641,267425576998862690459324809241),(642,16711753830),(643,138554371711148),(648,16711360608),(649,16711868512),(653,16040583271),(657,279803768023161510011229995033),(660,12282405017),(661,1062975417147826278),(663,136354810798145),(670,16711852128),(678,30527406325830817501331464),(683,136903493492905),(684,136902687924320),(685,106114550341728),(688,116560380665940),(701,77076142303934856794767500),(703,1787965338231652358),(705,1842008533760098310),(707,12654975394655268053024),(708,3481897),(709,3514709),(710,3547417),(721,15532708014095745040434),(722,3481929),(728,10367579129515149434912),(730,3514649),(735,12148088985),(743,102816485318825),(744,3547433),(750,3547445),(751,292170473846215003929512673288),(769,3252551),(773,3449161),(774,3481969),(775,3514697),(787,3383639),(789,12138489076939800231958),(790,3800421132487614578713),(791,3514711),(793,7379400247656378327068),(795,9298154421375527026716),(796,119860459208768),(802,3514721),(806,3416421),(807,3449189),(811,292188005484523999757662289990),(813,1396149973036736534),(815,32069816148638473915791608779144110088),(816,8412471988114417819676),(821,990909029164671124),(822,64382015229984645896634504),(829,140200283398314),(834,3416445),(840,12282405021),(860,6899798442230055862412),(866,108203214751035348977229859),(880,119860458913820),(893,15385147566806989971476),(897,119860459012136),(930,119860459110452),(946,1117023015085490220),(949,8449491586404232405128),(955,17114341520),(957,1139547061073256666),(960,139654956744769),(964,138551351279669),(976,13134644787066249257001),(984,1603340847750127651),(993,125906229543060),(1005,14631403632),(1007,16644784332),(1011,279804977834492407918379769892),(1038,16980353181),(1050,13577312605488040771629),(1051,12617964804669589348377),(1052,139103859155109),(1053,13134644792563942072356),(1057,864796144299327633),(1059,3416405),(1061,120410953269398),(1062,3481957),(1064,76468284715779237496660009),(1065,2150175607069896720337866078683142),(1067,3383607),(1069,3383655),(1071,16711852185),(1075,12148088989),(1080,17114341559),(1082,32644723786275776908001300),(1083,2072685),(1086,1661896990164615260),(1090,2089023),(1093,963870937517965464),(1098,16711868629),(1099,2548009),(1105,125906632220845),(1109,797230050293841964),(1110,7121258459103539544200),(1112,136902687924377),(1115,105565600014461),(1116,17114341563),(1117,138550947717149),(1118,12148162713),(1119,34155881083312061513310249),(1122,102770058275970783453151252),(1126,1396149973036736550),(1127,17047224473),(1129,1387138925356941332),(1130,10920927384338228887560),(1132,66497819962824023946248340),(1133,102816283836479),(1136,3726625148993387438105),(1142,2072669),(1145,102816485187737),(1146,140200551866512),(1147,864776898751234107),(1148,138550947881005),(1149,16711753897),(1153,842273747243344016),(1154,139104865722396),(1156,1477220814650114065),(1158,12148121753),(1160,1044961022799683753),(1163,116010624819348),(1164,12550840484),(1167,106115422937242),(1170,1144031956787470359),(1172,720662262378037393),(1173,12101573072442572193800),(1175,1044961022799585444),(1176,12483649703),(1177,11437512782895236112425),(1182,10330505466592283009044),(1184,16711868569),(1185,12544240884268099248148),(1186,12544240881519320178708),(1187,16040444007),(1188,13134590743870720876589),(1189,102762421346442267177754649),(1190,102762421346442267177951261),(1192,13134568224771998818340),(1193,13134568225872584286281),(1197,84628386424220445135052825),(1198,1031423832416952468),(1201,16711753881),(1205,106114751766686),(1209,11363649243207575085076),(1210,3763523139640452431888),(1212,3023145),(1214,279803768724151291762180300820),(1216,32644723813298474989461524),(1217,32644797613773472068378665),(1218,139652272201852),(1219,139654889734197),(1229,32644797613767974040444964),(1230,10920927384338698674184),(1232,139654888595485),(1234,106115624181929),(1236,10330424393002091962376),(1237,8117346601489669456017),(1238,12618104424505784590406),(1240,17114292407),(1241,31132127499067311750717476),(1242,13577312604388260913200),(1243,125352715067437),(1245,34156139337704900969807889),(1247,106114751733918),(1250,15369412761),(1251,1531274456680013844),(1253,959366236700909633),(1258,16980574421),(1261,102265051390005),(1267,9335119974268373672000),(1268,12953542768),(1269,140203706032315),(1279,140200685994141),(1284,104466155479210),(1285,99136086609449551411879961),(1287,102266662002753),(1290,34155733455309677091069977),(1294,292180146544188121310654791688),(1299,16711868617),(1303,10330613552982870097937),(1304,140200685969568),(1305,990910679572963476),(1306,136904567349449),(1307,1026920230842826780),(1308,136351589769244),(1312,15238159087667168165958),(1315,1135006621899915292),(1317,12282405028),(1318,12544222866021097381913),(1320,2072781),(1327,127246194837948621918511112),(1330,30528955996465789566951449),(1332,31133566412661804620914708),(1334,16980410540),(1335,106115154419872),(1336,7674638256168789745804),(1338,1603343596932341796),(1339,136351589900328),(1341,1532085),(1344,22064667280065436634521622),(1345,31133566520765790011596820),(1346,881516070392483148201413910548),(1349,13023932792477858709526),(1352,16711983273),(1354,864785694038827049),(1358,138553096503420),(1359,250089580634908431006122016776),(1365,14020088513050473889869),(1366,14020088513050473832525),(1368,10330613560679854186504),(1371,105565196886075),(1372,125906229543085),(1373,99516338765864),(1375,12550840468),(1379,1499317),(1381,106390084321065884673318929),(1382,27808430166968156451012616),(1385,15369412756),(1387,64987511328616117458698392),(1388,9298280477632254681113),(1390,25692699239097478362071048),(1392,13134644785966536302633),(1394,12148121757),(1396,1062975418154647701),(1397,15237506057473788264470),(1399,4169428086949006385193),(1402,76169853763090456987803772),(1406,215418191336747967437795958792),(1407,1445717610175758384),(1411,15975209156996300570649),(1412,13171304057792448725017),(1420,13134568225872584024105),(1423,106114214789265),(1425,34155881083312061513179161),(1427,1049464070926041191),(1428,3800421132487614603289),(1429,12148048025),(1435,279803768797938281252567457817),(1436,12987016787982039982112),(1438,130307430383661),(1441,12101528030949210136584),(1446,1531345375045763140),(1447,1711436585126092892),(1452,32644723813294625893433412),(1453,103366957998189880329822233),(1458,15369412765),(1463,1031445275242553492),(1472,138555109965933),(1480,1031427131153162388),(1487,99136086636484344456749124),(1492,1135028616427438108),(1493,1135028610454421532),(1511,1786060),(1515,12482682909),(1529,17047724189),(1539,117659958960240),(1540,117655731044455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d241f2895b0e8d 0x8942c683a10642 0x4bc063842f0c92 0xf427d875506fe) (w 0x8c54886f7043a 0x31e3a881cb0e9a 0x1b4c011820f13fd 0x15ca011c031018e)) (q (w 0x40405b40c78392 0x152c06340238046 0x8c1f587490152 0x56437b40b78062) (w 0xb8a063c2651522 0x108c148807f0862 0x211c32689450752 0x2da080c3090722))) (q (q (w 0x1d340bc81010bc2 0x1d1c3a88697018e 0x1d24200874107ee 0xc40cb802307d6) (w 0x28c401e40238aa2 0x188442682710063 0x120c37b88ed0752 0xe443aa807501e6)) (q (w 0x1d2410a830906fe 0x144420383f30e82 0x1d1c3a8874d0aa2 0x2de01186b110be) (w 0x31e2a383211481 0x2aa05bc3db016d 0xd82055c741080e 0x23b41d486210c1a)))) (q (q (q (w 0xc243aa84830dee 0xe441d0874d042a 0xffc20287490e8e 0x1d440f28551024a) (w 0x1ac405580b70e7a 0x158a011c7570046 0x29bc01e40ab8852 0x3ce2168aaa816f)) (q (w 0x40622c810b08d5 0x42e54e844b0dc1 0x42e08584470c6d 0x1b0a092c12d0d6d) (w 0x275441541798002 0x72655f8332832f 0x42a0d5c1ab1029 0xab401e41cb8872))) (q (q (w 0x7461878336839b 0x14720e9c0230ea5 0x24ba0ebc52703ea 0xf20efc191081e) (w 0x13c424d81e1831a 0x31c32541e389c2 0x20d20f3c47712a6 0x13ec01e41ed843a)) (q (w 0x15a4528845483eb 0x28c4033857a83f3 0x1ddc53685730316 0x1092033c6cd0636) (w 0x153c3668067092e 0x7f61ba846a80cf 0x1f6a101c1390e8d 0x10dc4f3421189fa))))) (q (q (q (q (w 0x2a7210bc5670ad2 0x2a4372421986b6 0x1c4c342258d56 0x50c01e40078abe) (w 0x7a60f4803c8287 0xf2032c11100c9 0x289c3ff411183aa 0x252c26281d58f8e)) (q (w 0x13ec158803c845b 0x1c3c0b4802a8477 0x247c3b6897311a6 0xf41998567098e) (w 0x2054158829b0ad2 0x43d180830476 0x209a041c6250bba 0x209a124c2b50476))) (q (q (w 0x14444124253856a 0x43608687a284b3 0x17744b980f50e1d 0x205441480890c4a) (w 0x9426040f58492 0x5543e3855509ae 0x96441284c5129a 0x1db407a8249102a)) (q (w 0xf2012c7a3021a 0x62441440f58b9e 0x20a414c81f2821b 0xd3a0aac8670ea2) (w 0x20da072c2c101ca 0x1ec1cc80770c62 0x67c072857f01ce 0xc8431683810342)))) (q (q (q (w 0x217c24187c70d8e 0x301c376853d0aae 0x1a8c132824502aa 0x22543ff80af0f66) (w 0xcca03bc1dd0fe2 0x1bb203bc07713d2 0x20c1c3407b821a 0x1f1c1848253010e)) (q (w 0x2be03b807b0ab2 0x1ea072c24900f5 0x20c11640e7856a 0x205405780e7104e) (w 0x1ee03b807b01ca 0x10ac0cd89c703a9 0x25143e34083810a 0x20c28985590ffe))) (q (q (w 0x219c3768483010a 0x20e03d875100ee 0x1ffc3e38b5b0ed9 0x120c289855901fa) (w 0x23ec3e340af80ee 0x186c31380af0336 0x219c37684830106 0x20e03d875100ee)) (q (w 0xf445581191349 0x254c0b484e1136e 0x252c310884d034e 0x120c17488fb0f8e) (w 0x1d4403b88670dda 0x20c413848500f6 0x24240878336815f 0x169427983cf094a)))))) (q (q (q (q (q (w 0x18844c0862710b6 0x2a0c19083090c36 0x1f1c1c889c701c2 0x144c2ac87ff1812) (w 0x20c4138433015e 0xe8c351848508ee 0x219c3768483010a 0x1ee03d875100ee)) (q (w 0x1ee03d8a911029 0x1bb401285bf0ea1 0x1dc03d86c7021a 0x186c5a6402585d2) (w 0x11dc27080c70aca 0x20541c881e70612 0x2a443f887c70ffe 0x217c24188b11282))) (q (q (w 0x20a400f86c7104e 0x186a03bc0250f46 0x11dc21483a9018e 0x205420283910612) (w 0x2a442a887c70ffe 0x1b1c24188b11282 0x943d18829003e 0x7c363827500ee)) (q (w 0x209401287a31052 0xa3c1b3805a804b 0x1ee03f89a880ef 0x293203fc1ad0ab5) (w 0x243401e408385fe 0xf44db82e6815f 0x54c4ff8a31041e 0x2b7403c80850dda)))) (q (q (q (w 0x9c0ac88150612 0x1b1c3e383910152 0x144c20284010ffe 0x1db4012870f0aa2) (w 0x428886c6818f 0x20a456380c70f46 0x732063c8250fe2 0x1fc400086c7121a)) (q (w 0x2ba2070c8270f46 0x2b4c55c818d0422 0x27c42582a1007a 0x9140d580270bbe) (w 0x271419986c706e6 0x6742a484850636 0x9438788710eda 0x134c3e383a1064e))) (q (q (w 0x48a072c8250a9e 0xfbc3ff83910152 0x943878815164e 0x299457286ec81cf) (w 0x91407384170f8e 0x2c4363831b0666 0x153c2a880250e1e 0x12ca012c815104a)) (q (w 0x394012803d0542 0x38425b88710eda 0x20a43f88827018e 0x2c6119803c804b) (w 0xf2063c17f0079 0x63c01e40e18462 0x39e0c5803c81cb 0xf207ec1810079))))) (q (q (q (q (w 0x11c01e410d83de 0x43e117803c808f 0xf2022c0450079 0x10401e41198456) (w 0x48e456803c8083 0xf20aac9030079 0x25ac01e417f9356 0x6260ed8a948303)) (q (w 0xf20c5cab90079 0x257401e403f807e 0x63e5c8803c831b 0xf20aec15d0079) (w 0x76c205419b8ed6 0x67e451803c833b 0xf20d3c8d90079 0x76c0d240398072))) (q (q (w 0x6a60d4803c834b 0xf20d5c1db0a0d 0x91c01e406180c2 0x73623d803c835b) (w 0xf202cc1db00b1 0x158401e402b8056 0x77612a803c83ab 0xf207dc0fb0079)) (q (w 0x7ac01e41bb8376 0x7ae172803c83cf 0xf20a0c1db0281 0xf4c56b403d842e) (w 0x2ee05d826b07aa 0x159c22a81710281 0x57a0b8c56914a2 0x76e29e8551080a)))) (q (q (q (w 0x206a0f7c0e704c5 0x1dcc0ac80a9153e 0x222a0acc0270722 0x92c05b80b900fe) (w 0x1b340f7807902b2 0x144c3fb8405100a 0x1c543e6853d0aa2 0x1fe0ed826d0f52)) (q (w 0x1fe03f84010aa1 0x566365837d148d 0x7ae03f81eb0061 0x7a20bcc1790f3d) (w 0x7a20f9c20503fe 0x7cc2b88201040e 0x8e424f848283ff 0x15bc42181d903d2))) (q (q (w 0x7fc1268a4b0ae6 0x96c13181eb0012 0xcca03fc0e700fe 0x39c13041d98546) (w 0x6b60d6833283d7 0x98a0ffc66b03d5 0x2bfc17542018026 0x5e60bc87ec840b)) (q (w 0x1dca103c00111ed 0x435942118a52 0x292a10bc75b0ec6 0x24c355422b81ce) (w 0x3ec09c800103de 0x8b60f78097055e 0x120c35682210409 0x2214284820d128e))))))) (q (q (q (q (q (q (w 0x4c427085730ade 0x57c35586cb0ace 0x4e400081ef012e 0x2bc116807f01f6) (w 0x4c405786c68263 0x4c607d81390002 0x105c3c980270305 0x251c24186fd0a9e)) (q (w 0x1ea42b9856f041a 0x25c0fa879f0db2 0x49407d813903de 0x60e098807f0f46) (w 0x1e7c27480f70041 0x1e4c3cd8a3508ea 0x8ac10b897d043e 0xccc07a86fd0f52))) (q (q (w 0x4bc0c187a7040e 0x1e4434d86d90856 0x4c409681250f46 0x7bc03c807f012e) (w 0x1f32010c0fb0272 0xc6c38a86f314ca 0x3ec09c807f039a 0x25c37941318042)) (q (w 0x299449e81210062 0x4e40f7807900fe 0x18942c6802101f6 0x1e407d81391286) (w 0x2c8c387418383de 0x4e40c18abb0d9e 0x212a0c1c07f01f6 0x159a0e6c56f084e)))) (q (q (q (w 0x25c36e4035806a 0x73401a81590546 0xc4438826b164e 0x4c419981830f9a) (w 0x2fc07d813903de 0x8451384850a9e 0x840dd826c806b 0x201410f86f28263)) (q (w 0x2e402580970ee6 0x2e605f854f082e 0x2e42a78497082d 0x4e405f85510812) (w 0x8407d81ef00fe 0x15a40ac40b98262 0xd20c1c41b0852 0x2fc2a781830262))) (q (q (w 0x1fc0f780fb0272 0x8a43b440358172 0x289c2698a370ff6 0x62c2a183408173) (w 0x2e4204826b164e 0x4c401a803103ce 0x15440f781390a9e 0x1fc05f80fb0042)) (q (w 0xa8c0fc88188263 0x10940e68a3701e2 0x9ac05c84090262 0xc418d81e70666) (w 0x3ec09c81ef00fe 0x842a78551017e 0x7640ac4031806a 0x206c37981f5033e))))) (q (q (q (q (w 0x153c01a8031012e 0x2fc07d813903de 0x19c15186ca8063 0x1aac07389190666) (w 0x7bc0108031012e 0x6c2010c1ef0126 0x5dc264403185a6 0x760438a69003a)) (q (w 0xd636580010fe9 0xa7415080210045 0x1fe21b810a80cf 0x1dcc38a8b290f99) (w 0x7742a0818c8127 0x50c4ed40b9813a 0x16c4067410b8566 0x7c28886aa8263))) (q (q (w 0x56606a86d90de6 0x1bc44a080750dc9 0x58c376837f042a 0x1bcc00f86ab0dc6) (w 0x1ba406a86d902b2 0x217c35540759522 0x1b6403a86f3003e 0x70a00fc48301aa)) (q (w 0x2ac446a899d0446 0x176c2ec85b50b12 0x135409d4075804e 0x88c17e83070036) (w 0x2674495833f14ea 0x9c2c485a5109a 0x160c302837f0052 0x35603a8243032a)))) (q (q (q (w 0x6c17e80a90225 0x3542d98ab100a2 0x9c0ca85830c0a 0x1032028c0750486) (w 0x1fc2b440759362 0x82c018407f8abe 0x2874169809f04f6 0x1b9425f80870c66)) (q (w 0xa429e83eb0dc6 0x7c36786dd004e 0x1b3c43884be8063 0x36206ac6ab003e) (w 0x21c21481310242 0xc406a88950dc6 0x154426986dd004e 0x94437686f30a9e))) (q (q (w 0x7c36786ab0742 0x3562af87888063 0x42c06a40318062 0x1532018c03101ab) (w 0x225425f822500a2 0x9c47086e30a7a 0x1aac37686db0d26 0x14636a801f0d9e)) (q (w 0x35402885050db9 0xc4374801f0cc2 0x266c10784ce81ab 0x198436a80d513b6) (w 0x1e2437986ed09d2 0x1b3c2af80310dd2 0x1e243798871003e 0xc6c36b40318abe)))))) (q (q (q (q (q (w 0x1bcc15682a10db2 0xc601880230042 0x1bc406ac4e70041 0x1d206cc3a10062) (w 0x7c330805110e2 0x1ba442f83570dba 0x1bcc06c80230742 0x1b941c8885080a3)) (q (w 0x8c47086ab1282 0x1b8c36e830901b2 0x153c3748051082e 0x1bc400f86cf0742) (w 0x7e37981e50062 0x5ec167811905e1 0x7c3774031816e 0x14619c86f2803f))) (q (q (w 0x1bcc02880570a01 0x2b8427a8b4e80a3 0x2afa02bc6850c9a 0x59427b4075813a) (w 0x36615b8020816f 0x7e40a084931655 0x20bc2a7885f0ace 0x42e078802101b2)) (q (w 0x3fc077811b01b5 0x23c139800b000a 0x2e00f88f30296 0x1f32077c5110216) (w 0xf5c11b410b882e 0x34c2b487cd0836 0x724033882f0096 0x206c0108175043a)))) (q (q (q (w 0x9b438a801f16ca 0x1f32069c82d1052 0x15a4025841b10ea 0x42a089c0790abe) (w 0x44c41782150092 0x1fdc03c88290a9e 0x5d427680d30136 0x20a400f8b651036)) (q (w 0x20b4010826d0e2a 0x44c1da81388093 0x154415b882f0ad2 0x9b438a817509da) (w 0x12441688290042 0x104c05d83de81a7 0x29441da84550812 0xc9c2a8856901ba))) (q (q (w 0x2ee2a784d30742 0x8405d82b7105d 0x34c40d80f1017e 0x98a05dc049105a) (w 0x364417854f1072 0x2a041f2892481a7 0x1f343b983010272 0x154415b804b158e)) (q (w 0x34c40d817509da 0x874024812f0176 0x8413687151052 0xaac0104049905a) (w 0x2ee02487a9105a 0x2ec00f82ad1309 0x8402487a902be 0x9c2024c0bf105a))))) (q (q (q (q (w 0x10043fb87cd1612 0x8740ba85510a7a 0x8413687151052 0x7a05dc049105a) (w 0x13441786910546 0x1004049808101ba 0x15442a783a1100a 0x20613687a90a26)) (q (w 0x206c040853d02bd 0x20b405f80490176 0x23cc15580508093 0x841658293009a) (w 0x12436680ef025a 0x1f9c3fb404d905a 0x20a43e681db10be 0x12436680ef025a))) (q (q (w 0x84026881b02ea 0x1461368715105a 0x13b402889830981 0x4b4108804d1036) (w 0x20a402486cd01de 0x9b438a882d0042 0x1360a9801e8093 0x1f32028c3170fed)) (q (w 0x258c01888050266 0x5a018c8291282 0x157c01886cd11c2 0x5e024875702ee) (w 0x5c3d488cf02bd 0x1fdc04487f7105a 0x1243ab881b062e 0x12411d8756802f)))) (q (q (q (w 0x1d5c4d080170063 0x26d200bc7730092 0x20ba040c21d09e2 0x1d5c5f98093800e) (w 0x5c05dc01f0092 0x1240038756802f 0x366222801e81a7 0x37602480930ead)) (q (w 0x1dcc00b81030e29 0x1dcc01d84d081df 0x1243ab80170e2a 0x1ea40008050802f) (w 0x12a00bc0170d9a 0x3bc00b403b8abe 0x5e02487570126 0x372025c1430f1d))) (q (q (w 0xac3c7405180a2 0xa6c38a8169105e 0xac44b988d3000e 0x5e0248757002e) (w 0x1f32015c3b10e29 0x20bc01d802b150a 0x1d5c043882d01a6 0x162c00087a90092)) (q (w 0x5c2ed85d9109a 0x1ea40248757010e 0xc441740178002 0x1d5c00b881b000e) (w 0x12a00bc0bb0092 0x2fcc00f82b10536 0x1e02015c0490eae 0x225c0de40318092)))))))) (q (q (q (q (q (q (q (w 0x8840cc82bd119a 0xac01887a88077 0x1c00b86cd105e 0xe2003c0490eae) (w 0x1c02840178132 0xae048801e800f 0x1fa018c14d003d 0x144435640398562)) (q (w 0xb42024c7110002 0xa84010404b8322 0x144273871280a3 0x1d419980210096) (w 0xc6c02883328097 0x10dc3814051800e 0x5c422187028123 0x29442b480910127))) (q (q (w 0x8400380510e26 0x294404940518096 0x1bf400380490042 0xb4025870500a2) (w 0xb601080510dfa 0x7ca024c09b003d 0x4441df82890026 0x1e8c10a87928097)) (q (w 0x52419c40518552 0x15c40034091800e 0x26e2b980068127 0x2ee47a82831251) (w 0x1e8a069c0810f45 0x15ca06ec21b0312 0x23404880070176 0x1e4c06987a68123)))) (q (q (q (w 0x34e07881ca8177 0x3be37e80010e09 0x1b12081c0350f4d 0x24c40f4410b88fe) (w 0xc0048123021e 0x7a001c0e706f6 0x10fc00f4009887a 0x44e1508332821f)) (q (w 0x4662a582450b45 0x1a08dc107003d 0x28cc0f5412385ba 0x4c61498784825b) (w 0x1a099c9eb000d 0x3b4011413b9172 0x3b617487f30042 0x22a0a6c56f000d))) (q (q (w 0xa94101408b8222 0x29c402e40ed81da 0x83c003808b027a 0x4a423682eb06ee) (w 0x7a088c0450122 0x6ac1de4129903a 0x566159882a82a7 0x98a0afc871000d)) (q (w 0x15413b416394ee 0x7a02ac24b0066 0x59650782af0122 0xa9c1548ba90069) (w 0xef418c8bce82e3 0x114034839b02e2 0xaa415280350132 0xa9c00f82e9039e))))) (q (q (q (q (w 0x5841fb882a82e3 0x2a020b0c03505d2 0x88459b8523078a 0x1f2c1fd882a82f7) (w 0x200c189815102f6 0x5a4030812102e2 0xefc12880fd07ce 0xba401a80990026)) (q (w 0xaa4153801f054a 0x584519804a81fb 0x414030811500ba 0x12e01a8099008a) (w 0x1140f480fd104d 0xd4030804b00da 0xa9417481cf0552 0x5a07ec2a7003e))) (q (q (w 0xa1c1428a9d007e 0x3f404c804500d2 0x12c035806f00da 0x2640228061020a) (w 0xba40e782a9006a 0x2eac15282a7003e 0xa9c15480350746 0xfc1af8014802f)) (q (w 0xbc57a803f86b6 0x5540ae867b05ba 0x2340228091000e 0xf1417e404b803e) (w 0x196c19b84670c0a 0x1784304863f0222 0xc241eb837f0bde 0xec4d983490f96)))) (q (q (q (w 0x66c00a881902d2 0xbc54e835b06be 0x1ae407f805d01d6 0x20ac045813d008a) (w 0x106c5d580d3000e 0x7c048808d0d4e 0x5c0258771047a 0xa9415382e9039e)) (q (w 0xf9c15488270442 0x22c003401584a2 0x3a4022c05d0077 0x23400a817f034e) (w 0x7c00b8091054a 0x5617481cf054e 0x174083802f007d 0x11c0458289027a))) (q (q (w 0x236c57a800701d2 0xfe048808d0572 0x3fc03980eb0431 0xdc0bf814901c2) (w 0xa2a01bc08d0082 0x1c47a808b08be 0xfc00a80370122 0xa9417481cf002e)) (q (w 0x56153801f0552 0x7c00a881d0ad2 0x14240494015854e 0xde0768798802f) (w 0x77a01fc0211471 0x150c3e1404b875a 0x76470801c80c3 0x692029c0530f11)))))) (q (q (q (q (q (w 0x640db4069802a 0x6600c80d680d7 0x1a036c2d3000d 0xb54003406f859a) (w 0x22e16b800680e7 0x7a003c2e1000d 0x3ac00f408d81d2 0x34e227801e8123)) (q (w 0x7a023c047003d 0x52c00f408f811e 0x3860a4801e81af 0x7a074c14f003d) (w 0x26400f4097812e 0x106020801e8133 0x7a075c13f003d 0x112400f40ed8872))) (q (q (w 0x7e0a8801e81fb 0x1e4a078c0f108a9 0x1bec33340ff8a06 0x53428d809a820b) (w 0x140c2828792820f 0x3740c8879f09da 0x1e8c0b481850dfa 0x98c09281070042)) (q (w 0x41c00884988223 0xadc04b40118222 0x45427387a6822b 0x4600881110042) (w 0x1bf420b80dd01fd 0x1e8c27684830a9e 0x5a409281070042 0xe843cf40118022)))) (q (q (q (w 0x46083801101ff 0x1dd2088c1070905 0x8fc11e812183ee 0x12f2092c0110e7a) (w 0x95c2ec884d1632 0x1e8c16d8401024a 0x23843c9808702ee 0x4439e81110dfa)) (q (w 0x15a420d88c4824b 0x195432985dd0b16 0x118c0eb413d810e 0x1ac51789c710a6) (w 0x189c2da858b0c1a 0x95c2ea85db0bb2 0x14e429b830b0f36 0x29d43d880b508ea))) (q (q (w 0x4f458c848b091e 0x1e4434d81250f4e 0x21c0bb87a30052 0x44437e88e10f26) (w 0x1e9a014c0110e7a 0xa43d184e910ee 0x1cf401c803c8053 0x3b431c40398022)) (q (w 0xad4018805301fa 0xe4008873d0f4e 0x1e6a018c0290d6e 0x1e9c42883911282) (w 0x1cf43c980510612 0x1adc08886fd0022 0x1adc4b180310052 0xe441d440118052))))) (q (q (q (q (w 0x41c00880fe8053 0x2ce2018c1450023 0xecc31381270c7a 0xc94183813710a6) (w 0x11dc27481c50522 0x19454581008073 0x2adc162403d8cb6 0x55c39e865b007a)) (q (w 0x194c08e80390f3e 0x179432e868d0cde 0x1bf41c081930342 0x2ca4054862d0382) (w 0x1adc3c8869b0eb6 0xdfc01887a707fe 0xfec3c98321096a 0xfdc1f2879b0f46))) (q (q (w 0x18aa01ec011006e 0x1472028c1d110a6 0x48c02884ef002e 0x47401c80670eea) (w 0x1974346866f0ca6 0x1e9c1ff86b70f22 0xc8425a837f0062 0x1e6c3d183fb0f26)) (q (w 0x4401b83f707ca 0x1a6c1bc85ff007a 0x177412b873c802f 0x1e7c062868f030e) (w 0x214c183835901e6 0x1e4434d811d0216 0x1e9c1fb83ff0d6e 0xc843d184b50062)))) (q (q (q (w 0xf943cd83fb0f26 0xe601e8011006e 0x214c274850b0a39 0x1a1433280f303a2) (w 0x14cc01c865910b6 0xf3c1e886fd0a76 0xe945cf8b431416 0x5c307862f0c8a)) (q (w 0x1e4434d83790bfe 0x12d41bf80310f4e 0xf943cd83210702 0x1adc3d183fb0f26) (w 0x4401b83f707fe 0x49c22c81c6802f 0x13a40d4879e8073 0x75c18186fd09c2))) (q (q (w 0x19945cf8a0b009e 0x5c2878aeb0c0e 0x1e9c1ff86b70072 0x12d41fb837f0062) (w 0xfec3c983210f46 0x4401b83e50f36 0x75c27081a8802f 0xd6406f4039809e)) (q (w 0x216c32289ad023a 0xe4332866f0c4e 0x282c18180c30dfa 0xffc35b8b9f1686) (w 0xfdc1bf80310f4e 0x1e4c19087a3096a 0xdc1f2879b07f6 0x149201cc79f0022))))))) (q (q (q (q (q (q (w 0x216c33484ab03e2 0x13e28786070c16 0x143c02784e30071 0xfdc1bf80310f4e) (w 0x1e4c19087a3096a 0xdc1f2879b07f6 0x161c00c40398022 0x45c5a188530186)) (q (w 0x20ea00cc32106fe 0x19344d684a9016e 0x181c304862710b6 0x195c183850b0032) (w 0xdfc23b84e916b2 0x24a00cc0a30642 0x1e9c01e88b70246 0x7ec056404f8062))) (q (q (w 0x12ac292847f09de 0x13c28484a50a3a 0x216c33489ad023a 0x1a6c303860b0c4e) (w 0xdfc01887a70f22 0xc843d184b507ee 0xf413283fb0f26 0x1adc1f2879b014e)) (q (w 0xe4008803707fe 0x9040858256809f 0x192439e885b0bba 0x7441ac81870c7a) (w 0x30437e85ff0afe 0x282c1bc834f0186 0x1e7c02781171686 0x29c05180390032)))) (q (q (q (w 0x1adc3c8869b002e 0xdfc01887a707fe 0xc843d184b507ee 0xf943cd83fb0f26) (w 0x5e01e8011006e 0x120a00cc4830df9 0x54c0d14039802e 0xf6010842502e6)) (q (w 0x1cf405d897900d1 0xc7424c803d01ca 0x1e4c1fb80310f46 0xdc1ff86b707f6) (w 0x126201ec0170022 0xdc18e803d001e 0xe437e80170022 0x1d6c127888a801f))) (q (q (w 0x1f409381930036 0x172406580cd037e 0x26ec3ba81af0b5e 0x1e4434d829d02ee) (w 0x1e7c27483f707ca 0x1e8c01887a7001e 0x1adc1fd8793004e 0xe6008803707fe)) (q (w 0x3740ba8b070ce1 0xe40e980210176 0xffc35b83fb0f26 0x1e7c008803707ee) (w 0x5c00c8031001e 0x3c0548120801f 0xf941ff86b70f36 0x1e9c14e8011006e))))) (q (q (q (q (w 0x297c33440198062 0x74c01080bb01ba 0x120c37e80270032 0x5c00780a90eb6) (w 0xfdc3c9879b0d6e 0xdc1fd83e507fe 0x3e2a880310022 0x35c17c40118f4a)) (q (w 0x66089882a802f 0x38c06d83ed0179 0x22c039805c8063 0xf602682f88073) (w 0x19aa027c01503a5 0x401b809d0402 0xda028c04f05d2 0x1441748001089a))) (q (q (w 0x14e0d5849a80a3 0xba400080fb006d 0x14447c4065809e 0x146027824d00ca) (w 0xa2a032c06d0125 0x4a42b44067811a 0x23c024817880d3 0x1ce010881680d7)) (q (w 0x4c2003c00700cd 0x972033c073049a 0xaac03382e900d6 0x2944078406780e6) (w 0x1ae2b381410ad2 0xdea039c2350071 0x8406a8819022a 0x21e15081c880fb)))) (q (q (q (w 0x23603782a10f09 0xbcc02c838d0125 0x8403e808d05e2 0x19c3cf80d51032) (w 0xe40ad8b1e80b3 0x156036805480cf 0x11e06980470235 0xa02cc059102d)) (q (w 0x4ec199400381ea 0x1d34034807d8536 0x60417c406980b2 0x1424032408d809a) (w 0x543a640658a42 0x1a43cf80a380b2 0x28c09d879e80d3 0x16414e874c8147))) (q (q (w 0x11c202cc0691032 0x1e12034c3f701b2 0xbca02cc0a300b2 0x3a051c04d00de) (w 0x543d240a7802a 0x1e92053c0a70153 0x74c0578511055a 0x2bc02740ad814e)) (q (w 0x144403f882a816b 0x8402740b7815a 0x4405dc0010d92 0x123c58487c8817b) (w 0xfd40b483030442 0x7fc36488251702 0x124010812d04c6 0x2f401b80d90022)))))) (q (q (q (q (q (w 0x1fc008804f00b2 0x26408d40bd816e 0x1c02e8041003e 0x36414b873b0076) (w 0x14418a8051002a 0xee11386ca803f 0x10600882ad0179 0x10401a853d1055)) (q (w 0xd605b801100fe 0x3bc024805104b9 0x2dc35680150dee 0x1cf201ac0350dfa) (w 0x89c3d34041856a 0x1dd2020c04100bb 0xd402082a314f6 0x13e027804180ba))) (q (q (w 0x17602082af0069 0x10401a82ab015d 0xabc01d404f809e 0xd401b804f0002) (w 0x54050407f8082 0x844124099855e 0x2de02883148143 0x13c04c805d0076)) (q (w 0xd6020803500fe 0xdea011c0150045 0x11041dc4041812e 0xd41fc8095122e) (w 0x1160038044809f 0x4405a80bb006d 0x1fe00a86b080bb 0x20aa04bc2ad0021)))) (q (q (q (w 0x25e02e80970a22 0x17400082ad0075 0x89c0088097006e 0x2b4053875480bb) (w 0x25c027805c812f 0xe8c0b68212809f 0x29c35880c7055e 0x13c365805d006a)) (q (w 0x1b2c00882ad0022 0xabc00f4035809e 0x4401a805d055a 0x14418a805c803f) (w 0xd400a801f0eaa 0x7e02e82090022 0x1b2201ac13b07d1 0x232027c021015e))) (q (q (w 0x14604d801f0116 0x2ca01ac03503a5 0x74c028801f0146 0xec28187ca80bb) (w 0x87419984010542 0x28c0ba855109da 0x4e40168511004a 0x47c00280308117)) (q (w 0x134047826305e6 0x22c09d8018800b 0x14400f805900ba 0x7c02680690063) (w 0x17602881d302b2 0x341de853f0901 0x982006c4dd0656 0xfd451983bf0026))))) (q (q (q (q (w 0x1f24052800c80d3 0x20ac3b786c900d2 0x18c08d853d0e22 0x1740248055000a) (w 0x134028803101b2 0x74a002c01f00b2 0x50c5eb400d856a 0xc6002801f0d96)) (q (w 0x11d4401839106d9 0x238409d87cb0666 0x1644b98031003a 0x2243538713003e) (w 0x57c3b8401d800a 0x7c00687f5003a 0x74c15881d3000a 0xdf401d400d800a))) (q (q (w 0x4e4288854f056e 0x36002800d0042 0x7c00ec13b03b1 0x14006882b0063) (w 0xee03e81d2801b 0x12006c53d0019 0x16006882b0062 0xe32006cbd70e75)) (q (w 0xc617982f1028e 0x26c00f80670009 0xc60188092800b 0xbe45288b3d0161) (w 0xc401c815b0ace 0x3a002c005003e 0x3e0e980a90046 0xab408189630f95)))) (q (q (q (w 0xb40108025117e 0xab4027401f806e 0x3c008801f1056 0x9200fc059000a) (w 0x112011c50903da 0xbc336403181c2 0xac1568007008a 0x59415782ad0062)) (q (w 0x1d12003c3c900fe 0xc414580470122 0xf24015824f0246 0x1fc00a819d055e) (w 0x1e008801f000e 0x1c00889cb003d 0xac03a82128057 0x1e0038011003e))) (q (q (w 0x1b2c00f885f1055 0x2dc0e94007800e 0x7e0008037002a 0x3a003c0070022) (w 0x1c273802b809e 0xc601089d4805f 0xdc00a81d309ce 0xbc00380110002)) (q (w 0x2600487de800f 0x56008801f0055 0x3a00fc39f0945 0x52003c0070082) (w 0x1e00880070556 0x35c1798073002d 0x20aa008c2b1001f 0x441c24015856e))))))))) (q (q (q (q (q (q (w 0x6d400388b1017e 0x5e4b188248023 0x7b419985090265 0x20ec32786690542) (w 0x1c440ba84e71056 0x5c00389630022 0x2c9c2a7401180b2 0x3c015c711002f)) (q (w 0x32017c011000e 0x74c01780d10532 0x36008802b000e 0x193c3b7866900c9) (w 0x252410e8aef06fe 0x5c41287c909da 0x74c0088007000a 0x3602c800d036a))) (q (q (w 0x139c03b88bb001d 0x1c42007c007001a 0x340078017805a 0x19a40408824801b) (w 0x1f2441587a10c9e 0x139c00681b505da 0x3602c80050022 0x1c0e9813b0165)) (q (w 0x15441fd8b26801f 0xe2008c8250a9e 0xae17882f901d2 0xccc016c06f00b5) (w 0xe407582f2805f 0xac11a89bf006f 0xbc14f8041802e 0x44012402f802e)))) (q (q (q (w 0x15457780f88023 0x139c01781b50022 0x4602c8007001e 0x2c9c1be83fb0271) (w 0x1b2c415854f0aa2 0xbc0da8011056e 0x1c006800f09ce 0x3c0208006801b)) (q (w 0x5c24180148023 0x139c007800d0022 0x209442f80248023 0x209a00ac00f09ce) (w 0x197c3b6402f89ce 0xadc0158055041e 0x22543e387ff004e 0x13d4412802506ae))) (q (q (w 0x54363802f0abe 0x5d4007800d000e 0x20aa00ac0590022 0x9600684c109ce) (w 0xc24329858b0051 0x200c09c89510856 0x20ac3e5894110be 0x14012800b09ce)) (q (w 0x13b40088175000e 0x2e0078059002a 0x3427385051055 0x1f2c28186ca804b) (w 0x164276817509ce 0x2c0088015043a 0x12743354029804a 0x12412e82630026))))) (q (q (q (q (w 0x4e00780290272 0x1b2a014c06b0009 0x4e4014882b15b2 0xa6009800b001e) (w 0x1b401984570125 0x22544018afd0ee2 0x1b2c2a78027025e 0xa4273882b0f96)) (q (w 0x140058013004a 0x5d4007800d000e 0x4400a821d00b2 0x8c09981128017) (w 0x4e421480570cce 0x157c008800f000e 0x36002800b00b2 0x3c0068049010d))) (q (q (w 0x2e00582b70016 0xac05880370301 0x3e0058007001b 0x5a008c0070076) (w 0x2c00380038006 0x200404f801e8027 0x214097816f0192 0x215c4238082802b)) (q (w 0x17c00a85ad0b5e 0x41c04d82b90072 0x1dbc0ea8a650f92 0xc43ef804f06aa) (w 0x154010800500b2 0x4c003800b14a2 0x4c010882a8027 0x42009c00b0022)))) (q (q (q (w 0x4200ac00b009e 0xe003800b0006 0x5e00580a10021 0xe3c1a2858b1499) (w 0xa5428f84a30372 0x1bc50480930a12 0x33c04f82a30666 0x20042d786670192)) (q (w 0x85410f80f70f92 0x8435287b5010a 0x7e097842f09d2 0x7c3f982a30359) (w 0x540018017001e 0x16400280070026 0xe008800b0042 0x84001822b0edd))) (q (q (w 0x7fa001c00b0022 0x1602480d30632 0xa003ca3902c5 0x107c488400b890a) (w 0x3e00183ad0e22 0x180c09a863503f9 0x22008c2fd12ea 0x1240c68b6f000a)) (q (w 0x2afc00c40058006 0x762002c049000a 0x1d92004c003031e 0x63405c8b6f086a) (w 0x1e400440138006 0x78423787c912fa 0xadc001842f025e 0x4e04e80128013)))))) (q (q (q (q (q (w 0x98418e805316dd 0x6440018013075a 0x2094004809d0006 0x20ac00781d3000a) (w 0x2545698002800b 0x160e980050d92 0xa004c1b30005 0x63c001400f8ef6)) (q (w 0x5629780028027 0xa00bc3ad0005 0xe840014019883e 0x860fa8002803f) (w 0xa011c52b0005 0x12c001402580c2 0x2e005817c8053 0xa015c1e30005))) (q (q (w 0x543d24003938a 0x1600f8004802b 0xacc05482b50019 0x160cb855f000a) (w 0x12006c15f0151 0x241bd4005803e 0xac401040098032 0xbe01a882a8033)) (q (w 0xbc01681d9000d 0x4a003c82b036a 0x13c443e4013807e 0x2b2c1b7402d8102) (w 0x215c32083831266 0x182c29683930212 0xcfc56681810c0e 0xac0118303021a)))) (q (q (q (w 0x2ac55684e109ca 0x9c0738429002e 0x462011c55d06fe 0x2c00881670722) (w 0x6c01581bf03ae 0x282c19f8acb0606 0x18343228ab100f6 0x1a342c685d10c16)) (q (w 0x8c34786890d16 0xdfc00983330aba 0xa43e48027142a 0x1a9400b804f104a) (w 0x143f9876f0f6a 0xba005c2510e22 0x1e408240118052 0x2094012808109e2))) (q (q (w 0x10a400b824d0a8a 0x157419980050fe6 0x443e48825005a 0x1c388802f0016) (w 0x143f9882b0852 0x15b2003c82b002a 0x15a2005c007120a 0x1c005800f021e)) (q (w 0x1c0e980190017 0x1482004c009001f 0x1f241bf816b0ce2 0x2140a685090052) (w 0x8742b386c909c2 0x1ed40108003104a 0x2438880050fe6 0x1dbc003800f0016))))) (q (q (w 0x1e07e87de8007 0x26c01c838b0fbd 0x26001812b0006 0x4ac01c80710079) (w 0x2e02680ed0136 0xc005804d0011 0x1e001800b000e 0x1e003801d1055)) (q (w 0xd0c00380430f49 0x1e0af80038006 0x26001800d03a5 0x1e9400088bd0d91) (w 0x92c00287f3000e 0x41c00f80030012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h63 h64 h66 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4144 u60 60),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u71 Z1165 71),Z2266,Z3644⟩,⟨Z450,Z1484,(R u121 Z2516 121),Z3868⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1678 1) 37),(R (R Z2800 u117 117) u120 120),Z3988⟩,⟨(R u66 Z902 66),Z2029,Z3325,Z4057⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,Z1200,Z2333,Z3712⟩,⟨Z496,(R u30 Z1509 30),Z2613,Z3927⟩,⟨Z758,Z1773,(R Z2882 u52 52),Z4005⟩,⟨Z935,(R (R Z2112 u73 73) u97 97),Z3390,Z4074⟩⟩,⟨⟨Z287,(R u57 Z1244 57),Z2366,Z3760⟩,⟨Z548,Z1564,(R Z2644 u123 123),Z3953⟩,⟨Z788,Z1852,(R u121 Z2943 121),Z4022⟩,⟨(R (R Z995 u28 28) u52 52),Z2170,Z3501,Z4107⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1339 u94 94) u122 122),Z2435,Z3811⟩,⟨(R Z597 u92 92),Z1595,Z2753,Z3970⟩,⟨Z809,(R u101 Z1937 101),(R u30 Z3167 30),Z4040⟩,⟨Z1105,Z2250,Z3574,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4148,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u71 Z1172 71),Z2271,Z3653⟩,⟨Z459,(R (R Z1495 u94 94) u125 125),(R (R Z2562 u52 52) u58 58),Z3876⟩,⟨Z705,Z1726,Z2806,Z3992⟩,⟨(R u66 Z906 66),Z2050,Z3335,(R Z4061 u120 120)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z4164 u63 63) u120 120),(R Z162 u2 2),(R Z162 u2 2)⟩,Z1209,Z2341,Z3718⟩,⟨Z503,(R u30 Z1513 30),(R Z2618 u52 52),(R Z3937 u63 63)⟩,⟨Z768,Z1799,(R u57 Z2919 57),Z4009⟩,⟨Z950,(R (R Z2138 u44 44) u58 58),Z3424,(R Z4078 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1251 57),Z2370,Z3764⟩,⟨(R (R Z569 u28 28) u44 44),Z1581,Z2676,(R Z3957 u60 60)⟩,⟨Z795,Z1870,(R u57 Z3014 57),Z4026⟩,⟨(R Z1017 u92 92),Z2190,Z3509,(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 Z363 71),Z1359,(R (R Z2458 u44 44) u64 64),Z3828⟩,⟨Z628,Z1606,Z2764,Z3974⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4044⟩,⟨(R Z1123 u94 94),Z2254,Z3610,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4152 u63 63),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1183,(R u37 Z2278 37),Z3660⟩,⟨Z479,(R u30 Z1501 30),Z2568,Z3881⟩,⟨(R u7 Z725 7),(R u66 Z1751 66),Z2850,(R Z3996 u60 60)⟩,⟨(R u66 Z910 66),(R u57 Z2067 57),Z3352,Z4065⟩⟩,⟨⟨(R u66 Z179 66),Z1220,Z2346,Z3724⟩,⟨Z519,(R u30 Z1517 30),Z2626,Z3942⟩,⟨Z774,Z1818,(R u57 Z2923 57),(R Z4013 u120 120)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2143 u44 44) u58 58),Z3434,Z4091⟩⟩,⟨⟨(R u7 Z316 7),Z1288,Z2374,Z3780⟩,⟨Z573,Z1585,Z2683,Z3961⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4030 u120 120)⟩,⟨(R Z1021 u92 92),(R Z2195 u44 44),Z3515,Z4115⟩⟩,⟨⟨(R u71 Z370 71),(R Z1365 u28 28),(R (R Z2484 u111 111) u128 128),Z3832⟩,⟨Z652,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2768,Z3978⟩,⟨Z873,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4048⟩,⟨(R u7 Z1135 7),Z2258,Z3616,(R Z4136 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4156,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R (R Z2325 u111 111) u125 125),Z3689⟩,⟨(R u66 Z484 66),(R u30 Z1505 30),(R Z2591 u122 122),Z3907⟩,⟨(R u71 Z739 71),(R u66 Z1756 66),Z2863,Z4000⟩,⟨Z922,(R u57 Z2080 57),Z3384,Z4070⟩⟩,⟨⟨Z186,(R Z1233 u120 120),Z2359,Z3756⟩,⟨(R (R Z541 u67 67) u73 73),Z1553,Z2636,Z3948⟩,⟨Z778,(R Z1840 u44 44),(R u57 Z2927 57),Z4017⟩,⟨Z982,(R Z2166 u122 122),Z3463,(R Z4101 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z1322,Z2389,Z3786⟩,⟨Z585,Z1590,(R Z2694 u120 120),Z3965⟩,⟨Z803,(R u37 Z1911 37),(R u57 Z3110 57),Z4034⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R Z2219 u111 111) u123 123),Z3568,(R Z4124 u120 120)⟩⟩,⟨⟨Z440,(R (R Z1391 u92 92) u123 123),(R u57 Z2493 57),Z3841⟩,⟨Z680,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2796,Z3982⟩,⟨Z882,Z2022,Z3317,Z4053⟩,⟨(R u7 Z1148 7),Z2262,Z3620,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4145,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u71 Z1167 71),Z2267,Z3645⟩,⟨Z452,Z1485,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3873⟩,⟨(R Z702 u94 94),Z1712,(R (R Z2801 u117 117) u120 120),Z3989⟩,⟨Z903,Z2030,Z3327,Z4058⟩⟩,⟨⟨⟨Z159,(R Z4161 u63 63),Z159,Z159⟩,Z1201,Z2335,Z3713⟩,⟨Z497,(R u30 Z1510 30),Z2614,(R Z3931 u120 120)⟩,⟨Z762,Z1787,(R Z2883 u64 64),Z4006⟩,⟨Z938,Z2117,Z3401,(R Z4075 u120 120)⟩⟩,⟨⟨Z289,(R u57 Z1245 57),Z2367,Z3761⟩,⟨Z551,Z1565,(R Z2645 u123 123),Z3954⟩,⟨Z790,Z1866,(R u121 Z2944 121),Z4023⟩,⟨(R (R Z996 u28 28) u52 52),Z2187,Z3505,Z4108⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2437,Z3823⟩,⟨(R Z598 u92 92),Z1597,Z2754,Z3971⟩,⟨Z810,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z4041⟩,⟨Z1106,Z2251,Z3577,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4149 u120 120),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u71 Z1174 71),Z2274,Z3654⟩,⟨(R Z465 u2 2),(R (R Z1496 u94 94) u125 125),(R (R Z2563 u52 52) u58 58),Z3877⟩,⟨(R u7 Z713 7),Z1729,Z2807,Z3993⟩,⟨(R u66 Z907 66),Z2052,Z3337,(R Z4062 u60 60)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4165 u60 60),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1210,Z2342,Z3719⟩,⟨Z509,(R u30 Z1514 30),(R Z2619 u52 52),Z3939⟩,⟨Z769,(R (R Z1813 u67 67) u97 97),(R u57 Z2920 57),Z4010⟩,⟨Z952,(R (R Z2140 u44 44) u58 58),Z3427,Z4085⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1265 121),Z2371,Z3775⟩,⟨(R (R Z570 u28 28) u44 44),Z1582,Z2677,Z3958⟩,⟨Z796,(R u37 Z1873 37),(R u57 Z3015 57),Z4027⟩,⟨(R Z1018 u92 92),(R Z2191 u44 44),Z3510,Z4112⟩⟩,⟨⟨(R u71 Z365 71),(R Z1362 u28 28),(R (R Z2460 u44 44) u64 64),Z3829⟩,⟨Z635,(R (R Z1631 u28 28) u64 64),Z2765,Z3975⟩,⟨Z865,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4045⟩,⟨(R Z1124 u94 94),Z2255,Z3613,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4153,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1186,(R u101 Z2307 101),Z3663⟩,⟨(R u66 Z480 66),(R u30 Z1502 30),Z2580,Z3897⟩,⟨Z728,Z1752,(R (R Z2855 u117 117) u120 120),Z3997⟩,⟨Z917,(R u57 Z2070 57),Z3353,Z4067⟩⟩,⟨⟨(R u66 Z180 66),Z1222,Z2348,Z3752⟩,⟨Z525,(R u30 Z1518 30),Z2627,Z3943⟩,⟨Z775,Z1819,(R u57 Z2924 57),(R Z4014 u60 60)⟩,⟨(R (R Z969 u67 67) u81 81),Z2145,Z3436,(R Z4095 u120 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1293 30),Z2375,Z3782⟩,⟨Z577,Z1586,Z2687,Z3962⟩,⟨Z800,(R u101 Z1891 101),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4031 u60 60)⟩,⟨(R Z1022 u92 92),Z2200,Z3545,Z4116⟩⟩,⟨⟨Z386,(R Z1366 u28 28),(R (R Z2485 u111 111) u128 128),Z3833⟩,⟨(R u30 Z664 30),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2770,(R Z3979 u63 63)⟩,⟨Z875,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4049 u63 63)⟩,⟨(R u7 Z1137 7),Z2259,Z3617,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4157 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1193,Z2329,Z3707⟩,⟨Z485,(R u30 Z1506 30),(R Z2592 u122 122),Z3909⟩,⟨(R u71 Z742 71),(R u66 Z1757 66),Z2869,Z4001⟩,⟨Z924,(R u121 Z2093 121),Z3385,Z4071⟩⟩,⟨⟨Z187,Z1235,Z2361,Z3757⟩,⟨(R (R Z543 u67 67) u73 73),Z1554,Z2639,Z3949⟩,⟨Z782,(R (R Z1842 u44 44) u52 52),(R u57 Z2928 57),Z4018⟩,⟨(R Z991 u28 28),(R Z2167 u122 122),Z3469,Z4103⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2395,Z3789⟩,⟨(R Z593 u92 92),Z1591,(R Z2696 u120 120),Z3966⟩,⟨Z804,(R u101 Z1933 101),(R u57 Z3111 57),Z4035⟩,⟨Z1076,(R Z2220 u123 123),Z3569,(R Z4125 u120 120)⟩⟩,⟨⟨Z441,(R (R Z1392 u92 92) u123 123),(R u57 Z2497 57),Z3854⟩,⟨Z682,(R u37 (R u1 Z1666 1) 37),Z2797,Z3983⟩,⟨(R Z885 u2 2),Z2023,Z3319,Z4054⟩,⟨(R u7 Z1149 7),Z2263,Z3632,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4146 u63 63),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u71 Z1169 71),Z2268,Z3651⟩,⟨Z453,Z1487,Z2541,Z3874⟩,⟨(R Z703 u94 94),Z1723,(R (R Z2802 u117 117) u120 120),Z3990⟩,⟨(R u66 Z904 66),Z2031,Z3328,Z4059⟩⟩,⟨⟨⟨Z160,(R (R Z4162 u60 60) u120 120),Z160,Z160⟩,Z1202,Z2336,Z3715⟩,⟨Z499,(R u30 Z1511 30),(R Z2615 u52 52),(R Z3933 u60 60)⟩,⟨Z764,Z1788,(R (R Z2884 u52 52) u64 64),Z4007⟩,⟨Z940,Z2126,Z3410,(R Z4076 u60 60)⟩⟩,⟨⟨(R u66 Z290 66),(R u57 Z1248 57),Z2368,Z3762⟩,⟨Z557,(R Z1577 u63 63),(R Z2646 u123 123),Z3955⟩,⟨Z791,Z1867,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4024⟩,⟨Z999,Z2188,Z3506,Z4109⟩⟩,⟨⟨(R u7 Z341 7),Z1341,Z2439,Z3826⟩,⟨Z602,Z1598,Z2755,Z3972⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4042⟩,⟨Z1109,Z2252,Z3578,(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4150 u60 60),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u71 Z1175 71),Z2275,Z3656⟩,⟨(R u66 Z477 66),(R (R Z1497 u94 94) u125 125),(R (R Z2565 u52 52) u58 58),Z3878⟩,⟨(R u7 Z722 7),(R Z1735 u2 2),Z2810,Z3994⟩,⟨Z908,(R Z2058 u120 120),Z3339,Z4063⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4166 u60 60) u63 63),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1213,Z2343,Z3721⟩,⟨Z512,(R u30 Z1515 30),Z2621,Z3940⟩,⟨Z770,(R (R Z1814 u67 67) u97 97),(R u57 Z2921 57),Z4011⟩,⟨Z961,(R (R Z2141 u44 44) u58 58),Z3432,Z4087⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1268 121),Z2372,Z3776⟩,⟨(R (R Z571 u28 28) u44 44),Z1583,Z2681,(R Z3959 u63 63)⟩,⟨Z797,(R u37 Z1879 37),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4028⟩,⟨Z1019,(R Z2193 u44 44),Z3512,(R Z4113 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1363 u28 28),(R (R Z2461 u44 44) u64 64),Z3830⟩,⟨(R (R Z647 u69 69) u73 73),Z1640,Z2766,(R Z3976 u120 120)⟩,⟨Z866,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4046 u120 120)⟩,⟨(R Z1126 u94 94),Z2256,Z3614,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4154 u120 120),(R u66 Z87 66),(R u66 Z87 66)⟩,Z1187,(R u101 Z2311 101),Z3665⟩,⟨Z482,(R u30 Z1503 30),(R Z2588 u122 122),Z3901⟩,⟨(R u71 Z733 71),(R u66 Z1753 66),(R (R Z2856 u117 117) u120 120),(R Z3998 u63 63)⟩,⟨Z919,(R u57 Z2074 57),Z3359,Z4068⟩⟩,⟨⟨(R u66 Z183 66),Z1225,Z2356,Z3753⟩,⟨Z529,(R u30 Z1519 30),Z2632,Z3944⟩,⟨Z776,Z1822,(R u57 Z2925 57),Z4015⟩,⟨Z970,Z2156,Z3437,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1305 30),Z2377,Z3783⟩,⟨Z579,Z1588,Z2688,Z3963⟩,⟨Z801,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4032⟩,⟨Z1051,Z2205,Z3563,Z4118⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1389 u92 92) u123 123),(R (R Z2486 u111 111) u128 128),Z3835⟩,⟨(R u30 Z671 30),(R (R Z1656 u94 94) u128 128),Z2771,Z3980⟩,⟨Z877,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4050⟩,⟨(R u7 Z1139 7),Z2260,Z3618,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4158 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1195,Z2330,Z3708⟩,⟨(R u66 Z486 66),(R u30 Z1507 30),(R Z2593 u122 122),Z3923⟩,⟨(R u71 Z745 71),(R u66 Z1758 66),(R (R Z2880 u52 52) u64 64),Z4002⟩,⟨Z926,(R u121 Z2096 121),Z3386,Z4072⟩⟩,⟨⟨(R u66 Z284 66),(R u57 Z1239 57),Z2362,Z3758⟩,⟨(R (R Z545 u67 67) u73 73),Z1558,(R Z2641 u123 123),Z3951⟩,⟨Z785,(R (R Z1843 u44 44) u52 52),(R (R u57 Z2929 57) u58 58),Z4019⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2168 u122 122),Z3488,Z4105⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2406 u63 63),Z3791⟩,⟨(R Z595 u92 92),Z1592,(R Z2699 u120 120),Z3968⟩,⟨Z806,(R u101 Z1934 101),(R u57 Z3112 57),Z4038⟩,⟨(R u30 Z1091 30),(R (R Z2221 u111 111) u123 123),Z3570,(R Z4126 u60 60)⟩⟩,⟨⟨Z443,(R Z1393 u123 123),(R u57 Z2499 57),Z3861⟩,⟨Z696,(R u37 (R u1 Z1672 1) 37),Z2798,Z3984⟩,⟨(R Z889 u2 2),Z2025,Z3321,Z4055⟩,⟨(R u71 Z1161 71),Z2264,Z3635,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4147,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u71 Z1171 71),Z2269,Z3652⟩,⟨Z456,Z1490,Z2560,Z3875⟩,⟨(R Z704 u94 94),Z1724,(R (R Z2803 u117 117) u120 120),Z3991⟩,⟨Z905,Z2035,Z3333,Z4060⟩⟩,⟨⟨⟨Z161,(R Z4163 u120 120),Z161,Z161⟩,Z1205,Z2340,Z3716⟩,⟨Z500,(R u30 Z1512 30),(R Z2616 u52 52),Z3935⟩,⟨Z765,Z1791,(R (R Z2885 u52 52) u64 64),Z4008⟩,⟨Z948,Z2135,Z3413,Z4077⟩⟩,⟨⟨Z293,(R u57 Z1250 57),Z2369,Z3763⟩,⟨(R Z568 u44 44),Z1580,Z2675,(R Z3956 u120 120)⟩,⟨Z794,Z1868,(R u57 Z3013 57),Z4025⟩,⟨Z1012,Z2189,Z3508,(R Z4110 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z1358,(R (R Z2456 u44 44) u64 64),Z3827⟩,⟨Z605,Z1600,Z2758,Z3973⟩,⟨(R u1 Z821 1),Z1957,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4043⟩,⟨Z1112,Z2253,Z3579,(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4151,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1182,Z2276,Z3658⟩,⟨Z478,(R (R Z1498 u94 94) u125 125),(R (R Z2567 u52 52) u58 58),Z3879⟩,⟨(R u7 Z723 7),(R Z1737 u2 2),Z2813,(R Z3995 u120 120)⟩,⟨(R u66 Z909 66),Z2064,Z3351,(R Z4064 u63 63)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z4167 u63 63),(R u66 Z178 66),(R u66 Z178 66)⟩,Z1219,Z2345,Z3722⟩,⟨Z515,(R u30 Z1516 30),Z2624,Z3941⟩,⟨Z771,(R (R Z1817 u67 67) u97 97),(R u57 Z2922 57),Z4012⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2142 u58 58),Z3433,Z4089⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1274 121),Z2373,Z3778⟩,⟨(R (R Z572 u28 28) u44 44),Z1584,Z2682,Z3960⟩,⟨Z798,(R u37 Z1880 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4029⟩,⟨(R Z1020 u92 92),(R Z2194 u44 44),Z3514,Z4114⟩⟩,⟨⟨(R u71 Z369 71),(R Z1364 u28 28),(R (R Z2482 u111 111) u128 128),Z3831⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1653 u92 92) u94 94),Z2767,(R Z3977 u60 60)⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z4047 u60 60)⟩,⟨(R Z1128 u94 94),Z2257,Z3615,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4155 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1189,(R u101 Z2320 101),Z3670⟩,⟨(R u66 Z483 66),(R u30 Z1504 30),(R Z2589 u122 122),Z3903⟩,⟨(R u71 Z736 71),(R u66 Z1754 66),Z2862,Z3999⟩,⟨Z921,(R u57 Z2076 57),Z3382,Z4069⟩⟩,⟨⟨Z184,(R Z1231 u120 120),Z2358,Z3754⟩,⟨(R (R Z540 u67 67) u73 73),(R u30 Z1520 30),Z2633,Z3945⟩,⟨Z777,(R (R Z1839 u44 44) u52 52),(R u57 Z2926 57),(R Z4016 u63 63)⟩,⟨Z973,(R Z2164 u122 122),Z3439,Z4099⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1312 u28 28) u58 58),Z2383,Z3784⟩,⟨Z581,Z1589,Z2693,Z3964⟩,⟨Z802,(R u37 Z1910 37),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4033 u63 63)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R (R Z2217 u111 111) u123 123),Z3564,Z4120⟩⟩,⟨⟨Z410,(R (R Z1390 u92 92) u123 123),(R u57 Z2490 57),Z3837⟩,⟨Z679,(R (R Z1657 u92 92) u128 128),Z2777,Z3981⟩,⟨Z879,Z2011,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4051⟩,⟨(R u7 Z1146 7),Z2261,Z3619,(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4159 u60 60),Z141,Z141⟩,Z1197,Z2332,Z3710⟩,⟨Z493,(R u30 Z1508 30),Z2594,Z3925⟩,⟨(R u71 Z748 71),Z1765,(R (R Z2881 u52 52) u64 64),Z4003⟩,⟨Z932,(R u121 Z2102 121),Z3388,Z4073⟩⟩,⟨⟨(R u66 Z285 66),(R u57 Z1242 57),Z2365,Z3759⟩,⟨Z546,Z1559,(R Z2642 u123 123),Z3952⟩,⟨Z787,(R (R Z1844 u44 44) u52 52),(R u121 Z2942 121),Z4020⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2169 u122 122),Z3495,Z4106⟩⟩,⟨⟨Z334,(R (R Z1338 u92 92) u122 122),(R Z2408 u63 63),Z3792⟩,⟨(R Z596 u92 92),Z1594,(R u37 Z2703 37),Z3969⟩,⟨Z807,(R u101 Z1936 101),Z3158,Z4039⟩,⟨Z1103,(R (R Z2222 u111 111) u123 123),Z3572,(R Z4127 u60 60)⟩⟩,⟨⟨Z444,Z1447,(R u57 Z2503 57),Z3866⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1677 1) 37),Z2799,Z3987⟩,⟨Z901,Z2028,Z3322,Z4056⟩,⟨(R u71 Z1163 71),Z2265,Z3641,(R Z4143 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
