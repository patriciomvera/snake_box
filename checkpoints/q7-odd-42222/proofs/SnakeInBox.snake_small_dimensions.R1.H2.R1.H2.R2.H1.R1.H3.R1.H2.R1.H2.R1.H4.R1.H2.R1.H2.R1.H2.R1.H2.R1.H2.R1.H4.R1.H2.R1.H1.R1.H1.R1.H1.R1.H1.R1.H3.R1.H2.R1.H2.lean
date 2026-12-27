import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326271) (lf 286725) (lf 286725)) (lf 55528357404707) (lf 98530627489893313900199942) (lf 1013431976714764496)) (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (lf 486415151055273996) (lf 778319) (lf 62129722466349)) (node (node (lf 118208171548823) (lf 126455112319016) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 51682885550102) (lf 132507124760752)) (node (node (lf 1302559) (lf 1695939) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 51132995575837) (lf 2089087))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (lf 25841275035683) (lf 114912455614661) (lf 59380406698020)) (node (node (lf 14026940553) (lf 17046757502) (lf 14026940553) (lf 14026940553)) (lf 385063) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 119307817394325) (lf 126455380754476) (lf 119307817394325) (lf 119307817394325)) (lf 103915996995733) (lf 119311441666201) (lf 17114800375)) (node (node (lf 18144022470681) (lf 16913031292) (lf 18144022470681) (lf 18144022470681)) (lf 483375) (lf 139103322218653) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 876635) (lf 60480052314150)) (node (node (lf 46731190509587) (lf 136349643374616) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 5839151123) (lf 62129856897071)) (node (node (lf 10404369013426501156891) (lf 136351522422836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280857) (lf 9150593986187843141784) (lf 8389615707)) (node (node (lf 87045020344130017658339344) (lf 15301640271) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115490054320) (lf 53332690001951) (lf 3293455))) (node (node (node (lf 112711552966797) (lf 11543085063) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 7315497029) (lf 16040960235)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 50583239688212) (lf 1974385)) (node (node (lf 414348759850450956) (lf 139650460008506) (lf 414348759850450956) (lf 414348759850450956)) (lf 1126002723126591642) (lf 16846119067) (lf 16846119099)) (node (node (lf 123708011454609) (lf 123159664394326) (lf 123708011454609) (lf 123708011454609)) (lf 55531042054213) (lf 53332690051153) (lf 3277089)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 7896134315035445444742) (lf 1013431976446263456)) (node (node (lf 5435957261) (lf 15033171975) (lf 5435957261) (lf 5435957261)) (lf 130304007577741) (lf 1827023) (lf 68726792233005)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (lf 417811) (lf 9076798002144061571222) (lf 1007667)) (node (node (lf 6375596059) (lf 14362894422) (lf 6375596059) (lf 6375596059)) (lf 139100905906333) (lf 105181121531399715726917660) (lf 1148555360443678942))) (node (node (node (lf 1122439) (lf 3227987) (lf 1122439) (lf 1122439)) (lf 56628003282983) (lf 114912455598217) (lf 1933541)) (node (node (lf 1543675923) (lf 98966247473176) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 132506252353737) (lf 130307497500845)) (node (node (lf 119309428007049) (lf 139649520484396) (lf 119309428007049) (lf 119309428007049)) (lf 103366241173652) (lf 123709622493337) (lf 17114783959)) (node (node (lf 53328528793625) (lf 116561655005256) (lf 53328528793625) (lf 53328528793625)) (lf 8523309087) (lf 139103053652125) (lf 3178761))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (lf 26391030824968) (lf 1794253) (lf 130857387475110)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 14698586323) (lf 110621361578709332567638062)) (node (node (lf 102265185861787) (lf 12482797626) (lf 102265185861787) (lf 102265185861787)) (lf 136901614182553) (lf 6241869907) (lf 8523833403)) (node (node (lf 106113677910169) (lf 16107823216) (lf 106113677910169) (lf 106113677910169)) (lf 869298094524989600) (lf 105785658223678075989245982) (lf 3227925))) (node (node (node (lf 253969) (lf 12482723847) (lf 253969) (lf 253969)) (lf 128654538801323) (lf 14027432133) (lf 1941613)) (node (node (lf 116558702772373) (lf 94569274638376) (lf 116558702772373) (lf 116558702772373)) (lf 132503030833321) (lf 990910679573217476) (lf 62129722499121)) (node (node (lf 121506572230797) (lf 12885549120) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472891) (lf 68725987057755) (lf 8389607532)) (node (node (lf 2617548835) (lf 138552827412566) (lf 2617548835) (lf 2617548835)) (lf 97926090784102505085681668) (lf 436900847076114464) (lf 3326245)))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 44535120453701) (lf 6778806307)) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486540) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 18143619751945) (lf 13087637548) (lf 18143619751945) (lf 18143619751945)) (lf 12483723443) (lf 123709622509781) (lf 67076786634802)) (node (node (lf 10805829787) (lf 15302418532) (lf 10805829787) (lf 10805829787)) (lf 4362559535) (lf 139103053766869) (lf 140204243271902))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 972888033719779464) (lf 15839568068)) (node (node (lf 5570224147) (lf 13087473688) (lf 5570224147) (lf 5570224147)) (lf 26941189365801) (lf 8265082710607389065360) (lf 9298240007368015970476)) (node (node (lf 7969822186296669536392) (lf 13087703092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3422871575) (lf 136904298930377) (lf 16712122584)) (node (node (lf 53328528777241) (lf 131954818023496) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 9298167940976811278492) (lf 3178765))) (node (node (node (lf 756688309946753158) (lf 3277179) (lf 756688309946753158) (lf 756688309946753158)) (lf 96768366002312) (lf 1925315) (lf 1925227)) (node (node (lf 29139004465157) (lf 10469531676) (lf 29139004465157) (lf 29139004465157)) (lf 91880723694654925561987088) (lf 51132995625029) (lf 140203907735783)) (node (node (lf 18143888236565) (lf 13893058618) (lf 18143888236565) (lf 18143888236565)) (lf 1116998273120665752) (lf 8255168603) (lf 17114833147)) (node (node (lf 106113677893785) (lf 17047347326) (lf 106113677893785) (lf 106113677893785)) (lf 680003) (lf 140202699612375) (lf 3227927))) (node (node (node (lf 647199) (lf 548871) (lf 647199) (lf 647199)) (lf 59926403964965) (lf 14832738501) (lf 68726792478821)) (node (node (lf 17044108140563) (lf 11274838056) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 990910679573102740) (lf 62129789599792)) (node (node (lf 121506572181645) (lf 123158187999296) (lf 121506572181645) (lf 121506572181645)) (lf 103916399599773) (lf 68725718605853) (lf 139105067180253)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 125907840344261) (lf 53332488618016) (lf 3309867)))) (node (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 88253503491431971867082756) (lf 43985364631620) (lf 1876069)) (node (node (lf 10805715085) (lf 16644104312) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 62128917192721) (lf 139104396091621)) (node (node (lf 17593863929864) (lf 116559775957036) (lf 17593863929864) (lf 17593863929864)) (lf 3557179412) (lf 123709622509769) (lf 2056403)) (node (node (lf 14966579355) (lf 16107724912) (lf 14966579355) (lf 14966579355)) (lf 532511) (lf 139103322218709) (lf 3195139))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 1384489) (lf 876621) (lf 61029808136231)) (node (node (lf 15944596496403) (lf 116558433779736) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688745) (lf 5839167571) (lf 62129856929895)) (node (node (lf 32437539397651) (lf 117659824472116) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703129) (lf 9150593986187843240136) (lf 16711876792)) (node (node (lf 35736342700049) (lf 14227767375) (lf 35736342700049) (lf 35736342700049)) (lf 106115557171361) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 24740957888517) (lf 10469212167) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 6241787981) (lf 7449960547)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 50583239802948) (lf 140203773452463)) (node (node (lf 144131132739452940) (lf 125356808634426) (lf 144131132739452940) (lf 144131132739452940)) (lf 1126003273486450858) (lf 14832853203) (lf 17114816747)) (node (node (lf 123708011454621) (lf 131955623329876) (lf 123708011454621) (lf 123708011454621)) (lf 1728707) (lf 9371954918371161129118) (lf 3244315))) (node (node (node (lf 1302673) (lf 13422362631) (lf 1302673) (lf 1302673)) (lf 216197523944275980) (lf 14832738445) (lf 62129722662989)) (node (node (lf 5838675991) (lf 116559507521576) (lf 5838675991) (lf 5838675991)) (lf 8855234388183685070992) (lf 52232641372183) (lf 132507124990160)) (node (node (lf 8117414157133615939732) (lf 139650862661696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 68725987057741) (lf 139105000063164)) (node (node (lf 24741763391523) (lf 138554572243056) (lf 24741763391523) (lf 24741763391523)) (lf 1026932878649893058) (lf 123710025179297) (lf 3326257))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (lf 55528894275619) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292621) (lf 909391) (lf 68726792429645)) (node (node (lf 86871620378758) (lf 131952670539816) (lf 86871620378758) (lf 86871620378758)) (lf 3557187603) (lf 122610110882003) (lf 132506990543024)) (node (node (lf 270367) (lf 14227767363) (lf 270367) (lf 270367)) (lf 103915996946589) (lf 68725718556701) (lf 8523833455))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (lf 2751782947) (lf 119311039013063) (lf 55531914428452)) (node (node (lf 11879587985) (lf 85772107743256) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 132505178579145) (lf 132507057627309)) (node (node (lf 119309428007061) (lf 131952938975276) (lf 119309428007061) (lf 119309428007061)) (lf 103366442524850) (lf 136903762043033) (lf 16712130791)) (node (node (lf 35736342749213) (lf 17046683715) (lf 35736342749213) (lf 35736342749213)) (lf 483359) (lf 139103053717709) (lf 3293443))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26391030841380) (lf 12175328519692063703106) (lf 131407143297191)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 6107586579) (lf 69826572574767)) (node (node (lf 10404369013426501148690) (lf 138550545711156) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288604825) (lf 9150593986187708924056) (lf 8389615675)) (node (node (lf 87046200935750735069642768) (lf 15302516836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115490054304) (lf 69825498701855) (lf 3326223))) (node (node (node (lf 112160656195725) (lf 11543830572) (lf 112160656195725) (lf 112160656195725)) (lf 10994736881380318601250) (lf 7315628109) (lf 15906726059)) (node (node (lf 117110136316053) (lf 131951865233436) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607919) (lf 121510599237829) (lf 62129856946257)) (node (node (lf 88521223397517) (lf 12885450816) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187765) (lf 9224371956933029675162) (lf 2072701)) (node (node (lf 8264866511433774596240) (lf 125358687682646) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55530236715013) (lf 53332690051105) (lf 3326241)))) (node (node (node (node (lf 1589382) (lf 3293509) (lf 1589382) (lf 1589382)) (lf 29139809902597) (lf 8486430125394151096454) (lf 1013430876934635680)) (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (lf 846773498580123788) (lf 1958095) (lf 110016382146554406048989228)) (node (node (lf 18143619768341) (lf 102266124582956) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 9076770979996205891734) (lf 811091)) (node (node (lf 253975) (lf 15033172035) (lf 253975) (lf 253975)) (lf 9298010295745849426076) (lf 105181121517887267174711324) (lf 140204511772910))) (node (node (node (lf 1237127) (lf 3277139) (lf 1237127) (lf 1237127)) (lf 6912548903) (lf 972891882211819716) (lf 15839568068)) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 123709085524113) (lf 139104127393965)) (node (node (lf 6789122479188201341064) (lf 102266661453876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524820) (lf 136903762026697) (lf 16577781975)) (node (node (lf 53330676293663) (lf 117661166649416) (lf 53330676293663) (lf 53330676293663)) (lf 1040431) (lf 9298167940976811344076) (lf 3211529))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 101716168335497) (lf 1925325) (lf 135255433986214)) (node (node (lf 29138736029701) (lf 98966515908636) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446953) (lf 14698602707) (lf 110621361574202983892762670)) (node (node (lf 119857371906203) (lf 13087752250) (lf 119857371906203) (lf 119857371906203)) (lf 1116998273120764072) (lf 8255152219) (lf 8255266875)) (node (node (lf 123705863954585) (lf 16643981391) (lf 123705863954585) (lf 123705863954585)) (lf 1597507) (lf 140202833862875) (lf 3277077))) (node (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (lf 128655344124075) (lf 14832771277) (lf 62129722712165)) (node (node (lf 116560313385109) (lf 98967321215016) (lf 116560313385109) (lf 116560313385109)) (lf 106114751766673) (lf 990910679573217428) (lf 62129789829200)) (node (node (lf 121508719730843) (lf 13893107776) (lf 121508719730843) (lf 121508719730843)) (lf 103916399665325) (lf 53332555816989) (lf 8389607516)) (node (node (lf 2885984291) (lf 126458870415456) (lf 2885984291) (lf 2885984291)) (lf 97926681079912863791333380) (lf 53332622934048) (lf 3227943)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 40136939708425) (lf 7181492323)) (node (node (lf 5436088337) (lf 16107044871) (lf 5436088337) (lf 5436088337)) (lf 1062952877763674252) (lf 53331750395921) (lf 139104127639781)) (node (node (lf 17593863946260) (lf 109962706092076) (lf 17593863946260) (lf 17593863946260)) (lf 1482805) (lf 119311441764553) (lf 2056439)) (node (node (lf 10805829783) (lf 15435874371) (lf 10805829783) (lf 10805829783)) (lf 4362559519) (lf 121510733455517) (lf 1148555360443678942))) (node (node (node (lf 13745036271621) (lf 3211615) (lf 13745036271621) (lf 13745036271621)) (lf 127005338443943) (lf 972891882211819656) (lf 1892455)) (node (node (lf 5570256915) (lf 109961363914776) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 8855378520966094717072) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576584) (lf 109963242962996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 319511) (lf 123709622395033) (lf 16712122552)) (node (node (lf 35736342732817) (lf 136352864600136) (lf 35736342732817) (lf 35736342732817)) (lf 4362477601) (lf 9298154428528259072156) (lf 3195149))) (node (node (node (lf 900803498022609030) (lf 3342715) (lf 900803498022609030) (lf 900803498022609030)) (lf 101166412513416) (lf 1925339) (lf 7449976939)) (node (node (lf 46731190509573) (lf 13087506460) (lf 46731190509573) (lf 46731190509573)) (lf 91882494649641645491191848) (lf 51132995624981) (lf 132507192058031)) (node (node (lf 18143888187405) (lf 116560715481146) (lf 18143888187405) (lf 18143888187405)) (lf 1531963) (lf 6376087579) (lf 16980599019)) (node (node (lf 123705863938201) (lf 117661971955796) (lf 123705863938201) (lf 123705863938201)) (lf 811075) (lf 122610245099679) (lf 3277079))) (node (node (node (lf 647215) (lf 1597447) (lf 647215) (lf 647215)) (lf 26941055082509) (lf 15906480325) (lf 59930565189677)) (node (node (lf 1677910035) (lf 13087604776) (lf 1677910035) (lf 1677910035)) (lf 132504104607913) (lf 1761367) (lf 62129655382064)) (node (node (lf 121508719730837) (lf 125357211287616) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021037) (lf 53332555767885) (lf 139105067180221)) (node (node (lf 6644097059) (lf 139653278580836) (lf 6644097059) (lf 6644097059)) (lf 125908377215173) (lf 123710025212121) (lf 3178801)))) (node (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 40136872591368) (lf 59930162520101)) (node (node (lf 14026940557) (lf 16912449543) (lf 14026940557) (lf 14026940557)) (lf 401455) (lf 101553310987325458780586000) (lf 132507057823949)) (node (node (lf 84122774184073) (lf 117659287601196) (lf 84122774184073) (lf 84122774184073)) (lf 29140413874196) (lf 136904298930391) (lf 2056371)) (node (node (lf 14966579351) (lf 16643981379) (lf 14966579351) (lf 14966579351)) (lf 1040449) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3342687) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 876623) (lf 60480052543558)) (node (node (lf 29138736029715) (lf 117657945423896) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 6107603027) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 8265118743802991411352) (lf 2056315)) (node (node (lf 53328528744465) (lf 14228774996) (lf 53328528744465) (lf 53328528744465)) (lf 106115557105825) (lf 69825498701915) (lf 3211535))) (node (node (node (lf 9887797112474236461060) (lf 10470088732) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438613270563) (lf 7315529805) (lf 8255299691)) (node (node (lf 83418980840614172431630340) (lf 117658213859356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 106114751783085) (lf 50583239802900) (lf 8855513644349823500462)) (node (node (lf 414348759850500116) (lf 126456320278586) (lf 414348759850500116) (lf 414348759850500116)) (lf 1126003273486450842) (lf 16846135515) (lf 17114816731)) (node (node (lf 106113677861009) (lf 136353669906516) (lf 106113677861009) (lf 106113677861009)) (lf 1613893) (lf 9371954918370892693662) (lf 3277083))) (node (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 486415151055323172) (lf 15906480269) (lf 62129722662957)) (node (node (lf 5838659603) (lf 117659019165736) (lf 5838659603) (lf 5838659603)) (lf 1466419) (lf 51682885648454) (lf 132507124990128)) (node (node (lf 8117414157133615939724) (lf 13422362691) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 53332555702301) (lf 139104999932092)) (node (node (lf 29139809902627) (lf 139654083887216) (lf 29139809902627) (lf 29139809902627)) (lf 1026937276964839618) (lf 123710025113761) (lf 3211583))))) (node (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (lf 29140078370853) (lf 98531217821735768159698950) (lf 1013431976714764448)) (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (lf 130304007577771) (lf 1712335) (lf 68726792429613)) (node (node (lf 117657945956486) (lf 136350717116456) (lf 117657945956486) (lf 117657945956486)) (lf 483379) (lf 9076798002144061571270) (lf 1007715)) (node (node (lf 6375612447) (lf 14228676692) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 68725718491165) (lf 8523735135))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (lf 56627600613411) (lf 114912455614601) (lf 59380406452260)) (node (node (lf 14027202705) (lf 92369177608216) (lf 14027202705) (lf 14027202705)) (lf 909359) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 119307817394313) (lf 136350985551916) (lf 119307817394313) (lf 119307817394313)) (lf 846777897163571348) (lf 123709622493385) (lf 16712130775)) (node (node (lf 53328528793629) (lf 17047249022) (lf 53328528793629) (lf 53328528793629)) (lf 1040443) (lf 121510330736797) (lf 3326211))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542538801160) (lf 1695949) (lf 135255904018630)) (node (node (lf 15944596496389) (lf 139648178307096) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446957) (lf 102157552558725185994768402) (lf 69826438324327)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184553) (lf 1794139) (lf 8523833451)) (node (node (lf 87046201075363972919820304) (lf 15435874383) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115489988768) (lf 105784551419033653416149022) (lf 3178773))) (node (node (node (lf 112161729937549) (lf 12080021511) (lf 112161729937549) (lf 112161729937549)) (lf 102816082665643) (lf 6241755149) (lf 16040943787)) (node (node (lf 117110136348821) (lf 138548935098396) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 121510599237781) (lf 62129856946225)) (node (node (lf 121506840682651) (lf 13087801408) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187757) (lf 1810525) (lf 68727732019293)) (node (node (lf 8265006124671624773776) (lf 131955757547606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 55531042086981) (lf 53332555735073) (lf 3178789)))) (node (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 8486466157489704943750) (lf 6913040483)) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (lf 1062952877965025450) (lf 1712209) (lf 132507057873125)) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 9076798002144061472918) (lf 811059)) (node (node (lf 6375596055) (lf 15033983072) (lf 6375596055) (lf 6375596055)) (lf 9298023808193998979228) (lf 123709890978005) (lf 140204511772894))) (node (node (node (lf 1368199) (lf 3195229) (lf 1368199) (lf 1368199)) (lf 6912532515) (lf 7969930299079227113608) (lf 1876164)) (node (node (lf 5570207763) (lf 105563317338136) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 132505178546321) (lf 9298240007368016167084)) (node (node (lf 7969714099905612644488) (lf 105565196386356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417831) (lf 119311307448473) (lf 1144050661371723990)) (node (node (lf 18143888220177) (lf 123158724870216) (lf 18143888220177) (lf 18143888220177)) (lf 1040415) (lf 8265136760400524181660) (lf 3227913))) (node (node (node (lf 110512261177481) (lf 3195259) (lf 110512261177481) (lf 110512261177481)) (lf 828759099802173576) (lf 1794255) (lf 1108016365720617126)) (node (node (lf 46730922074117) (lf 102265050841116) (lf 46730922074117) (lf 46730922074117)) (lf 62125695639569) (lf 981902380739748034) (lf 132507192090855)) (node (node (lf 119859250970779) (lf 109963645616186) (lf 119859250970779) (lf 119859250970779)) (lf 1116998273120764056) (lf 6241869851) (lf 8255135803)) (node (node (lf 123708011454623) (lf 16912449615) (lf 123708011454623) (lf 123708011454623)) (lf 565315) (lf 140202833862871) (lf 3326229))) (node (node (node (lf 647185) (lf 12885426183) (lf 647185) (lf 647185)) (lf 1417261) (lf 15906513101) (lf 68727060930667)) (node (node (lf 116560313417877) (lf 102265856147496) (lf 116560313417877) (lf 116560313417877)) (lf 132504104607917) (lf 972894631594852500) (lf 62129789829168)) (node (node (lf 121506840682637) (lf 116561118134336) (lf 121506840682637) (lf 121506840682637)) (lf 103916399665309) (lf 68725718605909) (lf 68727664902236)) (node (node (lf 3422855203) (lf 131956428636256) (lf 3422855203) (lf 3422855203)) (lf 97926681115943859833552900) (lf 436900847076114464) (lf 3326247)))) (node (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (lf 55528357404677) (lf 44535120453641) (lf 6913024035)) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (lf 1062952877965025420) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 13745371906056) (lf 11543371820) (lf 13745371906056) (lf 13745371906056)) (lf 29140480991253) (lf 136903762043093) (lf 2023635)) (node (node (lf 14966595743) (lf 15436636262) (lf 14966595743) (lf 14966595743)) (lf 8523358267) (lf 139103053766813) (lf 3162371))) (node (node (node (lf 22541666164741) (lf 3244383) (lf 22541666164741) (lf 22541666164741)) (lf 95668787273862) (lf 972891882211803272) (lf 61029808365639)) (node (node (lf 3025491222364862709779) (lf 10201194520) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695688749) (lf 8855446076609906966672) (lf 9298240007367613317292)) (node (node (lf 7969822190145161560200) (lf 12080242740) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3355754518) (lf 136904298930329) (lf 136905708208312)) (node (node (lf 53328528777233) (lf 138551887888456) (lf 53328528777233) (lf 53328528777233)) (lf 4362469408) (lf 9298167940976408625308) (lf 3244301))) (node (node (node (lf 900812294115631238) (lf 10200743943) (lf 900812294115631238) (lf 900812294115631238)) (lf 828759099802173576) (lf 1053962173398220994) (lf 7315742819)) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 46734814781461) (lf 140203907735727)) (node (node (lf 51129505521685) (lf 117660227125306) (lf 51129505521685) (lf 51129505521685)) (lf 549471593488007194) (lf 4501428942933745877018) (lf 16980599003)) (node (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 140202699579551) (lf 3326231))) (node (node (node (lf 9961593105864873607174) (lf 1105987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416805) (lf 13758931085) (lf 68726792478765)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 132503030800529) (lf 52232641470535) (lf 132507192107217)) (node (node (lf 6936696433977169445004) (lf 131954281152576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 68725987057749) (lf 139104127525053)) (node (node (lf 3422904355) (lf 131956831289446) (lf 3422904355) (lf 3422904355)) (lf 125908377247941) (lf 123710025212113) (lf 3211569)))) (node (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 88255274414894044026257412) (lf 43985364631560) (lf 59930162274341)) (node (node (lf 10805715081) (lf 16912539772) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 101553901283135817486237712) (lf 132507057823917)) (node (node (lf 88520954912905) (lf 123156845821996) (lf 88520954912905) (lf 88520954912905)) (lf 3557064724) (lf 123709622509721) (lf 1728691)) (node (node (lf 999887088878043286) (lf 16644595832) (lf 999887088878043286) (lf 999887088878043286)) (lf 8523358255) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 745539) (lf 60480052543526)) (node (node (lf 46730922074131) (lf 125354526933016) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 5704933395) (lf 62129856929839)) (node (node (lf 10404224882845128286226) (lf 126455917625396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973658265) (lf 9150593986187843240088) (lf 8523849851)) (node (node (lf 53330676293657) (lf 14362001487) (lf 53330676293657) (lf 53330676293657)) (lf 106115288670369) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 9887797121270329483268) (lf 11274616839) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827831877675) (lf 5436448781) (lf 7449960491)) (node (node (lf 83418980840616371454885892) (lf 123155772080156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849709) (lf 46734747664404) (lf 9372026984762365821102)) (node (node (lf 414348759850500108) (lf 131953878499386) (lf 414348759850500108) (lf 414348759850500108)) (lf 1126003273486385306) (lf 14832853147) (lf 17114816699)) (node (node (lf 123705863905425) (lf 138552693194836) (lf 123705863905425) (lf 123705863905425)) (lf 46734412161093) (lf 9371950412022486253726) (lf 3178785))) (node (node (node (lf 1302663) (lf 1105999) (lf 1302663) (lf 1302663)) (lf 486415151055323148) (lf 663631) (lf 68727060930637)) (node (node (lf 5838725143) (lf 123156577386536) (lf 5838725143) (lf 5838725143)) (lf 434227) (lf 51682885648406) (lf 1085498367919390896)) (node (node (lf 8117414155484147122316) (lf 13423370312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 55528088969251) (lf 139654889193596) (lf 55528088969251) (lf 55528088969251)) (lf 1630279) (lf 123709890961617) (lf 3244351))))) (node (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (lf 24741763391493) (lf 127008023060679) (lf 1013431976714698912)) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (lf 130303739125901) (lf 1695943) (lf 59930162339885)) (node (node (lf 117658348609670) (lf 138549740404776) (lf 117658348609670) (lf 117658348609670)) (lf 417827) (lf 8191327264458147414166) (lf 1007699)) (node (node (lf 253979) (lf 14362001475) (lf 253979) (lf 253979)) (lf 139100905971869) (lf 105180088500219139439820828) (lf 69827176546398))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (lf 3154452519) (lf 119311039013061) (lf 15839568068)) (node (node (lf 7674638256168252833928) (lf 94568200896536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 119309428072601) (lf 138550008840236) (lf 119309428072601) (lf 119309428072601)) (lf 101167217918100) (lf 136904298930389) (lf 17114783975)) (node (node (lf 35736342749209) (lf 13422420040) (lf 35736342749209) (lf 35736342749209)) (lf 8523309103) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26391030841352) (lf 1679555) (lf 135255904018598)) (node (node (lf 29139004497941) (lf 92369446043676) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672337) (lf 14430150867) (lf 110620845065368920025317422)) (node (node (lf 120409073885339) (lf 105565599039546) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184537) (lf 6376104027) (lf 8523833435)) (node (node (lf 106113677910173) (lf 16107044943) (lf 106113677910173) (lf 106113677910173)) (lf 106115221553312) (lf 105785658228184424664121374) (lf 3195157))) (node (node (node (lf 139271) (lf 12080701492) (lf 139271) (lf 139271)) (lf 129205167038635) (lf 7315496973) (lf 16846250155)) (node (node (lf 98966516727957) (lf 139648446742556) (lf 98966516727957) (lf 98966516727957)) (lf 97318390276241) (lf 119311307415701) (lf 62129856716849)) (node (node (lf 121506572230805) (lf 109964048269376) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187741) (lf 53332555817045) (lf 68727664902236)) (node (node (lf 8265006124671624741008) (lf 136353804124246) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 55531042021381) (lf 53332622934096) (lf 3309861)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 1646665) (lf 7181475939)) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907596) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 18143619768329) (lf 11543273516) (lf 18143619768329) (lf 18143619768329)) (lf 12550840499) (lf 9076798001593970114710) (lf 679987)) (node (node (lf 778271) (lf 15301640259) (lf 778271) (lf 778271)) (lf 532539) (lf 123709890977949) (lf 140204511707358))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (lf 6912598055) (lf 936859236700815496) (lf 15839568068)) (node (node (lf 1812127763) (lf 10201096216) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 132506252353681) (lf 8855504637150434525356)) (node (node (lf 7969822190145161576596) (lf 12080144436) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417815) (lf 136903762026649) (lf 2039929)) (node (node (lf 35736342732825) (lf 125357748158536) (lf 35736342732825) (lf 35736342732825)) (lf 11732696719620588290078) (lf 9298167940976811344028) (lf 3326217))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 101166882300070) (lf 1794243) (lf 1108016365720617126)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446929) (lf 1744981) (lf 140203907735787)) (node (node (lf 1286173) (lf 12482895930) (lf 1286173) (lf 1286173)) (lf 1116994424494424216) (lf 6376087635) (lf 114248139091603012690067514)) (node (node (lf 88521223381137) (lf 17046683727) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 140202833862815) (lf 3211543))) (node (node (node (lf 253959) (lf 12886007872) (lf 253959) (lf 253959)) (lf 26941055131685) (lf 14027432077) (lf 62129722712109)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 990909030104334484) (lf 508967238280806448)) (node (node (lf 121508719763613) (lf 117660629778496) (lf 121508719763613) (lf 121508719763613)) (lf 139100906021045) (lf 51133398294557) (lf 8389492828)) (node (node (lf 6644080675) (lf 131956697071716) (lf 6644080675) (lf 6644080675)) (lf 117111747322053) (lf 53332622835744) (lf 3195179)))) (node (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (lf 55528894275589) (lf 44535120437257) (lf 7181459491)) (node (node (lf 2951695242168969035784) (lf 16643981319) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1433647) (lf 53331750363153) (lf 139104127639725)) (node (node (lf 17593863946248) (lf 13892943916) (lf 17593863946248) (lf 17593863946248)) (lf 3557179428) (lf 119311441764505) (lf 2023603)) (node (node (lf 10671579287) (lf 16107044931) (lf 10671579287) (lf 10671579287)) (lf 532527) (lf 123709890928845) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 3277151) (lf 40133852209157) (lf 40133852209157)) (lf 126455515504774) (lf 745549) (lf 56631493189671)) (node (node (lf 1220629) (lf 13892780056) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 1728595) (lf 1957999)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 136903761928345) (lf 136905708208312)) (node (node (lf 53330676293661) (lf 139651399532616) (lf 53330676293661) (lf 53330676293661)) (lf 106115557171377) (lf 1826911) (lf 3326221))) (node (node (node (lf 1155085) (lf 10201653272) (lf 1155085) (lf 1155085)) (lf 101166882300040) (lf 5436448837) (lf 7315742763)) (node (node (lf 46732801122309) (lf 10469629980) (lf 46732801122309) (lf 46732801122309)) (lf 91882494649641645491191824) (lf 51132995510293) (lf 140203773485287)) (node (node (lf 51129505521677) (lf 123157785346106) (lf 51129505521677) (lf 51129505521677)) (lf 846779546229620890) (lf 14967087323) (lf 16980598971)) (node (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 8265145767599913156766) (lf 3195163))) (node (node (node (lf 1187975) (lf 1597575) (lf 1187975) (lf 1187975)) (lf 59926403915789) (lf 15906611405) (lf 68727060930661)) (node (node (lf 2080579607) (lf 13892911144) (lf 2080579607) (lf 2080579607)) (lf 132504104607889) (lf 47834326425623) (lf 132507192107185)) (node (node (lf 8117288054694580748428) (lf 138551351017536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557138605) (lf 53332555767837) (lf 139105000063196)) (node (node (lf 3615787041520735256611) (lf 138553901154406) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 954875284611965122) (lf 123710025212065) (lf 3309873)))) (node (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 43985364615176) (lf 59380406698052)) (node (node (lf 11879456905) (lf 17046683655) (lf 11879456905) (lf 11879456905)) (lf 385067) (lf 101553901350691461298487312) (lf 139104396091597)) (node (node (lf 101715631349909) (lf 125355869110316) (lf 101715631349909) (lf 101715631349909)) (lf 101716973740181) (lf 136903762043081) (lf 137455463973042)) (node (node (lf 1318945) (lf 16912449603) (lf 1318945) (lf 1318945)) (lf 8523358239) (lf 123709890863261) (lf 3260675))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 876611) (lf 56631426072614)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (lf 26941055115281) (lf 6107619411) (lf 69826572574823)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 9150562459341049888920) (lf 8389615723)) (node (node (lf 53330676293649) (lf 15033172047) (lf 53330676293649) (lf 53330676293649)) (lf 869298094524989600) (lf 69825498701911) (lf 3260687))) (node (node (node (lf 95118293082253) (lf 11275395112) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488291) (lf 6241755205) (lf 4501501009324950700074)) (node (node (lf 99516339658901) (lf 125354795368476) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 414377900465750036) (lf 9372022478413690945710)) (node (node (lf 414347110381682700) (lf 138550948364346) (lf 414347110381682700) (lf 414347110381682700)) (lf 9224218816401005428890) (lf 14967070875) (lf 16846250171)) (node (node (lf 123708011454617) (lf 139652204838996) (lf 123708011454617) (lf 123708011454617)) (lf 55530505183301) (lf 1843297) (lf 3211553))) (node (node (node (lf 1433735) (lf 1695879) (lf 1433735) (lf 1433735)) (lf 486413501586505740) (lf 647239) (lf 68727060930605)) (node (node (lf 84023517438318590189256710) (lf 125355600674856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959857203) (lf 47834259308566) (lf 1085498367919390896)) (node (node (lf 8117414157133615890572) (lf 1597519) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 68725718556749) (lf 139104060407996)) (node (lf 29140078338083) (lf 56630687899719) (lf 123709890896033) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27fe2b585b90bd5 0x2806248857b0be1 0x8be11786c10c79 0xc8a501c0f909fd) (w 0x7641e24a05867a 0x1d6c22a4a0786fa 0xddc1914a098eb2 0x1ee442587f29417)) (q (w 0x283e03a82d5141b 0x284600487a70f49 0x18a2509c7430ed1 0x114c2d94a158cd2) (w 0x285e1bd87788b67 0xc9a50cc5990eed 0x212440c4a1b867a 0x287600484430f36))) (q (q (w 0x18a250fc0b70651 0x11c43134a218d32 0x289617e83189447 0x143a513c2af04a1) (w 0x1e743cd4a298996 0x213c3dd479b8012 0x1e7600480750f32 0x25f643d897d0015)) (q (w 0xf02515c33f0e65 0x38c1934a2d866e 0x28c62978734945f 0xc5a519c2ff0631) (w 0x1c843994a35841a 0x28e634e8628946f 0x1cca51dc3db09b9 0xd143994a3d8676)))) (q (q (q (w 0x7340f08082947f 0x290e17683c49483 0xc5a522c213062d 0x15f42f54a47840a) (w 0x1d43d387c29493 0xcaa525c8130f87 0xcd2526c0e3067a 0xca2527c63d0e1a)) (q (w 0x3941944a5186da 0x1ee442587a894a7 0xf1a52ac075008e 0x1cca52bc2f30392) (w 0x160c3b54a59868e 0x2976263850494b7 0x297e2cf858f08a9 0x1df2530c6690ef1))) (q (q (w 0x6bc1da4a638b4e 0x299e2df85ea94cb 0x1c7a534c1970205 0x6dc2f54a6b8eae) (w 0x15c14a4a6d8aee 0x29be38e832680af 0x38c538c37b0655 0x29d61b7832294e7)) (q (w 0x1cca53bc4c70a15 0x1d443bc4a798e46 0x29f62d3877a94f7 0x1cc253fc59b09d5) (w 0x149c3984a818e46 0xc9c38b87329507 0x2a1e4278816950b 0x2a2603a84430f76))))) (q (q (q (q (w 0x2a2e39285150e69 0x1ce2546c1990295 0xcfc39c4a8f8676 0x2a4e17987009523) (w 0x94a54ac7290f11 0x1c845154a97866e 0xce419e88ee9533 0x2a7617982549537)) (q (w 0x4ca54fc2f30df5 0x189a550c53303be 0x21ac0054aa387e6 0x26ec0414aa59296) (w 0x14dc39c49bb9106 0x2aa61878322954f 0x24b2555c3f30861 0x2a556c33d0686))) (q (q (w 0x2ac64798aaf90be 0x1df2559c6a70c51 0xfc43174ab58e36 0x2ae6172824c956f) (w 0x2ae255dc3f30c59 0x213c3f74ab98686 0x243417989228fdf 0xb941748974957b)) (q (w 0xba41284abd957a 0xb9419b824c957f 0x2b0e1a387389583 0x267644c899d0015) (w 0x2b1644a89990015 0x1f5a563c37b0649 0x15dc27047d7909e 0x2b2e203864a9593)))) (q (q (q (w 0x2b3643789650015 0x1c0a567c5830ed9 0x2b4634e82ed0952 0x4b2569c4b909b9) (w 0x11a41fd4ad583be 0x13aa56bc4330862 0x1a843bc4ad98992 0x2b761bd832295b7)) (q (w 0x2a56fc3d50c59 0x20a570c8631222 0x21bc0054ae385be 0x2b9e016825295cb) (w 0x10c2574c2e504ad 0x2c575c3d507ae 0x77c29a813295db 0x2bc6306862295df))) (q (q (w 0x2a579c2fd0635 0xd6a57ac8571162 0x1c942064af78e26 0x1c1c3b54af98e46) (w 0x2bf63a1876a95f7 0x1da256fcadf0015 0x2a57fc73d0d0a 0x1cac28549319262)) (q (w 0xcf45174b01880e 0x2c0e393878c945f 0x1e2a582c7510eed 0xc8a583c7270da2) (w 0x11c43bb4b09870a 0xba412b4b0b88e6 0xba43508702961b 0x2c4633486fc961f)))))) (q (q (q (q (q (w 0x1cc2589c6a10efd 0x1a9c3134b158e42 0x2c661708254962f 0x4c2441c8830015) (w 0x2a58dc52f01c2 0x219c4984b1d90b6 0x2c764698b1c9263 0x1dea441c9851105)) (q (w 0x11524c2c5a70702 0x2c863a98b1f8eaa 0x2a469c8d30015 0x74c4c6c88b131a) (w 0xa0432b82629647 0x3840964b2584f2 0x2ca60e8812a964f 0x1dea595c349154d))) (q (q (w 0x6441ad4b2d86ea 0x110c3d3881e8323 0x2cbe0e9812c8f4f 0x3842d384c709d5) (w 0x2cce1d289789663 0x2cd62e687290f19 0x1e324c0c9810015 0xdac1ad4b378b9e)) (q (w 0x2cee40b84429673 0x189a59ec4070a1d 0x1afc3754b3f8cd2 0x2ba619b8ae89683) (w 0x2cba5a1c7090ed5 0xa9c12a4b458a66 0xb843804b47855a 0x1c3c26e4b498daa)))) (q (q (q (w 0x2d360678b4b8632 0x2d3e20d808f0831 0x17625a8c4b909f9 0x187a5a9c1990abe) (w 0x18ba5aac6530cb2 0x1a7c58f4b5787aa 0x2c7e3bf877b0d1e 0x1da25acc2ab06b1)) (q (w 0x12643794b5b8e7a 0x18825afc2cf16bb 0xbfc18b4b618c1a 0x1e5c40a844296c7) (w 0x205442588048f2f 0x110c06b881587d6 0x1d0439f84db09b2 0x20a5b2c7670e0e))) (q (q (w 0x20a051c0a3054e 0x95a17bc2f705c6 0x2da61a18b67809e 0x20a5b5c4070c89) (w 0x132427442e185c2 0x2dbe349862896db 0x181c2ae81050339 0x1dea082c5cb039a)) (q (w 0xdec53d4b7186f6 0x2dd626484ee96e7 0x3643ca884b0f89 0x19dc3b447c58012) (w 0x1efc42187fe96ef 0x66436d878e8fff 0x1c9c1ac835b04ce 0x2aa25bcc75d0e2e))))) (q (q (q (q (w 0xd0c1e34aa986c6 0x2df60ed82f116f7 0x2dd25bfc55d0295 0x11c45904b758b22) (w 0x91258fcb1f0ef2 0x8ac1214b218456 0x2e0e38287689703 0x9419a4b858c42)) (q (w 0x1cac5654b878046 0x2e2617f8a469597 0x2e2e1b982670525 0x1db45c6c7050c41) (w 0x18ae34e862a971f 0x2a5c8c0410229 0x9aa5c9c9a51142 0x18414a4b958552))) (q (q (w 0x110c3d0881a972f 0x92240dc82f0f43 0xbcc3814b99840e 0x2e763a88b929737) (w 0x5e25cfc0cf09b9 0x14d439a4ba1829a 0x2e9602081189747 0x13825d3c5310e61)) (q (w 0x6c45d24ba987b6 0x2eb61f084e09757 0x1cc25d7c3e115a5 0xb2c1da4bb18a3e) (w 0x188c38584dc9767 0x183433d8620976b 0x2ee629b8730976f 0x3545ddc5771759)))) (q (q (q (w 0x2efe1f08624977b 0x187a5e0c5e30225 0x20642214bc38c1a 0x2f1624a85f09033) (w 0xc8a5e3c0c91755 0x12e426d4bc9866e 0x2f3638987329797 0x1ee25e7c1b70769)) (q (w 0x2f4603a88211096 0x532149c0610525 0xf6c20d4bd38332 0x3941924bd589de) (w 0x2f66071832497af 0xc625edc2bd0769 0xd245184bdd816e 0x2f86297873097bf))) (q (q (w 0x18ea5f1c3471461 0x2f9e1ff8be58c1a 0x1d25f4c2c5179d 0xb141da47bb8f76) (w 0xb44506807497d7 0xbac16d8082941b 0x2fbe1ff863e97db 0x143a5f8c51b0e69)) (q (w 0x1c3c26d4bf38b6e 0x2cfa5fbc31b17eb 0x13845fcc76707b6 0x2ff624a841e97f7) (w 0x2bca5e1c3e11785 0x3cc3ce4bff841a 0xbf418b4c0181ee 0x301638384da9807))))))) (q (q (q (q (q (q (w 0x14c439c4bfb97f6 0x30262ba84da980f 0x302e30986151439 0x1db2606c04f0861) (w 0x33c08c4c0f8e12 0x304e1bc832a9823 0x107260ac71d0651 0x16442b14c17892e)) (q (w 0x306e38a84e89833 0x1ce260ec2fd0669 0x9a41b04c1f868a 0xc3c1b583289843) (w 0x207e40f84429847 0x1daa612c3370655 0x30a63a18c278afa 0x13bc27884c70a81))) (q (q (w 0x2fd65fa83189857 0x11e40314c2d81aa 0x27408e8052985f 0x30c617283c0823b) (w 0x1dda619c33f0655 0x3e427e4c358d3e 0x1c9c3688644986f 0x1eb642487ac9873)) (q (w 0x2d9261dc0f30229 0x15d4379849508ae 0x30f607c811496cb 0x70261fc1070265) (w 0x2022620c0cf01aa 0x1e5400448099092 0x73c0bf47959096 0x16e427d4c4380be)))) (q (q (q (w 0x19941344c45897e 0x31265a18318988f 0x312e2b280cf17e9 0x2fd2626c86b0105) (w 0x1cf43b54c4f8aca 0x16d422485ae98a3 0x16d639386448b5f 0x314e04186d50df5)) (q (w 0xc5a62acb43148d 0x12543794c579686 0x26264c4800a98b3 0x11dc35884530b55) (w 0x111c22785aa8d63 0x1a1433f89ee98b7 0x317e25c84fe98bb 0x136262ecc5d0edd))) (q (q (w 0x318e3b58c618e0e 0x159462e863107b6 0x1d8c267826d0d62 0x317633f876e8d63) (w 0x84c62b4c65917e 0xf1a633c97318af 0x23fc634c34305e6 0x16bc0e8876f0d0a)) (q (w 0x159462a8763099e 0x31ac62b88bc98d7 0x1ac42b28c4b18ce 0x28242ab878e98af) (w 0x314c36a869b0b56 0x215c45b82f30106 0x7540e381d1114a 0x22aa629cc5b0b5e))))) (q (q (q (q (w 0xbcc1e2836715fa 0x12143804c67914a 0x31a45574c6b8916 0x31542d78c5318ce) (w 0x1d8c2678c5b0aca 0x316c3588c5715ca 0x1ac662584cf0ec6 0x29144b9868d0c51)) (q (w 0x167c2c7845505fa 0x2596358896b12ca 0xc622d9c44b0b65 0x2594467896b81aa) (w 0x3545e5496585fa 0x22ec2c788a3155f 0x1e34367872908aa 0x2dec4588a090f1e))) (q (q (w 0x12142ff84a50bea 0x1152572c2f30aca 0x1ca43818477020a 0xe2a082c2f30f1a) (w 0x4143ae8a090b3e 0x1b3c5208083078a 0x1e3a082c2f30daa 0x4143c8c7910e26)) (q (w 0x173c5a48082820b 0x84c45e4105820a 0x11dc36784549693 0x22c42ab87030e02) (w 0x30841c54c53916e 0x1e342c7855d0e2e 0x1c0c23b8a0908aa 0x7841e287910d9e)))) (q (q (q (w 0x9b4189810500f6 0x22dc42b88b105e6 0x2b94179876318a6 0x2b960ef8b7a820b) (w 0x312c4b282f3020a 0x31744ba41058d62 0xac014813292cb 0x12242e780831843)) (q (w 0x2dc5124c538c12 0xac014812b18ab 0x1d7458186da98af 0xe2e3c8838b0b66) (w 0x1b5c22a8c5d1331 0xffc27f45b38f22 0x27d4633c4b91607 0x27d662e89b113ca))) (q (q (w 0x16cc4fa80ef0339 0xe2c2cf858f02d6 0x1d8c18980830786 0x5ae1368565099e) (w 0x315c0b58c5d1391 0x314c29985f30a3a 0xd0c57282f105be 0x1ac42b2896503be)) (q (w 0x312c2b28c65020a 0x404041416b820a 0xb7c0278aa10056 0x17fc2428b7b0966) (w 0x16ce5be834308d6 0xf0c09a81730715 0x2dec25982df009e 0x5ce1a1846b090a)))))) (q (q (q (q (q (w 0x5cc03c8049187d 0x25941a18c210686 0x9b42b287630626 0x17d42fe85ff0b66) (w 0x5ac632856512ca 0x1ac46258565099e 0xbc45714105820a 0x122c244879082d7)) (q (w 0xe2e1028c0282e7 0x16ce014802f0865 0x17fe17b85cf0f21 0x10aa4b2c5f50f21) (w 0x231a4e4c3d507ae 0xe2c479c8f314be 0x2a8606a8a2493eb 0x27d624586cf13ea))) (q (q (w 0x1a344b2c9650df1 0x291447b88f311fe 0x19a44b248f3948e 0x159447987090eda) (w 0x23ce4fa8c4f01aa 0x23de109820511fd 0x1ac6358810511e5 0x1ac41c58c5d1205)) (q (w 0x2daa082c565020a 0x11ac21546b18e56 0x155c28248f388e2 0x77c2d749658ab2) (w 0x198422a49f583a2 0x2b8e380870308ee 0x2a4cac9950015 0x15946284ae598b6)))) (q (q (q (w 0x15946288b9296d7 0x13543114105820a 0x187418b4b7b8e16 0x308617e876f18c6) (w 0x1e941f588031019 0x318c406c00908c2 0x30fe06180d703f6 0x10ca625c4b909b1)) (q (w 0xb6c1e24c4f8062 0xbf451a4c538106 0x31961a183c898af 0x2904634c6d50f21) (w 0x1a4437f4c6d8bee 0xbb46354c6f8d9e 0x245c4888ae298e3 0x163c52f86cf0bfe))) (q (q (w 0x12a448b88631222 0x31ce36887008bff 0xa442d8b4510ad 0x297c4664c758056) (w 0xd941e24c779296 0x31d46368c7718f3 0x31bc05b80d5019e 0x2bf418c84a905da)) (q (w 0x31b663882fd0aca 0x31b42ff8c2d1191 0x2dac49445ff8aca 0x113c00545ff8bfe) (w 0x27241fd8434889f 0x1034321825098db 0x31be38083d7005e 0x228a1fdc3d507f5))))) (q (q (q (q (w 0x10ba63dc0d5019e 0x31b428c83fb18de 0x12a43818477099e 0x31b61768c7115a2) (w 0x228a637c5651891 0x35406788b114be 0x1a44636804f18de 0x31c417684a90e06)) (q (w 0x27264e48ae28d23 0x27d429986090aae 0x2b8e17684a90ec6 0x3122636c2ed078d) (w 0xd3c63681d918f6 0x2b8c2b2872f0626 0x133c2ff8c710d22 0x25842df89548bff))) (q (q (w 0x11342d5469192ae 0x15741ad4445888a 0x133c572444d8ab6 0xdf41e24ae38ec6) (w 0x27d4637c2ed18db 0x1d8c26785ff0b5e 0x31ee4318ae298e3 0x11e60ba847900c9)) (q (w 0x31c62ff8c7118f5 0x2a63dc02915c5 0x87c1284c7d8052 0x3206016825098ff) (w 0xa54641c6690ecd 0x2dc0b884db0e0e 0x1c6c1ab41718aca 0x3204571435786ba)))) (q (q (q (w 0xd3c1e0435d85da 0xc4c176837d06ba 0x1d8c26785af0e5e 0x247a1aec5ff18e2) (w 0x1d9c334861d0c62 0x136c270870707b6 0x321645380cf15e6 0x134643c34f077d)) (q (w 0x31ec1ae4c8983aa 0x15942ff8c71190a 0x15740b8817486bb 0x17fe053846b0b56) (w 0x27d4175804b00be 0x1d8c26785af06fa 0x12d623584b498e3 0x13fa61fcc3f0edd))) (q (q (w 0x210c3df4c7b8666 0xebc3ff80748f7f 0x62c15c82cd0fff 0x256c1158335048e) (w 0x253c47682fd170e 0xf6c217495b95fa 0x14844438c4b190b 0xa40178171025a)) (q (w 0x27d42b28ae30056 0x31c425a85af06fa 0xd743b184cf088a 0xc5a645c105159a) (w 0x308417e8bcb187e 0x10b405b8ba8987f 0x30fc4438521025a 0x7c43a802f10be)))))))) (q (q (q (q (q (q (q (w 0x103c2b28ae30056 0x1d8c2678445096a 0x1d8c2678c5b18fa 0xd746388c8b05ca) (w 0x133c56689f5020a 0x218c0054ba98ec6 0x1d8c2678c5b020a 0x32242ff4ba99752)) (q (w 0xc4c0ea82eb00be 0x133c2d7837d0e5e 0xa464045ff8ec6 0xefc1a78ae3187f) (w 0x16bc1be872f0626 0x2d92638c763099e 0xbf45c38c21101a 0x138400e81fb097a))) (q (q (w 0x217c0678bf709b6 0x21d4445889510ae 0xb94005880d90fa 0x316c2078c71055e) (w 0x2d962b28763099e 0x3044406824117ed 0x215c61f885f019e 0x67c207856515c6)) (q (w 0x20340414c3f96ca 0x30fc15782e505b6 0x15942ff8b65038e 0x133c22285af081e) (w 0x205422145ff8ec6 0x1874336880d8cfa 0x1c1c25d801d0ece 0x33c57984db09c2)))) (q (q (q (w 0x243c48a8923114e 0x103c2b28ba90bfe 0x17fe0828acd06ba 0x141e28387150a19) (w 0x297c0b3826706ad 0x25ac473450d98ea 0x2d964fa83c4902b 0x23325d4c763099e)) (q (w 0xd9461fcc2d15fa 0x31c62b28a071752 0x31f624484850c11 0x1d9c33b8b571321) (w 0x26641ab873d050a 0x20c0058145134a 0x53c43b850c850b 0x1d745bc8b368a1b))) (q (q (w 0x14340418285166f 0xbac1be81090aca 0xa161ae8c7105b6 0x1234286c6b70de1) (w 0x1d642e786090f1e 0x21ac0418c5112c2 0x159457e8c7712ba 0x14cc3b184cf13ea)) (q (w 0xb6c157814f050a 0x14cc6388c7d05d6 0xd743b184cf13ea 0x2cdc6288814850b) (w 0x30b442d808305fa 0x31c463e82eb05b6 0x1d8c26789f50a66 0xd94142856506ba))))) (q (q (q (q (w 0x2b842b28285187e 0xa343838c82850b 0x31223c7c26709b6 0x3ac0ba4815819e) (w 0x20c0a283570506 0xbac16d837d03b2 0x31c60ec83c296f3 0x281c172834f06fa)) (q (w 0x237a63bc72f0626 0x1d9c33486770c62 0x136c270870707b6 0x30b445188e3019e) (w 0x31de2b28c7718fb 0x743b386771019 0x136c27087070976 0x31f452f865117ee))) (q (q (w 0x245c49188a7019e 0x31dc48789151222 0x2b341ae85ff050a 0xa160828565081e) (w 0x133c3b1886f15c9 0x1ee442587dc86bb 0x70603a81c10bff 0x143a3eec70717f1)) (q (w 0x155c226880d8e2e 0x11dc5cb45598ab2 0x4b429c85590b56 0x2b8c0158029005e) (w 0x16bc1be872f02e2 0xa143b184cf13ea 0x1ca42ec417186ba 0x221c283850b0aae)))) (q (q (q (w 0x33c60484b70972 0xbc03e888b10ae 0x5c42a18ae30056 0x1d8c26784450e5e) (w 0x2dc0964171850a 0x133c44385391796 0x1566014802b0e5e 0x2a52572c72b0c9d)) (q (w 0x224435f88a10eba 0x16dc35b855915ca 0x225424a85e70de2 0xb4017888b10f6) (w 0x133c3b189f515c6 0x156617682af0aca 0x2b8e44385b70a0d 0x33c24a8bcb0bce))) (q (q (w 0x222c43d8857112a 0x150c005802b005e 0x1cbc0b882ed0ab2 0x1d8c2678c5b0aca) (w 0x13ea0b8c28506ba 0x20ea2acc5e70822 0x242e487a51006 0x82c0fd84bd0976)) (q (w 0x1e9a445cbf709b6 0x1e943a0873f07ba 0x7ec004876b18c6 0x1d23d2c0c301ae) (w 0x1e9418b45ff8bfe 0xd741be8b648f4b 0x1e9e3b184cf0b5e 0x2fea3eec7dd09c1)))))) (q (q (q (q (q (w 0x25643d388ab019e 0x5c42b28afd1842 0x2bf43c886908f4f 0x288c2d546918b6e) (w 0x1a44080819d0aba 0x20c0e38c2112b2 0x111443582eb05b6 0x16dc3b184cf0b5e)) (q (w 0x1adc37986690bce 0x25744ab84950de2 0x5c44a6835d05da 0xabc2b2828515fa) (w 0xd3c1e1419d8f4e 0xbac04181c7033a 0x21ac3d382e505b6 0x1cbc1898afd02e2))) (q (q (w 0xd741be84450aca 0x5c63b184cf0b5e 0x18c462d847107ed 0x1d8c2678c21123e) (w 0x159439e87670cd2 0x6760828929020a 0x222a1aec21f0c8d 0x179c0c287a51796)) (q (w 0x2432348c495178a 0x1e4a3d3c1051752 0xd6c2db86b70e2e 0x12540a285e70de2) (w 0xb7c1788abd0106 0x222e157875d06ce 0xd6c38b8c470f15 0xb8c17b814506ae)))) (q (q (q (w 0x248a511c75d06ce 0x222c4748a230d22 0x11140ce87810f4e 0x218c48a890f10c2) (w 0x242c1b382fd1226 0x243448e856515fa 0x1d8c26785af020a 0x33c3ee8c08833b)) (q (w 0x308448f819d114e 0x4142b28171123a 0x2dec26c4171850a 0x133c4fa8a42833b) (w 0x27ca222c3650ec6 0x26941f08a5f0d2a 0x1d9c383873d09b2 0x26422d7c5650cd2))) (q (q (w 0x1cf43b386770c62 0xd945d44691934a 0xf5434889988f4f 0x16be2b285af0016) (w 0x15942d78c5113a1 0x2cdc62945af888a 0xbac2d7817306ca 0x133c4fa87a705b6)) (q (w 0x28720b9c4450ec6 0x82c0fd84bd0976 0x234a222cbf709b6 0x5ce0b98565185a) (w 0x1c5c09685f30f19 0x22841ab835902ce 0x297c133875f18a2 0x21dc43f802910b6))))) (q (q (q (q (w 0x27d41b281730056 0x15946168763099e 0x59c5038c3e82cf 0x105c62541738aca) (w 0x1adc4aa895b0de2 0x1e343c887290e4e 0x31444b08a090b9e 0xb6c175895d0106)) (q (w 0x5cc15782ed05ca 0x2544435894b0b3e 0x2b340b88167187e 0xa144be856515fa) (w 0x26443348b5682cf 0x138438383e10ece 0x2c45880cf09b6 0x33c3c741738aca))) (q (q (w 0x5cc43b885714be 0x11120b9c37d0aca 0x33c32884e107ba 0x21f443a885714be) (w 0xb945bc885f10ee 0x1594267831302e6 0x270a0b9c2fd170e 0xf6c1f08767167e)) (q (w 0x33c26d84e10e0e 0x25f42b28173116e 0xf845fd895882e7 0x2bf445580cf09c2) (w 0x205445944458aca 0x5ce2b28173088a 0xf843b38b3f11bd 0x136c270870707b6)))) (q (q (q (w 0x30b445188d5019e 0xa140b88acd02e6 0x18a20b3c56502ce 0x52c1ad41738cc2) (w 0xd9c51183c4888b 0x1a4662889288b5f 0x229c1a187a511d1 0x2cd448d8bcb019e)) (q (w 0x245448788610786 0x242c3af869105fa 0x2bf4485836715fa 0x5c42b281d914be) (w 0x244c48b8911121a 0x5c6142810502ce 0xbf40b8896b1191 0x2c32082c10502ce))) (q (q (w 0x33c5fb4167809e 0xa161768b9682e3 0x22f2326c6d10c99 0x2f2a348c8a5041a) (w 0x1cf43b6478f819e 0x1e9e02781348f4b 0x2bf23eec9511899 0x354624485b8aca)) (q (w 0x156c2ab878c90d7 0x205c427883e8ab7 0x2bf240bc4430d8e 0x1d7c1ac488b8aea) (w 0x22c609f8354914f 0xb7617782dd0105 0x287245bc70d0635 0x1da418b81ef0caa))))))) (q (q (q (q (q (q (w 0x134c3a182ff0e22 0xbfc18c80d70186 0x1882469c57f0ada 0x15d43b649118e1a) (w 0x252e2db8792922f 0x2bca4a8c6b70c79 0x31b4566495b816e 0x1e663cc800892c3)) (q (w 0x26662218a871065 0x28ca4d2c0f90669 0x1efc03a49c3819e 0x27462038c0c8f7f) (w 0x2c724fac4b9186d 0x160c435496192c2 0x1daa4b0c96110d7 0x26440054a07980a))) (q (q (w 0x2826306863c9323 0xac5344a238d7e 0x29a62448b5294bf 0x311a08ec0290239) (w 0xf5c2054a878556 0x1b7e24586de8817 0x1032204c3d70811 0x12242ed440d87ae)) (q (w 0x175e24485d68bb7 0x1b722eec4890bb9 0xf541fc46dd8916 0x13361ec84cc87f3) (w 0x8da244c4890bb1 0xb411a45d9805a 0x1b6e24586da846b 0x40a11bc2a9046d)))) (q (q (q (w 0xac08341038056 0xaa624284b0820f 0x14a258c4850965 0xa402840538052) (w 0x156014805480a3 0x2be21fbc3d507ed 0x122c05144b387ae 0x122e1a28bcc8147)) (q (w 0x3fa242c4850969 0x11f424f40ff8046 0x126e23e849a893f 0x100a200c0270801) (w 0x9c2024403804e 0x10e0108042880b 0x11a022c0210089 0xf341f440478042))) (q (q (w 0xfb61e683ec87d3 0x171225ac4810b8d 0x12042e445c58902 0x172624186ca8b8f) (w 0xfaa363c4830d8d 0x11f424e43eb879a 0x1b2624186c8893b 0x8c2262c3d10989)) (q (w 0xd1c5774231804a 0x2bbe34b8b8a8d97 0x31e257cc4c91831 0xd0c52b4b0d85da) (w 0x2cde1a38aa694af 0x2b5a52ac02114a9 0xf5458f4ad795d6 0x2c7e1e98c0a95d7))))) (q (q (q (q (w 0x300240bc483102d 0x31ac4e44b3f8046 0x16be58685ae9393 0x223cfc79f0011) (w 0x1ef403a40098f46 0x1ee63dc80748f47 0x110a03ac7c100e9 0x20ac2624443903a)) (q (w 0x131641484c48f7b 0x1d3a3e0c84d0e9d 0x214c3a7481d90a2 0x1ee642587b88e9f) (w 0x1f1a3d9c84f0f65 0x213c40347c7909e 0x20a6427882c900f 0x2cea3ccc84f0f31))) (q (q (w 0x213c3e0482b909e 0x204642488108f83 0x1f423e4c8490f91 0x21243f547d19092) (w 0x131642484c48fd7 0x202a3cfc8430f3d 0x20e4004480b9072 0x1d641c80748013)) (q (w 0x1eba221c8390885 0x200c3db47af9006 0x1f3640187cc8f6f 0x1f8a3eac8030fa9) (w 0x200c3f447e39006 0x1fb640187ec8fd3 0x20023fcc8030ff1 0xf5400548019006)))) (q (q (q (w 0x111e223800a87ab 0x2a1ecc3d90015 0xf2c005445188a2 0xf5e1eb800a8797) (w 0x2a401c8730015 0x2684005482d92fe 0x115643b84548017 0x100a200c3cf0801)) (q (w 0xf3c2024403879e 0x100623f8400880b 0x1012201c47f0805 0x21fc4c0440588fe) (w 0x102e243840a9073 0x1032204c4870811 0xb411b440d890e 0x121e24384b2846f))) (q (q (w 0xf5a1e5c8750795 0x7c40143d7805e 0x200e43e882c8967 0x2be222ac87f08a9) (w 0x223c4c8482d8eaa 0x212644889949087 0x2a425c8871311 0x1a0c10d400b913a)) (q (w 0x1e543cd87e51032 0x213e41c8082909b 0x13ba428c3d509dd 0x145c08348538e3a) (w 0x13b2439c1350256 0x1cfc40c48778e32 0x1dbc3b485710b0a 0x20c0a2835690ff)))))) (q (q (q (q (q (w 0x23fc33b890292ff 0x262630887109303 0x207c3d087bd1422 0x2bda4c8c5bb0b7e) (w 0xbac4bf49958e2e 0xd6a4bfc36505b6 0x1d741ac49a18eba 0x2be623a84ee95ef)) (q (w 0x2cee18083030f35 0x2d4e02584ad014d 0x31925abc7610ac5 0x172c5ab4b6585ca) (w 0x200c3ce4b798992 0x92c0974b8b8796 0x87c19a80ef025a 0xaec3368a888497))) (q (q (w 0x2ea638c84ea972f 0xc925fcc197020d 0x9225fdc37b0676 0xe3c4554c018412) (w 0x303623983f69817 0x242a60cc62d0c52 0xe3c4764c21871e 0x311e16286f2987f)) (q (w 0x1012626c209176d 0x912629c47f1496 0x91a62dc22303f2 0x31ae59f82270562) (w 0x27f263bc2c10de5 0x8245b04c79874a 0x32061c7895498fb 0x27d4644c5b70f19)))) (q (q (q (w 0x12e42df8c369917 0x323e2db85ea991b 0x2632648c38f1549 0xff42834c938c0e) (w 0x12445444c958b6e 0x326633d8bbe992f 0x1cc264dc0cf0631 0xe3c4af4c9d8a36)) (q (w 0x328605b832a993f 0x136a651c71b0651 0x1c943994ca5897a 0x32a65c48ae0994f) (w 0x32ae25e80f30169 0x7da656c0350489 0x2cfa657c25b0c2a 0x32c608c81130076))) (q (q (w 0x32ce39584070c9d 0x46265ac0410491 0x2a2265bc03b0376 0x2c4a65cc5bb0b86) (w 0x1c9464e4cbb86fe 0x32f665389e8993b 0x18fa65fc3e11769 0x330e1158cc18c1a)) (q (w 0x1e8c662c8110805 0x332628f8736998f 0x1c7a665c1b70be1 0x1aec4154ccd87b2) (w 0x334635b86ec999f 0x334e2b38573103d 0x189266ac2a70db5 0xe040bf4cd78cf6))))) (q (q (q (q (w 0x30c06b8a1c99b3 0x1914156823499b7 0x192c15686dc99bb 0x15dc26d42ad8c8a) (w 0x1c945d84cdf8192 0x6f40d788dc9763 0x338e104862099c3 0x23244708c7d11bd)) (q (w 0x127c508882699cb 0x12743cb882099cf 0x33ae102831c99d3 0x33b601180210229) (w 0x2b12559cab315c1 0xe1c3bd4cef8d42 0x1d4c349877c99e3 0xd761ae824299e7))) (q (q (w 0x33d635d866b0dd9 0x33de25d856709b5 0x33e6335860f0c41 0x206267dc6bf0f0d) (w 0x2840284cfd8cf2 0x34062188cff8856 0x20aa5f8c72517e1 0x340e67c862507ca)) (q (w 0x1bcc3768491199d 0x18445bd8710999f 0x1c42682c30b03fa 0x1e1a683c3d107a6) (w 0x712684c4830902 0x117c1f54d0b8bfe 0x1e6425e84db09ba 0x34363dc87bb100a)))) (q (q (q (w 0x12ec2b385bb0aa9 0x34464e189309a1f 0x344e25d854709b5 0x171268ac18d0225) (w 0x1a9c3be45c59066 0xf441e684dc9a2f 0x15bc68985549a33 0x162209dc4bb0276)) (q (w 0x13722c4c7a1105e 0x179a22fc4db08be 0x20aa689c4910ae6 0x741244d1b88be) (w 0xa841214d1d806a 0x347e15286ed0c3a 0x348623e84810bdd 0x2626185898907d5))) (q (q (w 0x207c3cb8a11100a 0x34960c581129a47 0x27ba68fc2b91a3d 0x21142e449ef8d4e) (w 0xe141c388c89a4f 0x116422b84e09a53 0x11f424186f09a57 0x34be1a8832a9a5b)) (q (w 0x34c61bd8387119d 0x34ce0118021022d 0x17aa69ac6150c7d 0xc146834d378ace) (w 0x34ee02082449a73 0x1e6c3dd86bd1031 0x441234d3d8f32 0x117c2c44d3f8486))))))))) (q (q (q (q (q (q (q (q (w 0x333c24c87ba8b13 0x6d42f84ccf8de6 0x350e05b8d2e9a83 0x351601d81b90231) (w 0x91a6a3c1fd0c41 0x88c1838335021a 0xeb41d587ba9a93 0x353667083b49a97)) (q (w 0x353e16082cb1219 0x17ac4b785b71529 0x34c40d885771796 0x2e742ef8d4d12f2) (w 0x25ba54ac38706f6 0x181c2db85cd13ea 0x2a541c7897912e2 0x1bcc376848d0d6e))) (q (q (w 0xdec1c286691a9e 0x25e65ce877b0eee 0xed254acb9d0ef5 0x32a44984d51837a) (w 0x25e64bc8d109953 0x1eec12481f90f31 0x354e1da81b90222 0x234446b83930722)) (q (w 0x34c46948d4f10b2 0x1dec1bd8385070e 0x32405e80cd1a22 0xf124bccb9d12f2) (w 0xe944bc4d29855e 0x353e15e8ae092f3 0x177c1c383851a9a 0x33926a6c37b159a)))) (q (q (q (w 0x239c4718699160e 0x19a41c38385173a 0x6bc6a783b4960f 0x25ba672c385160e) (w 0x2d407a860b0a32 0x4ec69184a90272 0x1c14385860f12ce 0x32fc1f283e70e1a)) (q (w 0x25cc1048bb50c42 0x25a448689710d32 0x353467289751a62 0xe141bd8ced1a32) (w 0x2e743bb86690ef6 0x248c34c891e81eb 0x4ee25486068273 0x3d64bc80f51a21))) (q (q (w 0x1dda4b8c6a113dd 0x27be5ce877b160e 0xe4415e83931aa5 0xe041c4892d1212) (w 0x24bc49a88cb0ef6 0x33c5ce89ef10ca 0x3d406680bd0192 0x1a6456240f592f2)) (q (w 0xec0d6811892f3 0x2c1e252860693df 0x210a672c2bf0491 0x34c63bf897992f2) (w 0x1dda07ac3a501e9 0x3d45524d4d8d32 0x126a07ac88315ea 0x1bb437982a317a2))))) (q (q (q (q (w 0x3d607a800a97a3 0x284425e80bd09b9 0x19e4335861d103e 0x2f407881129a9f) (w 0x354e057835481e3 0x33e468186791055 0x1af635e86ec9a07 0x355612481e9048d)) (q (w 0x28e44934d578f36 0xd410782489ab3 0x9e4233805a9ab7 0x119e0fc825b04f6) (w 0x181a6aec4010c7d 0x1f9410e4d5f8b9a 0x7e411182429ac3 0x2e6601a8b989ac7))) (q (q (w 0x18ea6b2cd630f36 0x1cac59e4d678d72 0x23a616288e8967b 0x2a226b4c0f51561) (w 0x35ae4e0898f111a 0x2a2251dc0b71475 0x35b648a8861121e 0x35be6768d191511)) (q (w 0xca26a3c6111a8d 0xf3426c4d7185f6 0x62c5444d7387a2 0x352419a82b9059a) (w 0x352640f8a110446 0x35d623e84810bcd 0x15fc6bbc67d0ecd 0xe8c1d08a889af3)))) (q (q (q (w 0x23226bdcd190076 0x161a6bec37906ee 0x3dc08b45879036 0xed26bfc1a91037) (w 0x360e1648d818372 0x3616444898b1511 0x227e44f89a31511 0x354a4d1c4bb09b1)) (q (w 0x110c41e4d53861a 0x1fdc16b468b8d16 0x32c0fd8798907b 0x28cc18b87bb0176) (w 0xbfc1c883931b06 0xd5414f82609b0f 0x1e6c3f888190a9a 0x32c0fd84630012))) (q (q (w 0xc5c57e87690176 0xbfc3a18b891466 0xf9c1078bb4853f 0x36264158d4a8a9b) (w 0x25826c5c333048d 0xff42874d8d85da 0x36465098d689b1f 0x364e38784bd1161)) (q (w 0xd468e83b30231 0x1c44185830d0f36 0x1efc3ed8d9309ba 0xd526cacced0f46) (w 0x350c6ca4d978616 0x10ec21f86550cae 0x15b42c187430e5e 0x366e4018d6e9b33)))))) (q (q (q (q (q (w 0x367642c88d11511 0x1cbc6cc8d431b35 0xe441c9857f0ada 0x4fc6cb4d439b06) (w 0x365405e80cd0f36 0x1efc32a86570fb6 0x243c6b68d998f46 0x160c3a1891510c2)) (q (w 0x36726cfc57f0ada 0x235c42c88d11b32 0xe4c6cf8d430706 0x160c3a18d830722) (w 0x1e6a6a1c57f0ada 0x2b326ccc8190c22 0x350e6b48d911a86 0xe4c6cfc6291ad5))) (q (q (w 0x4626d0cd830722 0x119c3cd4d7b9af6 0xac46bd80bd019a 0x1edc40c87c3038a) (w 0x35ea233c81f0fc6 0x61c1aa47b78306 0x3343cd830b04b6 0x61e40c87b7017a)) (q (w 0x2f41aa80af0229 0x9c41038a11061a 0xec15f8d550492 0x21b440f818708ce) (w 0x19d46d0896912c6 0x15b42bf8d430d0a 0x19a43a185830aea 0x7da3dbcd691b22)))) (q (q (q (w 0x1e6c110c22104be 0x1c3c38584bd0c3a 0x35cc26d84e10a9a 0x7f4308822084bf) (w 0x2f4066879b0616 0x922110cd7304be 0x138408c861d0122 0x1edc3b5425f8076)) (q (w 0x1c423dbcd690e86 0x1eec3cc830b0c2e 0xae435e4617887e 0x1f8e3ca8d608d7b) (w 0xec1668d550492 0x350e385863e92d3 0x207c508830b1a91 0x3586307861e9a93))) (q (q (w 0x271417684a918e5 0x26fc4e389cf134e 0x271a6c8cd6f1ada 0xe846b78d6d1486) (w 0x28e44e34da18746 0xe846b78d6b1ada 0x2b444d34d6b8746 0x11fc48a89c10832)) (q (w 0x60c0e249a788fa 0x33b44158d7b0fbe 0x18a44e04ad19a32 0x364c68e84dc9383) (w 0x35541248261043a 0x1ac034803b059a 0x2b443f887e70fb6 0x15b44e084430f42))))) (q (q (q (q (w 0xc4c3a185830aea 0x19dc33686690762 0x1dac68c867d0cfe 0x34e46a442618e86) (w 0x1410e82449a3b 0x1f9c68e8021004a 0x34e4002c3130886 0x19b4334856d1382)) (q (w 0x33405e867d0cee 0x34763a182610cfe 0x34e406680bd0009 0xae41d187ba800b) (w 0x201410e83eb196a 0xc4c3ca87990fca 0x7bc69482429a93 0x3524185871103e6))) (q (q (w 0x35c45c34d499afa 0x1425d84d91a92 0x35f469c80cd017a 0x25a2002c0b70192) (w 0x34a4696496980ce 0x34e468e8969000a 0x32405e80cd1afa 0x19dc33f867d04c2)) (q (w 0x1618987430cda 0x2ed465f84d11a45 0x98668c800703fa 0x36843cd803b1875) (w 0x3464676881904c2 0x3682130cd7d0a9a 0x1d0c2b6826100da 0x1a146be86830ce2)))) (q (q (q (w 0xe8c6b742619426 0x346467688190442 0x88626d84bb04be 0x35d4684863b1b21) (w 0x11fc241807100e6 0x1c2c25d83e10442 0x98426d84e104be 0x1a0c33886850e86)) (q (w 0x1d0c52d40719426 0x1bc0e28d3280e7 0x34143cd806700df 0xec441588190fbe) (w 0x88669c80cd017a 0x8844e38a431229 0x19c43a185750ada 0x8863428d7d0d06))) (q (q (w 0x97e151829d0485 0x1d0c50982210ed5 0x1c42038c07300e2 0x9861868221897a) (w 0x185c3dd87d71b25 0xc141aa430d8742 0x7143ef87d7027e 0xec418680350232)) (q (w 0x2446c541c599da 0x71401d81150232 0x1a2c32a865704c2 0x35aa0e2c3a31a32) (w 0x1b60e2806d0876 0x9c41038d530f35 0xec6aa8249022a 0x20646bd8ad10122))))))) (q (q (q (q (q (q (w 0x19d44018d1919da 0x15d42b6857f00da 0x1cc50983b10e86 0x1b63a1876b00e2) (w 0x71632a8d710e21 0x71434589a7137d 0x7166be8ac51a72 0x1f7c037818708cd)) (q (w 0xafc6ab406f9056 0x206403780670076 0x71433a8d391382 0x15b42bf84d709a6) (w 0x19a41d887430aea 0x33405e80b700e6 0x14038806d0ed6 0x35a43a187b71426))) (q (q (w 0x19d45218918800b 0x2bd4002888280cf 0x4fc6cb8798800b 0x195c6ca80bd019a) (w 0x1eec54487d70caa 0x15fc6c183910726 0x24bc49a892d0ada 0x1cc3b5876910ca)) (q (w 0x25b2036c7431386 0x260c4dc89371b0e 0x3442036c06d1102 0x19b43b4406f800a) (w 0x260c4408743053e 0xdf446c40719372 0x1da448c80c700ce 0x276414f8b891466)))) (q (q (q (w 0x260c4dc893700e2 0x1d0c036806f1102 0x2bf2033c0051ad2 0x215445a88a911a6) (w 0x1403388b9115e 0x338a002caa51ad2 0x12f426e40678c1e 0x1be2ba876a80db)) (q (w 0x1c625485190c15 0x1e4209fc9bf1b09 0x28543b441878b6e 0x9862ba8c50838b) (w 0x1e8a138c3d71871 0x245a14fc3a30742 0x1964388430d8cee 0xe461658a6486ab))) (q (q (w 0x332221dc721174d 0xddc1e144678e4a 0x185e33f876889a3 0x182a32bc56d0ed5) (w 0x13623dbc4a90a62 0xf843efc61f0e16 0x1c8c66e864a916b 0x24d63428ce291a7)) (q (w 0x25a617683770791 0x1e1a29dc7250a75 0x1adc31d49a78b7e 0x285611582469383) (w 0x8ac31e86b70f15 0x2e9e382861e95a3 0xc3633b830d07c2 0x233261dc7190a09))))) (q (q (q (q (w 0x173452e4cc986f2 0x338e0718c2299bb 0x34161f488070f55 0x344618383090f31) (w 0x347625f84c11439 0xc62033c67300cd 0x31408c4d23818e 0x11c45d44d29806a)) (q (w 0x172c3024d4990ee 0x292c2004d538b1a 0x292e31e863b0452 0x20626abc20d0c45) (w 0x355a6b5c4011022 0x10b245bc20d116e 0xdac1914d5787b6 0x1c6459a4d6d861e))) (q (q (w 0x146c6b7c5cd0a0a 0xbd41704d758e4a 0x35ee10b831a85c3 0x1e646bec80f0801) (w 0x361e19f8d6c9b0b 0x1e7c0c587d301fd 0xd9c0a54d91866a 0x13b26c9c36106b2)) (q (w 0x2e746a64d958a5a 0x368638e84ea9b2f 0xfe24e0c9c10f11 0x1dea6d1c4eb08e2) (w 0xd045d14da58b32 0x2a1619f8a849747 0x2bae34c8aeb0c4d 0x1c7a6d3c1b10225)))) (q (q (q (w 0x12546654da9898e 0x149c39a4ccb8aee 0x22de06788b69b57 0x2ffa6d6c22b1349) (w 0x1d4c3bc4daf819e 0xbc617883c89b63 0x1cc26d9c707134d 0x36de3918db58a56)) (q (w 0x1bc26dcc67b0dd9 0xffc31d4dbb892a 0x36fe1a487329b7b 0x336a6e0c2fd1935) (w 0x2d8266dc5670ae6 0x31c5d54dc3841a 0x1be415386de9b8b 0x189c2348dc78e06))) (q (q (w 0x325e24c8c969b93 0x13aa6e5c7470f0d 0x1c2c31d4dcd8b22 0x37461ef84189b9f) (w 0x13a26e9c7471511 0xc40994dd5898e 0xf8c59d4dd7848e 0x33f63358cfc9bb3)) (q (w 0x25626edc4b909f5 0x374a6eec92b041a 0x1ec402d4dd38e8a 0x66c0814ddf8f72) (w 0x17ba6f0c50b0a0a 0x1c9c3264de3892a 0x379e1ed861e9bcb 0x196c3884de9885a)))))) (q (q (q (q (q (w 0x37b635f8be49bd7 0x2d026f7c1b11491 0x1aec5444df1892a 0x14ac39b4df38d86) (w 0x37d639f87688e6f 0xaee15d8b971512 0x2a226fac66d1be9 0x1e621cec39d073e)) (q (w 0x834121439f8606 0x22de1f088b69bef 0x37e630f87050ecd 0xc5a6e1c6771b85) (w 0x2ec18c4dfb9222 0x1eec3d187991676 0xc5c0658b3a9bfb 0x15942754dff863a))) (q (q (w 0x380e063831c9c03 0x2a224e0c5b71381 0x1cd2702c5c10b72 0x1c845184e078e42) (w 0x382e0df83b49c13 0x148c39c4e0d8592 0xe5c0df8a889c1f 0x2062708c3b50732)) (q (w 0x1dac3b484630ad2 0x38563a0876a9c27 0xb941274e178ad2 0x386e38a84ec9c33) (w 0x2e8a70ec7251b7d 0x146c2834ba38e42 0x344419a4e1f8b9a 0x388e05c879a9c43)))) (q (q (q (w 0x452712cd8b022d 0x3343cc4e27817a 0x192a714c115017a 0x2dc6b84e2b8e46) (w 0x38b60728a7e9ae3 0x2872633c0f918cd 0x3782717c67103fa 0x131c718c5150e4a)) (q (w 0x18242ab89c89c67 0x14404e809f0f6e 0x1ede29884a90866 0x17aa71acd110f75) (w 0x1c3c19a4e378aea 0x38e607c83ff09fe 0xc8a505c33b1415 0x381a71dc33b06f2))) (q (q (w 0x8f408a4e3d8676 0x89c111879c847b 0x38fe1ff85008f3b 0xb3c5cbc67d172d) (w 0x15d457d8c089c83 0x390e3908a8295f7 0x2e5c544868905a9 0x1dac3b7873f0e82)) (q (w 0x1da25cbc7b90fe6 0xb54722c73f0cea 0x15a42bc82bb103e 0x1f0c3dc87f3172e) (w 0x37f25cbc3970732 0xba437d4e4783fe 0x392e6a184fa9c93 0x3936047808b0bdd))))) (q (q (q (q (w 0xffc3cd81ef0c7d 0x2e9c3b44e4f81f6 0xfb600983ec974f 0x1bca632c1d118c9) (w 0x36c2728c08d011e 0x11e40bc4db18d1e 0x20e0e3808288f3 0x394e1798337049d)) (q (w 0x20a72ac72b0c95 0x80c3cd408383aa 0xc5c38686229caf 0x396e05f83189cb3) (w 0x80c10b8b3b0f32 0x397e3868a349cbb 0x17ac04a818f0f45 0x4c2730c29b0be2))) (q (q (w 0x30b2731c1350326 0x20141f44c2d8aee 0x16ec2f348058f2a 0x1c243b44e658ad6) (w 0x84c3428e67862e 0x15c62b88e149cd3 0x38562be80c71891 0x179a6ccc60f1b31)) (q (w 0x1d143884e6b892a 0x17aa736c8190f7a 0x2912737c56b0b76 0x12ec26e4e7185fa) (w 0x187a739c61d1a9e 0x39de26e8e758e16 0x1da273cc2131bf5 0xc6a73dc73f0ce2)))) (q (q (q (w 0x39f610683030176 0x1d9a73fc38314a5 0x8f419a4e81980a 0xc9c1bb8350847b) (w 0xc446664e838652 0x1ca4514431188aa 0x113c42583d70056 0x3a163538a7a9453)) (q (w 0x16fc31d87050f0d 0xc3c59c4e8787fe 0x3a2639e8c269673 0x3a2e06a80c71171) (w 0x3a36127809f04a5 0x193a747c5831795 0x1d6c3c64e918d9a 0xdc08c4e938b96))) (q (q (w 0xfec2154e958196 0x3a6633086de9d2f 0xcaa74dc38315c1 0x1b543c54e9d8706) (w 0x3a8625687029d3f 0x207a751c3d509d1 0xb1448c4ea58ff2 0x11cc1fd4ea792da)) (q (w 0x3aae2b2877a9d53 0x1d5c187836f06b5 0x3abe18783269d5b 0x2e4a758c531183d) (w 0x350c27f4eb3946e 0x6c42be85f09a87 0x368e6d184ec9d6b 0x3ad26f3cde709d9)))))))) (q (q (q (q (q (q (q (w 0x84c5b04eb5892a 0x1c0275cc67b1d6f 0x1e1a74cc7031d32 0x14c1294ebb8e7a) (w 0x3afe24b841e9d7b 0x2fba760ce7b1c25 0x125c2f74ec38c1a 0x125c0df85f09d8b)) (q (w 0x3a367468ebc9d8f 0x2a9275ec62d1085 0x3b2e1918ec9861e 0x2eea766c4cf1831) (w 0x139c6064ecf8192 0x2a44542862d0c52 0x2a1635f8e8689cf 0x1412548c37f1861))) (q (q (w 0x1d245524c0d8e3a 0x3a1e1bf89089863 0x39ca204c02f0811 0x19dc3b34e738406) (w 0x3a1c4a14ed18e7a 0x1bb2743c6770cf6 0x35aa15ac67b056a 0x13726b5c5bf0b76)) (q (w 0x373c27f4ed387c2 0x3b562ba88149b9f 0x12d276bc7211725 0x188a76cc7c31076) (w 0x38e276dc3e3042e 0x1c1c3b44e398456 0x3b7e50f81129dbb 0x1de2770c0f91b4d)))) (q (q (q (w 0xfcc2764ee38d2e 0xd7e133835e9dcb 0x188a083ce63020d 0x2f0a773c60d07c2) (w 0x3ba638987790cd2 0x38d601d80351c69 0x204c40f84011acd 0x359e25d84bd1422)) (q (w 0x1032205c02f0815 0xbc243440d805e 0x4e64b88138890f 0x220a4b8c0df15e9) (w 0xd1c7044eeb81ca 0x3bb66778ae09c13 0x2de2629c02718a5 0x1d1c6874b798b1a))) (q (q (w 0x3bbe1a48b669a1f 0x32ba655c3091955 0xbfc6914caf8616 0x195e3a086569a47) (w 0x227a6cec8d71b39 0xf4468e489f939e 0x20161e68804939f 0x32e268ec4811ad5)) (q (w 0x12cc5c54cb98902 0x1e76012879c9717 0x325a6b5c4811c09 0x120c6f94c9788fa) (w 0x38160108e349be7 0x34f271acd211cc1 0x34b45e84d3d8906 0x34b60118e4e97a3))))) (q (q (q (q (w 0x34326c4cd091b11 0xb3c15d4d0d9a32 0x264624089908577 0x1ab6356844b0d69) (w 0x1ad6016802f0c91 0x32aa727c75d1549 0x121c3984cab817a 0x34761e78d1c890f)) (q (w 0x372266bc20919ad 0x945e84dc98d36 0x2646683899097a3 0x2d5a730ced70e61) (w 0x8ac19a4b57828e 0x393c3c64ef185fa 0x2dc6114ef3871e 0x70e2ff81c29deb))) (q (q (w 0x17fe02287af1025 0x3bde10581fb0f35 0x2a2277cc041022d 0x2d6c3b586830ad2) (w 0x1dba77dc73d1cf6 0x294a77ec6830af2 0x229a77fc36d061e 0x51c1ad46638cc6)) (q (w 0x99414548a78ec2 0x3c0e17983c89e03 0x1eda782c6850ed9 0x3c0a3dbcc07068e) (w 0xc3c1944f07868a 0x3c2e03a88449e13 0x45a786cec90651 0x3c460dd8f0f8076)))) (q (q (q (w 0xca2789c2a50f0d 0x1a3c3bf4f1590a6 0x3c661f08e769e2f 0x3c6e380846d0df5) (w 0x335a78ec46909e1 0x12dc26d4cd787c2 0x2a562d08a949e3f 0x3c8616682b91971)) (q (w 0x1532791c0bd1949 0x33c26d4f25819a 0x35ec739831a9e4f 0x244418d4e73819e) (w 0x1a9c3aa877c9e53 0x34459d4f2b8712 0x3cbe18783249e5b 0xca2798c03f182d))) (q (q (w 0x11dc3bd4ab5956a 0xcfc53c4f338ef2 0x148c29b84089e6b 0x3ce633b86249e6f) (w 0x1e6279dc75714f9 0x91a79ecd730186 0xf9c79c4f3f8082 0x37c1954f41841e)) (q (w 0x3d162ba876e9e87 0xcd27a3c5271cc1 0x2c727a4c30901e6 0xd1c7074f4b82fe) (w 0x3d3e1f9842a9e9b 0x20ac15982c30f75 0x3d4e1c38b1c9ea3 0x2e5a7aac2c31511)))))) (q (q (q (q (q (w 0x2a419a4f578586 0x3d6e19b8aa89eb3 0x9122ecc6330bb1 0x1ca46b74f5d841a) (w 0x3d7e27b863e9adf 0x15d47b0c3e118c5 0x3d960df87c29ec7 0x1e8a705c2c31c15)) (q (w 0xc927b3c0450f5a 0xdd43bf4f6986de 0x3db60708b1c9ed7 0x1daa7b7c3f70c61) (w 0x18440fb4f718a8e 0x3dd606f8c129ee7 0x2f5a7bbc3e109b1 0x3bdc40c4f79861e))) (q (q (w 0x3df63ab877c9ef7 0xc727bfc70719f5 0x53c0a54f2d9e5a 0x3e0e1068f289f03) (w 0xefa7c2c5bf16a1 0x8ac5114f8783a2 0x3e2e19c8bd89f13 0xcd27c6c3390645)) (q (w 0x16143b74f8f8f3a 0x7a419a4f918cfa 0x3e5633e876e9f27 0x13ea7cbc5230a0d) (w 0x14c1264f9987fe 0x243f382189f37 0x1f9e0e88b648013 0xed25b2c4991a81)))) (q (q (q (w 0x3e760df8d41859e 0x1de202bc05702b9 0xf845cf4f9f86d2 0x3e8e2d38b1c9f43) (w 0x11662f584590bdd 0x4e4493869d13f1 0x3e963538ae08273 0x278a7d3c3d51ba9)) (q (w 0x3ea64d589d3116e 0x9527bec3731ef9 0x3cea7d5c0a1014a 0x80c4264f3b86ea) (w 0x3ebe22a8ccc9f5b 0x36bc46f4fb1889a 0x3ed636b88489f67 0x5327dbc75d1725))) (q (q (w 0x5d60ba817f0aba 0xbda520c8391481 0x20e416e42f79072 0x16be41c85ae85bb) (w 0x2fb24bfc83912fd 0x20e41704bed9072 0x2bae41c8aea85c3 0x5aa041c8390105)) (q (w 0x1454730416b9072 0x17c42a385c69073 0x3eee50185c69f73 0x18c27dec83b0b8d) (w 0x6f408b4fbf89c6 0x3f0e2b284f09f83 0x30627e2c2c51aa1 0xa6c6fe4fc79762))))) (q (q (q (q (w 0x3f0e1ed8fc29f93 0x277253ecb9d14f9 0x142a7e5c9f1116e 0x1be27e6c02b005e) (w 0x345a7e7c69f0946 0x8345b14fd18712 0x3f5625689c89fa7 0xf5234ac6950c5d)) (q (w 0xfd61fa8fd788aa 0x3c743054fd98c5a 0x14441eb8a5c9e3b 0x3f766918aa49fb7) (w 0x2a7efc37506b5 0x15945e24fe19f46 0x32560778c949fc7 0x193a7f2c6ab04d1))) (q (q (w 0x2cd442546d78dae 0x3fa61fa86269fcf 0x213a7f5c2cb1b75 0x1adc0c34fed8096) (w 0x1be405286fa9fdf 0x3fc63a8878a814b 0x1cc250cca191319 0xdcc3bc4ff38a46)) (q (w 0x404024884e9feb 0x2cc2024c12f026a 0x7244274b318a2e 0x1d5424441db83b6) (w 0x11c40bf4ff78a1e 0x213a1fbc3f700c2 0x10a2eac78d0baa 0x3fe63d6841b169e)))) (q (q (q (w 0x220a5abc4c916ad 0x1d5c6664ffb84c2 0x3c4c40b87869ffb 0x2c5e1fb8b169fff) (w 0x6761f0819d1759 0x32fc307861119b5 0xf841068623033a 0x40063708eec99b7)) (q (w 0x1882801c0e11105 0x11d41fc50059cbe 0x40260fe879aa00f 0xc5a805c2bd179d) (w 0x317c4424f2d9e5a 0x331a806c023004e 0xdcc68b4cc788fe 0x396e1818e5aa01f))) (q (q (w 0x1e8a808cef71e59 0x2d2809c1a30366 0x110436350158282 0x20c641888470b16) (w 0x29f2762c1b51d89 0x15dc55750178712 0x68c0d987c2a033 0x15c47228bdb103e)) (q (w 0x40762ca8178a037 0xed27f6c0291fd9 0x1d5c596501f8586 0x8c0138500965b) (w 0x408e04581c2a043 0xf444c385bf09f5 0x39341245025879e 0x3fd63ab8ff4a04f))))))) (q (q (q (q (q (q (w 0xcaa814c48f0bcd 0xf64428502b86da 0x392e1ff8e4a90a3 0x40b626080a909fd) (w 0x34da817c83f0d91 0x2542f74d378b76 0x20162308804a063 0x409a819c60d1269)) (q (w 0x396c8085035857e 0x12e42ac8c4aa023 0x40e67268246a06f 0x10ca81dc18b09f9) (w 0x13c576503d895a 0x410625b84eaa07f 0x2f2a821c0290261 0x3dfc27e5045816e))) (q (q (w 0x18f43828cfa9eff 0x4126109831ca08f 0x18f2825c3850651 0x3742826c7110f06) (w 0xf9c3114dd198a6 0x40c60489030a09f 0x29aa828c6a71fe9 0x24c0e14a6b861e)) (q (w 0x40760a3901c8387 0xf9462584630c49 0x41563ab8aa4a0a7 0x40aa82bc5651169) (w 0xc3c7b4502b81be 0x41661cd8acc9ed3 0x3d9282dc3f509dd 0xc3c53a4f658356)))) (q (q (q (w 0x3ff61878ffc94eb 0x303282ec22b1d85 0x34fc0224c0d8e2e 0x83c827505f848e) (w 0x1c441f28d98a09f 0x30c06b8b7b09b2 0x418617e820d17fe 0x1bc2504c22b1411)) (q (w 0x3bb43bc5063992e 0x419e20488d2a0cb 0x2c4a834c7251fe5 0x30c6524b138712) (w 0x12e425e80fe994b 0x411e35f9046a0d7 0x1f0a836c36f1e11 0x1b1c40b88470926))) (q (q (w 0x345c4214493992e 0x267c39e8d06908f 0x41be2df8e6a9a2f 0x41c659d81ff062d) (w 0x1b280ec3752039 0x35c6bd406d8186 0x41d604a85f0a0e7 0x311a83bc0c30631)) (q (w 0x2c7283cc67b092a 0x361c498507b81be 0x27a423389b4a0fb 0x1174139805ca0ff) (w 0x50c0ad815d01a2 0x1efc3dc87db0f62 0x17c471a80951e5a 0x1e8c72e8f2c88bb))))) (q (q (q (q (w 0x13246e647b18f76 0x38d682c8b929b9b 0x7fc3cc8e0b0f75 0x397601f879c9c17) (w 0xe647228f551c21 0x1d843af905a9e5b 0x3d44708505b8e32 0x3a7606f8e9c9ea3)) (q (w 0x22ba7a8c3991ea1 0xf441e68983173e 0x41de1819076a103 0x420e3cc87ab008d) (w 0xec02081fb1a19 0x343600880cf041a 0x42162d486ab0ef9 0x16b2843c3e509c1))) (q (q (w 0x3f144645089889a 0x1dec7999088a117 0x423601a8118a113 0x3d52847ce4d022d) (w 0x124469e4f559c8a 0x1ebe3d788269a7b 0x34ac20b849d008e 0x13842f88119011e)) (q (w 0x4246352877c9a57 0x33fa849c2a10c79 0x34aa67fcad707f6 0x34ae56481190026) (w 0x300251cca3915c1 0x41543bd5095857a 0x16262c48c04a0ab 0x2a92848c5a92121)))) (q (q (q (w 0xba4381509794ea 0x4236066908ca133 0x205a84dc01d09c1 0xec482c48178cb2) (w 0xa1e1438356a13b 0x111284fc1b90f75 0x2a22222c4530ebe 0x12e47cc50a18c26)) (q (w 0xf3c1e9863aa147 0x16041f284d8a14b 0x42a61628db8a14f 0x1b7a73ace7509bd) (w 0x42ae38087030d1e 0x91a856cb0b07f5 0x187a857c021004a 0x419a858c3cd07a6))) (q (q (w 0x112c6e450b3993a 0x42d62d08b2c9b93 0x210a85bc20d1dcd 0x1ebc24d50b99442) (w 0x69c84f47af808a 0x42ee1d28aa4a13f 0x1a847fa50bd94ea 0x430619f8e8ca17f)) (q (w 0x1d9a861c0df025d 0x408a862c57f0d06 0x1c1c2c450238042 0x317a2c4c7450e8e) (w 0x294446450c781de 0x44a528cc23061e 0xed2864c1af0192 0x433616790cb8366)))))) (q (q (q (q (q (w 0x9442e82cb048d 0xc0c18c50cf8042 0x211e4238ae0a1a3 0x3da226fc70b09bd) (w 0x1a8400550d392e2 0x3e7e3ab8f9ea1ab 0x30927bac3391ee9 0x186409c50d786ee)) (q (w 0x1b5e39386d68273 0x26327f8c7211fe1 0x37c49850d98b32 0x3a161bf8e84a1b7) (w 0x3caa3dbceb10f6d 0x1d5c7ef4eb18b2a 0x3f7e3a8877a9e57 0x331a81ec04d2079))) (q (q (w 0xe248424cc7804e 0x43761068b80a10b 0x3c724e8c52113a1 0x8e40024f1d8b2e) (w 0x36661e98d98800b 0x40fa0e1c47d0385 0x120c249447d8a5a 0x162639e85888927)) (q (w 0x1172686c0211a19 0x1d444c2445d8536 0x3cf606b8f3ca1bf 0x359a7aac2b31ea9) (w 0x8447054d678972 0xf9433c8e749c17 0x260f480089ceb 0x212a870c7ad008d)))) (q (q (q (w 0x188c4c750e39796 0x34e2872c3cd07a6 0xed2873c9490e92 0xe460d7839111d2) (w 0x23a601380250c7d 0x43a6193871d1b45 0x39726d1c04f1b45 0xb248654e5d8072)) (q (w 0x403e3ab900ea1d7 0x2c72876c3e30835 0x401c0bf50ef81ca 0x43ce25f84fca1e3) (w 0x43d6187836d17ad 0x43de01380210839 0x18ea87cc72514ed 0xf5c71950fb8c26))) (q (q (w 0x1ee4410849ea1fb 0x43fe80384ee893f 0x207a880c0e50655 0x13ba881c6890cea) (w 0x144471651058b4a 0x143c52f8562a20f 0x7fc508910294bf 0x35347df8738a213)) (q (w 0x102c719510b8d32 0x236c71c88e0a21b 0x30ce7758c3291c3 0x443e4688371121d) (w 0x3a8a680c3f31a01 0xfbc7eb511187b2 0x14ac6804fd789d2 0x444e86c877a9a03))))) (q (q (q (q (w 0x44563ab836f0ef9 0x3aae3ab8eab0bd5 0x397e1068e5f0c45 0x342441585c51ffd) (w 0x59e19e81668b8b 0xf845d781551895 0x268e2b689a29a13 0xcf47a18a751199)) (q (w 0x41c6838879a9e87 0x41c406b82110639 0xd7e3af835ea22f 0x36643118e2f0c3d) (w 0x42d458e4e2f9346 0x446e6cc8622a233 0x283c16a88711d49 0x21c605b8a5085ab))) (q (q (w 0x2cd2528c57f1f29 0x247448d8ea58eba 0x3a944c34f959252 0x261c5d8897aa23b) (w 0x294415d511f9336 0x346432b808d141e 0x21c41da8d330232 0x3e46b68f94a243)) (q (w 0xec408483510226 0x8e43978871213a 0x34944388afb2242 0x361c5704f9590e2) (w 0x7144214d87933a 0x281a0e2ce7b0e7e 0x447c0e28a890afe 0x2ac407c8657174a)))) (q (q (q (w 0x2ac46a281131b0e 0x34cc7ca88711b0e 0x21c6341876e838b 0x39ec5448d458afe) (w 0xe640e24d878cae 0x3e563138842838b 0x71488fc29b0769 0x247459a891a838b)) (q (w 0x4dc39d8b391252 0x2f2c2c1815b14b6 0x160c064909d15f6 0x27d488e41c5838a) (w 0x4fc25a889f1eaa 0x20ec84e85750afe 0x3d5209fc2c30f86 0x318c6b9876f08c2))) (q (q (w 0x34cc32b8e45027e 0x447c1da81c50732 0x7160f98334827f 0x4620f9c6890edd) (w 0xa943764929943e 0x9ec00b805aa23b 0x15fc0f9405b84fa 0x261c4428a8884f7)) (q (w 0x44861b68b1ca23f 0x6f47db8fe71319 0x403476c5123a13a 0x195c89184f313ea) (w 0x6e40d3909d072e 0x42745c9813f037a 0x7143a08710827f 0x20dc3cd8d11096a)))))))))) (q (q (q (q (q (q (w 0x7163df87a30f76 0x438a76cc51f15ad 0x157c54650e3816e 0x4fe401813e951b) (w 0x360615d8d811511 0x4fe1c7813f1549 0x393a891d09d1725 0x19a47ca5125871e)) (q (w 0x3ea67d488fa9f2b 0x350288fc9bd223d 0x1cfc6c04d418372 0x37044984d818e82) (w 0x195c50e413f827e 0x34960c18d24a24f 0x44a60cc855f0bad 0x44ae3a8875d12bd))) (q (q (w 0x3ec2896c13f0015 0x1e2c799877b0cca 0x1ca4187836f06b2 0x212c896813f2256) (w 0x90a09fc931154a 0x2cd44c64fb18412 0x44be25d84daa257 0x2a5209fc38f027d)) (q (w 0x432488c4a95870e 0x432607c838f154a 0xaae33282ab0db5 0x446684e8b9d1915) (w 0x5142eb8a870f21 0x16541c38ead06b2 0x1de46778aa519e2 0xdbc8445131870e)))) (q (q (q (w 0x255c66f88cca113 0x2e7425c84cf2112 0x2d645525089a13a 0x16dc3c886610db6) (w 0x44c43bc86e116a2 0xe3c07c9089070e 0x432488c87170e4e 0x2d6684e8b9d09e6)) (q (w 0x3ccc3bc86611f5d 0x44b45ac8930a113 0x16a4582413f827e 0x9b45434b598d3e) (w 0x17bc35b894aa193 0x12642f851198de2 0x44c62bb8bcaa25b 0x370409f51338192))) (q (q (w 0x23415e8a54827f 0x4fe09f9122a26b 0x1b3c7d7859f160d 0x20dc25a4b078f12) (w 0x44e661c8848a26f 0x3f2a89dc04d085d 0x9c44244d599ab2 0x25f45d8884a84e3)) (q (w 0x28742de87a29f97 0x8bc10a82010f36 0x44f633d860d16c2 0x44fe26585d114bd) (w 0x3dca843c573210d 0x3247474f7383fa 0x1a645858630a283 0x213a585cd970b5a))))) (q (q (q (q (w 0x331440c4d979d3e 0x2d361f08b4c998b 0x11525f9c4b717e5 0x446a2c7c59f0b1e) (w 0x167e2b9856709ae 0x395a8a1c011008d 0x28944a04e57842e 0x451609f89db1dfe)) (q (w 0x1e8c4cd889720e1 0xed44e588970586 0x2ec06583970732 0x24944ed8eff1282) (w 0x24ea44bd145027e 0x220a492c9371c86 0x1e047a38941827e 0x16dc71f89ea9337))) (q (q (w 0x102407c8ef31872 0x39844d6851513c2 0x266c4ea89ed1b6a 0x26b609f87811dae) (w 0x272e48c8f471239 0x30ca4d6c9ad112d 0x3a9c1da4c3386da 0x2472753c13f0762)) (q (w 0x3a9e7538e4317d6 0x36aa44bc897135a 0x32424d6c7811dae 0x8446fe4897912e) (w 0x144466e4dab9806 0x300c0ff8daa99bb 0xa040f582629b57 0x1da46c0846504fa)))) (q (q (q (w 0x7ae722867f0ede 0x69c131c3971b55 0x22244df898b0372 0x4fc619899b1276) (w 0x2464721891c88cb 0x1196648813f08ca 0x119447c8a8311f9 0x4fc44b899d1dae)) (q (w 0x294c47c44658f02 0x2a94619836d061e 0x354244bc13f071e 0x22044c188fd9eae) (w 0x3d5a4cdc13f1372 0x35444cb89c71126 0x1e0441c49b99f8a 0x261c44288fc9073))) (q (q (w 0x38fc49e4a83937a 0x1c1c27e493d9266 0x3e460182750ed2 0x16dc368893d1aa2) (w 0x3b5c6da8ef30f16 0xe3c552875d0f02 0x24f654189b901f2 0x225c005899b1072)) (q (w 0x2482232c465133a 0x16dc368850107fe 0x36d4779878b1226 0x2a943ae87811dae) (w 0x3e745cb4897871e 0x119457049219aa2 0x4fc44b891888cb 0x2ec838489781f2)))))) (q (q (q (q (q (w 0x15e440c8a838632 0x39143b4876f0e12 0x35363a88d4c9867 0x11944a08f3b1921) (w 0x36061098b6288cb 0x384a541cb3b1505 0x13ba59dc8190e82 0x3d1c46e4e3f8e2a)) (q (w 0x31c51248dd91b2 0x28ac49288dd1c87 0x28ae3c08ed7027e 0x39844cd85151279) (w 0x1c7a49ec7811532 0x28aa4cdc75d061e 0x24f6232899d127a 0x2c5428a88971235))) (q (q (w 0x4fc49e89191246 0x3b844f44897933a 0x2c544a18515018e 0x225c4ee88e51532) (w 0x2674232813f1456 0x23763c088dc912f 0x4fc46e81af1d4d 0x1cdc75a8912927b)) (q (w 0x3f1409f8919067e 0xcfc7218908867f 0x3f14493433f9f8a 0x225c49e908b067e) (w 0x11943c0899d1dae 0x1cde8368aa4867f 0x237a44bcfa31a99 0x2a6446588971ce2)))) (q (q (q (w 0x4fc46c88c911c6 0x1d4459a89d4912f 0x156c58549139072 0x156e3a887811a9a) (w 0x24dc2ad8e7113ad 0x177c3c08ed713b2 0x156e41c813f1226 0x31c489c0f90225)) (q (w 0x4fc49b89d3127b 0x390c49249d9835e 0x3efc6a64925827e 0x31c7704a2b8d32) (w 0x212c515893f1617 0x39c44f14b35962a 0x2c2c4984ea79272 0x27644928b351d4e))) (q (q (w 0x246a2adca990ab6 0x272c58a85151616 0x2a642ad89091232 0x1e04232813f112e) (w 0x237219fc33f133a 0x119409f88c91f8a 0x27522adc33f133a 0x20e448c8fc5193a)) (q (w 0x24f449b4897827e 0x6bc09f89d31532 0x3d1c4f048dd912e 0x24f449d49199f8a) (w 0x3bca492c1af0a4e 0x3f1449249cb8b6e 0x24663c08919162a 0x246448d893d1211))))) (q (q (q (q (w 0x237454c8897035e 0xcfe4ce833f0ab6 0x156e28a8a812219 0x140244bced71b6a) (w 0x23761ff80f91396 0x23ec2048c391202 0x240c6da88f5112e 0x3b5c09f88f90212)) (q (w 0x231c1c88781120a 0x225a19fc465067e 0x4244a083918f02 0x2c544ce4465933a) (w 0x2466293898c9203 0x212c4be88dd2271 0x26743c08ed70812 0x250448084650a56))) (q (q (w 0x24840054465933a 0x2b141e588030966 0x2674480891908ca 0x2f4c30244659282) (w 0x33bc7fa48dd82ee 0x249683e8c909203 0x33847d1893d1095 0x1d441b98da50ef6)) (q (w 0x20e46488781202e 0x119419f8941124a 0xca219fcab1133a 0x11961b6830f1dd6) (w 0xe6484f87ef03d5 0x7ae1c783b5072e 0x20e61cc81b91b55 0x24962e687291fb5)))) (q (q (q (w 0x3e43df913709f9 0x71246bc8db11ae 0xf3c23f800f0172 0x13fc089811709fa) (w 0x235c2c2911f01f2 0x1c243838741170e 0x13f20e2c7690ede 0x3e43a084bf1ee2)) (q (w 0xfd24e5c8db1b3a 0x367a4eac6311d26 0x1a1434489cb0ae2 0x177c3c081c50cd2) (w 0x7161cb83991c8a 0x8c24ecceff203e 0x37400384c11606 0x34443e487eb066a))) (q (w 0x1e8c3dd814f14aa 0x45c1cc81c5001e 0xed416182b30226 0x2524434894f01f2) (w 0xc4c09f89d912aa 0x38b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66498742336049359281397801),(4,1338767792904755858476653420265476),(5,2064508),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(36,4381532844222661455497714086346886),(40,92369178460297),(41,109961364504713),(42,109962438246537),(43,584364524550254464584577687578),(45,663568504858214719061443706896),(51,58830650449961),(54,46733808017427),(55,68727664812117),(56,8892344074404871348384),(57,68725181472797),(58,14942214005766452543494),(65,869290396399935622),(81,1076457628526428294),(82,132507124990097),(120,382823562593116179),(122,66498742336049359281422377),(127,10256777031044749778962),(129,10604445847),(130,8154023897059201384501),(131,65289890294399977332572296),(142,109961968525449),(156,1067479014090604588),(157,8892344075504718520480),(159,5704785945),(179,8892235966570518880409),(181,869292046204256390),(184,414377898519330841),(185,16040943845),(186,56826376431345803499569292),(195,17114710111),(200,9224218816401005355167),(206,454914145604149284),(224,1582186419313723367543556622385158),(225,237708969987889299084955287558),(226,2843651302504052783827074074395074087943929881),(237,869290396399902854),(245,2535580998481826044398899258662918),(249,68725651382317),(272,549493036313624595),(279,62129319985199),(280,10847144907794660253730),(282,11678318759),(283,15436439719),(286,1844859075298320367636),(293,65288230010875998232543282),(303,61026049794084),(304,69827377766485),(305,1582191376817016089552187170095110),(312,17114734694),(317,68725181620269),(322,72846488418328237785325725),(323,8744603470484221411469),(329,8707786544080223551645),(335,1783468337351753734),(340,1008921229187940496),(341,131957436235947),(342,9372054006909886062790),(346,508967237810774061),(349,20771479569277307081933198623699615750),(362,152464114477134587713085217838070407348240),(366,1085464828586475654),(368,1085464828318040198),(376,7121289990348245041297),(379,1085473624947933318),(390,4612194980717128228937),(392,75566940577960761782386868),(415,1148483880039546905),(426,549500184615862322),(427,103366643761306),(430,9076870067973228142628),(431,8670816494189718904986),(453,3557138473),(456,1148554808607285400),(462,2576128490155799620174094574682118),(463,118779396986073866154590212),(485,67),(490,1613958),(491,199),(492,1728646),(500,11953868503918762827780),(501,11953940561512800755716),(502,11953940565911115702281),(506,1053968221517553861),(507,524947030216845904905967476884),(508,125358017413317),(509,125358554316997),(512,179226167279687),(513,179227241021511),(514,179227241136199),(516,14362935495),(517,15436677319),(518,15436792007),(541,140204444491977),(545,14942340130748496445506),(546,8670816494189718782108),(547,1679494),(550,995415926790119602),(551,1794182),(552,1925254),(554,128657491853447),(556,53332622811168),(558,8861379633112344753553750623601065462717336403974),(559,46734747738132),(562,102816485187668),(563,136903627710648),(572,56825859922511189674983568),(574,959377232891158662),(578,1080987070704001168),(579,16711876807),(580,1144037465621479582),(581,138005420974249),(585,18445188629502782599727253331441336326),(589,12396644407632368042000),(590,12396716465226405969936),(591,2271867584580155762065474714730502),(600,1080978823225868432),(601,7),(602,12913288357932669026334),(610,14647120165776485146642),(614,119861130461395),(616,869295895300382880),(623,445906946349367316),(627,1121522214719889577),(643,999917878962077846),(646,131399223476272),(669,75264745971508706415280280),(678,454910294360227845),(684,29319919527919614859747397),(685,1121514519011066008),(696,8389353501),(707,2150173130585465956269840052797468),(708,314473947989597450677443067924),(711,1053966022695166087),(719,16783471070798656966043445651969196036),(727,77077913200373681049804934),(729,118761216090247),(730,140203706343622),(738,172883715394664809134922252139825038114846),(739,12913288357382577635358),(740,13503584176538450182190),(746,77078245480473182174576774),(747,1008928926708973726),(748,11678310503),(749,1144037465621446814),(750,1144036915530088606),(767,12064494896574430781444),(779,68727664943149),(789,132506520682669),(806,9408947495606859382950),(811,8389353557),(817,1067482316921069746),(837,2271899778577775274351287710793772),(840,8412471985915394564120),(842,129207985799341),(854,1135039063399366828),(856,130857387614409),(858,15973802119),(862,508966138701799465),(867,13503521126143666995246),(868,13503584177088541573166),(869,9187491964736656031880),(875,1148547113099509926),(877,1080995317913796782),(878,1144046262788374702),(879,1144045712696983726),(923,139100368830522),(935,123315082738712731500363834),(967,414379000178581529),(968,17114710238),(970,14351864145614343290884),(971,14352044320389790793794),(972,14499438098204019703812),(973,14647012050793696116740),(974,193138594917351635189179219972),(975,14794586003383372529668),(976,14794766178158820032578),(977,14610172612439680614406),(978,69827377856604),(979,65289410679062857581273236),(982,3252489),(983,237708971094869580593655521284),(984,2048716508564178817836828718137350),(985,3219725),(987,9187564039926101622977),(988,14351918195407746891782),(989,14462598659850004201478),(990,14757800630218742456338),(991,14794640053176776130566),(992,118781610915157872095215674),(993,15089787958356128956422),(994,1703885825068828578298268649308164),(995,3219733),(996,3252501),(998,3350805),(1000,3252503),(1002,3350807),(1003,3219739),(1006,837765198806908986),(1007,486444291267928132),(1009,2028404384168011847711556643110916),(1011,7121289984300931063961),(1012,3350821),(1013,3252519),(1014,3350823),(1015,3219755),(1020,3350833),(1023,311984466314842790047477006342),(1024,3350847),(1025,79),(1026,269896318663066720822047588356),(1027,3219781),(1028,3252549),(1029,3318085),(1030,8191322758108935512214),(1032,3252551),(1034,563000536660877337),(1035,277332120255001184419984195630),(1036,14610298737421724516418),(1037,17594266624008),(1038,120897231099483473150951482),(1039,15053020595190753755202),(1044,3219805),(1045,14499618272979467206722),(1046,1139532766214004890),(1048,67793143081153682580200889057141964828),(1052,1582191376817016094064033671618566),(1054,122105640140007374858846224),(1057,1867876),(1059,9335178522162772082732),(1060,1884262),(1061,1753174),(1062,11419197076555677939049360733958707010131013451780),(1063,95668115996806),(1064,120960574455942),(1065,990909029164671124),(1069,14832083003),(1077,68725181423645),(1080,68726255485005),(1081,64382089016960940734840968),(1083,1130522268021588116),(1087,14610384315710249123869),(1089,1736788),(1093,68725986992187),(1099,1121514519010672766),(1103,628911625031406149845175746576),(1107,986391685037965469),(1112,5719941592802364574673127533150226),(1114,486444291267928137),(1115,3726625148993387438105),(1129,136904701427880),(1131,2386392093377023609533890307430199784907079686),(1134,4564086920333338412903721860235404),(1136,69521130536906402029600793),(1140,6913015815),(1145,995414278663643334),(1147,1026913077574344741),(1150,2535541384400568912228452883701766),(1152,139100771688560),(1160,59380406312996),(1161,47830903496724),(1163,563017030879158357),(1164,136903762026592),(1168,2535581004224666413939102008418310),(1170,140202833797333),(1172,6936791021106028027912),(1176,1474612),(1178,563005485335552041),(1182,391842306787090457),(1184,14227611673),(1189,1148555360443678815),(1192,131398552535078),(1197,9999654948),(1200,53199119357137852752724021),(1202,9076793500193768792262),(1204,8892199939423304261792),(1205,46732801359901),(1208,99516339626008),(1212,139104126632036),(1214,1638472),(1215,58337570675921678262050950),(1216,8855464068462991482920),(1218,1139548158973976733),(1220,6571802793738510381642197017845764),(1222,1835104),(1224,1416263395516071695166875080784786096824303620),(1226,135802304028826),(1228,12950091770787864870978),(1229,1148553159004086453),(1230,2031736),(1232,1148521271623303322),(1233,68725584339012),(1234,47832111562777),(1235,572024230268117079),(1238,1148554809278374072),(1244,72540161299781078873341977),(1245,954858789118541908),(1248,77078245480411604422746182),(1249,46733204037657),(1252,72845935074565467380719792),(1253,35560013252661718420440112312875163664),(1255,262469585527588075253608267780),(1256,8523364146487770816665),(1258,77078097861495045276573909),(1271,184663529318678545),(1274,51682885672985),(1279,436899197472735261),(1280,508960089374457885),(1281,47834259308569),(1282,846776247694729369),(1283,68725651447828),(1284,60480052568105),(1285,1121502422235496621),(1286,1582186420220897410657437207363590),(1287,2271823009066154195719340926566406),(1288,15089733908562725355524),(1289,8389492795),(1290,56628070391816),(1291,1139548160517480629),(1292,1139548160517644384),(1293,815249400431583380),(1294,2150158270771006118228631549427716),(1295,103366241173525),(1296,16980517093),(1297,572019281996062758),(1298,434196),(1299,92919873732657),(1300,140202632503382),(1301,9408979020804116914389),(1302,869298094323663017),(1303,959366238378991769),(1304,1121531561441165465),(1305,3959857172),(1306,55528894382121),(1307,17114800312),(1308,16175112236),(1309,108311895253074),(1310,136905708019893),(1311,136905708019881),(1312,1013416030708703366),(1313,1085473625686253728),(1314,55528894382125),(1315,29140413947945),(1316,563003286043754525),(1317,18278974272894011857553619267084222470),(1318,959370086871015577),(1319,60480052051990),(1320,68727060734029),(1321,959370086871089309),(1322,193140408490553001469529890820),(1323,1085473624411070617),(1324,136905708019865),(1325,68727664713757),(1326,9076798002144061595846),(1327,5071211534515746555492944578134168),(1328,139104999669869),(1329,9335178530960543547549),(1330,35737349365785),(1331,572010485164728352),(1332,139653010940059),(1333,1139545959749345461),(1334,436900846606229533),(1335,116010826244244),(1336,1139516820946329748),(1337,9335011874132884627609),(1338,139100771778741),(1339,9076770979996407218326),(1340,16711999672),(1341,140204713017532),(1342,1139527816330846334),(1343,8302007727800892760212),(1344,16711999704),(1345,119988322805685196190433284),(1346,4685981958111478079561),(1347,16040427691),(1348,2150158270771006118235229424582662),(1349,136903627808952),(1350,14966554779),(1351,136903694753973),(1352,1139516820946264233),(1353,1085498366040219817),(1354,1139534412930850942),(1355,869294245227577480),(1357,833265447134036008),(1358,8892199939422498898056),(1359,1085498367919268009),(1360,5704687645),(1361,129757741752521),(1362,1523770),(1363,136902688047257),(1364,106115422945461),(1365,8449581680389965529224),(1366,833258850064269364),(1367,414379000178581533),(1368,1376296),(1369,16980418604),(1370,9335115471767989559444),(1371,129757741686985),(1372,7121222428107295891592),(1373,15369674953),(1374,797230050293841964),(1375,1085462629294850184),(1376,7121258459103539544200),(1377,136903694753945),(1378,1966192),(1379,9334921797192333541524),(1380,436895897662758932),(1381,127008023060646),(1382,1572928),(1383,563017030879059997),(1384,9408965512745557180457),(1385,47834460618772),(1386,68010047216041584393093256),(1387,8412688191692790612104),(1388,990912329042010260),(1389,1139548160852983981),(1390,1139516820946329778),(1391,1876102),(1392,1409068),(1393,7969885235041178214486),(1394,1071983719337214118),(1395,101166412267655),(1396,869294245496037512),(1397,139104396026044),(1398,118760745795718),(1399,1139539910891774092),(1400,56631627382820),(1401,3557064724),(1402,1245208),(1403,1148521271623303338),(1404,8117526774615312072845),(1405,68725986992148),(1406,8389361723),(1407,69827377799213),(1408,8523368657784919367830),(1410,140204713017564),(1411,42374213577184451777488465662691246237),(1412,1139511872942653613),(1413,436896996167753753),(1414,1085473625619144864),(1415,1139543210835943593),(1416,1085498366040080493),(1417,1139543211641249949),(1418,17114800344),(1419,5132016670342313305401236894490772),(1420,8892159402078050238600),(1421,75263491412734719762284680),(1422,1277980),(1423,255045572327589054522597621764),(1424,56627600588808),(1425,88521223381088),(1426,737829794609565677363315097612),(1427,65289853292827638014066824),(1428,58337459905374246998802568),(1429,136902687924377),(1430,139102986395805),(1431,68010047053911997807755400),(1432,1139528917520195737),(1433,139650862153787),(1435,136902688120985),(1436,1126002723327942810),(1437,119688268305301607734149186),(1438,8523395679382683590806),(1439,193138595101796555179694358532),(1440,572019282331623504),(1441,8389361715),(1442,68009493651589786521206920),(1443,1076461477756739720),(1444,8412399873894994190360),(1445,46733808017428),(1446,454910296507981849),(1447,40136872591377),(1448,51682885672982),(1449,72845197015620544632070284),(1450,61030076817476),(1451,8191345281055881388189),(1452,1148557009375305885),(1453,8523849836),(1454,508966138030718993),(1455,508966138030858257),(1456,59380540940324),(1457,3959857188),(1458,508960090381066257),(1459,905324691983769753),(1460,905329639786094745),(1461,14832099453),(1462,990912329042010308),(1463,16980467941),(1464,1139548159443738805),(1465,1148557009039663285),(1466,1139531116543770772),(1467,68727664943205),(1468,9408852907918848647322),(1469,454910297178931221),(1470,106114214731921),(1471,121506639347867),(1472,56628070391844),(1473,8389492835),(1474,68726725320740),(1475,409607),(1476,32439150157865),(1477,1697253593662491852804),(1478,67627213692964),(1479,563009333827960868),(1480,328785314464317460),(1481,2080894),(1482,128655344099495),(1483,2535541384400568912230651906883590),(1484,216197523877076997),(1485,1085497266528592041),(1486,16980598910),(1487,382851052867067929),(1488,544759510679549847462653173908),(1489,1148554809278111897),(1490,328785314934104084),(1491,68726725320772),(1492,1130524467246309524),(1493,3578997135614385790996),(1494,454914145604149268),(1495,454911396825079828),(1496,16711868617),(1497,62126769381408),(1498,454910296172298260),(1499,508963389520060452),(1500,136905708085401),(1501,3726679198787327729684),(1502,3726679198787327926301),(1503,486444290798067748),(1504,3579096243393221804052),(1505,486445391383535689),(1506,508960090381426720),(1507,3579051196402905620505),(1508,869298094323679401),(1509,50583374045204),(1510,16846364856),(1511,53330676416541),(1512,2292179709278148300181285718179856),(1513,122610177753243),(1514,66498779337617295385608200),(1515,7859159753297432559773),(1516,7859159753297432559769),(1517,35737148137504),(1518,9999654962),(1519,1121531561441042585),(1520,136905708183705),(1521,1121531561441239193),(1522,60480052568134),(1523,495452590638293065),(1524,508960088569258013),(1525,62126769414176),(1526,869292046472691846),(1527,463924643527991334),(1528,136904298913976),(1529,9076766467046702309459),(1530,50583239565332),(1531,414377898519330836),(1532,14362566807),(1533,9335174003719268614292),(1534,508960089106317320),(1535,55528894308372),(1536,454889953663721480),(1537,434212),(1538,67626139820052),(1539,136904298799288),(1540,563003285440184340),(1541,102264782463000),(1542,999917878962077875),(1543,68726725247027),(1544,382835107532316680),(1545,869295895300251796),(1546,116011094679700),(1547,436889300727111688),(1548,15369666760),(1549,1112510068736827588),(1550,3557081110),(1551,136903694753961),(1552,102266124640300),(1553,102816485318804),(1554,869298094323605652),(1555,68727664812061),(1556,68725986779165),(1557,614085967448973804700899147924),(1558,53332018634781),(1559,121506505031821),(1560,12483289211),(1561,170159130006028912433743596102082615099396),(1562,1139548160853246157),(1563,51682885648409),(1564,140203907670214),(1565,9261373532570816012486),(1566,47830433693704),(1567,102265856204840),(1568,713079154663467799570886598672),(1569,66497856833785376866992273),(1570,53332421566534),(1571,508966136890007597),(1572,68725651185684),(1573,50583374045252),(1574,508963389520060457),(1575,972891882211819529),(1576,8523849820),(1577,3763523139640452431888),(1578,1220661),(1579,6778429481),(1580,508966138030923824),(1581,24741763375112),(1582,68727060791341),(1583,47834460635158),(1584,67626139820100),(1585,68725651447876),(1586,7121289985950198505625),(1587,463918596079820825),(1588,140203907596463),(1589,12961311709363767050886573694671454212),(1590,869291496716894365),(1591,1085473624679514269),(1592,1013416031648415901),(1593,1148550411634475184),(1594,8301940138067320078360),(1595,508966136889843753),(1596,139654889177147),(1597,47834259308583),(1598,486445391383207977),(1599,96768365756455),(1600,117660227125313),(1601,130300517498972),(1602,936859236700323909),(1603,614076597093131538623662129304),(1604,140204511772767),(1605,9408965512744483332121),(1606,572010484829167641),(1607,122602056810528),(1608,1523777),(1609,999920077515260000),(1610,972895723387936791),(1611,2292174757820739162940200003551238),(1612,4169419070954866581540),(1613,46732801359897),(1614,16711950551),(1615,138550948364353),(1616,103366442524693),(1617,138001327235220),(1618,50583239565331),(1619,16711868600),(1620,98967589707817),(1621,46730989215763),(1622,184668477859241989),(1623,3800295016303744548899),(1624,1582191371074175674986433171587076),(1625,1071983719337238694),(1626,328789163828871193),(1627,436871705521192977),(1628,2576128492272046993798200480104454),(1629,1139543211641413805),(1630,1135044007644069974),(1631,454910296507842580),(1632,56631627399206),(1633,56631627399209),(1634,262474119257666047147497807938),(1635,3763460089245669244944),(1636,7121294495048188510236),(1637,4169401056556357263389),(1638,137455463710854),(1639,172882219932017626141809767078320173989894),(1640,131399223705648),(1641,123314344747336099095494722),(1642,1080995317913796785),(1643,4169419070954866581545),(1644,76472675527300427052908684),(1645,2048763556028991764277431701413894),(1646,9408947486809692741830),(1647,436895898602283033),(1648,1008892082800304153),(1649,959369537115234457),(1650,202684525636100104),(1651,18611139252880031170941630281695674372),(1652,2271892346101135253292025345753104),(1653,29140078370836),(1654,1677885447),(1656,1139548159443640477),(1657,1139539913710731452),(1658,572019282264498224),(1659,53332421550100),(1660,62129588445220),(1661,572024230469492830),(1662,119687825596956837415600194),(1663,564565947730730927420475768984),(1664,75264081839173659937538200),(1665,973055026759360682935169073188),(1666,9777152703221035737092),(1667,8187830322),(1668,3726634162791054057501),(1669,1947304459941199242945950717706246),(1670,1724197950976484900374946167070729),(1671,572010485097603098),(1672,1769950940862922756),(1673,508960090515742797),(1674,427859558866821140),(1675,138546988474418),(1676,5704802324),(1677,973052910733325468065098907668),(1678,38387305919409498479984711),(1679,508962287860965417),(1680,6510207008),(1681,32439150026777),(1682,2080579604),(1683,14905536726140376105006),(1684,184665178854596613),(1685,2271870063785038429046003443376148),(1686,8052371654594636045155102735130628),(1687,74960485212607560323104916),(1688,1139531664621174884),(1689,2147688455),(1690,56629546762275),(1691,572010485097603104),(1692,8187830331),(1693,328785315336847385),(1694,1260143205206608170497214324796108801478541316),(1695,26391030841349),(1696,62126769250321),(1697,463918595072901142),(1698,68726255427661),(1699,59380406231075),(1700,1130522268021661844),(1701,1765480878152220678),(1702,1148557009375502556),(1703,1260140483612286810789112826616193675690033156),(1704,53330676416537),(1705,9408852907919050186912),(1706,26391030816776),(1707,7969930299079226622021),(1708,5111763971296800061024747739488281),(1709,454889953395154949),(1710,12027741060702088527910),(1711,9408852908468738850976),(1712,59380809375812),(1713,26391299301411),(1714,982944340239705695252302151686),(1715,1260132316336918792846868206885571883733925892),(1716,66498742336053757865033852),(1717,2150175607069896720337866078683142),(1718,102816686710957),(1719,1148541614534877382),(1720,103366240133141),(1721,6174711875),(1722,1148554809278390470),(1723,563017031214661709),(1724,563017031214604365),(1725,454892702778163205),(1726,215510050996295),(1727,53328394526728),(1728,55529297059885),(1729,35736879570961),(1730,212947450041573385342862540804),(1731,2535551290036946105958170873692166),(1732,314473646127099945392965550086),(1733,26391030718472),(1734,596745435989643792528123101237),(1735,9076798001593969721415),(1736,1744450649112204177523799582883844),(1737,75565907375628005150113950),(1738,7859258841836089974932),(1739,77078245480487474751996038),(1740,250093812170447533423001124868),(1741,2150158272886626212480041504374800),(1742,386269332112014665571836854288),(1744,990910679572963476),(1745,564565947767651419570452988041),(1747,436865108451442708),(1748,1126035161202991282),(1749,1582191373189980376291267712253958),(1750,463918593730748441),(1751,454910295165706265),(1752,139104396075196),(1753,572017632325853267),(1754,136905708183753),(1755,136904701550793),(1756,508967237810782253),(1757,508967237542551600),(1758,495452590436966473),(1759,136905707823257),(1760,5704687641),(1761,4612194981816908029993),(1762,3578997142212260896793),(1763,9372031486712725946576),(1764,1144046811940167885),(1765,69826371108955),(1766,1139531116745236628),(1767,495452589698629654),(1768,2069055869455262977641776607903760),(1769,2576170576490284032236265043787782),(1770,990910679707459780),(1771,534845713462633788495095996454),(1772,982954919263072627079889969158),(1773,51682885673030),(1774,8412553066102185599013),(1775,1582216129874555527191914881269764),(1776,9076770979996205891736),(1777,508960090515644448),(1778,1148550411634393254),(1779,65289853518002668559966306),(1780,534852968530387144605004767330),(1781,499958389087551538),(1782,572019281996062790),(1783,563003286043729945),(1784,4685981960860659884105),(1785,2576145827663652890332513010057222),(1786,8389533803),(1787,454892702644117542),(1788,563009333827960900),(1789,59380406329380),(1790,12961311729172318836749695477174288388),(1791,14647012061240264695814),(1792,972894631594459229),(1793,29139474292761),(1794,193138595286318047908881178633),(1795,140204444418232),(1796,1148554808472903833),(1797,132042519677083008819631920249563324235782),(1798,53330676359185),(1799,136903627571353),(1800,2150175605558407404426254113701894),(1801,119688268377364150849486914),(1802,563003283292266521),(1803,8389402715),(1804,869295894763479206),(1805,1112507869512106132),(1806,136903627448473),(1807,9408960997608574730390),(1808,14499438100403311394820),(1809,982944339723124794798035222532),(1810,216195324249841672),(1811,382819713698390024),(1812,973046562987099060803037364230),(1813,136904701427878),(1814,8302007727800892956829),(1815,170157966688113974223202846770516189036548),(1816,9187446939739324203160),(1817,1121514519011049624),(1818,2080960),(1819,563003286044188704),(1820,463918595274252313),(1821,1121502422235496605),(1822,1148554808674230453),(1823,1112510068535361684),(1824,20771479616322655426023469252228661254),(1825,3557007385),(1826,8389484589),(1827,106179065685379639235457786229220544921604),(1828,1085498367919104169),(1829,463922444504735782),(1830,53332622319625),(1831,17114816570),(1832,62129654865929),(1833,1085473625216458918),(1834,127008023036070),(1835,119989614136321549866778630),(1836,55529901039652),(1837,3557007379),(1838,193140711459882176623574925321),(1839,55529901039657),(1840,16711876734),(1841,7969822189595405746312),(1842,572010485097562141),(1843,68726724927524),(1844,68726255165485),(1845,508960090515800137),(1846,4460688068078809726915169061851819083729092626),(1847,572010485097168925),(1848,6778429485),(1849,18777556473198315224145453590945931270),(1850,4169419074803962847252),(1851,486444290798026772),(1852,59380406329389),(1853,8389484645),(1854,454892702174224403),(1855,959366238379024541),(1856,563009333223923732),(1857,74960079339197544392753300),(1858,1148557008569901229),(1859,58337644476375782539436084),(1860,69827377766429),(1861,954846687443263509),(1862,900821091886612632),(1863,562997787881611284),(1864,9076883580983415718054),(1865,140204243165403),(1866,328791912003870725),(1867,68916741666351189388239046),(1868,9372031483412445790382),(1869,103915996815404),(1870,828761848849604761),(1871,1148555360443703471),(1872,1085497266058690705),(1873,990910679573217414),(1874,140202833797307),(1876,130307430449349),(1877,9334899280837826297888),(1878,139100771754138),(1879,102816686710932),(1880,1139536614504374429),(1881,16711614590),(1883,486445391383273517),(1884,508963389520125997),(1885,69827377872990),(1886,1605732),(1887,436889300592893960),(1888,119688268377361402070417474),(1889,463926292795432998),(1890,436900845800628241),(1891,436899746289295377),(1892,12148170810),(1893,103366442524730),(1894,15369568341),(1895,3726679198787327729689),(1896,572025879736918108),(1897,454910297112125460),(1898,563003285439946777),(1899,16712130686),(1900,75264044954698759288701064),(1901,454917443333562373),(1902,8389492819),(1903,6936791021106028027926),(1904,436896994557108244),(1905,1139548160450330797),(1906,8449581680390569533588),(1907,463926292661215268),(1908,76473671628931069391839305),(1909,99516339626068),(1910,139104126631980),(1911,1121506819946389657),(1912,56628405936150),(1913,140204243140673),(1914,102816485318677),(1915,119988322805682997972582406),(1916,328785314934104086),(1917,21104029984379203205912739140348280838),(1918,68726255525965),(1919,117110539198621),(1920,6936818041613878403212),(1921,8892199941622528811168),(1922,563017030409355309),(1923,9187564022333042925728),(1924,103366643851412),(1925,13540261456164526620678),(1926,103366240927802),(1927,184665178586136593),(1928,436871705521209361),(1929,69827176415279),(1930,8117526766917590098068),(1931,1139543212648267964),(1932,486444290798067732),(1933,132507124736176),(1934,8302007727800557240468),(1935,116004651442196),(1936,21103786607843360405955800021114101766),(1937,50583239335955),(1938,454910294360268805),(1939,414377900465627161),(1940,486444288650280980),(1941,1139513522008596634),(1942,20771155050723648655206415467477835782),(1943,846779546632364180),(1944,436889300727308305),(1945,139104999809212),(1946,136904701288617),(1947,136903761911961),(1948,563012082606833700),(1950,118780356360881986638880774),(1951,328789163828887577),(1952,4612194980716322562053),(1953,76471494881641461646311452),(1954,68726725288021),(1955,136904298897534),(1956,2550341651),(1957,8117414157133011845148),(1958,136903627645081),(1959,8449581680390435315910),(1960,2150175605558407404426254113677318),(1961,139100905971740),(1962,20771013044145257318815120054573842438),(1963,2535541384400568912230652242624518),(1964,27490341003283),(1965,106115422920873),(1966,454892702174330888),(1967,3800470679781976096791),(1968,563005484933226569),(1969,563005485268770889),(1970,123616244075262640916799494),(1971,1582206226354241226135316910358532),(1972,1139513522411446420),(1973,1139540462862295197),(1974,117108257234972),(1975,1062975420369567944),(1977,3726467505963193909283),(1978,106115020071065),(1979,454914145604223049),(1980,7859159754946901352605),(1981,17614096554156082120614530692296097798),(1982,1139540462862295213),(1983,4685981958111276752918),(1984,119857371897885),(1985,486444288650321940),(1986,572010484829167638),(1987,7121289990348714778777),(1988,572019281996062761),(1989,7859182273494592667801),(1990,869298094323679385),(1991,1582191372283101476581165808877572),(1992,68727060668445),(1993,27490274009110),(1994,13154230372),(1995,9187478466035421749398),(1996,463922444504809545),(1997,60453080175277038141374608),(1998,62128917061649),(1999,139104060186811),(2000,3726625153942532038681),(2001,139103053717532),(2002,139104127590444),(2003,990910679707459718),(2004,564565343267803087557919940633),(2005,941353488532947089),(2006,93546062451159088094922321490890741462446933677228036),(2007,9224480051020600803506),(2008,454889953663721510),(2009,68914527485019968474677273),(2010,140203773485158),(2011,16845856894),(2012,866596112242180292797012377630),(2013,866596112168370796304342958105),(2014,15053110669932885622814),(2016,436884899660742664),(2017,972894627433259077),(2019,136904567349460),(2020,12961311729173225531114406449055318020),(2021,16710811720),(2022,1108004270019068039),(2023,1139543212849471689),(2024,9335178527112722489501),(2025,55529297059881),(2026,72845935074565466910752913),(2027,70730277996751719241498825),(2028,128658230165717),(2030,102258138390553),(2031,140204712886460),(2032,121510330073116),(2033,995357646566006816),(2034,9335119983065339117739),(2035,140204511600726),(2036,1062978170289602773),(2037,4169459609948582846505),(2038,905319193217540233),(2039,17113669727),(2040,140204713124078),(2041,136905708200089),(2042,139104060137645),(2043,42208120937321059761590064915854639254),(2044,119988581136676067179954180),(2045,116556756394081),(2046,1139545958205792390),(2047,2576168110887181895000464695066690),(2048,139104396091436),(2049,86321931657300),(2050,486444288650321956),(2051,125357748953229),(2052,982954919004692093313122091012),(2053,436884901003075613),(2054,14361993223),(2055,1139536614571597997),(2056,14647012061240600272902),(2057,119686534126683053747314694),(2058,46857112471322310882193662088403124243),(2059,1139527815324213374),(2060,436896998315434013),(2061,20770769650275230990100416275394306054),(2062,9335038892430503157908),(2063,35737148063761),(2064,6308945927),(2065,237708063293524588113074257929),(2066,117656267792451),(2067,3579091715055656665105),(2068,436900847076089929),(2069,842274297536028825),(2070,47833453600787),(2071,14462814868921438257198),(2072,53332622581777),(2073,563006585048506409),(2074,3579091713406389223441),(2075,3579091739247999885385),(2076,3579091715055656681489),(2077,51682885648415),(2078,8892303531561723437201),(2079,972888031773270150),(2080,990910679572709459),(2081,7969822186296669536391),(2082,81919790997589),(2083,572019281996005414),(2084,55528894341140),(2085,1139510223473844372),(2086,4685936919365418369062),(2087,454917444138770437),(2088,139103590375597),(2089,454911396825112612),(2090,139102986403898),(2091,995354898055471177),(2092,1572991),(2093,9261296970277437530260),(2094,463926292795433001),(2095,79791760641907464358526992),(2096,20272775686898107076244985668524384262),(2097,18777576767990946488850379194694352902),(2098,1139548157295591468),(2099,1121523315171197096),(2100,16711868569),(2101,10256772556582583205911),(2103,4685981954812607651913),(2104,119988322805685195720671236),(2105,454910295165779973),(2106,436899744678412305),(2107,5704687635),(2108,4169419077551936512045),(2109,99516071190556),(2111,9298280510620221227080),(2112,116558433640501),(2113,1460496911638618596537382763282436),(2114,1139548158436941981),(2115,454916894383251476),(2116,76473782570679064679907506),(2118,382828510462550021),(2119,3579091706258489786385),(2120,9335178527111715979421),(2121,60480052543535),(2122,454899299512557576),(2123,139100570427450),(2124,1085497266528428201),(2125,414377897445457925),(2126,1040449),(2127,118477608307068424572575750),(2128,17115818627134337308061783499775016966),(2129,463922444504834121),(2130,7382818883),(2131,454910297112158237),(2132,508967237810921517),(2133,76776124683524217620529326),(2134,1139548159980765381),(2135,3221561351),(2136,7248584771),(2137,1121523315909394600),(2138,139103321940125),(2139,3800484189480675614761),(2140,16980516964),(2141,1523839),(2142,139100570427519),(2143,139104395681965),(2144,9187379368149975875736),(2145,65288783476248604570755222),(2146,563017030409297997),(2147,83018967064646),(2148,16040419373),(2149,35737349365777),(2150,62126769283089),(2151,92366560567303),(2152,3556933651),(2153,9334894775594569146392),(2154,132507057365116),(2155,869294245496037524),(2156,139103053717600),(2157,86321931657268),(2158,463926290513526825),(2159,1148557007496159389),(2160,14647039075689861029892),(2161,117657744146517),(2162,15301369892),(2163,12483289155),(2164,68916741670850389626757268),(2165,35736879603729),(2166,454903699236519941),(2167,117110136283164),(2168,564567156213797151933853835412),(2169,51683154124822),(2170,959369537316626589),(2171,5369307143),(2172,9187451444438664528022),(2173,60480321019974),(2174,136903627808920),(2175,68916889244808477934780557),(2176,959370087072440477),(2177,123315045777652445849600045),(2178,7859258844035113263252),(2179,8302003224201265586333),(2180,170159296017521804134466056760737304461316),(2181,76473782584190963812049080),(2183,851283138406875164),(2184,120960776315014),(2185,1139548158973935712),(2186,1139540462862295221),(2187,119989023840511191697997830),(2188,631424986975576898876647800864),(2189,2048746222752747775117194059366404),(2190,62129655119919),(2192,103916399665180),(2193,2080833),(2194,17114816577),(2195,20771337580030681127386411199438569476),(2196,123160269340827),(2197,140204511518816),(2198,508960090381090833),(2199,50583642480660),(2200,436896998315237396),(2201,436896998315237401),(2202,1582206232097339944674742583238660),(2204,140203907399782),(2205,7674750867053080813713),(2206,10323037393358142625342420772466886237406976147462),(2207,631424986976058851116046663832),(2208,562997787881611289),(2209,9740205152084529643529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc3448edd11ad 0x216642c8e451396 0x1c1c3a084b509f9 0x12fc2a384fc91af) (w 0x235c3b587692206 0x272e3df87c3106e 0x21a44a789d981f2 0xe5c77f89551292)) (q (w 0x6e42ef8781163a 0xe3c0e281af034e 0xe5c1cc8a0e838b 0x2a6608b83b5011a) (w 0x6bc4648eff1841 0x246c07c8a991607 0x1b840e28861122a 0x253c16281ea838b))) (q (q (w 0x7ae4ae894910d2 0x265c4e389d913c9 0xb1416183991126 0x21624ecc397076a) (w 0xe3c0f583971dfe 0x69c0d785df0f02 0x177c3c089d90372 0x15c477f88c883d7)) (q (w 0x20dc46b87691c82 0xe3c1cc890b0f7e 0x24544878861076a 0x3e46a08b03072e) (w 0x7140f589231236 0x250449285df0f02 0xacc1cc8daa838b 0x24e40f5c3b50586)))) (q (q (q (w 0x216644289bd130e 0x23261e783d109fd 0x272c23f84810a01 0x34cc1cc88c908ff) (w 0x3e41da82c30566 0x12062ef878110b2 0x26f44c382631271 0xbf45c34263910a)) (q (w 0xe5c23f886510b3 0x6e413180f91192 0x177c3c08481034e 0x2a0c1088dfe84c7) (w 0x6e46a08a988423 0xe5c1cc81e91bfa 0xc6406583351806 0x242448d82fd01f2))) (q (q (w 0x98c430890f122a 0x7164a08925038a 0x8b427f84c10f35 0x87c6f289f707fe) (w 0x344420783350812 0xe643d187bb226a 0x27e416182b3001e 0x2fac1da81170226)) (q (w 0x3e444d899f139a 0x3bfc4af426393d2 0x2394484c38f0903 0x25044928263035e) (w 0x391a4dec1c5124e 0xc640658c03072e 0x249413181a70372 0x249c4de894305fa))))) (q (q (q (q (w 0x7144e6899f1136 0x253c47e41a79282 0x23f20e2c9571292 0x98e4f58993138a) (w 0x34cc1c7899b0389 0x255a492c4c70e52 0x6f4670838f1dfe 0x1d746444925924a)) (q (w 0xe3c5cb890b2062 0x245448788611aa2 0x1ca4492894f923a 0x27b2492c1a71282) (w 0xed44cb89c71eae 0x7aa4abcbeb1a66 0x34cc49d898b137e 0x34848528b9683d7))) (q (q (w 0xed413182c303d6 0x22246d541eb9a66 0x6f449d898b137e 0x1adc36881eb0372) (w 0x7ae1cb83990f16 0x7ac3ae88690389 0x716394894f071e 0x262c4df88891071)) (q (w 0xe5c4dc89571276 0x1ca449281c5129e 0x6e480f41c5834e 0x278407c847e83d7) (w 0x261a131c98b1112 0x23f41e783d11406 0x98c0de8d211a66 0x98e1cc839703d6)))) (q (q (q (w 0x247407c81bd1531 0x98c43089151236 0x2454490891c9073 0x98c41c8861121e) (w 0x2c0d38781038a 0x120c78586c8834f 0x98e2639106838b 0x4d2241c1831035)) (q (w 0x247a40dc0e30a52 0x13aa41cce7b1c8a 0xa457348618a4a 0x243410488ee9113) (w 0xe3c56648fd92e6 0x3dd41938ec9121b 0xac821432781ca 0x41e0838130921f))) (q (q (w 0x192a48ac6851709 0x167c0ce491b8e4e 0xf845da80c301ae 0x1d5c3aa814c923b) (w 0xf3c41b8fba923f 0x63c04a8a890f7e 0x348422d87070e7e 0x1dbc3b58def0be2)) (q (w 0x354414d8d330ae2 0x24860de857d18a2 0x1cfc54480f91191 0x171c3b7876b08b6) (w 0x34cc3df88370be2 0x6f42f5818f1a42 0x24967228e129193 0x24ee3c3829b1ba5)))))) (q (q (q (q (q (w 0x253e35f822b149d 0x253c8238c950c81 0x3ec24a7c6bf0456 0x3f466349578582) (w 0x1aca4c5c4fd09f6 0x3752359c44908a6 0x1d5c3bd49938a2a 0x26e63728b809337)) (q (w 0xe6c4ef813f1189 0x14940ec90f0937b 0x20c1328356937f 0x1ae487d49c586e2) (w 0x272e77f88a2938f 0x27361bc80e502fd 0x14024ecc1832045 0x12b438049df8b7e))) (q (q (w 0x27ae404882493c3 0x27b639f86710ecd 0x27de16682b91511 0x233a541c23b0669) (w 0x3fbc2804a9986da 0x1ce2573c0f91b9e 0x381229dc7330a76 0x8ac5048335054a)) (q (w 0x1ec2568e989607 0x128c6e3409f813e 0x2e160208b20966b 0x100c01d8e29101d) (w 0x8ac113818f198e 0x13fc4fa83350446 0x188a610c0f90972 0x1c2c3108c89900a)))) (q (q (q (w 0x1e64407840309fe 0x32c19a82230456 0x3e41068bff0176 0x1e045158e60992b) (w 0x33863a187109457 0x91a677c22b0c81 0x350601f8d21859a 0x1b0636082290c81)) (q (w 0x3eba6cfc0191bf9 0x11548884da58e2a 0x37561c28ae09b57 0x36d221dc43b1339) (w 0xaec8654dfd8e42 0x37d42b88f911512 0x3fa15dc3970732 0x1e6a07fc3350316))) (q (q (w 0x2b6a00ac0150152 0x14bc5614e4186fe 0x1e6401c841c9c8f 0x3cc454487bb091e) (w 0x3a9e2be8c5c9d33 0x3ad615c82cd0f7d 0x2ac276ec38115d5 0xfea785c0b717fe)) (q (w 0x157c5e94f3b88ea 0x9ec32b881897a7 0x2fc6244f579c8a 0x15c410b8203109a) (w 0x1dbc342876b0e7e 0x3ebe2a487109ee3 0x1da423185870c36 0x1d0c17f8afd1cf6))))) (q (q (q (q (w 0x3ec683b91268b0f 0x1c427ddc0bb21a1 0x3ec74c46558caa 0x18543098335054a) (w 0x311432085c10e1a 0x8ac1ff8e4b17de 0x2b9e1ff8ae69c97 0x37fa74cc6770c3d)) (q (w 0x42c7c94dff9cae 0x367e17e8a251b3e 0x408a48ac2091229 0x90c12481830542) (w 0x3efe24b85e69f27 0x31aa7e2ccc70a01 0x38466c4c6b98b6 0x3ec4269865499b3))) (q (q (w 0x28cc17f876b08c6 0xdc44e2817a89a7 0x3f6e33b8e668cab 0x2e9a80fc36f0651) (w 0x16645b850238d0a 0x41b60d285eaa087 0x1844111825b03ed 0xb8e17183c0a0fb)) (q (w 0x3b42845c7290f15 0x37cc15a4ed18b06 0xa6614c8c52a197 0x434607b81a10225) (w 0x331c40782271c41 0x13047c750f18806 0xd487884ff0e1e 0x27bc8688b91022a)))) (q (q (q (w 0xd8c1944f8f81f2 0x3c3e0d68f0ea1e3 0x3d3e25485251e9d 0x31da57bc30f15ed) (w 0x15a43b350fb8cfe 0xd0451851038e82 0x406e1cb901a9463 0x62c04680111f91)) (q (w 0x6f40898119076a 0x3f2618c8301063a 0x13aa108c2111249 0xa42492c4c70a2e) (w 0x20c4e2826502c6 0x1a7417682948523 0x3eec6ff8ec0a20f 0x31961c08c649bff))) (q (q (w 0xf022eac7290ba9 0xd0c1e0510d85e6 0x213c0a28f2aa223 0xf0c17180829e57) (w 0xda43bd42e386ce 0x984759511f8eae 0x41b62bb906ca24f 0x33e289ace571031)) (q (w 0x41c47ab51379cae 0x2d2c00e831ca0e3 0xb2c5e74b4b81ae 0x37cc49d86f0a28b) (w 0x15ec2f78ec5034a 0x1254732906f0b7e 0x1e8c89b8a88a28f 0x3a0633b8e80a26f))))))) (q (q (q (q (q (q (w 0x19dc3b751498aea 0x3b8a8a6c5752297 0xb343794ee386fe 0x1d0c30b514f8932) (w 0x80c2c28a1ca2a3 0x300c06880bf1ee2 0x3dc673d8571144a 0x41c28a9c3990385)) (q (w 0x455618c80d70186 0x2d8c3b481fb09a5 0x41dc83844d38e86 0xd0c1b483c2a0e3) (w 0x134c1058316a2af 0x2ec0799014a2b3 0x1ff43fd879b0fae 0x405643a801f075e))) (q (q (w 0x3ccc226866308a9 0x198c7f28454889b 0xdd45318359114e 0x18a444748a780fe) (w 0x456e6918b1c9fcb 0x223a8aecadb15c1 0x326c57a515f9cae 0x458e0e88b1ca2c3)) (q (w 0x11528b2c3811639 0x165422a51678d56 0x45a6842877b1dc6 0x22428b5cd2315e9) (w 0x164422a516d8d6a 0x29ec3bd8f330d26 0x45be5ce8b9306f6 0x45c6071833d121d)))) (q (q (q (w 0x38c8b9ca2510cd 0x12242ab8925016e 0xac53b85070e52 0xed28bac07d005e) (w 0x744566834b144e 0x67c487872f005a 0xa401580b7025a 0x50c3348056a2ef)) (q (w 0x30a42be887f0b82 0x1f64742889d1492 0x291c808888f15c2 0xee41de885f18ae) (w 0x79472d89ff0686 0x21f400f9177163a 0x263403e807710ea 0x219c17e9175110e))) (q (q (w 0x2dc096819f121e 0x115202bc0290056 0xc621dcc5911dc6 0x15e43382fd00ae) (w 0x168c6178aef08a9 0x1a5c8b347d980ee 0x3aaa3ecc7d91efa 0x2dc096887f833e)) (q (w 0x3a2444e8369144a 0xe943ee80290056 0x30be03e807700fe 0x2c7407081d10259) (w 0x228471a85bf185e 0xa4015886700ae 0x15e8ba8887131a 0x39fc617cbdb10c5))))) (q (q (q (q (w 0x39fe42f84eb0e3a 0xe3c3ee8ec906bd 0x164c0b28c2f08aa 0x79473f85a502de) (w 0x217c19c819f159a 0x38c8b8890f025a 0x1dc014802b00ae 0x3b2202bc07f00fa)) (q (w 0xe0c0b7c329071e 0x30bc18990db159a 0x436c487833d10be 0x1f403b819f03ca) (w 0x221a1afcacd0626 0x15dc2db8bcb0a0e 0x2dc86d8b1d14da 0xac566835f025a))) (q (q (w 0x220c4c6802f0052 0x17aa1afc31300ae 0xbc0158bcb15c6 0x2dc58e857715c7) (w 0x4cc487819f03a2 0xa4015835f0672 0xd7e02b8883131a 0x45ca56bcad710f5)) (q (w 0x3e7444a4c2f86be 0x2b841cb8b8b1626 0x30c10982030732 0x247456b4e7f81ae) (w 0x21f400f888f1cfe 0x2b5e441802f0052 0x39fe44a8beb10c5 0x30bc56b8d4d1fa2)))) (q (q (q (w 0x7445668e350ea2 0x15dc2ba8b1d113a 0x15c441898d0aca 0x2b5e0cf835f10ce) (w 0x2c7c31d8deb1ea1 0x30e4315884910c6 0x2f14208888f112a 0x115c216887b07c2)) (q (w 0x12e462585b907b6 0x7444438acd1c6a 0x16dc2468b1d0a0e 0x17ac2f880d701aa) (w 0x67c56b8ca515c6 0x21d443e801f0056 0xbf44c6802f0052 0x15c441835f10ce))) (q (q (w 0x9ac149845480af 0x33cc8078eb10d4e 0x3c2c102888f15c2 0x4b2135c07f10be) (w 0xd7c433805718aa 0x44a02bc0290056 0x2f02149c0f70352 0x1dea1afc9f501f2)) (q (w 0x7a45c54ad78e32 0x3bac4338af30022 0x130419a82a109d6 0x178c27e84b70e1e) (w 0x44c58e89bb0116 0x3b84692835f022a 0x1fc03e807701f2 0xd94134435f8aca)))))) (q (q (q (q (q (w 0xe6c437899506c2 0x1f7422987130e2e 0x1dc03f8ae3874a 0x29a45714bc180fa) (w 0x2b8e39488a10912 0x1fc03e807714ee 0x30be017802b0a0e 0xe0456b8ae31f99)) (q (w 0x15d44378b1d113a 0x30bc441813f0aee 0x263403f807d00ee 0xbc01585070aca) (w 0x2b8e3c68b9295af 0x13ac25b84fd0b7e 0x1f403b85751376 0x2272617c56500fe))) (q (q (w 0x15944c68c2f165a 0x33ce03e85d7110e 0x37ae55283a515c5 0x3e403b81e319e6) (w 0x2634443835f016e 0x2bd456b807d0bae 0xdf45704cf380ae 0x175c617889c9d57)) (q (w 0x3e41af80b700fa 0x15c57a8ad7110e 0x3ab44334c2f931a 0x1f458e814b018e) (w 0x115434b80649dc7 0x5fc3be8f9d88f6 0x37ac6178ee306ea 0x1f403b85d719e6)))) (q (q (q (w 0x221c1af80b70aca 0x263402b8af515ae 0x219c678889c985f 0x44cc0678575163a) (w 0x30bc56c8cf19106 0x221c1af80b70aca 0x263402b8af515ae 0x22742df8b9c985f)) (q (w 0x2ea4441857513ea 0x13ac6784cf38aca 0x2dc6798c2f0e2a 0x159456b888706be) (w 0xd7e02b8af5131a 0x212419b822b10bd 0x2b5e38b8727064a 0x22745a183351916))) (q (q (w 0x21bc1bc80f916e2 0x2f2c0678867027e 0x16fc5c99133163a 0x2b5c3c64c2f93ea) (w 0xde45a183351917 0x33c433813f10de 0x21ea678cb93163a 0x1214447842d07c2)) (q (w 0x165422a868f0d26 0x33c444e8a7b0b52 0xf6c1bc8b93185e 0x21bc43385b70b7e) (w 0x33c4fa8c4b163a 0xa4899813f1796 0xd7c4c68077005e 0x121602b8af501f2))))) (q (q (q (q (w 0x17c450084992279 0x218c44a88490bd6 0x1b5c0d88ee10172 0x223c32886970d1e) (w 0x437c8b78455163a 0x373453d8b710b46 0xb443a887d003e 0x2b62349c781005e)) (q (w 0x13aa5bfc14b16fe 0x435c5704c2f982a 0xca457e8ec899e3 0xd7c4c68693113a) (w 0x12144dd805715ea 0x1a4e03b807f00fa 0x2a9444e8c291639 0x33ce1b1837b06f2))) (q (q (w 0x18e422a86510925 0xcd44d3855d0b4a 0x12fc1ad8b1d09d6 0x6c425b870f0e0e) (w 0x179c27e87dd1d92 0x277c1d683ab14ce 0x1a4c45085bf074a 0x263443a801f19e6)) (q (w 0x15c57a80f906be 0x1fc03e84851376 0x18e48b6455d80ee 0x1c1c349c9a70d6e) (w 0xcd42df89df09fa 0x13aa6f5c0f905fa 0x227470a8b1d0b26 0x1e327e8cdcd0992)))) (q (q (q (w 0x26ec3938fd10bae 0x1dc03f807d090a 0x219c6f58b9309e6 0x263402b8af50aba) (w 0x32c6bd4fd190de 0x4054555888f1af7 0xffc2e085b910f6 0xbc0148a0309fa)) (q (w 0xbf419a822d0542 0x3c3cd4a0381f2 0x6ec3fe8113022e 0x21f400f87ff075e) (w 0x6a42f547fd90ea 0x280c26087fd031e 0x2c7486f889d15fa 0x3f44424822d1616))) (q (q (w 0xcd41508deb1726 0x21bc2ae886705fa 0x2bd407c835f131a 0x1f424289bb00ae) (w 0x3f7a2aec07700fe 0x232444e85a706ea 0xe3c1cb8b1d0fba 0x1fc03e80771616)) (q (w 0x229c7714a039726 0x3b24464889d1b9a 0x1dc1c783970fba 0x280c433807f00fa) (w 0x17ac2f885b9011e 0x6f45338113022e 0x3e424289bb0aba 0x263403f807d00ee)))))))) (q (q (q (q (q (q (q (w 0x12161af805715ea 0x29a4244855702f1 0x1ca460a850a8abb 0x67c03e8cf30aba) (w 0x6c458e81bd10de 0xac28385b70bd6 0x15c57a835f005e 0x12dc79348c9931a)) (q (w 0xac53b850b1106 0xd9c3ee4a03805e 0x1ca4450855d074a 0x2c7446488671406) (w 0x67c0de81b110de 0x221c28385b70bd6 0x1dc017802b090a 0x2bd44c6807f00fa))) (q (q (w 0x45ca242c35f00ae 0x3bac58e48c9816e 0x280e05b8ee11796 0x29dc6f08f1f1105) (w 0x299e05b802f0056 0x22845348bc10911 0x221c2838a670e52 0xbc01588c91406)) (q (w 0x15c57a898d00fa 0x42ec4504a0386be 0x1152533c7590ebe 0x1f744dd87611a92) (w 0x1dc2df83a513ea 0x221c533807f00fa 0x1c6401587130a16 0x1dac44e4a69805e)))) (q (q (q (w 0x1cec5348b9d1557 0x2bd41af8a03090a 0x2c7202bc98d00ae 0x115461483ef220a) (w 0x1d743ad889d154a 0xcd21afc7190ea2 0x191c38788490c72 0x16fc4ef86b709fa)) (q (w 0x299c1af88a1134e 0x3e401687130e76 0x1c1c349833486bf 0x16fc4ef84fd0e1e) (w 0x246c44843ef81f2 0x1a4e017802d090b 0x280e5b0801d0c3d 0x420a533c1bb211d))) (q (q (w 0x7c6928483001e 0x33cc6124a6990ea 0x2f060de886710de 0x3c008811315e6) (w 0x45c0658bc09a93 0x29a45c58d49022a 0x8ac116885f14ce 0xfbc5c9840f0d26)) (q (w 0xcd415084c1131a 0x2aaa534c70f01f2 0x178c4378b1d21be 0x2aae5c981bd0362) (w 0x45c007879d008d 0x1ee43d48aab0226 0xa8443a887d003e 0xbc016891a9783))))) (q (q (q (q (w 0x187c23189ce9bd7 0xf6c1f9888f16aa 0x21f400f8dcf09de 0x8b42b2870b096e) (w 0x23c2f88deb1092 0x6ec0898117001e 0x29a42e084f51782 0x1c3c38384c1066a)) (q (w 0xfbc5c9840f01f2 0x2aec29e44f5931a 0x1cbc02b84f30a82 0x2aee71f878c94d3) (w 0x19a43b28b051139 0x159455d83db0c3e 0x1c440dd808f0be2 0x21f4150832d14aa))) (q (q (w 0xed255dc60d081e 0x2e2c3fe909f011a 0xc241828d11054a 0x2aec19a8a4f060e) (w 0x223c581885f1a92 0x21d443e801f14d2 0x16dc1af83ef1726 0x14f427a84fd0b82)) (q (w 0x1cbc02b84f30a82 0x1a4c4c68af501f2 0x263457a83ef1726 0x2aac3a187fe86bf) (w 0x7c5a183350542 0x6ec2e080f910fa 0x21bc86f889d0bc6 0x6c458e8b93037a)))) (q (q (q (w 0xa841158cc68d27 0x45a3fec0f9066a 0x13d427e835f0d26 0x15041f7853d01f2) (w 0x2bd4397805709e6 0x3bac8b9435f931a 0xd7c05b8ee1163a 0x1cbc279853d099e)) (q (w 0xd7e57a8057131a 0xa840de82610ffd 0x6a443e81bb003e 0x1bdc17c43ef9116) (w 0x1dc19b8a7b22d2 0x11e227ac38100fe 0x13d4075834f05ca 0x1e341e283c317a6))) (q (q (w 0x2e4c5ce87292116 0xe0403b8353074a 0x2bcc686914289eb 0x1efc3f08c41022a) (w 0x21f400f87b90f52 0xefc1578b248d27 0x4008800d10c6 0x217c0238ac1066e)) (q (w 0x1e723f0c02d0052 0x1ea443a87e1006a 0x7c03a87f10f72 0xcdc42f47e190fa) (w 0x2dc0668f690f3a 0x4dc65587e1022a 0x1f7434988671d5a 0xfbc44e838109ea)))))) (q (q (q (q (q (w 0x21d420785131106 0x1cbc03f807d00ee 0x67c1af888700ae 0x6c458e81bd10de) (w 0x2bd40dd81a90542 0x203209bc87d131a 0x11e47bc832517a6 0xa40158ac1066e)) (q (w 0x131c03b802f005a 0x15721f7c4cf1dd6 0x2244395850f1236 0x33cc1f7885f0456) (w 0xbc016802b1dd6 0x6f4437819f00fa 0x133c4c681b1163a 0x224227ac887098e))) (q (q (w 0x2ec5c5822d1caa 0xbc01681150196 0x219c44381a90376 0xa8402b854309ea) (w 0xcd409b872f06be 0x289205dc98d15ea 0x13d443380bb0222 0x1cbc19a81370a86)) (q (w 0x2ee57a835f00ae 0x94209bcacb1121 0x13d6016802905e6 0x2bd405d810b1449) (w 0xa40168a968d27 0x1c2c3098d1a8fc3 0x1eec40984010c7e 0x8ac123829b0f86)))) (q (q (q (w 0x4dc43a887d003e 0x220c67b87e110be 0x15c016840f0a26 0x6a40dd835f110e) (w 0x42c4c681bd10de 0x219c57a80bb021e 0x11d461540bb8d26 0x4de07285a5139a)) (q (w 0x5e40328c230299 0x39403e8077139a 0x282442447f1826e 0x1b5c33b88450d92) (w 0x15743b38075074a 0x3b2428787430742 0x21f400f802b0e2e 0x194403e802f005a))) (q (q (w 0x19434a888f14a6 0x39444384c700ee 0x15762d3889d0aca 0x138c2ae8eff02e9) (w 0x6ec03e84550fe2 0xfbc42f80e50352 0x4dc1af888719e6 0x6c458e80570a86)) (q (w 0x2bd44c681bd10de 0xca209bc72f033e 0x5e42af8175901a 0x39409b859307df) (w 0x33cc05d8543098e 0x21bc58e869310ce 0xac0cf81bd0362 0x15c4c6872f005e))))) (q (q (q (q (w 0x2ee1af888715ea 0xbc01580e507dd 0x441c5704137898e 0x125c24a8c6b112a) (w 0x1046948117083e 0xf6c1fc8c2510be 0x1cbc43a887d1856 0x2c7443d8af5131a)) (q (w 0x3a321f7c07700c6 0x217c19b8513005a 0x4dc1f780b7174a 0x15c289887b0176) (w 0x33cc224835f110e 0x91209bc98d15ea 0x10465a8b210532 0x3b243e4829e8533))) (q (q (w 0xa6400c8a5301ba 0x107c20d80f3092e 0x1045d281171afe 0x30ac1ed8c2510be) (w 0x4dc0f1814f01ca 0x1dc43e801f19e6 0x2bd44c6872f00fa 0x144c43d84cf0176)) (q (w 0xc4c1af888700ae 0x393c394913e826f 0xbc1cd838f1726 0xd7c4438137159a) (w 0x1f74878886e826f 0x143c61489210e2e 0x16442ab8b1d113a 0xac09b859309ca)))) (q (q (q (w 0x1fc03e8077005e 0x15c2638af5131a 0x5d209bc35f110e 0x159427285eb0b6e) (w 0x131c017802b02eb 0x33cc1af888700ae 0x193444a43ef931a 0x143c2db84891bc6)) (q (w 0xbc016802b0e56 0x106e263898d00fa 0xe8c1d090a115a1 0x309438d8ec910be) (w 0x15a458e80e514a6 0x125c7ef889d1bde 0x12242f585ef08b2 0x7c015850f0b6e))) (q (q (w 0x1f4017887510fa 0x106c42484c7131a 0xcdc5d2885e8837 0x1c5c1948323016e) (w 0x263467983ef0836 0x144c43d80bb15ea 0x4dc1af888700ae 0xfbe1cd88a08653)) (q (w 0x3bfc5d0441b8e52 0x22746f78b1d01ca 0x143c2db84891fbe 0x1f4017802b0836) (w 0x22722aec4c7131a 0x3bfc1b78b1d1242 0x1f403b838f0fba 0x5d42ae464d80fe))))))) (q (q (q (q (q (q (w 0x2634017802b0c9a 0x15c26380bb15ea 0x2b3409b835f110e 0x1f403b832903ce) (w 0x21246f888a0826f 0x16dc287872b0e52 0x5d6017802b1bc6 0x2b8440c869d22bd)) (q (w 0x30cc39f8579112a 0x440c3b4876f02ea 0x21d443e801f0cd2 0x2afc42f41e79f76) (w 0x225457088191dee 0x5d4619873f0af2 0x7c88187690ede 0xb4014887510fa))) (q (q (w 0x37fc7f243299f76 0x21d443e801f0eca 0x1936394850e8abb 0x17ac62885b71726) (w 0x1574349c02f0056 0x227418b81e70652 0x219c74a84c7131a 0x15c289887b026e)) (q (w 0x2ec57a835f110e 0x1df43898ff683cf 0x1f4017802b160a 0x143c4ca87dc8abb) (w 0x2c740a585b71a46 0x15942c885a70bd6 0x1dc017802b0aba 0x2bd44c6807f00fa)))) (q (q (q (w 0x15761af8887098e 0xfe4109895b16e9 0x1a644318455111e 0x2254350868f0d3e) (w 0x79c2ae866902ea 0x21ec26380bb131a 0xd7c44380570a26 0x2b320bac13710ce)) (q (w 0xe041ba81e79922 0xdf41b881e68abb 0xca43b2821115c2 0x2c742ae889d0d26) (w 0x5d418c8317018e 0x21ec09b88671d2a 0x21f400f84c70a26 0x2bd402b898d10ea))) (q (q (w 0x4de05d835f110e 0x21bc6798dc110cd 0xcdc53a4175827e 0x2dc42268f9e83cf) (w 0x4fc4378757061e 0x2bd409b888302ea 0x2e745b84211931a 0x1e2438e90888653)) (q (w 0x2e743948a290a1e 0x221c017802b1726 0x17ac2db83a5089b 0x15941d283288abb) (w 0xd7c1088aa50aba 0x5d409f886f0176 0x263457a81371106 0xa464284d88423))))) (q (q (q (q (w 0x287c270455d805e 0x143c38b842f07b6 0xa4015855d096e 0x16dc2ba8175005e) (w 0x15d471b85f1091a 0xd7c4438211113a 0x1cbc02b85430176 0x263457a81371106)) (q (w 0x2ec64d88668177 0x2ee57a81371106 0x178c84683ab1961 0x21f43f084db10be) (w 0x287c09f886f10ea 0x1c3c17d8af502ea 0x2ec17e8867060e 0x3bfc58e4137931a))) (q (q (w 0x22722aec0c50423 0x1f2c06e8c27203e 0x7c05b855d0f3e 0x1c2417d8af510ea) (w 0xbf44338309060e 0x263405d83050fba 0x1fc03e81371376 0xcbc08940dd80ee)) (q (w 0x15740d882108abb 0x263409b89bb01ba 0x1f7417e886715ea 0x1dc03f80bb060a) (w 0x144c4dd40dd80fa 0xdc009887b09ba 0x1fc03e8077022a 0x31410889ba826f)))) (q (q (q (w 0x299c5c58137019a 0x37478983ad065e 0x221c57a8057131a 0xc1c387870906be) (w 0x1f7417e88670612 0x1dc03f80bb060a 0x36a42a140dd80fa 0x1ca417d80570e5e)) (q (w 0x2e4c3ae835f110e 0x2ec18287dd01ba 0x4de03e807700fe 0x2272108c2fb0e3d) (w 0x844281844d00de 0x4dc289888302ea 0x1c2457a8057131a 0x1d741af88870e52))) (q (q (w 0xc143ee80dd1726 0x1f403b807f0176 0x38c19c832a8177 0x263467980bb01bb) (w 0x4ac19381e4826f 0x1f403b80290056 0x169422a417581c6 0xdac3ee42118b26)) (q (w 0x1dc5ed838f15c2 0x3242193c07f00fa 0x6dc1afcb1d06da 0x5d419e885f064e) (w 0x4dc4c68acd0176 0x38c4868f0c82eb 0x4de0ba81370176 0x5d60168029144d)))))) (q (q (q (q (q (w 0x40b419a83ff0461 0x1fac06c80070152 0x6fc3dd87a30f8e 0xe5c0ba83b5179e) (w 0x8e418c83170032 0x133c084887d003e 0xe6417e852d10f6 0x2ec28b8887159a)) (q (w 0x263409b886700ae 0x217c725848482eb 0x21d443e801f02ea 0x21ec4c6802f005a) (w 0x15c28b88870a5a 0x44220bac0bb1c6a 0xdb643a887d003e 0x3e444488c391129))) (q (q (w 0x7c4268a1d1c96 0x2e4c017887510fa 0xdb43b5873f1d12 0x15c472d857d0ede) (w 0xbf418b83190032 0x217c1a18e1889bb 0xdb457084dd03f6 0x15f42b88e5b0ede)) (q (w 0x14b443d898d005a 0x15c05d8517110e 0xc6418b801902ea 0xdb609b886705fa) (w 0x191c44a86b71b75 0x16fc5c987271872 0x2a419a84fd0476 0x7ec44887c5015a)))) (q (q (q (w 0x21cc1a1885f1c96 0x641b68b1d03a2 0x7c18c8317016e 0xb4014887510fa) (w 0x4244c6807d005e 0x221c296887b099e 0xbf402b80bb0a2e 0x2a60ba813710ce)) (q (w 0x5e4030814708a9 0x1376108836d82fe 0x1f74531901d1f39 0x22840bc83a5123e) (w 0x74486f85a719b2 0x1fc03e807701c2 0x2dd480783f88a07 0x150e3ec84490b22))) (q (q (w 0x1d443bd8f330771 0x150c55283a51726 0xd0c12943b986fe 0xee44318a4710be) (w 0x14b40168029029e 0x22740ba80570176 0xbf418c80b70152 0x140a09bc13710ce)) (q (w 0x227409b8b1d0702 0x2a605d81750152 0x4de8488b6f08a9 0x16e43d0881d20c1) (w 0x21d443e801f0b7e 0x1e74158824282eb 0x17ac81a80fd0382 0x414c2cf817516a2))))) (q (q (q (q (w 0x30c09b888f00ce 0x1f74579901d01ae 0x247c42f8b89040a 0xac09584790686) (w 0xa443a887d003e 0x263403f807d00ee 0xec43b188830212 0x2c741c080bb03a2)) (q (w 0x9aa0bac8630152 0x2f2c579856504a6 0xa40ba80b70246 0xe0444180bb005a) (w 0x5d60548057163a 0x4dc45087572175 0x4de1c08eb11d0a 0xee601680291571))) (q (q (w 0x11e6121808d0489 0x223c1dc8c5710bd 0x5d458e80bb026e 0x436c19c812a826f) (w 0x744014802b10ce 0x2b843538f6e82eb 0x9ac102888f0b52 0xe04054885f1e16)) (q (w 0x2dc57980570a42 0x4ac12980bb02ea 0x74401680290056 0x2b94448426b8176) (w 0x90c6dd822b0d6e 0x2c5c43182050582 0xbc0168edd112a 0x223c091838103a2)))) (q (q (q (w 0x9ac1a1885f19b6 0x21f400f8175131a 0x21ec054888310ea 0x221c05d80570a42) (w 0x2c7405d8175026e 0x99c0b483568247 0x115448687dd15de 0x1f403b85950b52)) (q (w 0x3df209bc38900fe 0x1f7480e84550d2e 0x4dc0bf8061121a 0x1fc03e80770712) (w 0xe641cb8e0a826f 0x4dc4319077062e 0x7c19e886705fa 0x2a4441887510fa))) (q (q (w 0xac095898d159a 0x5ba09bc0bb0052 0x4ac09b834b070e 0x2b3405d80290056) (w 0x5941ab41378e5e 0xe2434b82671efa 0x1df4143817c82cb 0x59422a8595028e)) (q (w 0x1dc1c787dd210a 0x38d43a8807f00fa 0x5961c48137159a 0xbf483b8e0b062d) (w 0xe643ee8f6910ce 0x594431838f072e 0x21f400f8137024e 0x1fc03e807710ea))))))))) (q (q (q (q (q (q (q (q (w 0x2a444180bb00ae 0x48c4c68acd163a 0x2ec62a90da8247 0x143a091cb1d0246) (w 0x15d46314137991e 0x5964c680a91106 0x2a240b4c3b320e9 0x1dbc39f84611c22)) (q (w 0xe640b2806f0cae 0x21f400f8acd072e 0x48c44e857510ea 0x5f64c680a91106) (w 0x20641dc8ef710bd 0x41c439f846115c2 0x318c32b876f062e 0x21f400f8b4b00de))) (q (q (w 0x15d465282fd10ea 0x5d44c68123113a 0x220c05d8b1d02fa 0x189c44741238152) (w 0x1c5c0cf813682fb 0xdec19c83250256 0x2dc06a84b710ce 0x312c4438ac909b2)) (q (w 0xa40158165113a 0x48c2bb80bb005e 0x4de0548883131a 0x1ca426c8bf314d9) (w 0x2b3471a8c4b110e 0x15dc017802b026e 0x2a4441898d0246 0x12e43268886826f)))) (q (q (q (w 0x596017802b096e 0x9ae3948c150a1d 0x14e2143c02f0056 0x217c1938287085e) (w 0x136c05b812b067a 0x17c42db848d02ca 0x30b40db886714da 0xac5668e3503ca)) (q (w 0x1f403b802f0052 0x53c05d80570e5e 0x220c4c681230aee 0x15e09b83db0152) (w 0x15c6798f8d0175 0x32845e54137931a 0xce405488830aee 0x263402b8cf30176))) (q (q (w 0x11dc2d640bb8246 0x2e4c1948a7b0ba2 0xbc015850f074a 0xa1c05d8886850f) (w 0x1c747648c29113a 0x53c67981370e2e 0x15c054898d0246 0x15c550886680af)) (q (w 0x15e05488830246 0xca4054c99b2175 0x450426d889d0aca 0xf0a05dc4b90192) (w 0x215c02b81df0672 0x5cc32440bb8176 0x319c1f08891111e 0x10c2091c02f005a))))) (q (q (q (q (w 0x48c43d842f0bfa 0x15942c78c4b07b6 0x2bd402b802f0052 0xc4c05d8b1d02ea) (w 0x217c61180048247 0x10bc250806515d2 0x133c03b802f0052 0x438c43d805703b2)) (q (w 0x5d462583db09e6 0x438c0bf8313163a 0x2ec58e81d909e6 0x2b8209bc0570246) (w 0x1afc66241739846 0xa1e43a887d0d76 0x293c19686370e21 0x1b74328882a864f))) (q (q (w 0x22442018649101e 0x1e0439e8287064e 0xbc016887510fa 0xa1e44a80f900fe) (w 0x5f6334867702f9 0x5f437586b70f21 0x1814303848d084e 0x12e42bf82871726)) (q (w 0x16dc43d813b112a 0x42ea09dc9f50a8e 0x4da0beca95165a 0x181429f840f0276) (w 0x16dc091817d113a 0x2bd407c89f509fe 0x2ec58e81d902ea 0x133c18980570e5e)))) (q (q (q (w 0x2d1205dc4b909e6 0x215c014802b12e2 0x318c2548d568247 0x2c7415d8583112a) (w 0x21f400f85330246 0x215c017802910ea 0x406c42f4123827e 0xf841ee868b140a)) (q (w 0x318c32b876f0e7e 0xaec52d85831d92 0x21d443e801f00e6 0x48c43d813f10ae) (w 0x11bc258413780ae 0x15c0918ecc8277 0x4174242417d959a 0xbc016817d111e))) (q (q (w 0xcf442f812310f6 0xac02b81d30256 0x4dc58e89710052 0x2ec566813f10ae) (w 0x2ec566839b1726 0x2f2c05b816e826f 0x2b345ce877b0aca 0xe6c09b889d0176)) (q (w 0x324205dc0bb159a 0x286c42f413786de 0xf841ee868b2036 0x1cfc05b8c4b0ede) (w 0x296c74785831d92 0x21f400f80730576 0x48c43d865710ea 0x4fc42b8137113a)))))) (q (q (q (q (q (w 0x2ec1af80570176 0x22740398b1c8247 0xd8c1bd8379154a 0x2ee05d812310de) (w 0x221c5c985cd0899 0x1cc44e837b074a 0x4ca091c0570176 0xac28e81df0672)) (q (w 0x3a4878416f8052 0x1f7476484cf029e 0x1f403b807f0246 0x15c05d888702de) (w 0x1046c58b908247 0xf0c157833710be 0x221c0b78af5078a 0x2c741bc81d90176))) (q (q (w 0x2b920b7c12300ae 0x1c20bec02f005a 0x21244a7889516d6 0xf0c19b885f02fa) (w 0x1adc0b7887b0a32 0x2ec44385b70f0e 0x162458e837903b2 0x15c2ef887d10ea)) (q (w 0x5bc43d40718246 0x227403885070a32 0xbc01587dd216a 0x221c03f807d00ee) (w 0x48c02b8b1d0176 0x357a038c86f074a 0x15940bd8b070276 0x136c0a6871d0e32)))) (q (q (q (w 0x594514850f0a32 0x17343948ea50a0e 0xbc01580711726 0x2ec443807d00ee) (w 0x2c741bc805703b2 0x9aa038c86f0246 0xbc0158b930b9a 0x42ea09dc379110e)) (q (w 0x1c405b813b1e12 0x21bc0918b1d06f2 0xfba038c0570176 0x215c28e85070b9a) (w 0x2ec4438071027e 0x1c602b802f0056 0x1444263841b1f99 0x1fc03e80711376))) (q (q (w 0x265205dc05700ee 0x21bc1d287dd06c6 0x1ca454688a10176 0x131c2888fcd0a0e) (w 0x15c017802b04c6 0x1fc03e80711376 0xbb437f40bb80ee 0x33ec44a84a50d46)) (q (w 0x193c22a82691092 0x26541ad86670ec2 0x1fc017802d06ae 0x3bac57c89cc8247) (w 0x52c22a859b03b2 0x26ec38c85610ebe 0x4ee03b807f00fa 0x45c38780410ff9))))) (q (q (q (q (w 0x3e427e85011e1e 0x15c0cf81df15ea 0x1c7c35a872c82cb 0x4ec77f814b0992) (w 0x1e1c1b186b70246 0xe9439e87dd1d92 0x26ec02b872f1142 0x1dc03f807d00e2)) (q (w 0x3dc57a41238176 0x8ac0ef8165149e 0xaac42f88491486 0x1e4456087270d6e) (w 0x111454682690f1a 0x3b243ae8af71342 0x1dc01680290fba 0x2ec443807f00fa))) (q (q (w 0x218209dcb1d00ae 0x2b9c089887b016e 0x67c0ef8af501f2 0x1fc03e80711376) (w 0x15c05d888700ee 0x2bd46d6885e8297 0xf0c0b2c339066e 0x52e05d88870296)) (q (w 0x5be0ef83391035 0x22545bb8fe9111d 0x1b5c3938de51d26 0x19a4017802d1122) (w 0x1c44dd87430ed2 0x15c03b807f00fa 0x5ec2b2814a82f7 0x4ec18287430ed6)))) (q (q (q (w 0x3e427e84b70246 0x1c44dd816f15ea 0x15c03b807f00fa 0x4ee05d88870052) (w 0x401c74986d707e9 0x52c2778ad71122 0x76477589cd0a4a 0xb409d8e2d0b36)) (q (w 0xcd425b8123005e 0x2bd407c84fd0e1e 0x1f403889bb02de 0xa402b807700fe) (w 0x217a09dc0bb110e 0x11fc44a8f0f1ca6 0x218c58e83a30c2e 0xd8c1bb8379154a))) (q (q (w 0x1c1c19a82a10276 0x48c3c084fd0e1e 0x177c0168875003e 0x26ec0b78af501f2) (w 0x1dc03f807d00e2 0x2ec443802900ae 0x12d42c289988247 0xe8c72285710ed6)) (q (w 0x218c58e83a50e86 0xd8c1bb8379154a 0x2f2209dc87510fa 0x8ac0a5885f0e3a) (w 0x2e4c3b5817b0aca 0xc141d28743066a 0x221c07c81230276 0x26ec0b78af50176))))))) (q (q (q (q (q (q (w 0x1dc03f807d00e2 0x52e02b85df0052 0x1040aac155022d 0x394c43d885f1722) (w 0x1a1444a888f1e9e 0x3e4017802d0cfe 0x1c44dd816f15ea 0x15c03b807f00fa)) (q (w 0x5ee05d88870052 0x1c3470282a50c79 0x45469281650456 0x35b461180b71f1e) (w 0x3e443a887d003e 0x1c44dd816f15ea 0x15c03b807f00fa 0x2b0442f80bb110e))) (q (q (w 0x5ec5708029005a 0x52c3ee876b0ed2 0x2c7403e807700fe 0xebc400883a82cb) (w 0xcd40c782a1096a 0x594384873d0aa2 0x2bd407c85df0296 0x1f403889bb02de)) (q (w 0xa402b807700fe 0x21bc09180bb110e 0x52c77f87dc8297 0x1fc03e80711376) (w 0x1d6c645416580ee 0xe940a683351726 0x5e40b28353060a 0x52c2cd81d91dd6)))) (q (q (q (w 0x177c09185b70276 0x21bc0b78af501f2 0x1fc03e80711376 0x221c014805700ee) (w 0x42ec5ce41238176 0x1664821899b0277 0x21bc091889d06f6 0x1f403889bb00ae)) (q (w 0x3b7a091c07700fe 0x229c0a5cb1d035e 0x26ea0a6c36f0eae 0x1dc03f807d14a6) (w 0x3e41c78ec90296 0x1c409180bb110e 0x7ac1cd847e8297 0xdac1cc8863072e))) (q (q (w 0x3b240a6889d0296 0x7c07c838f0fba 0x26ec02b85df10ea 0x1dc03f807d00e2) (w 0x2ee09180bb110e 0x5ca0a5c07d16fd 0xac096819f17b6 0x45c442f81230052)) (q (w 0x215c07180570a52 0x1f403889bb0176 0x48c648807700fe 0x4b40ef890c80e3) (w 0x215c18c8529016e 0x15c014802b1a46 0x2ee038886705fa 0x48e014802b165d))))) (q (q (q (q (w 0x5e40a6c37d00c9 0x3c746a98bd311ba 0x21bc5c981d90c0a 0x166c03b838f074a) (w 0x15c55280bb163a 0x19a44ea888e82cb 0x1da42c386d70e4e 0x2b9c3a18b631122)) (q (w 0x21bc5c990df113a 0x21ec443838f074a 0x14a4292851115ea 0xbc016887510fa) (w 0x1c443380570bbe 0x2ee05d8b1d099e 0x219c05d8c5502c9 0x232205dcaa500e2))) (q (q (w 0x3a145c9416580e2 0x223c57083a5113a 0x217c62b8b8909a6 0x2d2c42b812b0686) (w 0x21f400f802b1b82 0x1c4433802910ea 0x76405d8883154a 0x2c720b2c16500ae)) (q (w 0x21bc0b2816f9542 0x219c05d88831922 0x14a456a40bb80e2 0x35406389bb10ae) (w 0x1f403b80290056 0x48a0b2c0b700fe 0x1c7453f417b8a52 0x115403282671b26)))) (q (q (q (w 0x1dc2788ba908ea 0x5e40a3817f00fa 0x2c741b381d90b36 0x342a0bec0b702ca) (w 0x45c241841f0126 0x26fc30c821b0082 0x99c6c9885307b6 0x21f413684dd0ebe)) (q (w 0x5e40a385df00fa 0x21ec1b381d90b36 0x1e543f282a10a4a 0x221c07c833503d2) (w 0x7c05d817d0a22 0x3eec18b801910ea 0x59458e817b15ea 0xbf418c80b710de))) (q (q (w 0x5f6038886700ae 0x9a4429905b1b25 0x29142258475111e 0x51c0be886300ca) (w 0x1dc2cd817902fe 0x76405b807f00fa 0xc640b28b1d06ce 0x15c038886705fa)) (q (w 0x2062032c0bb10de 0x227432b8df514a2 0x21d443e8895162e 0x2b841fb862b1106) (w 0x315c5238ef7111e 0x31d4095834310be 0x220c6e0907710ae 0x2c740ec836700ca)))))) (q (q (q (q (q (w 0xc6418b80b702ca 0xa443a801f0056 0x1c443382fd00ae 0x44ba032c86f0176) (w 0x38409141478ada 0xb941a741238a52 0x11520b2c3c50786 0x13ac2cb83570cca)) (q (w 0x26541ad878b0e3a 0x22720becb790eba 0x1e2c7b88a8706e6 0x1c7438a888f06c2) (w 0x165c27884eb07ea 0xd2c11c875d08aa 0x2de439783b1121e 0x215c294814b02fa))) (q (q (w 0x1f455089bb018e 0xe6c5c9807700fe 0x2dc43e801f10ea 0xbf40328b1d0632) (w 0x15c05d807110ce 0x1b3c1478e7e82ff 0xe6c5c986650cc2 0x4b40cf83b5055e)) (q (w 0x1f455089bb0a52 0xac05b805700fe 0xc6406388570052 0x1c44338b1d05fa) (w 0x5fc225806300ca 0x16641c641eb80ee 0x1c541b084eb04ce 0x5fc0f5878b0e2e)))) (q (q (q (w 0x1d74294814b02fa 0x31c5c989bb10ae 0xc641cd8aa1016e 0x1fc03e8077163a) (w 0x1c443382fd00ae 0x52e03283b10176 0x93443d8e3910bd 0x29fc57a834d0a4a)) (q (w 0x5f601680290246 0x21043d182cf0d91 0x317c1998d2d0c82 0x370463a887b07fe) (w 0xe64157817d1106 0x21f400f83b5072e 0xec402b872f10ea 0x2dc0a5814f00ca))) (q (q (w 0xbf418c83170032 0x10720bec07110ce 0x6141cb89d90386 0x31d443d90a307fe) (w 0x177c43e801f1b82 0x52c0a7806500ae 0x219c17e8319016e 0xe5c6cf417f80e2)) (q (w 0x48c57a83990372 0xc5c0be817f1376 0x1dc43a887d003e 0xbf402b807f00fa) (w 0x52c032807110ce 0x1c54394888702fb 0x20cc46b417f8f02 0x8b431c8799064e))))) (q (q (q (q (w 0x3eec1cc833509fe 0x13340918af501f2 0xc5c0be8019096e 0x7c85a889d0632) (w 0xbf402b85df10ea 0x19405d807110ce 0x1e0432884530296 0xbc01686d71092)) (q (w 0x147442b412389e6 0x173444185071b82 0x5fc091888719ba 0xb401586d71092) (w 0x1c44338057005e 0x48e03283ef0ca2 0x93407c8a8310bd 0x2bd41a682af1fce))) (q (q (w 0xa40cf81d3076a 0xc5c1d8872f005a 0xe6c5c9875d05fa 0x219c03280570296) (w 0xdb20bec0bb00e2 0x5ec4dd417f86e2 0x22740d3907110ae 0x1dc43a887d003e)) (q (w 0x218c523807f00fa 0x5f40bf90b505fa 0xe6c05b80191726 0x48c2c78319062e) (w 0xbf405d80650296 0x7e02b807110ce 0x387a02bc6d10d69 0x7c44c802f0056)))) (q (q (q (w 0x217c1a28a9c80cb 0x21bc02b88491c72 0x220c57a887b027e 0xa429385350a62) (w 0x221c00f8899005a 0x22643c08e6100ca 0xd241294057803e 0x13d4566833f10ae)) (q (w 0x226401680290472 0x225c4dd4071803e 0x2bd471c813f110e 0x38cc71c88868177) (w 0x7c44c802f15ea 0x148c2eb8ef28247 0x7c44c872100fa 0x1dc73080bb159a))) (q (q (w 0x1e04224807f00fa 0x30e4424885f00ae 0xbc00f889900e2 0x4fc57a40bb959a) (w 0x5ee44185370297 0x21ec6da84a30b66 0x22643908acd0176 0x2d6444e40bb803e)) (q (w 0x223c8999033163a 0xbb41f8888710c6 0x220c381842f0a3e 0x36d425185b315ea) (w 0x21243908029166e 0xbc00f88991872 0x2b820bec07110be 0x219c1048379050a)))))))) (q (w 0x2f1c45b8b85163a 0x225c4418fe502ff 0x1e0457a8e39110e 0x7c44c8c391092) (w 0x21ec038885f005e 0x15c4c680bb02fa 0x226439080bb14b2 0x57803e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66498742336049359281397801),(4,1338767792904755858476653420265476),(5,2064508),(10,119988322720104708374110214),(15,1106041),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(36,4381532844222661455497714086346886),(40,92369178460297),(41,109961364504713),(42,109962438246537),(43,1148550411969994887),(45,663568504858214719061443706896),(50,140202833797255),(51,58830650449961),(54,46733808017427),(55,68727664812117),(56,140203907162247),(57,68725181472797),(58,14942214005766452543494),(65,869290396399935622),(79,9372031483411975774345),(81,1076457628526428294),(82,132507124990097),(84,139102986403967),(93,1148550409889513607),(110,959372836119945369),(120,382823562593116179),(122,66498742336049359281422377),(127,10256777042040805589010),(129,10604445847),(130,8154023897059201384501),(131,7969957311328122208392),(142,109961968525449),(145,7858997596767576989737),(155,139100905971777),(156,1067479014090604588),(157,16980598970),(159,5704785945),(163,68725584338964),(165,10201243713),(166,7527140880715965661325),(170,3431225015844542259208),(178,74960522106095158322004120),(179,8892235966570518880409),(180,436899745752293393),(181,869292046204256390),(183,10469679157),(184,414377898519330841),(185,102816485113900),(186,869281050014048308),(189,1121515618455593025),(191,2687561057042695685781481666622370601184337945),(195,17114710111),(200,9224218816401005355167),(206,454914145604149284),(211,9408974479260331081753),(224,1582186419313723367543556622385158),(225,237708969987889299084955287558),(226,311994743918519630106273644550),(237,869290396399902854),(243,1139516821147656361),(249,68725651382317),(264,1053963823135039623),(272,549493036313624595),(279,62129319985199),(280,10847144907794660253730),(282,11678318759),(283,15436439719),(286,1844859075298320367636),(293,65288230010875998232543282),(303,61026049794084),(304,69827377766485),(312,17114734694),(317,68725181620269),(328,4787126568143371773737453927768198),(329,53328394526740),(332,212947752272915700109789044752),(335,1783468337351753734),(340,1008921229187940496),(341,131957436235947),(342,9372054006909886062790),(346,508967237810774061),(362,152464114477134587713085217838070407348240),(366,1085464828586475654),(368,1085464828318040198),(369,8892199941072772898950),(376,7121289990348245041297),(379,1085473624947933318),(390,4612194980717128228937),(392,75566940577960761782386868),(404,1139531664957284478),(415,1148483880039546905),(426,549500184615862322),(427,103366643761306),(430,9076870067973228142628),(453,3557138473),(456,1148554808607285400),(462,2576128490155799620174094574682118),(463,118779396986073866154590212),(485,67),(490,1613958),(491,199),(492,1728646),(500,11953868503918762827780),(501,11953940561512800755716),(502,11953940565911115702281),(503,17046757441),(508,125358017413317),(509,125358554316997),(512,179226167279687),(513,179227241021511),(514,179227241136199),(516,14362935495),(517,15436677319),(518,15436792007),(541,140202833682552),(545,14942340130748496445506),(547,1679494),(551,1794182),(552,1925254),(554,128657491853447),(556,53332622811168),(558,8861379633112344753553750623601065462717336403974),(559,46734747738132),(562,102816485187668),(563,136903627710648),(572,22542538801169),(574,959377232891158662),(576,9298118379386583351354),(577,2080579592),(579,16711876807),(580,1144037465621479582),(581,138005420974249),(585,18445188629502782599727253331441336326),(589,12396644407632368042000),(590,12396716465226405969936),(591,2271867584580155762065474714730502),(601,7),(610,14647120165776485146642),(616,869295895300382880),(623,445906946349367316),(627,1121522214719889577),(634,132504104542343),(643,999917878962077846),(646,131399223476272),(669,9187487471585543520408),(678,454910294360227845),(684,29319919527919614859747397),(685,1121514519011066008),(696,8389353501),(719,16783471070798656966043445651969196036),(727,77077913200373681049804934),(730,140203706343622),(738,172883715394664809134922252139825038114846),(739,12913288357382577635358),(740,13503584176538450182190),(746,9408965495707892056198),(747,1008928926708973726),(748,11678310503),(749,1144037465621446814),(750,1144036915530088606),(767,12064494896574430781444),(779,68727664943149),(789,132506520682669),(810,544751954856225219438200324230),(811,8389353557),(817,1067482316921069746),(837,2271899778577775274351287710793772),(840,8412471985915394564120),(854,1135039063399366828),(856,130857387614409),(857,1135037413527871660),(862,508966138701799465),(864,508963387439702057),(867,13503521126143666995246),(868,13503584177088541573166),(869,9187491964736656031880),(877,1080995317913796782),(878,1144046262788374702),(879,1144045712696983726),(923,139100368830522),(935,123315082738712731500363834),(967,414379000178581529),(968,17114710238),(970,14351864145614343290884),(971,14352044320389790793794),(972,14499438098204019703812),(973,14647012050793696116740),(974,193138594917351635189179219972),(975,14794586003383372529668),(976,14794766178158820032578),(977,14610172612439680614406),(978,69827377856604),(979,65289410679062857581273236),(982,3252489),(983,237708971094869580593655521284),(984,2048716508564178817836828718137350),(985,3219725),(987,9187564039926101622977),(988,14351918195407746891782),(989,14462598659850004201478),(990,14757800630218742456338),(991,14794640053176776130566),(992,118781610915157872095215674),(993,15089787958356128956422),(994,1703885825068828578298268649308164),(995,3219733),(996,3252501),(998,3350805),(1000,3252503),(1002,3350807),(1003,3219739),(1007,486444291267928132),(1009,2028404384168011847711556643110916),(1011,7121289984300931063961),(1012,3350821),(1013,3252519),(1014,3350823),(1015,3219755),(1020,3350833),(1022,215423330120072092147719020560),(1023,311984466314842790047477006342),(1025,79),(1026,269896318663066720822047588356),(1027,3219781),(1028,3252549),(1029,3318085),(1032,3252551),(1034,563000536660877337),(1035,277332120255001184419984195630),(1036,14610298737421724516418),(1039,15053020595190753755202),(1044,3219805),(1045,14499618272979467206722),(1046,1139532766214004890),(1048,67793143081153682580200889057141964828),(1052,125355869315179),(1054,122105640140007374858846224),(1057,1867876),(1059,9335178522162772082732),(1060,1884262),(1061,1753174),(1063,95668115996806),(1064,120960574455942),(1065,990909029164671124),(1068,434183),(1069,14832083003),(1077,68725181423645),(1080,68726255485005),(1083,1130522268021588116),(1087,9334899280842121289822),(1089,1736788),(1092,12349415559),(1093,68725986992187),(1103,628911625031406149845175746576),(1112,5719941592802364574673127533150226),(1114,486444291267928137),(1115,3726625148993387438105),(1129,136904701427880),(1136,69521130536906402029600793),(1140,6913015815),(1145,995414278663643334),(1147,1026913077574344741),(1150,8412580083309285474341),(1152,139100771688560),(1156,9298118379386583351361),(1158,1572923),(1159,972878684850651271),(1160,59380406312996),(1161,47830903496724),(1162,68726255099945),(1163,563017030879158357),(1164,136903762026592),(1166,250093207523070283724399869958),(1168,563003284097572889),(1170,990910129816936596),(1172,6936791021106028027912),(1176,1474612),(1178,563005485335552041),(1181,21103725730898245409430911948840632326),(1182,391842306787090457),(1184,14227611673),(1189,1148555360443678815),(1192,131398552535078),(1195,508962286250303526),(1200,53199119357137852752724021),(1202,9076793500193768792262),(1204,8892199939423304261792),(1205,46732801359901),(1212,139104126632036),(1214,1638472),(1215,58337570675921678262050950),(1216,8855464068462991482920),(1218,1139548158973976733),(1220,6571802793738510381642197017845764),(1221,30831076779917153740898320),(1222,1835104),(1224,1416263395516071695166875080784786096824303620),(1225,1121517267924459716),(1226,135802304028826),(1229,139102986404027),(1230,2031736),(1233,68725584339012),(1234,47832111562777),(1235,572024230268117079),(1238,1148554809278374072),(1244,4169464120147293052964),(1245,954858789118541908),(1246,139652205051969),(1248,77078245480411604422746182),(1249,46733204037657),(1250,58337570657900681810362502),(1251,62129588461638),(1252,72845935074565467380719792),(1253,7859155248046590361624),(1255,262469585527588075253608267780),(1256,8523364146487770816665),(1263,572010484829044758),(1264,1085498365570318481),(1269,2761029),(1270,68726658211932),(1271,184663529318678545),(1274,51682885672985),(1275,18777495598732707710884511605890203654),(1279,436899197472735261),(1280,508960089374457885),(1281,486445391383642117),(1283,68725651447828),(1284,60480052568105),(1285,1121502422235496621),(1286,1582186420220897410657437207363590),(1287,2271823009066154195719340926566406),(1288,15089733908562725355524),(1289,8389492795),(1290,56628070391816),(1291,1139548160517480629),(1292,1139548160517644384),(1294,2150158270771006118228631549427716),(1295,103366241173525),(1296,16980517093),(1297,572019281996062758),(1298,434196),(1301,9408979025202968830165),(1302,869298094323663017),(1303,959366238378991769),(1304,1121531561441140889),(1305,3959857172),(1306,55528894382121),(1307,17114800312),(1308,16175112236),(1309,108311895253074),(1310,136905708019893),(1311,136905708019881),(1312,1013416030708703366),(1314,55528894382125),(1315,29140413947945),(1316,563003286043754525),(1317,18278974272894011857553619267084222470),(1318,959370086871015577),(1320,68727060734029),(1322,193140408490553001469529890820),(1323,1085473624411070617),(1324,136905708019865),(1326,9076798002144061595846),(1327,5071211534515746555492944578134168),(1328,139104999669869),(1330,35737349365785),(1331,436900842579345425),(1333,1139545959749345461),(1334,436900846606229533),(1335,116010826244244),(1336,1139516820946329748),(1337,9335011874132884627609),(1338,139100771778741),(1339,9076770979996407218326),(1340,16711999672),(1342,1139527816330846334),(1344,16711999704),(1346,4685981958111478079561),(1348,2150158270771006118235229424582662),(1349,136903627808952),(1351,136903694753973),(1352,1139516820946264233),(1353,1085498366040219817),(1356,7084401007450525270044),(1357,833265447134036008),(1359,1085498367919268009),(1360,5704687645),(1361,129757741752521),(1362,1523770),(1363,136902688047257),(1364,106115422945461),(1366,833258850064269364),(1367,414379000178581533),(1368,1376296),(1369,16980418604),(1370,9335115471767989559444),(1371,129757741686985),(1374,797230050293841964),(1376,7121258459103539544200),(1377,136903694753945),(1378,1966192),(1379,9334921797192333541524),(1380,436895897662758932),(1381,127008023060646),(1382,1572928),(1383,563017030879059997),(1385,47834460618772),(1388,990912329042010260),(1389,1139548160852983981),(1390,1139516820946329778),(1391,1876102),(1392,1409068),(1393,137455464071294),(1397,139104396026044),(1398,118760745795718),(1400,56631627382820),(1401,3557064724),(1402,1245208),(1405,68725986992148),(1406,8389361723),(1407,69827377799213),(1408,8523368657784919367830),(1409,2089338276640546337849174147645449),(1410,140204713017564),(1412,1139511872942653613),(1413,436896996167753753),(1414,1085473625619144864),(1415,1139543210835943593),(1416,1085498366040080493),(1417,1139543211641249949),(1418,17114800344),(1420,8892159402078050238600),(1421,75263491412734719762284680),(1422,1277980),(1423,255045572327589054522597621764),(1424,56627600588808),(1425,88521223381088),(1426,737829794609565677363315097612),(1427,65289853292827638014066824),(1428,58337459905374246998802568),(1429,136902687924377),(1430,139102986395805),(1432,1139528917520195737),(1433,139650862153787),(1434,76775681939150650954326217),(1435,136902688120985),(1436,1126002723327942810),(1437,119688268305301607734149186),(1438,8523395679382683590806),(1439,193138595101796555179694358532),(1440,572019282331623504),(1441,8389361715),(1443,1076461477756739720),(1444,8412399873894994190360),(1445,5704687621),(1446,454910296507981849),(1447,40136872591377),(1448,51682885672982),(1449,72845197015620544632070284),(1450,61030076817476),(1451,8191345281055881388189),(1453,8523849836),(1454,508966138030718993),(1455,508966138030858257),(1456,59380540940324),(1457,3959857188),(1458,508960090381066257),(1459,905324691983769753),(1460,905329639786094745),(1462,990912329042010308),(1464,1139548159443738805),(1465,1148557009039663285),(1466,1139531116543770772),(1467,68727664943205),(1469,454910297178931221),(1470,106114214731921),(1472,56628070391844),(1473,8389492835),(1474,463910896545333273),(1475,409607),(1476,32439150157865),(1477,1697253593662491852804),(1478,67627213692964),(1479,563009333827960868),(1480,328785314464317460),(1481,2080894),(1482,128655344099495),(1483,2535541384400568912230651906883590),(1484,216197523877076997),(1485,1085497266528592041),(1486,16980598910),(1487,382851052867067929),(1489,1148554809278111897),(1490,328785314934104084),(1491,68726725320772),(1493,3578997135614385790996),(1494,454914145604149268),(1495,454911396825079828),(1496,16711868617),(1497,62126769381408),(1498,454910296172298260),(1499,508963389520060452),(1500,136905708085401),(1501,3726679198787327729684),(1502,3726679198787327926301),(1503,486444290798067748),(1505,486445391383535689),(1506,508960090381426720),(1507,3579051196402905620505),(1509,50583374045204),(1510,16846364856),(1511,53330676416541),(1512,2292179709278148300181285718179856),(1513,14966800539),(1514,66498779337617295385608200),(1515,7859159753297432559773),(1516,7859159753297432559769),(1517,35737148137504),(1518,9999654962),(1519,1121531561441042585),(1520,136905708183705),(1521,1121531561441239193),(1522,60480052568134),(1523,495452590638293065),(1524,508960088569258013),(1525,62126769414176),(1526,869292046472691846),(1527,463924643527991334),(1528,136904298913976),(1530,50583239565332),(1531,414377898519330836),(1532,14362566807),(1533,9335174003719268614292),(1534,508960089106317320),(1535,55528894308372),(1536,454889953663721480),(1537,434212),(1538,67626139820052),(1539,136904298799288),(1540,563003285440184340),(1541,102264782463000),(1542,999917878962077875),(1543,68726725247027),(1544,382835107532316680),(1545,869295895300251796),(1546,116011094679700),(1547,436889300727111688),(1548,15369666760),(1549,1112510068736827588),(1550,3557081110),(1551,136903694753961),(1552,215427259165951390382534369286),(1553,102816485318804),(1554,869298094323605652),(1556,68725986779165),(1558,53332018634781),(1559,8117540287062321045652),(1560,12483289211),(1562,1139548160853246157),(1563,51682885648409),(1565,9261373532570816012486),(1566,47830433693704),(1567,102265856204840),(1569,66497856833785376866992273),(1570,53332421566534),(1571,508966136890007597),(1572,68725651185684),(1573,50583374045252),(1574,508963389520060457),(1575,972891882211819529),(1576,8523849820),(1577,3763523139640452431888),(1578,1220661),(1579,6778429481),(1580,508966138030923824),(1581,24741763375112),(1582,68727060791341),(1583,47834460635158),(1584,67626139820100),(1585,68725651447876),(1586,9334921792793481552025),(1587,463918596079820825),(1588,140203907596463),(1590,869291496716894365),(1591,1085473624679514269),(1592,1013416031648415901),(1593,1148550411634475184),(1595,508966136889843753),(1596,139654889177147),(1597,47834259308583),(1598,486445391383207977),(1599,96768365756455),(1600,117660227125313),(1601,130300517498972),(1603,614076597093131538623662129304),(1604,18112780208601085385666925855263211524),(1606,572010484829167641),(1608,1523777),(1609,999920077515260000),(1610,16783268224415770290643333055552626694),(1611,2292174757820739162940200003551238),(1612,4169419070954866581540),(1614,16711950551),(1615,138550948364353),(1616,103366442524693),(1617,138001327235220),(1618,50583239565331),(1619,16711868600),(1620,98967589707817),(1621,46730989215763),(1622,184668477859241989),(1623,3800295016303744548899),(1624,1582191371074175674986433171587076),(1625,1071983719337238694),(1626,328789163828871193),(1627,436871705521192977),(1628,2576128492272046993798200480104454),(1629,1139543211641413805),(1630,1135044007644069974),(1631,454910296507842580),(1632,56631627399206),(1633,56631627399209),(1635,3763460089245669244944),(1636,7121294495048188510236),(1637,4169401056556357263389),(1638,137455463710854),(1639,172882219932017626141809767078320173989894),(1640,131399223705648),(1641,123314344747336099095494722),(1642,1080995317913796785),(1643,4169419070954866581545),(1645,2048763556028991764277431701413894),(1647,436895898602283033),(1648,563003834994483250),(1649,959369537115234457),(1650,202684525636100104),(1651,18611139252880031170941630281695674372),(1652,2271892346101135253292025345753104),(1653,29140078370836),(1654,1677885447),(1655,60480052314153),(1656,869294245227429932),(1658,572019282264498224),(1659,53332421550100),(1660,62129588445220),(1662,119687825596956837415600194),(1663,564565947730730927420475768984),(1664,75264081839173659937538200),(1665,973055026759360682935169073188),(1666,9777152703221035737092),(1667,8187830322),(1668,3726634162791054057501),(1671,572010485097603098),(1672,1769950940862922756),(1673,508960090515742797),(1674,427859558866821140),(1675,138546988474418),(1676,5704802324),(1678,38387305919409498479984711),(1679,508962287860965417),(1680,508929300431511560),(1681,32439150026777),(1682,2080579604),(1683,14905536726140376105006),(1684,184665178854596613),(1685,2271870063785038429046003443376148),(1687,74960485212607560323104916),(1688,1139531664621174884),(1689,2147688455),(1690,56629546762275),(1691,572010485097603104),(1692,8187830331),(1693,328785315336847385),(1694,1260143205206608170497214324796108801478541316),(1695,26391030841349),(1696,508946892819054609),(1697,463918595072901142),(1698,68726255427661),(1699,59380406231075),(1701,1765480878152220678),(1702,1148557009375502556),(1703,1260140483612286810789112826616193675690033156),(1704,53330676416537),(1706,26391030816776),(1708,5111763971296800061024747739488281),(1709,454889953395154949),(1710,12027741060702088527910),(1712,59380809375812),(1713,26391299301411),(1714,982944340239705695252302151686),(1715,1260132316336918792846868206885571883733925892),(1716,66498742336053757865033852),(1717,2150175607069896720337866078683142),(1719,1148541614534877382),(1720,103366240133141),(1721,6174711875),(1722,1148554809278390470),(1723,563017031214661709),(1724,563017031214604365),(1725,454892702778204165),(1726,215510050996295),(1727,53328394526728),(1728,55529297059885),(1729,35736879570961),(1730,212947450041573385342862540804),(1731,2535551290036946105958170873692166),(1732,314473646127099945392965550086),(1734,596745435989643792528123101237),(1735,9076798001593969721415),(1736,1744450649112204177523799582883844),(1738,7859258841836089974932),(1739,77078245480487474751996038),(1740,250093812170447533423001124868),(1741,2150158272886626212480041504374800),(1742,386269332112014665571836854288),(1744,990910679572963476),(1745,564565947767651419570452988041),(1746,9224425999028509573298),(1747,436865108451442708),(1749,8634067138275356352716),(1751,454910295165706265),(1752,139104396075196),(1753,572017632325853267),(1755,136904701550793),(1756,508967237810782253),(1758,495452590436966473),(1759,136905707823257),(1760,5704687641),(1761,4612194981816908029993),(1762,3578997142212260896793),(1763,9372031486712725946576),(1764,1144046811940167885),(1765,69826371108955),(1766,1139531116745236628),(1768,2069055869455262977641776607903760),(1769,2576170576490284032236265043787782),(1770,139100905971756),(1771,534845713462633788495095996454),(1772,982954919263072627079889969158),(1773,51682885673030),(1774,8412553066102185599013),(1775,1582216129874555527191914881269764),(1776,9076770979996205891736),(1777,508960090515644448),(1779,65289853518002668559966306),(1780,534852968530387144605004767330),(1782,572019281996062790),(1783,563003286043729945),(1784,4685981960860659884105),(1785,2576145827663652890332513010057222),(1786,8389533803),(1787,454892702644117542),(1788,563009333827960900),(1789,59380406329380),(1790,140204444393673),(1792,972894631594459229),(1793,29139474292761),(1794,193138595286318047908881178633),(1795,140204444418232),(1796,1148554808472903833),(1797,132042519677083008819631920249563324235782),(1798,53330676359185),(1799,136903627571353),(1800,2150175605558407404426254113701894),(1801,119688268377364150849486914),(1802,563003283292266521),(1803,8389402715),(1805,1112507869512106132),(1806,136903627448473),(1808,14499438100403311394820),(1809,982944339723124794798035222532),(1810,216195324249841672),(1811,382819713698390024),(1812,973046562987099060803037364230),(1813,136904701427878),(1815,170157966688113974223202846770516189036548),(1816,9187446939739324203160),(1818,2080960),(1820,463918595274252313),(1821,1121502422235496605),(1822,1148554808674230453),(1824,1139548160853024941),(1825,3557007385),(1826,8389484589),(1827,136903493427353),(1828,1085498367919104169),(1829,255044967753998781119707029510),(1830,53332622319625),(1831,17114816570),(1832,62129654865929),(1835,119989614136321549866778630),(1836,55529901039652),(1837,3557007379),(1838,193140711459882176623574925321),(1839,55529901039657),(1840,16711876734),(1841,7969822189595405746312),(1842,572010485097562141),(1843,68726724927524),(1844,68726255165485),(1845,508960090515800137),(1846,4460688068078809726915169061851819083729092626),(1847,572010485097168925),(1848,6778429485),(1849,18777556473198315224145453590945931270),(1850,4169419074803962847252),(1851,486444290798026772),(1852,59380406329389),(1853,8389484645),(1854,454892702174224403),(1856,4612194980716792684564),(1857,74960079339197544392753300),(1858,1148557008569901229),(1859,58337644476375782539436084),(1860,69827377766429),(1861,954846687443263509),(1864,9076883580983415718054),(1867,68916741666351189388239046),(1868,563012082607079492),(1869,103915996815404),(1870,828761848849604761),(1871,1148555360443703471),(1872,1085497266058690705),(1873,990910679573217414),(1875,563012082338209821),(1876,130307430449349),(1877,106115556941868),(1879,102816686710932),(1881,16711614590),(1882,121198982731834944844447750),(1883,486445391383273517),(1884,508963389520125997),(1885,69827377872990),(1886,1605732),(1887,436889300592893960),(1888,119688268377361402070417474),(1889,463926292795432998),(1890,436900845800628241),(1891,436899746289295377),(1892,12148170810),(1893,103366442524730),(1895,3726679198787327729689),(1896,4686036006804833083421),(1897,454910297112125460),(1898,563003285439946777),(1899,16712130686),(1900,75264044954698759288701064),(1901,454917443333562373),(1904,436896994557108244),(1906,8449581680390569533588),(1907,463926292661215268),(1908,76473671628931069391839305),(1909,99516339626068),(1910,139104126631980),(1911,1121506819946389657),(1912,56628405936150),(1914,102816485318677),(1915,119988322805682997972582406),(1916,328785314934104086),(1917,21104029984379203205912739140348280838),(1918,68726255525965),(1920,6936818041613878403212),(1921,8892199941622528811168),(1922,563017030409355309),(1923,9187564022333042925728),(1926,103366240927802),(1928,436871705521209361),(1929,69827176415279),(1930,8117526766917590098068),(1931,1139543212648267964),(1932,486444290798067732),(1933,132507124736176),(1936,21103786607843360405955800021114101766),(1937,50583239335955),(1938,454910294360268805),(1939,414377900465627161),(1940,486444288650280980),(1941,76471457974645264393306246),(1942,20771155050723648655206415467477835782),(1943,846779546632364180),(1944,436889300727308305),(1945,139104999809212),(1946,136904701288617),(1947,136903761911961),(1948,563012082606833700),(1949,125358554259597),(1950,118780356360881986638880774),(1951,328789163828887577),(1952,4612194980716322562053),(1953,76471494881641461646311452),(1954,68726725288021),(1955,136904298897534),(1956,2550341651),(1957,8117414157133011845148),(1958,136903627645081),(1960,2150175605558407404426254113677318),(1961,139100905971740),(1962,20771013044145257318815120054573842438),(1963,14610384303065865404461),(1964,27490341003283),(1965,106115422920873),(1966,454892702174330888),(1967,3800470679781976096791),(1968,563005484933226569),(1969,563005485268770889),(1970,123616244075262640916799494),(1971,1582206226354241226135316910358532),(1972,1139513522411446420),(1973,1139540462862295197),(1974,117108257234972),(1977,3726467505963193909283),(1978,106115020071065),(1979,454914145604223049),(1981,17614096554156082120614530692296097798),(1982,1139540462862295213),(1983,4685981958111276752918),(1984,119857371897885),(1985,486444288650321940),(1986,572010484829167638),(1987,7121289990348714778777),(1988,572019281996062761),(1989,7859182273494592667801),(1992,68727060668445),(1993,237708063367347596503801888792),(1994,13154230372),(1995,9187478466035421749398),(1996,463922444504809545),(1997,60453080175277038141374608),(1999,139104060186811),(2000,3726625153942532038681),(2001,139103053717532),(2002,139104127590444),(2003,990910679707459718),(2004,564565343267803087557919940633),(2005,941353488532947089),(2006,93546062451159088094922321490890741462446933677228036),(2007,549493036850831410),(2008,20771337580030681127386421645872775172),(2009,68914527485019968474677273),(2010,140203773485158),(2011,16845856894),(2012,866596112242180292797012377630),(2013,3556974611),(2014,15053110669932885622814),(2015,436900847076057105),(2016,436884899660742664),(2017,972894627433259077),(2018,252568180981036273154440478736),(2019,136904567349460),(2020,240183944110109239443512786950),(2021,16710811720),(2023,1139543212849471689),(2025,55529297059881),(2026,72845935074565466910752913),(2027,70730277996751719241498825),(2028,128658230165717),(2029,563012082606710820),(2030,102258138390553),(2032,121510330073116),(2033,995357646566006816),(2034,15838797924),(2037,4169459609948582846505),(2038,905319193217540233),(2039,17113669727),(2040,140204713124078),(2041,136905708200089),(2042,139104060137645),(2044,119988581136676067179954180),(2045,116556756394081),(2046,1139545958205792390),(2047,2576168110887181895000464695066690),(2048,139104396091436),(2049,86321931657300),(2050,486444288650321956),(2051,125357748953229),(2052,982954919004692093313122091012),(2053,436884901003075613),(2054,14361993223),(2056,14647012061240600272902),(2057,119686534126683053747314694),(2059,1139527815324213374),(2060,436896998315434013),(2064,6308945927),(2065,68726255288365),(2066,117656267792451),(2067,3579091715055656665105),(2068,436900847076089929),(2069,842274297536028825),(2071,14462814868921438257198),(2072,53332622581777),(2073,563006585048506409),(2075,3579091739247999885385),(2076,3579091715055656681489),(2077,51682885648415),(2078,8892303531561723437201),(2079,972888031773270150),(2080,990910679572709459),(2081,9335178524913229635765),(2082,81919790997589),(2083,572019281996005414),(2084,55528894341140),(2085,1139510223473844372),(2086,4685936919365418369062),(2087,454917444138770437),(2088,139103590375597),(2090,139102986403898),(2091,995354898055471177),(2092,1572991),(2094,463926292795433001),(2095,79791760641907464358526992),(2097,18777576767990946488850379194694352902),(2098,1139548157295591468),(2099,1121523315171197096),(2100,16711868569),(2101,10256772556582583205911),(2102,436900846605951005),(2103,4685981954812607651913),(2105,454910295165779973),(2106,436899744678412305),(2107,5704687635),(2108,4169419077551936512045),(2109,99516071190556),(2110,30527553886274807520329763),(2111,9298280510620221227080),(2112,116558433640501),(2115,454916894383251476),(2117,140204511707351),(2121,60480052543535),(2122,454899299512557576),(2123,139100570427450),(2124,1085497266528428201),(2125,414377897445457925),(2126,1040449),(2129,463922444504834121),(2130,7382818883),(2131,454910297112158237),(2132,508967237810921517),(2133,76776124683524217620529326),(2134,1139548159980765381),(2135,3221561351),(2136,7248584771),(2137,1121523315909394600),(2139,3800484189480675614761),(2140,16980516964),(2141,1523839),(2142,139100570427519),(2143,139104395681965),(2144,9187379368149975875736),(2145,65288783476248604570755222),(2146,563017030409297997),(2147,83018967064646),(2148,16040419373),(2149,172882219790023423524014902707826425200646),(2150,62126769283089),(2151,92366560567303),(2152,17044376592404),(2153,9334894775594569146392),(2154,132507057365116),(2156,139103053717600),(2158,463926290513526825),(2160,14647039075689861029892),(2162,15301369892),(2163,12483289155),(2164,68916741670850389626757268),(2165,35736879603729),(2166,454903699236519941),(2167,117110136283164),(2169,51683154124822),(2170,959369537316626589),(2171,5369307143),(2172,9187451444438664528022),(2173,563012081197359145),(2174,136903627808920),(2175,68916889244808477934780557),(2176,959370087072440477),(2177,68726725288027),(2181,76473782584190963812049080),(2182,1085473625686343849),(2183,851283138406875164),(2184,869298093988061337),(2185,1139548158973935712),(2186,1139540462862295221),(2187,119989023840511191697997830),(2188,631424986975576898876647800864),(2189,2048746222752747775117194059366404),(2190,62129655119919),(2191,139102986444987),(2192,103916399665180),(2193,2080833),(2194,17114816577),(2195,1121497470674411605),(2196,123160269340827),(2197,140204511518816),(2198,508960090381090833),(2199,50583642480660),(2200,436896998315237396),(2201,436896998315237401),(2202,17614319690372888063741562890643193862),(2203,1260129592748613435352230889170429229203062790),(2204,140203907399782),(2205,7674750867053080813713),(2208,562997787881611289),(2210,508960088569225245),(2211,2576145823432301850227918602739718),(2212,4612194980717128228884),(2213,68727060865116),(2214,563012082607071317),(2215,508966138030661649),(2216,68727060521005),(2217,237708970688924122330341507078),(2218,309510702373001221809254014982),(2219,9334921798840795529369),(2220,2535511673839626036084656258228230),(2221,85765866823705),(2222,1139548160852983852),(2224,83568588398642),(2225,106113677860892),(2226,139101174472732),(2229,83566843568157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd20becdc9111d 0x112c6e341858896 0x215a0dcc0570c66 0x3b0c0bf88871f2e) (w 0x7c44c802f0056 0x5f427a885f0456 0x6e4252898d0912 0x21ec437844900fa)) (q (w 0x22841cd8633030a 0x38ac448417d80ae 0x2264017802d02fa 0xb4715417d803e) (w 0x5fe00f8899005e 0x13d442f81231091 0x391c450839b10de 0x22841cd886f1132))) (q (q (w 0x5fc0c2887b003e 0x1dc02b817d1376 0x2b3202bc07f00fa 0x1c627a807107de) (w 0x12245428f97110d 0xa401586cb131a 0x7c44c807d005e 0x3e247f241239142)) (q (w 0xbc01686491092 0x1fc22586dd1142 0x411a0bec057112a 0xbc01585070b6e) (w 0x38e444388a10456 0x22641a38734830b 0x2a0444841b9803e 0x226403288871c72)))) (q (q (q (w 0x1c643c541eb803e 0x1b6c71c88870a16 0xbc0158a811092 0x1c8402b844b00fe) (w 0x86e00f889902fa 0x2b82131c75d2115 0x19fc43382679416 0x1cec2ba87671386)) (q (w 0x3fc4845889d0e36 0x234c36d8263154a 0x35d428a898d1106 0x2254225807f005e) (w 0x22640be823900ae 0x224210dc21b003e 0x86c4438e3920ce 0x103c11c801f1132))) (q (q (w 0x36bc51e88668437 0x5f400f88990e42 0x9ae2eb879084d3 0x14ac53b86db0876) (w 0xac13489bb1b6e 0x1fc03e8077005e 0x1c8402b844b0892 0x21ec00f889902fa)) (q (w 0x2adc44742698436 0x86e10d887b04d2 0x1cd436d852304d5 0x112403f807d14f2) (w 0x1b2c1a387210896 0x7c44c802b0052 0x9ae0e880ec84d3 0xac099890f1c7a))))) (q (q (q (q (w 0x22641a38e090052 0x9a442b4285803e 0x5f602b817d0436 0x86e1cd91251725) (w 0x2e4a143c7931725 0xe6c76b828f8f16 0x112c36d801f1132 0x5f4566821b00fe)) (q (w 0xbc469405780ae 0x15c11c801f1132 0x5f607c8fc080af 0x4cc48781d301d9) (w 0x2e4c42b83491746 0xa4015839b027e 0xaee441801f1132 0x226415d8c1f10dd))) (q (q (w 0x319c4244327803e 0x21ec00f88991e6a 0x306c2348600865b 0xd144d687350bba) (w 0x149c2cb844900fa 0x22221a5c01f1132 0x226402b885f068a 0xd14129434d803e)) (q (w 0xb4014801f1132 0x5ea1afc85f04a7 0xcfc5c9417b8a56 0x222219fc01f0736) (w 0xd8600f88990692 0xdb6566833f10ae 0x15e02b885f069a 0x22621a6c1231091)))) (q (q (q (w 0x22521c6c01f17c6 0x2b3471a80bb228a 0x306c0708b1d071a 0x7c44c852f09e2) (w 0x263402b847308ee 0x1bca1c6c36110be 0x15c33484950596 0xe6c5c980bb112a)) (q (w 0x14dc21640bb959a 0x7c44c802f0052 0xee602b846d08e6 0x48c44887230371) (w 0xa1443d801f1132 0x6e65e188488247 0x225434d8a81111e 0x15c33484490246))) (q (q (w 0x220c1dc887b0176 0x26341b0885f071a 0x48e42b801f1132 0x223c142c5751eed) (w 0x15c34f869b113a 0x9a4469834c87bb 0x221c25c83dd112a 0x21ec05d81230a46)) (q (w 0x217c1c688830772 0x2264017885706c2 0x2ee4c68449003e 0x8e471c88d31121) (w 0x48e00f8899005e 0x219c86090fb10bd 0x22744318575102a 0x226401686a50d52)))))) (q (q (q (q (q (w 0x103c0848057003e 0x9a64c684950176 0x19a41428707122d 0x29e40dc4285911e) (w 0x335c42f83450373 0x4fc437888f0cd2 0x1aac431801f1132 0x2ec1348285113a)) (q (w 0x304a134c057131a 0x2eb458e833b016e 0x22dc2ba8bc710ce 0x1a6c42f889d111e) (w 0x9a444a80710d3e 0x7c44c813f10de 0x1c605d898d00ae 0x5fc4248e3906bd))) (q (q (w 0x11cc4c9888704d3 0x1c44dd805708ee 0x226403b807f00fa 0x5f2142c0bb003e) (w 0x5f6566833f0082 0xa140be426984d2 0x1c44dd8993110e 0x226403f807d00ee)) (q (w 0x15c2398477003e 0x21ea038c0bb131a 0xbc0148071085e 0x1c602b846d08e6) (w 0xbc01485310859 0x11b4239801f1132 0x46205dc07100ae 0x1c9453b88830192)))) (q (q (q (w 0xbc02081eb0bba 0x2bd430080bb10f6 0x67c01580290d96 0x226430581d9163a) (w 0x15c2368477003e 0x5f603e844900e2 0x7ae00f8bf11131 0xd140f5834b064d)) (q (w 0x7c44c817d10be 0x381c5c9417d80e2 0x22640be8acd0736 0x5bc43341eb803e) (w 0x4fc42b8ba303a6 0x7c1cd8b931132 0x30dc57a41d380e2 0x13c4274811f096e))) (q (q (w 0x47e02b847308ee 0x7ac08f81d31105 0x182c30088870b6e 0x2b341cd8b9300ca) (w 0x15c236847702fa 0x48c42f406580e2 0x7c44c8345023f 0x5f6441813f10de)) (q (w 0x221c05d812310f5 0x226429a8af50a36 0x3b5a091c071003e 0x1a94399889d16b6) (w 0x219c0678baf111e 0x5f4091885f065a 0x146c57a8883110e 0x226403285350a4e))))) (q (q (q (q (w 0x1c402b8669003e 0x212202bc0bb10f6 0x18cc205406594f2 0x2ee31986de80e3) (w 0x2122091c6330819 0x1914424417d8da2 0x7ae325884883a7 0x2122142c6471091)) (q (w 0x18cc11b43278c92 0xd2e3918848846f 0x21221a6c72b1091 0x1b34424435f8e4e) (w 0xe3636c884886c3 0x21221dcc6d31091 0x190c42443dd880e 0x8ce119884887df))) (q (q (w 0x21221f8ca811091 0x2b2c42443f59602 0x101e639884887ef 0x21221aec35d1091) (w 0xab4424440b9b6e 0x10363588848855b 0x212220dce911091 0x2cf442444279966)) (q (w 0x11262da8848888b 0x42aa225c9d11091 0x18cc470444d8c66 0x11b6859884888a7) (w 0x27a155c6330555 0x18cc66a409f8c66 0x5fe0bf884888df 0x3984239c01f1131)))) (q (q (q (w 0x33ba23acacd0736 0x3b5c5c9878b0d6e 0x86c1ff84730736 0x7e00f843a8437) (w 0x12e41ed8b9f1261 0x212c4dd84310676 0xbc5d88d01180e 0x2bd403f807d00ee)) (q (w 0xac01484750d96 0x102c67f443188e6 0x2e4c21888431f12 0x2ac402b802f003e) (w 0x11d401580290d96 0x35bc0c2401f88e6 0x25f42368e391096 0x2bd4558802f003e))) (q (q (w 0xac01484750d96 0x38e4425401f88e6 0x2ac464e846d030b 0xac01486cb15ea) (w 0xbc23987b712fa 0x7e23a801f158a 0x10c600f8c1f08e5 0xaec57a8ed717bd)) (q (w 0x10c4566833f0736 0x7e239801f0472 0x24c47d08c191085 0x146c42584b9065a) (w 0x149c4dd853112fa 0x2bd403b807f00fa 0x47c239801f0a6a 0x14d4425897d15ea))))))) (q (q (q (q (q (q (w 0x11cc00f851b0a62 0x1ccc6468ed6803f 0x26ec00f898d08e6 0xaee03b807f00fa) (w 0xc6c00582051565 0xbf406788431812 0xaec19d89311b5e 0x263455884730972)) (q (w 0x26ec09f8acd003e 0xaee03b807f00fa 0x11ca196cfa50c61 0xcfe15d884b1f8e) (w 0x210c45b8ed912f9 0xa419d8931067e 0x2b345588473005e 0x1fc03e89bb027e))) (q (q (w 0xcfe15d884b00ee 0x7c2398bb10a75 0xaec425833f0212 0xac5ee812a8577) (w 0x449c005433f8052 0x11cc19f893106f6 0x1dc03f807d1376 0x2ea19fc01f131a)) (q (w 0x1c0c38087210d1a 0x210c239807f0e66 0x185c56240bb82fe 0x2b843a18f050176) (w 0xdec1bb8aa50016 0x15c20782a906c6 0x24c205dc01f00ee 0x2c742bb80bb12d6)))) (q (q (q (w 0x263419f81d10776 0x1fc03e89bb003e 0xd8c55240bb80ee 0xcfe17e83051262) (w 0xcfc15d80bb15e9 0xcfe55384728177 0x1ccc38b90450649 0x5d458e857708e6)) (q (w 0x5d600f898d0626 0xac099826b0261 0x4841e141318052 0x9ae8288ae08243) (w 0x4ac0e8896b1639 0x24c417e81310242 0x2ec707884b02ea 0x25f423980290056))) (q (q (w 0x26ec15d8af5067e 0x1de03b807f00fa 0x11cc566839b1d65 0x3b5c7f9407780ee) (w 0x1fe2398acd0736 0x2b8205dc21b02fd 0x210c52381218c56 0x1fc05d884a8257)) (q (w 0x1dc1a38acd1562 0x1fe15d8af508e6 0x3b5c03f8bb912f9 0x1dc1a38acd0736) (w 0x1de23982bb15ea 0x2c9a03fca8502fd 0x6f458e8af50a5e 0xa4015819f036e))))) (q (q (q (q (w 0xed400f898d08e6 0x2ee55880770596 0xbc015851521f1 0x1adc193413188e6) (w 0x4c403f884a82eb 0x1fe00f898d00ee 0x2bd20bfc33b146d 0x1fc5c98e0904d2)) (q (w 0x7c4c680bb159a 0x1dc098884b08e6 0x2bd42978e6080ff 0xbc5c991391c72) (w 0x4c44258ab108e6 0x2ee03f8ac500ee 0xd1c58d8e891639 0x263423980290056))) (q (q (w 0xa61cd8acd003e 0x3a2458e821116ad 0xd2c20d8aa508aa 0xa457a8e39074a) (w 0xb405d87810bb6 0x263402b807d005e 0x212c2398ab1003e 0x1fc56280770262)) (q (w 0x4c408f884a803f 0x391c57a402980ee 0x11cc1cd8acd0052 0x315c498402980ee) (w 0x44e482e88428057 0x2c0148b931456 0xbc03f8ac5003e 0x4c44258ab108e6)))) (q (q (q (w 0x37f45c9401f80ee 0x7c4be807708e6 0x212c4d28af48053 0x8ac03b8131005b) (w 0x11cc72382fd1562 0xa41cd8acd00ee 0xbc5478930805f 0x11cc00f897d0a56)) (q (w 0xa41cd8acd00ee 0x1dc00f897d0816 0x8e41b6401f88e6 0x7e00f8253003e) (w 0xa61bd83370791 0x2142017c4ad2275 0x7c05b80c71fc2 0x2b3409f8883144a))) (q (q (w 0x456a02bc7631262 0x1d4402b877b0702 0x243203bc931154a 0x2a943a8807716e2) (w 0x14a486c8daa80ef 0xc84638407d8bbe 0x1fe07580e9063e 0xbec0728bdd1261)) (q (w 0x1da45bb8f948177 0x39c821800b0e86 0x1c6c1ea807f0176 0xd3a08fc01f158a) (w 0x149c1e183c502d6 0x166c75183670b9e 0x3ac073878d03b2 0x1c5c1ec8aa51d92)))))) (q (q (q (q (q (w 0x24c2075c01f0e36 0xc841e141318632 0x290405d80e7063e 0x3ac03f811f1d3e) (w 0x7c38d87171726 0x2434764813080ff 0x1fe05b82fb00fe 0x220c0728c551261)) (q (w 0x266a05dcaf5027e 0x244c42540eb86de 0x2c740d78ccd0e52 0x2dc5c98e4f0176) (w 0x1fe00f8af500fe 0x263458e8ee11095 0x2dc03f8eeb0e52 0x1dc428835314d6))) (q (q (w 0x220c5c9810907b2 0x50a03bc01f027e 0x44c0578553071e 0x1eec3eb8fa302b6) (w 0xed414d85f1012a 0x15942f5818f0966 0x15c03b90d9037a 0x4fc441839b0762)) (q (w 0xe3c39b40779006 0x15e1d88057015f 0x15e02b80b700ed 0xcd41158c23034d) (w 0xd7c42580f91686 0x2c7648ccd0e52 0x220c42885651c9e 0x1de00f8aa5027e)))) (q (q (q (w 0x210c3428c571f59 0x1cfc3a086690c5e 0x3eec3b5876f0196 0x1dc4988c491806) (w 0xf2c1ea88510aca 0x4fc44188030966 0x7c02b800b1726 0x3f2403f898c80ef)) (q (w 0x12cc1e580b71466 0xe6c42881091006 0x7c2b2813f1106 0x2dc57e80768177) (w 0x2ee05d839b1892 0x220c428885b00ed 0x1de00f839b027e 0x24844c6838f00fd))) (q (q (w 0x42403b8eeb163a 0xe6c05d8931027e 0x1dc02b800a80ef 0x3f84801885080af) (w 0x1de00f84cf163a 0x159442589ff08b9 0x2dc27688510a2e 0xd4c17e83190732)) (q (w 0x200c25983cb07aa 0x6dc02b8af507b2 0x1fe00f8bcf1cb6 0x3b1c56287b12171) (w 0x14b42b2897d178a 0xe4c05b84ed10a2 0xa6c03f8aa51466 0x12cc1e583d5179e))))) (q (q (q (q (w 0x1dc0db83d91006 0x2bd403e898d0ec6 0x113c223845100ae 0x38c057407d803e) (w 0x15c57a807d1262 0x1fe0638da680fb 0x17aa057c5130a09 0x34c205dc5c30306)) (q (w 0x34d2065c3810b4e 0x8245df411f8802 0x56e2be876e8263 0xbda0d3c01f109d) (w 0x7c05141af803e 0x84600f82dc8147 0x16ba10dc01f089d 0x7c2234253803e))) (q (q (w 0xaee00f897e84d3 0x114216ec01f07b1 0x7c57642f7803e 0xc8600f83d4863f) (w 0x333219fc01f17d9 0x7c170436d803e 0x20e00f808285c3 0x5aa1ddc01f1d45)) (q (w 0x7c024416b803e 0x76e00f81da8093 0x11f21eac01f1ff9 0x7c42843d9803e) (w 0x10c600f903e8837 0x365a21dc01f15bd 0x7c7d34447803e 0x114600f89c4889f)))) (q (q (q (w 0xa4222ac01f0ca9 0x7c2ea4291803e 0x11b600f8f2a88bb 0x1c7a00fc01f05c5) (w 0xc9a171c4c7069a 0x1ab2239c3fd0c72 0x72419f447584da 0x3d9a23ec3c30782)) (q (w 0x2e047ae829b011a 0x8ac17e83350316 0x11fe01e8c16811b 0x3662242c0e31249) (w 0x69a250c06d01ae 0x43ea127c24f0466 0xd1403244b1891a 0x7ae10f81ea896b))) (q (q (w 0xf12266c3692221 0x444a081c1030326 0x43643be419386e6 0x4540d68b3e89a7) (w 0x25e47cf41ad8232 0x13d686c899a89bb 0x3782281d0d91fad 0x141e26383dd069a)) (q (w 0xfd228ac14f01d1 0x7240d7451f8a26 0xe1c53e45238782 0xa0c0a284548a4f) (w 0x28fa141c2bb067e 0xd2451b42bb9dae 0x14de306913888ab 0x11ae238846b0869)))))))) (q (q (q (q (q (q (q (w 0x7ca29dc2a50d91 0xc1467041f38b0a 0xfa44f5849a8a7f 0xde45eb454388ae) (w 0xc84276455d866e 0x91c01d87a28ac3 0xc8427745879aca 0xb941bb8a2c8b13)) (q (w 0xb9c16c81a68b1f 0x8944078d5c85b3 0x164e17f915885cf 0x71c041833f1e01) (w 0x37d47bd459586ca 0x41dc601865714a2 0x16662b2841a8b2f 0x16be33b820d1ccd))) (q (q (w 0x330a073c14f01cd 0x16ce5788b210826 0x1a2a23ec36508f9 0x15c56645b5a26a) (w 0xeea2eacaf50ba3 0x14c44c645db85ba 0x17f67a3898c8a63 0x140a303c3690ef9)) (q (w 0x140e38c87530eaa 0x185e1b482f32221 0x8343bb86692009 0x1b5413191288c57) (w 0x3a7c38b836706b6 0x7640418c690eba 0x14944c6408384a6 0x7660ec898c84a7)))) (q (q (q (w 0x2632131c51b1319 0x14a44c6451b8a6a 0x14a62f9898c8a4b 0x263229ac5a11319) (w 0x166c4c641d783ae 0x16762ce898c8b37 0x2632252c4a51319 0x172c4c645a18b9a)) (q (w 0x17362e7898c8b97 0x26322e7c5f51319 0x12a44c645f38bee 0x12ae255898c8953) (w 0x26322fac5fb1319 0x129c4c644af895e 0x14ce299898c894f 0x263228cc5191319))) (q (q (w 0x14444c6451d8a3a 0x17de2fc898c8a23 0x26320efc1df1319 0x7344c6458d8b1a) (w 0x72e0e5898c839b 0x26320f0c1e11319 0x182c4c641dd83ba 0x17ee300898c8bf3)) (q (w 0x2632300c6051319 0x18244c646038c06 0x175e2ef85d68c0b 0xaa2244c5df0911) (w 0x177c2a042a98bbe 0x16ae2ef85aa8a83 0x16c22d6c5df0b59 0x177c0f245b18bbe))))) (q (q (q (q (w 0x78e2ef81e283cb 0x14e229ec5df0a79 0x94c28145398bbe 0x177e33d8e788a07) (w 0x336a304c20120f9 0x1d0c5bb460b9006 0x18ce401891c8c63 0x447231bc3b11b19)) (q (w 0xd0439946418536 0x14cc0ef85f88c87 0x6bc1dc87008c8b 0x140c8894647834e) (w 0x192e48c83f08c93 0x13c2326c4a90e05 0x16743bf464f8642 0x2be1ee80ae8ca3))) (q (q (w 0x10aa32ac5310e71 0x10c2332c3dd0a32 0x7340d346678a66 0x20ac20089c68d1b) (w 0x200c41a88331022 0x147428246938b8e 0x52a34ac7290b42 0x10b234dcacd01be)) (q (w 0xcc431f469d8956 0x1d547ec43318e1a 0x12942fc46a18ea6 0x1a96067831a8d47) (w 0x2cfa353c80314a9 0x200c58f46a99006 0x1ac64018cb08d5b 0x206235ac8030f45)))) (q (q (q (w 0x200c3dc46cb9006 0x1d640180748d9b 0x1efa367c8030f75 0x200c3e146d19006) (w 0x1b5e401881e8da7 0x1e8236cc8031055 0x200c3cb46db9006 0x110e40184428dbb)) (q (w 0x1a2a36fc8031a05 0x200c544468b9006 0x1c8e4018d4a8e3f 0x333a14fc803053d) (w 0x200c6a747279006 0x1cb64018a4a8e57 0x273a39bc8030ffd 0x200c5cb475b9006))) (q (q (w 0x1d864018e108ebf 0x1e723c4c8031bbd 0x200c709478d9006 0x1e764018cd28f2f) (w 0x3b023d0c8031cd9 0x200c77d47a39006 0x1ee64018a0c8f6f 0x39ca3ddc8031c09)) (q (w 0x200c6b347bf9006 0x1f2e40190128f87 0x3d920e0c8030381 0x200c6cc47d99006) (w 0x1f864018dd28fbb 0x3d423f8c8031e59 0x200c50747ff9006 0x20364018f549003)))))) (q (q (q (q (q (w 0x1ec240ac8031c15 0x200c72e47b19006 0xe76401839c9033 0x127a40dc8032235) (w 0x200c6c3449f9006 0xb5640182d4903b 0x38ba40fc8031439 0x200c2cf482b9006)) (q (w 0x21264018ce88b3f 0x2c0a426c8031275 0x200c4fb484f9006 0x215e4018cfc90a3) (w 0x3ad242fc8031ead 0x200c7d848619006 0x219e4018e4a90c7 0x3e4a437c803226d))) (q (q (w 0x200c8a348739006 0x236401808c90eb 0x6b2250c8030941 0x200c8aa41ad9006) (w 0x161e401858690f7 0x165a2c9c8030b25 0x200c2da45979006 0x200e4018b3a8b6b)) (q (w 0xfa2083c925020d 0x3414023487d900e 0x22263a88b70910f 0xfa4447c8090d95) (w 0x22561bd8c249123 0x2be1a684c7015d 0x191e0f081cd0c8d 0x19942fc88f307f5)))) (q (q (q (w 0x12a428c83dd0c8e 0x191e254864687f7 0x19960718339025d 0xc0c38880ad0631) (w 0xf0244bce570c36 0xb84380489986ca 0x1db63a1876c913b 0xf12450c1eb1eb9)) (q (w 0x98c39848a783b2 0x10cc04f80509193 0x12a421940518952 0x10ce3428b60813f) (w 0x69a469c677171d 0x1bfa46bc1cd03c2 0x105c2a148dd8422 0x18943798e510026))) (q (q (w 0x19ec10482c10492 0xf0c0e6816a8a87 0xf1a470c3370782 0x201c39148f382d6) (w 0x124424c801307d2 0x1bcc1248625092a 0xb04104867b0a86 0xfa44058844921f)) (q (w 0x125424880130b92 0x92412f80670c4a 0x19ec2a186f30dda 0x202e62682c10412) (w 0x28da489c75b09f9 0xf8c311491b8682 0xaf45c0491d842a 0x21242f8491f8412))))) (q (q (q (q (w 0xc5c43d85b49243 0x1dbc5a1873f08c2 0x41dc32b876b18c6 0x24ee83b9116924b) (w 0x253e00e801b0639 0x207a4adc6d9205d 0x34c5bd89718402 0x136427084bb097a)) (q (w 0x15bc2c086d692ff 0x6406084d91422 0x18946b0870b0c22 0x26361f0861f1e32) (w 0x25c6343867312e1 0x10d24c9c2331631 0x1b8c6f449998952 0x1b8c0e2499b891a))) (q (q (w 0x10640c682a316aa 0x3b0c31d8bc3169e 0x18341f090a318be 0x19dc73b46e387fe) (w 0x2696342876e9343 0x37821f7c3ef0df9 0x389c3c649ad8e3a 0xae416682230d52)) (q (w 0x26ee6bf8249048a 0x117c67b82931b35 0x348222fc4bd017a 0x38a436749bf8076) (w 0x7f415c89c58d52 0x3c946bf89bb048e 0x63c3dd49bb937e 0x4442cf83350bd6)))) (q (q (q (w 0xa4c4284111821a 0x117c0888cf7210e 0x3c9415c824119f2 0x1bb2088c9bb137e) (w 0x117e39586f31a7a 0x12ec2b38d1f09b1 0x1e6c4df86b508be 0x44412181fd1e92)) (q (w 0x83c65641119e4a 0x11440b1859488bf 0x16561f2881e88a3 0x7f4183822303ed) (w 0x413a3ddc79b0fba 0x137e06983e709be 0x1ad43548811023d 0x1bba08fc0f901ee))) (q (q (w 0x376440146ef8b92 0x399c33883171cb2 0x271e1648a149377 0xf1a4e6c5bf2061) (w 0x273481c49cf83be 0x87c0ba49d18b7e 0x24c2f34175934e 0x21c04485ee93ab)) (q (w 0x22610f8472810f 0x225410fc0e315e9 0x4d24ecc88308e7 0x22aa4f5c04f0a5a) (w 0x27de7a188a321a6 0x2bd430bc6171589 0x25624ffcab1159a 0x27fc5524a058876))))))) (q (q (q (q (q (q (w 0x3dfc199904693ff 0xe6c2df89ff1417 0x16fc50549ff874a 0x1c1431a89a69417) (w 0x283e7af904c941b 0x16fc3858a0d09f5 0x283e5078334942b 0xcbe387832f09f9)) (q (w 0x286e1158a15141e 0x269a4ffc5bf13fe 0x140419a87070c72 0x27fc07c832f09fa) (w 0xff40ba49ff8b7e 0x13f428083350e0e 0x27fc2df80f9065e 0x28762c585ea82eb))) (q (q (w 0x16413f4a278382 0x20a43f982d7144e 0x273439186cd0f1a 0xe6c2df88190492) (w 0x409a02cc3ab075a 0x162514c5bf139a 0x331c36384390cba 0x1c1c26084bf134e)) (q (w 0xccc5a884fd0a02 0x40940ba89ff0ec6 0x28a403a884509e6 0xeac1d685bf2042) (w 0x1b641aa884c80b3 0x704732857b0fc2 0x13dc20a85e70bde 0x16fc81084f3204a)))) (q (q (q (w 0x7dc32e86c69457 0x13ec383870b134e 0x409401c87991456 0x408403a884509e6) (w 0x197413f4a2b8b7e 0x1c1c00689a70d8e 0xb5c515898b008a 0xcd4122824301f6)) (q (w 0x1ea43f9884500b2 0x28a439186cd00ea 0x27fc1d583ad0736 0x16fc197902102ea) (w 0x81c62d8798801b 0x417c02cc24105ae 0x262c4ef84c10666 0x1c8c1cd85bf198e))) (q (q (w 0xeac36687f30f52 0x17940ac427f875a 0x17420c815f82be 0x1eec27b8d6307da) (w 0x4419a879901b6 0x1f1c40387b31032 0x12fc0a18ef70972 0x107a06dc4c10fae)) (q (w 0x7400c801702be 0x289c06d82470f1a 0x50c36384390cba 0x130425f89a700b2) (w 0x1ad42df87070972 0x1b343f988290fae 0x1f8206dc075108a 0x17bc38881c10af6))))) (q (q (q (q (w 0x1e6420a81ef0bce 0xccc02c8d3f048e 0x36c27e84fb01f6 0x1c8c36687f304fe) (w 0xeac1d683a50736 0xcbc81084f3204a 0x6d42c540db8b7e 0x162a0afc5e70bde)) (q (w 0x57c04985eb02b2 0x204442086c70872 0x6400b8ebf0806 0x20a43cc8143003a) (w 0x284200bce4d0fae 0x3afc21c8831003a 0x100c3638ec51f7e 0x269c00b880f107e))) (q (q (w 0x140438384c1097e 0xccc1118b5109fa 0xe9406d89d11c9a 0x27fc3b183ab075a) (w 0x4084279902502ea 0x194c36340178b7e 0x262c23190288127 0x24c4d387070fc2)) (q (w 0x28a40068075108a 0x27fc1d583ad002e 0x16fc81084f3204a 0x262c231906e801b) (w 0xeac1d687070fc2 0x16fc81084f3204a 0x21d40e08de2802f 0x16fc81084f3204a)))) (q (q (q (w 0x179c2bd81c08127 0x1aec6f98c9708b2 0x262c6228db301b7 0x13cc8128093198e) (w 0x57a049c5bf2042 0x118c25f86db105e 0x1bcc5a884fd0ca6 0x126419986f10bce)) (q (w 0x3404989d1059a 0xeac1d6839b0b7e 0x40940ba89ff0ec6 0x27542f5400d89e6) (w 0x57e1328ae08287 0x22920e9c3d703a5 0x99654d88ad066e 0x93a13fcaa514ea))) (q (q (w 0xd0c1798a5716fa 0x242c33d8a04849f 0xfb646683810fce 0xfb420ac7570c0d) (w 0x3dac46743ed8cd2 0x105447644bf928e 0x1bcc33484bf001a 0x12642f781b5139a)) (q (w 0x5d404981430aca 0x16fc1d683ab13fe 0x22aa2bdc39b074a 0x12fc2bd83ed082a) (w 0x17bc37981b50cd2 0x27340a184990aca 0xe941cd85bf0126 0x5d44ff83ab075a)))))) (q (q (q (q (q (w 0xbcc43f83c48127 0x22ac45288bf06d2 0x15644c543ed915a 0x10560a184b909b2) (w 0xfb430b824f12b9 0x27fc0ba800d0126 0x2b342df839b074a 0x360068ab10736)) (q (w 0x76a049c5bf1435 0x43cc38f417585be 0x194c0e0848f01f2 0x1e942f581430bce) (w 0xeac1d6839b0b7e 0xfb62ba8464849f 0x3e42318b991225 0x1bcc49380411aaa))) (q (q (w 0xabc14189071186 0xf147ad83c30672 0x341cd83ed12ee 0x67c8108565092a) (w 0xfb658e85bf1bc6 0x15e445581bb1b11 0x257c1e183390ad2 0xe941cd83ed128e)) (q (w 0x40842799025001a 0xfb62df8de3033e 0x2a62231ccc9128d 0xfb2231c46306c6) (w 0xe6c231906f0d76 0x41021f6c783074a 0x196419c87110a82 0x220c7ff90f501ca)))) (q (q (q (w 0x15942ba85690af2 0x240c049832f049e 0x103c2df84f31eb6 0x27e41cd89750f06) (w 0xfb447189971126 0xfb44ae800d0e5e 0x3aec4fc43ed874a 0x1bac4e6801688cb)) (q (w 0x2a1424a89a70de2 0x342df83ed08ca 0xfb619c8f86802f 0x6bc1f68c371185) (w 0x2394187835b028a 0x1cec383897712be 0x342df89a71d76 0xfb61d2839b08c6))) (q (q (w 0x12dc7cc88170e21 0x15942b4857909d6 0x40943c183ab049e 0x16fc197902109e6) (w 0x341d280e50902 0x150400b83ed0dc2 0x103c27990590672 0x6c3c644658e5e)) (q (w 0xcd42f284c1083e 0x45408b8a6709fa 0x22e4127804101f2 0x341d689dd11f2) (w 0xcbc81084f3204a 0x15d420a44818b7e 0x12044fa90a31186 0xce419b8b1d08ca))))) (q (q (q (q (w 0xfb400683ab0b7e 0x220a232d059002e 0x5c1f6824f0aea 0x16fc81084f3204a) (w 0x3bc0e890c2802f 0x27744fa8b511186 0x416400685bf002e 0x13cc397853908ca)) (q (w 0xe6c2319101081e 0x5e58e8465074a 0x25da1f6c3a51d95 0x341cd83631d12) (w 0x11961d28aa5002e 0x241c07c81b11df1 0x25dc19c83371186 0x5c006839b1d12))) (q (q (w 0x120620885e6802f 0x5e00b846507d9 0x283422b87e10e21 0x105426c81430bce) (w 0xeb425c85771bb6 0x408427990250756 0x283a1f6c5bf065e 0xeb46638a150c72)) (q (w 0x11962df832f0756 0x127421c863f0925 0x3114199870b01b6 0xe6c23289df09f6) (w 0x179c2799025002e 0x1b3441085eb0362 0x24c481083ab0286 0x3e2a06dc3ad0b7e)))) (q (q (q (w 0x230c4ee830f06c6 0x36c75d897712be 0xe6c2df85eb0362 0x24c41f6800d074a) (w 0x38c77088c281b7 0x299c7e24439816e 0x230c48380f90126 0x10e41928339066e)) (q (w 0x257c4ee830f06c6 0xfb406d857d12ee 0xeb41d2839b0b7e 0x24c400b800d0756) (w 0x140419787fc81b7 0x241c46180f914ce 0xc3c87a855d0672 0x25dc4af88e513ba))) (q (q (w 0x299c232850087db 0x1da221cc5bf01f2 0x100c40786d90ca6 0x1b2a247c3350c72) (w 0x196420184939022 0x13dc25fc711141a 0x50c2bc8569091e 0x1cf4498801708ca)) (q (w 0x3aec19784f3204a 0x272c45c44658b7e 0x2b3419c88ab091f 0x36c1f68ebb0872) (w 0xeb40068931002e 0x13ee2df839b074a 0x22e445590f51145 0x254c7648bd68a73))))))))) (q (q (q (q (q (q (q (q (w 0xc3c5ec4559a056 0x118c2ac88cd11b2 0x3e423289de88c7 0xfb427d84630a72) (w 0xeb41d2839b0b7e 0x36c4988017001a 0x23947ba88c2802f 0x346ed846512ee)) (q (w 0x27d4498839b01b6 0x2a00bc5bf002e 0xdc3cc40db801a 0x299c21c81150e46) (w 0xfb62df84fd0982 0x3e41f681e91839 0x345c05b8af315ea 0x3aec17e8b87001a))) (q (q (w 0xfb600b80db0b7e 0x93c25b85411c01 0x3e421c84fd081e 0x3468b84f30e5e) (w 0x3aec74482fd170e 0xfb400b85bf01b6 0x30740448500849f 0x93e1278af48113)) (q (w 0x2221f6c26101b5 0x93c1f688b901f2 0x16fc06d8ebb0d6e 0x1e0c25f4089802e) (w 0xfb61a18f02849f 0x282c04989f9120e 0x7441d2895f06ce 0x5c4ee901911ca)))) (q (q (q (w 0x341cd8ffb12ee 0x1d1436c40938112 0x93c20189a7101e 0x1d141aa89a6849f) (w 0x241c1a183c28807 0x274448344399a82 0x1c7c21c89f907da 0x345c2b98567049e)) (q (w 0x12e420185bf1bb6 0xd9c0e88093082a 0x40645a888e50666 0x3fec4bb895f13ba) (w 0xeb41d2839b0b7e 0xbf45c3800d0756 0x17aa006c089002e 0x2572049c1430382))) (q (q (w 0x93e47189230506 0xeac5c385990125 0x36c744839b075a 0x16fc00b82fd0212) (w 0x2c74006808901c2 0x1be2006c0db1d12 0x14cc3d340898952 0xfb6072841a81b7)) (q (w 0x94c201c4a90bf1 0xb0c15986b4882b 0x118e33087788873 0x2492232c39b1739) (w 0x24ec42f44bf8aea 0x7740e581a689f7 0x26ec44b87968a73 0x1dac2bc87690ce2))))) (q (q (q (q (w 0x15662ab85d68a83 0x27a2aec5b714d9 0x193a04fc04f0a66 0x431a2bdc5250b36) (w 0x77434e813307fa 0x2332099c1a71fda 0x158a0eec38f179e 0x7841e34563832e)) (q (w 0x19c434185b48b33 0x166434683c68bcb 0x2c407c84c48b33 0x131629883f08163) (w 0x2db2303c34b14b1 0x3ec35646178b22 0x19666a18c450c7e 0x428a346c51b1585))) (q (q (w 0x1c94464469d9382 0x50c05d81c08d5b 0x16ec3a38d371e26 0x94c25485fa8d8f) (w 0x1b362db85bf21b2 0x20123c1c2530bb5 0x37ec1808303129e 0x1baa3cbc3171cb2)) (q (w 0x1afc6f6861f0822 0x37d436547a78c1a 0x1ee23ddc5712022 0x116c20f47c7812a) (w 0x7340d747f388c2 0x201606a8a328ffb 0x12c0998a3b0269 0x12e25c853300f6)))) (q (q (q (w 0x4ce1e187fd0781 0x8823fec1d90791 0x3f419a42218612 0xb3411d86cf01fe) (w 0x1f1c37540fd8f9e 0x1354388423b8dda 0x1f1e1848f5889ab 0x3e00780190489)) (q (w 0x205e39f87410d95 0x1e8240cc88f07d5 0xeac65c47a18fba 0x20c629a877a9043) (w 0x1c64281843b21fd 0x21066d08a2e8a07 0x217e071833d13d5 0x1ec2418c3751061))) (q (q (w 0x1ec686683970732 0xfa400d80130231 0x21fe0df912c90eb 0x1e6479e909b15e5) (w 0x126488c488f994a 0xd52449c2cf037e 0x25442443558cb6 0x232633b8ba68cb7)) (q (w 0x225c30d8faf0d95 0x19c4341831718a2 0x1c8a466c73d16b6 0x6943dc49038f32) (w 0x2af437d41b5836a 0x15643c8490b8dc2 0x175a2acc0812116 0x1ac22afc55f0332)))))) (q (q (q (q (q (w 0x11e408f45d79a52 0x344415281fd066a 0x3d24200880f0f32 0x244e1158a091986) (w 0xcd2491c1b11a52 0x1d4c3bd432f865e 0x2f12493c37b21b2 0x5d48ab493b8362)) (q (w 0x15ac3d085c682eb 0xbf4500893b1bc6 0x3c622b5c8350362 0x24c23d0c7bf019e) (w 0x8cc126493b9b02 0x5e00b8938849b 0x1a0468e8dcb0d95 0xeb4369466f8cde))) (q (q (w 0x19bc5a086ed012a 0x1afc20088131022 0x162638c85888cdf 0x202a340c2c716b9) (w 0x3944021490f921e 0x12ec2b784d8928f 0xf846b9897e929f 0x1b624e0c6870ce6)) (q (w 0x1b240e2883f0b7a 0x330431d82a31972 0x25c24e5c60d11d2 0x5740b085530156) (w 0x1044311821504ee 0x19cc30688e91396 0x1e140e241618d0e 0x429466082a3031e)))) (q (q (q (w 0x17c42f58161079e 0x18344749079036e 0x2ad20b0cec70ce6 0x260c1c380e50b4e) (w 0x19a40b08d7311a2 0x84c4978685133e 0x39630683cd0c46 0x44545c983951291)) (q (w 0x24bc0728565160a 0xf344cf86230426 0x39634286690c1a 0x187c31182750769) (w 0xa9484941618c1a 0x12f425d881e84ef 0x149c451455389b2 0x149e46188b91152))) (q (q (w 0x6ac47482770d9d 0x2cc447c45a7837e 0x241c47d88a5118e 0xe3c1c38f4291a3) (w 0x250a1c3cb311272 0xe1e44183871212 0x38c19e8f6903b9 0xe1c47288cb11b2)) (q (w 0x7741cd852683bb 0x159c26c41dd91a2 0x7741ff8c44870f 0x1b643cc84c3070e) (w 0x5840db81bd0b4e 0x1a14339868701ca 0x84c10a820104ea 0x23a4311861f0412))))) (q (q (q (q (w 0x3b1c1ce40e58c1a 0x20fc41786c90b16 0x1e220b0c6d90db6 0x9f41cc83b5037e) (w 0x41e40b086730cba 0xf7c1f083cd11d2 0xa8c62280e507c6 0x3b0c30683ff0c76)) (q (w 0x13fc0c68f9884eb 0x3444260835484fb 0xe643ff86cf0f32 0x18ec1518c4511d2) (w 0x1f6450e439d87fe 0x1b6c36b8d6b105e 0xe740f48b610ce6 0xf3447482750586))) (q (q (w 0x3941f183df07c2 0xffc31d82a3188a 0xa8c3f88ec30c1a 0xffc761863b188a) (w 0xf7c1e6860d11d2 0x20e44ad427581ca 0x18643428aff2206 0x393404b44c184da)) (q (w 0x21c16181bf092e 0x20cc1cc85c70d9e 0xecc2f5408791d2 0x1b14369883b0b8e) (w 0x17aa261cec711d2 0x130c0d584ff831e 0x20a42c58ec700b6 0x1b1413a80870f66)))) (q (q (q (w 0xf7c26081610cba 0x23a407283cd07c2 0x58433990790c1a 0x13041f0860d11d2) (w 0x41e407283cd07be 0x6ac0df86ce80b7 0x5862a385ee810f 0x71224bcec7092e)) (q (w 0x183447483990736 0x41e424bc4970882 0x33042a484808987 0x9e40fa81f10e22) (w 0x7720f8c60d164a 0xecc1ca81f10426 0x1e243f785bb0e8e 0x6fc0de8087038a))) (q (q (w 0x16c22084c30356 0xf8c1f0860d11d2 0xf341ef84c104ea 0x2c9202dd07901ca) (w 0x7143c487ef072a 0x272c2f781ab010e 0x18e4112803f082e 0x19c15e82431802)) (q (w 0x23a483c805b0412 0xf8c1ef83cd0c1a 0x16ec6e5403f81ca 0x15442a585e680b7) (w 0x153c2a485e6837b 0x6ac3ec8fbc837f 0x1d142c585f10bce 0x20a40de86d90e7e))))))) (q (q (q (q (q (q (w 0x39146a881dc837b 0x197c75b8b6104de 0x1c440df86d90ce6 0x104c84a83e31a22) (w 0xfc31d8411037a 0xf341f083df04ea 0xfe30688e901ca 0x1b3a0b0c1610be1)) (q (w 0x21c1da83990586 0x1834474803f037b 0xfc3068276807f 0x6fe208863a807f) (w 0x171a0eecbcf007d 0x104426185ef0f0a 0x3946608ec30c7a 0x1b4c41d803f036e))) (q (q (w 0x23a40ee82c30566 0x2cc0ac41f18c1a 0x104431d8355015a 0xe741cd85c70bde) (w 0x2d8410082730f36 0x20ec1ef871f0ce6 0x6dc0f88d110da6 0xb0c35a86cf007e)) (q (w 0xf341f181dd0566 0x2ce30688e901ca 0x18340b08497037d 0x6fe1aa86d882b3) (w 0x41e40ac83990165 0xacc01f81b701ca 0x144445d403f83ba 0x144452e40b39172)))) (q (q (q (w 0x1d6c13e849e81cb 0x187c20c8b550d0e 0xffc30688e90c76 0x56433d861e82b3) (w 0x18ec1518201007e 0x2d3c76183ff0c1a 0x2474306862307fe 0x32c46f41598c1a)) (q (w 0x32e4b989d713e2 0x7761b2837f12bd 0x1dea0f8c81110ad 0x246439a41f59f46) (w 0xf841f287c284df 0xdfc57042738c1a 0x19a433d877904eb 0xce40ef83c284ef))) (q (q (w 0xf0213ec37b04f3 0xd0c1e181db05be 0xd567cf8aa485bf 0x16fc07c822b065d) (w 0x19ec7fa8ae0872b 0xd94570439d8cd2 0xabc16083c506cb 0x10462d18c3487bf)) (q (w 0x104e30683ff0d39 0x1b3a176c2ed15c1 0x192220bcf130286 0x15e46bb448186d2) (w 0x378c0c1884c892f 0x32d43728f21059a 0x1254020841f0c3a 0x37e224fc6790cd6))))) (q (q (q (q (w 0x13b427583db0aca 0x19d470b87fe8983 0x1812261cf450d12 0x31ec5f745278a72) (w 0x151e1ff87050e0e 0x1bb22a4c5c12075 0x14d458e454b8cfe 0x2e4a2c5c00b0a9f)) (q (w 0x86c2d545a3874a 0x246439c45a784d2 0x3eac03d85d88b57 0x1c0478d85c18552) (w 0xaea33ac6b70c73 0xaee07c89dd1f0a 0x2cac39c88c30a56 0x133c15d467f868a))) (q (q (w 0x5e40a681768577 0x11a42ee80790332 0x18042fc84f115b2 0x1e648c81d90b36) (w 0x53610482c11969 0x21dc772871d06d9 0x6661a581ea82ef 0x141a0f5c34d1095)) (q (w 0x3cbc552436d8a26 0x177621d884288d3 0x1a26336885120c5 0x27c2231c75308c5) (w 0x347436044dd89ba 0x170c39686131972 0x125424c84910b7e 0x15246be45bf8d7e)))) (q (q (q (w 0x1d143f0863b0db2 0x1e1c11487050e0e 0x124402d85bf208e 0x124635f84950932) (w 0x2062293c4a90a4d 0x281c39f84610036 0x195c3b5876f18c6 0xf9463090c48a93)) (q (w 0x170e2d087908b7f 0x184e03d808103c5 0x136234ec67b18ed 0x153226cc6c70b2a) (w 0xb046dc459581ae 0x7c60f884048d83 0x1bac376849905a1 0x204c40887f910ae))) (q (q (w 0x8bc02d84010cde 0xb4630686bf1bda 0x19be5b88f330b59 0x209a363c7c71b21) (w 0x1c1e24d86c98da6 0x3c396c7c70f89 0x1d6e50488428e6b 0x3c712829b0d51)) (q (w 0x3612085c10d0216 0x32da086cf3f1a7e 0x204c3cc86d3001e 0x13744ac46d3901e) (w 0x1e2603a883c89bb 0x15623d9c1db078d 0xf040ed81c90146 0xdec44483390786)))))) (q (q (q (q (q (w 0x291c57045598ea2 0xdec49847c586fe 0x1d6e21d875a8fc3 0x1ad23f7cfb90bdd) (w 0x34fc123879b1c9a 0x20663948b928fe3 0x236106800f0119 0x2372413c33914e5)) (q (w 0x1b1a414cae121aa 0xbf418b8a250416 0x20be4b48ae08d8f 0x5da41cc1df0672) (w 0xfcc51280b71c36 0xfce19c84d082ef 0xc5a268c5a11725 0x1b1e17e86c703f6))) (q (q (w 0x31b241dc38f1665 0x2584465483d867e 0x1734654833f107a 0x213603981df0f22) (w 0x213642685931259 0x12e46ed86350e21 0x170c3c8896f0b6e 0x1f5436b45c38d6e)) (q (w 0x238a43bc4bb20d6 0x173457081af22a2 0x3dd43c883f3139e 0x213448681df0672) (w 0xe3c3ad86b70b46 0x1d0c69c8305170e 0x195c4ad43f380e6 0x236a426c27b1c8a)))) (q (q (q (w 0x229a468c8a301f2 0x173419f88d106fa 0x170c453c7910b42 0x76463745c38d6e) (w 0x170c41d88e713f6 0x1d0c182884d15c2 0x185408545c380e6 0x227c25d81470e22)) (q (w 0x1ae411588c5137e 0x1a6c195410b8eb6 0xd44467892d0706 0x4544570810b114e) (w 0xfcc2e185931af2 0x1adc11c872f00e6 0xe941d0838f0eb6 0xe8c5c3822b066a))) (q (q (w 0x42e3a18d39060a 0x144439485a10a11 0xd464b6896f098e 0x229c2b88f910e3d) (w 0x3bc07c89bf06a2 0x1ae457a915115c2 0x256a1c1c6b70456 0x1da43b586530b0a)) (q (w 0x22a21f9c7430ae2 0x7645c483c506f2 0x6bc45388a315c2 0x22b445f87910b9a) (w 0x164e15f81c48a13 0x229c5708e450b0e 0x14247a480f906a2 0xe3c35b838307e6))))) (q (q (q (q (w 0xe8c5c383a50742 0x8ac182833501de 0x1d6c5c987431a72 0x1cb21a8c10b074a) (w 0x28cc5b1820b03f6 0x1521c1c305170e 0x13c409684290142 0x14942cd80e10bf2)) (q (w 0x28433288ca8143 0x28644181df0a4a 0x25b446780df0af5 0x8e41c180a1125a) (w 0x424182833501de 0x18fc27b87108143 0x87400381ef01fe 0x90c69f87cf0fd2))) (q (q (w 0x1b943dd86d90dae 0x1da46fa91511f22 0x2842b883f316ee 0x34e408583510212) (w 0xe841c7875b0e86 0x2e1c1158335074a 0x199449840a1860a 0x2b340ef88830a4a)) (q (w 0x42e13e893081c3 0x273c29982af1bad 0x250c8518339136a 0x16dc0ef810b13d2) (w 0x168419a80ef01c2 0xe3c11580a10f22 0x386182875b0d6e 0x2b320f7c2c10b25)))) (q (q (q (w 0x251210ec38f01c2 0x87441d89fd04fa 0x15210ec0a1074a 0x91c16681391546) (w 0xa7c09680850062 0x27744f890110a4a 0xcfc1e287c5133e 0x77c5c987910b9a)) (q (w 0x834182822b0472 0x2a845c48ae116c6 0x87451280b7159a 0xe941c7875b0d6e) (w 0xc1419a80ef170e 0xf1202ac0a10456 0x20f419f88e50f8a 0x1e445c485cd15c2))) (q (q (w 0x15456681df01c2 0x1adc1c783050142 0x1561d28b930eb6 0x1e442d083050059) (w 0x1d6c35b80551726 0x2222016c22b074a 0x6c449c85eb0aca 0x16dc57a80f91a46)) (q (w 0x1adc3a8908b0f22 0xc1411583350eb6 0x30a400585a3005a 0x422c4b74055805a) (w 0x20ec4bb80f90ea2 0x1adc6148055115a 0x8ac19a838f0eb6 0x47a02ac02d060a)))))))) (q (q (q (q (q (q (q (w 0x17bc6f186e71a7e 0x3672050c22b137e 0x38647291030af2 0x3841be83ed190d) (w 0x2b842f38565000a 0x1ae416086e70dca 0x1615782390e5e 0x1fdc002899700b1)) (q (w 0x1d43678247048a 0x8ac0cf81bb021e 0x3892002cacd0eb6 0x18fa070c03b2062) (w 0x22c209cc3cf07a6 0x1f5c220874b0cba 0x38405086cf038a 0x8ac09c83a3060a))) (q (q (w 0x422c80b88d08143 0x1d8c3a885651ad2 0xb0400285e715c2 0x1fdc02c86e10dce) (w 0x1d43678247048a 0x2840cf81bb021e 0x8e47a487910b6e 0xe3c1a9875b0d6e)) (q (w 0x2e1c19a83a50742 0x4e401683050746 0x91a002c0550456 0x1560e0808b0122) (w 0xe945c9800515e9 0x15d405881be800b 0x58441a88330af2 0x16607c87ef0be2)))) (q (q (q (w 0x1c442f7874d192d 0x22e35c863509f2 0x311432c88511a7d 0x2e1c19a83a10116) (w 0x8ac09c83050746 0x171c0a1408b8d72 0x1f4c3e886d1106a 0x2f2c67b84db20d6)) (q (w 0x43e29681768143 0x5de5668e851085 0x27744f8810f1369 0x2b84363886702ee) (w 0xe3c5b18205041a 0x8ac09c8305170e 0x30a42d180050212 0x30a4005410f805a))) (q (q (w 0x1fc415f829e82ef 0xe8c10381f90f36 0x24342ac8930837f 0x14016810f02ee) (w 0x1564005410f8b46 0x32bc3cd41779262 0x6fe0a181bf053e 0x201461481770b45)) (q (w 0x5de0168005021e 0x325c43b874d0aa9 0x17ac2f38d1302a2 0x1c5c82541c18aee) (w 0x1ae40e085b70f26 0x1adc1c28adb12ea 0x6fa0e0c751016e 0x24b40e08ae11fde))))) (q (q (q (q (w 0x3c3e3817712ee 0x43c2bb88050142 0xe841c7875b1852 0xe8c5c38335074a) (w 0x8ac09c802d060a 0x2862d180050212 0xe0a087c6b9192d 0x3dd409c89310212)) (q (w 0x2844868b1d0456 0xe2c4654177800a 0x1dec1bf838115c2 0x1e442db80930aca) (w 0x1d6c35b87510ab2 0x222c47241bf8212 0x87644589428383 0xe8c35b81870125))) (q (q (w 0x22c6a086928127 0x43c43b871f0bde 0xcd41d283a10d72 0x4e418283a3170e) (w 0x31bc4fc408b8456 0x15d42b385730116 0x8745c48ae10126 0x5dc0e081d11eea)) (q (w 0x28402a890d037e 0xb400281090b46 0xe3c1d08b870746 0x16182875b0456) (w 0x4f2016c6bf0eb5 0x544055879b1312 0x1ad440387d70036 0xe1c73581430bd6)))) (q (q (q (w 0x343c05d841719ee 0x1d1c21b87870d86 0x17b202ac4bb0b76 0x22e24c86f10122) (w 0x2ffa048c28b15c1 0xbf45c3822b011a 0x24e3e680d8811b 0x113a050c1750999)) (q (w 0x72402440ab8a2e 0x1382024c3430102 0x29142f2410f8b06 0x41dc5e186571806) (w 0xdf43f3413d85fa 0x5d62b2888e82a3 0x23820bbc0c91795 0xf9c40f418786f6))) (q (q (w 0xf7461d912a837f 0x7061af85a10a32 0xac43cd84830d69 0x3cfc62d8207057e) (w 0x7261158041170a 0x27d43c2818f075d 0x1c34182863f0802 0xa943fd880f027e)) (q (w 0x1aa415f8586843b 0xa9410e833501ee 0x8ac7a482070f32 0x344410e41f983f2) (w 0x97c01a811f066a 0x7240fc824508f2 0x7261158f490eb6 0xd620fcc03b19c9)))))) (q (q (q (q (q (w 0xadc12442078eae 0x1eb42f88087008a 0x212430e83e70db2 0x318c70686571006) (w 0x27b42df8f630ede 0xddc570421d8aea 0xac61b88ae08517 0x2b82175c2eb15c1)) (q (w 0xdac57042e985d2 0xdae1b98ae086a3 0x2b8214ac29515c1 0x1aac570428d851a) (w 0x1860308ae086e3 0x2b8217cc26d05f1 0xe2457042e585ca 0xdde13686ae86e7))) (q (q (w 0x2b821bec69715c1 0xbbc57042db85b6 0xa261448ae085df 0x2b8202fc05f15c1) (w 0x2c3c570437f9582 0xe165848ae08707 0x2b821c4cc4315c1 0x258457042118422)) (q (w 0xfb665d8ae0875f 0x2b8219fc33f15c1 0x31bc57043f399c6 0x10de5488ae0882f) (w 0x2b82220cb3915c1 0x3a74570444fa1aa 0x13de7be8ae0899b 0x2b820b3c16715c1)))) (q (q (q (w 0x240457044f99626 0x15567208ae08a13 0x1aca2acc26d11f9 0x594570426d84da) (w 0x15ee7248ae082cb 0x2b822c3c63715c1 0x163c57042918522 0xb6616c8ae08b1f)) (q (w 0x2b8223ec47d15c1 0xa0c57041938326 0x164e7418ae08507 0x2b822d0d0bf15c1) (w 0x3bd457045bba132 0x170e44c8ae08b7f 0x2b822f2c8dd15c1 0x2c3457041dd83ba))) (q (q (w 0x11462288ae08bdb 0x26f20a8c15115c1 0x2a9231ac39b0bfa 0x15c57a407380e6) (w 0x235422988a28c6f 0x3b5c518863688a7 0x197656686598736 0x2b322d1c5a31549)) (q (w 0x19642d1830f04ce 0x168c0bf865c8b47 0xf9c0668bb48b47 0x167c3088552819b) (w 0x18945da86230cf2 0x250457a465999f2 0x19963348d468cbb 0x2bd41cd8ed70c85))))) (q (q (q (q (w 0x2b342d18883027e 0x99a321ca3d0b47 0x99e2d186430e2e 0x2dc06f91311639) (w 0x190e07188830b47 0x1a4e3be84f70275 0x46c376899b0de5 0x1e641fa86bd01fa)) (q (w 0x351c31087c3103e 0x12f434986691dda 0x33dc26d870f0e16 0x42456483e707ca) (w 0x14842bb80b7081e 0x2b34168832881fb 0x38c2d684b30796 0x29b406f82690436))) (q (q (w 0x112c1c28c0d0b6e 0x2ac40b3833d158a 0x2bec0058dd501fa 0x212c290843b1086) (w 0x220c2d68b1d0c86 0x103c05b80e301be 0xf2c10d83d705ba 0x37e13483210966)) (q (w 0xcac55283391219 0x3f606f8dd502e6 0x2c0b9888b1549 0x37c6ca888301fa) (w 0x11a206fc2dd0642 0x25f207ecacd0672 0x30426d40df81be 0xf84415411b897a)))) (q (q (q (w 0x2b605687bc8653 0x112e7508ea9005d 0x24c2234c3470f65 0x2ec447a417f82fe) (w 0x190e1c888831b5e 0x220c32188b71561 0xcec49888430722 0x43a1c8caf5146e)) (q (w 0x3d341c8464381aa 0x1a4e25c8fa08723 0x1a5e3908a3f1561 0xf1a2ecc5d904a9) (w 0x3a7c22e85d9013a 0xbcc1a2848b00ca 0x18641c8409d8e42 0x8345c2409d813a))) (q (q (w 0x1a5c20784092272 0x417445d4391813a 0x1a5c89c83470722 0xe46207809d0812) (w 0x3540188b2911b5 0x83470488831642 0x2ffc05b8ef101de 0x102489c839120ba)) (q (w 0xc604e8697081e 0x41740188b851175 0x102434b9139041a 0x2ac2018c40f013a) (w 0xc42ee409d868a 0x824773403182fe 0x278c71c88bc82ff 0xc6018897c8723))))))) (q (q (q (q (w 0x11764988dc115e9 0x220c59b8a370676 0x3982018c0311bfa 0x2b3431b87810a36) (w 0xc42ea45dd8062 0xc40bd8acc8c33 0x4fc4ee4031962a 0xe444d7417b9186)) (q (w 0x1a6e62b89ae8d2f 0x1aae89c8f3707e1 0x18643908be11105 0x115622a86188d5f) (w 0x1c84359cdbf1561 0xe2c51c46bd8c32 0x41a44f446bd8d7a 0x18642ee888b0d8f))) (q (q (w 0xbfc67046e58d5e 0x315c22a89068dcf 0x13cc20485370dce 0x12e435e88430062) (w 0x23d229bc6af0dca 0x1c8420986e598ae 0x2a943ae86bd1086 0x102489c86af0a6e)) (q (w 0x104e22a803109e6 0x26ac44289870279 0xc41a480651c3a 0x1b1c35e88430d5e) (w 0x4f637086190826 0x15d435e8f611085 0x177430c84130d8e 0xc409e86e50d5e)))) (w 0x9ec6bd1086 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527366176809),(4,1338767792904755858476653420265476),(5,2064508),(6,69827109331031),(7,22542538678277),(10,119988322720104708374110214),(11,7896017181307724111924),(15,1085473625619234973),(20,9334921795542730481824),(21,12080422953),(22,69826572509225),(23,8892235975917911220369),(24,140204444623049),(31,3800484196077745479725),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(36,65289927228429318027944084),(37,4077219940631305419997483616624725),(40,5152328791715870583087805275889760),(41,109961364504713),(42,314470925711973434597417959430),(43,532505),(44,171523084367174775449963292670292104781847),(45,69826371133531),(47,86321394720812),(48,112710479093804),(50,16711614566),(51,58830650449961),(54,46733808017427),(55,68727664812117),(56,13423403111),(57,102262970687517),(58,1823983139865886726),(59,117108257030172),(60,628948803485410026696607957088),(62,16980287553),(63,436878302859436054),(65,1148550409084166301),(67,14462684238689358585862),(68,1085498367919333472),(69,4169459609949992353809),(70,3800484182332507758616),(72,846773498378551340),(73,123615764234714201433718788),(78,136902151184424),(79,8892235975916099149920),(80,1139516821147558041),(81,131403519107230),(82,132507124990097),(84,139102986403967),(85,120960709206169),(86,14757800630218742456341),(87,999917329072070758),(88,14647120164676905934871),(89,8006571527915635900440),(93,69825498677279),(101,68913347015022282411606044),(102,454910294024724485),(109,60755311598650549368684640),(110,959372836119945369),(111,815235651703734316),(112,3579091711206761898001),(114,9076798001594171441248),(115,98966248267805),(117,139102986395829),(120,382823562593116179),(122,66498742336049359281422377),(126,6936791007369917628474),(127,10256777042040805589010),(129,869298093987922071),(130,8154023897059201384501),(131,66498890031612333103677576),(133,1139516818865258548),(134,14290641169192298710625767513034735622),(135,562996687229132820),(136,18777394204017965253664563806349762566),(141,50583239368723),(142,109961968525449),(143,17115270942644244018567956863463243780),(144,132506520682540),(145,14362927207),(149,8892213404034107064361),(152,3984951630217771065385),(153,1085473625686343776),(155,139100905971777),(156,6912761894),(157,16980598970),(158,1148556460156657717),(159,5704785945),(161,53332622934033),(163,68725584338964),(165,10201243713),(166,4169419064355917733913),(168,869287647352397868),(170,3431225015844542259208),(172,31133566489232894897692717),(173,68726725287965),(175,102816082649132),(176,53332421509152),(178,74960522106095157449523244),(179,8892235966570250313772),(180,436899745752293393),(181,106114751733918),(183,10469679157),(184,414377898519330841),(185,102816485113900),(186,118785115620860151803953158),(187,414379000178384921),(189,1135023664531472449),(190,140203907735654),(191,3800484189480675549225),(194,963826950005399577),(195,1139516820744904800),(200,9224218816401005355167),(201,9335178518314414243884),(204,136902486048807),(206,454914145604149284),(211,11678236816),(214,163421989087104979668874362884),(215,132504104607902),(218,1967552202690279148712435183230982),(220,9187307270419199467593),(222,14462684238689358684166),(223,17614319690375003683939406437205295110),(224,1148536115969179744),(225,237708969987889299084955287558),(226,311994743918519630106273644550),(228,31132976098831549042204678),(229,88521357598816),(230,106113677910112),(233,16510730342),(235,88521223315552),(236,106113677893728),(237,106114550341785),(238,869298640253304876),(239,106113677860960),(240,106113677795424),(241,5940563246247708852321),(242,7084274890716363227233),(243,1139516821147656361),(245,16576725078),(247,2555858464787174035735602555764742),(248,279807395870671144855120961602),(249,68724644487197),(250,1139548158973935644),(252,202684525636165649),(259,1139514072368562346),(264,132503030710316),(269,219),(270,20771459314108127024225703539043926022),(271,117110136283160),(272,67076786659347),(279,62129319985199),(280,10847144907794660253730),(281,96218610196582),(282,11678318759),(283,11476983911),(285,2292184664664640061592714541776902),(286,1844859075298320367636),(293,65288230010875998232543282),(294,6789194548878142144614),(295,594277716898301747718663798812),(297,119311307448416),(303,61026049794084),(304,69827377766485),(305,136903762042976),(306,833265441161150488),(307,16711589932),(308,205),(309,139103590375468),(310,1135037413527871533),(311,1121531561441165408),(312,17114734694),(313,18777434778740693498603868589167525892),(314,139101174472748),(315,9335178507314332016741),(316,869298094323474528),(317,68725181620269),(318,1139516820744773728),(319,9334867688017851908120),(321,8117436689976501968940),(322,135255903486054),(323,1126035162746568830),(324,130304007315500),(325,106115557138476),(326,1062952877965000748),(327,137455464202366),(328,584366036150313937223004954668),(329,53328394526740),(330,1062952877964754988),(332,212947752272915700109789044752),(335,217707261853702),(340,941364485729419361),(341,131957435752551),(342,9372054006909885792358),(344,103916399468588),(346,508967237810774061),(349,5111783772596691420614064543014937),(360,172882219830615483759781057263058096029702),(362,18611342099258987767647473687058432016),(364,97318121750572),(365,106114751782956),(366,211),(367,106115489931417),(368,132503030800542),(369,1126018118638256230),(370,106114751733804),(371,118478530792912890603315235),(372,132503030800428),(373,106114751537196),(374,132504104607788),(375,132503030603820),(376,7121289990348245041297),(379,235),(380,8855234388183416438829),(390,4612194980717128228937),(392,75566940577960761782386868),(399,14497161352),(400,197),(403,130855172620390),(404,20771236167982058295444023554628173828),(406,139103590449196),(407,51682885287958),(408,56629546868759),(415,106114751643692),(421,16712130662),(422,16577650790),(424,103916399665196),(426,139104060186682),(427,103366643761306),(430,9076869997054728151076),(431,17114783846),(432,132507192090726),(434,106115557187628),(437,139100906020908),(438,968391031363141734),(440,139104127393836),(441,139100905775148),(443,8855504637150434525229),(446,139104127639596),(447,7121258456904314716204),(449,1139543210835910700),(450,1139511872942653484),(451,436899197338927172),(452,66497856761725583470239788),(453,3557138473),(454,140203772993638),(456,68916667609101185566973993),(458,4685936918815998025753),(462,1139513517646127205),(463,118779396986073866154590212),(471,53198639584143957704482860),(476,132507191599206),(477,120960776315090),(485,67),(490,139104731226293),(491,199),(492,117111478624409),(494,118210990497894),(495,7121285473550719131689),(500,11953868503918762827780),(501,11953940561512800755716),(502,1139543211641413676),(503,72846488431842334396964966),(504,16711876710),(505,959369537115070508),(506,7969961829224621981798),(507,118210990227558),(508,125358017413317),(509,596756015640326151694317305952),(512,179226167279687),(513,8892321554206771380320),(514,179227241136199),(515,1148550410090709094),(516,14362935495),(517,136903493492838),(518,130856313757798),(520,1139548160853188813),(522,8892321552557503938656),(523,1085473623807074348),(525,14765695124),(531,1071974922304405606),(536,118760746066073),(537,563006585048506404),(539,1139516820946231340),(540,14610114067294798987270),(541,229),(544,1126002723327787052),(545,1824016129241743426),(546,8191322758109136601190),(547,9408965512754818695312),(548,140203706073190),(549,596756015529596146005751177361),(550,76776124683512120845123687),(551,132507056963628),(552,869297543225516076),(553,64684910749657256333484060),(554,140204444623017),(556,53332622811168),(558,12080840789),(559,454886104903131141),(561,139104261857468),(562,16980598849),(563,136903627710648),(564,1121502421899919513),(565,995414278663643272),(566,9334894772295564501136),(567,1080995317913362535),(569,9335011874132683202584),(570,1135039063399366701),(572,22542538801169),(574,869297544768987180),(575,436889300727177233),(576,9335011878531535167584),(577,2080579592),(578,990910129817165977),(579,16711876807),(580,1144036915529629793),(581,138005420974249),(583,6899897518668447449112),(584,314470925933356875981236019206),(585,1472735358306844738),(587,563017031214702669),(589,12396644407632368042000),(590,12396716465226405969936),(591,21103786615272209641261161795102646278),(592,2048768509300564448245748093591558),(594,132505178579040),(595,114912723607648),(596,132505178546272),(597,114912455172192),(599,132505178087520),(600,941321049180839977),(601,7),(602,136902151053414),(607,37783064370525570177867782),(608,65289853518002669700874341),(609,37782510914149717935235078),(610,136902687375456),(614,828761847775830060),(616,122609975935072),(617,9335178530960543547488),(618,4501446953482488004629),(620,778587062603543559840706184240307446609844237882785579012),(622,8412584560516875976762),(623,3726656680787043393541),(627,1121522214719889577),(634,1139527816331092064),(635,1139540462862295084),(636,1139543211641118764),(637,4612068860683155251206),(639,53332488224799),(641,76473819347059323438211168),(643,7969961830873889439846),(644,139100771188780),(646,131399223476272),(648,119311441764448),(650,116558434312221),(652,119311441666144),(653,136903761535072),(654,119311441272928),(655,7933059333877948137574),(657,8892199941622528745625),(658,119311307055200),(659,72845971959038166925779040),(660,122610379333728),(664,136903761928288),(665,119310501748832),(666,139103053258848),(668,95668317397088),(669,1648386740367253610),(670,9150562459341049495649),(671,68726054076475),(672,309521885785522507104397991942),(673,4169419077002918731817),(675,67626878033993),(676,4612136428973364674626),(677,563012083210649645),(678,454910294360227845),(679,139103052759068),(681,2150163224646783453100124716187652),(682,1139548160853024812),(684,8412580081103282741285),(685,1121514519011066008),(686,1004356048922353693),(687,122609909063777),(688,118761551708308),(689,75566055071195379098968215),(693,20089153110739975552431749557549849326115715661506684259450884),(696,8389353501),(701,1085498367919071276),(707,72844901795638525223673900),(708,138003474981012),(709,121504357154844),(710,121510733455456),(711,106115020169260),(713,74960079339194794539909164),(714,454910295165706245),(715,37783101209960075835547654),(716,869295894964846688),(717,121510330343520),(718,139103053652064),(719,2048763558447101491265794411118596),(720,139104395681836),(721,6678410487345971912789),(723,138553297895521),(725,136903493353568),(726,8154442781860312612961),(727,563012082606710825),(728,9298154428527721807969),(729,463926291855646756),(730,152464613262181271276534353499174926958598),(733,1085497266528395308),(735,102816484261909),(736,63173901247267539761553505),(737,869297544769175596),(738,172883715394664809134922252139825038114846),(739,12913288357382577635358),(740,13503584176538450182190),(741,140202699612256),(742,140202699120736),(743,122610379268192),(744,1572889),(746,1573016),(747,163421989345381918547839754260),(748,6789194548328386330727),(749,14765719765),(750,140204444622944),(751,62129185398829),(754,8892402629995650072620),(758,1085473625619038252),(761,122610378874976),(762,122609573568608),(763,122610110439520),(764,990910679237263456),(765,999920078052524128),(766,136903492878432),(767,12064494896574430781444),(768,999920078052130912),(769,8191345279406278180960),(770,999917878492004448),(771,136902150922342),(772,3726508042758155214883),(773,250093207523047761877972361222),(777,788218455946100833),(779,1139531116745236676),(780,140204444623000),(789,9335178522156933226537),(792,68727060865083),(793,30528955996465790372315142),(794,1144051204751097921),(795,1245249),(796,596759037401346751520895197281),(800,7584186415),(801,562996687229329437),(802,8117504251668567629920),(803,8892235973166782791776),(804,1139527817203515488),(805,136903492681824),(806,1085497266058690656),(807,120960776315028),(808,1139540461855670368),(810,136902688047200),(811,8389353557),(812,18777394204017965327564128991555141636),(813,277330608654923735874344075313),(814,14228324417),(817,1067482316921069746),(818,130298906222627),(819,110512261242976),(823,5132068665637794765178741332344929),(826,596747552015728569535827861601),(831,623997042848563074491661164631),(832,508966138030694417),(836,1393950400817108175408430378374103640238702598),(837,277331515939669833294700625964),(838,136902150922336),(840,8412471985915394564120),(841,3726634162791054221337),(842,9408807866973765705824),(843,68916667825300905917186089),(845,1026930671035523113),(846,508962288599146537),(848,139105067114709),(849,8892321554207039815776),(850,382835108740366361),(851,21762362033678585266511876),(852,19948973277232295430979588),(853,1148554810351624294),(854,16711868512),(855,140204444622932),(856,163421989345381918547571277828),(857,136905707692072),(858,1783450743219552262),(862,1148554810352246837),(864,508967237810757673),(867,1135044005563695190),(868,1517738365204692998),(869,1783483732595408962),(870,76473450380646053376155735),(871,1765436344710070278),(872,1805968741356404742),(873,445105454160789339032569204885600673611782),(875,1837526928123854914),(876,1769972933713297474),(877,1806001730732261442),(878,1751958535203815490),(879,118781131196211020866011172),(881,38084963802051399995957254),(887,7423673909982550669264804961976366),(899,237708971094869592689223008262),(911,262470491963644309505084358662),(913,215512802000902),(915,21103786612795120378584834491535310854),(917,153825742628452979832212521878988984991748),(922,1703885827184817742545188863254534),(923,38083524762336322994176006),(935,123315082738712731500363834),(941,7382818857),(943,309514328707733702128426942470),(944,262472608100382516163746594822),(950,68726725247035),(961,120960574890080),(964,277317913421027124641863434246),(966,19948788832312304915841028),(967,414379000178581529),(968,17114710238),(970,14351864145614343290884),(971,3726620644844004212742),(972,14499438098204019703812),(973,14647012050793696116740),(974,15053020599040051159106),(975,14794586003383372529668),(976,2292162374792941593433916395692038),(977,14610384323408374276162),(978,69827377856604),(979,4685981960860659916873),(982,3252489),(983,237708971094869580593655521284),(984,34155880943689476606238726),(987,2576175535202539399792578196013062),(988,158471136067117589551607054342),(991,2292182186669716159834600509743110),(992,118781610915157872095215674),(994,9334921799932521627689),(995,2550308883),(996,3252501),(997,14610114065644726231046),(1000,3252503),(1002,3350807),(1003,3219739),(1004,15089873537195483340806),(1006,30529029805961730265759748),(1007,486444291267928132),(1008,139101174472756),(1009,2028404384168011847711556643110916),(1012,3350821),(1013,3252519),(1014,3350823),(1015,105785658232683075817701406),(1017,59928551694344),(1020,3350833),(1022,7121289990348714778720),(1023,262472608100382516163746570246),(1024,277313379838514095941922979846),(1026,46733204037661),(1027,3219781),(1028,3252549),(1029,4649088468863674589225),(1030,2535524052635556007099489067450374),(1032,3252551),(1034,16118228248874171040719107805424009222),(1035,1783494180170465346),(1036,16577650814),(1037,250091091570799508456984330244),(1038,309515538334534093508253450246),(1039,262470491963644302907209203716),(1040,314468810091802611547631648774),(1043,1139527816666587289),(1044,8892402614599131562028),(1046,1139532766214004890),(1047,8892199939423304155180),(1048,1139548157228851296),(1052,8892199937772157141036),(1056,66498890031610684910018708),(1057,1867876),(1059,9335178522162772082732),(1060,277330608654923735874344075280),(1061,1753174),(1063,255046175904888487824616243209),(1065,990909029164671124),(1067,14610330273066020192322),(1068,434183),(1069,14832083003),(1071,7859218298442515480729),(1072,14794797680813739851782),(1073,2535563669437265172788473585778692),(1077,68725181423645),(1079,153824413177316021212194034775603890225158),(1080,68726255485005),(1081,29015990742849554456215576),(1082,97926090784102505085403161),(1085,37782068106716408153743366),(1086,14499519186090680950788),(1087,508960090381361169),(1089,1736788),(1091,207996898847158481117142654980),(1093,68725986992187),(1095,118780356360889134739636230),(1096,262470492258837264976979705860),(1097,77078245480417101913530385),(1098,1139516820744904852),(1099,982961267451935292378220634118),(1102,1085498366040023198),(1104,74356243276375574112968712),(1114,486444291267928137),(1115,3726625148993387438105),(1124,68727060865092),(1126,38388006913682753490141190),(1128,963856092365029399),(1129,563012082607030308),(1131,106114550341728),(1140,6913015815),(1145,869295894494970014),(1147,1026913077574344741),(1153,38385829896114489966772228),(1157,8892402629993032056876),(1159,4169419070403231686662),(1160,59380406312996),(1161,2089338279058619450603355009761284),(1162,68726255099945),(1163,563017030879158357),(1164,136903762026592),(1165,140204444131481),(1167,463926291318808617),(1168,18611342116594985533689393480256978960),(1169,17115859209287122865463229162692222982),(1170,37783064348007572041015302),(1171,9335110964320407036000),(1172,6936791021106028027912),(1176,1474612),(1178,563005485335552041),(1181,98962824978477),(1182,391842306787090457),(1187,79793273545136935488528388),(1189,1148555360443678815),(1191,50033483874333),(1192,131398552535078),(1195,508962286250303526),(1202,9076793500193768792262),(1205,46732801359901),(1212,139104126632036),(1214,1638472),(1215,17614319695326763841076423937912709126),(1216,8855464068462991482920),(1218,1139548158973976733),(1221,30831076779917153740898320),(1222,32644723754743981976821766),(1224,1416263395516071695166875080784786096824303620),(1225,8892159402078049992806),(1226,135802304028826),(1228,8892303531561588949088),(1230,2031736),(1232,4612194980716322783252),(1233,68725584339012),(1234,68726255484973),(1235,572024230268117079),(1238,9076770979995400429720),(1244,4169464120147293052964),(1245,2535551293663649809361957611143174),(1247,508929300431577105),(1248,269901457335741924980748951558),(1249,46733204037657),(1250,14124386208149332750489883382655270916),(1251,463906498498666504),(1252,72845935074565467380719792),(1255,869295894964674656),(1260,9334921795542260023320),(1263,572010484829044758),(1264,1085498365570318481),(1270,68726658211932),(1271,184663529318678545),(1275,626454486181141370240462192664),(1280,508960089374457885),(1281,486445391383642117),(1283,68725651447828),(1284,60480052568105),(1288,15089733908562725355524),(1289,8389492795),(1291,1139548160517480629),(1292,1139548160517644384),(1295,103366241173525),(1296,16980517093),(1297,572019281996062758),(1298,434196),(1302,869298094323663017),(1303,959366238378991769),(1306,55528894382121),(1308,16175112236),(1310,136905708019893),(1311,136905708019881),(1315,29140413947945),(1316,563003286043754525),(1318,959370086871015577),(1320,68727060734029),(1323,1085473624411070617),(1324,136905708019865),(1327,5071211534515746555492944578134168),(1328,139104999669869),(1330,35737349365785),(1334,436900846606229533),(1335,116010826244244),(1336,1139516820946329748),(1337,9335011874132884627609),(1338,139100771778741),(1349,136903627808952),(1353,1085498366040219817),(1357,833265447134036008),(1359,1085498367919268009),(1360,5704687645),(1362,1523770),(1364,106115422945461),(1366,833258850064269364),(1367,414379000178581533),(1368,1376296),(1369,16980418604),(1374,797230050293841964),(1378,1966192),(1379,9334921797192333541524),(1380,436895897662758932),(1382,1572928),(1383,563017030879059997),(1385,47834460618772),(1390,1139516820946329778),(1393,137455464071294),(1397,139104396026044),(1400,56631627382820),(1401,3557064724),(1402,1245208),(1406,8389361723),(1407,69827377799213),(1410,140204713017564),(1413,436896996167753753),(1416,1085498366040080493),(1422,1277980),(1425,88521223381088),(1429,136902687924377),(1430,139102986395805),(1435,136902688120985),(1440,572019282331623504),(1441,8389361715),(1443,1076461477756739720),(1444,8412399873894994190360),(1445,5704687621),(1446,454910296507981849),(1449,72845197015620544632070284),(1450,61030076817476),(1453,8523849836),(1455,508966138030858257),(1456,59380540940324),(1457,3959857188),(1458,508960090381066257),(1459,905324691983769753),(1460,905329639786094745),(1464,1139548159443738805),(1465,1148557009039663285),(1466,1139531116543770772),(1467,68727664943205),(1469,454910297178931221),(1472,56628070391844),(1473,8389492835),(1474,463910896545333273),(1475,409607),(1476,32439150157865),(1477,1697253593662491852804),(1478,67627213692964),(1480,328785314464317460),(1481,2080894),(1482,128655344099495),(1485,1085497266528592041),(1486,16980598910),(1487,382851052867067929),(1490,328785314934104084),(1493,3578997135614385790996),(1494,454914145604149268),(1495,454911396825079828),(1497,62126769381408),(1498,454910296172298260),(1499,508963389520060452),(1501,3726679198787327729684),(1502,3726679198787327926301),(1503,486444290798067748),(1505,486445391383535689),(1506,508960090381426720),(1507,3579051196402905620505),(1509,50583374045204),(1510,16846364856),(1511,53330676416541),(1512,2292179709278148300181285718179856),(1513,14966800539),(1514,66498779337617295385608200),(1517,35737148137504),(1521,1121531561441239193),(1522,60480052568134),(1523,495452590638293065),(1524,508960088569258013),(1525,62126769414176),(1530,50583239565332),(1531,414377898519330836),(1532,14362566807),(1533,9335174003719268614292),(1534,508960089106317320),(1535,55528894308372),(1537,434212),(1538,67626139820052),(1541,102264782463000),(1542,999917878962077875),(1543,68726725247027),(1544,382835107532316680),(1546,116011094679700),(1549,1112510068736827588),(1551,136903694753961),(1552,215427259165951390382534369286),(1556,68725986779165),(1558,53332018634781),(1559,8117540287062321045652),(1560,12483289211),(1566,47830433693704),(1567,102265856204840),(1571,508966136890007597),(1573,50583374045252),(1574,508963389520060457),(1575,972891882211819529),(1576,8523849820),(1577,3763523139640452431888),(1578,1220661),(1579,6778429481),(1580,508966138030923824),(1582,68727060791341),(1585,68725651447876),(1586,9334921792793481552025),(1587,463918596079820825),(1596,139654889177147),(1598,486445391383207977),(1599,96768365756455),(1600,117660227125313),(1601,130300517498972),(1604,18112780208601085385666925855263211524),(1606,572010484829167641),(1608,1523777),(1609,999920077515260000),(1610,16783268224415770290643333055552626694),(1612,4169419070954866581540),(1615,138550948364353),(1616,103366442524693),(1617,138001327235220),(1618,50583239565331),(1619,16711868600),(1621,46730989215763),(1627,436871705521192977),(1628,2576128492272046993798200480104454),(1630,1135044007644069974),(1631,454910296507842580),(1633,56631627399209),(1637,4169401056556357263389),(1640,131399223705648),(1643,4169419070954866581545),(1647,436895898602283033),(1651,18611139252880031170941630281695674372),(1653,29140078370836),(1654,1677885447),(1656,869294245227429932),(1658,572019282264498224),(1659,53332421550100),(1660,62129588445220),(1667,8187830322),(1668,3726634162791054057501),(1672,1769950940862922756),(1674,427859558866821140),(1676,5704802324),(1679,508962287860965417),(1681,32439150026777),(1682,2080579604),(1683,14905536726140376105006),(1684,184665178854596613),(1685,2271870063785038429046003443376148),(1687,74960485212607560323104916),(1689,2147688455),(1693,328785315336847385),(1698,68726255427661),(1699,59380406231075),(1702,1148557009375502556),(1708,5111763971296800061024747739488281),(1709,454889953395154949),(1712,59380809375812),(1720,103366240133141),(1721,6174711875),(1725,454892702778204165),(1727,53328394526728),(1728,55529297059885),(1729,35736879570961),(1732,314473646127099945392965550086),(1735,9076798001593969721415),(1736,1744450649112204177523799582883844),(1738,7859258841836089974932),(1741,2150158272886626212480041504374800),(1744,990910679572963476),(1745,564565947767651419570452988041),(1746,9224425999028509573298),(1749,8634067138275356352716),(1751,454910295165706265),(1752,139104396075196),(1758,495452590436966473),(1759,136905707823257),(1760,5704687641),(1761,4612194981816908029993),(1762,3578997142212260896793),(1766,1139531116745236628),(1768,2069055869455262977641776607903760),(1770,139100905971756),(1774,8412553066102185599013),(1776,9076770979996205891736),(1777,508960090515644448),(1779,65289853518002668559966306),(1782,572019281996062790),(1783,563003286043729945),(1784,4685981960860659884105),(1785,2576145827663652890332513010057222),(1786,8389533803),(1787,454892702644117542),(1788,563009333827960900),(1789,59380406329380),(1793,29139474292761),(1798,53330676359185),(1802,563003283292266521),(1803,8389402715),(1808,14499438100403311394820),(1809,982944339723124794798035222532),(1810,216195324249841672),(1816,9187446939739324203160),(1818,2080960),(1820,463918595274252313),(1821,1121502422235496605),(1825,3557007385),(1827,136903493427353),(1832,62129654865929),(1835,119989614136321549866778630),(1836,55529901039652),(1839,55529901039657),(1841,7969822189595405746312),(1842,572010485097562141),(1843,68726724927524),(1844,68726255165485),(1847,572010485097168925),(1848,6778429485),(1850,4169419074803962847252),(1851,486444290798026772),(1852,59380406329389),(1853,8389484645),(1854,454892702174224403),(1856,4612194980716792684564),(1859,58337644476375782539436084),(1860,69827377766429),(1861,954846687443263509),(1867,68916741666351189388239046),(1868,563012082607079492),(1869,103915996815404),(1875,563012082338209821),(1877,106115556941868),(1879,102816686710932),(1881,16711614590),(1883,486445391383273517),(1884,508963389520125997),(1886,1605732),(1889,463926292795432998),(1890,436900845800628241),(1891,436899746289295377),(1892,12148170810),(1893,103366442524730),(1895,3726679198787327729689),(1896,4686036006804833083421),(1897,454910297112125460),(1898,563003285439946777),(1899,16712130686),(1901,454917443333562373),(1904,436896994557108244),(1907,463926292661215268),(1908,76473671628931069391839305),(1910,139104126631980),(1911,1121506819946389657),(1912,56628405936150),(1918,68726255525965),(1921,8892199941622528811168),(1923,9187564022333042925728),(1926,103366240927802),(1928,436871705521209361),(1930,8117526766917590098068),(1931,1139543212648267964),(1932,486444290798067732),(1933,132507124736176),(1937,50583239335955),(1938,454910294360268805),(1939,414377900465627161),(1940,486444288650280980),(1943,846779546632364180),(1944,436889300727308305),(1945,139104999809212),(1948,563012082606833700),(1949,125358554259597),(1951,328789163828887577),(1952,4612194980716322562053),(1954,68726725288021),(1956,2550341651),(1957,8117414157133011845148),(1958,136903627645081),(1961,139100905971740),(1965,106115422920873),(1968,563005484933226569),(1969,563005485268770889),(1972,1139513522411446420),(1974,117108257234972),(1977,3726467505963193909283),(1978,106115020071065),(1984,119857371897885),(1985,486444288650321940),(1997,60453080175277038141374608),(1999,139104060186811),(2000,3726625153942532038681),(2001,139103053717532),(2004,564565343267803087557919940633),(2009,68914527485019968474677273),(2010,140203773485158),(2011,16845856894),(2017,972894627433259077),(2021,16710811720),(2023,1139543212849471689),(2025,55529297059881),(2026,72845935074565466910752913),(2029,563012082606710820),(2030,102258138390553),(2032,121510330073116),(2033,995357646566006816),(2037,4169459609948582846505),(2038,905319193217540233),(2044,119988581136676067179954180),(2045,116556756394081),(2047,2576168110887181895000464695066690),(2048,139104396091436),(2049,86321931657300),(2051,125357748953229),(2052,982954919004692093313122091012),(2053,436884901003075613),(2054,14361993223),(2056,14647012061240600272902),(2060,436896998315434013),(2065,68726255288365),(2072,53332622581777),(2073,563006585048506409),(2075,3579091739247999885385),(2078,8892303531561723437201),(2084,55528894341140),(2090,139102986403898),(2091,995354898055471177),(2092,1572991),(2094,463926292795433001),(2095,79791760641907464358526992),(2098,1139548157295591468),(2102,436900846605951005),(2105,454910295165779973),(2106,436899744678412305),(2107,5704687635),(2109,99516071190556),(2111,9298280510620221227080),(2112,116558433640501),(2115,454916894383251476),(2123,139100570427450),(2126,1040449),(2131,454910297112158237),(2132,508967237810921517),(2134,1139548159980765381),(2135,3221561351),(2136,7248584771),(2139,3800484189480675614761),(2140,16980516964),(2141,1523839),(2142,139100570427519),(2148,16040419373),(2149,172882219790023423524014902707826425200646),(2150,62126769283089),(2151,92366560567303),(2152,17044376592404),(2156,139103053717600),(2158,463926290513526825),(2160,14647039075689861029892),(2162,15301369892),(2163,12483289155),(2164,68916741670850389626757268),(2165,35736879603729),(2166,454903699236519941),(2167,117110136283164),(2171,5369307143),(2174,136903627808920),(2177,68726725288027),(2181,76473782584190963812049080),(2182,1085473625686343849),(2183,851283138406875164),(2185,1139548158973935712),(2191,139102986444987),(2192,103916399665180),(2193,2080833),(2197,140204511518816),(2199,50583642480660),(2201,436896998315237401),(2204,140203907399782),(2208,562997787881611289),(2210,508960088569225245),(2212,4612194980717128228884),(2213,68727060865116),(2214,563012082607071317),(2215,508966138030661649),(2217,237708970688924122330341507078),(2221,85765866823705),(2222,1139548160852983852),(2224,83568588398642),(2225,106113677860892),(2226,139101174472732),(2229,83566843568157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f2209c6ab0c31 0x1abc1068ee70062 0x104e35e88430826 0x45741b98bbd118d) (w 0x104c47a8c030426 0x210c09e875108aa 0x1abc01885dd0d7a 0xc448d89308063)) (q (w 0x2f8c44140318c32 0x104e0188b92827b 0x38d222ac5230785 0x6bc4e745238062) (w 0x177601891228a6f 0x18661cc83971039 0x192355c68d0a45 0x25f4133834702fe))) (q (q (w 0x32845d7417f9106 0xdec0bf88fb11ea 0x5fe1a388831e9a 0x2a9400f896b11a9) (w 0x2ac485b89b7074a 0xc40bf893105fa 0x148c441834700ca 0xe943b184dc82ff)) (q (w 0xc4370817f13e6 0x5fe2918e470a46 0x137617e88f7062d 0x11f422a83631262) (w 0x4f2357c523068e 0x181a35eced7122e 0x26d4363890720ba 0x4f41f086428c0f)))) (q (q (q (w 0xe9476b89b711ce 0xc43038d811d56 0x1abc552817f0a46 0x1a141d286bc827b) (w 0x99c63c86078e86 0x1aac018813d1262 0x1abc552817f0a46 0x190e1d289f2827b)) (q (w 0x1abc5528031027a 0x181e3038266827b 0x360435ec2ed0781 0x31e41a386071262) (w 0x1abc552813d0c86 0xc4355852302fe 0x4f459b8e34827b 0x2d1c31c413d8062))) (q (q (w 0xd241e381251326 0x307c28d82f3166e 0x2b341798469027a 0xc409e8b930736) (w 0x4f61b18454824b 0x1ccc7238ffb1dad 0x2c1a387390a36 0xc471a81251442)) (q (w 0x1e8c77e8816824b 0x7e00f90ba82ff 0x616653818500c9 0x3acc00f839511b5) (w 0xd262ee8acd00ca 0x220c89990bd13d1 0x2dc21a4c3491d66 0x14ac4da8bfb09ca))))) (q (q (q (q (w 0x1ccc39c87170e26 0x6142ee8acd0692 0xe560c2897c8693 0x14ac234cdaf1105) (w 0xd2449883950e72 0xd24233897c8693 0x49457a4185830a 0x4940c28af48693)) (q (w 0xe560679048830b 0xe542aa848b1561 0x2ac21cac5dd159a 0x24c41bd910d030a) (w 0x6142ee8acd072a 0xaec65e43958692 0x17745668395120e 0x36f215dc349030a))) (q (q (w 0xbcc33f89b50cea 0x2a2c0c2890713d2 0xaec44180650c1a 0x11321cac5dd159a) (w 0x10442e083c70c26 0xbcc245852b130a 0x1940928031183e 0x2ac4208c5dd159a)) (q (w 0x61415d83951106 0x23fc350910a830b 0x25e431386968577 0x2a2c032812509c6) (w 0x61420882bb0dc2 0x37144d743958a56 0x10ec57a89310196 0x25e4566877f06f6)))) (q (q (q (w 0x133c092852b072a 0x104415d86e10bba 0x277a15dc739030a 0x14ac07c89b507fe) (w 0xaec46189e90e72 0x19475981251516 0x329c64689e88577 0x220c75981251186)) (q (w 0x6160c290b90576 0x26bc4f18c671105 0x307c32a86ad1232 0x19409288bd11fe) (w 0x27a215dc5dd159a 0x288446189b518ce 0x329c39c89191106 0x195409280651086))) (q (q (w 0xde47834395830a 0x1a4c0ec89310823 0x230c4f488e5120e 0x24644418263024a) (w 0xdec3498930889b 0xe043fe44e39dd2 0xbcc39984e311b6 0x24644418263072a)) (q (w 0x61457a85dd159a 0xe542268ab1024a 0x1942ee8acd030a 0x99c1048b84889b) (w 0x2bd403288b71262 0x11341ca84e3824a 0x11360c289191106 0x61448c84e31105)))))) (q (q (q (q (q (w 0x3245d744e3872a 0x24c2272c8c313d2 0x3b9c2e0c21315ba 0x122c39985550e2e) (w 0x122e03285dd159a 0x3242458baf11f5 0x113427184e515ea 0x49448c82631106)) (q (w 0x25f439c8395030a 0x1ff20c2c1850caa 0x177456682ed1d56 0x19541308184872b) (w 0x25f439c852b1106 0x320c314444d9d66 0x3acc39e81250722 0x6142c18065089a))) (q (q (w 0x18a43348ace8917 0x3acc39e848b0576 0xaee39c8263030a 0x122e2738e3b118d) (w 0x237c47f81d90821 0x103c2ee8acd0916 0x38ec2294411889a 0x113420781250822)) (q (w 0x1c5c032873904c6 0x177456689310e66 0x236a15dcdc10576 0x24c40678baf021e) (w 0x98c0c28267072a 0x113415d83e10e72 0x43c34281b8821f 0x43e0c2844d0576)))) (q (q (q (w 0x43e08785ab1105 0x1774566801f1d65 0xffc07c89de803f 0x113400f8e8911b6) (w 0x329c7598185021e 0x14200fc34900ca 0x14609280310a62 0x43e09280310c69)) (q (w 0x2dc0638079118d 0xe2c6e08883144a 0xd1435683490062 0x24c400f810f159a) (w 0x7c0878acd0676 0xd1431a8acc80f3 0x43e00f81250062 0x114a0c2c1d9082d))) (q (q (w 0x148c09281851c06 0x24c4106864b0692 0x156c1c8807904ce 0x24c434d81250c96) (w 0x43c558807904ce 0x3e40cc83348373 0x10244d782fd1c72 0x24c40dc810f1f52)) (q (w 0x6661a4807904ce 0x220c0cc88b712f9 0x1e413389310372 0x1a4c47a41998692) (w 0x43c7d4819911fe 0x99c49881b91106 0x11a20ccc34900f2 0x1e413389310372))))) (q (q (q (q (w 0x61446f42bb8692 0x220c15d82fd12d6 0x99c49885230372 0x12dc7d0418580f2) (w 0x1e413389310692 0xfc40388de11106 0x98c39281b9024a 0x61447a88ff0332)) (q (w 0x1e451c4185821e 0x121c0284079830a 0x14603c8531021e 0x14602884c500f1) (w 0xf1203cc09d003d 0xbb45528eab08a2 0xcec5508930813b 0x104a087c883003e))) (q (q (w 0x245a0c2caa5074a 0x220c0188b930e7a 0x16846ac419980a2 0xcec4988349030a) (w 0x1e46758079003e 0xcec4988349019e 0x6647e58883003e 0x4844f841b98cd2)) (q (w 0xf6c2b28205223e 0x36bc5698f270636 0x19a40cc81b90972 0x33c0c2807905fa) (w 0xd2400f833b1262 0xa441e241219106 0x2bcc1b3820505da 0x220c1a480cf0242)))) (q (q (q (w 0x7c19d893100f2 0xda45754121830a 0x66476a88e48333 0x7c19d89311106) (w 0x494451818500a2 0x228c7d9810f0242 0x494441810f0242 0x1e400f833b1262)) (q (w 0x1e4778840a821f 0x7c19d8931021e 0xd2c02088a08243 0x48422988d50812) (w 0x24c445188df11a2 0x7c87e80790676 0x278a090c10f024a 0x1440638b0b17fe))) (q (q (w 0xcec498812521fa 0x2bd403c810f003e 0x14621d81250242 0x24c417e8a4700f1) (w 0x27200fc01f0676 0x2e4c028801f074a 0x57200fc5230062 0x8ac22f40318312)) (q (w 0x6342e340519226 0x27617686fa80f3 0x37743528c9500a1 0x24ac434895905fa) (w 0x8e4084834f0b86 0x1fd2087c22b0272 0xd416b811f1c42 0x91423c82430042))))))) (q (q (q (q (q (q (w 0x86115813904be 0x3e427e818f109d 0xd412087e3021a 0xc1c3878f490272) (w 0xd6115870d0c7e 0x1e2420080f91e21 0x35fc123829d0da6 0x1c34183863f006a)) (q (w 0xd61158f490272 0x1cdc0cf85b701c1 0x62c15283c50f22 0x8ac1d88035066a) (w 0x330c44640358d6e 0xa2c01a4027804e 0x7c370810f0626 0x143ad82ed1726))) (q (q (w 0x2141544035804e 0xa743c487011e36 0x103c0208f3f1afe 0x38635b822b0dc2) (w 0x9c07080350041 0xbb41d886e10eb6 0x108c212831e8043 0xd60be84070892)) (q (w 0x386712819f082d 0xd6176803512f9 0xa6c0cf8d330f11 0x1b8407084172062) (w 0x37bc58e8d7f0762 0x1040be87910b6e 0x28e45c98021006a 0x2ac419b83848043)))) (q (q (q (w 0x375409d8778806b 0x7c4ce40e1a002 0x43e17285c2821b 0x1c7a08fc51b0e61) (w 0x8fc33586790906 0x8a43788b41059a 0x1afc511849100b6 0x1d6c4dc8b6080b7)) (q (w 0x49605b8f2e8243 0x1932025c04b034d 0xdbc4fb413985d2 0xe6438f413b867a) (w 0x1d603a8d2682bb 0x3fac62c82a50ca6 0x4fc10e41858596 0x62e6508f188313))) (q (q (w 0x18da0ccc4c70a3d 0x3c520dcc17301c6 0x360c354421d87b6 0xe5c0fd820b0e6a) (w 0x2894601822b1de2 0x115c2dc889083f7 0x17b2105c5f10bd6 0x2a6c475422991ae)) (q (w 0x2a9211fc3b10686 0x3dd458e42639fa6 0x3862d080e08523 0x3aa15dc1d91639) (w 0x33da16bc39d20ae 0x166c58e431381aa 0xe5c0438bc4863f 0x385c36c85490693))))) (q (q (q (q (w 0x15d47a2867d0cda 0x3d1433b84be86df 0x19e43ce85528723 0xe6435a43958cd6) (w 0xe545af864107e3 0x19641018e571422 0xe5617e907300da 0x20521f8ce5707e1)) (q (w 0xbf418b8399072e 0x10462908430880f 0x104e0dd8e510231 0x105e0dd8e511821) (w 0x1aa408ac6a70229 0x1efc1018641082e 0xbf418d8d7b0f42 0x126402344178526))) (q (q (w 0x20d42b587ab0fde 0x105c72b87990f3e 0x3cc58582930406 0x6c408c801100fe) (w 0x1a9a03fc2fd0636 0x19040d684259ca2 0xd1408741ada1a2 0x11267558b1c8863)) (q (w 0xf22226c01f1589 0x1a22228c2e504ea 0x2c8c58e44538cfa 0x1c441cf880e88bf) (w 0x18346f682730802 0x42c430f82170406 0x269c3068bc316c2 0xe7485d42738d7e)))) (q (q (q (w 0x3d34442427384e6 0x1afc4d3827310da 0x86c33742738736 0x2d842e08f750e36) (w 0x99c566837b0cf6 0xe6c13989310682 0xd1c23e4273899e 0x167c5bd84d88683)) (q (w 0xbf45ff90730186 0x185a1cec14f0736 0x27044c6439f8642 0x120e856842a88f3) (w 0xed42b881f31019 0x44e45c941f38732 0x166c29283ba890f 0x122e83b84068777))) (q (q (w 0x2c1ba82df159a 0x24c425983cb10f6 0xfc21bac2fb061e 0x224c18b9077072e) (w 0xb7c5628843159a 0xf2c190915d065a 0xdbc25f42df8966 0x544566436f8722)) (q (w 0xbec16f800b06de 0xc3c498871b0e2e 0xdd415884b30796 0x2e4c0a8905885bf) (w 0x1d8216fc37505be 0x18bc4218efd0ebe 0x1dac3b7873f0cd2 0xf2c1908ec71c2e)))))) (q (q (q (q (q (w 0x317456243758966 0xd9c1a18f0302a2 0x15941ba8acd03a2 0x365420d807712fa) (w 0x8e416f88832006 0x546190871d029e 0x1bc437582b908a5 0x63c2dc87930d6e)) (q (w 0x2b1424a85e70b6e 0x212c0068b930106 0x13b44be85650a2e 0x400c6ca841b00ee) (w 0x1c6c38b814f1106 0x12cc1e583210e3a 0xeba03bc1511562 0xec4082887b0506))) (q (q (w 0x1b8401682ac820b 0xb65c982f707ae 0x25e46a380670739 0x2b142d082050ef2) (w 0x12cc1e58b93005a 0xf7c668402d86ce 0xb40418ac50f16 0xf2c25981050016)) (q (w 0x1c6c38b810914c2 0x2c1b381511562 0x12cc0e88077020a 0xbec18789310796) (w 0xbec62b812a805b 0x2ac418789310642 0x7ec0c2407782a2 0x25f42b28ec70732)))) (q (q (q (w 0x220c8018d950836 0x12cc1e58321029e 0x83419688428107 0xe643c6412b8642) (w 0xc6c12180d70186 0xdbc449800b0256 0x1c6c38b87810106 0xb2c25983cb0e3a)) (q (w 0x2b3403b8ac5148e 0xbec1878931005a 0x2b3489181511562 0x315c421402d805a) (w 0x2c1c5826b00ef 0x165a041c30f1262 0x7c56284b30796 0x400c29784ec8257))) (q (q (w 0x20a0a8c3211106 0x54418789310256 0x20e38e802d133a 0x1aca095c3470785) (w 0x1c5c016899d0106 0xb438b811e805b 0x5e40a284468107 0x2dc15885650712)) (q (w 0x2b1418c84fb124a 0xf2c38d871705f6 0xc3c4988b230966 0xb438e83bb1106) (w 0x218c1018ebc823f 0x35c6018a511bea 0xc8417d811f0632 0xc3c49884b30796))))) (q (q (q (q (w 0xb438e83bb1106 0x47c418800a823f 0x2cb208fc02d0e36 0x5460a7800b0b16) (w 0x12cc1e582fb0209 0x1c741dd88831646 0xb40a8830f1262 0x2e4c82c8083133a)) (q (w 0x3f4498402d823e 0x33c60783188107 0x416557893081fb 0x27a08fc6991085) (w 0x54631b8ab107ae 0x25f403e8bc31105 0x40043348c7d02a2 0x1f65668271023e))) (q (q (w 0x4dc498411f960a 0x47c2c587791542 0x28644418acd0ec6 0x212a03ec75100fa) (w 0x162c4418105820a 0x41208fc7630aca 0x15942c588832256 0x1d8c50c8b73160a)) (q (w 0x47a082c07d0ea2 0x77c34a83c30672 0xb743ba90d900fa 0x2fd209bc10507ae) (w 0x7044be41858192 0x5dc09881c91096 0x61449881871562 0x220c3b1858b0aca)))) (q (q (q (w 0x2bd425983cb21b2 0x1f43708979026e 0x4de08290010cd2 0x2dc44bc8e791261) (w 0x4143349001026e 0x1f6370875100fa 0x41686c85251b55 0x25f425485330855)) (q (w 0x40043348213177e 0xc841eb86e112f2 0x42c34f81051106 0x76488980e88217) (w 0xc8c44a80290e36 0x24c419b82f306f6 0x2d8463e82131562 0x1b844bc90010cd2))) (q (q (w 0x3ac85d41378216 0xfec4254185a1b2 0x220c5df8c2112fa 0x24447388931030a) (w 0x400434c86690412 0x1b844bc84b30796 0x2e4c0858af5026e 0x14c4c9418580fa)) (q (w 0xa432388d703c2 0x24c2029c2f3066e 0x2ac402981c19ce2 0x25e40858137030a) (w 0x220a029c6e12002 0x42e0828c6502de 0x210c09bc0c91759 0x15942c590d91106)))))))) (q (q (q (q (q (q (q (w 0x25f43b1877f15d6 0x2a920b7c2f30c9a 0x5bc1b4838122b6 0xbcc029810b15ea) (w 0x2d8a085cab11262 0x12945cd88ed11ee 0x14c328836907da 0x5be085859d0876)) (q (w 0x12940b78b9b11d5 0x3a2085c0530216 0xcdc014832503be 0x14d486c8ab105e6) (w 0xdec3bc877f0e36 0x4ca014c0530216 0x1c3c56389310f8a 0x2bd407480c909b6))) (q (q (w 0x162c29a85650052 0x42e86c88830ec6 0x147409781010a6d 0x436429a80ed023e) (w 0x42c56e80ed83be 0x24c4076916a8203 0x3e7c3bc8aa506f6 0x1d8c2c581010e36)) (q (w 0x2d8c49840ed80a6 0xda41bd8209154a 0x10ec1f6877f1086 0x3b6014805301da) (w 0xa2080d0d91105 0x14c1aa410b9712 0x3545ff410b8216 0x4040b7c843025f)))) (q (q (q (w 0x42c1f6843b0b16 0x24c2014c0290ec6 0x3a4651410181c2 0x24c41bd83390ef2) (w 0x1dfa074c53521b2 0x3b401480e90fc2 0x19cc310402980a6 0xbcc32640538c1e)) (q (w 0x14d41c08f1681d3 0x42e1d2892a81db 0x42a0c2c3a512a5 0x1a3c3a98a171542) (w 0x1f45c98b1d030a 0xda434787531432 0x416401480ed1b62 0xa610d807d1726))) (q (q (w 0x1f612d825d103d 0x3b606480c7126d 0x25da0c2c34511e5 0x235c0b2417b82f6) (w 0x2e5404841c982be 0x4ca0e8c37f05ca 0xa44da41d986c6 0x816364849c83f7)) (q (w 0x1c7a09ec3390279 0x2c7212dc761056e 0x159c02a425d899a 0x45c2468c4e80ab) (w 0xfd42db80ef0bde 0x144c26380af07ba 0x1d0c17f8d0684d7 0x115c22d862484e3))))) (q (q (q (q (w 0x90612089288507 0x2c72156c15f06b1 0x62434542b18562 0x11846b982cb057a) (w 0x12fa16fc57518c6 0x2e1c2ba8d730692 0x24c418b861d0a92 0x2d0c39f84610db2)) (q (w 0x1dac70b8f4518c6 0xbee44185751ae6 0xbfe26f878d20bd 0x210a196c37322b9) (w 0x80c0ff83499566 0x1f020ffc301062e 0xcb440a81bd087e 0x11946168b1d0186))) (q (q (w 0x154451291230f02 0x6f617e818f0e22 0x2054419817509f1 0x12ec25c84bd0b8e) (w 0x1e046168b1d07a2 0x11941964175a246 0xcb483b8814865b 0x300c0ba81bd07a6)) (q (w 0x63c17e8b87072e 0x7fc1c78c2d163a 0x2e1c20341759106 0x41dc2f18d7305fa) (w 0x3ec05a41bd97d6 0x30c2b385c70282 0x1f5c4478837097a 0x1ad436786d10f36)))) (q (q (q (w 0x187457940b585fa 0x2d443f8b5f09ae 0x30b41ca9073072e 0x211a05ac2fd031e) (w 0x2d41a440fb86e6 0x2d644191230f02 0xcb6156838908d9 0x252401680b70aca)) (q (w 0x2d44578d191ae6 0x6f41b982fd170e 0x4fc0ff8175158a 0xbec1c78c2d163a) (w 0x2c441893108ca 0xbec00540b585f6 0x3ec1ca8ac482eb 0x2c742b284d709f2))) (q (q (w 0x3ee4418465185a 0xb61b9802d0659 0x25220decc031261 0x159401681ff871e) (w 0x22bc68c8d73016e 0x11946168b1d027e 0x3ec512402d9106 0x5d401682fd170e)) (q (w 0xe5c04340fb9262 0xfaa0f4c1e9111e 0x3fc81b8c4b08ae 0x1ad440387d11cae) (w 0x2d2c0f48397010e 0x50c09f82fd170e 0x17ac0d58ca50bce 0x5d405a802d01f6)))))) (q (q (q (q (q (w 0xb60de88831262 0x2d644188590915 0xe5c1c787d90e9d 0x341c6a68ac517d6) (w 0x35cc4c783150aca 0x2d421e843f1a32 0x6f4016821310b2 0x24c40ba91230f02)) (q (w 0x207a016c88305f6 0x96a05ac0d1017e 0x22fa07dcefd1c2e 0x2e4a0a1c8c1003e) (w 0x252c5c941ab8b96 0x39ec1cc80fa83d3 0x96e6ea893081f7 0x1bcc0d183e50e0d))) (q (q (w 0xb145f58bc30c3e 0x47a17dc60d0cf6 0x2b12196c77b2226 0x436408f43498052) (w 0xcbe07c832e823f 0x26721aac41112dd 0x8c00a436f84ce 0xc2e1858608802b)) (q (w 0x26b2127c2ed049d 0x4c44343758e2e 0x37614580dc86ff 0x7d21c0c4bb070d) (w 0x14cc293438784ea 0xe461e688908713 0x7ba09dc3530275 0x99c2c941ef853a)))) (q (q (q (w 0xd4e3068a02853b 0x154a17ac2f50895 0x14e402543959ae6 0x82e1e6820a8097) (w 0x2e4a1cec7591725 0x5f45c9435f86be 0xebe36a8b9282fb 0x2e4a1c6c38d1725)) (q (w 0x17345c943bb9f6a 0xfae3c88b9287a3 0x2c721f6c7810911 0x51458e416382c6) (w 0xfc62d48b1c828b 0x2c721fac5a51639 0xde458e406180c2 0xd9e1b38b1c86f3))) (q (q (w 0x2c720e7c1cf1639 0x5b458e41d583aa 0x17e02f8b1c82db 0x2c720e3c1c71639) (w 0xdcc58e41d783ae 0x101e74d8b1c86e7 0x5220bcc1791639 0x53c0314149829e)) (q (w 0x10ae0a785b080c7 0x792223c14f0b59 0x53c0f141e5829e 0x78e1e98618829f) (w 0x5f20d6c0c70359 0xa3a1e9c6b717ce 0x17c053444b875e 0x75c02684ab08a7))))) (q (q (q (q (w 0x35c180881e809b 0xfb20ebc31d062e 0x116e28583ed8336 0x11967b6831f09e1) (w 0x1112236cfb7051d 0x1e6a244c5b701de 0x2f44412818301e2 0x1a746a382830936)) (q (w 0x19ec64c82c112ae 0x3c610481f91e4a 0x2b320c1c5210245 0x45943bf4283a23e) (w 0x1dfa245c5650aee 0x1a7c5de916507e2 0x26c15443f18052 0x84c8008383052a))) (q (q (w 0x2ac48b282f30c66 0x12cc1e5860b177a 0x10ec421802907e2 0x26e4be89311106) (w 0x2eb4154c0b71945 0xe0e1bd8a170916 0xfc610488951561 0x19a473b8625016e)) (q (w 0x210c4be83e10706 0xa404d80e11106 0x458c1e4409b8876 0x2562248c3430707) (w 0x390c45e80a1074a 0xec406588ff0876 0x26c26787630dc2 0x2861c58e710876)))) (q (q (q (w 0x28605085a12175 0x3e7c85d40cb8fc2 0xb8c1d28ec88717 0xb8e3b8800d1096) (w 0x2e9455882f31459 0x2dc877821f0362 0xe2c4be82e30836 0x32c4988029021a)) (q (w 0x1e1a04dc09b0142 0xfb405740a18d9a 0x3442540af8332 0xf120ccc0290197) (w 0x69c081850f032a 0x8d401782f30822 0xd3420683f70772 0xf5c190899d0332))) (q (q (w 0xbe04d801f05ba 0x40e55288051261 0x201449c419993b6 0x66400689d312aa) (w 0x87e11a82848333 0x2a9211ac7e1005d 0x45941b48235100a 0x179a11ac883005e)) (q (w 0x2bc2b2884b0d9a 0xa404d82350b22 0x1d240504285891a 0x1be4552884b0d6e) (w 0x8d42c880af050a 0xda404d80290eea 0x3f4c49840a1805e 0x2be5528ab11086))))))) (q (q (q (q (q (q (w 0xbc1bd83691736 0x174c52f42358876 0x69c29e834d0996 0xdec21d80ae850b) (w 0xc42171c02f06d2 0x2da429e8285069a 0xa400f8e9705ea 0x28421d837b06d2)) (q (w 0x1dcc34f83b906c2 0xb8c11a86f7005e 0xf740cc42858136 0x26c014801f050a) (w 0xbc1bd916506d2 0xa400b810c850b 0x300c0638b48802f 0x9d400b82fd0632))) (q (q (w 0x10ec017837b22ca 0x36aa171c09b06da 0x28404d852d073e 0xa1411a869f06c2) (w 0x8d4073841a846b 0xbc1bd9165050a 0x14b407342358142 0x1ddc3aa85891b56)) (q (w 0x39c081888281cf 0xd8411a84a30dea 0xda48b2837b0142 0x158a073c09b005e) (w 0x174c22241038336 0xa400f8198846b 0xbc1bd916506d2 0x5e26e8016850b)))) (q (q (q (w 0x10ec017837b04ea 0xb8a1b0c09b046a 0x108c30b42e394ae 0xb8c1b0439f8842) (w 0x8d604d8235050a 0x8d426484cb0509 0x20b42658198846b 0x8d40cd81970206)) (q (w 0x45941b48029003e 0x1d54050802f06f6 0x40e26e810a8143 0x40c11984270331) (w 0x5a081c029003e 0xe7c1938233081a 0x278438081a70206 0xda404d80a1035e))) (q (q (w 0xbc1bd916504ea 0x7aa00bc0e70876 0x1a3c0868311001a 0x2ba050c0290ee6) (w 0x3f3c00b80a1153e 0xda41bd843b01ce 0x74a00bc09b005e 0x5c017c17d06be)) (q (w 0x2861d783ea8137 0x43a2057c4a91525 0xde41e440e781c6 0x28240be41038576) (w 0x1adc09f839b114a 0x65e2b2876e8217 0x149407182dd0ac1 0x66e014800a8333))))) (q (q (q (q (w 0x241c4f881311369 0x8ce1af828e83d7 0x2862f980a111ad 0x39211ac36f1261) (w 0xa1a072c4d11032 0x2772142c4d11032 0xb8e4da89f1116a 0x65a193c1731299)) (q (w 0x65e014800b0cd2 0x6ba1b0c4d107d5 0x1c0a1cfc3eb07a2 0x401c7a543b9832e) (w 0x101c18f8c2e8793 0xf6428343eda1de 0xdf426943d98a26 0x115c1c843f78ea6))) (q (q (w 0x108e1e484648843 0x2f92213c17d051d 0x37543bd443b8802 0xe3c4ae44458e36) (w 0x12762688ae288af 0xa7a23ac19708e9 0xc2c0fc85d71c46 0x1db214fc2090742)) (q (w 0x210c764800b0d0a 0x216c764430b8aca 0x7f412244a38016 0xec079879f0446) (w 0x1e3201dc6d11e22 0x3e4122829921da 0x3de02080f301ee 0xff435b8be502f9)))) (q (q (q (w 0x129626880e507d6 0xed46f190311001 0x12fe02b88c28977 0x3fa262c1b10bd5) (w 0x203c4098d110faa 0x1c3430a8d908993 0x3c26484010c7e 0x69a007c22b0f8e)) (q (w 0x5141ad44c980be 0x3edc15641458562 0x132e7db8144855b 0x1cfc23082df0ec1) (w 0x15d40378f4518c6 0x4484195406f8cae 0x68c13d871e85bf 0xe5c3a0873f0366))) (q (q (w 0x7ce2c1876b03e6 0x235a0f0c1e105e1 0x9ee1e083c305b6 0xf0216dc1d5034d) (w 0xbc61e181c7067e 0x1861fa80611e95 0xfac14788190abd 0x7541e243f59f6e)) (q (w 0xab4265833f034e 0xf22230c379061e 0xfb418f8f1504a6 0xc3c15643c9a1de) (w 0x2b8c155835e87db 0x13367db83eb06b2 0x134e35b875b02f9 0x135e1e285f50dfd)))))) (q (q (q (q (q (w 0x1c7c40f80f31e21 0x13761d5878889b3 0x14da123c78d048e 0xf0a271c3eb07a2) (w 0x72c0a444e5a2c6 0xf4419f41498c02 0x3b5c57183c50397 0x14947b6842289cf)) (q (w 0x2f4c3014423863e 0x11248b1812a89e3 0xd5c0b180908257 0x3d2a0b1c1a702be) (w 0x58a27cc05f0b4e 0xfe20b1c1d5038e 0x9ba1fcc4150d46 0xe22137ced7068a))) (q (q (w 0xc844cc438987a2 0x65c2fd4415809e 0x142e2c689c88a0f 0xed2225cfb70895) (w 0x328c147450f90e6 0x146e2698bc306be 0x180409684d117f1 0xab42648f4a825b)) (q (w 0xf8446444c98996 0x147642185af1266 0x147e1f684cb034d 0x1bb41af86b703a5) (w 0x74e33b82cb1786 0x41ec0e9838f064d 0x24c20e9c8430a3a 0xc9e56288430b5e)))) (q (q (q (w 0x271a28ed07b02e5 0x20fc24d85c91ca2 0x1d041cb86d91046 0x37e44f6876707ca) (w 0x19dc37986ed2162 0x13c40bc45218596 0x123428e85210aca 0x103c33b82cb0de6)) (q (w 0x117c299907b080e 0x147e203851e89e3 0x2b140e984f1064d 0x24ca0e9c843159a) (w 0x24c2193cc03177e 0xc9e4218327041a 0xca411087650729 0x7f449788651266))) (q (q (w 0x83430e861b041e 0xc9c3418671037a 0xfb410f41bd9086 0x87e0be835f080e) (w 0x87c5df8a131299 0x29428f421f96c2 0xb240f140a5861e 0x188c3868b870a1e)) (q (w 0xe3c4a641e387c2 0x134c05281e30593 0xbbc38140a59086 0x78e187851f095e) (w 0x210c10f86690149 0x1c02052c1bd0212 0xc3c28f84af05de 0x87c28d894c843f))))) (q (q (q (q (w 0x101c42184d31426 0x8840ff8328843f 0x19c480683950eca 0x134c14282c90d06) (w 0x19a430e861b03c6 0x83c0fe8ca3043e 0x6f483d8407014a 0x114c0d340a59086)) (q (w 0x8442f283af1fda 0x17e4302819707a2 0x74c05285330952 0x862052cacd08be) (w 0x184425086dd0fca 0x26840decd610032 0x2b144c08bbf1d32 0xf844d1885d11e2))) (q (q (w 0x6f430f41d39086 0x6f61f08f190c4a 0x23ac72c806d1cad 0x30fa0ffc85d11e2) (w 0x19c436581ff03c6 0x268c0e981bd0cd2 0x210c47a83e11a8a 0x29442e88f1159a)) (q (w 0x15fc39f886283a7 0x80c10b876f0ed2 0x23c447581e39fb6 0x147461f41ff90ba) (w 0x544562898103fe 0x2b3442180a503a6 0xc7c22f83f8814b 0x2b120e9c52508ca)))) (q (q (q (w 0x11941ed81d31192 0x294441852503a7 0xaf428740a59086 0x2b340528ab10412) (w 0x408a052c8430212 0xdcc3bd41ff87c2 0x1dea10fcb9d0a9e 0x360455242219ea6)) (q (w 0xb2633c8394850b 0x9243798e510f5d 0xb2c31283e507ce 0x29410f800a864f) (w 0x210c33d81ea843f 0x7ac207832683d7 0x210c33d82090212 0x2944bb89f90a86))) (q (q (w 0x8ca0f5c843043e 0x2b348548b610d6e 0x210c1048ac50cf6 0x66c10f81eb173a) (w 0x177c47541eb814a 0xa42a78ac50442 0x87c0f58907173a 0x2962ea8843014a)) (q (w 0xe220f5c5330805 0xf5c07240818102 0x1ac04786ee843f 0x1ae3d5883f008a) (w 0x24c2110c5832295 0x5be44180a502de 0x25f2193cb9d15c5 0x1dba1c4c5831ec2))))))))) (q (q (q (q (q (q (q (q (w 0x2260be80890cd2 0xff42168f3b16a5 0x14e431d8fed034e 0x8442f286b7075e) (w 0x18343b786690d0a 0x14cc25480810112 0x160c1108ac50712 0x2264218883014a)) (q (w 0x34244f482d71901 0x846421897d1766 0x16dc82f822b1315 0xd443e584cd0f5a) (w 0x1b8464f8397061e 0xed40d9889b0596 0x103c09f89e90972 0x347c5c542d78596))) (q (q (w 0xed40d981a31a8e 0x312c5e583e70182 0x1dec33485651096 0xb5c5ce8dd50ef2) (w 0x30616588430422 0xa3c5e58b9d13d1 0x2ecc140815702a6 0x42a45b086b706be)) (q (w 0x210c06082090cf6 0x3edc64f40c18596 0x134440c8ae302a7 0x30440c84d1064e) (w 0x55e1a4800a8183 0x2b3405280890182 0x4fc57a816f1106 0xd7a044cacd1106)))) (q (q (q (w 0xe5c14781c50eb6 0x30687583b50346 0x379a0b7c02b1085 0x19dc5bb870505ba) (w 0x1c6434184c08367 0x68c1cb80c10e3e 0xe3c1da894910d2 0x30673d857121d6)) (q (w 0x1c7a0d1c58510e1 0xe641c7894910d2 0x134c06082b70346 0x15c473d83f308ae) (w 0x6cc071891521d6 0x210c0b780e30a4a 0x3060448acd014a 0x1f2a0c9cfb70325))) (q (q (w 0x40446fb83b50542 0x6ce1658943133e 0x4364889862b04b5 0x150c86781b3173a) (w 0x2240528157099e 0x6644218acd0182 0x22656686370112 0xdda052c3d10c09)) (q (w 0x39ec36540c184d2 0x300c05f8e570ae2 0x2ac20d9ca250346 0x2a6c19540898112) (w 0xc3c28f41c5a0f6 0x96e0be857a8423 0x522140c1ab15c5 0x2b8a0a4d0d90a4a))))) (q (q (q (q (w 0xa8626888191f6e 0x78a15bc0811139 0x24c433b90b110b2 0xb5e19e825c83c7) (w 0x1da472b857f102d 0x41dc8588dfb0ede 0xe262da8c02864f 0x25ec1c44395930e)) (q (w 0x4e412d83950dc6 0x195c19386690d06 0x2b1442c90771cf6 0x132c15681a68273) (w 0x4e449842ad8562 0x19320f1c2d703c6 0x4e43b789330cd2 0x452c56282e91ec2))) (q (q (w 0x328209cc1e30b06 0xe3c4a68a0706a2 0xcf41108ac502ce 0x78c2c18f610272) (w 0x70c286828e8273 0xb3c15683b50e2e 0xe647db86b5010a 0x257c0618e57072e)) (q (w 0x4fc1c783191806 0x59e17e899f1136 0x26d41e9844f0af5 0x59c56281510387) (w 0x54611c82d71286 0x26344a7866b02b9 0x433425c90a707c2 0xf44266415d872e)))) (q (q (q (w 0xd4418783ed0096 0xcf40ae897d193e 0x226c37087b11286 0x1932025c151133e) (w 0x59e1748151889e 0x27a40258ac50386 0x4fc57a88830272 0xb64026404b9106)) (q (w 0x1367db8145055a 0x193209cc2a11921 0x12a0a2c4a90a0e 0x210c0448acd0272) (w 0x2274091817c8097 0x27e2548081013e 0x454a0e1c44d1339 0x21e41da8c47072e))) (q (q (w 0x117c83d80db03fe 0x177c498833d0442 0x36e342813f058a 0x78e43c897b09f5) (w 0x5f40f184a9056d 0x24c41098eb7177e 0x78e06d8ac50d0a 0xe3c83d82df1299)) (q (w 0x7fc43c897b03e6 0x2b140f1833d013e 0x2b34044884301b6 0x4e4566409f8016) (w 0x19740258883013e 0xb5c196404b959a 0x106204fcb9d06e6 0xed41e790b10dd2)))))) (q (q (q (q (q (w 0x36e1f08d0902ba 0x27c06d866712f9 0xa4562884b201a 0x220c025813f15ea) (w 0x27e4218089159a 0x27c06dc8190939 0x4ea04fc04b173a 0x24e44aa89ab131a)) (q (w 0x5641194139910a 0x25f485486b707c2 0x4fc57a8b9d0272 0x19ec858838f0bbe) (w 0x8ca09cc029158a 0x1adc1cb90cd05f6 0x153c2fc413ba152 0x14cc806813b08be))) (q (q (w 0x2e74379848d0272 0xb1433d813f15ea 0x2b344418029158a 0x2240258843013e) (w 0x12e0258b9d01b6 0x4140d581491059 0x14940e98842813f 0x31547e141058096)) (q (w 0x6ca09cc8c92296 0x341a09dc987110a 0x21640d9897b0a8e 0x102409d848705fa) (w 0x149420a413b958a 0x4fc10f813a827f 0x210c0828139158a 0x24c402585250112)))) (q (q (q (w 0x1341588422820b 0x3db418f8da1193e 0x12c292808908be 0x173c414404d959a) (w 0xfac38a83d109d6 0x2dc64f8fb7051e 0xbf44f483d30632 0x226c4cf87b1158a)) (q (w 0x1c40be4139936a 0x59c09c80e506c2 0x250c02687b1158a 0x210c082889b133e) (w 0x12c2928acd0112 0x3967388842809b 0x13602681059262 0x2bd402681990095))) (q (q (w 0x24c2026cacd00ae 0xdcc7a981398bbe 0xa45628b9d2226 0xdf40c9809e8277) (w 0x18dc5ce8a1906e2 0x24c40718840813f 0x2b142ef90d90a4a 0x4ec04f86370052)) (q (w 0x224566804b009a 0xd7c571404b9086 0xcfc86e83d1009b 0x2267db83c507be) (w 0x12c04fc12b1339 0x2245b18aa48257 0x4ac45286910286 0x112415d88431262))))) (q (q (q (q (w 0x592044c36f0096 0x1802095cfb709ce 0x4ee1e2833f07a2 0x2a944e18c5711f1) (w 0xaec22481090256 0x22442189310096 0x246409d408986de 0x12c15d8449063e)) (q (w 0x5e4214812c8257 0x3db421184650bf2 0xc7c02582bb0a4a 0x11241e4812b02ca) (w 0x39c4044804b0576 0xf0a044c9311086 0x26741bc82bb0676 0x3c52044c04b0112))) (q (q (w 0x94c617412ba00e 0xde48778f4b0256 0x1a3407e88a48257 0x5bc47c89810b06) (w 0x3f6498801f0096 0x3544838bff1085 0x22407e89dd0112 0x12c76b8a3d1262)) (q (w 0xf140e584cc8113 0xc3c1f688d70452 0x235c1e240fd8516 0x17f4044899c825b) (w 0x55461e4089933a 0xbb4562413b81f2 0x50e19c8af4827f 0x24aa0a4c4ab0c89)))) (q (q (q (w 0x1234052415584c6 0xf7c1e286f3067e 0x9ec1a781df0a4a 0x19dc509815506ca) (w 0x5bc55840a58e5e 0x2bd4145827882b3 0xa3a0acc04b02b2 0x5761af839d0776)) (q (w 0x234c2b284b10c89 0x11d437f41678412 0x20425481af03d6 0x24cc0b3893f09a6) (w 0x12c62b88830262 0x18920b3c8430d0a 0x59c292846507b6 0x210c10486850522))) (q (q (w 0x1aa0b7c04b0576 0x1b7c12480671e82 0x82434288d30ada 0x22fc269839e80d7) (w 0xf141578b8100d6 0x315c09888a906f2 0xaec10486851172 0x4ac454406b915e)) (q (w 0x5bc035831f00ee 0x210c0ac804b0576 0x4ae63e802e80d7 0x25f45628081035d) (w 0x160c09883c711a6 0x1a140b388830672 0x12c0ef88430412 0x138c19c89308103))))))) (q (q (q (q (q (q (w 0x150c7388ac509a6 0x210c0258081099e 0x2ac40ac806b15ea 0x11241e2406b8016) (w 0x16bc42140818576 0x160c0648e8082b3 0xf4466883ea82cf 0x12c04082af067e)) (q (w 0x175c05b8c2e82df 0x67c2f985f7044e 0xcfc4aa83c5065e 0xa2c2db83d109a2) (w 0xe3409640fd81fa 0x1adc3768a09055e 0x351c50980fd07d6 0x19dc052828b2162))) (q (q (w 0x12c0b781671106 0x210c33b808900d6 0xf14145834e814b 0x19942eb40fd878e) (w 0x32426984d71ae6 0x176c4418ac50b06 0x20462b89310516 0xa5c2fb85f3033e)) (q (w 0xf4419f80fd11ae 0xe32096c72f0212 0x3f20b7c6b70eb6 0xfac0b788d7027e) (w 0x424397804b025a 0x22403580a51086 0x1cec5bb40899562 0xd7c36086b7051e)))) (q (q (q (w 0x296104868516c2 0x3e427e870b1269 0x16dc268812b13ca 0x4ae42180a50d0a) (w 0x29642180a51589 0xfac0528c7d02f9 0x22442186850256 0x1ae0058ab100d6)) (q (w 0xd140c285f70e71 0x3e041ab408987a2 0x2ba052c3650392 0x2244ce412b875e) (w 0xf12044c04b00d6 0x274a096c2bb06ce 0x2b3c441413f959e 0x12d423783c70576))) (q (q (w 0xfac571873b073a 0x19dc1378ed7003e 0x2244ce8345089a 0x7e421804b00d6) (w 0xf0c1e081cd0145 0x28e75b89308113 0x18c4552416f805e 0x616734893082f3)) (q (w 0xaec04083c7066e 0xfac35b854a8327 0xabc172816b07a2 0xa0405241938326) (w 0x5941ac81cd0e2e 0x2967db83650392 0x64c3978343030a 0x61408741939eb6))))) (q (q (q (q (w 0x210c0bc8f5b0326 0x5e600f806b0096 0xbc051c6850145 0x4b47ad8343014a) (w 0x43a052c72f05e6 0xbc7ad80a50146 0xbcc1dc85f88147 0xf4c45940a5895e)) (q (w 0xf4c49c410f9176 0x210c0878fdd1266 0x43c12982f4821f 0x69c25780a50e02) (w 0x48c1a1833705e6 0x2961e8804b005e 0xffc76183330a01 0x24c2096c8bb1166))) (q (q (w 0x294095812d1fba 0xcdc1a180810b6e 0x12c017884305e6 0x12a40cb8c92814b) (w 0x2941f5810f0c9a 0xbcc0408343066e 0x2a8445440a58096 0x160c5d640b38166)) (q (w 0x3f7407689331106 0xff428285190166 0xfac38c86b717ca 0x206426884a515c6) (w 0xcdc01780a509e6 0x20442180a30686 0x2bd2052c04b05e6 0x13444258931127a)))) (q (q (q (w 0x67c46b83af07d6 0xcdc1798081014a 0x5ba052c04b0686 0x2b140528685066e) (w 0x12c00f806b02f2 0x13a409f40a59086 0x255429f8743096e 0xa3a059c61f07b6)) (q (w 0x220c60d84e90e32 0xf6c09680b32282 0x16dc421860d0c3e 0x17d437f866907d6) (w 0x2841f584d10bee 0xf1c1d7812b0576 0x28c0528599139e 0x5e456282f3005e))) (q (q (w 0x7c035804b1086 0xb94040401f8016 0x2860178ac480d7 0xd246268eb9047d) (w 0x2b8c40c832c8147 0x9d41e2833f07a2 0x29600f8b9d0096 0x2ce7cf8f3306ed)) (q (w 0x4c4475410f88c6 0x220c334897d1ce2 0xbe408f81490efe 0x210c88983c5054e) (w 0xa40ef80a5173a 0x4ae0258339003e 0x129c05381290bf1 0x69c3bb831108f6)))))) (q (q (q (q (q (w 0x28c0ae838d023e 0x6ac1e881df014a 0x4ac1b48339076e 0x7c0258b9d051e) (w 0x19841bb40a79086 0x28e051835e823f 0x210c05180a715c5 0xce40ef80a5173a)) (q (w 0x212a051c01f0096 0x15942a7888302ee 0x2bd413a91130ef6 0x12c5ce80db0146) (w 0x198418840a5803e 0x47c50b40a78ef2 0x1dec2ce810f014e 0xa1442140a78052))) (q (q (w 0x7c1bd893106d2 0x2e7414780a70096 0x6ac052801f0096 0x217423c88f4814f) (w 0x120c5628c4d11e2 0x153c29485cf1106 0xdec5b891130aca 0x3b5c1af834f0246)) (q (w 0x28c0148843014e 0x7c0258b9d01b6 0x3ccc08f40a7814a 0x3b5c1a7837b142e) (w 0x29405383eb15c6 0x2e7402580db0146 0x276a051c01f0052 0x2964f389310f1e)))) (q (q (q (w 0x2e7413a83370659 0x12c0518b9d01b6 0x2b1419b8139003e 0xa402588430146) (w 0x17cc3bd40a3803e 0x2e741e1808907d6 0x29e17b83768113 0x28c00f80890095)) (q (w 0x2a9449d82748113 0x12c044836906f6 0x8ca00fc843003e 0x383407d404b871a) (w 0x7c0ba8acc8113 0x36e1fa84408147 0xa8c38f808709fd 0x205c36c87ad20be))) (q (q (w 0x245c881887f0dda 0x35148678d7313da 0xb2c2ba830d0cee 0x41ec27c8210810f) (w 0x157426640fb82f6 0x327c187835101f6 0x1d207dc8830dc2 0x247c0298b5f04be)) (q (w 0x3ec33d90a90412 0x220c043889b0732 0x7c0518ab1159a 0x41ec57a40fb9086) (w 0x43e203821109f2 0x1be445886900dd 0x3d8470b8e0d1091 0x1bc08781b70be2))))) (q (q (q (q (w 0x24546a28d7313da 0x36a037c8830aea 0x36e2698c9f1f6e 0xe3c1af846d12bd) (w 0x1bc26980db123e 0x25438f406f958a 0x385c1da8399072e 0x35140db89ed0be2)) (q (w 0x15d41c788ed021e 0x23c442e89070986 0x2b3444180fb00de 0x1be421801f0146) (w 0x2692051c8690311 0x3d8442440db8aea 0x27b404281cf0ae2 0x8440c881e481f7))) (q (q (w 0x43e7db830f06a2 0x351406d80fb0146 0x15d42f8888b1ae6 0xbbc58840a3833e) (w 0x22ac085810f0ede 0x222c2f8848d0146 0x36c0168087158a 0x210c441801f0aea)) (q (w 0x21e566806f033e 0x9646888f730f31 0xe5c1ac86cf0f1a 0x46c53684df031e) (w 0x43c04281cf0aee 0x226c7db830f06a2 0xac0bd8c9f133e 0x2b340438bdb1106)))) (q (q (q (w 0x1bc0cf8843003e 0x1be0e782ac8057 0x24a015c02b1561 0x6c1e686d70afa) (w 0x396470b83031686 0x19c43418a35063a 0x133c498820d1cce 0x216015801f1086)) (q (w 0x21e43489490111 0x401c7a5812704b9 0x305461784ef0a5a 0x21a044c40701c6) (w 0x2242b2808795fa 0x24e421801f122a 0xfcc049857d010d 0xac00f8843122a))) (q (q (w 0x6e2043c085159a 0xac0438c0b122a 0x2c0428acd1086 0x225c509402b9562) (w 0x10846fc408582fe 0x21e88185f113da 0x24e02080f7022d 0x1322015c5d10055)) (q (w 0x15dc5fb406f80de 0x16f483640a381aa 0x1eac02282450f1a 0x2d946a38799103e) (w 0x19641f28cf9033a 0x1162bb84df0236 0x15dc0d2803120d9 0x1ad415c82fe8063)))))))) (q (q (q (q (q (q (w 0x1f7c1f2805d0062 0x2d9426f811b131a 0x215a018c7b50aee 0x1eac018861d0702) (w 0xc60fe87990f36 0xb202ec37320c9 0x17206dc01f099e 0x36c56640fb973a)) (q (w 0x19a462c80de81b7 0x7f4164410b8596 0x3fac5fe8b550072 0x37c1f0819d116a) (w 0x3754085877d0aca 0x3845628acd219e 0x7c0158b9d01b6 0xe656686371086))) (q (q (w 0x1bb43cc82a50d9d 0xdcc0fa40db9a8e 0x451400f410b973a 0x14241318930821f) (w 0x2b34421810b021e 0x42e01580391106 0x3e8c87780891a5d 0x37a044cdd504ce)) (q (w 0x37543bd8565178a 0x2bd400f8b9d036e 0xe4441810b0112 0x2572044c02b159a) (w 0x22445f838f07e6 0xe4441810b01c2 0x24c201ccacd0056 0x7c0168fa30c56)))) (q (q (q (w 0x210c566802b173a 0x42e1af84268113 0xaf400f8bcf0111 0x1d2044cacd0072) (w 0x2e1c1cc839719f2 0x8245b090a91222 0xd7203ac67b16be 0x19a45b0835f02fa)) (q (w 0x3d4c5ce8ac50ef2 0x2b3415e801f00ea 0x22442180390412 0xe4566900b0056) (w 0x2482015c5d1003e 0x6c44f78cf700a6 0x2ed41f28577178e 0x2ac201cc2090192))) (q (q (w 0x225c0bf402b8056 0x1d0c0428b6280eb 0x2261aa8966810b 0xa3402f82371f35) (w 0x1d942a0410f852a 0x48e7a28882823f 0x1ba093c2cf0ebd 0x1be1588f6d1b42)) (q (w 0x125433b81270de5 0xc643e480d90006 0x1c2439f88170722 0x15f42b483cd042e) (w 0x23247ed87690af2 0x19dc11c914d2296 0x49e16b89308007 0xc093857d2295))))) (q (q (q (q (w 0x133c2478c0a8007 0x210c0018af48253 0xe566801f0056 0x2f3c2f88e170cb5) (w 0x4ae2ba8d73036e 0x22ac14a805f0421 0x3d8c09582d7080e 0x1a0c56282e91116)) (q (w 0x5d409186690ce2 0x36f42e3405f9106 0xa6c29d84bb0462 0x85c06c83b30f8e) (w 0x21643b083991706 0x1f247338a250406 0x1b6c41b86cb0fd6 0x42c48818443108a))) (q (q (w 0x24c473d85790472 0x56c16b84cf0ede 0xf3c7fc40d995ea 0x2e1c1cb871f0d6a) (w 0x48e30e8e170732 0x2d0c38283171db6 0x1a0c33882390ed6 0x341c08f412b9d8e)) (q (w 0x4ac3b282fd170e 0xb52095c0d91262 0x3b1c70b829b031e 0x15f40db8bcf1492) (w 0x4b416b812a825b 0x8e406c86710d06 0x3b1c10b81228257 0x1a0c08f8b431376)))) (q (q (q (w 0x47e42a88af0ce2 0x47c091c1291151 0x19c4341812d0256 0x187a06cc23901b2) (w 0x15a4382873f0722 0x1dbc3b482170af2 0x56c093411f9cce 0x4a2093c4cf023e)) (q (w 0x47c09388a902b6 0x5a43af411f899e 0x2d0c5c38e170ec2 0x9440b6824a824f) (w 0x14b4027829500de 0x49c4bd8949221e 0x1a0c33882e90472 0x19a45a18afd1eda))) (q (q (w 0x341c03a406f823e 0x1d9417e8c03170e 0x47c16b893100de 0x1d683a880080df) (w 0xe6470b907505a9 0x6dc1da829b0afa 0x19c411c806f0253 0x2b1406c811f0d06)) (q (w 0x225c3b2812680df 0x1a0c338879702fe 0x8e40918855115e 0x1a0c0378129099e) (w 0x8e406c811f0ce2 0x7c421800300be 0x15c0058acd0056 0x1ea44a34003959a)))))) (q (q (q (q (w 0x80c72b879510ae 0x18cc036838117fa 0xf943ef405787c2 0x207c42b857300bf) (w 0x41dc18b82031cae 0x33c20b406da0e6 0x1fe063807e80df 0xe043ef85730379)) (q (w 0xb400f40d987c2 0x7d401582d7159a 0x18dc0018373173a 0x332c06f411f959a) (w 0x341a016c883005a 0x1b3c21e843f0f82 0x216486683990f62 0x24c41c7839705fa))) (q (q (w 0x17540168a4d0ec6 0x47c001802b1086 0x3242016cacd003e 0x2b34001802d06d6) (w 0x214c6d284ee805b 0xa6c03a40df96ea 0x15941da88e90726 0x6dc2848777154a)) (q (w 0x400412d860d01f6 0x2e74566802d158a 0x8e400f88430006 0xb608280038056) (w 0x41ec19e82df1921 0x210c0018acd0382 0xe4481140758056 0x8543a0873f0af2)))) (q (q (q (w 0x1a1421987690ede 0x1d603a85d4823f 0x271208ac2930229 0x60c21741238d4e) (w 0x8b40fb4127886a 0x17c424681268253 0x42c095c7df07b6 0x49a096c04f173a)) (q (w 0x17c44bf848d07b6 0x15dc30688e91ae6 0x4b434386730216 0x49e0278b9d0aee) (w 0x398c1708fd503c9 0x14b45378dcd09d6 0x49c44180e310be 0x6dc2ea833d009e))) (w 0x127958a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,125357211500588),(2,66527366176809),(4,1338767792904755858476653420265476),(5,2064508),(6,69827109331031),(7,255041642654538457887656812550),(10,14647012050794031783949),(11,1139543209828933734),(15,15301853280),(16,4888538597420992277825529191931929),(19,125351238115335),(20,16980516960),(21,125357211844734),(22,125357211943038),(23,16174268518),(24,10322981633325710407809495197092670375815416954884),(26,9334921795542863675432),(28,2271879968816510103707227047305241),(29,66629602052269193542688681141098037252),(31,3800484196077745479725),(33,9740061028098951421956),(34,153825576474970837878278422242453327380486),(35,9740205152083120300036),(36,65289927228429318027944084),(37,137450698555494),(38,137453852672102),(40,255046176642897882153729859590),(41,58830650449956),(42,38387564173824331994382342),(43,153824413319315173474562695790395689844740),(44,171523084367174775449963292670292104781847),(45,2576145825246207174048469183832070),(46,1139548152194760732),(47,486444291267928141),(48,64382863906313925277614108),(49,112159850864669),(50,16711614566),(51,58830650449961),(53,869287643257864220),(54,18777495625973131489400458945692581894),(55,2292162378420161774135572277960710),(56,13423403111),(57,102262970687517),(58,125357211500572),(59,15301255209),(60,12913288357382577635351),(62,1825605051164074658084740332044292),(63,20937633095990844458974268028010831878),(64,869291491548561436),(65,6936664903825934991412),(66,37782658542145502737506310),(67,2535568626033900473129820974481412),(68,7084310916759904911424),(69,4169459609949992353809),(70,3800484182332507758616),(72,846773498378551340),(73,250085953267009667619801473040),(77,139104395731046),(78,1085498367919267884),(79,869278848775454748),(80,8456634470),(81,436895896656183325),(82,74961296977432641622736921),(83,1080994217999302701),(84,139102986403967),(85,120960709206169),(86,14757800630218742456341),(87,8892402610753190043744),(88,14647120164676905934871),(89,5132068672287698587427181220552749),(90,2150158270166174214993048353546246),(93,69825498677279),(96,1080994218402152493),(101,117656267989089),(102,454910294024724485),(108,2190750330401903453548180507262982),(109,153825576474894074412356510476911859777540),(110,959372835649953836),(111,626473226376195468948147830932),(112,139104395632684),(114,15301255213),(115,68916741670850389626757273),(116,8892393603553935302752),(117,139102986395829),(118,954862078995406869),(120,2292162378117930319227517004881926),(122,66498742336049359281422377),(123,250085953267009667619331694608),(125,1139479982473838620),(126,74960522052045364851310636),(127,10256777042040805589010),(128,139104394575916),(129,7121271974300937355292),(130,15302295597),(131,66498890031612333103677576),(133,137455127740518),(134,1974392),(135,39216282823096820437767459885218627612),(136,18777394204017965253664563806349762566),(138,1967572008823991903578687776358404),(141,50583239368723),(142,109961968525449),(143,37782732347153240193302573),(144,508963389520027684),(145,115707969143834078235540713621190806126596),(146,846779546632364053),(147,2821317886542271695366953391014479910247178269),(148,3800470659438259503139),(149,33399956939517705495520242158289985568),(151,454910295165706269),(153,1085473625686343776),(155,3726656680789190877209),(157,418882596047626248),(158,1085473625619210393),(161,106115288703000),(162,8892330561406026252384),(163,68725584338964),(165,10201243713),(166,4169419064355917733913),(167,5940563244048148340765),(168,8892235963818450878508),(169,1135045103263383617),(170,837768493515882537),(171,8322416736),(172,1026889442100944937),(173,68726725287965),(175,102816082649132),(176,53332421509152),(177,58337607614447470617395228),(178,74960522106095157449523244),(179,4612194980716322463769),(181,106114751733918),(184,414377898519330841),(185,102816485113900),(187,414379000178384921),(190,132507191197798),(195,1139516820744904800),(197,56826302738917609286836297),(205,16174252128),(206,454914145604149284),(209,68726255362077),(214,18777536118982445973825496488406622212),(217,4612140918277193048070),(218,1967552202690279148712435183230982),(223,17614319690375003683939406437205295110),(225,983152),(226,6936791007364280287260),(227,106113677910044),(232,4746561748936031561917209710231596),(234,106113677795356),(235,2150158272886626302564679173685254),(236,8892199941072773095520),(237,106114550341785),(238,869298640253304876),(239,106113677860960),(240,7121289990348244918368),(242,7084274890715557535773),(243,1139516821147656361),(244,1126035162745782367),(247,311994441502340579984106831878),(248,279807395870671144855120961602),(250,1139548158973935644),(252,202684525636165649),(253,1085477469681352776),(255,563005484463366189),(258,277323052352001761485994983430),(259,1139514072368562346),(261,2150175606163202391658991295135748),(264,6899897514273219641372),(269,219),(270,8117526762519073554501),(276,8892199941072101310508),(279,62129319985199),(280,10847144907794660253730),(282,8053489708),(285,2292184664664640061592714541776902),(286,1844859075298320367636),(287,869296443176157224),(288,465520165231902134497039351833),(291,1416249777574504298310455414151073411843014660),(294,6789194548878142144614),(295,66498041319215767084171292),(297,119311307448416),(302,828761847506501660),(304,69827377766485),(306,833265441161150488),(307,16711589932),(308,205),(309,64987622022541325113753625),(310,1135037413527871533),(312,68723973513269),(313,42041886065537313664132107117016129621),(314,139101174472748),(315,9335178507314332016741),(318,1139516820744773728),(319,9334867688017851908120),(321,139102986395712),(323,1126035162746568830),(324,130304007315500),(325,106115557138476),(327,137455464202366),(328,106115020038172),(332,212947752272915700109789044752),(334,6678523087785708126252),(335,16782842231908930469581226847791792132),(340,138001327235093),(341,131957435752551),(342,6899884003474337529884),(346,508967237810774061),(349,106113677393948),(360,172882219830615483759781057263058096029702),(365,869290396399943708),(366,211),(368,132503030800542),(369,76170739305892330049732700),(370,106114751733804),(371,118478530792912890603315235),(372,132503030800428),(373,106114751537196),(374,132504104607788),(376,869298094523908124),(379,235),(389,9298185955372837527597),(393,436899197338689565),(399,121510329843740),(400,197),(404,20771236167982058295444023554628173828),(408,56629546868759),(415,106114751643692),(416,1121502422637944876),(420,16979460192),(421,16712130662),(422,16577650790),(425,59380540940293),(431,16576921702),(435,106115557187612),(438,968391031363141734),(439,12147687468),(441,139100904849436),(442,972895730301034648),(444,106115557138460),(447,25390246441303525526994953),(449,7121289990348714745884),(450,1139511872942653484),(451,9335178518314816471068),(453,139104060186751),(456,32039855012065095822385156),(484,564565040150818895572272250908),(485,67),(490,139104731226293),(491,199),(492,968391031363280998),(494,118210990497894),(500,11953868503918762827780),(503,72846488431842334396964966),(504,76471679349070650379968549),(506,1071959526054281313),(507,9335110964320070795308),(509,596756015640326151694317305952),(512,179226167279687),(514,179227241136199),(515,103915995889692),(517,136903493492838),(518,130856313757798),(520,118210990252185),(521,4169450602746106511377),(525,14765695124),(530,279807092532163871304199512068),(533,9298154428527721324573),(536,1121502422638075948),(537,563006585048506404),(539,1139516820946231340),(540,14610114067294798987270),(541,12027772588649265938504),(546,1139531664151961644),(547,8154442781860312129565),(548,106115556016156),(549,1108018012035080318),(550,2039920),(551,132507056963628),(552,9334921797191528087596),(554,1085473625686343833),(556,53332622811168),(557,4990024949650259334720143267717217),(558,12080840789),(560,7121285485096463597596),(563,136903627710648),(564,954818649896853529),(565,995414278663643272),(566,135255903658110),(569,9335011874132683202584),(572,250091696365773243590967009286),(574,869297544768987180),(575,436889300727177233),(576,9335011878531535167584),(578,990910129817165977),(580,7933045818124619472919),(581,9335115456918474956885),(584,7121289985950198472732),(585,1472735358306844738),(587,563017031214702669),(589,12396644407632368042000),(591,21103786615272209641261161795102646278),(593,138553297641651),(596,132505178546272),(601,7),(602,136902151053414),(607,138548666662977),(610,436900847075696665),(617,132507191197737),(618,4501446953482488004629),(620,1182071540035844929757387300300013553194156036),(622,314470622262839741449102295046),(623,3726656680787043393541),(626,869298094524801052),(634,1139527816331092064),(635,1139540462862295084),(636,5111692163522295094674888774221852),(641,76473819347059323438211168),(645,596753900057039821689136218208),(648,119311441764448),(650,116558434312221),(652,119311441666144),(658,119311307055200),(673,4169419077002918731817),(678,454910294360227845),(679,139103052759068),(684,8412580081103282741285),(688,118761551708308),(696,8389353501),(707,72844901795638525223673900),(709,121504357154844),(711,106115020169260),(714,454910295165706245),(719,2048763558447101491265794411118596),(720,139104395681836),(721,6678410487345971912789),(727,563012082606710825),(729,463926291855646756),(733,1085497266528395308),(735,102816484261909),(737,869297544769175596),(738,172883715394664809134922252139825038114846),(739,12913288357382577635358),(740,13503584176538450182190),(746,1573016),(748,6789194548328386330727),(749,14765719765),(751,62129185398829),(767,12064494896574430781444),(792,68727060865083),(800,7584186415),(804,1139527817203515488),(806,1085497266058690656),(807,120960776315028),(812,18777394204017965327564128991555141636),(817,1067482316921069746),(832,508966138030694417),(838,136902150922336),(846,508962288599146537),(852,19948973277232295430979588),(856,163421989345381918547571277828),(858,1783450743219552262),(862,1085473625686343724),(868,1517738365204692998),(869,1783483732595408962),(871,1765436344710070278),(875,1837526928123854914),(876,1769972933713297474),(877,1806001730732261442),(879,118781131196211020866011172),(911,262470491963644309505084358662),(913,215512802000902),(915,21103786612795120378584834491535310854),(917,153825742628452979832212521878988984991748),(923,38083524762336322994176006),(941,7382818857),(961,120960574890080),(966,19948788832312304915841028),(972,14499438098204019703812),(973,14647012050793696116740),(976,2292162374792941593433916395692038),(978,69827377856604),(979,4685981960860659916873),(982,3252489),(987,2576175535202539399792578196013062),(988,158471136067117589551607054342),(991,2292182186669716159834600509743110),(1006,30529029805961730265759748),(1012,3350821),(1013,3252519),(1014,3350823),(1015,105785658232683075817701406),(1017,59928551694344),(1020,3350833),(1023,262472608100382516163746570246),(1028,3252549),(1029,4649088468863674589225),(1032,3252551),(1036,16577650814),(1037,250091091570799508456984330244),(1039,262470491963644302907209203716),(1040,314468810091802611547631648774),(1043,1139527816666587289),(1047,8892199939423304155180),(1052,8892199937772157141036),(1057,1867876),(1061,1753174),(1067,14610330273066020192322),(1068,434183),(1071,7859218298442515480729),(1072,14794797680813739851782),(1077,68725181423645),(1079,153824413177316021212194034775603890225158),(1082,97926090784102505085403161),(1086,14499519186090680950788),(1089,1736788),(1114,486444291267928137),(1115,3726625148993387438105),(1124,68727060865092),(1126,38388006913682753490141190),(1129,563012082607030308),(1131,106114550341728),(1140,6913015815),(1153,38385829896114489966772228),(1157,8892402629993032056876),(1159,4169419070403231686662),(1163,563017030879158357),(1169,17115859209287122865463229162692222982),(1171,9335110964320407036000),(1176,1474612),(1192,131398552535078),(1202,9076793500193768792262),(1214,1638472),(1222,32644723754743981976821766),(1224,1416263395516071695166875080784786096824303620),(1226,135802304028826),(1230,2031736),(1247,508929300431577105),(1249,46733204037657),(1260,9334921795542260023320),(1271,184663529318678545),(1280,508960089374457885),(1289,8389492795),(1291,1139548160517480629),(1295,103366241173525),(1298,434196),(1303,959366238378991769),(1311,136905708019881),(1324,136905708019865),(1330,35737349365785),(1334,436900846606229533),(1335,116010826244244),(1336,1139516820946329748),(1337,9335011874132884627609),(1338,139100771778741),(1357,833265447134036008),(1360,5704687645),(1362,1523770),(1364,106115422945461),(1366,833258850064269364),(1368,1376296),(1374,797230050293841964),(1378,1966192),(1380,436895897662758932),(1382,1572928),(1393,137455464071294),(1400,56631627382820),(1401,3557064724),(1402,1245208),(1407,69827377799213),(1413,436896996167753753),(1429,136902687924377),(1435,136902688120985),(1446,454910296507981849),(1453,8523849836),(1456,59380540940324),(1457,3959857188),(1458,508960090381066257),(1459,905324691983769753),(1464,1139548159443738805),(1467,68727664943205),(1472,56628070391844),(1474,463910896545333273),(1475,409607),(1477,1697253593662491852804),(1478,67627213692964),(1480,328785314464317460),(1486,16980598910),(1487,382851052867067929),(1493,3578997135614385790996),(1494,454914145604149268),(1499,508963389520060452),(1501,3726679198787327729684),(1502,3726679198787327926301),(1503,486444290798067748),(1505,486445391383535689),(1506,508960090381426720),(1509,50583374045204),(1510,16846364856),(1514,66498779337617295385608200),(1524,508960088569258013),(1530,50583239565332),(1531,414377898519330836),(1535,55528894308372),(1538,67626139820052),(1542,999917878962077875),(1546,116011094679700),(1552,215427259165951390382534369286),(1556,68725986779165),(1558,53332018634781),(1560,12483289211),(1574,508963389520060457),(1576,8523849820),(1577,3763523139640452431888),(1579,6778429481),(1580,508966138030923824),(1598,486445391383207977),(1599,96768365756455),(1604,18112780208601085385666925855263211524),(1606,572010484829167641),(1612,4169419070954866581540),(1615,138550948364353),(1617,138001327235220),(1621,46730989215763),(1627,436871705521192977),(1628,2576128492272046993798200480104454),(1631,454910296507842580),(1633,56631627399209),(1643,4169419070954866581545),(1647,436895898602283033),(1651,18611139252880031170941630281695674372),(1654,1677885447),(1656,869294245227429932),(1658,572019282264498224),(1659,53332421550100),(1660,62129588445220),(1674,427859558866821140),(1676,5704802324),(1681,32439150026777),(1682,2080579604),(1684,184665178854596613),(1685,2271870063785038429046003443376148),(1689,2147688455),(1693,328785315336847385),(1699,59380406231075),(1709,454889953395154949),(1712,59380809375812),(1720,103366240133141),(1721,6174711875),(1727,53328394526728),(1732,314473646127099945392965550086),(1735,9076798001593969721415),(1741,2150158272886626212480041504374800),(1745,564565947767651419570452988041),(1751,454910295165706265),(1759,136905707823257),(1761,4612194981816908029993),(1762,3578997142212260896793),(1768,2069055869455262977641776607903760),(1774,8412553066102185599013),(1777,508960090515644448),(1784,4685981960860659884105),(1785,2576145827663652890332513010057222),(1787,454892702644117542),(1802,563003283292266521),(1809,982944339723124794798035222532),(1816,9187446939739324203160),(1825,3557007385),(1827,136903493427353),(1832,62129654865929),(1835,119989614136321549866778630),(1839,55529901039657),(1841,7969822189595405746312),(1842,572010485097562141),(1844,68726255165485),(1847,572010485097168925),(1850,4169419074803962847252),(1851,486444290798026772),(1853,8389484645),(1854,454892702174224403),(1859,58337644476375782539436084),(1860,69827377766429),(1861,954846687443263509),(1875,563012082338209821),(1879,102816686710932),(1884,508963389520125997),(1890,436900845800628241),(1892,12148170810),(1893,103366442524730),(1895,3726679198787327729689),(1896,4686036006804833083421),(1897,454910297112125460),(1899,16712130686),(1904,436896994557108244),(1907,463926292661215268),(1910,139104126631980),(1911,1121506819946389657),(1926,103366240927802),(1932,486444290798067732),(1937,50583239335955),(1938,454910294360268805),(1939,414377900465627161),(1940,486444288650280980),(1944,436889300727308305),(1945,139104999809212),(1948,563012082606833700),(1951,328789163828887577),(1954,68726725288021),(1956,2550341651),(1957,8117414157133011845148),(1965,106115422920873),(1972,1139513522411446420),(1974,117108257234972),(1985,486444288650321940),(1999,139104060186811),(2001,139103053717532),(2011,16845856894),(2030,102258138390553),(2032,121510330073116),(2033,995357646566006816),(2047,2576168110887181895000464695066690),(2048,139104396091436),(2051,125357748953229),(2052,982954919004692093313122091012),(2054,14361993223),(2060,436896998315434013),(2073,563006585048506409),(2078,8892303531561723437201),(2090,139102986403898),(2092,1572991),(2098,1139548157295591468),(2105,454910295165779973),(2109,99516071190556),(2111,9298280510620221227080),(2112,116558433640501),(2115,454916894383251476),(2123,139100570427450),(2126,1040449),(2135,3221561351),(2136,7248584771),(2141,1523839),(2148,16040419373),(2149,172882219790023423524014902707826425200646),(2152,17044376592404),(2156,139103053717600),(2160,14647039075689861029892),(2162,15301369892),(2163,12483289155),(2167,117110136283164),(2171,5369307143),(2177,68726725288027),(2182,1085473625686343849),(2199,50583642480660),(2201,436896998315237401),(2208,562997787881611289),(2212,4612194980717128228884),(2213,68727060865116),(2214,563012082607071317),(2215,508966138030661649),(2224,83568588398642),(2225,106113677860892),(2226,139101174472732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x327c5368fb703d1 0xb0c102412d9e8a 0x5f409641318566 0x6dc2bb812b06be) (w 0x4ae0278127158a 0x40f413685d907dd 0x10ac12a807b095a 0x41c23582e103ca)) (q (w 0x38c42f852d1cc6 0x4c203dc04f067a 0x226c2f883b50732 0x15dc09586870d0a) (w 0x103c0db807b1106 0x1d40168127158a 0x210c00f802b0006 0x103c08f84be80f7))) (q (q (w 0x54c14341078296 0xd7c0db85eb0b6e 0x314870411f82b6 0x3e47708439022e) (w 0x27a453282c30732 0x47c2be889b1186 0x8e4083817d081a 0x12fa062c40f036e)) (q (w 0x49c03d80c50d0a 0x1d4001802b158a 0x2fa400f8843005a 0x1ee00f80750006) (w 0x42c01fc03f12f9 0x7fc4be40c5973a 0xc03d80c505c6 0x7c2bb84cf1086)))) (q (q (q (w 0x3abc64f410780ea 0x220c19e80e302b6 0xb403d80c5020e 0x7c015800300ea) (w 0x12340b0402b9086 0xed415786fd0ffe 0x1a14339889b133e 0x5f401586690d0e)) (q (w 0xc0db80c5007e 0x1ec00f884300ea 0x7c5f48ac50baa 0xe56680750006) (w 0x11c2e3808f0bd1 0x56a015c7ab1066 0x45941e1402d8d0a 0x11e8b18343007f))) (q (q (w 0x29a03ac3790389 0x285c5b8807b88ee 0x2672047c003173a 0x3b5c52c40c5966e) (w 0x15dc23c41078006 0xce422a808e8217 0x23e082800306f6 0x210c08fc02d0015)) (q (w 0x23c082801f0522 0xec403a408f8006 0x2b8c0ca82da80eb 0x3edc1b3844b078a) (w 0xd6486483f4824f 0xd9c0938717132a 0x434053412b9f6e 0x4361bd8f33142e))))) (q (q (q (q (w 0x4b619b837b2219 0x285c3348c7d1562 0x285c42180a7173a 0xc082837b1e66) (w 0xde41e040a7973a 0x4e67ad8aa48263 0x4c40b581c70785 0x2ac4098c379066e)) (q (w 0xc08280a7023e 0x257a08fc01f1086 0xabc0f7812b0746 0x226c63e82430ce6) (w 0x10cc115875b0412 0x31344fc412b8412 0x8240958433027f 0x6c4694829e8257))) (q (q (w 0xd6c26983f48293 0x257c7db8363061e 0x226c461899f0292 0x47c819813f0256) (w 0x210c0478105014e 0x2412047c003003e 0xfa053c343068e 0x23c017403f838e)) (q (w 0x26c2ef8ac4805f 0x47e421808f0006 0x2a095c02f1589 0x24c408f88431cd2) (w 0x234c2ba880a823f 0x26c03d413f8412 0xc5ce8a1716e2 0x47a03dc11f011e)))) (q (q (q (w 0x76a047c0030262 0x12409a816b049a 0x2a024c5171b46 0x7c0178ac51d4e) (w 0xbe558808f00f6 0x4ac09f807b0015 0xbe0178843003e 0xb944ce83450781)) (q (w 0xc01784491562 0xbc04f800280f7 0x27e2348af4811f 0x1ec4988843011e) (w 0xc0238ab0811f 0x2bd40378930808f 0x2e7408fc2772162 0x220c07d860d11d2))) (q (q (w 0x11c001802f1086 0x12cc08f40fb803e 0x4ae42c806e823f 0x2e7404d811f1589) (w 0x210c02380fb1106 0x1bea023c003003e 0xbc80082ed09a6 0xfd44ca40fb8006)) (q (w 0x48435b8ddd051e 0x7c421875b000a 0x112407d8ac5023f 0xc0178047173a) (w 0x2e74017805c81f7 0x37dc0c0878c8243 0x16dc157833f0116 0xa3c57183c50d6e)))))) (q (q (q (q (q (w 0x4394061859f0117 0x2164106859517fe 0x2e74001802f0892 0x24c400f884306be) (w 0x484441800322c6 0xcfa07dc04701f6 0xfe22483c1007e 0x3ec57a84691261)) (q (w 0x1242023c843008e 0x48622480fb85ca 0x11e04780470015 0xc05384371561) (w 0x41c4ed408f805e 0x24c40478843025e 0xd0c21b408f808e 0x23ac61688f8820f))) (q (q (w 0xc0178107003e 0x83405188828263 0x28e098801f1086 0x1adc56290010139) (w 0x9d45ce875b023e 0x11204ec02f0006 0x24bc432810904ee 0xc404d893f126e)) (q (w 0x46c04e809b127e 0x24bc49b857709be 0x23c09880a310ca 0x11c00f88430212) (w 0xc60178003173a 0x6540488099029d 0x20641478ae30556 0xf141a288c1014a)))) (q (q (q (w 0x15dc13a8b9d086e 0x2ac40e186e105ca 0x28fc4ce40459106 0x1160228ab106be) (w 0x210c1068e8b17ed 0x114441801f0aee 0xc023801f1262 0x2fd2022c031005e)) (q (w 0x2462bb808f9d16 0x1e64147822d12a1 0x24e4009802b1032 0x3b3c8688ac919ee) (w 0x3b40d881770232 0x35cc08d80911152 0x15dc5ce860d11d2 0x24cc25b84888057))) (q (q (w 0x337c26281131272 0x3b40d881771d9e 0x210c015808f1152 0x4192015c01f0aee) (w 0x22e44c1888100fe 0x2e74421802b126e 0x7c017800304ea 0x23e7458bfe8057)) (q (w 0x27bc868878d0221 0x2194454893f01da 0x137c04e809b011e 0xac0018d730236) (w 0xc400f85771086 0x3222022c045008e 0x34a46e2870d0602 0x6c473e8f830636))))) (q (q (q (q (w 0x22e44408e8b041a 0xc40158045126e 0xae023801f1086 0x250a018cb671369) (w 0x11c01589dd1542 0x12c0ed808a8057 0x2d8406880bf06be 0x41c558820d15e6)) (q (w 0x15941c3801f1086 0x1de477686690ef6 0x9d45ce83cb1262 0x1fa022c02f0006) (w 0x11457a80c71f06 0x19a477684b30796 0x9d41c387791262 0xc00f8843173a))) (q (q (w 0xae015800b005e 0x104c24c816110ad 0x44c07986a90f36 0x6ec3548114808b) (w 0x86c2234045808a 0x2ac419b8436808f 0xfa025c02f0006 0x3ccc023403f8286)) (q (w 0xfc5ce8b710516 0xc4138af4807f 0xbc001801f007e 0x6ec24c87ee807f) (w 0xec5c58c21106e 0xe8c79188b51a8e 0x12cc1e58f250742 0x1744418aa5060a)))) (q (q (q (w 0x285c3348fa308c2 0x11e5ce8b710aca 0x104c7918d7301b5 0x8c0c6883710c2) (w 0x13140898d2900f2 0x2b1406491330a8a 0x15943348883088e 0x1ae410540238362)) (q (w 0x18343ad89230c3e 0x1340d88d29178a 0x131425983cb0b6e 0x11c01184cf158a) (w 0x19a42b2804b007e 0x285c0708b711e66 0xa2c00f8843173a 0xac0058003005e))) (q (q (w 0x1aa411e8cf88047 0x32dc8438cf71b36 0xfe0ea84f88057 0x13941e082e51149) (w 0x1c5c23640478892 0xbac37682ad0d6e 0x12e22483c5055e 0x13600183431561)) (q (w 0x59438b81d50559 0x58a02ec449024e 0x13457a40798892 0x1fe0908ab0809b) (w 0xbc001804d008d 0x23c442e81b2808f 0x6ca026c343047e 0x22e45488af10aa))))))) (q (q (q (q (q (q (w 0x11c0018843009a 0x30a4552408f8046 0xbc001801f08fa 0x11c047808b0046) (w 0x232023c0231086 0x284045c20d0b66 0x1baa046c843008e 0x316424a82b90b92)) (q (w 0x20fc404801b07d2 0x1c3436c86cb0636 0x439431091030af2 0x3ce44698dc319f2) (w 0x834046914d0cee 0x210c0118047003e 0x11341a7401b9262 0x1ec11c801b0212))) (q (q (w 0x12c1de8078808f 0x11c33b8631154a 0x210c011802f0006 0x11c22482f0808f) (w 0x212023c02f0006 0x174552404b84e2 0x12c176872f0212 0x45a025cac510b2)) (q (w 0x6ec24c8e5100b2 0x232202cc23b0e6e 0x35fc22c8de306fe 0x164034818f0352) (w 0x453431882fd0c82 0x21641d886772162 0x11c001802f0096 0x210c00f80230036)))) (q (q (q (w 0xbc001804b0b5e 0x8c00d80471086 0x7c0118e15003e 0x358200dc9310036) (w 0x11e38f86cf10fa 0x972025d0ef19e1 0x6c0018af50672 0x452c5624059805e)) (q (w 0x15f4145833908aa 0x8c00f805915ea 0xc017801b1086 0xbc1b7801a80b3) (w 0x1a619b8ab080bb 0x1e6034828b0d79 0x19dc5548a131549 0x210c0348079158a))) (q (q (w 0xc017801b0046 0xfe01f821080f3 0xbc010c0211589 0x17403c80230006) (w 0x220a03dc059003e 0x21605b90ef2292 0x19dc3a189171105 0x23401f8952811b)) (q (w 0x19dc7a2828b0ec6 0x8746b0403f810a 0x1d9c5c3871f0aca 0xc141d083a3092e) (w 0x19dc88190b10e86 0xfc33b914f1e1a 0x6c03d828b010a 0x210c0118003005e))))) (q (q (q (q (w 0x21a00dc01f00f2 0x8433b8167178a 0x6c2be81b11a52 0x8c02c807900ba) (w 0x210c00f8003005e 0xa00dc3a50007 0x2bfc421401fa0b2 0x17a011c0030043)) (q (w 0x197a017c5730d0e 0x390c57a403f8d8a 0xb6016884280b3 0x100415f80130bfd) (w 0x33dc2494013848a 0x3b9c661800f0802 0x414148801e801f 0x504655405d95ea))) (q (q (w 0x1b6c40f87db00bf 0x1c3c03e812880f3 0x3c8c26d8aa5103e 0x14c334848b1f3e) (w 0x34643068b61019a 0x23b2029c0b719ee 0xfc19b8259040e 0x1e419186730e8a)) (q (w 0x8541d683a51d92 0x33dc02982090402 0x7c1bc80b71a32 0x183402e88e9005e) (w 0xfe08288430006 0xc5b086690715 0x210c01f83f11086 0xfe0058105003e)))) (q (q (q (w 0x824029c0690655 0xfc00b800a80f3 0x7d201fc003003e 0xde444190ef1946) (w 0x26d45c2806880f7 0x13b41858513064a 0x131c57883db09de 0xc421800d13d2)) (q (w 0x10414c8bd480d3 0x7e41b689b51fc2 0x1e403483ad00a6 0x43bc00689e9098e) (w 0xde401f807b13ba 0x41402e8109003e 0xfe00181c31086 0xfa029caff0005))) (q (q (w 0x15dc695403f8046 0xc202ec0c90362 0xdec44d899f0216 0xc617983391086) (w 0x1a617983390781 0x1e64da841113d1 0x257a018c03100d1 0x19c0074069874a)) (q (w 0xbc1d288ed0412 0x210c001860d11d2 0x29c400190e70b46 0x3e19c809b027a) (w 0xc1d2813d12bd 0xfc0828031001e 0xc7448af5003e 0xe402e400f807e)))))) (q (q (q (q (q (w 0xfc2bb88431ae6 0x1c4606400f801e 0x10ac2ab8a2f16ce 0x121428b84ed08e2) (w 0x38c537800d13d2 0x427411c82651186 0x27a2018c2f30006 0x38c537800d0092)) (q (w 0x11cc46180310073 0x8e44418265003e 0xc84e803f0386 0x1582018c105001e) (w 0x23e2024c4c70a2e 0x17619c890714e6 0x16cc66180131701 0x4e104822b15e2))) (q (q (w 0x34009805d1149 0x122009c0031086 0x5c4ee89e901c6 0x2bd4001800d0026) (w 0x3c0e18031003e 0x4b40054013820a 0x259a018c105003e 0x24c4b7892304d6)) (q (w 0x21b44b181b1001a 0x388a024c0031086 0xe4469d8bab044a 0x31f457886870d96) (w 0x7e4024406780ce 0x3c441855911de 0x4c0e18003213a 0x19a024c031007e)))) (q (q (q (w 0x39bc6948af1079a 0x6c4001860d11d2 0x26d2033c8430412 0x3404989e904d6) (w 0x7e40018843133e 0x2ac41048067002e 0x6c401880491106 0xc0e188430026)) (q (w 0xfc016800f007e 0xdb44d8400f958a 0x3c0cd401393ca 0x38c5378da2801f) (w 0x3e0078ac4802f 0x40a016c52501cd 0x3a018c33705e6 0x2b32007c84300a6))) (q (q (w 0xfe001839b018a 0x6a4358404995ea 0x33c794402b8056 0x24c4109867b00a7) (w 0x220c00780491086 0xcec5e6810c8093 0x2c001839b159a 0x1260248067933a)) (q (w 0x3c4218eb90815 0x19c024899d1262 0x19e8b286488093 0x1c639e8b771085) (w 0x8c024407b8006 0x1f6060877e8093 0x2b34042c01b0271 0x41455880030736))))) (q (q (q (q (w 0x23624a869c810f 0x335c4da801b212d 0x21c42180491106 0x394498833b001e) (w 0xc1cd8acd133a 0x126024897c811f 0x2bd4007814d1085 0x2b340478e470092)) (q (w 0xc043899d0736 0x33e46c440238046 0x154340802f171a 0x3c33d80032162) (w 0x2edc42140499086 0x1244874087801e 0x23e4218209001e 0x80416383ad0245))) (q (q (w 0x2d841a9822f0dda 0x210c33d86bf0c1a 0x10a048c00f0006 0x207c20f87ad017a) (w 0x3c6410082150d96 0x2efc02a802f07c2 0x1bac35d869d0d02 0xc24a88430cf6)) (q (w 0x45941df4043801e 0x1c7c2f78e65033e 0xe9413f40939972 0xc84e81090133) (w 0x432c022409d820a 0x29c457a80b7075a 0x12402a8201042a 0xbc04e801f020a)))) (q (q (q (w 0x19ec00186812162 0x33b2050c00f1086 0x21541d28869024a 0x2741bd80030142) (w 0x286082801f066e 0xe944a683d912a5 0x21c19b800314ea 0x28e36182b4810f)) (q (w 0x2dc57a90e7008a 0x80410a8a7514e2 0x3c0018843010e 0x28442584b3066e) (w 0x4140018023001a 0x48a022c09d003e 0x80410a8df3056a 0x23e40248055005e))) (q (q (w 0xb441d6868106da 0x23c442e88fb114a 0x19ec04e804511ea 0x3484e800f1086) (w 0xbe00580030046 0x3c16090af011d 0x61c082402f805e 0x3e7a022c01f005e)) (q (w 0x23b43ab80b30cc6 0x14641ee8375074a 0x1b841bd800304fa 0x5dc2a74049801e) (w 0xe9447680eb0aca 0x2bd4048804911f6 0x23d4478885d04fa 0xbc0828003008a)))))))) (q (q (q (q (q (q (q (w 0x19244be4045803e 0x4141bd80451106 0x116005801f005e 0x414024c27d0015) (w 0x3c2043c01f005e 0x150c12190b1004a 0x824160808715ea 0x210c33d802f008a)) (q (w 0x19ec3d34025801e 0xbe00780031086 0x1e643f582311e91 0x210a022c6cf0d6a) (w 0x21e00780030146 0x62c02e810913b1 0x7c082833906f6 0x210c007867b004a))) (q (q (w 0x10c01c888280bb 0x42c402e889b120e 0x8c421867b005e 0xce4012800f0006) (w 0x1d201cc01f020a 0xb44ee4043931a 0x17444d899f0086 0x210c33d83390072)) (q (w 0x942078105001e 0x3744049402d803e 0x42c4017800d075a 0x1bac35d80870d02) (w 0x8c00186f3055e 0x210c007867b092a 0xe60128105066e 0x19ec30882010c41)))) (q (q (q (w 0x11401b841c8087 0x43dc00683ad18a6 0x43dc01c8043114a 0xbc8588681010e) (w 0x8c421867b092a 0x7c012800f0006 0x436403e4023805a 0xcdc0c58883124e)) (q (w 0x210c007867b0dc2 0x2ac4082837b004a 0x8e005801f0046 0x82464c808d0a85) (w 0x3c42180250046 0x2672007c0030042 0x2b3400782e51dde 0x30c2010c0030736))) (q (q (w 0x26cc4da82730682 0x2b340e188430042 0x8600780030736 0x8e4ed8b2b1351) (w 0x8401f80651365 0xe6c56680a70046 0x2cdc47a40218006 0xe6c5668021120a)) (q (w 0x1cec3bc40218006 0xc421827504e6 0x2f0c334800b001e 0xe6c566899d089a) (w 0x220c01088430006 0x26741a58dbe8043 0xd0485d40218042 0xe6c5668021120a))))) (q (q (q (q (w 0xa010c00f0006 0x9633b802396b6 0xb6421899d089a 0x3c21b40218042) (w 0xc1cd8acd068a 0x323423389e8805f 0xe64da8003068a 0x19a4207800f021d)) (q (w 0x112401c88431786 0x230c566834505ca 0x3b3c83f4039801e 0x277446180392032) (w 0xd140108843005e 0x24c4001839b159a 0x12d4007899d04ce 0x2674001839b159a))) (q (q (w 0x98400140219562 0x8403d844c805f 0x31fc31e4039933a 0x4004027890b0d6e) (w 0xe6c007897712ce 0xfe421860d0006 0x3c55e81dd0781 0x2af401f83a50686)) (q (w 0xfe001800f0736 0xfc044809b00f1 0x4584001800d0736 0x11241c1403f85fa) (w 0x2ef40078acd0686 0x2d3457a40439086 0x2b14421803f0086 0xc1cd8abd0072)))) (q (q (q (w 0x40201ccab1001e 0xe4562800b001e 0x259422d85048073 0xe601c8882807f) (w 0x2bd40078e4300d5 0xbdc03181d08087 0x20bc0f08269023a 0x33c419b81d90062)) (q (w 0x10c00789310516 0x16dc3c34031958a 0x94c05781450d6e 0xc0ab873d0062) (w 0xc6562800f05d2 0x3c1a1847d2175 0x1754018c0310006 0x11635b843a8087))) (q (q (w 0x24b4027c2fd1199 0x210c43689630006 0x2a6c00b825680bb 0x2b14174815700ba) (w 0x10c2928031001e 0xc61cd8002802f 0x1c8a00bcab1002e 0x15c409d86d9007a)) (q (w 0xc6288e7b0346 0xaa4089403d9086 0x8a40cf815f06b2 0x3c14582ed01fa) (w 0x43640544043861e 0xc007800b04ea 0xc7c2818f4a80bb 0x196222838480c7)))))) (q (q (q (q (q (w 0x184031900701bd 0xdcc1fb90d91e96 0x9402e4061801e 0x5e00f80171086) (w 0x1a2012c4810015 0x2bd40018fdd00ce 0x210c0638bfe80bb 0x2dc5ff4063802e)) (q (w 0x18400540679086 0x5c03182bb00ce 0x9402e406195ea 0x7ec4d8402580c2) (w 0x18613a864880bb 0x2d2031c159002d 0xf34063830110aa 0xc7418b85711cf6))) (q (q (w 0x19e1068e5f0346 0x3c127800f0101 0x8345b18063063e 0x210c00b802500ce) (w 0x1ad41079008804b 0x2e4486880f701e6 0xeac50f8ced13de 0xc3c27a899f136a)) (q (w 0x5c001800f0516 0x9449890bb1086 0x2a031caf50006 0xf22030c00f00c2) (w 0x19e007828b0576 0x24c4033806100c5 0x18e03d8061804a 0x552033c0671261)))) (q (q (q (w 0xd3c17685c3074a 0x1cbc11c800f127e 0x210c0018063004a 0x3cc1234069802e) (w 0x13746ad80411722 0x1ae4218003001e 0x33b486883cb12fa 0x128c14e80b713de)) (q (w 0x1d8c1d882390bb6 0x1a400b806100c6 0x1ac4d84075801e 0x261c0354079932e) (w 0x10c4a6406b9356 0x1ac1d280f91722 0x27bc67690d100f2 0x18c39783b10472))) (q (q (w 0x144403480170006 0x3c0b9404380ea 0xf44aa406b816e 0x439c1d28869129a) (w 0xc030804300d6 0x2bd403a851100d2 0x1e0c254850a807b 0x3c1298ac505da)) (q (w 0x940318067007a 0x10e17683c4807b 0x8d2030c00f06dd 0x9601e800f004a) (w 0xf600780dd1261 0x5c4218c57004a 0x96723899c802f 0x349200bc017003d))))) (q (q (q (q (w 0x15bc40f40638192 0x19ac3df81710602 0x3e0c1068e7d0cf2 0x6fa033c0c91e4a) (w 0xc0c7938b9f0ade 0x19ac3df870f0602 0x1b6417340698cf2 0x1ae5e58147103e)) (q (w 0x1d60018ed11085 0x1e6467a82cd0e45 0x1e60018843103e 0x1c8a03ec0d30a99) (w 0x1aec67a86eb012a 0x395c3cc881f10ae 0x21e42182030006 0x23ac4a18aad08a1))) (q (q (w 0xe6c0078aa103be 0x1ca044c01f0006 0x210c007804d08fa 0x24c2026c089003e) (w 0x4bc02640738b0e 0x250a026c9311086 0x12402640898692 0x20e45628075003e)) (q (w 0x12600f800f009a 0x26d4691827520a9 0x2bd400f800f1266 0x3a1c3bf404d8092) (w 0x1e82046c6691286 0x3b4c387808d19da 0x210c68c804d1e32 0x12457a80c9003e)))) (q (q (q (w 0x2245a6805c809b 0x2bd44218565009a 0x21c5fb404d8092 0xf9c1f0893310f2) (w 0x3464270912f1cea 0x2bd406488431e46 0x172047c04d0092 0x210c026808f175a)) (q (w 0x1360248af50192 0x235c08c82970849 0x3c8688165033e 0xf9c20780490e5e) (w 0x15943bf86691cee 0x23e42180c9003e 0x39dc00e82030359 0x103c4a1806900a6))) (q (q (w 0x3246768d19009a 0x760248af51086 0x3c00e8275011d 0x1340248af5003e) (w 0x241c22785ba803b 0xa656280290952 0x76007804d003a 0x24c4791808702e1)) (q (w 0x39d48978d1919da 0x2bd406484e107ce 0xa4421801d0092 0x24c200ec00f009a) (w 0x7468c8ced00ce 0x12457a80c91086 0x22445b805c8053 0x12457a88430052))))))) (q (q (q (q (q (q (w 0xae4364404d803a 0x37cc37586ed0936 0x19c046805380c6 0x34644f78ced003e) (w 0x3244218003003a 0x16042b7804915ea 0x1362b2804d081e 0x210c0268daf0111)) (q (w 0x1360248af5003a 0x1e46c4866b1a8d 0xc4f78ced1086 0x2241068bf680bb) (w 0x32400e804d0052 0x76024884315ea 0x7600e886b1261 0x33c402480170a29))) (q (q (w 0x241c00e800f003e 0xd622280348053 0xa2026c1331589 0x3c00e8565006a) (w 0xdd41c24063803e 0x2ac41eb8519066e 0x25f40148bcb1096 0x744218063175a)) (q (w 0x2bd4064801f001e 0x4dc47a40298092 0x3c421858f114a 0xa42c1801d003e) (w 0x203c02240638092 0x23ec36c86ff07f6 0x51c17684a901d2 0x1a0c5628d732282)))) (q (q (q (w 0x1e9433486770ce2 0x210c00b800f0192 0xa42c18003003e 0x132022c063081e) (w 0xe6c022826500ea 0x3c00e828b0006 0x1caa00ec029003e 0x25f465f898d03fa)) (q (w 0x34646768f250ade 0x2bd40648843003a 0x12f467340298092 0x107c3f981fd0052) (w 0x32fc5d68f191da6 0x3c944be83e10082 0x7468c89ef19da 0x12457a80c91086))) (q (q (w 0xeac868871e8053 0x14a022c9ef19da 0x7468c89ef19da 0x103c0248af50192) (w 0x16042b780030052 0x1343358044809b 0x7468c856f0b02 0x12457a80c91086)) (q (w 0x39d402e40458006 0x114602811b225e 0x210c00e8d191e4a 0x1160248af50192) (w 0x11456282ed02a1 0xa600f800f0052 0x17147ff81a11a29 0x44bc5d687dd00d6))))) (q (q (q (q (w 0x33b48a08f231ae6 0x1a0c338873d0192 0xc02284df0f4a 0xa42c18843003a) (w 0x22cc08d8328809b 0x13445788550c9a 0x1e94334868309be 0x160c0228ac505da)) (q (w 0xc024801d0052 0x220c00f8843001e 0x153c01a401d802e 0x1c4007801d0016) (w 0x10c56240298006 0x3c20382bb0052 0x1174014c01f003a 0xd0c228800a806b))) (q (q (w 0x7415d800f006a 0x10e03d80359562 0xa402180731589 0xd400e82bb001e) (w 0xa6001839b159a 0xd6005854f01d5 0xaec00b858b01e9 0x24c2021c029003a)) (q (w 0xd600e8043006a 0x153c498833900c9 0xd400e800f0016 0x3d2c1448080806b) (w 0x1dfc17e831b016e 0x3c224800b0a9e 0x210c01a820d0576 0xa603d801d0052)))) (q (q (q (w 0x3c56282ed0101 0x220c00f8029003a 0x270c11a401d802e 0x2a9400e800f15ea) (w 0xd600e899c8053 0x3c4ce84311561 0xc1cd801d159a 0x7411a80291b5e)) (q (w 0x764218af5001e 0x2b3400e868d0069 0x5c44180030736 0x2bd200ec02f002f) (w 0x2b341d28aa50682 0x3c4ce80030736 0x24c404f88428053 0xa4084800f04ce))) (q (q (w 0x133c00e8021133a 0x740054021802e 0x19641f281d68053 0x210c872805519f2) (w 0xc6a017c0170006 0x216401783030186 0xd6421820d0b2a 0xbe06b80c3005d)) (q (w 0x183c3a284d51ac1 0x15472b806d10ae 0x30c0018843002e 0x3ec4574043862a) (w 0xdcc017804311e2 0xd442c800f0052 0x10444b3402f944a 0xbf4839896f00ae)))))) (q (q (q (q (q (w 0x258c4778af5001a 0xe6c01a8859005e 0xc0108843002e 0xce483d8f68805f) (w 0x3fa021caa51262 0x1f3a022c223060e 0x11602281fd0dbe 0xbc014804315e9)) (q (w 0x6c001839b159a 0x24e42088932805f 0x8400b800d11d6 0x7c420c40438006) (w 0x5c00783e101b2 0xeac43740499086 0x2d946b9811b10b2 0x35405d90870626))) (q (q (w 0xbc00b80030aee 0x114481404d9086 0x1f45b2811b001a 0xbc2bb8d7300aa) (w 0x5c01080031086 0xd341ea8868808b 0x40344328027074a 0xc00e80451136)) (q (w 0x2431e4027809a 0x674069860d0d7e 0x3c24a8bbb0092 0x35cc02a804d0236) (w 0xc421802f0aee 0x3b2c0214009802e 0x8400b800d0012 0xa413a823f0006)))) (q (q (q (w 0x26007804d004e 0x33d439386790db1 0xe9c1d487b90d9e 0xe6c00780550012) (w 0xbc2bb8b651ae6 0x9c0018843002e 0x2404c88648013 0x134001839b0052)) (q (w 0xc1cd8acd004e 0x215c8a7400995ea 0x5c421878d0f36 0xc2401540218446) (w 0x4441118021017a 0x9e02a83ad0756 0x3c9400e889b133e 0xc42180170012))) (q (q (w 0x3c9449780268057 0xc42180170012 0x17c0104027806a 0xeac01d81110fb6) (w 0x1540048f25075a 0x8600b88430006 0x3245008c0500b9 0x842bb811b0362)) (q (w 0x2479280550036 0x860018843002e 0x8487385bf1a31 0x86001800f004e) (w 0x33b44328d71170d 0x2400782750042 0xe6c566802b006a 0x1bc00b40218006))))) (q (q (q (q (w 0x24c401088430012 0xae0f38ab0804f 0xa40108027154a 0x24ba013c003074a) (w 0x267c87390810056 0x424001801d099e 0x2192017c0210012 0xe9409588690056)) (q (w 0x7401780271136 0x240018843002e 0xc1cd8acd0042 0x2462b80388013) (w 0x5c42184cf003a 0x384562401d9262 0xa400e8009001e 0x2401288828013))) (q (q (w 0x860048882803b 0xa012c01d15e9 0xfa013c017001a 0x212c28b84c7069a) (w 0xa6001801707ae 0xa432785171095 0xa014c0211eda 0x9c014402b98a2)) (q (w 0x210a012caf5004a 0x1404140278116 0x3c22483b1004e 0x7401080251eda) (w 0x74007807e803b 0xb4005401d95ea 0x106c2b2802a804b 0x9c8778930804f)))) (q (q (q (w 0x13c001402780ee 0x8c2014c8591086 0x206c3088f490756 0xb600188430c46) (w 0x86400381ed1321 0x1cf4004800f005a 0x1e00180171086 0xcd404b80150231)) (q (w 0x1edc11882d30066 0x5c42183ad001e 0xc1d580010006 0x5600c81188003) (w 0x438686230022 0x1cf44218fff000e 0x1fb43f486cb0006 0x2082000c6d70ff2))) (q (q (w 0x1014000887508fe 0x17842f188091022 0x8c3388fff0d96 0x210c006873d0012) (w 0xac2b485790006 0x1c8a000c07b002e 0x1e00b80030376 0x6605880ad0225)) (q (w 0x7401380290001 0x4408b40018762 0x100443a833115e2 0xc00b800d0012) (w 0x5457840119086 0x1e6c00883e3006e 0x6438883070612 0x1b644048811000e))))))))) (q (q (q (q (w 0x1cf400486db0d96 0x210c3068003001a 0x1e00b85790ad2 0xaa008ce7b1085) (w 0x740008011000e 0x217402588648003 0x3c01380290002 0x601280210016)) (q (w 0x3e8c1d882831549 0xf2c00080210036 0x15f40154001803e 0x1e0058001002e) (w 0x2e49880851561 0x1c7c26c8223137d 0x19ac8a780468023 0x4c1d58a010022))) (q (q (w 0x34a4004800d075a 0x40d88e6f1a66 0x4600b80031086 0x3b1479885b71b1d) (w 0x3c4f28247069a 0x2eac05c8d331a52 0x6c4020811701de 0x5c1d6800d0002)) (q (w 0x351c03c40138006 0x34a40098a01093e 0x2e40d88e6f1a66 0xc00b88431756) (w 0x2eac05b8c150002 0x3c13a809b0022 0x142008c0170002 0x5c0018843001a)))) (q (q (q (w 0x34ec18782408027 0x8ac009895d1e7e 0x4402d80e1000a 0x40d88d331262) (w 0x2c007800704ea 0x2bd400180171086 0x160048883003e 0x1600280590001)) (q (w 0x2aa005cacd007a 0x145c1a683d7007e 0x32c00b8003098e 0x160028003002e) (w 0x19a40da8fe309ed 0xb4424a8df10de2 0x168456286bf045e 0x183442c801b154a))) (q (q (w 0x4007800d000a 0x1c00b80031086 0x220c00580770016 0x1601883cb0012) (w 0x144ce400780c2 0x5c5858000800b 0xb74718884a8003 0x391c57a83d70002)) (q (w 0x24c4002800320b2 0x18b40048883000e 0x642 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3612,(R u1 Z6 1),(R u1 Z6 1)⟩,Z871,Z1787,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3921,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1973 7) 37),Z2769⟩,⟨⟨Z526,Z3994,Z526,Z526⟩,(R u57 Z1244 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,Z1542,Z2347,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z918,Z1845,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),Z3938,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u31 (R u7 Z1146 7) 31),Z2048,Z2794⟩,⟨⟨Z585,Z4012,Z585,Z585⟩,Z1320,Z2258,(R u121 Z3026 121)⟩,⟨⟨Z759,Z4100,Z759,Z759⟩,(R u31 (R u27 Z1564 27) 31),Z2371,Z3324⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,Z982,(R u37 Z1885 37),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z447,Z3957,Z447,Z447⟩,Z1195,(R u57 Z2080 57),Z2813⟩,⟨⟨(R Z623 u5 5),Z4031,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1436,Z2274,(R u57 Z3111 57)⟩,⟨⟨Z779,Z4120,Z779,Z779⟩,(R (R Z1654 u95 95) u128 128),Z2389,Z3388⟩⟩,⟨⟨⟨Z293,Z3901,Z293,Z293⟩,(R Z1046 u5 5),(R u37 Z1911 37),(R u101 Z2729 101)⟩,⟨⟨Z479,Z3975,Z479,Z479⟩,Z1215,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2859⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4064,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R Z1499 u95 95),(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨⟨Z804,Z4140,Z804,Z804⟩,Z1726,Z2437,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z877,Z1813,(R Z2486 u128 128)⟩,⟨⟨(R u7 Z338 7),Z3925,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1118,(R u101 (R u71 Z1999 71) 101),Z2773⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,(R u57 (R u27 Z1251 27) 57),Z2219,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z720 7),Z4088,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1546,Z2353,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3701,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z924,Z1857,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z389 1),Z3942,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2054,Z2798⟩,⟨⟨Z592,Z4016,Z592,Z592⟩,(R (R Z1339 u82 82) u122 122),Z2262,(R u121 Z3037 121)⟩,⟨⟨Z765,Z4105,Z765,Z765⟩,(R u31 Z1569 31),Z2375,Z3351⟩⟩,⟨⟨⟨Z184,Z3854,Z184,Z184⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z453,Z3961,Z453,Z453⟩,Z1199,(R u121 Z2096 121),Z2830⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4051,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1440,(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨⟨Z790,Z4125,Z790,Z790⟩,(R Z1658 u128 128),Z2408,Z3415⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3907,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1072 u69 69) u81 81),(R u101 Z1932 101),Z2753⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3980,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1221,(R Z2164 u122 122),Z2875⟩,⟨⟨Z687,Z4068,Z687,Z687⟩,Z1530,Z2332,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z814 1),Z4145,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1734,(R (R Z2457 u44 44) u176 176),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,Z1819,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z342 7),Z3930,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1126,Z2025,Z2783⟩,⟨⟨Z557,Z4004,Z557,Z557⟩,(R (R (R Z1282 u73 73) u81 81) u91 91),Z2250,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u71 Z733 71),Z4092,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u31 Z1555 31),Z2361,(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,Z940,(R Z1868 u116 116),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨⟨(R u1 Z402 1),Z3947,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1183,Z2059,Z2803⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,(R u27 Z1355 27),Z2266,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z771,Z4110,Z771,Z771⟩,Z1606,Z2379,Z3372⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3870,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1019 u82 82) u116 116),(R u101 Z1899 101),Z2700⟩,⟨⟨Z457,Z3966,Z457,Z457⟩,Z1203,Z2122,Z2837⟩,⟨⟨Z653,Z4055,Z653,Z653⟩,(R Z1445 u91 91),(R u37 Z2290 37),(R u121 Z3132 121)⟩,⟨⟨Z796,Z4131,Z796,Z796⟩,(R u37 (R u1 Z1677 1) 37),Z2420,Z3425⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3911,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1083,(R u101 Z1936 101),Z2758⟩,⟨⟨Z494,Z3985,Z494,Z494⟩,Z1225,(R Z2169 u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z696,Z4072,Z696,Z696⟩,Z1534,Z2339,Z3192⟩,⟨⟨(R u1 Z823 1),Z4156,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1750,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,Z885,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2541⟩,⟨⟨(R u71 Z362 71),Z3934,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2031,Z2790⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4008,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2254,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z746 71),Z4096,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u31 (R u27 Z1559 27) 31),Z2367,Z3319⟩⟩,⟨⟨⟨Z157,Z3756,Z157,Z157⟩,Z970,(R u37 Z1876 37),Z2613⟩,⟨⟨Z441,Z3951,Z441,Z441⟩,Z1189,(R u57 Z2067 57),Z2807⟩,⟨⟨Z605,Z4026,Z605,Z605⟩,Z1432,Z2270,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,Z1644,Z2383,Z3382⟩⟩,⟨⟨⟨Z264,Z3897,Z264,Z264⟩,Z1023,(R u37 Z1907 37),(R u37 Z2712 37)⟩,⟨⟨Z462,Z3971,Z462,Z462⟩,Z1209,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4059,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R Z1495 u95 95),(R u101 Z2307 101),(R u121 Z3142 121)⟩,⟨⟨Z800,Z4136,Z800,Z800⟩,(R u101 (R u65 Z1703 65) 101),Z2432,Z3445⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3915,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1940 101),Z2765⟩,⟨⟨(R u27 Z503 27),Z3990,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1231,Z2188,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z701,Z4078,Z701,Z701⟩,Z1538,Z2343,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z865,Z4163,Z865,Z865⟩,(R Z1761 u66 66),Z2468,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,Z873,Z1788,Z2483⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3922,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1105,(R u37 (R u7 Z1974 7) 37),Z2770⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z3995,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R u57 Z1245 57),Z2197,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4085,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z1543,Z2348,(R u31 Z3226 31)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u27 Z919 27),Z1849,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z3939,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2049,Z2795⟩,⟨⟨Z588,Z4013,Z588,Z588⟩,(R (R Z1336 u82 82) u122 122),Z2259,(R u121 Z3027 121)⟩,⟨⟨Z761,Z4101,Z761,Z761⟩,(R u31 (R u27 Z1565 27) 31),Z2372,Z3325⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z2639⟩,⟨⟨Z450,Z3958,Z450,Z450⟩,Z1196,(R u57 Z2083 57),Z2815⟩,⟨⟨(R Z625 u5 5),Z4032,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1437,Z2275,(R u57 Z3112 57)⟩,⟨⟨Z780,Z4121,Z780,Z780⟩,(R (R Z1655 u95 95) u128 128),Z2392,Z3390⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3902,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1049 u5 5),(R u37 Z1913 37),(R u101 Z2736 101)⟩,⟨⟨Z482,Z3976,Z482,Z482⟩,Z1217,Z2154,Z2862⟩,⟨⟨Z680,Z4065,Z680,Z680⟩,Z1527,Z2325,Z3158⟩,⟨⟨Z806,Z4141,Z806,Z806⟩,Z1728,Z2439,Z3475⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3639,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z878,Z1814,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z339 7),Z3926,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u82 82),(R u101 (R u71 Z2000 71) 101),Z2776⟩,⟨⟨Z547,Z4001,Z547,Z547⟩,(R u57 Z1253 57),Z2220,(R u57 Z2926 57)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4089,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,Z1551,Z2354,(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z926 27),(R Z1865 u116 116),(R (R (R Z2590 u82 82) u113 113) u116 116)⟩,⟨⟨(R u1 Z392 1),Z3944,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),Z2055,Z2799⟩,⟨⟨Z593,Z4018,Z593,Z593⟩,(R (R Z1340 u82 82) u122 122),Z2263,(R u121 Z3039 121)⟩,⟨⟨Z768,Z4106,Z768,Z768⟩,(R u31 (R u27 Z1571 27) 31),Z2376,Z3352⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,Z1004,(R u101 Z1892 101),(R (R Z2644 u113 113) u116 116)⟩,⟨⟨Z454,Z3962,Z454,Z454⟩,Z1200,(R u121 Z2102 121),Z2832⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4052,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1442 u91 91),(R u37 Z2284 37),(R u57 Z3123 57)⟩,⟨⟨Z791,Z4126,Z791,Z791⟩,Z1659,Z2411,Z3417⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3908,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1075 u69 69) u81 81),(R u101 Z1933 101),Z2754⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3981,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1222,(R Z2166 u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z688,Z4069,Z688,Z688⟩,Z1531,Z2333,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z817 1),Z4148,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1735,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,Z1822,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z343 7),Z3931,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1127 u82 82),Z2026,Z2784⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4005,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1288,Z2251,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z736 71),Z4093,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u31 Z1556 31),Z2362,(R Z3263 u95 95)⟩⟩,⟨⟨⟨Z152,Z3752,Z152,Z152⟩,Z950,(R Z1869 u116 116),Z2594⟩,⟨⟨(R u1 Z405 1),Z3948,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1184,Z2060,Z2804⟩,⟨⟨Z597,Z4022,Z597,Z597⟩,(R u31 (R u27 Z1358 27) 31),Z2267,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z772,Z4111,Z772,Z772⟩,(R u31 Z1614 31),Z2380,Z3373⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3872,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨⟨Z458,Z3967,Z458,Z458⟩,Z1204,Z2124,Z2839⟩,⟨⟨Z663,Z4056,Z663,Z663⟩,Z1447,(R u37 Z2291 37),(R u121 Z3136 121)⟩,⟨⟨Z797,Z4132,Z797,Z797⟩,(R u37 (R u1 Z1678 1) 37),Z2421,Z3427⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3912,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1088,(R u101 Z1937 101),Z2760⟩,⟨⟨(R u27 Z496 27),Z3986,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1226,Z2170,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z697,Z4073,Z697,Z697⟩,Z1535,Z2340,Z3193⟩,⟨⟨(R u1 Z827 1),Z4157,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1752,Z2462,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,Z887,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2548⟩,⟨⟨(R u71 Z364 71),Z3935,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u31 (R u7 Z1137 7) 31),Z2033,Z2791⟩,⟨⟨Z574,Z4009,Z574,Z574⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z749 71),Z4097,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u31 (R u27 Z1560 27) 31),Z2368,Z3321⟩⟩,⟨⟨⟨Z158,Z3757,Z158,Z158⟩,Z971,(R u37 Z1880 37),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z443,Z3952,Z443,Z443⟩,Z1191,(R u57 Z2070 57),Z2808⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1433,Z2271,Z3105⟩,⟨⟨Z776,Z4115,Z776,Z776⟩,Z1646,Z2385,Z3384⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3898,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1028,(R u37 Z1908 37),(R u37 Z2714 37)⟩,⟨⟨Z464,Z3972,Z464,Z464⟩,Z1210,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2855⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4060,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R Z1496 u95 95),(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨Z801,Z4137,Z801,Z801⟩,Z1712,Z2433,Z3446⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3916,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1941 101),Z2766⟩,⟨⟨(R u27 Z509 27),Z3991,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z702,Z4079,Z702,Z702⟩,Z1539,Z2344,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z866,Z4164,Z866,Z866⟩,(R Z1763 u66 66),Z2470,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,Z875,Z1791,(R Z2484 u128 128)⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,Z1106,(R u101 (R u71 Z1988 71) 101),Z2771⟩,⟨⟨(R (R Z543 u73 73) u91 91),Z3996,(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,(R u57 (R u27 Z1248 27) 57),Z2217,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z714 7),Z4086,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1544,Z2349,(R u31 Z3231 31)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,Z1851,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),Z3940,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u31 (R u7 Z1149 7) 31),Z2051,Z2796⟩,⟨⟨Z590,Z4014,Z590,Z590⟩,(R Z1337 u122 122),Z2260,(R u121 Z3028 121)⟩,⟨⟨Z762,Z4102,Z762,Z762⟩,(R u31 (R u27 Z1566 27) 31),Z2373,Z3327⟩⟩,⟨⟨⟨Z163,Z3824,Z163,Z163⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨Z451,Z3959,Z451,Z451⟩,Z1197,Z2086,Z2817⟩,⟨⟨Z628,Z4033,Z628,Z628⟩,Z1438,Z2276,(R u57 Z3116 57)⟩,⟨⟨Z782,Z4122,Z782,Z782⟩,(R (R Z1656 u95 95) u128 128),Z2404,Z3412⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3903,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1051,(R u37 Z1914 37),(R u101 Z2742 101)⟩,⟨⟨Z485,Z3978,Z485,Z485⟩,Z1219,Z2156,Z2863⟩,⟨⟨Z682,Z4066,Z682,Z682⟩,Z1528,Z2329,Z3166⟩,⟨⟨Z808,Z4143,Z808,Z808⟩,Z1729,Z2450,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,Z1817,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z340 7),Z3927,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u82 82),Z2011,Z2780⟩,⟨⟨Z548,Z4002,Z548,Z548⟩,(R u57 Z1254 57),Z2221,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z723 7),Z4090,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1552,Z2356,(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3743,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u27 Z932 27),Z1866,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R u1 Z396 1),Z3945,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),Z2056,Z2801⟩,⟨⟨Z594,Z4019,Z594,Z594⟩,(R u31 (R u27 Z1352 27) 31),Z2264,(R Z3050 u91 91)⟩,⟨⟨Z769,Z4107,Z769,Z769⟩,(R u31 (R u27 Z1572 27) 31),Z2377,Z3353⟩⟩,⟨⟨⟨Z186,Z3867,Z186,Z186⟩,(R Z1017 u82 82),(R u101 Z1895 101),(R Z2645 u116 116)⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,Z1201,(R Z2112 u73 73),Z2833⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4053,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R Z1443 u91 91),(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨⟨Z794,Z4128,Z794,Z794⟩,(R u37 (R u1 Z1666 1) 37),Z2414,Z3420⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3909,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R u101 Z1934 101),Z2755⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3983,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1223,(R Z2167 u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z693,Z4070,Z693,Z693⟩,Z1532,Z2335,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R u1 Z819 1),Z4149,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1737,(R (R Z2459 u64 64) u176 176),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,Z883,Z1825,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z344 7),Z3932,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1128 u82 82),Z2028,Z2786⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4006,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1296,Z2252,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z740 71),Z4094,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u31 Z1557 31),Z2365,Z3317⟩⟩,⟨⟨⟨Z155,Z3753,Z155,Z155⟩,(R (R Z964 u81 81) u91 91),(R Z1870 u116 116),Z2606⟩,⟨⟨(R Z410 u137 137),Z3949,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1186,Z2061,Z2805⟩,⟨⟨Z598,Z4023,Z598,Z598⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2268,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2381,Z3375⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3895,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1021 u116 116),(R u101 (R Z1904 u69 69) 101),(R u37 Z2706 37)⟩,⟨⟨Z459,Z3968,Z459,Z459⟩,Z1205,Z2126,Z2841⟩,⟨⟨Z665,Z4057,Z665,Z665⟩,(R (R Z1472 u30 30) u157 157),(R Z2299 u173 173),(R u121 Z3137 121)⟩,⟨⟨Z798,Z4133,Z798,Z798⟩,(R u101 (R u65 Z1692 65) 101),Z2427,Z3430⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3913,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1089,(R u101 Z1938 101),Z2762⟩,⟨⟨Z497,Z3987,Z497,Z497⟩,Z1227,Z2181,Z2888⟩,⟨⟨Z699,Z4075,Z699,Z699⟩,Z1536,Z2341,Z3204⟩,⟨⟨(R u1 Z828 1),Z4158,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1755,Z2463,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,Z889,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2560⟩,⟨⟨(R u71 Z365 71),Z3936,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),Z2034,Z2792⟩,⟨⟨Z583,Z4010,Z583,Z583⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2256,(R u121 Z2944 121)⟩,⟨⟨(R Z754 u95 95),Z4098,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u31 Z1562 31),Z2369,Z3322⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,Z973,(R u37 Z1882 37),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z444,Z3954,Z444,Z444⟩,Z1193,(R u57 Z2074 57),Z2810⟩,⟨⟨(R Z620 u5 5),Z4029,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1434,Z2272,(R u57 Z3106 57)⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1649,Z2386,Z3385⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3899,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1032,(R u37 Z1909 37),(R u37 Z2716 37)⟩,⟨⟨Z465,Z3973,Z465,Z465⟩,Z1212,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2856⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4061,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R Z1497 u95 95),(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨Z802,Z4138,Z802,Z802⟩,Z1723,Z2434,Z3469⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3919,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1100 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),Z2767⟩,⟨⟨(R u27 Z512 27),Z3992,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2908 u116 116)⟩,⟨⟨Z703,Z4080,Z703,Z703⟩,Z1540,Z2345,(R Z3209 u122 122)⟩,⟨⟨Z868,Z4167,Z868,Z868⟩,Z1765,Z2472,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,Z876,Z1799,(R Z2485 u128 128)⟩,⟨⟨(R u7 Z336 7),Z3924,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1112,(R u101 (R u71 Z1997 71) 101),Z2772⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z3997,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R u57 (R u27 Z1250 27) 57),Z2218,(R u57 Z2924 57)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4087,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z1545,Z2351,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u27 Z922 27),Z1855,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z386,Z3941,Z386,Z386⟩,(R u71 Z1165 71),Z2052,Z2797⟩,⟨⟨Z591,Z4015,Z591,Z591⟩,(R (R Z1338 u82 82) u122 122),Z2261,(R u121 Z3036 121)⟩,⟨⟨Z764,Z4103,Z764,Z764⟩,(R u31 Z1568 31),Z2374,Z3328⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1890 101),(R (R Z2642 u113 113) u116 116)⟩,⟨⟨Z452,Z3960,Z452,Z452⟩,Z1198,(R u121 Z2093 121),Z2829⟩,⟨⟨Z635,Z4050,Z635,Z635⟩,Z1439,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨Z787,Z4124,Z787,Z787⟩,(R (R Z1657 u95 95) u128 128),Z2406,Z3413⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3904,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1058,(R u37 Z1915 37),(R u101 Z2746 101)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3979,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1220,Z2158,Z2869⟩,⟨⟨Z685,Z4067,Z685,Z685⟩,Z1529,Z2330,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z809,Z4144,Z809,Z809⟩,Z1732,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1818,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z341 7),Z3928,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1125 u82 82),Z2022,Z2781⟩,⟨⟨Z551,Z4003,Z551,Z551⟩,(R u121 Z1268 121),Z2222,(R u57 Z2928 57)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4091,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u31 (R u27 Z1554 27) 31),Z2359,(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u27 Z935 27),(R Z1867 u116 116),(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨(R u1 Z398 1),Z3946,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,Z2057,Z2802⟩,⟨⟨Z595,Z4020,Z595,Z595⟩,(R u31 (R u27 Z1353 27) 31),Z2265,Z3052⟩,⟨⟨Z770,Z4108,Z770,Z770⟩,(R u31 Z1577 31),Z2378,Z3359⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,(R (R Z1018 u82 82) u116 116),(R u101 Z1898 101),(R Z2646 u113 113)⟩,⟨⟨Z456,Z3965,Z456,Z456⟩,Z1202,Z2117,Z2834⟩,⟨⟨Z652,Z4054,Z652,Z652⟩,(R Z1444 u91 91),(R u37 Z2287 37),Z3129⟩,⟨⟨Z795,Z4130,Z795,Z795⟩,(R u37 (R u1 Z1672 1) 37),Z2418,Z3424⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3910,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1077,(R u101 Z1935 101),Z2757⟩,⟨⟨Z493,Z3984,Z493,Z493⟩,Z1224,(R Z2168 u122 122),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z694,Z4071,Z694,Z694⟩,Z1533,Z2336,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z821 1),Z4154,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,Z884,Z1831,(R u57 Z2506 57)⟩,⟨⟨(R Z360 u136 136),Z3933,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1129,Z2029,Z2788⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4007,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2253,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z742 71),Z4095,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u31 (R u27 Z1558 27) 31),Z2366,Z3318⟩⟩,⟨⟨⟨Z156,Z3754,Z156,Z156⟩,(R (R Z969 u81 81) u91 91),(R u37 Z1875 37),Z2610⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,Z1187,Z2064,Z2806⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,Z1431,Z2269,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z774,Z4113,Z774,Z774⟩,Z1643,Z2382,Z3380⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,(R (R Z1022 u82 82) u116 116),(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨Z460,Z3969,Z460,Z460⟩,Z1206,Z2135,Z2843⟩,⟨⟨Z667,Z4058,Z667,Z667⟩,(R Z1494 u95 95),(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨⟨Z799,Z4134,Z799,Z799⟩,(R u101 (R u65 Z1698 65) 101),Z2430,Z3443⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3914,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1095,(R u101 Z1939 101),Z2764⟩,⟨⟨(R u27 Z499 27),Z3989,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1228,Z2185,Z2889⟩,⟨⟨Z700,Z4077,Z700,Z700⟩,Z1537,Z2342,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z833 u145 145),Z4160,(R Z833 u145 145),(R Z833 u145 145)⟩,(R Z1760 u66 66),Z2465,Z3550⟩⟩⟩,⟨⟨⟨⟨Z88,Z3670,Z88,Z88⟩,Z917,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z366 71),Z3937,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u31 (R u7 Z1143 7) 31),Z2035,Z2793⟩,⟨⟨Z584,Z4011,Z584,Z584⟩,Z1317,Z2257,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z758,Z4099,Z758,Z758⟩,(R u31 Z1563 31),Z2370,Z3323⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,Z976,(R u37 Z1883 37),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z446,Z3956,Z446,Z446⟩,Z1194,(R u57 Z2076 57),Z2811⟩,⟨⟨(R Z621 u5 5),Z4030,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1435,Z2273,(R u57 Z3110 57)⟩,⟨⟨Z778,Z4118,Z778,Z778⟩,(R Z1653 u95 95),Z2388,Z3386⟩⟩,⟨⟨⟨Z287,Z3900,Z287,Z287⟩,Z1034,(R u37 Z1910 37),(R Z2722 u181 181)⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,Z1213,(R (R Z2142 u58 58) u170 170),Z2858⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z4063,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,Z1498,(R u101 Z2317 101),(R u121 Z3149 121)⟩,⟨⟨Z803,Z4139,Z803,Z803⟩,Z1724,Z2435,Z3470⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3920,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1101 u30 30) u150 150),(R u37 (R u7 Z1971 7) 37),Z2768⟩,⟨⟨Z515,Z3993,Z515,Z515⟩,(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2909 u128 128)⟩,⟨⟨Z704,Z4083,Z704,Z704⟩,Z1541,Z2346,(R (R Z3210 u122 122) u128 128)⟩,⟨Z869,Z1773,Z2476,Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
