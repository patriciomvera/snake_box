import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2221899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139651399532616) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 62128917192721) (lf 8255266875)) (node (lf 3288473609) (lf 62126769446953) (lf 14832853147) (lf 3227943)) (node (lf 7969714099905612644488) (lf 1135012671898730652) (lf 9371950412022486253726) (lf 1105999)) (node (lf 35736342700049) (lf 40136939708425) (lf 893005) (lf 12215287860))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 7181000739) (lf 6107586579) (lf 69827243663455)) (node (lf 5570207763) (lf 3959840787) (lf 68725718556749) (lf 3293511)) (node (lf 18143888187405) (lf 140200686117039) (lf 1013430876934635680) (lf 85772107743256)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 140203907735787) (lf 1491011))) (node (node (node (lf 40133852274697) (lf 138554572243056) (lf 40133852274697) (lf 40133852274697)) (lf 59376446767116) (lf 1761367) (lf 3195139)) (node (lf 46732801155093) (lf 12953510041) (lf 123709890928797) (lf 3277149)) (node (lf 8117414157133615890572) (lf 4362584096) (lf 16040911047) (lf 139648178307096)) (node (lf 1351843) (lf 5436448837) (lf 508967238280806448) (lf 116560715481146))) (node (node (lf 385041) (lf 16040452267) (lf 123709622493385) (lf 3162383)) (node (lf 118209782161559) (lf 105016045559963) (lf 69825498701855) (lf 10470088732)) (node (lf 12819095703) (lf 5704818693) (lf 15906726059) (lf 139648446742556)) (node (lf 2751766533) (lf 8707854109071898083468) (lf 1007667) (lf 138551351017536)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033172047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 123709085556937) (lf 68727664902236)) (node (lf 5436219409) (lf 132503030849705) (lf 53332555817045) (lf 3309875)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 53332622934096) (lf 14362001415)) (node (lf 87045020344130017658339344) (lf 40136872591368) (lf 131957302051020) (lf 109963242962996))) (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 46734814781461) (lf 572024230805094462)) (node (lf 1220629) (lf 3557179412) (lf 105180088500219139439820828) (lf 3244363)) (node (lf 414348759850500116) (lf 140200551866551) (lf 7315431461) (lf 102264782405656)) (node (lf 8265006124671624773784) (lf 876621) (lf 140203773485287) (lf 14228570196))) (node (node (lf 79791760605864921497911300) (lf 4228259887) (lf 531476438915268630) (lf 3285391)) (node (lf 46732801122309) (lf 12148088985) (lf 139103053717709) (lf 3342687)) (node (lf 4228128799) (lf 12953575613) (lf 132506789404841) (lf 102265050841116)) (node (lf 1351717) (lf 5167947789) (lf 132507192107217) (lf 131953878499386))) (node (node (lf 1433745) (lf 8781505959783715651750) (lf 1008925627905638600) (lf 3293455)) (node (lf 18143619768341) (lf 104466155389082) (lf 105785658228184424664121374) (lf 12080701492)) (node (lf 18144022470681) (lf 14228750533) (lf 7584194667) (lf 105564391079976)) (node (lf 3557072901) (lf 778319) (lf 974951) (lf 14362001475)))) (node (node (node (node (lf 1409359877) (lf 16107044943) (lf 1409359877) (lf 1409359877)) (lf 26391030841352) (lf 123709085524113) (lf 8389492828)) (node (lf 10805715081) (lf 132503030800529) (lf 51133398294557) (lf 3326271)) (node (lf 120409073885339) (lf 69823216705567) (lf 123710025212121) (lf 15435874311)) (node (lf 123705863954589) (lf 119310502125765) (lf 69826572574823) (lf 117659824472116))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 3288637453) (lf 46734747664404) (lf 140203773386943)) (node (lf 29139004465171) (lf 12685058197) (lf 123709890978005) (lf 3211601)) (node (lf 103914654638235) (lf 140200551833759) (lf 557092) (lf 10201194520)) (node (lf 2617548835) (lf 1695949) (lf 9372022478413690945710) (lf 16107618416))) (node (node (lf 1155085) (lf 4228243495) (lf 118761685827734) (lf 3178761)) (node (lf 117110136316053) (lf 105565331456152) (lf 8265136760400524181660) (lf 3309935)) (node (lf 4228112407) (lf 565315) (lf 128108541313192) (lf 10469629980)) (node (lf 3557072931) (lf 14832771277) (lf 8892402629997261095088) (lf 109964048269376))) (node (node (lf 1695903) (lf 35737416622121) (lf 6376104027) (lf 3227927)) (node (lf 17593863946260) (lf 103916399665309) (lf 123710025195679) (lf 12483354682)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 8389501035) (lf 13892911144)) (node (lf 56627600613411) (lf 1827023) (lf 7986798679) (lf 16912449603)))) (node (node (node (node (lf 2483134469) (lf 17046683727) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 6107603027) (lf 16980345020)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 53332555767837) (lf 3227973)) (node (lf 119859250970779) (lf 106115691405487) (lf 1013431976714764496) (lf 16912449543)) (node (lf 123705863938201) (lf 128106595147913) (lf 110620845065368920025317422) (lf 138550545711156))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 26391097933836) (lf 120960776315028) (lf 140203706269886)) (node (lf 29139004497941) (lf 12953510069) (lf 121510733455517) (lf 3293523)) (node (lf 8117288054694580748428) (lf 1581121) (lf 64878568857670) (lf 123155503644696)) (node (lf 3422871587) (lf 1925327) (lf 62129856716849) (lf 12482797626))) (node (node (lf 9887797112474236461060) (lf 12819243183) (lf 119311441764505) (lf 3178765)) (node (lf 47830433718291) (lf 549473243359494186) (lf 69825498701915) (lf 3219847)) (node (lf 14966595743) (lf 5167980613) (lf 8255299691) (lf 123155772080156)) (node (lf 2751766533) (lf 15906480325) (lf 1007735) (lf 117660629778496))) (node (node (lf 1140957193) (lf 7583703081) (lf 8255168603) (lf 3244315)) (node (lf 10268893333) (lf 139101174472885) (lf 140202699612319) (lf 1105987)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 68727060930637) (lf 126455112319016)) (node (lf 10847144907794593103878) (lf 62128917192781) (lf 8389615675) (lf 117661166649416))))) (node (node (node (node (node (lf 548869) (lf 14227767375) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 101553310987325458780586000) (lf 8255135803)) (node (lf 5435957257) (lf 62125695639569) (lf 14967070875) (lf 3309863)) (node (lf 1269787) (lf 1564735) (lf 1843297) (lf 1695879)) (node (lf 53328528744465) (lf 44535120453641) (lf 8389501005) (lf 102266661453876))) (node (node (node (lf 2508919334607006007301) (lf 131955623329876) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7181131819) (lf 102157552558725185994768402) (lf 69827243663423)) (node (lf 1812127763) (lf 11289668610479358230546) (lf 51132995575837) (lf 3342663)) (node (lf 51129505521685) (lf 140200686117023) (lf 1925351) (lf 92369177608216)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 140203907735783) (lf 13423263816))) (node (node (node (lf 40134926016521) (lf 139654083887216) (lf 40134926016521) (lf 40134926016521)) (lf 59376849420300) (lf 531476438915366982) (lf 3227907)) (node (lf 29139004465157) (lf 12282306713) (lf 139103322218701) (lf 3211615)) (node (lf 1302559) (lf 35738289045536) (lf 15503777959) (lf 92369446043676)) (node (lf 11476983971) (lf 6241787981) (lf 62129789599792) (lf 117660227125306))) (node (node (lf 9961593105864873607174) (lf 12819226791) (lf 123709622493337) (lf 3211535)) (node (lf 819742003801809030) (lf 104466222637226) (lf 69825364451415) (lf 11274616839)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 1958123) (lf 98967321215016)) (node (lf 3557072901) (lf 1695823) (lf 679987) (lf 139650862661696)))) (node (node (node (node (lf 1335431) (lf 15034081376) (lf 1335431) (lf 1335431)) (lf 216195324652584968) (lf 132505178579145) (lf 8389607532)) (node (lf 2951695242168969035784) (lf 132504104607919) (lf 68725987057755) (lf 3211583)) (node (lf 10404369013426501148690) (lf 69823350956079) (lf 53332622934048) (lf 14362402902)) (node (lf 87046200935750735069642768) (lf 43985364631560) (lf 138554371817676) (lf 12080242740))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 51132995510293) (lf 572024230804963390)) (node (lf 15944596496403) (lf 29140413874196) (lf 105181121531399715726917660) (lf 3260747)) (node (lf 414348759850500108) (lf 140200551866543) (lf 884804) (lf 105563317338136)) (node (lf 8265006124671624741008) (lf 745539) (lf 140203773485231) (lf 14362787926))) (node (node (lf 110511187435657) (lf 7449485359) (lf 122060287959238) (lf 3293443)) (node (lf 83418980732527781374738436) (lf 12953395353) (lf 121510330736797) (lf 3211631)) (node (lf 6375612447) (lf 12953575585) (lf 128108608430249) (lf 105563585773596)) (node (lf 2751766563) (lf 7315628109) (lf 132507057660081) (lf 138550948364346))) (node (node (lf 1302663) (lf 1450033) (lf 977398781112287384) (lf 3326223)) (node (lf 13745439023113) (lf 106115557187765) (lf 105785658223678075989245982) (lf 1490951)) (node (lf 35736342749213) (lf 1630279) (lf 68727060930667) (lf 11274838056)) (node (lf 99517145063587) (lf 909391) (lf 974935) (lf 15033172035)))) (node (node (node (node (lf 2483101701) (lf 16107823216) (lf 2483101701) (lf 2483101701)) (lf 26391030824968) (lf 132505178546321) (lf 139104127525053)) (node (lf 11879456905) (lf 132504104607889) (lf 68725718605853) (lf 3350935)) (node (lf 120409073901723) (lf 11732417495893935505438) (lf 123710025212113) (lf 15436144742)) (node (lf 123705863954585) (lf 110514274869385) (lf 69826572574767) (lf 123157382692916))) (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (lf 7315267621) (lf 50583239688212) (lf 17114710238)) (node (lf 46731190509587) (lf 12148056213) (lf 139103322218715) (lf 3244369)) (node (lf 121506572230805) (lf 7084410014100092207262) (lf 7248314404) (lf 13892780056)) (node (lf 2885984291) (lf 1794253) (lf 1974385) (lf 16912924796))) (node (node (lf 1946296333) (lf 7449468967) (lf 122060220711062) (lf 3211529)) (node (lf 117110136348821) (lf 105565197238424) (lf 9298154428528259072156) (lf 3342703)) (node (lf 6375596055) (lf 581699) (lf 1925227) (lf 13892812828)) (node (lf 303139) (lf 15906513101) (lf 1085498367919390896) (lf 12885549120))) (node (node (lf 1695919) (lf 62126769446959) (lf 6241869907) (lf 3277079)) (node (lf 13745371906056) (lf 139100906021045) (lf 140202833862871) (lf 12885426183)) (node (lf 53330676293663) (lf 98531217821735768159698950) (lf 8389533805) (lf 116559507521576)) (node (lf 56628003282983) (lf 1958095) (lf 8523849851) (lf 17046683715)))) (node (node (node (node (lf 4630618117) (lf 17047347326) (lf 4630618117) (lf 4630618117)) (lf 1400875) (lf 5704933395) (lf 139104060407996)) (node (lf 1543675923) (lf 3557187619) (lf 68725987057741) (lf 3211591)) (node (lf 1286173) (lf 106115691405471) (lf 1013431976714764448) (lf 16912539772)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 139650057355316))) (node (node (node (lf 40133852209157) (lf 131956831289446) (lf 40133852209157) (lf 40133852209157)) (lf 59376849469476) (lf 118761551593620) (lf 140203706269886)) (node (lf 46731190542357) (lf 12282405033) (lf 139103053766813) (lf 3178845)) (node (lf 8117414157133615939732) (lf 35738356162593) (lf 64878568857638) (lf 126454038577176)) (node (lf 3422904355) (lf 1925339) (lf 62129722499121) (lf 109963645616186))) (node (node (lf 112710479126669) (lf 16040468655) (lf 123709622509769) (lf 3195149)) (node (lf 47830836387863) (lf 549473243359494170) (lf 53332690034719) (lf 10200743943)) (node (lf 10671579287) (lf 5704851525) (lf 549499634927362090) (lf 126454307012636)) (node (lf 335909) (lf 13758931085) (lf 974931) (lf 123158187999296))) (node (node (lf 2214731789) (lf 4362477585) (lf 6376087579) (lf 3178785)) (node (lf 10805780629) (lf 139101174472861) (lf 140202699579551) (lf 13422362631)) (node (lf 35736342732817) (lf 1035945575865442438) (lf 8389533805) (lf 131952670539816)) (node (lf 127005875314855) (lf 62128917192777) (lf 8523833451) (lf 123158724870216))))) (node (node (node (node (node (lf 286739) (lf 14228774996) (lf 286739) (lf 286739)) (lf 1384489) (lf 101553901283135817486237712) (lf 2072701)) (node (lf 3288604689) (lf 62126769446929) (lf 122060556427418) (lf 3326247)) (node (lf 32437539397651) (lf 35738356244527) (lf 53332690051105) (lf 14227767303)) (node (lf 53330676293657) (lf 44535120437257) (lf 139104396091627) (lf 105565196386356))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 10994736881380318601250) (lf 1744981) (lf 69826438225983)) (node (lf 3422740499) (lf 1482805) (lf 68725718556701) (lf 3162443)) (node (lf 144131132739452940) (lf 105015911309487) (lf 1892515) (lf 98966247473176)) (node (lf 123708011454609) (lf 630851) (lf 132507192058031) (lf 1491023))) (node (node (node (lf 40134926082057) (lf 139654889193596) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 531476438915366934) (lf 3252619)) (node (lf 46731190509573) (lf 12953493673) (lf 123709890863261) (lf 3277151)) (node (lf 2214846491) (lf 35738289045536) (lf 1071984270166769830) (lf 98966515908636)) (node (lf 1368227) (lf 6241755205) (lf 62129655382064) (lf 123157785346106))) (node (node (lf 1187975) (lf 16040452263) (lf 119311307448473) (lf 3244303)) (node (lf 963857191877664902) (lf 104466222637210) (lf 69825364418591) (lf 11275395112)) (node (lf 14966841503) (lf 117111747322053) (lf 16040943787) (lf 12215189544)) (node (lf 434213) (lf 663631) (lf 67078128812082) (lf 1695811)))) (node (node (node (node (lf 1327238) (lf 15435874383) (lf 1327238) (lf 1327238)) (lf 26391030841380) (lf 132506252353741) (lf 8389607516)) (node (lf 9731940489) (lf 106114751733905) (lf 53332555816989) (lf 3244351)) (node (lf 102815008792731) (lf 69823350956063) (lf 53332622835744) (lf 15033171975)) (node (lf 88521357631641) (lf 43985364615176) (lf 1957999) (lf 13893009460))) (node (node (node (lf 581639) (lf 131955757547606) (lf 581639) (lf 581639)) (lf 128654538793122) (lf 50583239802948) (lf 572024230268092478)) (node (lf 29138736029715) (lf 29140413874196) (lf 105181121517887267174711324) (lf 3342667)) (node (lf 414347110381682700) (lf 140200551866527) (lf 884772) (lf 10201096216)) (node (lf 8265006124671490523280) (lf 876635) (lf 8855513644349823500462) (lf 15033876576))) (node (node (lf 110512261177481) (lf 4228243499) (lf 999917878962077846) (lf 3326211)) (node (lf 99516339658901) (lf 105565331554472) (lf 139103053717661) (lf 3244399)) (node (lf 2080595991) (lf 106115557105825) (lf 132506789159081) (lf 10469531676)) (node (lf 29139809902627) (lf 7315496973) (lf 1085498367919587536) (lf 139650460008506))) (node (node (lf 1433735) (lf 3288719401) (lf 1008925627905540248) (lf 3178773)) (node (lf 18143619768329) (lf 106115557187741) (lf 123710025195735) (lf 1491079)) (node (lf 53328528793629) (lf 56630687899719) (lf 8389501035) (lf 109962437656616)) (node (lf 11275640994) (lf 1712335) (lf 8523800679) (lf 15435874371)))) (node (node (node (node (lf 4630585349) (lf 16912449615) (lf 4630585349) (lf 4630585349)) (lf 11879653543) (lf 132506252353681) (lf 16980476124)) (node (lf 14027071633) (lf 1080969475564880040) (lf 53332555767885) (lf 3178821)) (node (lf 102265185861787) (lf 11732696719070832476190) (lf 123709890961617) (lf 16107044871)) (node (lf 123708011454623) (lf 114912455614601) (lf 69826438324327) (lf 126455917625396))) (node (node (node (lf 1630343) (lf 131956428636256) (lf 1630343) (lf 1630343)) (lf 7315267597) (lf 120960776315076) (lf 17114710206)) (node (lf 46732801122323) (lf 103366241058964) (lf 123709890977949) (lf 3342673)) (node (lf 103914654638229) (lf 9371810785588751483038) (lf 1892455) (lf 116558433779736)) (node (lf 3422855203) (lf 1925325) (lf 62129856946257) (lf 17047142526))) (node (node (lf 1946263557) (lf 7449600047) (lf 123709622509781) (lf 3227913)) (node (lf 98966516727957) (lf 1531963) (lf 1826911) (lf 3252619)) (node (lf 6375858207) (lf 680003) (lf 7449976939) (lf 116558702215196)) (node (lf 3557072931) (lf 14027432077) (lf 1085498367650955440) (lf 13893107776))) (node (node (lf 927837191354318982) (lf 4362477609) (lf 8255152219) (lf 3326231)) (node (lf 17593863946248) (lf 139100906021021) (lf 140202833862815) (lf 12886007872)) (node (lf 18143888220177) (lf 127008023060679) (lf 7584194637) (lf 117659019165736)) (node (lf 10846892702916925472774) (lf 1712209) (lf 8389615723) (lf 13422420040)))) (node (node (node (node (lf 2483200005) (lf 117661971955796) (lf 2483200005) (lf 2483200005)) (lf 3959808043) (lf 6107619411) (lf 139104060407996)) (node (lf 1812111379) (lf 3557187603) (lf 53332555702301) (lf 3227975)) (node (lf 18143888236565) (lf 140200686117051) (lf 1013431976714698912) (lf 17046683655)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 110621361574202983892762670) (lf 12483739706))) (node (node (node (lf 40134925950981) (lf 138553901154406) (lf 40134925950981) (lf 40134925950981)) (lf 486415150853947404) (lf 120960574849172) (lf 3162371)) (node (lf 29138736029701) (lf 12282405017) (lf 123709890928845) (lf 3195229)) (node (lf 8117414157133615939724) (lf 35738289045536) (lf 64878098825254) (lf 131951596797976)) (node (lf 225203073663139875) (lf 128657491869900) (lf 62129789829200) (lf 12482895930))) (node (node (lf 13691388045) (lf 11745452199) (lf 123709622509721) (lf 3244301)) (node (lf 10256524826167014998022) (lf 549473243359428634) (lf 69825498701911) (lf 10201653272)) (node (lf 12819095707) (lf 4899512325) (lf 16040960235) (lf 131951865233436)) (node (lf 29139809902597) (lf 15906611405) (lf 974899) (lf 126456722931776))) (node (node (lf 5435957261) (lf 7583834161) (lf 4501428942933745877018) (lf 3244321)) (node (lf 14563877013) (lf 139100905971869) (lf 8265145767599913156766) (lf 13422878792)) (node (lf 53328528777233) (lf 1646665) (lf 8389501005) (lf 138549740404776)) (node (lf 100617059360931) (lf 53331750363153) (lf 8523833435) (lf 126457259802696))))) (node (node (node (node (node (lf 548883) (lf 14362001487) (lf 548883) (lf 548883)) (lf 26940786663433) (lf 101553901350691461298487312) (lf 68727732019293)) (node (lf 5436088337) (lf 106114751783081) (lf 1810525) (lf 3195179)) (node (lf 50031738724379) (lf 35738356244511) (lf 53332555735073) (lf 14228185172)) (node (lf 53330676293649) (lf 43985364631620) (lf 139104396091597) (lf 12080144436))) (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 51132995624981) (lf 572024230805094494)) (node (lf 5570224147) (lf 3557179428) (lf 68725718491165) (lf 3195211)) (node (lf 3394345040695296950284) (lf 105015911309471) (lf 1925283) (lf 12215058456)) (node (lf 7084274890716363292816) (lf 745549) (lf 140203907735727) (lf 1695926))) (node (node (lf 79791760533807327459983364) (lf 3288719403) (lf 531472590289027094) (lf 3260675)) (node (lf 46732801187861) (lf 12953493657) (lf 139103322218653) (lf 3318163)) (node (lf 2214846487) (lf 4362469408) (lf 132506789404873) (lf 12215091228)) (node (lf 1400995) (lf 7315497029) (lf 132507192107241) (lf 126456320278586))) (node (node (lf 1302673) (lf 16040583343) (lf 123709622395033) (lf 3260687)) (node (lf 1253401) (lf 103366643761306) (lf 105784551419033653416149022) (lf 12080021511)) (node (lf 1318945) (lf 13691846853) (lf 1941613) (lf 102265856147496)) (node (lf 303109) (lf 647239) (lf 1040503) (lf 14227767363)))) (node (node (node (node (lf 872488965) (lf 15436734566) (lf 872488965) (lf 872488965)) (lf 22542538801160) (lf 132506252353737) (lf 68727664902236)) (node (lf 10805715085) (lf 132504104607913) (lf 68725718605909) (lf 3277119)) (node (lf 120407194837147) (lf 69823216705583) (lf 53332488618016) (lf 15033491552)) (node (lf 106113677910173) (lf 114912455614661) (lf 69826572574827) (lf 116560312827956))) (node (node (node (lf 1122439) (lf 138552827412566) (lf 1122439) (lf 1122439)) (lf 3288686629) (lf 50583239802900) (lf 572022031244836926)) (node (lf 46730922074131) (lf 3557064724) (lf 105181121531399715324264476) (lf 3178833)) (node (lf 414348759850450956) (lf 140200551833775) (lf 7248314404) (lf 109961363914776)) (node (lf 1335331) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 15436529766))) (node (node (lf 110512261243017) (lf 7449468971) (lf 122060287959190) (lf 3350935)) (node (lf 117108525703317) (lf 100067639099544) (lf 139103053652125) (lf 3285391)) (node (lf 4228112411) (lf 869299194305052832) (lf 131957033582760) (lf 109961632350236)) (node (lf 2751766563) (lf 3984911095072614285324) (lf 1085498367919587504) (lf 12885450816))) (node (node (lf 1433759) (lf 4362477615) (lf 1794139) (lf 3211543)) (node (lf 18143619751945) (lf 139101174472891) (lf 140202833862875) (lf 12482723847)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 893035) (lf 11274936360)) (node (lf 1368103) (lf 1695943) (lf 8523800663) (lf 16107044931)))) (node (node (node (node (lf 1409392645) (lf 16913129596) (lf 1409392645) (lf 1409392645)) (lf 15637749927) (lf 5839167571) (lf 16980476092)) (node (lf 14027202705) (lf 1080969475564830864) (lf 68725987057749) (lf 3195205)) (node (lf 119857371906203) (lf 106115691405495) (lf 123709622460577) (lf 16107233392)) (node (lf 88521223381137) (lf 128107668906183) (lf 69826438291503) (lf 131953475846196))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 7315169293) (lf 990910679573102740) (lf 17114579134)) (node (lf 15944596496389) (lf 104465886920854) (lf 139103053766869) (lf 3195219)) (node (lf 6936696433977169445004) (lf 9371806279240076607646) (lf 61029808136231) (lf 117657945423896)) (node (lf 2886000675) (lf 1794255) (lf 62129856946225) (lf 105565599039546))) (node (node (lf 5167620109) (lf 4058562945784431853606) (lf 119311441764553) (lf 3326217)) (node (lf 1237015) (lf 34638576115755) (lf 53332690034775) (lf 3187075)) (node (lf 12819112095) (lf 1613893) (lf 7315742763) (lf 117658213859356)) (node (lf 3557105701) (lf 14832738501) (lf 1085497268139327664) (lf 116561118134336))) (node (node (lf 1187857) (lf 3288670225) (lf 6376087635) (lf 3195163)) (node (lf 17593863929864) (lf 106115557138589) (lf 140202699612375) (lf 548871)) (node (lf 35736342732825) (lf 963883583378350214) (lf 925805) (lf 123156577386536)) (node (lf 10847144907794660253702) (lf 53331750395977) (lf 8389615707) (lf 116561655005256)))) (node (node (node (node (lf 4630683653) (lf 123159530176596) (lf 4630683653) (lf 4630683653)) (lf 3959775267) (lf 5839151123) (lf 2089087)) (node (lf 3422724115) (lf 3959840803) (lf 68725987057693) (lf 3260743)) (node (lf 51129505521691) (lf 140200686117047) (lf 1013431976446263456) (lf 17046757502)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 132507192090855) (lf 12886392896))) (node (node (node (lf 22541666230281) (lf 139653412798566) (lf 22541666230281) (lf 22541666230281)) (lf 59376849469452) (lf 990910679573102740) (lf 3187075)) (node (lf 46730922074117) (lf 12953510057) (lf 139103322218709) (lf 3244381)) (node (lf 8117414155484147122316) (lf 4362584112) (lf 531485236082032678) (lf 138548666662936)) (node (lf 11476967587) (lf 1679437) (lf 62129789829168) (lf 13893058618))) (node (node (lf 253969) (lf 12819226795) (lf 119311441666201) (lf 3326221)) (node (lf 10256777031044682629126) (lf 4501284809600976371738) (lf 53332690001951) (lf 10469212167)) (node (lf 14966579355) (lf 5704884293) (lf 1941739) (lf 138548935098396)) (node (lf 3557105701) (lf 15906480269) (lf 1007699) (lf 131954281152576))) (node (node (lf 2214731785) (lf 35737416572945) (lf 14967087323) (lf 3211559)) (node (lf 14563942553) (lf 864795044787683484) (lf 9371954918371161129118) (lf 1695751)) (node (lf 53330676293661) (lf 44535120453701) (lf 1024109) (lf 139649252048936)) (node (lf 127005875298467) (lf 62127843385361) (lf 8523833403) (lf 138551887888456))))))
set_option maxRecDepth 524288 in
private def p2221899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37601480dc83ef00ac0fb442386aa108a2cdc3eb0b3510161f284048b330fac2cc459d87d61672275c3e909d5139e1f484e689d30fa4274436386a20d8a024c0270091011e013804686e700b41b94371805a0dc21b7c02d06dd100e1f28402880f0f9420340df8052037a4ccc3290c75039601880e4840700cc10145ad87e616b227fc3f109fd14061f8850089fb0fc427e45b187e616c2099c2611331045e099811692230fc448840e38062038a500c4f30a35199e3338062922f002448b866e93ff125c30649fd863e18ea495c92b062527ee060886a8c831904004460f892e183a4fcc35b070d27de14c85f905b527d6435879c93e713bc31b49f189e627be207845b0a3127b621385e493d7070400646a786ae10b21d7c3af0b321a9c36c86ca93d311fc31b49e7806200cc15b444d81c21132378c7bf0de127962d0863493c717cc30749e183be1c8a4efc0c1055127762d1854493b7157431a49d9839214b24ebc4e509c6226a4eac429085919ee33d806293a7018c0c4867b8cc21b5c33d433780d2019c19b49d18b2214ea4e7c037020124ae49580628ccf1b3c33349cd91821e724e5c48105c927262f587aa938f1f143e684dd0f8522164428748938b151c2d185d489a7046c26943a1806e0e824e1c4170859270629482a6885310a429849bf890e26924dec713001926ee1ad89ac87af035c22243d187ae0f441cd49b985da1d1a4dbc971054d26d618e82ed05ca0d3c086828a851b031c4ac4287851a0a1a48dc45d123526ce197833100e9246e279891a9363079429649af85da0b924d6c60d0bbe10b24d5c417088d26a6018800c934f241c43749a58be618324d1c031006a114a378c6f100e9268648382a8933f0ca431b499d81ae266e26a844e933315941164997883a135c22149958be618aa31ec6d70c7a002234cc6d50d31195636a86549327161c30a4991818e209a4c7c0c712cb2594154498d8bf2262e24f860c8d5b1ab41d7498983de0ada4c3c1df0425261622b88d4930721c43e6498188ae10e24bfc27512b525f625b848492f71304230843692f30ff41c549778aca17424bac3fb0a1d25ce06080f692e31784307496f892e10ba4b6c5df085d25ae1ad880092d30d6c2954967855625962f1842e92c707c429e46638cc6018a4b0c27d12b5257e13a834692bb101403186af0dae19824adc17f068d256620b842e92af02ec4a046a98d520eba4aac1770681254e070845092a30d6c299494f830a03c24a6c4991289252e2bb852c92930a041a3494786b622e24a2c35b0865250e13e8346928305e449fc04501ed24f60608430927715342eb48df88ce237a0ecc1d904251aae3608649875e1924355493983de14f249bc15b023124d602280f290ff064c43f4933896e10f2498c0c1055d24be18b82e4822f120408b492d80c60c54495c6670d9e1a3a336c5730c15032e00480cb0c7a1b5c33649298b42249e2c285cc924b13bc319492382ce0d02490c28900e9247e370891d8a4a0032145c293051601d248dc0e1089d1a961ba844a8c7f18fc35283ae9233164426e862c922f1b643204915850a10042e245af8be6182a0d6c55d0b5e099c13082e2835306a403381ac92271554295491182be120c27f490f882e11121c4c38901060e1a317c2a90bc610c2316c62f0bb218b2486c5ff05b1242e2ee85e10c5524262ca8626920f17843064905821a0c9c1724903890e10f2480c5910b7923fe2b3861c91fb1a9c1d748fb8ace1852196c32b065a01d247cc4f30c6d23de21c878e91eb033c46a48f3844e0b8a18dc319063523c626e862a84bf0b94173815704bd23be26688ed85ea1862475c57f0c21155e0678100844b08e41218557044923a6263861891cf131c472c2fd0c31238e040834691c3233c1b448df8812148246ec4cd11b70bec30c48d9898e066420784670a410c8e190832300e9235e17a82e491ab133421c425f84be01d2469c3d706d123462438614919f0f641eb8614919b168c31a48cb8ce61a7e367869e91930dd422848c78be623162bf860a91871294460c5f90c1922fe24c812e917b177c30648bb863e18d218dc31b00e90a1e14380749173105c21846778db219da45bc717001922d6243843891671ba400648b1893210ca343c6d90d0d22be16488ad85961e12455c40f074122a6383880500e9229e37a800c914b1bc400648a385f2186221fc46301a210fa450c2c705921da244fc15f022d22761eb83669137018c1d786630db21a9a44cc4cd0c31225e26a8636912b1264449c17f0a15224608182da81c7056c071488f82221212446c4dd0a15222e13a888982ee0d1a443c5670c2d221626284b50779220e18f863691031294306487f834201d243ec0630092198436b865090f70434172487981a60ad243bc2f1056919ae351864f80c6193c3354875893e142a439c1e5054d21c614c886f83be0a9a436c57f0a5921ae14c82a890d312c425e83bc90cf06141a04865882a1472431c17f0681218608a84848c8b002403186410db2198a321c0090c8a190a42fc299054d217625b84c90779216e03380690665216600483af0c861b543544857897e185242ac2f90c2d214e2fc860a8c9b0024327864c90a306740c88074909f169c31a484d837e0032425c4bb099e0ef2424c48d09ae142a423c27d067d) (q (ReplayFast.packedGroup 6 0x297c279851c938b1ffc2d983f5080a2714359883d0d3a2a8e1b7853c84d31c6c40b85e9107a2714209826900e9176e531882516421cfc3e588150e32176c55185ff061218ac31484d5159e09c41298acd042220dc022851d081e1ffa567c5ff061218ac53d8ae90cce1aec339894f14ce2a8406f4aa394c6209439f8aa316412b2611d8ac784720f3402c4aa38e3220543e585b30bb62b2441b884515d2297c28e84f3105e22e41b08ab91545297e1fa840f0ffe011452f4aa3902a1fc438c864f0c96198c58f8aa3147e1ffc207851d09aa13cc4178417158e243a564cae9030a253c49f80f700722b241388acc8bb71c6c40b85db0bce17ac2f48ac5108a20bc3d9883d0b462b3c49f8185106e2c8e2798865136618e2567c8450b4620bc57485b3102a1c6431984f3106e06145428ace9643296442041d98072076258fc5df0c02180c56286ac963b2c5c3cc4ad5842606c410842df86be0d6c2158ad484d31c6c40b85dd0bb2179c2f482df108a1ecc41e821b1366169c1008268956f179c55b4b1b860e05bc1a24aa784fe09c45534b15960a1cfa566c18515992a9e327864b0c86073c55385310c02180c1af86ac9547073c58a8aa2963327ec3cc4b1785721eca58ac2a10c852c4e40b83bc962305dc4a14b0f900a0ef213bc27704252c3653a85870fbd2c2e206851c961300fc0ba80f69403116c5004b078bd6243a57ec27515f92c160c28346960716fc2c6863516030c0c50f4aff860618d257eca5d068d29c6538861c95f7280c3544af9839e14b257bc8ff0b7d05c60b88af582a203c2579c29b053a07745764af1841a2bbe181898895db190c5354aeb835e2292574c03f030203da523c5c5148e10043314ae785320b6a550c2a115412b96140833e95672acc2178ac3958a2b0a571c20d00260842570c309143d2b7e022820e95bb12242854adb8052009c07a4ad983920ad256bc2f905fa1d2a56ac4050a1d2b4e1f283eb0b852b461e183c108652b3e56786610cce1abc362840509d61432567c271159b0c141a24acb87ca0fa42864ac9830a2a1455e86610cc6199c32586af0d8a19cc5658ac51592180434b4acb882e106c06f4ac9950a2af456284050a1a13ac563c5e501b20a7c3214ac5885e0f142184ac38c921b0425546bb9566198433386bb0d8a139c20b88b9085e0f142554ac18832041c2488ab308f92afe55984e6957b0d541a88430957705bc1838340957309c4182833e956f17fc5568a7f01e12ad60b7815301e12ace20c8471085d2ac626e80de955f105c20d8917922e037a53fc5ff02a629fa556c149029618aa555c3eb07d2189a553c29f154d2aa62ff84e114fd2a9e0e784290bc9291e2e285bf07f2291a552c5ff061e164c3144a9f95122a7c2984aa3839e07843208aa18836179254fc35f0d2d2a76472874295371dc41de4a9984fa0d0a54bc3090c55294e1848a5283d307a42984a9586b610c2549c1e505592a460ed820c951f084453b80f2951b0c2419f4a8b8b2217b431345b98a1a16e43164a898ad214b2543c0d701e12a1620c8489085d2a0e2c78a818ad216fa53fc3110c5529f605d84990252142c08184d5090929ee184895494f3075c4a54a7783de035c15b4a758faa0ef2539c61514e3159c5364a6f8052009c0794a6d83be14b24cec99d01e129ae185830d0c9529a6202863f0d5d299e2ff830911e129963c683bc94c71854530c5671435297e1ad838c94bb06140bb875894b71e9c1de4a5983b6252a52bc0bb093210ba52ac5ff11e1294e2ff8a4494a323c43d54a4f86ae14c2526c0c910b1292e24484950d5929261fe83f71471291e2c7869691e317bc4784a458bda16443144a438c961a741b84a4183be28fe1ad8530947b077c1554a3b80a2050251cc4d909c2226a51bc045042528d610f81bc9467106c217410988f60422518c0b9055128be2bb8950945b14943704a2b933618aa514c1af0dc1289e39d85250db122de0d788b6944b0fe444d4a23823204f2510c3fb0ace1712448c8910275287e13a833e933b26742854a1d860618da50dc1db0a59286613c85c4942f09f42e24a158ace14b2509c5770b8928460ed8212941f1dbc3b58644941b10542904a0b84e615ac44d4a09882a175a503c5f3132a0d0419f860d029611c427380850c9e1b22502c32905d126be08889ae94070a6c14e864291fb0f741ec843c8e1f0ca417147078c22182c24984a70bea1aa2381c1df0e851bf6387800c8dc31c6c00646d98dba003236bc6ed00191b56383800c8d9f1c2c00646c78dc2003235ec71f00191ae6372800c8d6f1bf400643ef806a00321bdc3ef06f50dde1f7837686f30fbc1bc46938e0600321b9c3e706e50dc61f3837086df0f9c1b7437386a60dca1b8c35306e10dbe1a9836e8d231a4c34846858d261a1233ac6930ce9197e349865e8caf1a4c32b44238d8e108a031c6c700c5002636380088d431b1c35046478d9e191a340c6d50d0119c636a86708d3b1b5434e46658db2199234bc6d911f9190636c86408d131b6435e46698db21a5a32dc6d90cb5198636b866088471ae421146658d6e108a151c6890545018e33480628cc31984031464b8cca018a004c64b0011191e3238008875f0fac1d741ad87e606b243ec02710f926be18b89ae910b1efc44241f9805607e20fac02b03e9) (ReplayFast.packedGroup 6 0xbec267861a9867088c2ad4c3187fa061c2874c2f87fa1432616c96f176930ae1ac835d10b130a626e88f10bbe110a613c5f30c4d30962bf852a98470ca431a4c21896a121244ec89d087517b62f6830b0b2e18a260fc2f305c930760f586d69837121c24c88e50e8d0e7e1cf83d906d1306613e87d8982f09f43eb4c1586c221f2609c321109d3046270862a93a317b44e84c0f86d20e6a322c18706760b640d982470c8930360ad80e4981712944ac4c09818e02e439a498b8be6262a3a9c7530779301e1b685ef0a71152e2a583750a8930160eb876498070fcc1f886329803123426c850a97ff0fec2844bf5972610d2481cbf512061edc5fe82cb0e512ff605c8b6697f7038422c8450977315dc4d849b783ca26da249c49317712ef60f2857f177a0a9a5facbf50e5202e45f94bf98b4222ea5fbc63d0d2a0d8a5fac9030f6e0b043ce4bf396521d9a5f8c37508be254a5f6c499131d2fae040892c92072fb40f286ef0f720a9c157853105360a7405480c70172030c1ab86430f821ca437787bd17d61f140bf834112062fbe124850f0a1602240aa864a97db07944ad87c5054e0abc29880a9018e02e41ab87c10e522fae2318437090e12fc48387ca97d31a043254be794062f9605882a897c707543214be1899e161c30e4bdf8b462f3a0c7c19b031d2f762ef8444831f063c03a4bdb88ae112a5ecc40f0ba92f5e2c2861697ab02045e9c0830b892f464ac848704d12f3e2798632979b168c31981650c692f2e041807f0a19043e087848495ff06c4153496f8bea2bfa45ec497117a25ba5e4c1d5054d2f1e245849b0d2d2e8e2438ba2978b06145e1c4970a152f0605780bf0c812efe0558642977b17843054bbb891618425dcc5f70c192ede2bc8610976b183430583cb09161aa25d9c50513292ec60c3889a975f09fc5c244d789be135c44d4b4789aa2d1a5d6c2af054e2eae05e8a029753198c3258641140602b41544ba7892e241c4ef4ba586160c3444d4ba386ae10f25d0c36d0be214f22b5c56b1741282e1398a0b11362e862fa860a973f15cc2df4b9d8b26163c44d4b9b82f221d25ccc3f711352e5e04d80dc972b19c406e45598ab217925c9c3570a5507fe0ff82b6948f0fec2864a25868a18b44788173030e164c2c785fd1136291c51283cb0a112e46330865900b12e3e0688438970317ec5c04b8d882e110a5c5c30b04e60d125c4c35d14052e1e05280dc970b061c1a34b838b22291431685fb14712e062fe889a96af14c401b8b5696ff280c1554b7d896e10e25bdc5fd0c4d28962008a248b63178c222425b8bae173412d85b096f315dc2df4b77896e18625bac58916e70f7430c4b7181ba0a744374b6f830a0d125b6c4870c31221e443852c96d729043dd4b6981822d9e0f282ae96cb0564280485d8c2e161430c87bf10b92d8e0bc80f096c3157430b489d913a10e2467c8cf06cd2d1e5a3863296bf1e742fc87b296bb05cc1a0426384c6099431a4b5b8d360dba1f0c40b07c12d6612e81c304592486148892096af0d5c1ce4b1b83ba2c6a5aac36f16a71a74354466b8a7614e40f9866b06dd2d460678438969f0d9c21a4b4d807202dc07b4b4b8ade286a5a4c41d083e216206dc0db01b21912334c3630cd2194a4f2c32913c916ae2d58634968f163429c4b458bde13743134b438afe286a5a0c4a513492cfe32785830ae2123c3564b2d80ba0502566c80915992bae59687c10e522bac595878295d72cb457582b90f392bae59686ef0f8209a43948b3f0bbe2d04303842f135a007c3de87b90bee17d41e386ad015e2baa5a0cb2d04d22cfc2fb85f50e521f043db8ab70f7a1ee43778611094a128431f865904ea0d1c19f81d902de016444d824d047d2cfe4628268967b051c0a9850a828b0c1c0a2834096770fd42904b3984a6092c1064b378afe214a59ac29f0bc905160a282da9667092c1d74b318b4218ca596c2690afe2cb2597cad90a612cb6429826896570304594c1df055d2c9e13a8b04964b09c4185833e95d72bac3264b2384aa226a0f0c36103c214c258fc5f90cd92c6e3318b19839a190258ac30913292bfe2b6860a959f1c543f7889a959b1c343f5889a956f09fc553c181068d1aae35584a8953b0f941f4850894fb0d541a8842c8b7b0f941f585bc93b3276415a45db94de2af444d426984d2176c3b34a5f86120d022edc7730e461df452f877b14fa176c3b44a7d93f61d8c53e8a7b153929f63bf86190c2a0bf42c385850e862a6c0bb895514fa0c0c4f9877694bf1dcc391877d14be1da43b987230bb7228c2ed4a5f93f61d8c30c82fd16221d0a2edc9fb0ec50b7e142834684d3298c41287cb04d20b7c58c873e85bf2c5c3f0426994c61cfc41287cb164209a455d82df15c2211216fc73f017e02bc40a87f10e320b7c553873f017e02bc40a87f10e322c5441b85db0a3a103c3ff8045042608440d8864315720d1c4e2c1810c95176e26a84f3105e243c06b80eb01d21ecc1088aef06890b7e39f80bf015e16cc38d8817102a1fc438c85eb0bd220bc3d9883d0b462c8c41b81850bb609fc13886610c961abc32181cf05be14c22edcaff068909a6531882516421cfc3e58ae90bb6050c55a830702de2c6c55b893f01e203dc13588450ffe036c0a68209040e09a4417893f0a620d7c4e2850d106e))) (q (q (ReplayFast.packedGroup 6 0x1cc3b843f386da110a1f8c303124501ce5a1807287c70d7c29543b986ae14ca1d8c579094e1842039c7a707621f544fe807310e21efa039c3b10faa205c03983b9062e0bbc64482e2847b159c11e43b789ba243a1d8c81707e60ee41db83b106060fc440d830918920f8c64582e28dff27dc15743e387720edc1d88309189201c414087e50dfe0f8c17982f50f1a1d4c0eb8347055e21bc0bd8a3290272fa40fc480585fa22621f9cae500e10fc61f883f30c7507b633d86a8838307040f643ed82ce09a21a6cbc10cc501c61a6807110260fb41f985cc8e6707cc108434d869a323440b873307da01c41f988130ba609ac1db83b90762300c40d8a8d1892215c402880f0ea62664243861705e6263c3c6499987da01c41f988131922174a407c4c7186d202e21585308e670d3464089990f1a202c64e81850e66327c3b881db101d327e405834d190226643c68c9d030a0b243994c9d80e2204c1f683f3193e0d1a407c34d1026323440b807107da0fcc073880f193a327e13585d2993b0edc1dc83b1067e0d1c4ad818702e61d4c17e8c9d05921dc264ec3030dfe0f8c1db807307720ec4102820d0aa2094429a88cd00c6206c3418ae103f231240d7822d05c5203e37f83e306fa151c2a6880f0ee214c413a820d04260d1c0f9801500fe05cc02386550c95266640587e50dfe0f8c1db83b907e20ec41f987a703ca0a9c157885f0bc214b462485310b0215bc4cc801f1036280c35484d90c56326e5358b8584f62e1264cc03d1406192a64bc03d0425325622a844a991b1e9c64688c499230fb41f8826b068e059c28e487781a621da642c1870c9d26ee24b89ba869b01c440983ed07e61f541a68771051e174a1a6c7a70faa0b041a6880b0e660ae43c6807110260edc1dc83ed07620fcc2e98c85007221c46488c49102e324e177861699231f9437f83e3134e21bc4b7848b09362bea642c26b130d27f615c878c869b204c1f6807107e6174c1608733076e0ee41f883b113fa205c6428753069a121c25f880501760ae43c681d712cd0d361f683f1069a186a4fec9fd118e206a1a6c34d0a3901c653080709903179c64049fd87e20fcc4fe4c8f838a080a646c3b707720fc41d883f30bf217cc6248999103501c603887708d2709ec44d407180e20ee41d8858a80e3322c03887bf022e1e34173c2bb0f4d045e14c887280e3159c08b89b10f1a0b9c03881eb0d25045e2b382f313621e32038c071056a045c30c4c8b80e60ee4644c1c70459321e13a81d7047532160cf84c70a39223e25d888e990725a43c44c8187e60fc4319881a98ff1dfc3bc877b0b2216fa63ec2af0192280a63dc0ed042131e607c81fe8bdf17bc3c84c7794fa02d43204c7586521e02638c79705021d8a636c777050220d262fc5f311e1294652887ac98af02e41574b7396e6185a5aac5d90c1525e60218978965b0d1c1a082af054e09fc519ca6b13ef030c50149bf818210ba19bc0af1465046608c834b066d23ce5aa8538866f26fc19b89f70ace23cc62f87b316be182a4fbc61b0f662d7c46248f38f3a1e044fb88f30ace214a4fbc61b177a1eca1eac5d507a6173a19bc6ed0f4e04641ea818e82330cdc3da8119137e31b409d87a70dda26d43ce8b2d0f660a4c1a78303020627dc3c082c518ad0cde08c89bf18da050402d813b0526187c46387b318ba0d3c52d8111066d31b659687b3023226fc37687a718da034c06682c50f521d9463887b5136a2baa638c5f30bce31c4639c9ff0f5931c61498865069e1354181899498df078c5014c6d8f0231ae0548b6691e718643d9411982322cb447987b298c3044409e4b2d937e318430d48f3815215fc5b38781058a286c3b24119937e04ec37687a702320c6c086807507ab23cc36b4119965a26fc0a083df186a1ecc3ce89bf02822cb41ea83db076604ec08c815f0a3a1eb42fc8c6a965b26fc5964c6b93fe10f43d44c5d8b0a186a4e6c62b04aa189a0c1c183007e03d218cc0630da108a618c8228937f317424386ed0f4e26fc0c78c1318d526fe62e84870dda1e9c4df89b5139926fe4df8c5c98d726943da49bf937e1ed2114c22905c5317662e87b298d306fc36b4c6782220b92632c56105c5318e04d80f498c3161c2c28a5b0976186262fc8a318bb185c5f084bb18b7161452d40eb882e2564487842d01d614a41094c598cce19cc06f4c5796861d9262ac57d093618425d5c2af054e2eac616467b83ba0734321418b8cf6062a131c263056d314e2b082e898a312dc30a4c4f8ace26c2559cabd1565311605d8c4496ab0d4c5aa4aaf86aa2aba14bc49713490a5614a8069052d289626e8a2494170a1450546bb87d21aea559c3e915652fbe5658bee98570d446154a4987d22922614c5ef18512e761f58b9c89af0fa426b40db8052036a4ebc3e913ad2b063018ac094730fa451c4c4d8be214e25aac3e916a92fde1a88bf696930d545a44aaf80522aba567c811159d283e3718a0e94630a645184a35853e28d2625c0cd0db131263df83bc86f700d41bd4379806a0de2623c33f068e0c140c3864a988b12942174c4388fe1402620c01101952c6615482a701862c6261fc2f30c3107a61ae81e8987b206c1de4c3b86da14e21cbc453072e113a5aac4dd09b22d5261cc031006a11421bbc03506ed30de17a861c986b) (ReplayFast.packedGroup 6 0x257c592895d031609fc021808715aa08441c581f906e61a84341495d964a0c340a58aad15ca18b448585fb05520a9c2cc80b50cf61b322b8c53501ce15c41be845f08ca257437387870f161e6c3b187910f1e137420b8d0d160e0dc434d86a30cea2e1c63e8173030e2c945214c7d8a1626642448696970f17ec478830d170e17924aec57108ca117c1be853501ce31f44ae876117da209a4aecd1119c22c94465881d10061c143aa84dd02fe0d1c4a489990a1a09fc4ae48cb9a222fb4465875698fb15c4232845f06fa14d40738c7d1a2a1c743f988190efe2114413849713fe26844d689070c2217d42fb81ed816a0f1c0f682a69a2b344468a881d10061f9c3828773104a137459289a50b5e309c668c48b0936155466883ae9a2b0a5c465882e98fb15c42328c7d0efe257c41388190fe61c741be80e71a2705cc0c3887104ea075c437833f055e0a6c14e892d019218f41288651008e082a63ec46518fa1dcc67b82f5002d31f6688845f06fa14d40738c7d0eea232e26e8d0d160e0dc44658d0e9a230c345ae4d0f972e037405282a898fb2c9422f8d0906fa14d46878347068209fc1868c7c9a1f2c94684837d02e6061c63eca4318fa343626e8b8c98fb1fa463e4a4387ce290a63ec8070c96075c63e886e9a170d4c61487e89a1300a401689ab0e112d4e26e88f11852270c28485fb0bfa0dc41e08b529a0f17ec3544d058f361e644c587449a071df44c5874299bf2fb440dc2970ebd15c62b8881b0ec633664bf8744903715c40738cd91036337c3b7876b0dc61d0c0bf8d01868e0d0413d8cfd94d633ce0f286ff8dfe0a9a66fc27503ae21bc1a382af05360a740bf874f0e9a1b7c64b80ca99b310945f6803d88d21d3c3b087430e9a1b7c3a880e104ea075c437895f067e2bbc14d829d030e29ac01e864299331d5c5338748934f2fb43b087430e9a1b7c3a88cf50e9125364d38499129a275405980c5039e190a4d3c64b14d609c41a2481b8efe25fc3b0457199ca206c4d386e70f0e1e2c3cd87630f3217cc4d2860b12be122c24d85050ae205cc0c389cd1135269e64c871d0fe620643bf8801108a269c4b7827503ae21bc109848b093633643544c998a6a33cc22c8c990ed6337c3be4c9990de178c5de8b250ffe20bc64c84dd07ad33ce3f38773104a17cc4d285af12be25bc2bd848b093633ca5d9c3091766297a67cc82f14ce1f2a67bccf70ee5337e2f989a50b5e1dd45a2848b093613742aa857b19bd33ce2828cde9037339440d82f519de33cc3cd4cef930633f43bf4983930621c413a81d70f76325c677481b99ca206c3cd877f14e2209a40dcce5103633e43c1878f08b233fe533879099f3206c6728cf919fb1dcc3b3845919f7299c3ba4cf99036339467b8a71899a29c267bc8030fce1c143e082990bfe0c2452f885f10d60b6c19f81dd19a5206e672881b11321e3a40dc01700a322643b9401782362c9413a81d710de0d1c19f82af0bc2059c0b98187060602a455582e30436321c11c8051079a005c0a0881b172133d614c85ff0612297c322c85f10d60cfc0ee86449933205438c87f104ea075c4af886f15de05cc0c38c9899d333a4679c76319e32b843c14ce999d21d9c14c85ff0612217c16c822f067d33a66748ae119df1ee437787bd19b933b6520880099d7061c28281dd039a31dc3314ce983ba03241574ce7916621ac4524b6b90de0a645b54ce58a4a22cc35b8a410d7127561ad89d51289338e0b9850a99c31dd43b9874309ba225266fc9cd075e189a66ec1d704ea2c9419f8347061a061c3258cdb94060a9a576c09f053603245764cd9807a280a322c0b50c89335e100890500e908061008325056d3356038813a8bdf17742f7879a99a702743224cd185be226a667c44f09aa333621c84870a151a9e24386a6902700ac4094ccb832e0402664c4f70c65331e22c88f4998b065c03a4cc38c2a314465b40978b9a025c2e7464582e61912025c04b00e92bbe19f8aef041533062aa8b32997f1f7429288a6997b0de44a94bd98a9a2f624eec54913b932ee25d84cf14b532e62f485eb10550e4621c8391087932de26483bc8bbb17744394cb586520ada40bc4250fca205a659c39b19630d941de4caf899212dc61e4cad880a1422655c5a107791a9622d86a4995320ac29286ce994f2f7c1bc4ca5890e183209ac13501a932562798c9499471de4650c5250d712c363ef85851619102e2c3840b0b9913ee4d986370c6a13ec64fc5a700e9327640f84c70ea932460a880f4991b0c0c1a04c8b84922ea2644c4bb077932062648a74989b061407a4c03896e233a5f4c6c909d52f264b7889a90972fbc1a0407180e2212a143c071050d21a60388868831f01c40c7492180e224821dec071077926ce03889b2865b01c4196432380e20c8a4dac07113690a2e038828a90ff01c443f425f80e2097a18dc071063501d6038807490a301c44284a8d8182253a467c8cf086928ce29286d493fb148c41e49f78f661ea426687469333142c1e1850c903713343824817904a1d7c26584b916251f9626684b709921d4a3eac35b12791e3617a861685cf0db46264073802a21f2038c0710f1a0b9c03947bf830a250a038cbb900e11e9e49885e3036a10c40108ba90ee30a14553457994062f2216fc18705bd14ce071845280e7)) (q (ReplayFast.packedGroup 6 0x6264ac850b0a122cf45cb80870ce219f40c445718ed21e1422c845f0ae21f5a452c37908a500f601e8793107220243f5870d0eee34e4028c7770e1a2024073811b1a6900f601e80e101ae018402888a50f361c743f988190efe20fc418876117da29c44ad882704fe09c4232880117ca0db432584df08912296028803d01c2035c03088a50ef21dd467084dd08ca1db41b68448914b018401e80e100a2039c69484251a41014603080510f361c7440c88a50efd014601e80e101ae260c3ba8cfb09ba0bd45838050930700f407080d700c2260c3ca879109ba1124583836d0f1e11943c44983807a038403080e71306349c00b8d0917bb046c17a8017143e0c0c186830b05c6086c5ee403d80c200f43c9883910121fac38687771a6634e63ac8d3794e22f9468ccb251a3134d613a8a1f03ae257c592830d042601fe03f818a9a671ddc41c8ae1143e1f145b8c30316470bd46918b70807b00f43cd871d10321dfc03088a5914a20fa512c4cf1879229613a8871143e075c4af820d02e6061c0f9892c8d23070c5b8403d807a018445286910ef21dbc3b586e30e861dd4670817f09ba11943b6817d180e34441a08849133216545914691914a00f403080e71a5210942328d2d09ba34bc512830d06161a443c3878b0f2a1e243a28c0706da05f40bf8595132e193c4cc86ac8d2313746978a25061a039c699817f14e2256c565827f14d61a44338835301ba1122699c4dd1a5e039c3ad874d0e9e33561b6867b0885289626e8d0b11e230a431685fb0bfa0f9c5128cd502fe1d6c698c36d0e9d34b63c88709100e1fa43ab817f14e2256c1a08be51a2d348669084dd1a5e34b466c4d2f805200b42244d2d84ea075c437895b055e084c14d829d0e9a3102695c17d0d2134864bf875692330f9c1a9841709ba2464478862d0bf617f42cb8d2119a934a6694897f0ea934a667884dd1a12343458383e719b22fb468e875a99e31e443ab8bed1039229601e806101ce229423289830ef21d8c3b786e30eda1dd41b684dd1a3a11224c1c46511de260c6784cd587ce0d144cc8cef04e20db41d748a5807a33544528cfb99f61d9a452c46906fa01840738d2906060c2415b81c5114934a66858ceb09ba299c478862d0f8e1ef437787c10bbe17ec2fe85910b2e2c1c6778d2182e6061c6904ceb8f221c24403881d10561f0c2ff885f1552297c435862b0bda33aa693cae10f061f1c3de89c70f861bbc3e08d1d160d335601e806101ce33546918303143e1de43b1876f0dc61dcc3ba84dd082e349668e84449a470bd40e14d219702199c5628673172d005e17a80170f1d335666a86b89a3b344468786730ce2326c68e4d1f84f60d1a68ecd110c5a0d042cb81870ccd33be1a289990a1a09fc534404b805e012a512c2811449335601e82f501ce2c0450f8cd50dce1e3c3c88b6d0d6d33a62c38a6499ab0bd400b830b061a0bd4171821b023634245eec1d704ea257c4378c87055e08e40c385e101920f345558b908d6f2a7418684dd12b22c1c2858b97030e19c4535403d81fe03f422c803d0ec61dcc5f6874317ba1ae401ec6b712fe117c22c803d0e891ade35b80ff01fa2f765ee82f519aa070e15b81c305c5335617a890500160c9403a852719aa01c4088814100b60ef24d3cce910c60c243c189a70f8133a63a289a70ea933963a2875514821d3a35bc45f08b21ada617c4bb02752f7622f845919d233bc3c746b791661b5452086b696e30adc171825d04052c6626e8b06876f20bc1db882480c30af41618060949b126414643738a4a22ca030c0e706e61e143e987cf0de61f8c3b487db00c21d2c5388be517da1f5c22c84650fb21f4426e817d0d2205b460089990a1a1aa42fd8b4511e20544224837f12251a465388be5028e2734325417d82fa30ba0a3ca710bc2177c1548b19088a19bc5cb406186e61f6c3f187690f0a1bcc3e787d301ce046c34887d708b211943ec87d109ba018428589990a1a0ff433d84450ff62aa40a887b7028e23c23fdcd0f0cde19cc3448667139a17cc2fe84ac8cf7178c20f82a9054e07740e680ca828f1f8c2f9895d0fc1018626e86f30f9e1f4c3fd8061028e2f74556406193a601844e681890bc2177c33e82a9054e111404d867a8ff70214526469186e61f6c3f187690f0a1f3c3e9853501ce1fec672837d08be1f6426e8d0d160e0dc434d86a318fa19d434885fb11e227340a88313154203723fdc7db0fc614d4073857106fa117c3ec84dd1a1a2c1c1b881470d4619d45b8457194821f421b9c5710f2620e440487eb0e1a1ddc1b9881f08ca2c943fd8d1b8eb229c45f28d199a2a0d1c1a08d1784fe29aa68ac16b02f6192a5f2c67b0dfd29c614e8be48ff720e43bb8b250e1a2024073811b0ff61f1414c85ff0612297c0a2833f010a062a3fdc77701ce257c08d8839164a1fec386880912ba20dc2f98aad031609fc526c043130d257617a8a7086e720e43c9877706e61d64350c0c716510dce3c98777164a109438688090a6a039c1b9846910520df43508347068209fc1868a6b148619c468789aa8d43046c592870d0fd6202429a80e712ba062c13f807b067e0c0c18487c50d4220dc4d284a1091e075c437896f055e0a6c14e8a4c8d430bd4171821b03ae08e21b9c11b0f261ddc38687eb1012039c220845f0ff6) (ReplayFast.packedGroup 6 0x21243ba80e1072121260bf84dd068e34441a0850d13322124484439188a200d41bc8391089e10ec1b2847f001a149c54d4b0180de10743b9803d11aa231c3be45ed8be613744d2849b091617b46138d110b2a226c0c38347149b0224286441d927201bc15e80e71336038452680d71a5a2dfc26e8d2f089211141f385df083a107c5a285950cf62f940bf8aef93321aa2526c11b01ce2dfc13a81d710de084c157829b053a009c62041dd82fe0d041a3827f131620543f88719165a29ac0ee8be717c90e561818394947b26541a0817f0ebd1f963f28754933700f413a81d712be266c10949cf84ea075c4af8aef1337059c4e74325997a1144591803506490fc615e803d11ea005a037c2bd00de0fc43c289390ed10fc603780f9057a00f41f88a3d0f0617fc1848a670c56266c3c84a3d815221ac5f946459456178451e43f1857a01bc07c80a907e21d8c14b8bed0efa1d0c35c8d230c8a0c0c31587f512c90fc615e806f01f2109401e80e7149a2c041f8874503fa33c2580c2bd01f222cc4a98a93852e1e62526c93900dd254e5808d22927302a459446458bc22a4a037c06f0c8a035c0708b190fb1191603782bd0ed21e14322884b90e21eda322c06f057a1e1429a864510962fb43a5484b96460a5c3f04645857a1e1401e83030c8a1d2c0638499149a10bc3ec85df1455191637a8535007a0c9465e87d110961f621ebc27f0c950e6614c864506810c9e2ff8a2a864b0c9c19280750096332a037c06f09ba105c1eb806f057a039c1cc83f189ba11042128535112a34a43a1439980de0af414b8a6709ba2c1c6868d2f0a6a039c1cc87630f061e645b88918873334341f384dd160e34bc0738d1c80df109429a806f0eea2e6415e8cf107321e443848bdc873333ac18487c283fb266c44a406f807a038403781fd12a60dac68d839483fb00f429a8cbd057a0384228836b19ba1e5c0fe83f1072b24e415b41fd82020e640258395116607f415b825904ce175256eca5f0f05269e1fa850e831b136456e406f81c20af403789a71a060c9c15b818d03de0dac29e4d0381c200f45f687431a0604040b3895e9a072fb429a80e1007a11441bc87031a09269e21289a6831b00f44a9406f9a0600f40c680e11a3614d4070806f1a43323c15b420b84ea075c105418d807a14d465e818d03ca34120c6c03d0a6a32f407084250202059c0c6844f09aa13fc1d9836907460fd42864d1b82ca113a682c0e1007a114402583ef03fa0adc181832510be287c3b34d03807a14d465e8d030732254a681c03d01c204040b3818d032e114401a807507de07f466fcc8d056d33762c8853899ab1b2c2cd4cd3836214f2668cbb9108500f6161803c998b0d0419f808504de062a64bc6410cfe07d2644c1d103c6190a603cd11139a3342484c30b01122e04484889a9763007414c83090bfe0b6c52f8cd3067d224e243889297330a5c4174b95831a3312578cb1910552a5e31485ed0b2a28e24ffc6210a75274e3ca8bed0eb5260e2ff8a9692f30a5c3be484b86da34323fac505068100f615e803c8a7f1614644406186b601460f28530807b0184073803d00a21e143e786f30fc61da43ed87dd0fc2262c14b87d708b211943ec8af10fa106264e6850b0a122ab404389d280a300f403081890f2620e441988090fd61c343bb88370be617b468d80511071110e19f834104fe062a0c4c03d00c2062468284430e3a1fcc3bf88450ec205fc24f895b14e22f9442544439a06337c221846508b22dfc0738d2d0a7e0fac3fa880c8a7f13746978b251a2214fc4c589a50936122c5cc875a8a7f13743af8d2b0ffd110e3aa898b1049062601e806101ce0624373878b0f361e543b187990a7e1e4426e8c5f061a260c3c784650f120db422189790892107c5ca8a6a9307125c35b453f8f32116414b878e831300f403080e703121dfc3bc876f0ed61df468885f3052e1dcc22c84650eea1db426e8b4506da165422481ed976a19c46874189807a046c03080e7031207b44c1871d0fe6206441f8831104e19ec232880106da110c223897909be343c339866704e207cc19f82550a7d260e0c489830e121374697498380c200f40c481ed0236039c4c1846513fe0fac40688070feb301c3fa49ff81ce018408d81ed130611944ff4b99984e165444d81df04fe2f2c10949ff96fe27fc3fe827503ae325c66e49ff9a222c945bf857113fd2dfe1a983550fd2137422145718ae22692578c4dd19a927fe41787f109ba19ec69249839042209440e88030fce17cc4d284dd0cf634445a2849b091611142ca8697076f19bc68741ed9a120edc3f98819108a20c44ff8497134217842fa85f7138607b430843b79a1210940738297107a20bc40a83b709ba347233ec9a5164a34442b8c49b091625bc5d8895e8313038413a8a1f03ae2bc201ec06101ce00f43c287d30de61f8c3ed87dd03121d2c2b887d909ba29343eb84650fa20db4603817d0892110c2cb85df083e23c40a886670ce603722b8c74b0fb611645f687d6831300f43ed87e30ed21e1403087dd0de61f3c3e980e70ae21f6426e81890fae119406784cd0fa20db46038449132e110c4bc85950b2e177c21e88f106ae05445cc838683131f6c3f184dd02361da458381890fb6122424a86f30f9e1f4c0eb8b4b0a621aa41b0842b16fd)))) (q (q (ReplayFast.packedGroup 6 0x7b607384dd1a5e23c461485df088a24643d440fd802e03f43d1845f0f5503f607e8017059a07b417e83138f520a5c3d941fd86121e720f6c7a906b62cba00bc2c3002d04de1a3827d1085005e15e8016811b25bc3068bc70cc5005e00b879b002e1dfc3f18137011a1d8209bc97f1071023600b808d084a1c7409b837d03bb077c0eac2a7055e14c4296829b053a007c1c84137802e023408d84250fe61c74073880103be0a9c15781e901970a6c14e80ca811b005c41382c3002e023415e879a811b005c3f18839011a1dfa07ccab91635023640c87f30e3a039c676837d1a26257a00bc2c3057a005c3c987db0eee1c343f5880901ce34dc3ed87770e1a202469a406f896e320201ec1510889005e00b806f197d005e00b806f1945005e15e801700de00f40ee808d019e1d7c0ea86c7134a31e418187f51479023649c8a930f1d00f601e80f9002e02a4073867d10d60e643de86ef0f72033c69b8c98807b03e400b806f007a04dc06781d5011a1d14459817f191a31e2046c0cf03aa023426e8d2f16fe07b40bf8acb1a6d07b6067891e811b02343ab41d58e221fb440687951a6e1d6a09bc0f9002e02a4037813703aa1e3c0cb875483ab33c426e889516521d1209bc13712720dca09bc82115e226f406b895281f3005c037803d0882038407c80cf08a20fbc2928795011a1d6a07cc0e1002e02a4037803d01f20fc4673813703fe0c0c32283270f0504de189879481f31104037803d026e1e3c04680f8826f0384037803d026e274c0ea81fd0e890756220803d011a0e5209bc0e1007a11444a983ee802f0af400b86e30ed61dbc03781370eea13740ea877d0be616bc4d28c07184d075600b81370eea137401e81d511aa1d0c0bf8ccc83ab005c09b877519f61d8c26e876b0ede01bc3bc803d01ce1dcc6708d0d082e243c17a80d7120a08040ea876d06e2012c34d86a3020219d40b385b083ab137448786e30ed60d6c45c80b5019214c40ea86411a220eda09bc0170ec601bc3bc86e30ed61dbc01e84490ece04dc3be8297134a22d43b94137807a04dc3a1817f06820c0c0f64017857a005c1c9817f10c60d1c6888b25061209fc3de86ef0f721e0c0c4864a8727005c0738543072619f435c8cf91a2215c42f989a509362aac5d986ef0f72271c3e1867b175e1fec22246b9802e0e4c33e803d01ce23d41cc467d99fe1e0a1ccc3f11a122dfc6888b25175e19f42ff830915560e6233ecd090f7a271c3e18667121e17b63398d0e8b632e1c63e4393802e00f407083930ae20fc422784d50b621e0c58a87988b6322d454e89a50f961fc438c84488ae30a5c3e588150fe21c6467a8798872700f447a83928a871d143a4874d0dbe1d44224c86b1762217a1c9c01707260fc667b878e8727005c070803d07261e0c2ff830914550e4e00b803d01c201bc18988c916d50c4e38887ed101a33d43e34017857a01bc00b817f007a0c4c22084dd0a1634bc44a8b7f1596121c69b88f683bb07744c58798862705fc046879101c207f4667878e811b05fc1a08303011a07b440387090fd234da0f6c0e1056e150c228419790061c143f38d36811b1c443f6880d1a6d005e037803d01ce0c4c22084dd1a5e2dfc00b87450ea2065c40d808d0ebd065e3a2875b08820e4c3aa8ce506fa232a00bc31308822dfc26e8d2f007a005c0cb87990be6317c4e6830d0f321e2c2b8419789ba273c43780d70b6102362f985af184e344433d855503da111200bc44109ba34bc037803d01ce0bd447783f1002e112448780d704ea1ba466b819702020cfc0468141090e1ada224c8ef09ba34bc07380171a1a243c1f38d11164a343c3398baf0ccd0fc63ca882115e2035c4cd431380de00f4189875b0eae0fc440d875f0eaa107645a89a487e30e4c1cacbf119c90e4e21285230fca10e2192c3730f290c4e037803d062600f41928a2d052e2694243843914650c9638887ed101a19f441e4313995204de17a890501c20c942288201006a01d40cb8101011a04dc488844e80df01bc3ed877706260af43c943138e1a1fac40480e71a6e34d20c4ca7117c905b6527843681f3005c3aa406f857a03e43c28769127201ba0a3c86b0f6d01be07c8769057a1e1442580f900de1f5c0a387e113161f842f982d50de61f3c3e98535007a039c1c987d909ba317c5a289cd151606242ca849b091618fc32486af0d1e0c4c02f8aad02a21434224836d0809051e16a80f90ed20af43c2806f0fae1bcc3e787d30a6a00f407383930fb225743a584dd14e22f943468147139a23c45a283130b2a05b46008aee828f13742ef85fb0bfa051c22286a9093a2cf21c8c3c717ed03e603782bd01f20e441ca878f0f06033c18488630e890e560548cf7019e21ac4818748872303e403782bd0a6a00f41c8878f0f06299c3c8839381c211441bc844f087210ec23f839309fe056408040f980de0af420e878f072a03e40678745109222ca1cac2bd083a1d8c037878b0f0e1b9c1ca80e10f220fc42f6879887e30af43c884dd0f1e00f41f8843911261d121cac2bd083a1e2c3c386e7007a1ae43cc83950bda1e421cac45106d6113c26a839513291ae615e841d0ec601bc3c788ef19b11076037841d0ee60e4407c80cf0e861ae4424c17f038a337a1c8c06f083a1dcc371876b0ede14d401e8b010e86) (q (ReplayFast.packedGroup 6 0x86c2b38240870707f411ec2bb0ecd08860078b9083ef0b8c30e821b047906f61cc88b5030a2b6c68f81850a16189426e850f15960cdc53e830b061a29ac33186710d02037c4a780f5017e2f04582827510fa0e145248383085a088429c85e303ee06f2479c42b06c221f407b48d584ea284245ac867073116e645a8399028e1e4c0c285b906820d1c184878305ea1d1405d8499116204bc13e801b010516e60a38793073206140c688b50f161e1c37388d50f2e2e2c32285b906060c24186878305c6086c00884870c3a159c48a855a80230c340c28b8b0a16143c19b897509ba1004535867101be03d4078801110f916e61a282850b7123560a38793073222d40c285b311aa1d1405d8499116203dc00a808291ab051c3c98399116a1d8c0c28a3f0f120d0418183090f021e0c17188d71222232c2438c5d111d232e37489051242153428783f5111e16144bb488f911e08b65f08a648403148c0ff8201045922d61cc8147164e1e4a29fc2fd0a7d0e660a38399002e1c8c392846985761c9a1ccc017028e1c940be8398875f0bcc17181c70db10e6623480170e7222d40a387250db61cb439883af09321c846258a3f0732232a1d7c0a9150a1b6c3968731086610bc2ef862913aa0e641af852d167215541d74469802e051c392846906060c2439482f3056a0b8c0df86d888d3005c39c86db0e5a1cc451f8a27073311a41cc48cb8a4a1cea45ac147002e1c94423817d86060c2439482f3183e185c30c8b73090231941de414782fa1f5c0a380170fb61cac5d387e09127193c51c86b51959195e128853a828f05f400b87d70e5603040a387db0cae121c24c88ed0e95212e24c89668caf005c39580c112c9020e219850f01ee020c5688385080a012432b86b49093133c25d8a7490370d84501469392de1a4a3fdc96f0ff520062478acc807300e407b47fb93420aa42478afa8c430bd431047f58d320d8a3f2c9df18de24c23eac4bb18c1191624a83f90a1d16e65c583450c8a13842dc453f97c2186429f86168d732f8420e455b9702226c5ce855a8bdb0a5c39f417d802e05f439c8b69103d14162ef85fb156505f600b817d06aa3444282873510060614433834703ca17b233ac08100262ea22f6c185054e0abc5d6829b053a02f4535864101020dc43378ab101e91416282818512e6277c4988a8d068e08242f6450583ca005c39882a7055e0a6c14e80c90c86326c28245ed8bc60a6c14e87d5127a0d8432086530cde012402f8ab117950d561aa83510fce24f4396417d80521c1454686da802f005c0be87b487af02842f243b7868e06241eb43958b0e10720bec395002e1e7c00b83ef02fa03f400b867a87270e4c532417d8cea005c0be88f50e8e05fc3d287a10dd634020bec0170f4a1e84375867501ce116423287ab0f46112426e879d1a2217b4185817d076e2db428543b7802e19d423287a308b21eac26e87a10f4a1bac224879d1a22039c2f6830b02fa059c0bf83b7019e1d1a0bec7a50f421bac17a817d0e8d0ede3d087a50dd611243ce8d1109ba1ae43d88619090e0eda35cc4250f4a1e8437586b902fb05f43e9ccf30c951ae6302874713ee0e4c5f08c5b0c3917b668887ab09ba1e943758a510c5a0cfc2ef824b06e2111433385ec8d6f15dc1fd8a168d471384671469b90c61d5233ec3eb07d218b21c9c2f5072519d600b87a901fa19d433dc2c90f0119d600b879f0f4a1e843758d110a0a0c2c0f282a7055e0a6c14e80c90c822e1433145059a220cfc1a0826f04f6192c3318675092a14145c0862a8ceb2594064857918ed03f600b80fd0f5910762c283bc81fb005c07e879e876f13745ff40fd8cf60edc33a80fd002e1ecc3c080d1083919ee00b8765002e0edc07e88f512fe1d1a33ac017076e03f433a87b313161d1c067841c8ceb005c3b28017076e03f447a86eb0f421e9469b87468c8b2e745c086288c4318645b98617097616c62c28b0e8ae32f8430c86170976161453243b7802e1e7c00b876512fe0eda234c53106b60d7c2348a97030e09ec1a244698bf6188447943b7802e0c4c00b874708d20c0c0fe82f5076e033415a8c6905c5150e03c8b90876f005c3d487650f4a1e84375878103be0eda234c017143e1d921ccc62b0c5a177c2fd85fd0b2e16446778173073103f600b80fd0f590fc625b8cb681fb005c3cf80170eca005c07e83f108b21d1c0bf86eb0f421e943d584dd14ce1e7469b850b10ea1e042438c3f0f650fc61ca80170f3e005c1f8876488bf05cc64243f181fa005c37587a10f4a1ea43a3817f0932225427084dd0f56117c3d18c31129903f600b87ad002e1e7c00b80fd07df231c3d940fd802e03f422c87ab14ce23bc3ce43b792be0a9c157818715d90e660c3864f1702292c28483c1085903f607e8395802e1eb21c9c111185d0e46043818a86e7161454d40fd802e03f43cf4371810a29320f6c1db0a6103f60f68535002e039c07e844109ba11a41be8373061a0c2c37587a10f4a1ea420b890f1a1a0dc4521869b0d46061c33a85b086e703f4220846903da005c1be85350f5211046858d0d11e20f9c1b885fb0bfa2d4c34d84950d2d0c9e1b08530859b076c51f41ed802e1ebc00b879f002e03f43b284dd01ce07b4186830b0dd61e843d287a9175e105c35b8a6b0c9e292c3388b87121d) (ReplayFast.packedGroup 6 0x2ec55e817715b62e2c0048503050a04b24e3c27d1112047a4e2c9ab01ea011401f8382933715dc11d49118b66179c488411f8bce047a4a9c4ab14f90f8e3c386e70f220f8c4eb411f8b66047c423418b86820cfc042818a804702dc0114221804e0882449ca9d112523de2f988f680470d7401147d5959631f2110c079044118861028aea8bb323bc31043db8bb227fa1c8c2f50fa909762f8825c870700b4521417d87b60d9a08fc9110012140c184830b061a047c1c1879d0f4a1bac3a384c705ea09f40be43838706047c4a9830d0616002428182c30e6209f41a3839114250e0e08f83090012140c1c187290f7a1bbc3b382bd1a6a1e0a4c3c22711650e0e0048911023e2714186830b0706140c4c38743098e09f43a182f50ede05f24c3c28115a60d1c03f8986816b02d423ec29d05510e0e08f830d06162444004850307060af46388745068e131c3c5874505ea0e4447f85c48707140c39287310e421c8c17984c7050205f630e8567068e0e442e2411f9222047c393817d05921e044d386eb0f421e9467e417d8eca257c0bd87a50dd629ac18183090f3a1e843b28d370f020bcc1718c1f02060a04186830b0012140c1a3817d025a02a41c1417d882e05f4562847d085d047e08f89c70586266a4e3c0c70552178455589c5134e26f24e2c02700561b8c1408210937b031c157830d0616077c3b587d29337269c186830b0db61cc439687d2823f047c4b6c2c30d8b0aec39244a382f6257a0bec6710caa1b1208fc91102fa0af4638898b060605f415e878b0dce0c341858a6b057a1d8c0048503068e19c432a878b0dce1e1c08f84a30d8b03140598123172e190c4e189ab15aa0e0402344a3882e25645628491173a2a0444d411f8f161b9c3c3879101c20adc0f7820d15c6072c32180b30836047c096417d82fa1c9223ec487092218745ce899a825b199c362896d157e189c23e8b9d094604b4219447d8832124423e49a7850a262e0bd8346825b0f24096496d8bbe262a488c0090a06231c38c87f1102a21044b689110182269c4ae8955129b23dc3158ab51299269e40a87f10e320c2c18687a69337159c2df47a781821e9c1544911918e24443cc44e78832139a4c5cac5170124464888979918e16e24bbc177017603c24b6c8c712221cfc4b3c2c30f651a4e2c883ae89cb17cc31480090a06139419f824b140d13964d2848f094217cc4ca8629067e1394125869292bb0604142834492a70b0c36d48f78bf617f447b494d8c5218ac2c986ba91ef177c47b493d857a1eca01dc03b0c5524e602480f4923f2b545e0491994ee03d203fc02700fd24464888b210ef924462f9866d16861dea093c16f024d120618181fd183e0b8c30c861716e612042b08a5a920b239c3a348f591561d1a465c2f30c2e18645b98585117f12cc1de48b589661d4a455c4c711d9062e0a5818a911f05bc4e2480186a214aa2f6c0211405110e55b89df15e624c201dcb250682052c221402380aa079c01d802288d3130c30a429786f60a5a1d7c27d16f10c4e0ed823a823f047c21742a389460d7c21642978a9a22aa144c3530a71097620b83f2837b123c30641478ece0bc43a1401184de1a4a004c00900221ddc30f8339084a051c0c6c8b50f25049e0c086628023287c0ed80090c3e0ce421281bd002e1ce441b830d0616269455b896f09422002004c61f067210940a3801706260a5c1d787990e4a0614433830900121e0c17a83470e8a08c405d88be80130ebc30f8339084a051c2f68763002e1c940c2878b0dd21b9c18981c906060c24185830d0f061e0417282e30206049c3a28905001203c407b80370026074c5578a9508621e2443e852900ee245403a8797051209742a6821880130ebc30f8339084a051c18982970f3217b418183090f06005c39286e70f160b9408181270e8a24440c2818d0f0e02bc05f8011092a109c0e9864300120a8c68385e480231d8c18183090f061e04171830b030a1e2c3c386e70022142c287879711961e245248553111d049e0c280bb0932049c458801b12310ebe1d788670672187c00b85ed08d21c8a1d7c61f0672005c18483af0e5207f40c288f4875f187c1898297060607241d7818515b617b448782f3056a02a448f82bb0f4a03dc0098c1b1231247e0c28adb06261dbc07b801316da24660c280110105243e3d9890985761df22f6c1db06250ebe19c8017075e1cfa282c02918b10c4e30f8339084a0c4a01cc0bf00710c4e0a381bd1526141415d83128b730aec3d94505802e06f42f68b2712f10e664d385d2837b06f42dc83990a0a0bf4179875914f61f12282c1bd073216e4282817712be1ddc45ac2bb0f5914160de83990b721eb4386880905761ddc282827515c20c0c186830b0f8a0b8c10d88b515d208ec11c8567079a18745c88487003610ca45ac0a9056a06fc37e45058e1a1fac40486050eee09d41a2818102de242448780ef0a0a22d4314490f84261dda484c62b0bbe17ec2fe821301de23de561896c916b084c59c80ef0d7506f62dc81bd07320bf417988b5030a218c18481fd11eb0d1c13a823c916b061452f8748870731a415a41bd916a0e640c285b915b606f424a8499090e0c2c1868309060606145658b0504f609d4330865911ea03dc110838291eb0c2418180bf00b20e0e1c182e30c3a))) (q (q (ReplayFast.packedGroup 6 0xc0c5b48a0681470fb416a8177017625dc1a0834715b603dc186830b01021cc405180530f16198c0a68677021625620d6c0810b263052029c5e701762af40bb8adb0682277c0d680528e6302ec0928235046214b21f6c3130bce002403982f310061cc41f644438bce23dc35d862a87db0aec3d843138bce002421283130c0a039c22183ed0e861d9c2638309124609a21f6cae10c0a1d2426383ed12bd110e0bb8a7b068e09d43b343138626110c5b487628887287c2f380090626266c45587510e9a1b7c22187448e63185c30c8b7311561cc24cdc31302ee02ec1a0834715b603dc040888b0ec61dbc4de43138bce0024039880311960bcc3bd875d04ea131c19f895d0606159c171821b0625200e179817701760d041818c1f02062db409446f7809a02620f5c1eb056915e637b86968947149c1de43ef832e032606481e3055d065e2bc864280ff0fbc39a819709461dcc164878f0e0a200c03f89cf0a06179c4cd419787de065a46cc2c90ee5128e03f8a1e87df01fc2518a1f0e4e01cc4e787b10eca269c3a383ef11b21e8c030867a934f284c33d48f593fa2c4a1f7c67d0dd61e841f787b28947128c03f88f5143e179c19f8341010a02d40f2826f055e0a9c06485e105362ab41618a0e91eb287c15e82c30ec51cc62c288b48947128c2f3807f139e140c36d873111ea1c944fb899b83ca33141a082a70bc22ab247ac0730e7a179c46587290bfe18a419f8ae10b1a09ac391859317b21cba2c9c969046628fa251c4a300fe287c46384e585861df2251c73f0e621cb436d85e700fe13921f7c5e709c901fe4e7850306720c0c18483ef00fe1cd43e087a9057a1e3c2518c9d0eaa0bd41718c670436079447a882318ba164c40748f5982e266a251c07f032f1ea439a82bd0f1e0b0c0cb87728903269c3e9407f87de273c03f81fd09021e0450988f4890312040fe407f80e60fbc18489cf13a60af403f87c90f06240c3a488d900c21eea03fc9cf06060fbc4e982bd00e627fc2518a07058607942f38503055e0a9c29880c90bc20d442968aab0ace203c3a186df00fe280c68b44a38946284e0638b6689470df415e878b0dce0b0c3b18d190caa128c0f681db04ea0d84023821293ff01cc18189cf13fe281c4e781e50a6214b41ad8567101e1d3a503c7970e8a131c17a880f18ce317467449ff93fe031c4eb82af03be0b0c3b649ff8f120d6c16181ed0ec5274e03983ef06120c0c4e787290e7a232c39289d30e4227de6048b6693af0d6c31749d385ea203c6338587077a131c62e43ef87de273e2f3861f0672005c004873487df273c09683ef0a06231c40a87f10e321e640f282c30efa09d403f49cf825a0af41f749c78f860bc43ab49638a1a2664202495d85e618721b7c36f12c525360bb8c8c922332c421a48fd8a4e003236bc27d0ef51b4e21e86a591fa0d9a33cc0d305fa0ad22c9c587161d163e5b986170c32161425b8a648ab72d6415b448185e612022a5c5af134a0f2c2388cc08a8716bc4d2896f09cf0f2c355449182fa10f21ffc6610d5e101a1f1c273111d01fe185830d1a6e01fc1a3422783a221620d7c4c9096e2f5c1de407f80fe084a016c02d005614f2096c8c70e7d047e34286d280e7047c1138073018225540d74073844e01cc096811f0f0e1e2c37387830bfe179c0048503154a18ac4ae8a7b035e0f8c0b781270c9e2f043648b35082e139a1f1c11f025a01cc11385e700121e0c2ff86290b1e25743158aa5148a1e541a285b712d21e2426a86a507c5089e039812d061a0c2c18482270f0501ce0968911023e271c2f3800900e606bc33e80c1015e02fc3a284c705ea1b9c3c3895d04fa23fc1a2816f075e164c325864303a614b2039c30d0616089c03943df83f60ada113c11f0bce030453780e7084a0d544ef81ad0f4d01ce1138205025a24442f38009138e1d1426382f506061e0417286e70f161e1c185830d023e039c13e88ff075e17142c685910f2a07ec15b80d7181a01cc2a58789145e0ffc0e9834c844f04b408f80e706720b4a0a6c14d014614120d6c5e11555014e18680b5017605dc3f2867914d6014c092812f02171244085412d825a06b413e833f03ef0aec0fe41ad938e04b42f3811f00122964488860501ce10943a18767098e0c241348167153104b60fb8911025a06b40d780a905760bcc100cc1d056906be08f8a6f157a06ba0fbc9cf14b232820d7c11f0bce257433e80090a062444302894c835b04b44e7891105e6179c08f800914b216cc30f8303061a0c2c60f82e303ee0aec37687a50e8e1e84263810d11fe187460e81ad18ca0ad45ac80a90dae14ac4b48073035e089c1b087a300ea152c03b80db0f5507de17982e30ede1b8c3a18765098e319c30e856718ca09f454d8b59077e0f7c15b80d700e602a405f82b5028207240b381f70a8603d2039c0f101e614ac4b4818100e504b608f81771532047c0bb89110606307c081820105761e940968911023e0c0c10082bb05e60b8c10d830d01762af40bb80f715b62e2c20b8959158a121c248861d0ace09f43d28bd30ab50806488830305e60b8c08f897701ae273c52c82010ec904b60968346939f24442f3800914b2271c4e782bb05e61ebc3a3827d0b22131c57b49cf85e616cc30f8743098e18742b3827d18fd04b618685e7023e) (ReplayFast.packedGroup 6 0x29940a8836d0f12028c1a3888902ce1d1402d83a905a5028e03b82490145110e001827d0f2d0f9606083ab93421284498862f00421fea051c78b0dce1e1c0da401990a2131443240038032000400187cd060a0c1c3da800101ce1f342fc860d090e1094051834702ce188411ec2bb0efd028e3f988190e3a0aec221877e8007006418183ab01460c1418380030bf21094073860d090e125c11e834702ce18841d2c2bb0eed08f638687eb10120aec22187768007000c0b3823d0bf2039c33684250c1a121c310828585761dea001c347047a17e400182851a1219b44088554850b17ac4168007857625243ba4003847a17e4279863b0b1a182c56d800307ca0e944084003888215541428427129216ec33083530006001c1a886510a0a0e1c49c45558fde0aec3bd844384fe06d211ec5f913ce109407383ed11f218dc31a89f309aa168c2d08cb91a12230c306860b090e12842b3848f047a0d1c0b38621141a11ac22182bb0e85110e0b3801b082a279c2aa822106a6110a2aac067077a1dd402d83a8891f0f9c5c68806847b105413585d7003601dc212823d033a1d340da423d8c42283423580110a9a1daa051c0190f7a08f43e28185160a092405181551785028e24b8001014508f61d583030032123c11e82550492279c2aa8b9f0f91155621280e707da23e431b863513e6019c20a87c309aa168c2d0888904421f1c4428c49068e1d241b6805b02ce1eec31083a90ecd123e00c830302a2055458388f90f8508f600c87bd0dde0eac181800113ce24b403b818107da08f43e442638c6e135427a8b0700ea035c131423d929208f21f6c6370c6a13d464f43ab891e0eac1f6448f8856272468483ed0bf20c14183801b0c1a1e843d284a1088725bc0088aa7113510ae18188f8884f006c2b580531136282c55343ed80321e721c9c393056d0eae2fc8c728753248437b436f898a016c5114019860600641b7880907521d4405d88bc87530dbc40482f105c61c0445e80a9109a0ad21b7c001103223e4403836f0ea202ec60543a584fa15ec2e042218bd62e320e3c2e50c6e03ce241889e81db03a40768a8e803303cc19d818102de05dc16a83030002071c22085eb1a12006c4b78109125a093411082f10e9a00621c9c2bb191d0886084896f003606040bb8001069a1fcc00cc6ad0cbe15fc00c41c393ce070c00641c781e606140bb830300020884181800105c60e4c0e386bc872703cc0c2830305ca039c1c987ab181a070c367439386060b8c12581c70df9092e17184f3049618ea1b7c2f1069b18d4189c2e30497071c0994019847e08ec00c8058848315945ac41bd84aa16fa079c1bd01e5086e47c87aa81e703cc0fbc249068d03ce1a3800104f623ac4b7801b05aa0c0c25081f702a2055458380f10942125c00d80a9017e25bc11080f3118a181c10d40f38fd603cc3f9421b8c7e196402c821a84430b5417889c70ec223e43ac421b85c6086c56c824083ef0c5449685790d1506f644085df1889028e18a80a30d1d06d600d896f11360426250857d0c2103ce47c87e88147006c3068611135a29f42fa83c70c9102161af89ac80a712845db401b8bee06f2000c8c70bce028c1a0816f02ee0cfc042800100a6006c00485030e321f2c3f885ff0c5218ac12583ed111e049c05780bf0c8619dc14f810905b5028e029800106121f2c4d284a1091e2d043dc86ef06160c342f3801b014607dc0c08bc88147000418480530f962694250848f0be61ee437785e7003602bc05f842b084e25bc35685e50c9a06d4298400180020cfc1a0816f0146088413780f28443028c2f38001068205bc19f808500a6006c2f989a50b5e18a424784a1049615542ed80c10dce1e1c00840a380020cfc02988c7014609d43be40a380a625e2000c30d0616000405180f38bce014c00d87190f321fc4060893113be18bc14d802100e62ea44478347010225ca051c00106160c342f380530036269424784a112de028c0c085db01821b9c3c38ba481472694250848f0bce16bc029801b068e2b6c119801112621e1a039c5ed126100062f38053003625e4000401b955617cc40a4001918e0c4c19d818106160c3416a80a30bce014c004850300e61c643f8877d111e049c34e800101de247a000c0630da21a1c32d85e711ee1aec313800107522b142cc841b082e14140ec893506de1902000c34d00b20884000801b01e622e4282434d83b608e410681b704490c4e185830d00a60d1c56d895f04f61df43b7876b134a2cfc2d741f7934a12842f3834701ee020455e830b061a002428188f7037a25bc2ed40a380a62d043d9888b1211014e2f380090a06181405181f700a60c4c18485ff13f62aec33e833f068218a43738787010a092c221821f06990c4e5b4878280a707dc0518a7b00a61e0a0fbc31303ee0aec37541f78bce028c189839303ee0cfc0048341010a05bc281826f0cfa1814093868907da1cc41d283ab12a51cc65e0821f05761e7210fc29f043e24321f6c67d157a110a1c9c0a3062605dc085c1f70681028e30285e70012140c21280e707da028c085867d067e0d04042816702de1cc4137839301820d545378442872719f430285030dce1e1c3a28443098e0bd440780a918ba161c1c9473180e61fbc38a87970fca09bc325410b81460fb42f3800900e6)) (q (ReplayFast.packedGroup 6 0x3b600188150e32001c060800101da20dc0c281a985520d1c14c8249084e03be5f5897281db000c215882e807302ec24c8958800f000400381a9007203b43c98185068e09242aa87870dce1e2c18186370c6a13542c683710a1624b433184870faa180430a8567186503b600381a900721e2c18189f30c6e18d426a80ed0e8a06fc0778796837f17ac20b80bb007a05dc3b882211112092407b88b9070200544a4887c81df16840938a6481db18d44f984c70b1a18542ae8a650b0e0ebc3cb40778b0e133c30a4039860608b401c80770c6e135458380d7056e0aec0f78b110e8609f45484077860601dc31b863509aa03b446685a70726035c58340ed906a22543ae40bf8c6a18644f480be80ef0c0c4f3863709aa2c1c18186350c6e06fc27a802901ae054406c82b70576099403a8077038a080c466875d0ef605dc13a87ef10221d743e4877b060a198c0768b4d0c8103b60f781cb041902fe5b980af8752185a01cc22d060600042f584170882046c17e88e901de155468480390ee203b458389ab09aa0fa41a9863b06260b7c0c28b050c8a253c4a4824909ae02bc05f892d0c020aec59a8a0e85bf0fa416f87c481db17ac3b884411a12155418182bb01da06145828acb0c8a2524124876b0cc60efc05482b503922a2426b87d4877f03dc45c8015128e21f2076c7770ac231b407643a98aba0ef201cc5eb05fa23a4181822d01de155441a8185068e092401c8b0701ea135431d82bb0b1a1dec103853b138900e617e88e901de20d40c288110fde0aec3bd8039175e22dc06d431385fa0c4a116c3a9060618dc31a84d50f5a08b444a874687572dcc62d86168753239c181863513e61d1c58882698f6216840938a5a837f307c17982e309062dcc0df422d85fa239430b855d197506a6003841700060c0c3cc85eb04c206a42aa826912ee2c1c3df877109aa000c3af87f1102a1c6418182df045a18ea16fc00300020c14331864f0d762f04364829f09d2180c2f2422d8f960bc4116426981ae0adc48781ef050231ec4a441a98006210413085eb0e36105c18181a90ebe09a452b883684d30fb403486370c6a13542d1844501ae0e4a0d4c00304c20c0c07380a3106e06141a381a9112e2c1a0d4c249030a000c3f88815121e2ebc01c8a2901b5028e420871b088210941f6806900ce067420a86370c6a27cc26a85a10b462c4c262805b141a11ac1d48b0701ae3482003c3030672028c0038791035220b4134875702ee30641a34269835220b417e88e90f7e20a20d4c6370c6a13542d080ef0eae06a444a8828835327cc1de81278b0e11a2077c2fd09a1001e00080a3000e0c1c182830311f203bc3c586e70f0e1e4c0c2812712920b7c32786c90352122452584eb148e15a4479852a835325d4285833709d614141f28a84824f0c0c47c8793030a1e04373878b0dd20c1c182879709f618dc31a807709aa13dc2d0864f14ca1ad41df83470a1a164c20240ef860623e418282d50006109407381a90756250c0b3818506761fac3868809024e0aec3bb8269090e0cdc0ec8641039e2b5454f80ef0bdb106421743e581ea02fc43e43ab91f21efc3d641a9860623e40d4818514ba0bf41d541a986060f9415d88f905aa000c212833901ce17b40d48269090e18dc26a850b12be1dda2f6c2fd09a2257c3bd44d197c2186431a89e919550eae47c83ab10690f9647c87ad030a18dc60d84d50a1507de0e581f1146905c63af84c5106d028e00187990146061400187b30576257c3be40a3800620bc18188f9106d001e05180070f220c0c47c87bf0f25001e0518303000e1f0c47c87bf0f89001e051817107ca07dc4148185000d07de0b8830303ee13422b0c9490eed13460018837030a252448443e58f56098418181f684c3000c3d9417180060c0c47c8170845b16cc171856504c216b4292813282e320bc1798b730c2e18641718561117d028e1818003014613440b888410f2e20b43e481f785e60b8c31b863516e613dc0dfc565077905c600183030cb205c43e287cb0f0618dc31a84d509ee16846248b7305fa22543a4417180060c0c0b880a9017606fc3cc874505ea319c1168634837f17b43af82f105c60ad40df86e082e30c0c00089e702e21e2c3738793030a13ec03b834704920f920b8c00306061094303863f0002000c48788150e320614574817103ee24b2268c7b10606000c2688658845b1684116463f85e618dc31a861916e618fa32cc82f0f221f0c179861916e6185c4e5841c89a30c0c00180a30f3a000c18184250f661e0417986370c6a18645b984f70b4232ec268463f89ee168403884d08c0f20dc2f6c2f3075718dc31a8b7309ee32aa051c8f9105e1e4441688cb0f85000e00080a300061e6c00080c10fe6206438e83aa87cb109c49640a3814617b45d3870d0fd620241f245ed8006028c3c983030c6e13545e240a38146170606082a90bc224c431785290c15123e1f4848e8b771104684457987be0b4a221c1550079109e0a48af48147000c3c386e70f16140c00080a30f2e110c00d856b00a61a5c3618555084e282c2748347160e03a44ac81bd0c0e19b22aac15102aa2c1a221c00301461e5c181879109e618ec2c68443173d028e00186e906060ce407383ed13e623e431b863500ce10543c884d50b4616841108b070f2a) (ReplayFast.packedGroup 6 0x1e5a03bc4c70c2a1ba403b858514ca13bc31985a70b92214428e405380a6028c0018a5d0681028e00382fd11ca185c5b984bb0abe0ef203cc1570665014e00388e70006014c03c88470eb901e600388e702ba1d3c20780a30eae17ac15d874300f216842c28b310ba6185426a826b090e03ac50d407980f2298a0aec8e705761d0c09bc04511a9028e27989f1166201e626188b480a72414003c003000e014c3af80790f321ecc3f888150e32000c0518841067e09cc1a0816f0f4d028e07389df0b660a643e58329014623e44174053800e170402940ef93660fb2029c78b0dce1e1c00840198182275a008c0030369001e0018a1f0032014c4878003037e001c0018a1e800f0bc400180ef088217ac6848341067e05bc00385f90c1a1284220848f030205bc00d8d0912de09bc00885db06a603a44d540078f721ef400340ef81de000c423828481df085407785f9074a072c09b8331040626cc2798631082a1dd449085d30ace182a09bc8f905761dd2077c2f1042a1f144e384f3040618da029c7b30e8e000c077844100a503be178815d026e03bc3d5415d842a1eb209bc003035903be47c84f306722f3c2d085a70dda0ccc428815d01de308452d40198032000c50f890e80f3219c41b40198032000c10a8079088217ac6848341067e05bc09b87eb1012001a09bc003068206040b78167067e039c09b827103520ca41a641a98bd6006c2208d09084a188424389c30c1a184453e83c70bea17e43de889a826f000c2f58341030205bc19f84411a1206f409b81a8837b1d343a88006826f072c001833f04d60d040b3813706620ca410189b3037a13bc3188415077a157c2e9413780060d040b381cb069a27cc131863500ce0dbc2d082bb153501e610a8079074a1c3440487eb00060d0419f8ab702de04da10ac00310cd01e60018079037f1d3436f8751036b0d0419f816f000d04de13881b480f3000c21280e700f204dc47c81bf15ca1c5c194832f10a2188424388c10f9106fe0e584f30c660cbc2b1891d0b5906f61d9836e826f0aec4168ae50ee901e621280e7026e0cbc0de81bf0e1601e20dfc9a3037d080e0df81cb85761b920dfc32f00f301e44d941bd86520cbc279870b0f8621442fc82bb0eea329431041378c6e27cc4f384f5069a18d41f685a1033a0dbc1de401980321eca03cc85110ca12d409b40198032110400180538bd634241a0833f02de1e843d2800680331ecc00188670f5a00642fc82d500060ce410d87ab0f421bac3d286ed0e8e13cc3198267066621440a18161067e183402984870f6228045ef88a480331e7403c832b00061bb4196801910ce1eb200cc7ab0e8e1bb42798633003206b642387b08353006c13e810912de09bc56741378c6616841de80ef898a2c2a00cc85110ca12d400c8caa80f3000c3d5886704961eb2029c0530036282a003c10900360042001c0790002001c077879b000605dc0e54003800e0004077879b0182000c422876103520bd409b40ef800e0004001884501de06f417987cd060a01e420b85eb0176110c0bb8001000e2064444895f01ee06b445c41bd81de02ec0d4c0010006001c42280790c32121c4ac40ef800e00043b080010006001c42282fd11d223945b98617107212ec61e85850f7e210a03cc007000201e43cd88190e3a06a40c280ee8353001c00080790f36206438e81a902ee03ba0d4c001000e20e40608003108a05363b088ab026f21ac3e640798002001c03c8839030a06f44af823c80f3001c0008003108a239c3b08177037a20c403c814d0c2604dc15d877f1292210c2c28c3d03b613b429889ef12d504de2c38136829b0aec30c8b730efe12cc61e89490b0a210a03cc0070002000c42288e70ec202ec18181a90f9a05dc1828615090e03dc0038001103202ec0bb8977025204bc03c814c837b000400387b483530bcc30c8b730c2e12cc6328c3c81db020413a887c80e7161c3a94007800203b400380c10bba0a940018303084a0ce407381a90882105c2dd8443042a05dc0c281bd05520a644b283550c5e2b14039868d0d7e0c54255824504aa09442388b0701ae0adc16981fb037e14ec3e341bf82ee0ce40738635037e16b42b2870f05ea14ec3ad41bd842a0cec0c2818102ee001c06081a90bba105c22185bb01da000415482990f4a1d1c3d6879d125a203c1018567037908560d481cb000d06fe31a8637196a279c0df8483048106fe1698cb5042a06fc31a8637045a098427e815f04830904502426194120fb2116c5a1042f161c1de42038f5a03b4181863513e609a20e5c5dd0b7603bc1f383e9044106fe15b821705a506a6076800701820c0c07381a902ee06fc47c875705521eac14c87c30c6a0bd417182e50aca30342ad41bf860603b400081a9067606140c0816f000e03042ee8a5d0e1a202415489650532121c3e2892d05ea0954128853b1066233441a88ff037906a60df88070e1206a20dfc1bf000e2b6c56580ee837f0c0c47c88090e1a06a600380ef818200040d440ed8006001c0df875f01da03042ee8417088605dc00188150e32000415488890532092407741bf84c2046c07680070182000c2ee841708861fc438c82a50606000419c80e70552259414c862f158a01cc34686bf062a09541288249068e06142558471160e035c2bc853b1079))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec08a879509561f1c4558bfd0eb512ae08a81170f29128e2bb852a800f04543ca8007177220ea234c497118110fe24f861084932e7412485be87530bbc627861c84530bbc30c40eb862e0b8a003c1150f2a0ea43bc81df000e217c3e3400781d61f7421f82ed000e08a4234843f075203ac3ee8115059e26bc1de82930b0e30d2149c1150f2a2ef441e400781d61f7438983a9087e11a4149831b05da001a149c2ed022a0a4c0cd84a1869e0c5c167448f821a235a23ec1df10d910fe3ad8469087e1cea234c0eb07961f7221fc1150f2a0ea43bc83ed83be315a1e5c2c10f5d0ea63d780eb057e1f72087c2fb0c2d03e65d780f881d704543ca83390a061774075861f002e1cec1d4886681d704543ca880d0fda1c4441f83cb0e76020405c875b07da1cec41f87af022a1e5440687ed0e22043c07543cb8f5e0f2c215843f01d703ac41e443f822a2ef43ca442b822a1e541f6c7c707da217a1e5c75b12b60f2c13a877887db04540f2879481030aa414d82af030a03c407b8341068e054404080131915045608a87ae87d3125c30843e382aa111208ac2b902290f26470839c822b1f7408a882100020fb208ac3e9079207043ad83e310661f7425f86190c2a0bcc215855f022a0ef2215c4bf07b2161c41d8b11087e1cea08ac4ef022a27ca1e4c83f0fba0f2441083d5800201fa1e4c2bb0fba0f54068873b07921d6c445877887ab0f541f6c2bd0e750f563ee883f07c620cc1ea883d097e0fb43ad82fd056a0aec0e4877904ea2b8451b87c70ffa25744bd84138ace0ee21f6c1770576257c3bc43e9907a0f5615d83d487c70f8c2f387dd0a06187c15d8779002e2c9c39d43e58612218a1f1c7dd057a20fc39d82bb07c50456198811512f90f8e000882103821d6c4bf877887ab2d0c3bc42418482218a1e5c2c30f5d0f2606980cd1042000439d43c793de13b4658858510ad0f0e43582990c1a17744f6413f8af615ac30586110b8a17dc283813e877f05dc05c895505520d1c186830b05360abc33a80f687530c243e3830b061a02b400085dd101a1fb438883a910760efc3ad83c30bb220f42f985af134a25bc2be86ab08e2189c2cc83b10d990f0e38887ed101a0c3418583bf0eb60ea441d83090f8e0c0c056800110420f0c41e88d705ea133408886b90c390f0e2f98c2d19122eaa1dfc0b902ee1f4c47180f687531dc405683a9076332245d643a994d60d041f1833e874b0af43cf43978a5e2e8c4f141398fc2081409c40ad815a11f21c9c29913be17e414c85dd118225bc30583cb0d5611cc2f2410992de042400d86a886df15ac24983b11136282c4c5436581460a9a1a6c43506ca128a18cc58104860f2429743158b46308a189c74b0b0a212216fc5f50ada1822142c6990d65035606a843884e717cc2f389950c520cfc2d785b70a9509a639182f910e21c92132c4cd186d098e43b872084c325bc308849b0d5104ce1158132849f0c3c16c824f0c51095e1d983bb0b15094613c8a908493189c31682491701091627784b310c909060c2849f134a2c141248adb131a2e6c2878acb02aa0224496423d88ca10e2116c1db0ed10706402808f83820ae404782bd0576034c0e2822d0efa1cfc11e8275146e1ffc527897a845b0aec59b8b430ecd07163f0813996861da2047c2bd0576090415c80d3011e10f421c845702fa07041b383b3048a08b4128830304ea07141a381ef02ce0adc49b813884a3287c39188670eed092e13a86d6844f076c51b41c5952209120e0c32910ee279c4f5408f857a0aec12080d3087a10e42368365011e07140e08876811f089c04784a2838b0ae415e82bb049603940e282b7045a0c0c50f824484970ae415e82bb045a091437e8b270db109163b38b370ef9090626684870972132c475871b11fa2c4a11ec1db121d08b63f08b370f6d089e035800c843b0524648421b972610f20b0c3eb0632166a046c7b302c203b43d688670c3e1e9437587a1021e1e04582826f04f606143d286eb0f42086c3ce8b5f0119086e3d286eb0c3e0b54496815510ea086a0b0c7b302c206d65de878082c303b40b08b37036a05dc3ce821b8e8e307443b41b59392187c37587a50f560d1c13d826f068224b40a88155088a177c4624161836a0ce422a84f3089e30e464a821b11f218cc42d816104ce01d210dc4f311f218cc19585630a8216b20dac4f3192a2cc443489f1194d043e0c2834704f609bc433896f036a192c496810f017a21aa0dac18502aa109c4cc850b036a02f4056848b044d023655d808c81db000441280ed177a1e3a076c2bb01d9085619487a8840706cc32141bf83f627720dec6a90bee2ed2087ca03021d06d61538bad0bc21aa40a6c48b0c1904fe1e186aa821f0aa4056819681db00043d4408f89f2043a03bc26f01d9004609f808f0275001e43d807480070f541de40018002001c03b879b042a20e40608011108a000c4aa814c80ef000400381b50efe01dc5938838836b0aec0da40778002001c008884511ce01dc3b040118002001c3f988190e3a00420dac001000e1ed20d6c075065a213a0d4c4131275001e003807782ee01da0aec55d0b11055e229839706f103ae17a8329017d001e5b4800681470a643ce4053843a095a003c053000e08543c9407780060d02003c0530e8a001c0018077108e) (q (ReplayFast.packedGroup 6 0x131e29080088343068400441a5834a00220c8c1910011064e0c98008832b065400444c589da002225ac4b5001112ce2598008896312c400441a38346002222ac4550011117622e800888b7116c004446788ce0022261c5150011130628b8008882b1054004441188220022207c40f001112fe2898008897b13d400444ab89e20022248c4ef001112062798008881b10340044463897a0022230c4c3001110262048008885713040044199833200220cec19d00110fc6263800887d7144400443e788c600221efc4bf0011067e0cf800887af118400443c78202249a1e0c2810b850e2e022838a86430f9c1f58538856f305c41141c78a4e0032009c0ad0bba0adc51880b902f20aa407b82af0bc20a6c00981c7005213744788bcb139a24aa0e3c42718210636312850a827728540d440118022097c09d4009801206345a18776831b0c840c6418f9826063c0e3428587820d8c142840286432ef4004418f831e0c820b2c2550b3503f62af861680131eb400487db02ca0ae43c9400982ca1e4c3d68009057a1ce2004c7ad001203f41e38afd0eed03f60b28793057a070439c8001103d00261e38777067220dc41c85e701fa002439c881f15c21f144778afc8797013c31943c782ca06321e1c3f112210e4e63283f086f3023c14785850202173a0b2c165106e07941bc83f1142a18521bcc5270df905ae183816b06810cce126823882cb20dc0b28c4f0c2a185c1bc82f506650de62438379103d0cce43587c482cb20dc6278164812f013c047809682cb207c06387590c2e0bd408b87c4812f18d431985cf012e0594196825906960cca1bdc5671925043e50a810e80b3011c02c865b0ca50de64c787588017002c5ca41ad801606b2139c00b04e50a1e0058286831f002c0c74375801624821a5c00b13650cb6005832c8647002c1914321801626d2145c00b0515097e005825e8637002c18d4075801601d218bc00b109900a6014891682331e7c3a381190f610c562708aad0a150ade05c8b62801b002c00642ad8b4e0c8431c4297894a031c4b882ac800f0c5400341578a6a055a0dfc1bf000d0a4e1ef800684e72474003425b8a6a1a42122cbf1000d07fe29a825a83f707fc00341cb919a001a0d5cbcd000d05164648006824f0dd4003411f8b4a001a08ac5a9000d04062cf800681f3149400340ef83f6001a047c549000d01b629a855080d7151c00340658a8a001a027c5a3000d00ee2918006806714d41bd40318a6a153a017c53506f100962c28614804312440a040178a5a0084295400b802e002c01786e90dda0afc027400b8016229c00b86ed00ca005c376806b0076002c01288a700d60814376803300621b641698805056e2534363406b802e1bb40e581170dd1019636a80010dba0af416186e9009f21c4372403b857a21c437440358606218a012c0170e36009437a802f0dd20a642fc86ed0066002c01882b706060d2c1a4831f05821c7c36c82a9134a02a405c848711221b1a017c2b90dd9009638d801705aa1bb4036806b00ca00cc00580310672009436c8001115200bc37482b706060cd404780ee805f002c36c86ed006a1bf40178866806b005c51886f90e02140c1c9402f8606279a012c71b0dda0af437480170bf2002c01786fd10be00ec14c81450552177437c8701004a0f5c07c402f80ca01b4035871b002e1bb415e86e9006a22a4017803b85861b92017c4630bf20a6401786f90e0200940058031055202a408081670332051455c83b70d8d00d602780178dda01b40358065006a00cc01886f1196a1c7c15b83030bce00ec00b871b08a613544ca4017807600c40198cb500160adc18b88a7060601b40358065006a005c36c80011152114422a8453035613fc1d9805d072203ba01dc0310066002c15b8317114e0c0c00b86d9007603be4aa86c6807700ec38d806500da01ac005803100660adc18b88a7002e1b6400088ef1151005e0188033196a1c7c00582b7062e229c2f3802f0df21c040128017057a0b0c07786e90dca118c69b86c70332155a01dc031006632d438f800b056e0c5c45385e706061be438080250be604540738017057a0b0c28186e90dca34dc01d4115806200cc65a871f00160adc18b88a70e160c0c37c86d9022a1b1c1398031006632d438f82b7060617cc0058317114e179c31485950c56138c47880010df21c0408d89a509ce16ba08ac00b12aa1b62077c00b07aa1b52003c0070fba0f2c2554061823e1672027c5f90785001e1498061085604543ca880d0fda1c44477875b01de20fc003883b108e0c2c2404007885623bc3ad8007106604543ca84bf0956118c40687ed0e2234dc3bc8435119e013c1e3829681df0184003883310ae159c25f84ab08c6049c077883a824f001c419894302ce2cec50b40ef8956001c4198713024e161426583bc80c3001c41981150f2a208425580e700fe20fc21587ed0e22018441d894301de0a6c14e87af108e032448d83290292191c41586370ce6135406e8b0681df001c41981150f2a0aa406384c480c3208425580e700fe20fc21587af022a1e54003883309561c4c07789e5034209141de84c311be01843fe44cb896613bc49285a70b9221fc28e44c591561d6a255c1150f2a12ac2f08872895712ac41e857f0956182c41e4481861a1202255c0071066) (ReplayFast.packedGroup 6 0x193c0e886430cc616a233acc4f0c2d19b61948c668cd710941ea46698cd22d9c063875d05ea045c3e446698c32121c1f8898f0eb901e6319863706960cb413380788ccf1204333834b0431199e0d084110011104e20986148cc709ec13785408cc30f5c20784c68cbf0b143a1465b881e1732131c2630e6901f6450807c810f021c2854659895a142a31fc725115a1d8a318c2f305f21eda03ec72b058a1c8a03dc07b00fa1432043c0870a110dc626e83708c5314b42b682a70a622e240de431b86360d3a309c6310f3618fc30a86130c5118fe318879b0b0a18a430c82f5022e1f32318c8e505fa2f5c314c4bb1449184e08b86130f1a1f32309c58519a1181e15d87b48b8b115421c45b586da0d6c12e89ab174214e44b48389070e054c12989130b6a05822d8c5810ade16c22e0c42d0866106420d80c5085216c60e985da87df155466a42d9816a0fba123c3df119d06ce1ef8614803b0a6416c833f0682217c43580ad048e06cc2e0801d0c8511fe3e080ed022e1e3a09fc13f067d0cd60ce8074831f12ec472410789220f2a076c1070c0a0cd43eb86590e6a03b45a1877282230bac0c7410782221cd44128107104e01fc3eb82c905f218843b941078b6220941e48107039611fc18182f905fa1a6c3eb45b1822220941e481070b6618c417c87d700fe209c1e584910b621854230861282230444303447f8c320f2c30b847f0b61044641281110c521f5a2a5c6010a1d044641283c9020e16cc19c8275160a044441381cb0c620c0c17e89550ea90f261e487350c0e0cd43eb8275160a181c19a87d704ea076c2e287f7020e103c2a588270cb600cc50d85670afe194c412861507d612cc230863e8cb7103c22d848109962cc424388eb104a12cc2308b0e8c730aec3d4454b87921cd408385b3118e20942a58630879323640ed83c91686209416387d704ea18e429643c981ce041c16387d700fe209c1e48193034201d42d387a9069618d21e4c1070b8a1fdc2078467098e121c47580e7058e1f5c03f8827020e17143fb840f08ce00242408033097a131c23f882508c216c458785a10ba6096402583c884b309642d5465396ae084a2e2c7a90b7f0ae415d82bd0fae1dcc09b87348a970bf4179875514f61f0215bc4610c2909260f3835d0a61041e3d482b9020e1f0441185770e0a1f9c3eb82b705761dcc2e285bf0b1a308c41385e700fe0a144638b6f12c224540c283f90c4a0c343aa82490a96142a083c8230aee041c30382790ca61f5c32f8b03104d194e17c8b431049181e33087a8820f208c329865b0c0d041608281070bb5196e1628773050b15dc0ed8279042614bc2e28bd5002a0e1414246078ca6208c3eb82b70cb62c7c30388248cc30aec3b9465f8612211a32dc8890cb21cd2329c6530cb30af43d4465390461cd43df87d7066b0ae43d4411f823e013c19a464f860e2d72198c331097a18da325c0a9024919262f38994834b06540d280748c8f1c143f383be8b63161c2d8454b88e217f41d3811b00fe152c3608b27095d152e13a85e70e0a076c31589cd04260c342a5803f00fd18c641186170c322dcc2c286308c8b1204225463f96622c3a31dc5c90c65140e2a685028433120431b404d809a0862154c5dd19120a742f280a1055118e62b3895b0c2e0bf43aa460789d21862088c7d70222039c03f41118fae081403f863906120c2c18687c1118e076c13a8825041a084c01f803b0c0e141c1698af905e623fa008c111002118e650f87d68c6312cc587439b898e10345a74369881e01ac22d812709e20e6c26383d106d113c60d2819509e10d361a6800c8a2f049c5ed806b0a2d18be00087e316561e6c314c2f90c43298430b457b858a1d921b7c3630d3215120a4c669009104fe1a381490af616fc09f825506dd184e01d8b0e8c1312441de43218c8615020dec3210379004e1908012877f0c841df413f864204fa040c3210101181e190881284c30c84130410986420422300c32114d10dbe190836e80ef0c8403b45db864221622a1c3210a850ffe19083fe8bab0c845d245c18642223a0c5c321031516f619087d28a0b0c8428243b786420eda2ddc321170116de1908d3688bf0c8422f4449864211222d6c3211a2916a61908c468b4b0c8461645a3864230aa2cfc321170516761908bb48b330c845d4457d86422e422bcc3211691036e19080da8ad70c843354563864229aa2b0c3211135156e19086aa8aaf0c84324455586421a5a2a8c3210d59153e190864e8a970c8433345498642198a031c32100c5151e19086608a8b0c8435445418642192a29ac3210e0d149e190892c8a4b0c8443e452398121c8406087548a431034263451f854e0abc14c87c1018e1d2228ec4110739146e00087268a33120422e844a8737049c22d839a8a2f103c1eb84c5024e00ec6594515881a118c2654323882a0c8a289c12717b502562678095099514462408b30878700941e1450788c213d2190c2730bd20c82281c40f0bad13fe1408a3689fb0f7c45144fb8902113227cc0d107be10e227ac4b3077913ce1ef861889e301d4145811f0ba913be23381a3098d09262de8248849f17fc12744ed8056325a0c7c31d031d0f0e1eb83c289d30f7c64e446d8a0611b2273c50309f9002628f800889a3147400444cf8a360022265c5190011))) (q (q (ReplayFast.packedGroup 6 0x3ce22a82470896114426280d701e202a421c8463097e10ac58980f318a60ba409985d282c31dcc3bf8455118e091c3be40a1805e058439380a10a321eaa050c0a10f6a158c0c6804282c302840b282c30e6e0584225848105761d043928563031b079466d41658eea1c8c5fd877282c31cd422a8736814f09bc1a340a18ed61e84161872c811715bc2c08554800b00140458862813f17a401685410d02153c36485610ade14b40e981f5174214ec2ca84ea81170634137800502fe17a44af823706ba0d641a886b70116029c6888155029e14341bf853d0a72027c296856f0aaa1b2c0b2409f83a608c40fa84ed024a19fc04f80a10ab21552045c5e90376022c0b040a78bd200b411b8351031a09bc13d85410d0200140bf895f036e0d640538560836f17a4016818d04f609bc2a786c9000a05fc4af82370a7a2e8429d837f07fa143431284ea831b256c002404380861d920b0c37f0a71010e33d8726800b17a4002826f08f5001611b835906b60d442f4802d008614e429d837f07022354002867f0686143c0dd8161095a1b042ab80a78ade029a0b0c57f014f14b40e981f4800b17a411b80430a720e0446a837f0a7606341ae835906b60d440168161000a1a0c3408685014e17940dc8641053a02940db8551037605cc0c3854083770fbc28740a78376108c2aa80a1014e2d9c0dbc96f189a195a002c5e9005a08dc1a8835b06b20634021853906fe05841c088d50a7606dc2f281bb0cca00140fa41618d1205842aa85f50bf612b4287850902e6117c5f441bb88ee11cc28441b7837207d20b0c47908ea142203dc4d916f5010e11b835d06b20d442f4802d0d6e01ec0ed8b4b04ea0834508853703e2010c1c282870a1a05cc1a181610afa1a1c570822480f71adc2f4823706a20d64130818d06ba0d6c016807b075a0ff40b98187030a0d0c0b0857d0d0e13642fe862b06760c240db81e50cad06de1128239037606dc2f2853d08e60dfc28443fd846e1adc1a0808b8bd20ff41d6802d08421a0404581610c4a188c285850d08e60dfc2f2853d03721a32045c5e909b6022c285850d08ea11cc1bf85e5037214f2210c6cd0ac6166a1fecc3107fa0fbe238850c81170554045850c868705cc0c3854880f71adc2f4823706a20d64130835b005a0d0c2b786b70bd200b411b835106b60d6413083430b2a063429681d300f61a24256842102e60fbc2854421986200b42ca854f0a821b2434084eb0a12022e1bf868c80f717a4016867f0d861084275854900f609ec0c383fd1796022a210c5e902e61a341bf850d07df05541a043438aaa155c1a186cb0d8209ec2cd84ad0d461582130c57f118e2eec4b783ee831b08dc1a885e906da265c0c68b430afe14b413081d303631a04346418d8bd22e841b6853904a6265c11b835906b60d4401686b7031a2d2c0d8418d8aaa155c2a886cb0d82117c2cd84ad031a30a20d8c5e917420db429c8253132e08dc1ae835906b60d44016842104f6018c0d8852d0ade155c2a884d70d82117c32c40638bd20db429c8253005a1a342768683083e018c0a9c44702a60fca210c5e917420db429c8253132e08dc1ae835906b60d4401686b7068615bc29681d309da107c2ac80a5088d0d0e2aa85570aa21b2c360845f0b3612b41a18c310ba908de2f4802d0a6214ac0ed81e503ce074c119857f0ade160411b828902fe06142e085550c82108433c865706da265a33cc4890859195e32b896d0e4e1d1c33c82c90f1d19e63d98cc70f55195e3be87750e461d0c66387728b83061c0b985e9005a152423dc335067d0d4e39f87350e4a2014390433584aa195a144c52b0a6208cc1a342378afe159c3f888d106a214c40f28787039215fc3f8823714fa1d3433c87e6846f17a4618856f005a1adc0bf850f0a1608dc1a98351051214f4298825304660d0c0aa862502c108de2c0856f0bd200b4143837f0a62079c11b812b025e11ec04e85b0850f00b429e853904a628e42cd81610d96136c2aa41ab8b0215bc1ad8a7d0b81025e0d5804f011e025c14385ce83c7098430581970bc2078c153419183220cd2355ca1b0ec5043e355810f0fae1dcc076878f0d5a208c2ec88710f811ab613c88710f8223b46498a2107e1043e3eb810f058a1e3a087c1e5021d1aae44c82fb05fa1e1417a86a9822e1eda34eca850bb5139e241815f09cd05362fb814c803f0d8c00f801501ed15b62fc856c8d3702a410d46978bea17dc2a240d587ae035205fc2ef017d0ab615681a509a11a4626486148d1f115421a468d8a7214f412981f48d1702b4276829b15fd18365d0860d187519f61ef84f303660ac4369467787ae10e233ac31705c519a625b843482af035c0ab415b82b61212314c4ab09a1095e49982568893124425984d085332d0c422424f8f1e0f543cd418b85320c242ff85e7089218ac127818a85b309ec2de411d94be0b6408e886a89f7117427d460d84a613b216cc5ff06122b9a132c3df0c3906265de884105b2208c0f281170f9206243ae8a1504c906263d88b67031202e4161873c8adb183424d860b0ada18a4154859c8c8b115432243338342064c03a41898fde1c543bd824b143e257c0eb8b290312048419985ac85b31fbc38a86691082042616c81088cd31fbc38a866917da1d7406480b50cea0bd43e485a990be) (ReplayFast.packedGroup 6 0x143c1a1804704e2084a13bc2770e7a0cd615e87b0802312ec008427790461ec400082b90fbd00fe01f827680a72ce413681f3066a014a1c9c583032e1a5a1c7c79703121f7a0b2c1650fbe0afc3d8437f83121e5a14bc57f052d0c1e3cf82c30ed10c160d5873e84f31f8458681b284d303442e24193881e119c1ef80d10cc2132c5be81930a0107be076878e835f118c58941ad8a9e1ad20d5c0070e4d062e17c81af114504ee1ad81ab0a550236010872a809b09e45bc4007800e1cac026813b011a221a09dc9e105721c92096c577143102361778268809b001c15f872a800f04b4003873d17721c92003c3050e5204b40108741065218d42c68637000e0ce40c5808d0e5e14ec0f78cb502c60b4c1ba81ad0a9a04ec0e4804c860b04b408b8724825b0aec391812d14b21cf2096c53f0e4225fc048c37f0e4e03f43a080910e7a04b417c872b05e61ca41cc82190c6e135413e82fd0e4218141c78307060a0e7c2128393050a1c8a1cfc7270e6e1b6c39a8b07068e059c2d6867105762e5c5e8439986060e3a1c9c2bb06fd0e3e048873d06fe04b417c88470e5504b607e874101221cf430b86190a0e1574096872b04fa0e3c181833e871f03f43a086170c32276c283412d91761c9a07ec37f025a1cac451837f025a1cac17c80fd0a0d0dfe1bf872487131314267437f81222ee439e434b899e025403c409181221d04096872b0696228c39281e506fe0bbc1c3c85f0e510dfe30c834b81221d042838585025a1cac1a58617192609a613487288697141c2c280910e8204b4395828f0a061cbc283858507be1cd41f88721090e02443a0812d0e56185c17c872518122512048c37f0122141c49484bf1661024630a85870b0a0ef42488387099611241e5837f0e4e023431b872f06960f5c22d809100660e7a1c3c5870b0a0ef4248863a86ff0dfc30a85870b0a171c1de84910c650dfe1ef87350a0e144439b837f0e5e17ac30f86db0b6a00ea1bfc5070a2201ac2a680330a0e16842c2840f0ba609ac3918b3107d6076c329433b8a0e1852158c34704d60cea131c005012f07940ea408d84c61cfc0468097056200143954263811a1b6c396826306520dfa131c08d012e15fc131437f8e52263439084690e6a07042b6872484c725a4295852d0392214c3948c230c6e163426a829d06fe142424f826305b32ef4392408d812e0b64046873f06522cdc39442d98c6a08642c682d887032ef439f408d812e0ac4395808d03661cd41ad8380811b0ac439580970b0a161c1de8491096618cc2c685c909a2059c173808c87031854259846101420ef428887368563025c4418bf91176163415883bd09ee0b6617387368563161c3488c350e4221543928c090b0e324c435872884af0ef42308992837f0c7c31a858d1875025e0038729012e2cdc39f4097809e0df445d872b04ae0ddc0df872314c2025a12bc04f19920e5404bc1cb0606025c50f8722831717a451340218db61cb403f812d118e1cfc0c5872906120474392825705621c8426680d314aa0d0439b8167130a0082158c18b0e520c24431812c84af1cb436d818b0e52047439288c70e7e04b430f82fd05b21c820c5c8c70e7e04b403f861f11de1c84431830305b218641c98616825b095c096411d823a062a12bca2704ae1a4c39e425780fe06cc27985670b0a161c29583bd06ae26c412b82b10e490d761de852b06ae19a216cc2d90e810cee243839885b305fc36d872d068e34441a0830b06121ca417982d90e490ba66288a64853b17a429c4247881e091a143c2c30f0109862c883fb08020fe403d826113a218b431381f30bbe17ec2dd85390aaa00f45ad42618b220fec20084dd09c215aa12ec4b502e108ee20784ee80b313c42eb84d109560a2a007c2390476003c1e6805882e30974230817084bb2c4c1f8875284a70c244d28867090e171201ec4df007907d623383d703e9091e1998008846f0f7c21a848108960e3c2654087939a021c2a4402981be00a433981f10d3e2a8a112c5f106da2d1c12e41f58f1e000439241b98b0a33a20dbc74505f615c20c6c4c91325058604389cd1125054e56b80f3822e1d12053ca3112050286124853106da0e245d0836d0bd214e412981d3000a128c1b685e9005a14e42958387122616042bc815307fd018e046824912be2e841a3827b0142074c119880100c502862f481610266029c046895f014203cc002852d10da159c0d9890e82c30234124895f174207941538531068e0a6c1a8827b00c504ce053808d0bd2257c05080f304922e840028787068e09ec03181d30a5a21b42b381b30bd21fc43cc81e5054e0a7414d860c81e70db42f485390b1a0924079882708fe308c3d440f38fce2e8403f868b07921e3a050c02d084a0f542da408d811a164c1a3408d800a17a41be802d12be09241a3834104fa09ec05080f3105a20743ba87e9011a20c44638309105e1f0c47781330eae0efc3c8408d86060014046413385e613ca046c6370c6a12442d083bd011a161c0d9408d905e2ef404682bb0f2103ce181800504320c0c13d827d04d600141be81610266181c413879b177a045c079413386060924002837d0ac6231c18480f30f521f9c2df818d0f1d03ce017845501e61f2c1ef845102661712079c02f01e605960c487b105761e5a099c0a9150d)) (q (ReplayFast.packedGroup 6 0x6fe0df8001037906fe3b482f905ee0bac3be804711861d9a0dec72303630af43b241a5822e1d8a0cfc1cb00e5041e08380728333079414b4197942601cc0cb8199008e10941ea81e510e21edc17a8886833310941ea8306832f10941ea88c70fc103ae02382ed01d5054e0cc804682970afc3d94111898e310c00440f396a2011a067c0cf008d02862598388810323bc023407381021d04039877f05861ed2040c07301020e7c0508bb90f35027e215804680e702843cd8073177a2112039c073013e011a039c7b501421e6c079884303be0abc039899081e7028453c879a817f02a4069893f02ee011a04fc613013d02960cf80468143181c3bf81bd0e82020404fca59108501ce14c80810e82184c02382bd0f3629cc65783df00e61614649897f0fc501862bb81db04a22ce45a58af900c207e2039c8711205011e023875d0aee06c2023c073008e2ef43a280a516861d0a039c0a10e92027c3b0807305de231c3af40a180e60ce4050875f02a6011e3af80470eaa185c30c8585102d028604f88c70ec1027e3a686df013e04443a280f300e60c7405f80a08223098403940f38e9203cc42f85f905520fba079c073008e1d543af8111102e228c079411180e6161408b88550e8902863af8073177a04443a2409f8e8e01cc609809f09021d5c2f580470eaa01cc5fc84910ea6118c18f81a50cc21d3c0df81ca813f220c039c0730ec2231c3af819704e6081c2f480470eaa027c315890b0bfe13cc3a482f310e61d1204fc27300e61d841128597032e08440b3874b118e1d7c349875d008e13a43aa86610e9e1d3426a814b099e134422a83e707ea1d5c39080a106da138c0c083590716027a112c1970422059c3a580730ec2231c3af82730d261d7402384e90eaa19843a782070bd218b461d84d50eae11542674207832e01cc3b088c70ebe011c3aa82070e8a10344d842078e9601cc3b088c70ebe0c243a48747008e065c274895d0ace0aec1034211808e1d2c0398761118e1d7c0cb84e904e61b7c1a083090e92018c61f80970e8907b663180f6832f1b7c023874b04e601cc3b081970e4207b43a18263014a1d120f6c185000a076c50d827503da2dbc01f8581003e1a642b1419784e61d2c36f804704c60a0c3a240738e9601cc10888eb008e1d540d885670aee1d7413986df04c61d140cb88170b420e4c0c282b0842301cc02388eb0ebe13a40cb81b19362286c3a28743014b0aec3a34073890e01cc0cb8211090e09cc2f480470eaa1d3450d852d0a56005c0e98357078a029434784a906fa1d5c35f8d3103610846139874b008e1d34002852d0a56079c052c3c506c60dbc34c86bf12de12b2039c0730eba08443af80470eaa1d2c139846f090e029411280050e9e115c1a642258c8a115411b802e84231d2c023874d0dbe0472039c47508de121c03941978ace15fc30a875e814b11cc23a82730bd2179423883a7090e011c36f875707e6065c245875f088a029447d81e38a5a14ac0f381d317ed065e23a83a708de121c3a580470e9a1b7c039875d0aee14b408e81e7095e1afc3fa852a80e701cc462875e80e718542c28072827f0f142ad411d84fa04fa00ec11d0bfe0c2400e401b8002006a0b8c5810bb5011e1398747032e1d2c02384210e89011e0cb874b00021c843a386df0e9a02d40b880c9044a0df40f18001175e0734321863d0c821acc328804704220cbc1a18549068205544b1432f84e21cca108c281129208440f98342844b1d3c3a381970e9600043908a4103c70b0c3a141cd839a0a6c1534171832e1d2c21283d50ec21d1c000872107621d0c0b8874f005e13ec112875682e3065c3a581e3084a0f543b0833100021c8423386670eae00cc20b842302e201d402584110a3a1a9c2634171865e16ac31b849102e21d4c20484c68847059c1998949065e213c3ae43b1832e1d2c000872105861d1a0f1c1e30761108600082bd0e410ec63a281970e9600041c9c72105070af43a34197832e1d14130c2b90e8d065e0cb875f03c71d3436f8108832f065c130874503c60b2c15f872107fe277a0f1c2610e8a078c381837b0a5909860f18c930ace0b14103ca1b0e85078e0f187490cbe03ca0f1c7470e92078c15c885f0e89078e0ef82b90e89065e52c8743057e1d1a03dc5e90b222744130807b03e6170c4808283040e15a42ba859f043a1582040c081108a065c5a1877e832f02044228607177a1e6a0a6c4c709a213142354081829a209c317877f0102184c3b08177032e1f8a0a6c0810c261d840bc81770fc60f7c45184230f35036606c80ab01e10206040879b0c0e1dfc3da82b912be1f8a040c421010221143f9871d0761020621087f30e3a184c3b080b9029a02043f1414d829a1dfc0cbc2bf0f690536210814d108a184c1f68760829b053405687f30e3a2ca405e81e312de065c1c9859c884310845b488268847045c0f28bbd0f9a14b442282ef0ace0992210c1e5177a14b4422840d8ace06ca1d8c0ad07620fba1ffc339014626e408c43fd886a0d9c1d9840d0a2a2d9426343ef8b4a315434b43cd86520b7a1e5c00103550f2639f800110490eb639780010fed0e7e0b2877a8733106c059842e85bf1e7c28d87a8837b0af43da40858566227200dc49705be02144dd8611135a2ebc00d81bd0c0214a41b085550caa) (ReplayFast.packedGroup 6 0x300c22a80a70f061e24373801d0622008c020869b01ed019603e84b30032228c012807301fa13cc17788dd008e06cc2b3816702d205d43308c0308aa008e2f380a70f0e1b9c3c187890f2217fc00e830f0a8201942f2852d0046107c0de406585420a7c0118642803b17fc237821f0c5613544be810305b60b74150852b0446168a00cc10b003200743c0401980fa0094039810b0032019403f83d508fe1e3c38287e7077e011c17a8c6b002101960858785003b313c0b84019821606cc2b3818f004a01cc07d83e701fa01f40d9856707ae12cc08585e7003204cc18485ff13060cfc26a848502060b74117852c803301f400c80fb00ca0f9c085801d022101961f38c0d01ca12ac4be401d81f6009403983e701fa01f4259810b00320f5c1bb81b306060d0419f816702ee09d402388ef003a023c07780650b9218a408f401d8ece1b8c3b5801d0ec503961f380e4826704cc0bb804711de26c43c141339362044e099878882230a4c16940fb80fa12cc08580fb01ce04442798c03087204d4330411181f6042c012807300fa12cc0b885670226103c2658111008e06443eb86470f1d06462b3819082e301f42598614822301f424184ab004a01cc00c810b0226103c088819d02e211fc0c8c3d5031f26c43c2417185ea097a089c113026326c43c7411387aa25a43e840fb80fa04c425580910032042c01284b30226103c088819101f610e2089c11300e504c6048810b004a01cc03e84b30996103c089cc0302e1006603e84c500320244070845d089d00660858025022604c422a8018826301f425984c5090a133c09886188033116c039818f0326159c0fc83d500321f42089c0e700fa12cc26284850216009430a86190ace0bfc0898193099e02540d3419388aa26c40c7c24f0f09042e0c9807d0966186430a8567031e011c61f802500e607040bb834704ea042c01a41c18f3e14b40cbc2bb0459064e03e84b3004a02440cb83e704d2064c1fe419781220a94012807300fe22bc03e84b30c2a159c30c8a1b00690646039817180fe1e140cb87d680fb0e5419d803b00fa05c41ef83c282e307040128073032216cc07683d5161a071c19d40798a5a15bc03c817083ff079c2d841c183fe16140c881b30c2e009403981c10fae11fc3c7807f05ea2d9c073852283ff01f4207802500e606441de85070b0e186c0ff854d0366084417a804703821f5c3c78bfd00fd070603983d503821e12108c02500e611fc1ea87b70f0a21c43b4407d8322095c01280730b0a06cc03e81f98fae11fc076878f0e0a1f9c03f83bf008e13a461b407d804a01cc2c281b307aa1f4403e82cd0ed101f60128585040a07043c286150c2e121c56b8945017601f20e0c073032e079449880fc8323009403982570b0a07e40238bd705de084407e8191014e06cc0df885503de1e2405d88d112890646012807301fa07045eb82ef0bce07e40238585036621542a981910ec607bc3c386e70f0617fc03c81db02e3286c19381f7154205c20c8c02500e603f46048b29032107065eb82ef03f2011c2c281b310aa0de40e080a70ec607bc16687888423095c1608bd705de07e40238585036621543c087a9018e27d2051c781014630141534207817625620fcc3f105f631720e0c40f00d60f1a0dfc28f0a0506862b7852c80f302ec560406d83be0d92012c02500f2161c30481a100da0ab41918636834301e42c3802509e90646518876680f3009419d406d80f20adc03640938ed200043b940798b0e01b60368025077a1244259834a80db00940368491042e01b41f5861480db01b426186330b921852036c637004a18142d9807900d2070403684d1034206440fc87d704f206fc04941f9884a0f34012806d00ce16cc30a88611619070603c80250382000404881a10a0e13420e0c0250382330c10a847e838301e403480250b0e0ef4224819101260ca43d481bf89e60b844be409388fe13cc1eb867d05fd01e6012850700f21342036c4b308c229d2012c5a10c6616140d985a10a2212f40df89290ba609641ba8075012600941f5803b006601b4469839c837f161425f861482131cfc36d872d021105ae08d825c81a7034c02341478efa1c8c0a3816b0eca00d415c8769000209043b98879008d05ae15981c900e617cc2bf860f072e1dca0a3c77d028e1c8c19c800104820b443b981c1008d00d601a81478ed20ae43b24035836200d206cc49312de15fc475886d094e079c1b7852a806b00d43b382f30efa051c371876b0e4609040bb8955068e25bc249827b02d61dd406c857f10da14d40f381bd83a6190a0b5c30302d60864039416b8baa160c2d74035837e1dcc01a816b03f206f40d985670b0a161c1ae41bd837e1dcc0a3803502d607e41cf83df162206f20fcc035028e06fc3b983e70e4607e4588839e83f3051c01a81bf0ee60f9c391817707ae1db403183e70e4605dc1a08a7b0606067a0b5c2d50672051c08d8300806b07e4039814702d61db4002895b049600d40e5416b82fe1b8c1be895b04f609bc13e816b10c6153c18186b50c6e13544b141f987ca051a0decb8f0e45051e0de8775008e0bdc3b482fd0efa051c0df87730ed61d940e0807314ce0c2432484e30a8506f602382f70ed2051c17e877d037e1dcc06981f900e6094c0de41f9837e1dcc02381c10ec9)))) (q (q (ReplayFast.packedGroup 6 0x11a066c0cd008d016e02d8046821b043402340738c6601ca08ac63700e5043e31a8072821712f403940fd822a01ca074c32b00e5039627b807281c70c7403940dd863e01ca06dc5a700e503262d08072809f013c03940bd865201ca05ac2b10039021e18a8086816300b42b540138032004a056c51706d102661a8836e80ff119c1234015802a0522038c01d04ed01a614881a880cf0f54072405f81ca1f5a028c01d04ee1e5a025c6430cc50126248807280332d9c054833917720624024801917fa011c00080e5085607945de804b105e11540b6404b96ce02f45de83391772062402480190e321fc44398a0300960cfc1a0816f0cc5012e5b380bd177a0ce45dc81890092006438c87f110e6280c14d85e30bba0c0c0258347030203a42b18445112e01ca025c27b04de198c06d83e280932ee40c48bbd17fa011c000811700921fc42ec87b8809321cc14d8b67017a061456d80ad06820d1c13a827b03ca2ff4033863d043a055432880490a1a0e140284027818602c42ed4011825204bc02a81048017002c0f2802701ca002c0088bed019202d4153829b0f421bac32080670d62017c0b989431332143451f8404804f002c00d8011004d00ae54282ab0a62206c2a2402781ca00040038027009605cc28581e510162d9a013c02700560b0c10586e28097000402580070c3e2fb40238069157a29f4054848705861dac50f895f04ea21c40eb8baf0a4e059c3dc824d05ea28ec11c4069816a0324000800717da011c2d4806703a2075c07e8641067e19bc18180dd160e0b0c3ba876701c20bd40e14067854e0a6c50186410cba198c1a3833f030e0d0c1268ac8803703940058bed0036000439f87190fe203243d982c30efa21bc50f895f04ea075c5d78a0302e619742a0824d158e321a008c00b0036004408b80e507aa1ecc3e5807309aa267a008c00b022e1354072804b002218dc18183290dde1ee4064887306820cfc50181730cc50046005833901c6039408b8bed008e1e7417a81e5055e02a400883aa809719ac039400b81ca0004392800b0f020b0c007ca590ec5002e072800b0f06193c12780010e4a0ce402c800f091212540258187050e1b9c3c3876315722d2c2b0400f8f06193c00087250dce1e1c025817f030e1e04161876304ea076c50f8ab913aa2d2c10983190606158400781cb0832180c16b85e90bc9012e000872512be1e0416181a480170394000800b008e225426a807f00e62874431400b81ca000400d879905ea01fc039800b0656043a005c0e5000201fc0398c7500361e6407280010e4a01fc039810b00ce01a4005839105ea0ce417188b3045601c4532811f0b0e026402c804b0d6e1e2208fc01b0c361e6204cc0e500361e6417a80010e4a002c03482e300fe01cc459822b0722299408583390b0e0f4c04c829502230b0c33d410b80ea0cb4247406981ca000400d879900d2042c033810d11ae01fc196807280d3039400082f500d201fc039832d021f261c171410b80ea016c072800100361e6417a807f00e6071c532866d0f01006e072849707d226b448389c10f020394000872507d20b0c3b1857301ca125c53e86e7003503f65f1866281f70bc402340e58e0a09cc072826303dd039619c80fb00b20074072882481f729643b98bb90c721e3a077c5470d2a007c29540cb855e032c15340e5977a07ba071cbb900b10356022893f01ea026c28240b988ae01ac2898127028a135406b850d01ea0fd41d040a7890201ca050c0b90182043c023407d8282011a03cc1ad0809019625d804680b309dc1c7404182d6011a012c4b9008d008e1e487e0803b01f42598019045201e400e802500e6008c07e805900fa12cc00c88a300ca011c2f3846f014e010203cc05900ca011c0128073004603f403e84b30032228c00e84c5090a02841fa841502e2172c03c80e3089e1304072845306d60352072c2ef063501e600c81710ace01f4259801d004a01cc01180fd00b2019402388a3057e01e206ac0a70f5227e43c440a180fa12cc47d80a10032016403e84b3003a008c0a68167098a0194023802500e603f44518079011e228c06a815701e1028600c805900fa12cc00e8023029a065414584c5090a009403980fd1146019402385d709e2159c0178079057e14ca03cc0d500f21e3c594877280f32da4641405980fa12cc00c88a3003a0094039802301fa019402380d50bce02840df861b05de01640538a6f0f0e07bc3b1878303b617fc03c4059881e006403e84b300d60162050c5670142039415f801881cb006403e84b3114626c43c040d5817602e43c740a180fa12cc00c88a3003a159c0988065008e284c355406580fa12cc46d8018804701f4259801911b6011c03e84b30032228c012802308ba17bc11d80e7003a0ce4237807300ca07bc3c4804105de18fc30d81db0ace2542032c07d096600640f283a900bb217c481402380fa12cc30c807d09660064451801d034608ec05084cf0766131c20a84830046011c01285ef08de01cc177804103ca147a020c7870dce07bc3c187910f1217fc20b835b086203140598b350c9a0a8c4b4856f0aa1008e17d805d0279007600c807d0966007411d83e71805007603e84b30032228c012807301fa237403280d500fa12cc00c88a3004a01cc2f384f305de237402381b30ace) (q (ReplayFast.packedGroup 6 0xd1c3b181770f020b0c04640438086019c19c8bb9071e0214040806703ca10940bf8a150c2a132425b83bd01121bec131803a8113001408080b4810b010c042817f14be240a042c0670672079400c808d026a29cc1b282c300f706943b34043867200745dc838e8043003419c8021003a0e3c5dc8339003a0e3c0338425050a1a4c3b1884706061e0407c89a9052500a652983248043019c0068029004200640c28add00321b9c3c3837d0086061403d8487099212dc09a850f077a30044ad88630382154c04485810ba901ee22b843506ae0a22021c0190dce06143c884dd111a14344cc84870266250c0b94029801a00a40338043010205fc03d82c312be1d8a03dc0670f02010e2f38043010a1bac03d4085884a09140168263048901ee212805584c609ca021c08100861eac02187e90e120b0c2db8774808705fc2f3844109ba0d1c5bf8d2f1a22218c1b8830b0b7900a60068067084a0df4014805506121194431804280ab1e0c37781dd0ecd00a61618028808704d407940298052119407981fd10c500a60fe807a801b00a402a800d00ce034c0948135087a1a9430e400d801a00a4021807790c60cfc00e827d073d010e50f800d80aa00a40338303008600343d1876503fa0bcc17180bf00ed00360428303057a00840bb80f7015200344af876d00c603c406b81fa81ef0c0c07b82f3056a0bcc33a40f7810a0c2403384250ece257c0bf801d01f502fe06880bf00410356022891915bd0216184830d0616019c09480d301ee0af415a80210392040c3dd876709fe1f2400e8a37030a021413f846d08820352081c0d3026a1b4c4ae40f781a604a418181fd05c601de18b82b4808700a40338043025205aa021c2050606015401482a505761e8c0fe86eb0f42010c1798c1f02ee040c588834702ca09ec00e8c0100ee0724118864b056901de186830b0a92022c0d0852f06b2175202ac137057600a409b827302be019c2f3802d040a0df41528d1102fa0c0c18581fd183e1e8402182f3020606141a381831802067405480f7024a015403b419d856a09ec0e48549011614b20c1c0d3040105f619c8867059202320b5c0d303d600320afc01d02ca1a4c1394137805204dc033816b04ca159c1ef83d717e904de014816b026e00840c2815f16da22320b9c95b10c60dc4137830d00f1057e0b5813700ce057c010818512be1dd20afc45702be02a4010818516da26720b5c137004204a44458034826f04dc0b5812912fe00d20b5c13700ce0af43b2827512b605aa09bc06708ca13e207dc2850f9101ee4318134805324f409b87ff0b721df4033873f005201ec417888b01f5057e15a843b0392293a07dc0d3013e260203dc73f0ffe1df4014807b07ae1cfc4aa80d302e501ee3be873f06060c243d987cb04ea110403d888901f501ee1728c0d03b6262410640338066194a014c7f10e320614433830b061a00a426e850d133201ec582827f00f101ee186830b0bce01ec140840115060e0c4cb85d480531fc438c802900f609ca014c82f061a06143ff87f10e32179c42080b902be2ba40c1827f01360764014415f861a0c2c2f3854701621abc3128962826f16e43be893d026e1cfa03ec43d02fa01f200fc581003d052e00e814a815b02b4160819c815b02b400e873f0efa1ffc1668825013e06741f680eb85721e62056c01d0e7e00743be8041104a027c1f68b1c8083007424384250082119c22d80230e7e20bc20b89bf1639010600e842500820ed41dd84d3081e02b40d3815f038600cc0d681bf01d506b600e81ac82bf1094207801d0a9a057c01980eb035b1f84011806702a6029c004415f803a15343be840f035a1f84075c01d0efa1094075815f0f6506b60ed840f04ea194a0afc01d014a0ae42e980090f320a2c438815f0f9604c449740eb803a1df42b280c90f66019c3f082b90f3221c407587ca8083109420780ad003a121c0208a130f3206b42c6829d06d6071c0e1854d0efa1ecc0ed865304ea0ae43f041c788ce116c39f8207105d070e1e88c0e835b121c0d381ad003a01040568399081e1fc438c85b30b9a174c2a6826b0efa076c50d81e1169608342c081f103e6176c32085ed0d9602ec2cd873f053a119c1b58652835b010400e842500ce1f845098b1c815b007438c8487038620940d6804f0202019c3f0804102761ffc056882f12b20a3405d8799058e1cfa0d6c01d038620943f88719034e121c0c087ff035a0d6c21684330832106c0ff84288387007423184b111e907062968341068e074c0f3830b061a09ec1188541025604bc04e8642837b1df43b580d8835b1ffc4b488248353029c03941a787ba00742af858a833b00743d9419b81ba04520b1c40f00d60e8a0adc16302b5015e2c0849d00ae0d641e741958a5a159c6498903024e21720c9c4b7082624ca0c8c00504e504ce099861883131f7c00e87e0830f1154053844e830301ac32d41398de6077c157893103aa028409c417587ce05bc04f85210cc20d9a012c025087105ce04f843882e302f4087416f819e027c21b416d89ce04520b5c1350c3105a609986a882af16340a6c303021d052606d810e828b1634173804e8237046c17f41418236069a023c3f1008d04f60cd8046826b1334023413385ea011a098c2ed008d04a617e8046824f0bec023411f85ee) (ReplayFast.packedGroup 6 0xa63c2872b02d221c43db879f017a0b94014825b01c205b2014c04d0fbe013c0b840098006002407380290ed200640a3876280532d0c00487e1164e000a004c00900521df43918047006a034415a81c910d9011e014803d8efa2ef43b14029838a00245a1873f127a1cfc3f88719084a000c3cc85dd03be07540f4886f055e14c406585e3140602a41ab817f12b6218c1388bef076e121c01e8029086d010624f88ea8013017c00180090efa15fc1f4400980120714001800b16860af401140098eca2d0c3d94003800601041628009057e00740b28bb90f010106004801d0006010415c8047024e0bbc01b81170ec629643cb40478012000c021801d0092185a020c041008e0452024cb7302b9011e024800900060104023810f00a20be416740518c321184057404780060b1c0208009003a043c05182ef16c22dd4649404180120074001834909e6010404882cf00e2215445180ed16e615dc2438047017625642c4855d0352286c3ba404180060b1c07180a28013000c00482bf0f66002400182bf0012000c16281b4806f240c3c14009800600dc004819b0f65002601b877d00061ecc00487cb10e203aa004c037000600243be80a7105e296442080ad0f66012408581db02e20ae407480c9028a1e6403a8a1b0a622c4c3ff83ed00b6159c1ab83e0806f000c2bf8b430eca0ae44d887628013000c00480f900630b043d9400980122d0c391402f85821d92004c003177a0b041638780800700240178003003a059413e833f02ae0eba001c02f001208140188019000600ce4878798800700bc01880e70066002401b817700fe0144020805d006e00c40738033001200bc0bb8051008201fc212800306fa036415d87a0800715fc0bb834710a609ac137827b12aa2b6c30585270bbe05540a88003088a018c3fc407f8afe006407386e7111209f4137827b02ca01044aa8b3716aa182c3c885270bbe110a02ec2bb139100de0198425006d01464a18164806f15fc30585f711d625bc400813f184900c600480310e4e1b1401883808007041c027808f0076000a019c009006600740b2802f1772017c0008111012100ce017803100be000400481090e4a0aec28d40318012259c00482c9058606d2017c79f001200bc01881b30ace00da017c0090f3e00cc02f802f0fc200740b28577006f0aec0c7402f833200ba019c00900620074023813702c900c63f0879f00122ef4017c2bb0f09003e102830680130024017877d003a0e7c00784f3006a03ca007c009005e1df400e839f0aee1da4125800f0dc61dac02f8bb90ec600d430b8b730c321624243855d03521dd44ac89c3128604ec50b80b3018a04841af817b080608fc3598203048500be01784250c0a00243b4800f177a1d8c018839f03621c8c02081770eea06f41a08145029900c621286e30ed60472017c57f0012003c02f8093094a1c8c4db80f68013003c04a80091686222c07c400980122d0c018802f127a007419a403196860024007802f071e00743cc81df0f6603c44178031003a032406d814506661ffc0428660806305c402e402f884a0a12004c09500be00240078001013e03e2004c00900be02540078b4300a201c402c80310352117405380db009e1ecc226807f005d00c641780fd0ffe119c20781db04ea084c01b8033006103f620b82a30fe21c641ad8947028a270c05980c5024614c40e786430d66053419e827f0412101c1c64051875e16340a68a1e8063013c0b1803b03020f642c54009812a003c01880a708ba040c09e879900a206a408a826706660022018c09500be003c081812d027a1e643c8801d00a231c419f8303021e04542c684d5078208841fa836b1292059c233801d098e141c0e1803101f904f6350805e825b017c096813d00b200743508798827b105c350878906b62a544e18123129104b63c88a410ff1040e02f809f894a23aa04acb430fc2007452c87de8083029c0c384550a2a01041de84b102b6133c04a8140808303240d4400f8082003c3b487230032024c3b1803501a60ad40e4886d09e61df2007c041020609d45a180f90032000402f809f001e00743cc80d3044e19dc3ff400f820601045a180f90002017c007812d050a2102007c019001e0e3a096c12909e5040e5a187e1003a011c08081330fbd03e6048873e808303e4020877d003a011c1cf810101e72ee43b1404181f2054c079804102ea017a020c10308ce103c02084c6820700740ed8a3f0ffd03ce0ed8103008e0404096838f00be15dc079412d808e04040ed8153084a01642bb813d177204b41fa8951098e07d43c4413d808e04de080813397721e12081c1db01f2252c4204009814e00240d483f50b1a0f02080c1290c3103ee1ad8c2481f32d0c5de80f783621d8a079c3e7077205ba074c0e9029103c6070818681bf04f403a40dd819205c206bc31502c102fe0bc888c803f14b400f8530816b1cfc00c85b90f31022606f864306da07c4669820e80af0fdc02b4085896206ba030c0c907790136030804c80870374087402988b220ba010c7b3001a0afc3f0400d80ce109400680210e321fc43cc80190e7e1ecc272801903be16dc06581e903a900860068021008600a43c48191003900a602180850f060ce4014838e810b019c0408339071e010c3c48067084a0ce413e86b7050a))) (q (q (ReplayFast.packedGroup 6 0xb45a5800d000e009439f803f005628dc56f8045049209b40f8886f1472166410e890a805700b404b402590e207940128021832a1cd200fc001001a004600882c1001500460008a6d0ace003400887e0801309cc1cf8001001a002400e87e10efa0afc00540098012000400681e50bce005c00580070a5a159c00f80210ef9007e093861b026a0afc3b9400783ca109429685810ade00b41aa80070e7e0066060802a800f24c40034017800200343f0852d0ace00460b4861680130044004400b80161eca004c001001a0c1a001c73d1656208a000c2730002000c0048019002e007c0208b16803f076c00f886d1641007e08f83390b660ae408c40198012000442a85671436005e0008009001f0ae42bd40098012000400b800f0f3221b40ed8014801f2ee45de873f022e1f2c5fe884102620064145800f021a24ba00bc5e900120004001801f040a005c37387870e4a29643cb86ab0ace16042b781b702f22d343c080430b1a032429d81f1005e1e3c0c682e8805f126405d83990d39005e0008009067200940038016804b076c2f48b2b0045007e0008009003e00943b182bf0012000400f8781004b2ff40d5401f802a17a419c81e5003e24c4011c2af005a02840ea401f9772049c19c800702310066071813101d20d3c08a815901bd002600082c70002002400c81db003e21b43cc401f803211f40184019859600f2004c0010012006400dc2c10f01006600082c1002f000450d837b00d900563b182bf0f0100260008009005d0046160800f87fe21ca005c127023100261658001800200540058009006a2ff4395400b8002003a002cbed03a9000600a800312c20004001800b002a05fc0048165002e004400c8005011e013c00d85670b0215fc2b787190fe2256c135826f04f6174443183f50a1a06ec0aa8560803710fc2dc40198ffe09043974011802e0004001801502fe006400280110df60eb439783470682159c21282330c2a007c243869917dd00660048165002a08140cf830300ed004600283ad084a0062000c003002a2584001800b002a00240008017002215fc05a401180360df400880b48037109402c8022800305942a6837d02fe0b24000805f04e600641a3856704d6314430a85cf0992018200cc17f0bd214b41a3834103ce08c4137827b0032121c24e802d0a560d8c1ab8695087a151c054814f024900662f4817f068214b40e981e7046204ac097802d1002053c04e804a80031094000800705bd005e00582c90011002e00a800900062584005803b00361cfc00c87988017000c0058425002a05fc004820502ca005c01287250dce163c444811b04de09ec16a80770606067c00281130a4e050c213815501d201d4055899900d2159c0f140258032001c02a401780120594001800b084a005414382050bba01dc181819f005a098a00ac015002e1e140148008802f009400a8033002e017c04086a8802f2da43954015804a00cc0048205002a005c1cf8577007204d4069821a80730f2c02f40178252016a00ac003004a00cc00482050016109400b839f0aee2ee413e87250dce061450b83fb08020fe41a283af04aa03bc10e80150a55005e0058135084a020430a856700721c9437387870f06061455d8347068209bc13d86630606067c00b80630d32007c0e9852503da190a01cc01903ca0e1a012c025001f003c004402580120b240018033001208140058135019e00941cf8bb90d6e08f43c440258066000c0058135019e18542c38585087a0d9c0678465004a32c2019c009040a000c01c804700921cfc00c8032809315fc00d804906fa016421280118afe004202cc3e900bd012602480d3009223ac5d18c248093017c07d83ac803715fc00d842500920df4008c86d0c1618440f3801080ab1c9c00c878080930b6400c81850f12018c13940478012000c01c82c90077006c2128287177a1c6402a403980121f845de80358f0a00a615d879e8023126c24585f5013214aa004c003001200443b48029012600643b18035007201241cf40398f7e1da2014c0110ed200240018723007200a41cf803b008e1d8c01a804996ee185c5b98372808f05fc21286e304c632340cf403b826a0204080807a80531c8c5dc80290ec500e63b486e300be002c01a8029073e185c30c8b730ace16142438a9b00ca05fc4ad826f04f604ec295807706be2254287815500f100a601a857704fa256c06689d880230024001802914b22c9c0ed86f30f9e00e402f81390f0a011c0bc80490c62298430a848700de154c01d8a1b0a62160400881f7016e02ac0828bf7025608d411340498c2e2ddc58640398fbe1f3c37981db16561e1402380bb12ae00e424c85310fa21f641af86210c620684008804f0076012403980e5077900460bc81f7002101360ed80bb0a620d7c24c895702f22c2454281a10a9500a6001802912fe002402682a503b618140948a5900b2109409a80d306a618742b3852f06ae10dc23280ff00f90166094805900b704045b9861700a3019420e404d805209d4001895b03b600a40048003001604d452c837f14e6185439281b9019e064a024c04f00d6102a014c00900061cac014822d074a1e14024805f0f3e286c2b385770fbe185c30a811b01ba01ba024c0c7109500a6395800900060e94014404795ae1f7c08083130c2d) (ReplayFast.packedGroup 5 0xae40014005800e000c0028001001a1f7c15c87b0800b001c005800500060024008801701da006413981db02f200042f3802d18022d342988351002500663be88a3096e006445184c9153500662c28854802f0044002800902f20004006800b0f9e1bcc1168769169a00fc5a58c010f3e004c00b87d1044e015c06a826d16660c0c51c862c802f00040bc8c01169a017c1be80b90fb202fc24e80990a61004e5a58a1b0a6216042a2809915be25040f88bbe8023000c16280030002003401440098006002c00480130e6a062c39f40098006000400680088017002c002849914fa0134008400b800e0c140058013858e000a005c001084a019c3e780050016004c0268768802700140058205002302ec45883610025002e0018001084a019c004c3a50119001600380030002001400682b900150016000800d00061f840948119032e001402f813511fe14b2002c003000200343f08129000a046465f8003032e1bcc3e780010bce14b42b385810ade0c9c51f82bb0ed200fc00887b712ba121c19b8008802317fc0fb8aa900a62a8419040058006001408f80110e7e228c5b9805110a9004600182c7000b000400680030fc2023409482bd0231000e000800500061e5c00e88c70f31000e0038011000600145fe80f88023001c0028001001a0624008801705821ec200bc0ad034600743be823b0ffe290441283e7073500460a58164800b00044638005000200343c2879904e61e1c37380030bce0044392817918021e0400b87630d56076c0268b4b169a159c2c0808b0a62151404c866f008a250464980f5013600dc53f8088802f000400682bf0f09004e0bc84990176020a008c0050002003400d8784800b000c0208001001a000c0f28bed000a004400b801317fa217c01040138e321fc4009873e802f1f3c37980130119004600280030032005a002c00303ca00042f3839f0e2a1fbc002805710de29c40e685e1055e0684008401997da079442f82c1003100460618011004d00663d981950f51005e000800d000607942f387cf0de6001402b8a71054e0abc37f81a10bc20a6c06185450023190426c848d010d000e00380028013002418a80d7112613742cb80b0801317f430085db0a1207c41ed400380061e5c0008799001a06dc3c240038006001e4638000800700040068009000e062400880171082049c2798002802f03e4052820503ca00740568017104a19843ff8871044e1f2c13581310941005e49880f88023000400680110011001e13980010bce2d2c00681e514da14c4016858106a2007c00b800b000e2c8439e80190045001e0f280010a620d442f38a6d0b02)) (q (ReplayFast.packedGroup 1 0xe52c8002800b000c52c8005002a2ee40014005800200340998003800e00140018001001a0624004827709fa2102004c005003a000400681890f66) (ReplayFast.packedGroup 0 0x1118e000c002800f000a000400680290ed1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2221899 : (runProg 6 (evenMask 217) (s2221899,get4 s2221899 0) p2221899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2221899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4113,(R u1 Z5 1),(R u1 Z5 1)⟩,Z961,Z2031,(R u57 Z3123 57)⟩,⟨(R u7 Z340 7),Z1200,(R u101 Z2311 101),Z3501⟩,⟨Z594,(R Z1550 u86 86),Z2434,Z3919⟩,⟨Z775,Z1822,(R u50 (R u22 Z2772 22) 50),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1030 22),(R u57 Z2083 57),Z3225⟩,⟨(R u1 Z396 1),(R u57 Z1254 57),Z2346,Z3649⟩,⟨Z663,Z1588,(R Z2487 u128 128),Z3939⟩,⟨Z802,Z1869,Z2834,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,(R (R (R u22 Z1101 22) u30 30) u150 150),Z2170,Z3319⟩,⟨Z456,(R u92 Z1426 92),Z2368,Z3746⟩,⟨Z704,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u113 Z2632 113),Z3959⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1906 37),(R (R Z2883 u64 64) u184 184),Z4056⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1171 71),Z2260,Z3382⟩,⟨Z529,Z1476,Z2392,Z3898⟩,⟨(R u71 Z748 71),(R u50 Z1732 50),(R u101 Z2736 101),Z3979⟩,⟨(R u50 Z880 50),Z1957,(R u57 Z2925 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4118,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,Z2048,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z344 7),Z1215,Z2330,Z3560⟩,⟨(R Z621 u5 5),Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3923⟩,⟨Z779,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2802 u86 86) u114 114),Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1064,Z2126,(R (R Z3233 u64 64) u191 191)⟩,⟨Z440,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2351,Z3665⟩,⟨(R (R Z675 u30 30) u142 142),Z1592,(R u50 Z2560 50),Z3944⟩,⟨Z807,(R u37 Z1876 37),Z2843,(R Z4041 u27 27)⟩⟩,⟨⟨Z164,(R u7 Z1137 7),(R (R Z2195 u44 44) u171 171),Z3324⟩,⟨Z460,(R u92 Z1434 92),Z2372,Z3757⟩,⟨(R u7 Z713 7),(R u92 Z1633 92),Z2680,Z3964⟩,⟨Z864,(R u37 Z1912 37),Z2888,Z4061⟩⟩,⟨⟨(R u71 Z321 71),Z1177,(R Z2270 u124 124),Z3388⟩,⟨Z547,(R (R Z1499 u89 89) u125 125),Z2406,Z3904⟩,⟨Z759,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 Z2754 50),Z3984⟩,⟨(R u50 Z884 50),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3001 57) 60),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2055,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),Z1227,Z2336,Z3612⟩,⟨Z635,Z1569,Z2462,Z3929⟩,⟨Z788,Z1846,Z2811,Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u22 Z1088 22),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3257⟩,⟨Z446,(R u92 Z1326 92),Z2356,Z3690⟩,⟨Z681,Z1598,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3949⟩,⟨(R u1 Z814 1),(R u101 Z1889 101),Z2858,(R Z4046 u27 27)⟩⟩,⟨⟨Z247,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨Z482,(R (R u92 Z1445 92) u124 124),Z2377,Z3824⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),(R (R Z2697 u114 114) u124 124),Z3969⟩,⟨(R u22 Z869 22),(R u101 Z1933 101),Z2908,Z4067⟩⟩,⟨⟨(R u71 Z331 71),Z1187,(R u37 Z2278 37),Z3425⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1532,Z2412,Z3908⟩,⟨Z765,Z1788,(R u22 Z2762 22),Z3989⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),(R u57 Z3013 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4130,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1019,(R u57 Z2070 57),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z386,(R u57 Z1242 57),Z2342,Z3635⟩,⟨(R (R Z651 u69 69) u73 73),Z1581,(R Z2482 u128 128),Z3935⟩,⟨Z797,Z1854,Z2829,Z4032⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),(R (R Z2166 u105 105) u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨Z452,(R u92 Z1421 92),Z2362,Z3704⟩,⟨Z700,Z1606,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3953⟩,⟨(R u1 Z825 1),(R u101 Z1896 101),Z2869,Z4051⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1163 71),Z2253,Z3372⟩,⟨Z497,(R (R Z1469 u30 30) u157 157),Z2385,Z3868⟩,⟨(R u71 Z740 71),(R u50 Z1724 50),(R u37 Z2714 37),Z3973⟩,⟨(R u22 Z876 22),(R u101 Z1937 101),(R u57 Z2919 57),Z4071⟩⟩,⟨⟨(R u7 Z335 7),(R u22 Z1195 22),(R u37 Z2290 37),Z3445⟩,⟨(R u92 Z575 92),Z1539,Z2424,Z3913⟩,⟨Z771,(R Z1814 u97 97),Z2767,Z3994⟩,⟨(R Z943 u27 27),Z2025,(R u57 Z3112 57),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4114,(R u1 Z7 1),(R u1 Z7 1)⟩,Z966,Z2033,(R u57 Z3124 57)⟩,⟨(R u7 Z341 7),Z1201,(R u101 Z2317 101),Z3505⟩,⟨Z599,Z1553,Z2435,Z3920⟩,⟨Z776,Z1825,(R u22 Z2773 22),Z4018⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4136,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u22 Z1032 22),Z2086,Z3226⟩,⟨(R u1 Z398 1),(R Z1256 u27 27),Z2347,Z3651⟩,⟨Z665,Z1589,(R u121 (R u113 Z2525 113) 121),Z3940⟩,⟨Z803,Z1870,Z2837,(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z160,Z4164,Z160,Z160⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),(R (R Z2191 u44 44) u171 171),Z3321⟩,⟨Z457,(R u92 Z1428 92),Z2369,Z3752⟩,⟨Z705,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u113 Z2636 113),Z3960⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1172 71),Z2262,Z3384⟩,⟨(R Z540 u73 73),(R (R Z1495 u89 89) u125 125),Z2394,Z3899⟩,⟨(R u71 Z749 71),Z1734,(R u113 (R u101 Z2738 101) 113),Z3981⟩,⟨(R u22 Z881 22),Z1958,(R u57 Z2928 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z991 u28 28) u148 148),Z2049,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z360 u136 136),Z1217,Z2332,Z3608⟩,⟨(R Z625 u5 5),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3924⟩,⟨Z780,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2804 u86 86) u114 114),Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4142,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1067,Z2135,(R (R Z3234 u64 64) u191 191)⟩,⟨Z441,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2353,Z3666⟩,⟨(R (R Z676 u30 30) u142 142),Z1594,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3945⟩,⟨Z809,(R u37 Z1882 37),Z2847,(R Z4042 u27 27)⟩⟩,⟨⟨Z185,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨Z462,(R u92 Z1437 92),Z2373,Z3820⟩,⟨(R u7 Z714 7),(R u92 Z1638 92),Z2683,Z3965⟩,⟨(R u22 Z865 22),(R u37 Z1913 37),Z2901,Z4063⟩⟩,⟨⟨(R u71 Z327 71),Z1182,(R Z2273 u124 124),Z3390⟩,⟨Z548,Z1527,Z2408,(R Z3905 u27 27)⟩,⟨Z761,Z1765,Z2755,Z3985⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3002 57) 60),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2056,Z3204⟩,⟨(R u71 Z366 71),Z1228,Z2339,Z3613⟩,⟨Z641,(R Z1574 u27 27),Z2463,Z3930⟩,⟨Z791,Z1848,Z2815,Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4148,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u22 Z1089 22),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z447,(R u92 Z1328 92),Z2358,Z3691⟩,⟨Z685,Z1600,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3950⟩,⟨(R u1 Z817 1),(R u101 Z1891 101),Z2859,(R Z4048 u27 27)⟩⟩,⟨⟨(R u22 Z261 22),(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3352⟩,⟨Z485,(R (R u92 Z1446 92) u124 124),Z2380,Z3825⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),Z2700,Z3970⟩,⟨(R u50 (R u22 Z871 22) 50),(R u101 Z1934 101),(R Z2909 u128 128),Z4068⟩⟩,⟨⟨(R u71 Z332 71),Z1191,(R u37 Z2281 37),Z3427⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1533,Z2414,Z3909⟩,⟨Z768,Z1791,(R u50 Z2764 50),Z3990⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4131,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1023,(R u57 Z2074 57),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u1 Z389 1),(R u57 Z1244 57),Z2343,Z3644⟩,⟨Z652,Z1582,(R Z2484 u128 128),Z3936⟩,⟨Z798,Z1865,Z2830,Z4033⟩⟩,⟨⟨⟨Z156,Z4158,Z156,Z156⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),(R (R Z2167 u105 105) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z453,(R u92 Z1422 92),Z2365,Z3742⟩,⟨Z701,Z1614,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3955⟩,⟨(R u1 Z828 1),(R u101 Z1901 101),Z2875,Z4053⟩⟩,⟨⟨Z288,(R u71 Z1165 71),Z2254,Z3373⟩,⟨Z500,(R (R Z1470 u30 30) u157 157),Z2386,Z3895⟩,⟨(R u71 Z742 71),(R u50 Z1726 50),(R (R Z2722 u49 49) u181 181),Z3975⟩,⟨(R u50 (R u22 Z877 22) 50),(R u101 Z1938 101),(R u57 Z2921 57),Z4072⟩⟩,⟨⟨(R u7 Z336 7),(R u22 Z1196 22),(R u37 Z2291 37),Z3469⟩,⟨(R u92 Z584 92),Z1542,Z2427,Z3915⟩,⟨Z772,(R Z1817 u97 97),(R u22 Z2768 22),Z3995⟩,⟨Z952,Z2028,(R u57 Z3116 57),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4115,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,Z2034,Z3158⟩,⟨(R u7 Z342 7),Z1202,(R (R Z2325 u105 105) u125 125),Z3506⟩,⟨Z605,Z1555,Z2439,Z3921⟩,⟨Z777,Z1831,Z2781,Z4019⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R Z1049 u5 5),Z2117,Z3231⟩,⟨(R u1 Z401 1),Z1288,Z2348,Z3661⟩,⟨(R (R Z673 u30 30) u142 142),Z1590,(R u121 (R u113 Z2529 113) 121),Z3942⟩,⟨Z804,(R u37 Z1874 37),Z2839,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z161,Z4167,Z161,Z161⟩,Z1129,(R (R Z2193 u44 44) u171 171),Z3322⟩,⟨Z458,(R u92 Z1431 92),Z2370,Z3754⟩,⟨(R u7 Z707 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z3962⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1910 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1174 71),Z2264,Z3385⟩,⟨(R Z541 u73 73),(R (R Z1496 u89 89) u125 125),Z2401,Z3900⟩,⟨(R u71 Z751 71),Z1749,(R u101 Z2742 101),(R Z3982 u27 27)⟩,⟨(R u50 (R u22 Z882 22) 50),(R u37 (R u7 Z1962 7) 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4122,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2051,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z361 71),Z1225,Z2333,Z3609⟩,⟨Z628,Z1563,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3925⟩,⟨Z785,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2806,Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4143,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1072 u69 69) u86 86),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z443,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2354,Z3670⟩,⟨(R (R Z677 u30 30) u142 142),Z1595,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3946⟩,⟨Z810,(R u37 Z1885 37),Z2855,(R Z4043 u27 27)⟩⟩,⟨⟨Z186,(R u7 Z1143 7),(R Z2218 u105 105),Z3327⟩,⟨Z478,(R (R u92 Z1442 92) u124 124),Z2374,Z3821⟩,⟨(R u7 Z716 7),Z1646,Z2692,Z3966⟩,⟨Z866,(R u37 Z1915 37),(R Z2906 u128 128),Z4064⟩⟩,⟨⟨(R u71 Z328 71),(R u22 Z1183 22),(R Z2274 u124 124),Z3412⟩,⟨Z551,Z1529,Z2409,(R Z3906 u27 27)⟩,⟨Z762,Z1773,(R u50 Z2758 50),Z3987⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),(R u101 (R u71 Z1988 71) 101),(R u57 Z3010 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1001 92),Z2057,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z369 71),(R Z1230 u86 86),Z2340,Z3632⟩,⟨(R (R Z646 u69 69) u73 73),(R Z1579 u27 27),Z2472,Z3931⟩,⟨Z794,Z1851,Z2817,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4149,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u22 Z1092 22),(R (R Z2164 u105 105) u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z450,(R (R Z1339 u89 89) u122 122),Z2359,Z3696⟩,⟨Z690,Z1603,Z2594,Z3951⟩,⟨(R u1 Z819 1),(R u101 Z1892 101),Z2862,(R Z4049 u27 27)⟩⟩,⟨⟨(R u22 Z264 22),(R u7 Z1149 7),Z2250,Z3353⟩,⟨(R (R Z487 u66 66) u73 73),Z1447,Z2382,Z3854⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3971⟩,⟨(R u50 Z873 50),(R u101 Z1935 101),(R Z2910 u128 128),Z4069⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u22 Z1193 22),(R u37 Z2284 37),Z3430⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1536,Z2418,Z3910⟩,⟨Z769,Z1799,(R u50 Z2765 50),Z3991⟩,⟨(R Z938 u27 27),Z2011,(R u57 Z3110 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z1025 22),(R u57 Z2076 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z392 1),(R u57 Z1245 57),Z2344,Z3645⟩,⟨Z653,Z1583,(R Z2485 u128 128),Z3937⟩,⟨Z799,Z1866,Z2832,(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z157,Z4160,Z157,Z157⟩,(R (R u22 Z1099 22) u150 150),(R (R Z2168 u105 105) u122 122),Z3317⟩,⟨Z454,(R u92 Z1423 92),Z2366,Z3743⟩,⟨Z702,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2618 u49 49) u52 52) u179 179),Z3956⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4054⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u71 Z1167 71),Z2256,Z3375⟩,⟨(R Z514 u27 27),(R (R Z1471 u30 30) u157 157),Z2388,Z3896⟩,⟨(R u71 Z745 71),(R u50 Z1728 50),(R u101 Z2729 101),Z3976⟩,⟨Z878,(R u101 Z1939 101),(R u57 Z2922 57),Z4074⟩⟩,⟨⟨(R u7 Z338 7),(R u22 Z1197 22),(R Z2299 u173 173),Z3471⟩,⟨(R u92 Z588 92),Z1545,Z2430,Z3916⟩,⟨Z773,Z1818,(R u50 Z2770 50),Z3997⟩,⟨Z954,Z2029,(R u57 Z3117 57),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,Z976,Z2035,Z3166⟩,⟨(R u7 Z343 7),Z1213,Z2329,Z3519⟩,⟨Z609,Z1556,Z2450,Z3922⟩,⟨Z778,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2793,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1060,Z2124,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z402 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2349,Z3663⟩,⟨(R Z674 u142 142),Z1591,(R u121 (R u113 Z2532 113) 121),(R Z3943 u27 27)⟩,⟨Z805,(R u37 Z1875 37),Z2841,(R Z4040 u27 27)⟩⟩,⟨⟨Z163,(R u7 Z1132 7),(R (R Z2194 u44 44) u171 171),Z3323⟩,⟨Z459,(R u92 Z1432 92),Z2371,Z3756⟩,⟨(R u7 Z710 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2679,(R Z3963 u27 27)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1911 37),Z2886,Z4060⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1175 71),Z2267,Z3386⟩,⟨Z546,(R (R Z1498 u89 89) u125 125),Z2404,Z3903⟩,⟨Z758,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2753,Z3983⟩,⟨(R u50 (R u22 Z883 22) 50),(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3000 57) 60),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4123,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2054,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z362 71),Z1226,Z2335,Z3610⟩,⟨Z629,Z1568,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3926⟩,⟨Z787,Z1845,Z2808,Z4025⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4145,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u22 Z1077 22),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z444,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2355,Z3689⟩,⟨(R (R Z678 u30 30) u142 142),Z1597,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3948⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),Z2856,(R Z4045 u27 27)⟩⟩,⟨⟨Z187,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨Z479,(R (R u92 Z1444 92) u124 124),Z2375,Z3823⟩,⟨(R u7 Z719 7),(R Z1656 u128 128),(R (R Z2695 u114 114) u124 124),Z3968⟩,⟨(R u50 Z868 50),(R Z1931 u166 166),(R Z2907 u128 128),Z4065⟩⟩,⟨⟨(R u71 Z330 71),(R u22 Z1184 22),Z2276,Z3424⟩,⟨Z557,Z1530,Z2411,Z3907⟩,⟨Z764,Z1787,(R u50 (R u22 Z2760 22) 50),Z3988⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),(R u57 Z3011 57),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4129,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 Z1005 92),(R u57 Z2067 57),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z370 71),(R Z1234 u86 86),Z2341,Z3633⟩,⟨(R (R Z647 u69 69) u73 73),Z1580,Z2479,Z3932⟩,⟨Z795,Z1852,Z2824,Z4030⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,(R u22 Z1095 22),(R Z2165 u105 105),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z451,(R (R Z1393 u89 89) u123 123),Z2361,Z3699⟩,⟨Z699,Z1605,Z2613,Z3952⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),Z2863,Z4050⟩⟩,⟨⟨(R u22 Z267 22),(R Z1151 u151 151),Z2251,Z3359⟩,⟨Z493,Z1458,Z2383,Z3866⟩,⟨(R u71 Z739 71),Z1712,(R u37 Z2710 37),Z3972⟩,⟨(R u22 Z875 22),(R u101 Z1936 101),(R Z2911 u128 128),Z4070⟩⟩,⟨⟨Z334,(R u22 Z1194 22),(R u37 Z2287 37),Z3443⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1538,Z2420,Z3911⟩,⟨Z770,(R Z1813 u97 97),(R u50 (R u22 Z2766 22) 50),Z3992⟩,⟨(R Z942 u27 27),Z2022,(R u57 Z3111 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1028 22),(R u57 Z2080 57),Z3211⟩,⟨(R u1 Z395 1),(R u57 Z1253 57),Z2345,Z3647⟩,⟨Z656,Z1586,(R Z2486 u128 128),Z3938⟩,⟨Z800,Z1867,Z2833,(R Z4035 u27 27)⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),(R Z2169 u122 122),Z3318⟩,⟨Z455,(R u92 Z1425 92),Z2367,Z3745⟩,⟨Z703,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2619 u52 52) u179 179),Z3958⟩,⟨(R u65 Z843 65),Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4055⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1169 71),Z2258,Z3380⟩,⟨(R Z519 u27 27),(R Z1473 u157 157),Z2389,Z3897⟩,⟨(R u71 Z746 71),(R u50 Z1729 50),(R u113 (R u101 Z2732 101) 113),Z3978⟩,⟨(R u50 Z879 50),(R u101 Z1941 101),(R u57 Z2924 57),Z4075⟩⟩,⟨⟨(R u7 Z339 7),Z1199,(R u101 Z2304 101),Z3500⟩,⟨(R u92 Z591 92),(R Z1547 u86 86),Z2432,Z3918⟩,⟨Z774,Z1819,(R u50 (R u22 Z2771 22) 50),Z3998⟩,⟨Z958,Z2030,(R u57 Z3118 57),Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2221899 ok2221899)
