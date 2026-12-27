import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552693194836) (lf 57349) (lf 57349)) (lf 35737416622125) (lf 14832853203) (lf 3195139)) (node (lf 5435957257) (lf 68723839311931) (lf 141302345441489) (lf 3277139)) (node (lf 2214846491) (lf 1859779) (lf 139104396091597) (lf 13892780056)) (node (lf 15369281699) (lf 1712335) (lf 8389615707) (lf 15435874362))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 16174817457) (lf 123709890978005) (lf 3260687)) (node (lf 10403111059) (lf 69823350956087) (lf 59380406698020) (lf 3342703)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 140203773485231) (lf 14228357204)) (node (lf 127005875298467) (lf 1728595) (lf 68726792364093) (lf 139650862661696))) (node (node (lf 40133852209157) (lf 491570) (lf 1826911) (lf 3227943)) (node (lf 84023517438318590189256710) (lf 140200686117023) (lf 1892553) (lf 548871)) (node (lf 106113677910169) (lf 14564335817) (lf 811059) (lf 117659287601196)) (node (lf 129204361732267) (lf 9003002018649834406084) (lf 69827243663423) (lf 16912449603))) (node (node (lf 139271) (lf 9076653869361651925142) (lf 140202699612375) (lf 3350935)) (node (lf 12416393367) (lf 141300197695665) (lf 59930565189677) (lf 15435874311)) (node (lf 3615787041520735256611) (lf 6241755205) (lf 1859763) (lf 123157516910646)) (node (lf 4228259887) (lf 123709622509769) (lf 9445881518900173848766) (lf 14362001487)))) (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 106114751783085) (lf 9224371956933029675162) (lf 3285391)) (node (lf 9731940489) (lf 4362575917) (lf 9445746397716005126304) (lf 3277149)) (node (lf 2080595991) (lf 55531042054213) (lf 139104127590573) (lf 126454038577176)) (node (lf 15369281669) (lf 1712209) (lf 8523833403) (lf 12885450816))) (node (node (node (lf 1351813) (lf 16913399932) (lf 1351813) (lf 1351813)) (lf 450611) (lf 121510733455517) (lf 3227927)) (node (lf 10537345157) (lf 69823216705591) (lf 15369789637) (lf 10200743943)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 16175194321) (lf 15436316774)) (node (lf 11879637129) (lf 6107619411) (lf 563017030879117372) (lf 14227767363))) (node (node (lf 9731907717) (lf 1499191) (lf 69825498701855) (lf 3195179)) (node (lf 118208171548823) (lf 1144019871287591070) (lf 1974473) (lf 13422362631)) (node (lf 106113677893785) (lf 1695949) (lf 2056437) (lf 16107536428)) (node (lf 59926672416811) (lf 51682885648406) (lf 69827176546366) (lf 13422420040))) (node (node (lf 385055) (lf 12953526455) (lf 9371950412022486253726) (lf 3342661)) (node (lf 14563877001) (lf 1153027620231119008) (lf 59930162339885) (lf 16912449543)) (node (lf 11476983971) (lf 14832771277) (lf 16980549845) (lf 138550679928886)) (node (lf 7449468971) (lf 123709622493337) (lf 141304359002305) (lf 15435874383)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 132504104607919) (lf 68725718605909) (lf 3178761)) (node (lf 1204243) (lf 11658900736126696767532) (lf 7181475939) (lf 3318163)) (node (lf 6375858207) (lf 55531042021381) (lf 1957999) (lf 11544002604)) (node (lf 30239724199971) (lf 132506252353741) (lf 16980599019) (lf 13893107776))) (node (node (lf 188423) (lf 3959873587) (lf 123709890928797) (lf 3244315)) (node (lf 116558434287748) (lf 69823216672799) (lf 61029808136231) (lf 11543085063)) (node (lf 53328528744465) (lf 44535120453701) (lf 141303419347153) (lf 100067101294636)) (node (lf 12416491657) (lf 14430150867) (lf 9445872513900345131228) (lf 15033172035))) (node (node (lf 13490135177) (lf 30239925518358) (lf 105785658228184424664121374) (lf 3244337)) (node (lf 6715326495144419672198) (lf 35738289143856) (lf 7315742819) (lf 14227767303)) (node (lf 123708011454621) (lf 1925327) (lf 2056439) (lf 105565330604086)) (node (lf 792728653582860428) (lf 8191327264458147414166) (lf 140204578693311) (lf 123158724870216))) (node (node (lf 1302673) (lf 105565532897432) (lf 53332622934048) (lf 3162443)) (node (lf 1270064574955216914) (lf 1597507) (lf 132507057873125) (lf 94568200896536)) (node (lf 55528357404707) (lf 15906611405) (lf 17114783959) (lf 1597498)) (node (lf 11879702695) (lf 977398781112287384) (lf 141304224686305) (lf 16912449615)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (lf 106114751766673) (lf 68725718556749) (lf 3244301)) (node (lf 369322658980085779) (lf 35738356244511) (lf 59930162520101) (lf 3211631)) (node (lf 14966595743) (lf 125908377182341) (lf 13503584176538449985582) (lf 1278019)) (node (lf 10847144907794593103878) (lf 132505178546321) (lf 1144052860663447770) (lf 125357211287616))) (node (node (lf 1237127) (lf 12282388627) (lf 139103053717709) (lf 3277089)) (node (lf 47832447000599) (lf 106115691372719) (lf 9076870067985174806694) (lf 475143)) (node (lf 10625756950164884619280) (lf 40136872591368) (lf 1007715) (lf 13087637548)) (node (lf 828759099600830600) (lf 50583239802948) (lf 1139548161054703836) (lf 15435874371))) (node (node (lf 95118293049477) (lf 105015642742935) (lf 123710025195679) (lf 3326269)) (node (lf 1677901832) (lf 106115691389105) (lf 16846282987) (lf 15033171975)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 2056419) (lf 12214460470)) (node (lf 1062946280693858444) (lf 9076798001593970114710) (lf 9445881521099734106334) (lf 138551887888456))) (node (node (lf 927837191354318982) (lf 4501284810151336230954) (lf 123710025212113) (lf 3293515)) (node (lf 119857371898002) (lf 811075) (lf 139104127639725) (lf 10201096216)) (node (lf 55528357404677) (lf 663631) (lf 16577650871) (lf 14227767354)) (node (lf 12819226795) (lf 6241869907) (lf 1157564759124345056) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 139652204838996) (lf 286725) (lf 286725)) (lf 35737416605713) (lf 14967070931) (lf 3227907)) (node (lf 3288604689) (lf 4094124077) (lf 123709622460577) (lf 3342675)) (node (lf 2214846487) (lf 1613893) (lf 139104396091565) (lf 116558433779736)) (node (lf 125905692565667) (lf 1695943) (lf 8389615675) (lf 1966138))) (node (node (node (lf 1122437) (lf 16108011622) (lf 1122437) (lf 1122437)) (lf 16174686353) (lf 139103322218715) (lf 3293455)) (node (lf 10537345171) (lf 69823350956079) (lf 55531914428452) (lf 3252619)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 8855513644349823500462) (lf 14362574934)) (node (lf 127005875364007) (lf 5839167571) (lf 68727664902236) (lf 13422362691))) (node (node (lf 40133852274697) (lf 409636) (lf 69825498701915) (lf 3260711)) (node (lf 84023517546408279781031942) (lf 140200551833775) (lf 16175112393) (lf 1597447)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 679987) (lf 123156845821996)) (node (lf 129204227498147) (lf 1761367) (lf 69827243532351) (lf 16913031292))) (node (node (lf 253969) (lf 9076626847213796245654) (lf 140202699579551) (lf 3178821)) (node (lf 88520954929289) (lf 141300197695649) (lf 68726792478765) (lf 15436144742)) (node (lf 11476967587) (lf 7315497029) (lf 1728691) (lf 125356540198966)) (node (lf 7449485359) (lf 123709622509721) (lf 9408965512754617893054) (lf 15033172047)))) (node (node (node (node (lf 1204357) (lf 16107880534) (lf 1204357) (lf 1204357)) (lf 132503030849709) (lf 1810525) (lf 3293443)) (node (lf 11879587985) (lf 8389140541) (lf 9445746397715736690848) (lf 3211615)) (node (lf 6375596059) (lf 46734143692805) (lf 139104127393965) (lf 16107372568)) (node (lf 125905692565637) (lf 53331750395921) (lf 8255266875) (lf 13087801408))) (node (node (node (lf 1613957) (lf 17047617662) (lf 1613957) (lf 1613957)) (lf 483379) (lf 139103053766813) (lf 3277079)) (node (lf 14295474329) (lf 69823216705583) (lf 9003074083391570215076) (lf 10201653272)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 132507191877809) (lf 1966236)) (node (lf 1450151) (lf 5839151123) (lf 68726725247036) (lf 14228676692))) (node (node (lf 10268778629) (lf 34638307680279) (lf 69825364451415) (lf 3260715)) (node (lf 118209782161559) (lf 1144019320927797406) (lf 131956832239816) (lf 13422878792)) (node (lf 123705863938201) (lf 1679555) (lf 2007267) (lf 138550008840236)) (node (lf 59926672416805) (lf 47834259308566) (lf 69827176415294) (lf 13893173320))) (node (node (lf 647215) (lf 106115288719513) (lf 1843297) (lf 3211591)) (node (lf 14564139161) (lf 1153027620231053472) (lf 68726792233005) (lf 16912539772)) (node (lf 15235113123) (lf 15906513101) (lf 16443547861) (lf 139650191573046)) (node (lf 4228243495) (lf 119311307448473) (lf 141304358904033) (lf 15436734566)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 12953460909) (lf 53332555767885) (lf 3211529)) (node (lf 1812127763) (lf 1564735) (lf 6778806307) (lf 3342687)) (node (lf 3468267126628559306774) (lf 97926090784102505085681668) (lf 69826438324327) (lf 12215091254)) (node (lf 56628540137507) (lf 132505178579089) (lf 16980599003) (lf 116561118134336))) (node (node (lf 319495) (lf 3691405331) (lf 139103322218701) (lf 3277083)) (node (lf 1237015) (lf 96111964126363120197550110) (lf 60480052543558) (lf 11543830572)) (node (lf 53330676293657) (lf 40136939708425) (lf 132507057660081) (lf 11543199788)) (node (lf 1515685) (lf 14698602707) (lf 1153060609606975724) (lf 15033983072))) (node (node (lf 7379382255801213173892) (lf 34088551759894) (lf 105785658223678075989245982) (lf 3260721)) (node (lf 7895918115861830975622) (lf 35738289143840) (lf 7449960547) (lf 14228185172)) (node (lf 106113677861009) (lf 1794243) (lf 2023651) (lf 12214362166)) (node (lf 1062946280693907620) (lf 9076798002144061571222) (lf 140204310388927) (lf 125357748158536))) (node (node (lf 1433745) (lf 34638710399019) (lf 53332622835744) (lf 3195211)) (node (lf 1270064576834289691) (lf 565315) (lf 139104396091627) (lf 100065759117336)) (node (lf 6778298403) (lf 14832738445) (lf 17114783927) (lf 13422362682)) (node (lf 12819243183) (lf 1008925627905540248) (lf 141304224686273) (lf 16913129596)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607917) (lf 12839366271999406669900) (lf 3162383)) (node (lf 1237139) (lf 69823350956091) (lf 55531981545509) (lf 3244399)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 140203907735787) (lf 1597596)) (node (lf 12282290339) (lf 132506252353681) (lf 2072701) (lf 126456722931776))) (node (node (lf 1368199) (lf 100067571941522) (lf 121510330736797) (lf 3178789)) (node (lf 47832446984211) (lf 106115691372703) (lf 16175128805) (lf 1105978)) (node (lf 88521357631641) (lf 43985364631560) (lf 1007699) (lf 109962706092076)) (node (lf 1400875) (lf 6174711890) (lf 1153060609204256988) (lf 15436636262))) (node (node (lf 112711552966797) (lf 135802505322663) (lf 140202833862871) (lf 3211583)) (node (lf 17593863946248) (lf 106115691389089) (lf 9224444023324234498218) (lf 15033491552)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 2056403) (lf 13893025846)) (node (lf 1433647) (lf 123709622509781) (lf 9445881521099734106302) (lf 139651399532616))) (node (node (lf 1187857) (lf 4501284810151336230938) (lf 123710025179345) (lf 3342667)) (node (lf 121506840682637) (lf 1614019) (lf 139104396091621) (lf 13087473688)) (node (lf 6778298373) (lf 647239) (lf 2056315) (lf 14362001466)) (node (lf 12819226791) (lf 6241869851) (lf 1157564758318907584) (lf 125358553464916))))) (node (node (node (node (node (lf 286739) (lf 123159664394326) (lf 286739) (lf 286739)) (lf 1369121227842879504) (lf 16846151899) (lf 3252619)) (node (lf 5436088337) (lf 8389107771) (lf 9445746397716005191888) (lf 3178845)) (node (lf 4228128799) (lf 46734412161093) (lf 132507057627309) (lf 117657945423896)) (node (lf 11611185285) (lf 1827023) (lf 8523833451) (lf 16912449594))) (node (node (node (lf 1155205) (lf 138553901154406) (lf 1155205) (lf 1155205)) (lf 132504104607889) (lf 123709890977949) (lf 3326223)) (node (lf 14295441555) (lf 69823350956063) (lf 59380406452260) (lf 3187075)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 16175194349) (lf 15033663584)) (node (lf 8486322024707295297670) (lf 6107603027) (lf 68727664902204) (lf 13423370312))) (node (node (lf 9739988966106397196292) (lf 4026941476) (lf 69825498701911) (lf 3309863)) (node (lf 100615582834835) (lf 140200551833759) (lf 1974501) (lf 1105987)) (node (lf 123708011454623) (lf 876623) (lf 67076786634802) (lf 125355869110316)) (node (lf 128654538793122) (lf 47834326425623) (lf 69826438225983) (lf 17046683715))) (node (node (lf 253959) (lf 9076653869361651826838) (lf 8265145767599913156766) (lf 3195205)) (node (lf 119307817394327) (lf 869299194036617376) (lf 68726792429645) (lf 1966087)) (node (lf 12013838499) (lf 7315628109) (lf 9224480056518695862450) (lf 126456051843126)) (node (lf 3154468903) (lf 119311441666201) (lf 141304359002353) (lf 15301640271)))) (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 12953460911) (lf 53332555817045) (lf 3326211)) (node (lf 14027071633) (lf 68723839311917) (lf 9445746396616225063072) (lf 3244383)) (node (lf 4228112407) (lf 55530236715013) (lf 9298240007368016167116) (lf 138548666662936)) (node (lf 1026915284114751620) (lf 53331750363153) (lf 8255135803) (lf 109964048269376))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 417827) (lf 123709890928845) (lf 3326231)) (node (lf 14295441541) (lf 69823216705567) (lf 1892455) (lf 1277959)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 17248952557) (lf 16912711804)) (node (lf 1368201) (lf 6107586579) (lf 141304224768237) (lf 14362001475))) (node (node (lf 10268844169) (lf 34088551858214) (lf 69825364418591) (lf 3309867)) (node (lf 118209782145171) (lf 1581121) (lf 1925227) (lf 1105999)) (node (lf 106113677893777) (lf 1794253) (lf 2007251) (lf 139649520484396)) (node (lf 2213825486369090469900) (lf 51682885550102) (lf 69826371108926) (lf 116561655005256))) (node (node (lf 9961593105864873607174) (lf 12416639129) (lf 53332690051105) (lf 3227975)) (node (lf 7969822190145161576584) (lf 9445602264933327044768) (lf 13429720636300764741676) (lf 17046757502)) (node (lf 1351717) (lf 14832738501) (lf 138554908639444) (lf 12885426234)) (node (lf 7449468967) (lf 123709622395033) (lf 141304358904001) (lf 1966159)))) (node (node (node (node (lf 1335443) (lf 16107962464) (lf 1335443) (lf 1335443)) (lf 11879686289) (lf 68725987057749) (lf 3227913)) (node (lf 3422740499) (lf 35738356244535) (lf 8634112179769926238370) (lf 3178861)) (node (lf 10805829783) (lf 97926681079912863791333380) (lf 69826438291503) (lf 1278010)) (node (lf 56628540203047) (lf 132506252353737) (lf 17114816747) (lf 117660629778496))) (node (node (lf 581639) (lf 3959840787) (lf 123709890863261) (lf 3326235)) (node (lf 30238247673875) (lf 96114251527134608856825886) (lf 60480052543526) (lf 12214255623)) (node (lf 53330676293649) (lf 44535120437257) (lf 17248952529) (lf 105564659515436)) (node (lf 1351817) (lf 14430134419) (lf 1153060609606975708) (lf 15301640259))) (node (node (lf 1207006482650996740) (lf 105015777091735) (lf 123710025195735) (lf 3326257)) (node (lf 1253401) (lf 35738289045536) (lf 7449960491) (lf 14362001415)) (node (lf 123705863905425) (lf 1925315) (lf 2023635) (lf 13087719478)) (node (lf 8707655931444491223180) (lf 9076770979996205891734) (lf 140204310257855) (lf 126457259802696))) (node (node (lf 1302663) (lf 34638710399003) (lf 53332488618016) (lf 3244363)) (node (lf 120407194837147) (lf 581699) (lf 132507057873069) (lf 10201022488)) (node (lf 3020201989) (lf 15906480269) (lf 16577781975) (lf 647226)) (node (lf 16040468655) (lf 1008925627771322520) (lf 141304224555201) (lf 17047347326)))) (node (node (node (node (lf 2483101701) (lf 16107995236) (lf 2483101701) (lf 2483101701)) (lf 132503030833297) (lf 12839492374438441861196) (lf 3211535)) (node (lf 1269907) (lf 35738356211759) (lf 59930162274341) (lf 3285391)) (node (lf 12819095707) (lf 1630279) (lf 140203907735783) (lf 13423050824)) (node (lf 12282355879) (lf 8855446076609906966728) (lf 68727732019293) (lf 16107700288))) (node (node (lf 1630343) (lf 4094058533) (lf 139103053717661) (lf 3309861)) (node (lf 47832447049751) (lf 140200686117047) (lf 1892581) (lf 12885426183)) (node (lf 106113677910173) (lf 43985364615176) (lf 1007667) (lf 13892943916)) (node (lf 10994736874783114616866) (lf 5704925252) (lf 2089087) (lf 1966147))) (node (node (lf 918828891648401540) (lf 7010591510958326464662) (lf 123710025162911) (lf 3277119)) (node (lf 2147688456) (lf 141300197744825) (lf 1941613) (lf 15301640199)) (node (lf 2617548835) (lf 6241787981) (lf 2056371) (lf 116560447045686)) (node (lf 3288719403) (lf 119311441764553) (lf 9445881521099733975230) (lf 14227767375))) (node (node (lf 2214731785) (lf 4501284809600976371738) (lf 123709890961617) (lf 3342673)) (node (lf 14832345229) (lf 1630403) (lf 132507057823949) (lf 109961363914776)) (node (lf 10773348923200854310916) (lf 778319) (lf 8523849851) (lf 15033172026)) (node (lf 16040583343) (lf 6376087579) (lf 3162371) (lf 126458065109076))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125358687682646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702701) (lf 14967070875) (lf 3260675)) (node (lf 5436219409) (lf 68723570860077) (lf 9445746397716005191840) (lf 3244381)) (node (lf 6375612447) (lf 55530505183301) (lf 139104127590605) (lf 125354526933016)) (node (lf 15369347237) (lf 1958095) (lf 8523833435) (lf 17046683706))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 139103053766869) (lf 3211543)) (node (lf 14295474323) (lf 34638576148511) (lf 15906676963) (lf 3219847)) (node (lf 1318945) (lf 127008023060679) (lf 132507192107217) (lf 15302099044)) (node (lf 1368229) (lf 5704933395) (lf 68727664771132) (lf 1597519))) (node (node (lf 9740205138888510980100) (lf 491556) (lf 53332690001951) (lf 3326247)) (node (lf 100615985504407) (lf 864796144030826654) (lf 1876169) (lf 1597575)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 2023669) (lf 126455380754476)) (node (lf 1417261) (lf 51682885648454) (lf 69827176546398) (lf 17047249022))) (node (node (lf 385031) (lf 9076653868811560468630) (lf 9371954918371161129118) (lf 3227973)) (node (lf 119307280507017) (lf 1153027620231119024) (lf 68726792429613) (lf 1966215)) (node (lf 15235063971) (lf 7315496973) (lf 16980549861) (lf 16107618358)) (node (lf 4228243499) (lf 123709622493385) (lf 141304359002337) (lf 15302516836)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 16174686383) (lf 68725987057755) (lf 3350935)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 6913040483) (lf 3277151)) (node (lf 6375596055) (lf 55531042086981) (lf 8855504637150434525356) (lf 139648178307096)) (node (lf 1368103) (lf 12396576851988690042896) (lf 17114833147) (lf 12885549120))) (node (node (lf 73735) (lf 417811) (lf 139103322218709) (lf 3195163)) (node (lf 14295474309) (lf 69823216672815) (lf 61029808365639) (lf 1278087)) (node (lf 35736342700049) (lf 1646665) (lf 16175177937) (lf 17046929534)) (node (lf 1450149) (lf 102157552558725185994768402) (lf 141304224719085) (lf 14362894422))) (node (node (lf 13490069641) (lf 34088551858198) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 118209782210711) (lf 35738356260897) (lf 7449976939) (lf 1695879)) (node (lf 123705863938193) (lf 1794255) (lf 2007219) (lf 12214288438)) (node (lf 3984766962290204688420) (lf 9076798002144061571270) (lf 140204578824383) (lf 117661166649416))) (node (node (lf 1187975) (lf 12953526425) (lf 53332622934096) (lf 3260743)) (node (lf 1269787) (lf 1153027619828400288) (lf 13429788191944845393964) (lf 10470227992)) (node (lf 3020202019) (lf 13758931085) (lf 17114783975) (lf 548922)) (node (lf 7449600047) (lf 1008925627905638600) (lf 141304358772929) (lf 1966287)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 16174686381) (lf 68725987057741) (lf 3326217)) (node (lf 5570224147) (lf 35738356244527) (lf 1876069) (lf 3309933)) (node (lf 12819112095) (lf 125908377247941) (lf 13503516619794991923246) (lf 12886179904)) (node (lf 10846928735012479320070) (lf 123709085524113) (lf 17114816731) (lf 123158187999296))) (node (node (lf 1122439) (lf 12282388643) (lf 139103322218653) (lf 3178785)) (node (lf 30238650343447) (lf 96114251522628260181950494) (lf 56631426072614) (lf 12214919222)) (node (lf 10625612834976808763408) (lf 43985364631620) (lf 9445818464107209818288) (lf 11543273516)) (node (lf 1515657) (lf 1744981) (lf 1153060609606910172) (lf 15302418532))) (node (node (lf 95118293082253) (lf 105015642841255) (lf 140202833862875) (lf 3244349)) (node (lf 2147688470) (lf 35738154827808) (lf 15906726059) (lf 14362402902)) (node (lf 123708011454617) (lf 1925339) (lf 2023603) (lf 109963377180726)) (node (lf 1062946280693907596) (lf 9076798002144061472918) (lf 140203773386943) (lf 16107765832))) (node (node (lf 1433735) (lf 67624059232283) (lf 123710025212121) (lf 3260747)) (node (lf 120407060603027) (lf 680003) (lf 139104127639781) (lf 105563317338136)) (node (lf 6778363941) (lf 8707854109071898083468) (lf 16577781943) (lf 1695802)) (node (lf 11745452199) (lf 6376104027) (lf 141303419248833) (lf 117661971955796)))) (node (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 12953460881) (lf 12839492372788973043788) (lf 3244303)) (node (lf 1728659) (lf 35738356211743) (lf 59380406698052) (lf 3309935)) (node (lf 14966579355) (lf 56630687899719) (lf 140203907735727) (lf 1695900)) (node (lf 15503646887) (lf 8855378520966094717072) (lf 68727731888189) (lf 138551351017536))) (node (node (lf 1122313) (lf 4026941476) (lf 139103053652125) (lf 3211559)) (node (lf 84022336846697872777953286) (lf 140200686117039) (lf 1974503) (lf 12886007872)) (node (lf 123705863954589) (lf 14564270279) (lf 811091) (lf 116559775957036)) (node (lf 10994736881380318609451) (lf 6174711876) (lf 69827243663455) (lf 1966275))) (node (node (lf 918828892453707908) (lf 9076653869361651925158) (lf 140202833862815) (lf 3326271)) (node (lf 10805780631) (lf 141300197744817) (lf 68726792478821) (lf 15301927012)) (node (lf 2886000675) (lf 7315529805) (lf 1859795) (lf 117659958689846)) (node (lf 3288719399) (lf 119311441764505) (lf 9445881521099197104318) (lf 14228774996))) (node (node (lf 3288473609) (lf 4362575931) (lf 123709890961569) (lf 3227987)) (node (lf 990879889489084556) (lf 1728707) (lf 132507057823917) (lf 10201194520)) (node (lf 11611185315) (lf 909391) (lf 8389615723) (lf 15301640250)) (node (lf 1450033) (lf 14967087323) (lf 3187075) (lf 16107864148))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x256e262879892b3151c2ec495788160a3c4a549558b4e14ec1dc495387460f2a4a8c21f05dd253e2be85a6929b1aec03c494b91a609024a4c0b308820f4a4a3c57d0b95251635285fd000d199e35186669287077c12646158d4618524a0c5510a8e14042d8487d84d221f249fc3d507ae0ecc233493d9252090243fc28b0f4119ee33d8346871b08a4128433b871a0cea0fdc26304c207ec43f493b850a225249cc0b301ad24de2a8825e926b0c241de4933882a0eea498c53b077524be05b80b510a124b6142883892230c24488492b848624a62a183ba924f02e41274925863e12da104c219041201e2491c80301561cba30ec61d00d9248624784b2823f047c07c491f8a1623f248ec4c90fb5246e0cf825e92330e8c1dd49178be620aa1b7c36f0955245606682628ceb19d41a34913897e20aa488c48f093d243e06583d4921b11b406b490b8266035a484c4a30a7e0ef2483c30910e922ce18483be9163084c0ec48318b1e1f1c2c887f5116620c42a489070f4222c441549078b1e24163c3890384fe20e2458c5f3116122ce2c7872e8b77163c3e387f50b22152439788310b76163c3e387f51166140441549018b1e131441540e381c606e247fc19b04bd19de3448609868e182433b48fd80b6076247dc0cb04c523e6018803304a10db645885b306da22ca47bc28f047d19c60a9821f0ce123d603682b70cbb188434e865c8317046404580788307062c0c1801a91e7031c03c48f1824e0b4a107c20f00f1226e2c7889a91df132438e48ed844a084403c467184de0bb20fac08b03ea01e22ffc5ff0ce20d1a475c22b04fe08fa474c48f094102ee127824d017606540c98850865b1a9c3004329865a130419448e78afa1692122c22b050a0912458c5b70b6a13cc28088b091cb01fc03e82d489a7133c269849e91c70e8c1e448e18672020419b48df8482150c1de48dd8b1209e246dc53d0b9523663ff85f10ff122fe10988be91af0aa4127489182ae22422dbc5b70a9216ea46ac5130b8d234e29e85a691a315642dc48cf864e0f62466c673068d232e260879a919315cc13048c78e9e0a0c39848c589922052461c5e71183116c2b885dc917f05fc0dc48bd8ab60f4a45dc5b5099217ea316c4c91055183e31683470c1e19ea45cc5f30f0522de22285ca916b22a438e48b38b2222c62c98358915f15a442f48ad886e052c455c39507da1232454c4c90e55229e144827f0e65229615f82c100f1228e0ce807891430fb40a580ec913f15c41ea489d8b1e16c244dc51d0bb519be34e866e9133132437348978afa139c2d248958b06169a449c53b0b4d22462fa82ee911f220c3c6488d833608dc131488b857a15cc2ed48898452090a43ec19d10fa0ae4443c55704c922160cd823704b9220e264879c910307cc43fc11700f121f615c825c90f713243a44879841a01e243bc5030b6521d61d183bc90e715c41e948718c4e18be353862e90df21bc10982170f3921be39a82210e9121b62b385090b651926353864890d7131c3bf47ab8f56006a434c48f0945219e3b886bb0035192e26487fe8c6718cc34e864a90cb1bf4264870a8c871a7432148638552172a430c06d068e1874353867290bf10f42da411b87620f52050c11b0142034242ec44508e1216e21e85b890b310d4212835890af0ec41e7462580da011c30d86a50c21180e036860f0c4903be07787570c061f643b988558452214e142824090930a3c0d2c177047d05e60b481a481df180c3ec80ef0a3e15cc0bc85dc907308ac12047cb83b2075c0b181c483ab04cc169417983aa05e23e4c39b0911075615e878d0ee61f2c36582c500f20a042c18293045609e411f85a505a206ec0b6817709ba07fc39d871d00ae0752301c0ef0a3e1b2c3e588530a8e159c2ee87d30c061d5c15e82c50f1a1dcc03c822b04fe08fc0b6884902ee1cec38e82230c0b015c0ec460390a6151c2ee85670fa603bc28e87d5052615a43e6854d0d961f2c3d2832b0a3608a430187cf10720f62301c229091e0a4c3e587a50746093c12685450176064c30184dd0b6e20c438e46038f921e8c36484a1093e05ec18780070c06181433a87730b1616341a3485381de14942d94851800e01b430086a70c39213e1158772909b001c425c6050c05212628184fb0e7605dc3e94847845608fa421c229048120e6059824e81df03bc3ec88390e7617642b787d50a8e210c2d9484580e201cc163484389ba13ec3e98841891e05dc250483588160eea1c9c30f02e3001c1a386030d4619d2077c5d910721cec2b987570bbe0a4c2aa86cb0f961e940b8878d05820afc03c8773044a08c42c1828704f209ec2d285a7037603bc26e840b0a6e20d4204839306b105c636487a30f9217642ef82930ae21f3c2b987570ade1f5441c873b02e205e626287d282e30a34273848f0942127c2d285ab02f205c429e857f0b020d841278347017619ec306c0070c1e183241cc8390a061f6426e8773107f160c14285a4907317642b787d50a8e15cc3ab85df0ae208a441c483d810620ee03682050c361a9432748398eae1f3c14985b30fb220e42c187729073093c05c86fd098a1f4c2478545074620de3e680ab0e3920d628d84db0aa61762419c14f027e01e21aac355003520c6215843f06b1111e05e8447053e20be1e48543049d) (ReplayFast.packedGroup 6 0x1eaa351c6d70d491a7637186a28d231abc34e468d8dbe1a42341c6ed0d191a06359868287071b2c340432987060ca21acc6cf06b119fe366867e8cc300b433042fd807a0bf2178c6c505e10cae1c1832a864b0dec192432386f60c8a190c37b06410c9617a832486470bd4191432185ea0c821acc6c706b1006600c8358801f003c1ac4017802e0d6200dc7bf00351ce63d9801a8e371f0c00d46fb8df6006a361c75500351a9e3c5801a8d4b1ebc00d46a38f76006a34ec71b00351a463db801a8d1b1f1c00d46838e72006a340c7a5003519fe3d3801a8cc31b0c00d435386a6006a17ec2fd00350bc6178801a85ff0bfc00d434b8696006a17dc2fb00350c06180801a8cbf198432f46598cc2196232ac6610ca9191e33086468c6b198431a46178cc2185a1a3c691068d01b6348806c800f1a4400346078d3a181a1d7c6a3075d190635186408c531a8c314466d8d4619b233cc6a7119914ae353852a8ccb1a9c332461b8d4a186a1d7c67f075d188e34183ae8c3f1a041d743478cf20d1a036c62300d9186e30d806c8c17187c03640078c16001a303c607000d0e161c288788cbb09b44514653806224ba312c37f0ca50db617d836c8c4300bc31246018eee2162194c2fd0651146611888d6832f00cc0cb40bf806202fa0ccc03303310ebe17b83ae8a2f0dfc28c438f86f20e3a18ac2f3062912561bf851688a70df4229444f86fa113a228c37d08a10c4e1798312808f00bc0234045805e0112192c03506490c8e01a8322864300d419040c38062030a060c031018107d61c381f483170e140c54053806e014a1cfc381073d0e761c0839c81a700e406940d180720342233c38508cd0c6e17d831a88d30c0424a4465870a11a2196c38508c90cae17e832a814300e4050416982d20cb22a9c2bd0bda0bb2196c92d0e290b2e1d180b90791060e310806c82f3001c196862682d3060c0bc81690d1a11741db82cb13090b7632e82b285970ae415d82dd12d105e616581790eb514c62a9854709550b2e165850d925a1d3a165c50d02d21a3422e82cb0d1a0bac2fb89a28a57180400342cb876e0b2c45282c1057e0b7602b80ff013a03e40588357001a061429842cb8526166c3b882dd0a560b2c02d8057134a251c220848709120d041cf452b84520edc12689a50afa17244a38441090e12241ca83f1078624b41bf8229134223e4235876f0ee6222429583bf061226623b8c29308d60bbc2fb89a5125a15f42e4837f045226844a3824d11f21dbc37a8927111214ac4bc450d82d21a341db859b10961434175892d0ee21df420a888112660efc0b683a10a760e8c4b5877b09ba12740ec877f00b2131425e84c7016217e41fa832b0136227a425c76110961d3a286c45d0d1a05a428683b7114a0b0415f805701fe215404e877d110203e4058816d06ae0034298c1c503a1143628688550efa105444083bf133625e2286c99f107e1df20b4c169030724b43bb417990aa1dda0b4c68d08ba166c0bc826b05de0b9415c82bb12d2015c07f80a3015203e41a6835706a61f2c00d85310bee14340c181d102d2013445f45318d1a05e413582e512d2015c15c845d01fe0aec05180f906ae1f2c15e82ef0b3617e429885e082f31a340bc8976934b21543c349a390aa1e0a4d0c2b1049e043c4a3499f882a24ec4c9878692d710542d141798d1a11740bc88a504de0bbc4b5899d0bee265e4968782859703fc4cb811d013a0b2c07c81f9069a0d5c1a981d1030614324cec92d0ef925ae13782ef0b3611ac20a85f912761d3c4b58998933712744ccc4c50efd265e07f81d7023a07e4165417980e601c402b82cb01fe028c05480f9069a0d5c1a987cb003601cc13785e1009a05e417785310bde0e72440c4151255022e0458880932b150425049938afa168a4abc0cd04c117f6003817d0bfa1a9431d468d925a1db2339c45b072a0f84242452b83da05742088419089e1a3434586a30d4e190433983470a26066210ec45f091214ac2ef420b843a082c03c484b882a24ea34cc0f1000e212c3184653868e145c33986a70d3118e6329869d0c7111764ab845d1325259e2f0837312cd264e205894b050a1cca4c8c441079d263e2bc80cf04c126362ae85dc89b313642ee819d0aba097a4c5c5f705dd262628f8536929b1ddc4a6498584d20b924bac2850e291176205845d130a25d438e83bf06121c9c4c3c4c50e5525d61098974930b102c49d876c930713143a4497d92fa01b24c0c46f06620f1a4bfc6d708820f4209bc06d026e25f630d86a50c6d1176264845c8d770a1435d497b80e601c4165445d881625e21ebc0c908ba0f461e8855507ad25e649d878292ef09bc17242b5856a197632e806c8c431a74310417984de05fc45f81d1098205e24bac40b01fa24ac1dd816d0a76076426e85a292e71df43c384450ef521663b888590e29013e027808e92e3146c27a8536917b15c422d83e1117a17724b7c327079d25b61d183b892d722241df83bb093a14ec2d148a384c2097c06388a2880310041ff83ce92d30aec15c807890f317bc23c845f11da14da291c21f10f113662b985df0bba0e1c2ae84d904be067c2914967804a017a162c2c3058a01e24b2c0cb01d9258e1d1831f079525863df83588bc3013404745df8bc215442ef495f84de0bba4aec4c90f19)) (q (ReplayFast.packedGroup 6 0x16ca545c40b11652a2621f85b6950f0b9c174820d149903361da80cd07b124962478924950b29a451d4a83888a22dc29d83c6950315f42e34a7f85de0b9c15f8a4c94fb10942044a2b82da28aa53dc0390076098a161c19d0586097a47fc23711fd29e614282830e9529de0b7884c94eb0a8c28a85c894e7102c2da4a71857e147c2ed4a6f93ae1874536c4490b950db62b384fb06da16cc2ac84aa922b010406e488788ae165c2ee41a1846e06841314023804603b23d9c23912291c7e38f87b284bb221c12e4375863e111425985390b8d0dbe1ba836e8477006411d4a6b845208fa11dc017001e0d6411d89c894d315fc26f85a491ef139c0bb899511ed299e1de853f093d27ce24889f284cb09bc10f820d12d201e4063826494cb032c2bc83df0235224613782131121298e20585b6834715dc0d14a6194361cca52fc9450cc60c4a52ec07f11e9296e13680c701d929660f181df0969295e3c084bf0f05226e2f2856f1135295611f85410945294e0b9884c94a305dc1024a4f887e14042dc4a4d829a29320fac777085607d247ec21711f9293609e80789497159c2da4a498292257a50dc569143507d621f87b682330af42b982e905ce04640fa4a4788b617ac2ec4a45810201f423946058eee1812521c30911bd138e2bf84e30b49224e20a88931265290618f83cc947f150c1e54a3d881e16042d34a3b8b4e16941b2840f0ce928e6149812705c928de09a82d6940f11045034a358c161e94120498d932a08fa08cc11502322632519c18500b207640e2c1d109ae07124c6c98d04c1026e1ea83cf0246026c068498f87a20f5449f8563024a263a516c585145928c61d183c6945f0c343d24a2d8b0e2182515c1ff037128a629f84b2944f161c2e34a258172249c2a183c894470c7c2594669862a18343344a218b26109c2da46338c661cca50fc55b0b6528760a689509437287431984f9143528762d985b70b22286e3bb84271435281e50385d88f4f02cc22087a6943710e43db4a19898a1e0a50bc74f0b061da214fc29f142b04b41694a1382f6090a107c223041d284611482a1049d283e1908a0d8cda19d218dc3c100560c6a479c42d072212320d1c26b12d2097c13081a311e5282e22d88568a4314842ed4a098542172a503c5110965281622285c69407127c29f83b8940310442d349ff874624ca302c4fd09e21eda10cc2190c0927f61d383bc93f7040c087847093f30a644fc82d2846b08d41d3854493f3040413d49f783c61892153c231016e0a9a4fac51b0b2a17624f9c675092621322c6c45b0b1927c610d8168843b087417249ef846227aa4f6c2a90b9127ae154827c89db13b434bc3470d2d19de37287bd10c1106e33b841a91930af446449e986f20df423749e785ee0bcc1dc48cf91f21ad23efc9a5138221822c6c3e1090d0d9e2ba88ce843b18144b441cf85d6087447641cd825e182a02ac1cf039a0d9c02a458b8a76162c2c686890cf50dde02d8376854f0a9c12747bf8fe6006400780170d8d1c6e3ef871a8e03164c2c88701001e1efa4f2c56709f616c24f1c5910b26212a3f3c9610fcd278642585010f39277e1c8848893bb140c285887092c313ec28388718fde25823f3c81d0fce140400c800f10e1272e28189ca93b70e5424449d98e9213ec3a246d38da61cd24ebc2b1055e18724eac7a50ce9274e08680d68f7f1c042c885930f7d26e64dc83bb0c131a2430449d1935e08c43a949cf806200bc06d4819939a20ac2f88818939b179c2f2881486bb0d741ad83be9397142440e49c985fe0c042b249c786f20df4239468987760d841de46098c121a2420e49c58a5618fa4e1c5f50be62052227c9b9089d270617b82f3077926fe48b87a10bca1e7248bc5e9122d26f628485670b7126ee094810f01ad26e61d283f7077526de22280c293670e8c1d3817982f2030a1fec3fd136526d608281070b9526ce049869893630dfc1be85c6935f0bdc17c85449353162422489a891a3234425549ad8536172a4d5c3a5081a0eea4d4c2ad0b951c6e007871a934f0bbc17482bb0411212e3c8884a8f67003c3d949a5806200bc06c49a38892030a4d0c2a3054a182a4cfc589053622da3adc75b0032003c00b86ae9337162445b4979881a104c33d49778c1619b4191492f891e12da46bc3091211233623683be8f6f003c3db48bf8a0616da451c4430892218244fc3a7016a026243cc73d0e9214043e3c00f0f8d21c600b868c90b30e9c1dd484b8032005c00786a68da716d42c985b70a1613e43c8884b00321b4a3ddc3fd01e118ce3bb87ba837b03c431981bc90ab01b434f84948f77212c3dd485189aa1936003864d0379212e2da85b70b22164c285800e8f8f005c00c86808f87024c078887101811efe00c80170d851eee2da85b70b22164c28587b78032005c43347b38032005c348471b80321c6a3d7c39b0bd61232349c57d128e0b4c16885a7020e0fdc22780830cff180c34942f185e219fc42847ab842625da3d3c3d107a615d419547a5845a08bc42640498092023a3c5c443088a19ec304861f0c1a124c2a247718ad612aa3aac229049d1ce6114824c8e37005c35246fb928a213431d867509ca05f2369c0170d4d006e373801a8d9f1b6c39c46c78dd61c6a361c6ab0df51abe35b86c28d4f1afc35346a58da6) (q (ReplayFast.packedGroup 6 0x16243b6479196162c744898b210f21244e50d87918f22244a572c56915e51e461368ae5168215863c8825f888a067c2bb88b70b8e0a4c288825f0ac20ca25a0c9030ef52b96136819f0aee032c13182270481286e13f8b5d16822c6c4538ae514352d76136819f01961ecc0d08b5b8152219a5acc2d1010625f25abc2a51429025605f809504812d562228a3092ef0dec4bb4a8385ea2a0c3d64b53806200d44a986d4941b111445b8a8312da11bc2c2858706460d6c5064b51845e02fa5a7c9b90e592d36391899f0e292d265a485b4969720344cf8784969316e428185fa968f119c1ec4b4590ce2c5c41c41a18aee06825a1c12d08e12d0626083ee967f028c05486c6967b028c05486a283f7028c05486a4828f051c0fd4339867223840224b3b88722cc6007801916612cd61368b349673067c1324b3787b2164c2334b35833e0972599c04d01d905060a9814100f12cc600b86c2876b0ed417f4b2f801e005c00c868c8cbb29ec162865c82b701cc0ad4b2d8526144422085de9657012c011808b165300a40dc41ad835a03b24fbc4cf13ed2c9e05186a6964b163c2f385d886530ca425c48578842215a591c1730c192c6e58d828505161db258dcb1b0f3d2c8638b8b1f84fe1c5208cc5e90b1e046258ec4bf10292c6e13f878496331e4c1458800962f09fc4334b158f2609fc3bc4b13885610fc3ad4b11898a206a587c4bf10152c363cd8b0b897e1e72584c5e50b692b9e21c8b0088530edc5738428952f067403c4857885a0f6c54b800f002e0bf442b4b0787661022582c3e109152c0e007801700321a8a580c017001e00643674319871e11ba18bc319062e0d6400b801905f51a7600b8019001e1a722b5c56b0872141c44e485f8bd2217a57fc51d148d25be1f0896e95fb00641c149e18f3a13cc4f04afb8bca279257cc039007a0f52231c2c50bba176c2318af78a3e01e208cc11911152bd601c803b04b92bce2dd885e95e3078451a4aef831e0a4c12e45238872212a1e0c2fb07810d261a48522958b0d245624a7f869229fa357c3490d5d2a5e1a48a96843b0d2410e426586920992543c349150d0db61a4836c84770d2411d4a1d869228724c7c349131d29361a48a4c83470d240d1420f8692083a0e7c349039d269e1a489a6801f0d2400740178692005a104c349041100661a4801892d30d244b4408b8692022a162c349058922961a488a48cbb0d2432e420b8692082a0fdc34903f524fe1a4893e91db0d244764079869201e2419c34910652bb6412828b0f352b26564876895d71cb4145871690ff21fc4164ae98692148c16f80cf04b911763a8845d0e2510ee202856488532004396843b08521efa573c43d084e10e438f4ae385362b8a572c4bf0bf52b8e13f82d295c30a541684adf8cb20a423d5c1490f552b7619980d895b7084c0b44ad9863e0f1a56bc44511c528de24981608fdf02cc1e64381886e16da1a8c9a1069f080c51b434987020d3c1a883490fd7240c3db47918a7a09023bbc1350c050e1e184895487031fac3f78381070e1e4411085370be61dda1e2c3c5096d28e622288b7147211c256ac30909492b4e101886095a308a4150824c8fd71fbc1a783510eee21e43f387eb09ba2102119c233016a09423f9c28b11cd1dde3f987768fd712fc3f54ac384622b0a3f9c92d0fe52b3e2058484959b0a2c4dc4acb8a8209324a4c9490b952b261458750958f08a44934ac58a1613e400c4ac3855209324cac9950485117622e8766958310dc41885b4957f0e841dd4abd89ba169255dc55d14e12ae61478240956f0cac1ec450d851e225a22ec74f08ba14343e3892d0ed12ac61478241048e138c51d81750f49299e1848a668a1b1cc422e874f156214343b485b709f61d8c55ac22b156705dc1214ab18be61da41438838955f05dc1234aad84420b92555c22105d52aa627985b6954f17b428d85de942f172c0f785c6918f01b434f46af85de0ba411288a488bb102c22e88c70d5e1da421e893d0eb91abe22e874f0e621abc26287628d5f05dc122445d88ba140c50b85030ed2137420585a288bb117410d80fd03ae07640b186af014e1d740b6840b1255117610d80fd059a02bc014875d03b2140c22e8768949f16cc527842b09e61d6a552c4e5082e16aa551c28b048d16664e4835506a6166227ec4fd09e21efa4bec97d02712a8628284f50f7d2a7e2dd8569084e16c23c5c9af0f1519864e08660941f0bd450749b385ee26ca52fc5950b2e1eda4dcc415129d1e2e1be878a8cc30df44dc41cf8bee073a178c66105e1228e1be88a2941f0df45074a1d84d22872519c2f314bd00360068a32936700c44d946778fda19da0fdca7b03f523f628288fc9403160450048d18ace234244fc233113d29c62f68a70858715cc1614a478ae2291a487c579121d21e64ee88788f6715e43d940cd8af203324eec4f913b9258627b896093b3272c4ec47c78be622fa39ec73d0f8d1ede3bb87b6865300f4194432b807a0caa54ac2d105ae0a5c09a860a8feb1fd40078a94953b123c18484a2953713e42d947db863e1f6a54cc4dd0b552a5e210842d00310c36186817b09452a563fa8019002e1a0a549c4150516252a548c4f90b6d28a651483ca951f14240ec433f87b20cfc1e94a0f888a110c5074a1d950e28744b44a8d89ee) (ReplayFast.packedGroup 6 0xf0c5418b55116e0dec19185850b0e283433584130cf1097e50488db0b9a1614467837f10a907ee4f388590a5506862a285c10969056e150829b0e9d025604a89050f41051e222826d06e904ee13f877c812b02543cb80e792061df204ac26d01ce056c0a3826d01ce025453d851502761584391413b815609b4489813b0166097a09dc19f0aee09b459a81a104c62cac11c86a5159a1b1a04ac14701ce21ac09d8a1b0e4611140fd8051012907ee391844515d6286c0fd80b30792150c12041fb84da03b405680a5024e2bac1208b6d044e0a4c2388af504c2221420585470aaa0f0209dc0ab028e21ac12480d51226111409d80510c1d04ee0a3886b122604ec059844513022d8c4718af3163a1f7458c87908277051c435826d01ce092406a81fb01da221409d829307be2ddc1a841fb967e07ea489cb790fed21ae13680e70af2032c4c7886b111a286c05280ad05f9051e13680e7028e056e35f815b0a2a244a0adc79b02b61e5445ac26d088a0dd4447415b8f3609b40738579131e21ac195826d0af2032c073805101da056c0c7898f063a131c497879884bf11141e4853b04bd1586073826d14f614545908560828f039c0a3826d14f614540cf857704da2c3c222825f133e14ec1e480b3166a22341318b2b0472219a28ac19f0aee09b4065898f0f662cd44468b2b05f9051e5b785150a8e039c4358b41088a15a413688b500a22c9c2a3854f028e03b245ac99f116a11142b489ad16ba1ff24d6c26d15dd22d6222854704da159c2b487fb11c602cc44680a901461a32435c0a315d9145628a886b0e52111413687ef063e22d2435c515135a15e43914515935a02ac435851516af240c3c04515849203545ab899f0ef214545858b61881624625abc57916ea15e45ab87fd10122d7648387d496af09b45ab8445133e2bba5acc31f0ee52d5e2bc8b4090d726b45ac85790aa22d5c4cf886a96b302ac4d685790aa22d643fe881b10121f54222892308162d825acc5791682267c3bc8b690ee52d5e4038b61085610fc58184f70b662d3626285fa935b26b45a688a882b7056c12e4b4d81ce028c57680ab04da028c5a08445133e1de447180b3111a2d6a593c0b30992238c3ff49ad84da039c195898f04da2d04222899f135a2bbe1ba877295db09b4065898f111a02a417e4a7b80ea01dc1648af48a2b11144cf87750d721ccc28a877892e711141bac31f0fdd0d465a08445135a2d041a8899f0ee50d465a0844506ea0dfc4cf86b90e660d444b949b98a7a08fa3f7c7ef14f5263e065898e8a47109c29149818ffa209457689b892470e8c4c0896c91071db45908838900b0d8c51947918afa11144a78417081e29d45408b570a26218409a82d70c5b021c23943eb8f3e2c6c4dc42ff92061dfa073c0e71246039c3d082ff076e18b41f7420782fe06e4103821500f10f7e0cd826d02fe06e410382c885ff032c1368b6b0e5d056e08b815b0591039e17f8791102609b41ef80b30196031c073880511060fac3fc88e3089a1e5c36c87e301aa1df42c4829b04fe2b8c53a8b58918b0b4c1688083040225f2441c8050f2e1b6c3e8831f079614fc25b8815031e083c0dc816d11d61df21efc3df118a0fbc055872487bf09b42bc888d0e4a02a405186ce85ff09b43c883df0d7e220c22084450f2a15e406583e5111a0cac1ec80cd164e0bfa441c3df0f221e6c44180b301961e54577879307d629043c64aef91c61e52441c3df11061c5a53dc3c70a7614fc2e58aef096d220e1ef888301561e4a441c3df076e29ec44183ee96971a9c593c0a90e2d29ee38b826d0af2223445dc0a9164d02560558b5d0e52092406a8aeb16c62d5c39180950c52090429e8543140a26c41e38513063e28ec3ec460f96362d344d68b6316962d5c473894f0afa2a0404a8365081e26c4289860e87bf22ec3c883df0166032c53d897296bb1c8c5ae83cc92e725cc5a6c9ad169a172c14d877314821dea5a6c53b0b120f243bd43df91760f7c53dc3eb0c9525ce481897287bf22ec53d8b4d07be1c8253dc8bb14f602ac1f7452d8b7214b42fd4a7b84da15e41ef888d03f522ee45d8a7b07ca2dcc5bc844516e202cc4714b79959a20325b9cacd0e592dc61368b3f110a0a4c264894710512cfe5668b3e94f722ec1db826d0f220cac1f78579019622345b8844107b203342b1854d0ab629ec4e480a914372bac50d4b71876e0fbc45d80cb04da2dac5b88b6d928e1cb245dcb6d11760f940598b7911c62dd245dcb7316da0f943c8824901aa22ec14d87810d721dec3ba897307460f241a88733106a2c2a45dcb6d16e60f9445d8b79888a2dd6264880a917715442a385cb0a760eec20588ba96e72db41f28b75169a08dc11c8b7296ef13245bb844510152a5e57a8a9704b92dde26485cb0b121e0a5bac26d04c6066c45480a316e702a45a24b7185361c525b6cb6d16df240c38a4b6d876e0fbc065826d16d7028c0548b6b046e2d125b5c57904c6066c5a249ad8f0216244d64b69863e2d525b3c46d05a52d96042813696c70bd417b87ad088a0f1a5b0c5670b7216d427d85fa96bf2b5c3a04b5d8e522d3e18f871c963b00c401a83cc9617151c2a88b488a2b238c1a8c28916ae0254315862906a22d5c2e682d30a2a04d40c14af3901a2b5c4004a1b969e1c82489c79504be)))) (q (q (ReplayFast.packedGroup 6 0x25ac26e89ff135624cc1df879507420c0c24e83630f3213b429884cf0976130c54083f506562642155c79711021e7a061c603114619f418c401f866a007c04380630f2e1e4c37b86bd0f121e3c3b688830b120aa415582ad10720a0c39a83250f3205cc0bd849b0a56189c30e813101ba030c06b435d8a16212a19ac063048608ac3b6401f80c6007c040c8390ed9007e03187970f26021c00f80810dee26ac3ce816d0d7a1e2411e876d0b120a0c4d485cb0e6a21bc2368503141a074c06e8799037600740b9849b0d3209f2040c7970f3a05b435e8789127a0eec1df8859047a14ec01085cb08921db4141873510de140c50681d30f3206ec0b9827d109a18c420e4047877e11d406e808106ba0cd41c780470c2e19f224dc235093627f21c9c1730725007e03180870dee1e5c00f879282f30c443d2401f8d7a1e244958243111214f42a1822d045e236c45b83bd089211b406e80d7003e05e232cc4e315a5195652280da8c771e941d785448c27138c4a582410822275220ec3a5074e03c2187c84d0d0e10720c8c30f077d025621f850b0b71018e4cf8095010e064403187e30f621b6440b83338482252c2a1822d045e104420c8247077a1fcc010849d0f4a251433a863b09c605f2031c33315261f043748063082624f2199cacd0e19064604a8b1a81cf077c472883a8177150c116822f126a14ac3098046812b039c04380950a5a02ec0c8899f0826170c031c13301ba0754120890b0542018c19945c3810e09c648186f48323240c3bc893d0177021c296809501762c54205827f010e104c20686f5114e04cc06e803f0b861dfc0c8824905422b44444827105aa063c51545c38a1226b2199c543045a08bc1de801f0a5625143138663062a0cd4199847316aa268a0c8c133138e242c06e80631426090c0b98655054a26cc1de8191093629142e185448cab090c0b98a130266271c48580dd11ca064429d8a6d1365064649a83bd008e126c30985450b0a19e2031c543045a08bc49a83bd062214ac3098627008e018c061c9b7148902ee13f8289010e025406182a115a202ec09986f4817706444f480ba8187021c0c8827f0dea1de409980dd1216216449583bb08ea007448c83bf13660d74061833502e6189c33283148c1b00740b989b28ac3161c22185ca8a5b0bdc17983bd0f510256018890b0d51021e04380950ed608a42968240869f05bc295834f0c3914b63d084bd84fe1e1a248c0a301521a0a223c2d30106078c4da897c87d70a84145875507d62b42043c095010e1d843cb82a10db21f8c06a875515a204ec1f5c2d105a6077c041810312f90f060bb8a6a84c318343114087810e210c1304087810e02ac59043758a5a16d21a8c1771319098604a808701561c4a043c095010e09843ae879310020a2c3354261810e09841f5418580b206145374261959a07ee4818784810f2b2c043885515ce1af43c4878f01aa1ce43aa81fb088a2d5445b80bd0b9a232c258858503da1e343cd83c1097a25e43cc864706a2097e0ae819883f71d5439c80d5130207ec39a82290d7a1e243c7859b0e2e0c943cc8a1314360e9c42c89fd1112090424d85450b121614148865912f107ee114815d048502ee16a80bb08e906462248b428177077c2b0408790aa0a8404a8ad1010e2a0c5a082a106760f7c222869704c2111c5aa85cd026a0c7c0f6825e810f215450880b315a20a841ef80bb01aa0f0c0c885470a9a159c3d383d3129216242c284410b9a07b433780870ede0cec4bc865509220b541ba820483230f0c42a82a10176035457581fb0cde021c2058b0b1692156c2bd87a6810f0a8419d8ad114220f7c4f3885913f6030450d862b0322060c09a82d5010e11d2337c66f11112bae42a894911090986150844504c22d542e688db0962093205dc0bb15971e4c4cfc9030ef102ee4cf885501762b2c1f7879516aa232c573c2a90ed92b2e35e87890f1e08a406a83c307ca1e341218a0d0f320c240b9817b13fa286c28c876c94df21bc0ec4a1b8c1a181c295862b018201a403189fb14de16144bc4a0d8e2e0c9628489ad085610fc4258591169a21b205dc32507de0cbc42a82a1045223e4541833b098e22243378b410d2e0984223813501750c961f283c310aa267c06a81fb111219bc1928a0992061dca192cad11422071c06a89c1064a0e9c1de830905fd19be0bd82fe864b0a84192833b86fe0df42e6432585420f7c192806900c6112409689fb14120b542c282050caa25e2192c0c10c4e18ac314852b0cde06440c983250c16239419d41fb95a228441508509111205741ef89ad081621644fd83bf018200840fd8626935b2d342db499f90aa244c4a489809197111439c85cd0962232a4c7c17711112606114824105061db24a4c2891085244e39a888592061cca435c747097e1d2242ac0950ea2240c3a747a792921d523c8c7a70b951dde3e0857d135d1a5e22282a1141214f429d85850b0e093422383c70b9a11cc0f684b10717125431286a10716180a28ac35f0a2919ae2be82a1129e2d9c504462d87460e9c060460f81920f422e0c4f310f11586043883a8a2b1a5c27744a3884e2b9a248c12d0eed0f7e018803304a50f062388b6508dd0dd6041862c86a30c2425288b309460d9420685390922124c56586750b9207b4320819884c3) (ReplayFast.packedGroup 6 0x5ac2b242a589d616aa0dfc1bf146d060e22686370666126c235818305a20b4c0418129054a1ba43e0831904020c9415642a58666060c169812905a2020c22686370afa253c47385c9082210640f184cf0fbd060e15282a303060c66226863706661ba43e082470482237c0108643146a07340e5c31905ad060e15182a5089a18dc199894f082210640c184e30c720ccc47382d70396091a0c1c33311ce253c20c84110afa0a8c152844d0c6e126c23585c1025e27044d287df039a060c26884cf0d1e171c22783a310ea1514321c643048d170622686370b8118e609787de8c6f26c42be87f08b830ccc16b80dd00fe273c4bb444d8666126c223c90307d71e0c38a8205048e1ccc0bb8998855b172415685ca840b10dc10243b58372132402942ad93760ab219dc309089a299a199c49b059a232c590829b914e10dc13f8783040b17c445f406980460ccc2358069040a26dc2c48a1880d3008c199846b040a0b4419d820100d21ef43728659064a172a102c29b1431056e0ba824682071c2c034c4c500470b340118b1500461c841998069086e11ac081873f0ffe236445f410380461fec36887dd02b60ccc23589a280d3008c1668b19004620042be815b066611ac4db80231002225c3fd402382b60ccc235802300d21d8c40e87270206207c2f88437117e1d14144863682070a2c1f5406980d20ccc2e0828902720ed4102406980d2056c199846b0c720f7c19d82d105a6020c22381030a7a250c4be463980d2056c199846b0c6f0f7c19d82d3020623122e0c0690b7f232c421444d8b420efa1f5c46b07d5111e04185c9136a078c31c43eb8afa0f7c19d89470b9227a4168406982b6008c03483330ece1c4c1f58775076a1d5a1f5c7690ea61ad43ac82cd15921132034c3330de61c2c03485f10dde10dc45f86f105120f02034c6ff0d5211ac1f5870c8047056c199846b088e008c36e87b50fca20742f88727086e22fc3a28289118a0b4c19289b480472754223815b0666008c1da806905120816264820480d316fc03482048b7f0b4419d846b02ee080411f88db0cb2132436443b58be20e061848a6709ba16dc20583be840b17c438e83810e7501a61ca83ed0be20b4416981ff024e22ac24584230882173428885c10a6d008e0ad8333088e27542cd846b0f7a1b940118823027220f426087d7061201a209cc27f0f0501a616882d314aa020c0b9817b02ee251431b864f027201a4102402386661cac0a5826d0f7a0cec235802300a2228405980cb10160e8c471832512f21982011c4ad04da0ccc2de82cd0fae0cac2df880b0af20f8c065890f14f6223401183b493ab111c0ad833308d61aa437f87070e1617c43778437117e1bc414489a382ee2314169823f0a7a26d2223c15b088e1b743da87e51346207a223c15b066611ac1668b1b06760b444ea86e90f0a162422385c893d3078c32c49d58afa0a2c44b89b78b920b4416981e3010626d431cc2050c7204e24d9c4c90fb1268e145844c8d87004400486c282b70a6c0ad8778915b13243ab415b82b60a6c19989ad0efe1e0c2f88715086e22fc3ba8733114e268c3b947d389921f4a3bac5f111590f5e1448aae82b7056c199c5bd059a021c24d870282b7056c32584c90665056e14d877f1196056c14d877905460a9414d8293135a1dd43b786b90ee61e14184857d129e28042d2841909be2184483807b11c21dec18e80cb04da0f5c54b49ad85361bd24d1c30902ee2952329c24d049e06540c9865293230b4c1688129017526062228a2492f3144c2e44977854a0a8c41d40938126035a251c591094502861ec80a108112376473894f06ca0fdc4fb485f91be0c2c30946a181721a823c8c5890f221462350ca3f124d18ae1d483c686ef0e4428283768703140c1c045bf863e16fc315465d806a00cc25b44d584622b0c46e85c903da135432e84950c8e1a823b5c3e106551a5e00780191391040e08189b50a7a093a32ec2310b121a5c561410b8216042446d824e8cb30b4c16880830ed50a360ba828c8177080405d4613851e184a28ac5730cb90d3e2c7885e851b0a241a740c393d2030a05dc28d0cb100be01780ba864b15f4192438b86fe0e2a1bcc3790a2925ae17c89f288c715cc23142e185c22ba2103c013040d1976136865c929315dc59c46af8bda1aba48dc03512ed242e2c78b0890bf15a442f43d787c60f5a251c42f094523ee2818aa089fb13ec27e48e5809a06e241ec22f04811a4e01c80cf00f10cce41486e50fda1ef41458332889b15f42e4849b08d6113416881e30d2511364a78411083215f44a385c905a20b4c22681e30cb220f2465c2cd16350c962c285870a760c92451c0a30035220e2bc88fa898704a426148558a0e1cf23f7c017001e2bf23d8c5910b261c7a3b5c10712f9073609481cc8d2f09e40af81988cfb0bcc17c849e8c8700843d2462b891e0c7c1d182490a8a19f44978a75045a18ac32181968b7f14e42df87ee8cfb0e8c12487ef0a8a254c2268b508b7f16fc259466f85ea0be4259466b87462b6230bc4c90df918262bb891a898704bc30e449b8b7a0b341db801e871f00841df433589be168a192c60912610c6603f80dc855b078c41d42ab887e018e28085b6803f021c0318793003e1e7c155879d02da1e5c3c9841512960a3c2be87890f1e)) (q (ReplayFast.packedGroup 6 0x1c0f28ac7025204ba0f2c02f03c9077e0ef82d084f713243ea4129920e22b2017c27b07d6205413d81db025220a42b3881d0a9a15242a3845b0bce230c592851103fa0a941f0844d10e600bc3498397159e24f2152c2410a8624d4427402f800e0ddc059803902421d5403c876500f600ba13dc3eb04f6076c09488170ace20442f2893d0816091c0bb88bf0e8509ee09481db0a92151c003845b0bd62bfc52385dd06ee144428f8121016600e403c807b0eaa09ec5ab802f8cde090412380d902f600ba13dc45b0a92151c2f589f5025e07ec2b3837c825f1da42b387628253076c00383b70b3615b424b844f04820b440de822d045e04a409782a5048e269446f852d04f5113e05d844f02f90dde2a6854706ed113e0ed854d0a92151c22d8aff06ee076c2a485eb148e147c2a3845b13ea1a4c0de81270f92102c44a860086fb291c28f845b0bd61c9c36f883308c60df43e48425165d11362a6854712dd0c962b982c506490dde1bb83d8873f12fc19543778ed60f4a0edc00703b60ddc1cf441d92060fac3be439f8306076c4188a73127903c60788766822f15c4461845b073e045c59281fd058d0fee114822b0e9d0e7e2b888c308b616344228b250912149c1cf40a187661184050439f86d60e7a1bbc1d513990d164b087e709e62072185c117058d076e321817d0176001c1db81db04820b4429e822d045e0b4c094812f048e269446f852d0b4a0a94010849d0bf9076e25f83b703b60cbc120894b0a7a08b41178419048e269446f852d06150cce2f5867284a7001c169812704a60ccc17988750f590cce00382d3024e094c197865b0a62252c20c82410a7a08b4117824711be0c2e2d28021093a19a2129c5eb072a116c58241db83b6094c3eb800705a604bc09482d10482290c116822f11be091c4d282a504f700842fe41db876e03540ed83c307e217ac003894b05a6102c093848708820904518822b16b21e020edc00703b6202436a87e10f5a1f3c12082d10a820b4c46f8129025e29641858a3483b7001c12982d30252076a129c2f311bd076e22d85eb000e0b4c4a5812708161f2413d81db0d9a094a13dc5eb005a094e1628463048208ac19941db800e0b4c097812705a2116c2f5832b0ae6252c205841108321f242448991072220ec0ed869307b2158c2ad83b3148e146c27540f1958e202a05dc44f02be03c413d8007072a17ac16982d1024e04a40ff88430ea61ad43ac894b11be02ec20583030e62276c1bb897108ae1d6a0afc8430ecd03c62358007030617ac07881e504a612ec16982d1140204a4097815f0eae290c3b140f181e209ee421871284a7001c1db80d507e207940de812704a609ec563875684f70e8c18f8a31088220d42434253958e1d920f2c8430ebd03c61e180f0837b001c16940f18bd6116c0de81e50af6165c2ca85cf01e21adc3ad8abd0cc103c600380f114be23c41be41e5837a116c16684e3148e03c428d851f0d6e0b1c419811d06fa18dc3ad41bd91821134078833282bf0f0c5a980b90d420b2c129837b08a2077c33f40f18b06001c11889d107be093c12682a704f609e407882d11402169405a81e502be0d140de40f18462001c127824d054e0b4c16880b503be04bc26186030c5e162c13d80f1083a0fec1dd466186fa0e4404585368c6f0ecc53e41bd839206f2271c007059a1dec1f5877d05a6049c3c185eb148e138c46081fd023a21144a644e38ae2116c2ec87150a360df43008b070f6d0fae00381d4854b280415284e3040219da1bec43513bd02ee1528a010175001e00381831209001e003837d02660b3c120822b07d61df21bec637000e0df413f89190816229c3c1864f8bca22fa1bec37d0c6d18f6481878286fb210c298863d06f60df451846378306001c41882930c6e0b3c32788c30cb70904115877a8c9f0a4c00381830c6e0b3c099812f02521b643f182410a8208a411588f503de07ac25a88131136205231bc6370c9e09fc3bd464f8c6e1f8436a88430c7918de0c1800710620a4c31b864f051209fc3c185710bca17742ed844108c2146c238887914c5193e31b8843139e271c31e46378526060c0038831118618dc09d82490526060c003883111861f8c36c863d830618f231bc2930306001c41888c30c6d001e46580070c87090411587848c7b090416b822b03c2041452e80dc8c731da414a87848c6f1df414a87608c270254275c35909d517062f38ac08a530e941dd44eb802e1a5a209c5e50a52176a15bc72d086a205a0c8c4130321001e0c182cd0b36001c43f88390306001c3c3417d95260a2c035c24104561df2003c28b09d609240c183b70482252c29e822b045a08bc20c8247020a269429688df0b4a008424e852b000e251432d863d0cc60adc18a806b10be05f2298c3c316a5041608289d289d70a2c275844f9086113a275c29310861d643a986b50482252c29e822d045e102c20884190e26091c46f85a502da0084181849d09ba184c0b887630ece1cc426685310bd60ddc443875a889f2a4c3b042ad8fc20ab2199ca5f06661c52226c5950b2e1d6c38983338bd6116c2ef844d0a3a00e4199444d872210d42ef84890a3e20ca199c45b0aa2156c45e8ab6864b17ac2ee85db08be2bda027c20f009d0c663f18133138d0ab63d686d510c10a9620c82a482d7) (q (ReplayFast.packedGroup 6 0x105434886eb029210863538087012a004c008800910860a24340864f0dcd0d4601e8039123225fc23842c98026002400880ab0d2109ee26286de839f045436f409584f6004c0088009012a240c35340958d6e025413d85730dda162401c803b039e097414986e7059215e436b88b70db608842e742c9802600240088690844f15442a385f310ed08161418240812b09ec10283510d6e00ec00980090072004416482830d021a4413482630a9e157411380950b6a2a6c2158358872710f445785b71522164c2858358859320e413d42678b6a089e2f986e6840b1adc03b80750076004c004803900221a9c10285bd0592099c1138b1704810816009801100121a9c13d86b7007600dc01c820504ba0a4c58b82d1145623aa102c351002600240088683040a179437342058026002400886a70d6e0e4c352800704090e4e009801100120d445728690870b0a0441c43518dd624b413dc07700ea01bc4a64069800e01a2102c26d0d55073e13486b6823f027408f402f8cfe2d5c3cd827b102600bc2fa8548805f00bc5ab879b04de09ec409815705de084c3a382830f0100be017879b039e081441241cf90462c443c0802f0f360a2c1c9827b0fd21ee411584eb047d00be411827b1026073c1c2802e839f0e4c3fe827b0a62204a017c27b102617dc555827b10260e4c3fe85f7005e209c3718293039e0f6c24688f3090e0e6c22a89690d3a1d943c08aa90b12152426a41cf901214841498709158e1632017c27b102617dc1c987fd0e12073c14982bd07f61d9401789271011073e13d881306a2073c1c2c1510e510d4613d881307261ff4371842f085a10842a4869d0a362a9c1c284dd09e213d440d83510e8d073e13d88130dc6073a0dbc1b7011d0e4e1c98825125a1e0219dc33b14850e4e13d88130e12001c3cd85f50726159c339867e87270e4c38480070f36148440d88230f8e1d1c0bb88890b1b09a43b2439384f6204c38480070f3617d43f487b90dc2102c21984230d3a13342c6881b12560efc294885902f60e4a2c6c27b1026159c30045218f02208c29088250cee09ec2a483b70fd21ee412284eb16211486290879b040b208c3c0827b102623ac3948205098a196a290c67704f6204c2c6867f0a9215a421785208d1f24e443e46778cee1ff233fc8390f01163613d858c8cef1c24003879b104609ec40982210b9e1ca2339c27b1026180429043e580a2032c1f2887d028119c62b9858f057a17a42ee40e58282039443e466f91be198e01082468bcf039c33a43e587ca2592290c5b50b6e179c3c0850b05061d1a13dc82304f6198c2908b110f020a141418729104a1d1c45f840b087a22cc3fe45218a42210c3b246638a421d945ab879b0be617b441288270afa198c3c082a909a9198e5ab879b0be61522290cb570f362c443f487b90dc2198c2f985ed104a209c2be85210cd320f454280e7048d198e5ab879b0e521b8c50e455384d208842f685530ae619c40a08abb0a2919862b4885a8cb71d1c0bb881a80ff091c09980d701ba0b4c16b810d00fe0074578463782da08fa317c5e5113918362c0840f0b45180e2c488628c0310cc21185e7151a1a72083c0b701ae0414083882e8bcf164c2c8869c8b9f05444c545c1841a0b9a2c6c8130bee208a2c5c2ef05d20aec1a4421984da08dc0cd88e50a290716104807900ae071410c45498a422092298c4310e51148614287808a1f039c551441d863e1072275c583045624ec53485a506ca106c24c80eb87f21512070c0eb01c20f5208fc407023d138e11585890a890306128824d021a0302261c5950a4112f64ba872c86bb0d7439a446393721692228c58913d9113e2ed81f909b511362208a4081b7010c09880da86bb13e41ae44478eda2c6c423441d81721a845148b2d0799101600f87a0830b071c0c243358afe0cd21f5c57d128e172446e82d086fb11141e643778b6a109c59d43338be60db2192c43d0e2d0c664df8ae485ab10f445785b70b262b12152c34d06ae143a13cc3c9078e02f448d4207815e029c35341dd8336081a08ac4c50dcd034e08a80d28393160c13c89f905a216940ee81c910750a6e087875484a70d8424f421586fe231c28b402f88b615c401789f510ae0ccc1cf41e58472255a006c073042a00320edc0b308820f320c1c6750b0228ea0bec58f15f5045e2738840805f0f6c50540078306001c25e802e81cf05ec5294007805e0b34590817d005e001c099829b0275001e017827f005e05f414d88a7000e09240c188310efa1e0c2f288bf01ae21b4205877f12560eec4fd860d01b9001e0c1817d106200bc16680e70266001c09d85e7086e045c2db4007805e001c13f874f0ef60fec49340e7805e09fc0be802f114e071c073856705361df43c1877f07f6179445f8a130816011a073c9cf000e0b540c1817d106217040ed83190eaa037439c80b701cd076e3b3890b0bca293a0dec729097e1caa0bec8cb005d04a64ee887909e61d22078c5e510ed00be0178183048208ac3c340bb880a1192017c02f048208ac3c1402f883a076c1db802f092e111c2b6402f83b600bc2b382fe805f07ec07880bb005e076c2a483b701aa166c0be894b04a615b40de85eb08160fc4093848709761ebc220832514621b8c18f86ca81e300bc32d40bb805e001c07881db0176) (ReplayFast.packedGroup 6 0x164c2d687b7042e058e02d891f03ae058c05780a704e9111e0998289138e273c03f4087810e111c13884cb05ee0be43e284d589c61dba265c06b088e04cc4e389cf051601fa223c59b0f422c6c3c7806b0f1215f435e8ab1107a253c473840f06ca111c3ce84c114d2256a260c5e709d9111e2cd844686ab17b41aa40e382820674071887c83ef061c0e981f70372131c02943d1948613ac475406b933a01aa01ec51100790d561aa82e702a60bc2135c26b07a112e60f78516895b09bc0a482ec878329c403c436d851e0f0209dc03b0bb101ae40b806b02761e5c1b684ad0b26109c25c88110e8605dc21385930ad220544e184bf8b6212ee26e88e9002512e63cb881513862792256c13b00d6205c3cb89c3102a12b44578724895b1644580850115121c92251c14101d90db6035881702760db224dcac30a32066405a89c486db1e5c40a85690be6140c3e384a30b6504ee0358817102a04ec3a182b50ef904ee3928503027619842c985910efa2c04115863711f901ae035836d02761e5a209ca6312550db63fc8413102e20541b6876106a21c921b6c88902da0db440881770e861f1c20583bf09920c243e8422584de088411282e7057205021d4c2bd0751089613582e905de089419344698ace2a32209c8170826270c3cb42df84de0b7c1638421818e0972209c7f9102e126c40c402f84da00ba1b3c2cd10de0d9a1f9c2850f05087e10f85e087cb102c4c94009801227c21eec0090b150f4600483e481cb002407243a98012154a0e2c00903890e4e0048ada86fb00243c8404f8012013a08cc0090231068e00481a2828300240a042e180120b821b3c00914fd0d66004859886ab0024357421d80120872132c00904c90d4e0048a8686a3002450e434b8012293208ac0090229083e004820e869300244e443438012269a104c00904110bee00482fa86030024180433180120d4a195c00906a90ca6004834a82d300240b44327801225a2045c00901150b1600482c485e30024452420b8012082a164c00911d9062e004818a80f3002403c42c780120d2215ac22b040909ee22489b508e109d65a286a684cf15e448780cb07c62d1a0e7c51f057e177a017c609005d068e4a4802e833f0ca4017413786ce00ba08dc89b005d04560d1802e820f0c9c0174095833e00ba03ec56f005d01de2ba802e80eb1304017406f8aee00ba01ec4b9005d00ee28e802e807312b42344037895a132a016c4ad0655004e25f802e8023084c1754009806e004c004801110ce025401680b11206210c49686bf05061bac4488680806f004c004801110ce025401686911206210c49686bf05061bac34085f5072500b60098011001200e435286cf00ee01d4037802d0dd6105449d894c805b002400880130d2200dc009801100121a9c04a802d010e22240b6884305121a04373858f012a092403b80750c9e23f410b80f10bca10ac1ac854712e20b1c2094037805a09bc04a803b006e22240b6811a80730b24016c095045200b409b807c805b025401680390dce140c27d86b3131e1b7a01cc569020e1b5c1d880130012004437381cf00ea00f401c862f0b72154459b402d822a004c36181070dae01f41ee86cb122a0ec400480110d9e1b14366802d0dd6099c11f8275056a1674558827a856b00f4009800900720044238894f08821a0c2b883d884f71b9c04a883d076e1b14366802d082e103c2ce86690dbe13b425d84d1099e00bc2a2861f096a064c3034275907a1b14366802d0c1a16942d5857f082e1b9c33a80e704f5099e35d86ea839f10f434840a18ae2028208dc11b0371045603e8115026f22641fa411b84421b9a08ac0130d86002400886cf0d2204cc0958131024e046c04a86c50d9a045436f8a130ca61b8c25f86e68237025400988430d7e0024008829302360abc341834f0dd60a3c3408213039e0baa08dc09500ee01d4037811b0dda0aa44a6411b8d7e1b3401685bd069e0ad414286ea820f01f41e1889907e503860988654813323a4010849e80fb04dc04a801301c21b0c00480110d9e1b3401680b10452210c44482670b7a046c36b80b9020e2b1c12880d901ae07ac0ae807d003a04cc15a82f104ea0eac04c411b8ae2046a133c13700260384361800900221b3c376826706861b5a08dc03d0026002401c801102360f5455f86a484cf025456380b9045209440f586c5005a11141be82b110ba11bc1e481310a760ea450284b10dc60e2c48d833109a61b9c25d86de839f17b4373413780260384361800900221b3c09b81cf0dad04de01e8039026e151c2a683d4826f102c009800900221b3c1a186a5000e105435f86eb026e2be42a88266868700f401c83d10882025403b807500de046c2b886ed0c0625320e7c0950026002400880b9020e036406b807d08da0f244178543075609440f58889003a0574178413780ea00f401c85550ab624fc2f485b481c3004c00480110d9e00dc01c82c90d4a073c07680e108161054375826f0841038600482c9002200dc01c81cf01da004c35280d50d9e00f4366802d06a224641dd89310dae0e841e880e1088215c423786ed010a126c4da8a17026d073e009801100120b2435286cf007a00dc01c812709aa11c423a844107120f4436b896d06060d0c3658309039d1356009801100120b2435286cf0816))))) (q (q (q (ReplayFast.packedGroup 6 0x50e0aa814300f10a6614482988617001c1db883105f6008a14cc8eb053205bc42682010a39097e00383b7004601a412f8497051227642d9421f8ad2087a150c54703fb17642ee82c503fa0c2a101c5470bb90806101820106dd097e2b485670045092e23c8477072a0fc2092c34d072211e4092846483432b7c2434045808a0aa402081a10496052438a424b808a0a8457341a1845204ec1208b1b008a010409d82930b7a09bc070846b05d103861378aac8083092c2228a81049208a4467813b0eee011415488890dea02e4020815d0719010622283c9075603840d080d909960104295424b849208a4467813b008a0abc15884450e1a02e4070838d07920f34036853b0c8a2814258825f1111068622280b901c20f34222824b055e0ac448d83230962068219ec20d028104ee02282a90276295a128c02501fd0216042847082770114222813b0172092c1e483cd04a214ec2588a048497150c12583c8834306841284323888a14fc19183c683430f140d043238a7212bc50242798dea1db43c18715044217cc524413b808a0aa415082930dea1db43c182210be612b438a40bd89f616e2022c981088a0f0c1ef8b63105e22dc2e688db017a14ec2c38585049a0f1c0f684b1071611bc09d848300da09e429886110c8a0d8419e80450006066209dc445116e161c1ef83c316c617342c2882f017a236c12681ed0a760f1c258838b08de04ec522833d06c21892042c08508dd04ee22288b70b9a14ec2c283c7064619b409d45e785aa055c176414584d2270c1ee85e7028a16ee16382e688c709a4110846305aa0b9a231c2d50bcd021e23184df047e2954517808689a7007c269891d0b762b942db85b31006102c2b388b31041134e48e84dd09f6140c410874d02ee2b9456a880289a3007c23d421589a2133c511410f863e123c184866b12a6249425988e1021e07b426982148bf720f450085a712aa16ac469857f06c608fc55c84c08bf315a410b85b08bef0a7416845f58b1208c4326884d13d618c43dd45f1841e14da1f0c14f00f10e5e1f0839688ff108c1bf871a872f0e542028397039e11fc03545ef80f615422f5c57908460ffc1d9840107b2032c1fa45e7864e05641ee45cf85ce0ba40a282c68b870b041634299853228522ccc405079d082e10585368b1b05140ac80788b170bec4f24577883e122c3424575873601aa2b7c39b0a6d156628284f50e35154e2b884050bb913e641e80e682771a6c24a407d80fa04ea044c08903710c4e18986670901070e0e184f903a5060e4ac85b2810f021c0c144c1810e13021e8c08707a101fe043807e8393021c0e44171810e05c22a8c0870ca5073604381cc8a9f021c32c428d810e0a322a4c087107514c60438a2c8a43021c4b542dd810e0b7228ec0871529145e0438a8489db021c51d44eb810e2682265c08713ad12ae0438860891b021c276441b810e106a1a3c087068d122e04385fe8913021c33c4487810e19ea242c0870c3901b6043806c8907021c30d4481810e19d21b7c0870c150cce04386fa862f021c31043038722116a17dc2fb0456286217dc2fb02da090a17dc4810ab2159c181833305f6141c1b788b10f060a0c3a442fb8b2616442ac8567002e006400787b705f60a0c25585090e790c0e2c985910ab2159c24b8303002e006400782fb0fce12aa181c5590ace141c2558303062e09042a1822b077a1de2240c4c50f3a131418b89010ffe04e609c806888771fac42543178b22164c18b8559092e1f9c3b88029098a06043958871014e0ca2201c403087511fe0a28078872f0e5c0ac806a88bf0e6c178408d88ee023422f4393880a176210fc2170b690026166800881c70b341c9407184de038a027c071009d054e0a9821e87bb09a41ee447d8b36232a0e7c5ed039d007e2f9801e88d711ac2fc43ef88d60fba1fac46b07e911ee23585fa873b11ac1ce446788d6119a196c46b065901ae245806a88f312240354477890e01aa22fc48500d5116e246806a82ab0554035415982b201aa09fc13f00d5050e0a1806a828b0514035445588aa01aa212c42500d5108e211806a88b311fc035415782ae01aa1edc3db00d50f8e1f1806a87c30f8403543ed87da01aa22bc47b00d5111e23e806a886f120c035439b873601aa21ac48100d50e5e1cb806a872b0e54035443388f201aa218c45f00d510be22c806a885b115c035440588b601aa1c8c39100d50fa6216806a87cf10d4035437f886601aa1bdc5eb00d50dd6218806a8297052c035414f829e01aa1aec43700d50c9623b806a85ab17dc035427587d201aa10bc42f00d5081e2f8806a83ff17bc035415182a201aa0b1c3e700d5007e2f285f1003d021e3f68013010e123c3f284c50fd9021e1bd837f096502063de86e50fda2ac200fc087003e1e7c2028325003e021c3cf84050ad20dd4040801f080a021c3cf859313c62c843b6820705061cd41ae816305aa085c2fd4081803e02020ebc10514d9007e00f872f00d6170c099801f15c61c5200fc087003e01ac2e18133105a2b8c3c2401f8b86001c0358133003e200c2b4843d03ae1d3457285fb16921e1c28185910b2609fc3fa82d703fe058a0ebc5c3003e1f14223806a803f01ac2e1813315c6007c3b78446803f007c21e856900d6170c0998ae3110a18cc5a485fb0b22) (ReplayFast.packedGroup 6 0x2c05686f10176097405980d7024e0b94174814505c22d7a05dc913013e0b9c17481f1069502b6012891280171cfc056800b10f61d3448987330b120c9c15d82b9052603343a482c9003e02ec45b85cb10d61d04220802d076215e41ec82550e220d2c17740bb803e085c2c6839b01be116c1ed80bb01a5037e10b858d073611e2069c8af0e210336496874a8017002c3a58749003e244c1a8871080171d24056874d12261cfc16680cd004a21bc134801310f61cec06f8741063e034c4b9892f092e0b540c7800a81bf244c134857903ca23fc34080af0e21034e39b831f042a0cdc246844b0c550336056874d0b36239c53c8732815b1d24056873e819717b40e7858d08f102b605680c58e6629e441c40ad922617b415e85bd0b1e19c408d888b0a22146c0568745091e032c230874114460312065c56902521cf421c85b0818f0c8405ec4b3017a12da062c4c90e7502f60f68196815b1d3400f84fb0ad62a7c39e40a5847e29544c6822d045e198c402409f803e1d2204ac37b0aa5022617d85b30b6a10ac27b885480e3025c05c83ae80bf0b542c682ec809f0e64027404d830e02245474015899a05c2005c26904ba0bb40698159001600540c683b4809310bc23c402b885a108c23c4029805200ac02640298052032c2bc804904da223402f883910cd017e0548b6f009b0094014826d0af2032c4468b4b004a028c38b404b8ace0bec05e4049809209b42bc80cb111a009445d8b20809309fc13685790196223458f80a316b500de268825e8053202c0248741006e00a459e8722805305fc0144049901613243e780130092201c0258037004a1e54014816d11d61dea025c04b00e21fda025c17715390126012802f0f2900de0128795006e1c8c40780250f2a035424b80398156008a01bc807005f131431e402b81462dba014c2370432088c28a4027804a28243c64025812a0094017826d015a0294013826b019615e444187b3005a027c12e888d0ac60f6401483e3057a0cc42334027815a09b405282c700be0094013809f01660314015803700520cc435183a315ae24cc34186c70bd2038201bc0ad04da029416380370992017c0158027013e02cc06f82e5057a20ac56b880a806f00940c0805f0056009c04f80b3005e05b401b83a90072254c56b87da8073201c46b87ce8057009c056826d014a0b1c012802f02ae00ac0c08039006e0ea407685e705aa11941ff83270736116a01cc02b0992012401c880a8093055c1ee403980be0e8c2648025030200bc0b689c303fe012c247882b09c61e0a015c025004e00a404f80c5005e017c0b686a300561a3454e80388057017c0128029018a02cc01784c712c60e0a013c0490056009c051872a8093017c1db80c68057017c1db80c7004a060407280ad04da0294163802f006e0fb41728293057a0134405402781ca02b413680a5058e017c1db802f004a01240158189004e0d041f7839b006d012635180ad00be00bc02480b312a60c7c01c40498d4609b412e8293057a1a0c433899b08c6006a013c0270091031e23184c907dd02b60d38024814b0aec210405f80be132419180a4813f09b404f40a58c96017e01281a7106e02940568029004a069c0d7802f04da1a940b2817f0302220c01b87f70752200c4b981570bce0b5419383510736017c0a940ad805e09b411c80c50f6623243fb880312e6118c3ff40a5814a02b406680c70d060ea400d40e18ae60af41d4826d09b20bb41968156818f00bc012817f030200dc1d4874d018e2082066c0ad014a00bc0168a65106e009406686a302fe06043a08037100e143440685f306a21c8a066c5bd014a00bc0168a65004a06bc13680cd02ae09d452d80ab01c20cc4232801b01db055c2f382d50aea0c9a070c157004a06bc017826d02fe060401b85e705aa0c9c1cd896708b503360a3802e818f089448b8117105902b60148024813f21f42514095836a0092038c0a5015a1a8a02fc05f06e60492037c05107da03b2026c82b13361e0a012c02507ba0cf4038403986560cc41948383099221c2012c039033a009413680c7058e050412c82e4804b009401c819d028209b40d6403984da0b7c03881b9009a00ae19382e4804b0394136802b05aa10d40b382e5064e01342f081b903360094451872a8057059c01c802f022a00b4072806f04da0b9419382bb057a013423581b90336096c01b82fb0ace00ac1a4809f0aca129c25488d1014a0fbc2f58266805700ac0128049073a0dac1b488d08073045401780e500de09b411080e106aa17cc19382bb009a06e40cd825b098a14d42f08025007200b45328094807300b41f7856d06b2027c066826706ae00e42014115899204540b3c1ab05bd0456135805101ca0b3413680d505ca06e414982bd033611ac4058115133609e208ac4910e5d025605286a3070625cc341406f84da01bc04a81b900e2095c17240958aae06ac132406f8aae01bc0d4826480df0134193826d00e20b92025c81f048a1dfa017c01304da01bc04a81a30f060e2c025802f022a098c14982bd009a031441581b90b121724288819f02ce00a4180404b834602541368239046e006c0258b288717025413688830f6608dc00d80a90e55021e2d384170b4a137c04384f909d90d7e1ed83b10ae2166219bc36306be0cda191c0ab0e55)) (q (ReplayFast.packedGroup 6 0x340b6804705ca0874149832705760ae42d785ad13ba266c02b81c51016074411b8579076605aa023c1270d1e0d2a010c00d00361c2c01080470ffe001c3ce806f03120d9a037c5bd122e07fc41484151252098a023c0510f060d3c41482b5059a0084006886f05ca0af41fd885280430084414863d0f3a0d2c0a8814d0f06160c040806e803b220420a80dd003a011a037c01b0c7a1e74106800d0f7a1b940058783050a091449d883f147a20f420b84dd0982061453481f71039008631e85bd001a1e744df834b057e0d4a006c01b0e1601441348767045201bc3ff8783132e20a400682db05c60d2c0a880210b1e02742db80ad0b6a20742a38243098617740bb887908821184165880a804320a411482cd0f7a1b944158241056a002c07981ab103900364cb88290f06014400d870b00de1ffc134876704521ef437282b50016090c006882b0a322b0c2288603016a057406985fd103a0074010813f119a0372006c78300a20ad40058997105217a40088051132e20a43c1801b00de1ffc134876704520bc4160809d015a003440e805704b2002a04ec7bd0dca102c1ae843f085621c4266814502562072006c5b7015a03fc04e80b101f2003415240a38816044a049c53b0b0a0ef43448021012501be1db805104d21d9c166801b0e161ef4372878300de022418c82130b120aa42e58451014619842c8859310e206cc48f40a3838e034c4ec406f8f0620a4142805104d2057a00dc01b04de014631e879c803702ac3ff863d0f3a05240128767045201bc13188290152028c00d825b105604ec120880b048605b413282930e72063c13381b901d201443c1828306fa002c2b1854d0aaa156c1d981c30c25099e31e818910dd099631e879d0f56002c0c4c2b50f0501be31e879d004a01bc41483f302bd01be31e879d004a052405587ff13860d7412d8a49015a16dc0c4886f103a1374037817715aa1f5a131cab901c7038c005425f8356002a12dc5e9028107b60f681ef0e710446088829a84af0744005425580521d4211cc3b107b615c420283d284471bbc05c87228083095412d800b008215a411182388083096c005870b04321bcc1548589020616f402082550be6140c2d9854d0f4e180c220825684b70864379825984620a0c0d2425782060fd410c86f30b7a010428c80b3067d095637787010e1617cc155403d958617240c7803c84732a6c1bb422584e21bda10cc70b04e21bdc2f98218844717cc385421986a21bba10bc32705cd083e118854482071c2c10382170b6e07e438781030dee1f1c00580ad0e0e05dc25d41f98b1e081c10b821909e6146c44e854b0a8e136c4fa85db03f210c403c820f0add086610b82190437151c4854219840e163c10b82190bb214942db4219840e1104202842d08621c14598850100321c0c1d182190076132456c86fc84330e442f8421786ba1bba0e4c231052a0a041698ae10106072210ac6a90df2038437a420589ba140c420800a83e30c7c49041eb86f6101403e410383e2040c0f5870c83e3040c386857d0d521be40f289ad0a9e172a0f2c57d14ea0a8c1f5410383e21c0408185010e15040e081821703ca16da0f9c20713c907c638580e5020507ae14086f483cb081c38541bf89fe002a0dac8bf001500662b484390c5d003e00c800f002e0bf20d7c0070e0d06b638280070fed06ae17d886c835306a41bf82b683531efc1ae871e834f09bc0ab81ff05d9068e243865f0565067e50b8085090906761a1800a83370c7c503866a832f086c005418d858a17720c3c1f30bb5030e0428a1701850506137818702820afc2e0418985d20bbc4bd812103e601e20c3c2e90b860bba07dc22b01f60814005418189a61cba07dc2fb04d2084c0c38509137a2a3c07d821c82ff123c32e83b700d2043a0b3c443144d059609681350909054e20683b8828f07ac0cb413f85f60d744de40c5827e0f82020c70f00821c12044c00b01121e4c062875d028e0d42062c0c5028f17cc3ff40c5818a10ac21f871b028a1fec55a8778828b164423440c5845202b455987fa8113022400580c5056a051445c88ae828b0bec3bf40c5887a2ad40bb899509ba22e42db408980160ad43b6400b818a1c44044800b0e7d0226062871110f61cec44287350e9217cc04483810e89049654585b682031544009400b887a002a00ac173002903ce1548124812705c4243889f0c6a09dc049810101e504ae509824302e614a442c819102e10496114824f1426090c0c889ab016a05cc07381710cae161414885cb01a6172205bc12b056202da08cc357025104562be88e709be139411f894f09f21264075848082272164295838f1111042e114838d0e720434242836f0c9214ac07381be816f02dc0858449022503b61ca806a8047001c01140e5840e087a044c567011103862c18285010d033620785a10199037e19a85a309ca121a066c57d1326105c290854509422c8c311409f8c820dba005c5690016027c319400b93061d1406686f100161cc438887370d62240c39a834f0e9a114430180d3958607b428c80b50462284c153888902ba17d4289849a819b02ac38840bb8afe1604240400b922609a400540ad85f6292a005c00b015a244c193814d0e2102b648983dd12261ccc3a485f30199002e3888733122624b43a581190e9a) (q (ReplayFast.packedGroup 6 0xbac20380f501ee0c9c12580d1073e0f62024c02b02ae09bc015801b0846081c2db82ef059214cc024405d81fe094402e408b8036164c072402b840e006c2c9821f040e006c21181b5003201a4103801b0846162c04584dd0055022e103801b084616da015c02b01150236103835d0369022e3cc80230ff5006e00d805f040e0d74554401b8036081c2cd81a90b6d01ce0ab895e8037004c10287e68033069c00d84dd0042006421687e7005705dc4ca40198056006410380cb08be022a015c1a70846028200dc0190036081c0a0401b8032163c058820703f2023400d858d00561324039402b83f2023410380190036163401581a7014102362c78019034e081c1c8839b072a0bc408d8095011a10cc211819b0ce21fbc20e875a811b00641cd82f10b1e081c317808b0a8e10c41e040738196116c20283f0803708444c440198b1e081c00c801b016202341bf81ab0722250418180730316031420285110076050c264813f038a123c2de80ef0d7a1e4c087879481df288c0d6408d834e023421d40c58a3e061c29b40a18b3606a2039c01b0032163c1038072811b006c00c858f040e10b4211807388ee0234150862e8037006c010817700261374474801b8a0213ec00c81a70b1e081c597842d084611dc046821b03f900660d3858f040e0064216832513ca006c28080210142278200dc019064a081c2db4019834e163c103807d00320e441cd8395088e2794039801b07c603bc045821b0bb21444293851f0c5e01e42a6811d08122c0c0f88b2e81430f5c597408b8b1e17742ef85470a4e2272039c5730319006e103858f0032111c21b808b0a22006c039408b840e163c00c844713ca01f41ca802d0722069c045879910961e342478a2301421e52045c58f040e01f400c8395005a111c1c881a70fd6028400c82070b1e111c21b8073849614bc0584019840e069c2cd81890b1e006410385dd0bbe151c22c85251139006610381a7011601cc00c81c7018a11e200cc08b040e069c2cd8019000e040c0aa818988f200ac0d44019834e081c0c4801908fe16da0c4c08b00e6081c0d385010fd600ac062c0c500bd022e2c782070116087c565408b834e166c04584230351022e103808b000e040c082847881170b14149858f040e01f40d3876d0ea208c40c48799038e11e40fe808b0ae2174c29b879509ba249c08183ed12221e320e3c42306fe212a0c4c1a70b1e081c0f981ab0311069e2c782070a3613cc0d38182838b06e43c641a789e6146c10384310be210c4279858f040e10cc1cd862f00f2152c2a3844e8337108c1bf8b028317081c280837f0a6e0c0c4a08187031502ae055805e81130a24044805e82cf004c006414b86ea017a082c14b00bd01a6082800c8017097c268800a80c7054402fc72b0e2a017c0cd872d0be601a4390856900c616cc2da84f30851018e0cd872d0be601a439085910f6210a4031405f8d5a1c644c3872700be1cbc076c2850456045202fc05f130e1c9c38c86ad0e2a03b40b1c2850277091427c81c081db261c393819b00d21c8439680ed0852059a076c58f00d21c842b4819b0bda261c3938ab50275017e0cd80690e42017c38980ed05260afc17887150b1a08c412780b302c608e4111416384ea09bc59940ed8336088402f8713034e03b422084050e46088c1e684c9169e004a076c19b0bda261c39380690e42073c2ef858d0a2200ec49081c50e462d3c0b180ec80bf066c0e38573057a09a402f8abb0585071e110819a838b0d7c1cb802c814b13e405241bd893e16ac1b0841a83372dbc38b4181839a072a058c9cd0bf1007600e81270161042e1c8815e80d306f40858b21108622a40e2872d03021c4c0858717000e1bbc014871d02161c5c1db80690e5e1c4c2b981c50e5a0c2c0cd8541048107160858717070a1c52085c715021612f441c4181803e1caa085c9870e2a1cac393810b02cf2ad4069410b88161c9c39583bf061223ba036c27b03021584221816703de067c042806d0a560b7434f810b032612520c0c4810f4a09ec244819f098224ac3c54009851e0a1400481490de904160c0882d125a1e1a06ec45b08f211541f8404383c2037408280430a91070e41e850f0383145c55280ba803316f454f80190fd506e637e80070f99020e2478082835f05cc0bd848f0cba08bc3d2852b0ca21a6c31f81af01070b441698a59010629420d7c4b9028e12d20d5c5670a0e0dfc44e41898846212a09fc13f0ff5061609884ca82d70464291413f835e1e62044c1c70111002e09f800a82d3071c53c415f8416002a0a2c559001504ee54d800a80130024005412b844e002a008c011001503ee0ee800a81e303c400540f98c9e002a079c8fb001503a6104800a81a71f1c00540b182d2002a02bc057001502b60e0800a80b3016400540a98426002a02ec1c700b902763e5800a80b7016c00540818a16002a037c1d30015014e0ec800a809b13d400540478a0a002a010c5030015006e2b88392801b1cac02882cd001a265c414801b02a2270c1ae80ad05de1e0c40e8ab510dd006e3c1801b0e160084415899710520b3400687bd0dca011c3b38ac308a2180c0c7888902da20e4141800b10de034c0dc881d1396131c026818500a5011e1158243059a006c38580211056265c41480fb103a2ad4437800b06a2) (ReplayFast.packedGroup 6 0x183a034c069005e1c32034c49701820a4c0bc8925063e063c490851100d216fc3b4406980fe09b404a825d03b601a20bcc0290c7102be05786c682d7139c2c182870b5105360a6825682bf1f64264811a828b15a409985b4824302ac11241138ad216cc2db815b0b2210e421d40c1818203460178270818302ac011406b807a01ac29b83ff0226030201ec4c90032050400b803d09ba102c0a58178802f005c26e83e4802f13240a2400f802e003c0508081079e0f641f18109024210ec07580d0828b05142788371028200643df81bf02d60a1c30241458a4a0dc40a2815f02961fec030840b02222464403414582960dc40a2806102fa149408887cf081624643e6417d810a020c3f741458032102c26e814b02f213740c08309028a05f425041458a8221240a2418189ba102c50184a502fb05dc0a2c141028905e63ec881f10020c24501411181420204088416b88162a620b2c0f501e201e20afc08501062cba0adc5691441055e01585b682a709bc09c82ee825f04bc2db41518b1209f41fe85ca829f1e7400c879e80bf015c02f4137888202cc09b414d89ae014a091c6d302d616ca08cc3d5024604620a4c12f0056212a07fc149028211e2026c04d02bd017e07f805e8293053c02f414387ce017a0a0c42500bd04f609e805e80af015c02f40fd81fa017a02cc05900bd02be057805e827f053402f41398292017a099c43d00bd029e053805e80b7016c02f412f887e017a08ec5bd08f5046e2de846a823316f423341138b7a1192034c5e300d104462ec8068821b176c03441098bbe01a207cc43100d103de0ff806881eb0b0403440f1857e01a2077c46100d103ae15e806881cb175403440dd8ba201a2065c51f00d1031628d8068807700ec03440c18bae01a204cc5ed00d102362f28068810b165c03440838b2a01a2040c57100d101fe2b9806880fb09ec0cf405d891e026202ac2f30625012e1d28152807b125c01e40238046267a021c5550a8e10cc22b831a806f07a4428402f805e00da01cc42d00d100de01b83d70efe0ad401bc2ff008600e401b81fa8073240c17f80430f0a0bfc021803900be023431e403980d2017c003899f059a04cc57180390ad210f42688632807304cc4e7800b0f8201fa01bc007133e163c0258427007200da025c04b0fd6020421c80378ad200dc2d8404b823215a42d98037803e18f2005c8cb001600dc138800700ba18f201cc0210c7900de4cf80070066040a005c0d51196017c14482cd006e01a40058038806f232c13f805f051200dc0fa80f90f0500de2c881190cc2267c019801906ba04e440c85b68067267c051803700aa03ac02581770066279c3da840b01b900ce0188289107a056c041807d0e9d00c60188033071a1ad2041c22b119e0a62025c0eb00aa267c05180370616012c06580c501ca11c40428859025a030435a874f04fe03bc073865106de003414b8083002503be09780f100190306238812d10b211bc04280070452233c077866f01ea1ce414e816506de199431480e70182248c4b6835b062903d609680ef02ba044c0b2829d03bd03be00382cf07761ce43aa862d02ba044c31340e581ca028a062c99f006e03144f340eb80aa23ac444874e81cb267c0628036817f26ac121890902f2120202ac0a3009601544cf8007043200a45b0899f017e00da062c40b017f03e40064055933e001c10c8289017e015409682d3021a031205fcb1d00510156003821900aa0bd4518802880ab0a2441e815b000e0864124805502de14ac31380bf018b238c0144055851208fc11687a50a56186410082d705a204d40b281e700a901f6144829f00f9028e06581fa8097032c02581fa80fb29ac14680c50bed012e4818441133e017c185803700fa15cc006801f13ea177414986b90ede07d402581b50efe0a240ad81a505a60b443d2812d040101f6006899f006e0394481874f022208a403e88cf0e720a74051407d80660c2c01b8441003e01f408881950147222407580370b7a0bdc1d283a3074e114c146868b014603e2075c03710860eec144840b01f100de18582cd006e01a2072c99f0616110402f80e50512003400f802101f203c403e81830a8e146c2ee8b130526064c39c40e5845a267c1858903088208fc0b7815d0e9e0934149800d003e080c07840dd82fa0032065c28b1126267a062ca770401019e08487c280cb0064006406186f601a2028c583045626ba021c28b00c21b043de805103aa04cc16b88f70992010c3d1406180a20a2c09989cf03850146028806104561dba030c051135e160c3b7405180c22a8c145853d0b4a234c1168a6911ee20f40bd89a50a1e0ccc1fb805100d207944a3818109d5014614582cd00a208a453485bd035e004a030c28b14d223dc41e8007059a08fc50980b10af614e429d857d0b0201a40de817309ca0ccc0288031006a018403280670cba07ac1e582ac816329a42d385a509ca1264075841a8143101403440958aba24da045c3450b650176044801f04fe2982024c22105aa01ca004c0d5001225d201ec34509fa20a2015c42b00bd006e2aa855f0b1200f200cc05f0032006c10384230056034c1a6815100920e5423c842f080e0b2402e82eb08c625ea024c2070036108c2c9802b0b6a15342a381510b6e012404580d3069a03741cd853300ba)))) (q (q (ReplayFast.packedGroup 6 0x9422e405f8f3e095400f8a6312d9013e01b8015000e008c006888f08ba09a4074801f02bd010600a80070b0a16240d04037802a001c011886f001a022c12482290062284c01b830911ae012c4fe816d02e6019426e805f009e14b4037884d0376195c0208a43016e024c148869913dd010600a800701161c3409580410de90196533808a809f0354045800711ae05b4184804b008a005402f826f0272013c172806f003e0a4c0dd875500ce1e142c489ee80bf022c3cf805b803e049201bc0130452022c0038a13049200c400a848f00b6162456184510552274411a85191352064c01b405b89921dca028c00700462572026c5f3009d011e05a826080731624107401b820e0aa43018519003604da019c019136500ae04b80d6805308cc05a819901b6027a00ac015000e1434045401582ce003400380c10116005400c879f131e005e231845c802b022c0068177002a005c47484dd0052190c0b48784805317cc04485b7026608fc1158778802f123c0bb83b711d213a4270865d0a5a02fa00ac007011603043cf88e9003e13740198113159500461578316800f005c00a8029000e0044015808b002e005400680990072014402d8127027a04fc16d8079019604242208473071209a409f813d00f2032c0cb80990a6e011c02682db02120b3422e87b7099203bc3b981510ef5016e0cb809905d60a4c07581650ede1d3c1fd807b14260402028c05102c500e613480308057005c00a8029000e0044045802b0df21aa40b186f4805709bc00a4029805202640064029815200a2008c017002a022c0158011013220a2008c04f015200a4134800d00261da4114870d0f82090c0b6817b00b6021402f8011024e04f409f80d700f202e406580391019017e14985ef02c9016e079805300de015c02d81650f7e0044056813d00f1013e05481528057005400b8917001a008406980a9005206cc07e4017802e059a014c2e705de04fc0b240178116005c08b804e802f022c00a891702ee00cc0448246802b00a400b801501161e740bb8831011a00ac5658569026612fa019c8e909ba104a015c17711ae2572014c00d002e001c0198831011a051200bc08b002a0f5c02f4015800e00a400a800d011a20c40158569006500560148007011600344df802100261e2435e8831002e16dc3b68acb08160524115824300ca26ac0c8885900290196188817b10d100d6247822902e6064c0b08273049900a602f802f00be001c04580350e1a00342df87690052002c00989b3091e1ba40348a2305a60b440f18135025a152201ac05f000e022c051800d006a0192035c1c1048e126427c86c90cba01d2032c0ab0c2d00d605582148003070401e8615006a000419c849d048d01862ce822911f226bc01e405f800e00ec045403d8b421674043403b8f3e1e2435e876d163604ea015c5b30b6a00ac09440398102043200bc5690245001e0328007002e00e407b85ce8073005c00380f70186059200bc007002e00ec01c40278152009a00bc017011600f4027cab50f0900f600382d905b6059402b800d073606da00bc00d002e001c110803981ee009a00bc039000e05940ac80f5058e03dc045803d001a0e6c00b847901fe0314205814302d61eda01ec039000e05940ac80f5058e03c407b8057009e00341cd808308f200f404e404f858e01cc02b8159001a0e6c027806b08f2052c1f84039800e059407b80c30116001c07580dd01ca00e40b2815901ea0b1c166805f06da117202fc05700be10cc0a1814b011e15b40d8814d0475017e08f805e80770884006402780c60baa007c3e90605001e0328111005e022c08880070e1a002c37c86f507a22192003c0ab00ca001c04583d70221001e0888acb000e022c00780e70205003e0458111004e02ec03083e301420034264800f021e032c01d8079005a01fa05dc02700c22b2c05083e308fa041405d847708160e1a087c1550ae902ee0068083078600a41f180a1020a132423b87570d9205040a181c90f6d009e5658007004e1aa40d6800d0026043c05d40e7800e1aa437c800b0bf6104420c883d0cde29a4123817302e102ee26481b8804f2b2c05d8b53001a1324014800d0026043c01340bb81762034005800d09921f640bf8012817700340058031107a29a450080bb09ca13240098157021e1d5c3d180e682af1d7c3d680e78982222205dc83d0cfa26342d585a501ce106405d4111829e04441db80b101150546114892701720a4c084844d002502c62cd878916361db4115858301620912030c06100190446045879d1596042e19d895c819308f42cf8544801f020c1f180a1010204442ad808507a603cc00780c90215020e04180c50221040e081870c8117022c40f892d0efd04be05489848117055c097879902a200cc06088310ad2056c0454157803e2072097c12f0be62072097c12f0ec609a41ee813f027a0c9c2dd412f8452090409782830efd04be4ec812f0ad2055a097c7fb025e13343da86dd103a00645318179082605bc0ba885913560efc0b883050fa505e640e87fb01a603f40b6841281fb065c07e805282af04bc2c885b2825f055c0978b2e82a3006440e406b80d6116a00bc479002e14da07cc57d081e110c04a4037806e0542074c19d027a04fc0748216818705644a8409584f6030a03fc3e301f2) (ReplayFast.packedGroup 5 0x2403b87850b120aa42288ac30a32180c00d856103da02cc05a84410fb2126c1ec849302ba0c74250863b066e133c2404025803a0b34018845d0023001c007857d0116002402280b70452284c008848f004a1514014840f082e0184474817304c202d411980d701b6065423688d5095500a611480070afa022c007848f0a8a00240128a13016e264c19a803309ca02d411983ad01b6065425540118116001c0078229142602dc0228009022a004401480cd0067022c003800f01da15f400a8993066a13940364029801e001c00280b500520abc3aa40118452001c0458115001e284c05b8033081e105c2d08011132900ce0458007001e08a450980ed0afa00544c9833509ca01b407c80b50912035c0c28754802305cc008402780122004011c6d1011600cc0034011801e001c01180b501ae1d5406c81310021008e004808b0a4228cc24f401d802a0024011801d0e0604cc069870a8047001c045801d0d52009c386401d8156007200cc015001e001c134801901d1007600e800e8033004c08d4009876e0024007c0070032003c01188010f521b44045803381da1de2011c00f006e00660038019001e008c019808b02160032019c01900c6005407140198116003400c88b300650066045801914ce00ca00cc0190f821ba41b284c90fb20c2446b83bd02e605ec1d283a7061d00de00c87fe805b015c1934017814e02ba007c0ab002e003c1db8225011600bc0584017801a0124007800d002e1aa437c80070116009e07686f4802f0b3400b800705aa00540a5802700c624b41498947158e110423b83db0ef5003e00680070182053c02484630992004c04580190e1a1da400387d90452123c007880d01720c7c51189270b8a0f32007c3b107b600b416a814b00c6003c23b845b0086026a012c007011608a4509848f022a009420784170b4223a424f817300aa28cc28980b5121a2a02012c229000e15f4045848f0a8a264c19a84e501f202542408a0f00e224842e2824e803b003400480210f521b4404584c90f9a03843bc4009800e008c01080250012003400a8197003a105449d86f480130094010800d082a001c004894e804b008420a800d011622cc0284021801a001c00a802510022b2c01080d3025617cc009840b009a132401683f5008200dc3fb804510ba1d740938269033900de20080368083153450f403782320f3a012c00d000e022c0118015006e013c1978309009627f401283f50a5a016c22e826901d2007c3748065148624d443a801311ae064402083a1101a00b426085790a260f3c22085c680b70054045879f0042016a012c08b0612003403284dd00be)) (q (ReplayFast.packedGroup 4 0x22c00d80030032123c0078007002a09a4074811b004600940028013093e0c1c4d94013802a02a4007808b09ba0de41b1847510d2049c0b6812f005a014a002c0150036001c007801d00060024011802501161e141158a1304d203a408d85890dd20924245834709121a54322807d09de1e2c0028013091e057c271849f017a025c56e40238116000c00d8009000e003c3c2822b1426162437482490032123c27183f90046107c2bb86870a26190425a85c9140a051c002863a80470d9412940038012008c00d80290116001c007801d0afa0b3412480270b46139426e8335002a123c32e800d032e03b413480251472037c24084890ef6191c336807d076215e4220800300661e9404880050a8a090c05e809702da0c7406c805307b200fc02c80cf01f6219a001c48f00060c3406340278116001c007848f0cba03b42be840f082e00ac2d288e900ba05cc06481d7004e171c4a38a170a26068a015c00f082e103c004808b09be00f42d080a5090100a600c801a804f003c0038009088a11b40158260804b003c00a8007088615842388293024e04ba00dc01d011600943b48007001e08a450980450dd2006c32187850116123c004800f000e0aa428c8039006a1584023401b803a022c01380250ed2001c00782291426011440683b10dd2) (q (ReplayFast.packedGroup 3 0x13140048003159602ac001800101a21e22000c00900062b2c0078015000e004c0018007002200043f98001000e000c00880050492003c0058017116a095200bc007044a009c4c9400b80062c32000c0030022005c045800f005e001c005894f000201aa00bc08b000600ec00740058012000c565800f002a001c0028013826615a406086d3003e0472002c0030022002456580050241004600380c10f3d0016017803100221d42001c00305f20bdc26a80068007000c2cd800f002a0084006813301a5000e003800f0006005400d8009100202a413487850b12008c51c880d0af2006400285130b920a4c47f8016800b) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1184,(R u101 Z2307 101),Z3319⟩,⟨(R u7 Z341 7),Z1504,Z2478,Z3703⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1704 65) 101),Z2793,Z3950⟩,⟨(R u84 Z894 84),(R u101 (R u71 Z1988 71) 101),(R u57 Z3111 57),(R Z4060 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1226 84),Z2356,Z3386⟩,⟨(R u65 Z424 65),Z1560,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩,⟨(R u71 Z748 71),Z1787,Z2847,(R Z3971 u14 14)⟩,⟨Z958,Z2064,Z3178,Z4078⟩⟩,⟨⟨Z156,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2382,Z3501⟩,⟨Z515,Z1589,(R u116 (R u84 Z2683 84) 116),Z3911⟩,⟨Z790,(R u116 Z1861 116),(R u57 Z2927 57),Z4009⟩,⟨Z1053,Z2164,Z3226,Z4099⟩⟩,⟨⟨(R u7 Z303 7),Z1390,Z2420,Z3613⟩,⟨(R u74 Z575 74),Z1650,Z2760,Z3929⟩,⟨(R Z833 u145 145),(R u37 Z1910 37),(R u121 Z2943 121),Z4043⟩,⟨(R u7 Z1137 7),Z2254,Z3262,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1210,Z2325,Z3324⟩,⟨(R u71 Z361 71),(R u26 Z1511 26),Z2485,Z3746⟩,⟨(R u7 Z716 7),Z1726,Z2797,Z3955⟩,⟨(R u84 Z906 84),Z2011,(R u57 Z3118 57),Z4065⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4163 u56 56),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u57 (R u26 Z1239 26) 57),Z2362,Z3425⟩,⟨(R u74 Z477 74),Z1566,(R u116 Z2570 116),Z3895⟩,⟨Z764,Z1813,(R u116 Z2891 116),(R Z3975 u14 14)⟩,⟨(R u84 Z1002 84),(R u57 Z2076 57),(R (R Z3183 u58 58) u190 190),Z4085⟩⟩,⟨⟨(R u84 Z179 84),Z1341,Z2392,Z3519⟩,⟨Z526,(R Z1603 u93 93),(R u116 (R u84 Z2692 84) 116),Z3915⟩,⟨Z796,(R u101 Z1889 101),(R u121 Z2931 121),(R Z4013 u56 56)⟩,⟨Z1080,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4103⟩⟩,⟨⟨(R u7 Z314 7),(R u84 Z1425 84),Z2434,Z3641⟩,⟨(R u74 Z587 74),(R Z1655 u94 94),Z2772,Z3935⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u121 Z2978 121),Z4048⟩,⟨(R u7 Z1145 7),Z2262,Z3294,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1217,Z2335,Z3351⟩,⟨Z387,(R Z1524 u14 14),(R u57 Z2493 57),Z3756⟩,⟨(R u7 Z725 7),Z1732,Z2806,(R Z3961 u14 14)⟩,⟨Z928,Z2051,(R u121 Z3136 121),Z4069⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1248 57),Z2368,Z3445⟩,⟨(R (R u74 Z490 74) u90 90),Z1572,Z2613,Z3901⟩,⟨Z776,Z1819,Z2899,Z4000⟩,⟨(R u84 Z1010 84),(R u121 Z2093 121),Z3205,Z4089⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2406,Z3547⟩,⟨Z540,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 Z2706 37),Z3921⟩,⟨Z800,(R u101 Z1896 101),(R u121 Z2935 121),Z4035⟩,⟨(R Z1123 u94 94),Z2218,Z3253,Z4107⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1443 u90 90) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R (R Z621 u5 5) u14 14),Z1659,Z2780,Z3941⟩,⟨Z871,(R u101 Z1939 101),(R u121 Z3037 121),(R Z4052 u93 93)⟩,⟨(R u71 Z1161 71),(R Z2273 u124 124),Z3304,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4152,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1222,Z2346,Z3375⟩,⟨(R (R Z410 u10 10) u137 137),Z1556,Z2548,Z3820⟩,⟨(R u71 Z740 71),Z1758,(R Z2830 u56 56),(R Z3966 u14 14)⟩,⟨(R Z940 u20 20),Z2056,(R Z3155 u93 93),Z4073⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1277 121),Z2372,Z3472⟩,⟨Z503,Z1584,Z2646,(R Z3907 u93 93)⟩,⟨(R Z780 u14 14),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2923 57),Z4004⟩,⟨(R u84 Z1017 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3209 u94 94),Z4093⟩⟩,⟨⟨Z290,Z1384,Z2412,Z3604⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1637,(R u101 Z2740 101),Z3925⟩,⟨Z804,(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121),Z4039⟩,⟨(R Z1128 u94 94),Z2222,Z3258,Z4112⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1469 u157 157),Z2463,Z3668⟩,⟨(R (R Z651 u69 69) u93 93),(R u37 (R u1 Z1678 1) 37),Z2788,Z3946⟩,⟨Z883,(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121),(R Z4056 u93 93)⟩,⟨(R u71 Z1169 71),(R u37 Z2281 37),(R Z3311 u124 124),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4139,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1196,(R u101 Z2313 101),Z3321⟩,⟨(R u7 Z342 7),(R u26 Z1505 26),Z2479,Z3706⟩,⟨(R u7 Z710 7),Z1712,Z2794,Z3951⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),(R u57 Z3112 57),(R (R Z4061 u56 56) u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4158 u56 56),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u84 Z1227 84),Z2358,Z3388⟩,⟨(R u74 Z467 74),Z1562,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩,⟨(R u71 Z749 71),Z1788,Z2855,(R Z3972 u14 14)⟩,⟨Z961,(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4079⟩⟩,⟨⟨Z159,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2385,Z3503⟩,⟨Z519,Z1597,(R u116 Z2685 116),Z3912⟩,⟨Z791,Z1866,(R u57 Z2928 57),Z4010⟩,⟨Z1056,Z2170,Z3227,Z4100⟩⟩,⟨⟨(R u7 Z304 7),Z1391,Z2427,Z3632⟩,⟨Z577,Z1651,Z2762,Z3930⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),(R u121 Z2944 121),Z4044⟩,⟨(R u7 Z1139 7),Z2256,Z3263,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4143 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1212,Z2329,Z3325⟩,⟨(R u71 Z368 71),(R u26 Z1513 26),Z2486,Z3752⟩,⟨(R u7 Z720 7),Z1727,Z2799,(R Z3956 u56 56)⟩,⟨Z909,Z2026,(R u57 Z3123 57),Z4066⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4164 u56 56),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u57 (R u26 Z1242 26) 57),Z2365,Z3427⟩,⟨(R u74 Z479 74),Z1568,Z2592,Z3896⟩,⟨Z765,Z1814,Z2895,(R (R Z3976 u14 14) u56 56)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4086⟩⟩,⟨⟨(R u84 Z181 84),Z1353,Z2394,Z3522⟩,⟨Z529,(R Z1605 u93 93),(R (R u116 Z2694 116) u124 124),Z3916⟩,⟨Z797,(R u101 Z1890 101),(R u121 Z2932 121),Z4015⟩,⟨Z1089,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4104⟩⟩,⟨⟨(R u7 Z316 7),Z1426,Z2435,Z3644⟩,⟨(R u74 Z588 74),(R Z1656 u94 94),Z2773,Z3936⟩,⟨(R u65 Z856 65),(R u101 Z1934 101),(R u121 Z2980 121),Z4049⟩,⟨(R u7 Z1146 7),Z2264,Z3298,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1219 84),Z2340,Z3352⟩,⟨(R u1 Z398 1),Z1553,(R u57 Z2497 57),Z3757⟩,⟨(R Z728 u143 143),Z1734,Z2817,(R Z3963 u14 14)⟩,⟨Z932,Z2053,(R u121 Z3137 121),Z4070⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1251 57),Z2369,Z3446⟩,⟨Z493,Z1574,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3902⟩,⟨Z777,Z1822,Z2901,(R Z4001 u93 93)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u121 Z2102 121),(R Z3206 u94 94),Z4090⟩⟩,⟨⟨Z189,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2408,Z3548⟩,⟨Z541,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 Z2712 37),Z3922⟩,⟨Z801,(R u101 Z1898 101),(R u121 Z2936 121),Z4036⟩,⟨(R Z1124 u94 94),Z2219,Z3255,Z4108⟩⟩,⟨⟨(R u71 Z321 71),Z1449,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨(R (R Z623 u5 5) u14 14),(R u37 (R u1 Z1666 1) 37),Z2781,Z3943⟩,⟨(R u26 Z873 26),(R u101 Z1940 101),(R u121 Z3038 121),(R Z4053 u93 93)⟩,⟨(R u71 Z1163 71),(R Z2274 u124 124),Z3305,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1223,(R Z2351 u14 14),Z3382⟩,⟨(R u74 (R u65 Z415 65) 74),Z1557,Z2551,Z3821⟩,⟨(R u71 Z742 71),Z1761,Z2834,(R Z3967 u14 14)⟩,⟨(R u84 Z945 84),Z2057,Z3158,Z4074⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1282 u90 90) u93 93),Z2373,Z3488⟩,⟨Z509,Z1585,(R u116 Z2674 116),(R Z3908 u93 93)⟩,⟨Z785,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2924 57),Z4005⟩,⟨Z1023,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R Z3210 u94 94),Z4094⟩⟩,⟨⟨Z293,Z1385,Z2414,Z3608⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1638,Z2748,Z3926⟩,⟨Z808,(R u37 Z1906 37),(R u121 Z2940 121),Z4040⟩,⟨Z1129,Z2250,Z3259,Z4113⟩⟩,⟨⟨Z334,(R Z1470 u157 157),Z2466,Z3670⟩,⟨Z693,(R u101 (R u65 Z1692 65) 101),Z2790,Z3947⟩,⟨(R u26 Z884 26),(R u37 (R u7 Z1971 7) 37),Z3105,(R Z4057 u93 93)⟩,⟨(R u71 Z1172 71),(R u37 Z2285 37),(R Z3315 u124 124),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4140,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z2316 101),Z3322⟩,⟨(R u7 Z343 7),(R u26 Z1507 26),Z2482,Z3742⟩,⟨(R u7 Z713 7),Z1723,Z2795,Z3952⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57),(R Z4063 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4160,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1228,Z2359,Z3390⟩,⟨(R u74 Z470 74),Z1563,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866⟩,⟨(R u71 Z751 71),Z1791,(R u116 Z2886 116),(R Z3973 u14 14)⟩,⟨Z969,(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4080⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),Z2388,Z3505⟩,⟨Z522,Z1598,(R u116 (R u84 Z2686 84) 116),Z3913⟩,⟨Z794,(R u37 Z1880 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4011⟩,⟨(R (R Z1075 u69 69) u93 93),Z2185,Z3231,Z4101⟩⟩,⟨⟨(R u7 Z311 7),Z1392,Z2430,Z3633⟩,⟨Z579,(R Z1653 u94 94),Z2770,(R Z3931 u56 56)⟩,⟨(R u65 Z845 65),(R u37 Z1913 37),(R u121 Z2945 121),Z4045⟩,⟨(R u7 Z1141 7),Z2258,Z3292,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4145,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1213 84),Z2330,Z3327⟩,⟨(R u71 Z369 71),Z1515,Z2487,Z3753⟩,⟨(R u7 Z722 7),Z1728,Z2800,Z3958⟩,⟨(R Z915 u90 90),Z2029,(R u57 Z3124 57),Z4067⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,(R u57 (R u26 Z1244 26) 57),Z2366,Z3430⟩,⟨(R u74 Z481 74),Z1569,Z2594,(R Z3897 u14 14)⟩,⟨Z768,Z1817,(R u116 Z2896 116),(R Z3978 u14 14)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u57 Z2083 57),Z3186,Z4087⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2401,Z3524⟩,⟨Z535,Z1606,Z2700,Z3919⟩,⟨Z798,(R u101 Z1891 101),(R u121 Z2933 121),Z4016⟩,⟨(R Z1097 u150 150),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4105⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z1428 84),Z2439,Z3645⟩,⟨Z597,Z1657,(R Z2776 u56 56),Z3938⟩,⟨Z864,(R u101 Z1936 101),(R (R Z2998 u90 90) u124 124),(R Z4050 u93 93)⟩,⟨(R u7 Z1148 7),Z2267,Z3299,(R Z4124 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4149 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1220 84),Z2341,Z3353⟩,⟨(R u1 Z401 1),Z1554,Z2537,Z3810⟩,⟨(R u71 Z736 71),Z1735,Z2824,(R (R Z3964 u14 14) u93 93)⟩,⟨Z935,Z2054,(R u121 Z3142 121),Z4071⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1254 57),Z2370,Z3449⟩,⟨Z496,Z1577,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3905⟩,⟨Z778,Z1831,(R u116 Z2902 116),Z4002⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u121 Z2106 121),(R Z3207 u94 94),Z4091⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1373,Z2409,Z3551⟩,⟨Z546,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2716 37),Z3923⟩,⟨Z802,(R u101 Z1899 101),(R u121 Z2937 121),Z4037⟩,⟨Z1125,Z2220,Z3256,Z4109⟩⟩,⟨⟨(R u71 Z327 71),Z1450,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z629,(R u37 (R u1 Z1672 1) 37),Z2783,(R Z3944 u93 93)⟩,⟨(R u26 Z881 26),(R u101 Z1941 101),(R u121 Z3039 121),(R Z4054 u93 93)⟩,⟨(R u71 Z1165 71),(R Z2275 u124 124),Z3306,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4154 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1224,(R Z2353 u14 14),Z3384⟩,⟨(R u74 (R u65 Z418 65) 74),Z1558,Z2560,Z3823⟩,⟨(R u71 Z745 71),Z1765,Z2837,(R Z3968 u14 14)⟩,⟨(R u84 Z948 84),Z2058,Z3166,(R Z4075 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u26 Z1293 26),Z2374,Z3495⟩,⟨Z512,Z1586,(R u116 (R u84 Z2677 84) 116),Z3909⟩,⟨Z787,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2925 57),Z4007⟩,⟨(R Z1046 u5 5),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3211,(R Z4095 u56 56)⟩⟩,⟨⟨(R Z296 u69 69),Z1388,Z2415,Z3610⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1639,Z2753,Z3927⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R u121 Z2941 121),Z4041⟩,⟨(R u7 Z1132 7),Z2251,Z3260,Z4114⟩⟩,⟨⟨(R u7 Z339 7),(R Z1473 u157 157),Z2472,Z3696⟩,⟨(R u74 Z696 74),(R u101 (R u65 Z1698 65) 101),Z2791,Z3948⟩,⟨(R Z887 u20 20),(R u37 (R u7 Z1973 7) 37),(R u57 Z3106 57),(R Z4058 u93 93)⟩,⟨(R u71 Z1175 71),(R u37 Z2291 37),Z3317,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1209 84),(R u101 Z2317 101),Z3323⟩,⟨(R u7 Z344 7),Z1509,Z2484,Z3745⟩,⟨(R u7 Z714 7),Z1724,Z2796,Z3954⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57),(R Z4064 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2361,Z3424⟩,⟨(R u74 Z473 74),Z1565,(R u116 Z2568 116),Z3868⟩,⟨Z758,Z1799,Z2888,(R Z3974 u14 14)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4083⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2389,Z3506⟩,⟨Z525,(R Z1600 u93 93),(R u116 (R u84 Z2689 84) 116),Z3914⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),(R u121 Z2930 121),Z4012⟩,⟨Z1076,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4102⟩⟩,⟨⟨(R u7 Z312 7),Z1393,Z2432,Z3635⟩,⟨Z581,(R Z1654 u94 94),Z2771,(R Z3932 u56 56)⟩,⟨(R u65 Z847 65),(R u37 Z1915 37),(R u121 Z2977 121),(R Z4046 u56 56)⟩,⟨(R u7 Z1143 7),Z2260,Z3293,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1215 84),Z2332,Z3328⟩,⟨Z386,(R u26 Z1518 26),(R u57 Z2490 57),Z3754⟩,⟨(R u7 Z723 7),Z1729,Z2802,Z3959⟩,⟨Z917,(R Z2034 u56 56),(R u121 Z3132 121),Z4068⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 (R u26 Z1245 26) 57),Z2367,Z3443⟩,⟨(R u74 Z484 74),Z1571,Z2606,(R Z3898 u14 14)⟩,⟨Z775,Z1818,(R u116 Z2897 116),(R Z3979 u14 14)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2086,Z3195,Z4088⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2404,Z3545⟩,⟨Z538,Z1609,(R u37 Z2703 37),Z3920⟩,⟨Z799,(R u101 Z1895 101),(R u121 Z2934 121),(R Z4034 u93 93)⟩,⟨(R Z1098 u150 150),Z2217,Z3252,Z4106⟩⟩,⟨⟨(R u71 Z319 71),(R u84 Z1437 84),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3647⟩,⟨Z599,(R Z1658 u94 94),(R Z2777 u56 56),(R Z3939 u14 14)⟩,⟨(R u26 Z869 26),(R u101 Z1938 101),(R u121 Z3036 121),(R Z4051 u93 93)⟩,⟨(R u7 Z1149 7),(R Z2270 u124 124),Z3300,(R Z4125 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1221 84),Z2343,Z3359⟩,⟨(R u1 Z402 1),Z1555,Z2541,Z3816⟩,⟨(R u71 Z739 71),Z1755,(R Z2829 u56 56),(R Z3965 u14 14)⟩,⟨(R Z938 u20 20),Z2055,(R u121 Z3143 121),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1276 121),Z2371,Z3469⟩,⟨Z499,Z1579,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3906⟩,⟨(R Z779 u14 14),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2909,Z4003⟩,⟨(R u116 (R u84 Z1016 84) 116),Z2117,(R Z3208 u94 94),Z4092⟩⟩,⟨⟨Z287,Z1378,Z2411,Z3601⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u101 Z2736 101),Z3924⟩,⟨Z803,(R u101 Z1901 101),(R u121 Z2938 121),Z4038⟩,⟨(R Z1126 u94 94),Z2221,Z3257,(R Z4110 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),Z1457,Z2462,Z3666⟩,⟨Z632,(R u37 (R u1 Z1677 1) 37),Z2784,Z3945⟩,⟨(R u26 Z882 26),Z1957,(R u121 Z3040 121),(R Z4055 u93 93)⟩,⟨(R u71 Z1167 71),(R u37 Z2278 37),Z3310,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1225 84),(R Z2354 u14 14),Z3385⟩,⟨(R u74 (R u65 Z422 65) 74),Z1559,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩,⟨(R u71 Z746 71),Z1773,Z2841,(R Z3970 u14 14)⟩,⟨(R u84 Z952 84),Z2060,Z3168,Z4077⟩⟩,⟨⟨Z141,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2375,Z3500⟩,⟨Z514,Z1588,(R u116 (R u84 Z2680 84) 116),Z3910⟩,⟨Z788,(R u116 Z1852 116),(R u57 Z2926 57),Z4008⟩,⟨(R Z1047 u5 5),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3225,(R Z4096 u56 56)⟩⟩,⟨⟨(R Z298 u69 69),Z1389,Z2418,Z3612⟩,⟨(R u74 Z573 74),Z1641,Z2758,Z3928⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),(R u121 Z2942 121),Z4042⟩,⟨(R u7 Z1135 7),Z2253,Z3261,Z4115⟩⟩,⟨⟨(R u7 Z340 7),(R u26 Z1501 26),Z2474,Z3701⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1703 65) 101),Z2792,Z3949⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57),(R Z4059 u93 93)⟩,⟨Z1182,(R u101 Z2304 101),Z3318,(R Z4136 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
