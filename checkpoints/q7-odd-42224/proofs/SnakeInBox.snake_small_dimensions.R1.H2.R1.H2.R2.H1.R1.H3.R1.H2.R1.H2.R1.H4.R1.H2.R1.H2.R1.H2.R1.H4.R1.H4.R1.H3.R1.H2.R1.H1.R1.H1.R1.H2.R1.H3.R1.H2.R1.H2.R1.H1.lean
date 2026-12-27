import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2447921 : Store4 := (node (node (node (node (node (lf 286725) (lf 97318121824421) (lf 1761367) (lf 9445818464107210014928)) (node (lf 3288604689) (lf 91882494649641645491191824) (lf 53332690034775) (lf 68727664902236)) (node (lf 119307817394327) (lf 1417373) (lf 9003074085041039229092) (lf 3309863)) (node (lf 6644080675) (lf 44535120453641) (lf 62129722712109) (lf 117659019165736))) (node (node (lf 10000343173) (lf 1400875) (lf 53332287348761) (lf 2023669)) (node (lf 5570224147) (lf 8855234388183685070992) (lf 140202699612375) (lf 9445881521099734106334)) (node (lf 8117288054694580748428) (lf 12953575607) (lf 9076843046387410583718) (lf 3342663)) (node (lf 3020234789) (lf 181426532859980) (lf 132507057873069) (lf 117659958689846))) (node (node (lf 9740061028098951421956) (lf 4228259887) (lf 6241869907) (lf 16980549861)) (node (lf 86321931657349) (lf 3355738132) (lf 123709890961617) (lf 1157564759124213952)) (node (lf 14966579351) (lf 1581121) (lf 7047258185) (lf 3195245)) (node (lf 774711505958748292) (lf 14832771277) (lf 69826438324327) (lf 139651399532616))) (node (node (lf 95118293082253) (lf 1450033) (lf 53332555816989) (lf 16577781943)) (node (lf 118209782145171) (lf 9076653868811560468630) (lf 15504023779) (lf 3162383)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 132506789159081) (lf 117657945423896)) (node (lf 127005338443943) (lf 12396716465226405969936) (lf 62129856946225) (lf 138553498501216)))) (node (node (node (lf 1335443) (lf 128104984289447) (lf 4353827965996922093590) (lf 9445818464106941382832)) (node (lf 10805715081) (lf 132503030849705) (lf 53332690001951) (lf 9445872513900345131228)) (node (lf 7969822190145161576596) (lf 16980123821) (lf 9003074085041038983332) (lf 3244337)) (node (lf 11208532131) (lf 3837319128084159971336) (lf 68727060930661) (lf 139649252048936))) (node (node (lf 13221601413) (lf 15772000427) (lf 6510288969) (lf 2007219)) (node (lf 10403111059) (lf 417827) (lf 1144036915530088606) (lf 9445881518900173848766)) (node (lf 4228112411) (lf 106115691372719) (lf 62129454243941) (lf 3293515)) (node (lf 6778331173) (lf 15705260236) (lf 132507057823949) (lf 109964048269376))) (node (node (lf 92919001325701) (lf 7449468967) (lf 14967087323) (lf 974935)) (node (lf 47830433718291) (lf 34638307581975) (lf 9445746397716005191888) (lf 3227907)) (node (lf 53328528793629) (lf 35738289045536) (lf 7584161833) (lf 3211631)) (node (lf 30239724216359) (lf 13758931085) (lf 13503584176538450182190) (lf 1884262))) (node (node (lf 253969) (lf 62125695688745) (lf 68725987057693) (lf 8389615723)) (node (lf 1253401) (lf 106115288604825) (lf 15504007331) (lf 3293455)) (node (lf 106113677910169) (lf 1630279) (lf 7315742819) (lf 105563585773596)) (node (lf 127005875364007) (lf 132506252353737) (lf 508967238280806448) (lf 138553766936676)))) (node (node (node (lf 1409359877) (lf 128104984289445) (lf 8191327264458147414166) (lf 974899)) (node (lf 14027071633) (lf 132503030833321) (lf 12913153249393756520478) (lf 69826438225983)) (node (lf 87421711769747) (lf 35738356211759) (lf 4353927054535982596134) (lf 3350935)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 68726792429645) (lf 117659287601196))) (node (node (lf 7231862348606289805445) (lf 26941055082509) (lf 123709622509769) (lf 2023603)) (node (lf 1220629) (lf 1499315) (lf 436900847076180048) (lf 141304359002305)) (node (lf 10805829787) (lf 140200686117023) (lf 7584161895) (lf 3342673)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 132507057627309) (lf 138551351017536))) (node (node (lf 110511187435657) (lf 12819243183) (lf 14967070931) (lf 8523800631)) (node (lf 47832447049751) (lf 105015642841255) (lf 9445746397715736690848) (lf 3326211)) (node (lf 53328528777241) (lf 141300197744817) (lf 128108608659657) (lf 3342703)) (node (lf 56628540203047) (lf 62127843418185) (lf 132507192058031) (lf 123159664394326))) (node (node (lf 1433759) (lf 62125695672361) (lf 139103322218715) (lf 17114833147)) (node (lf 48930482233367) (lf 1564851) (lf 486445941139456068) (lf 3211543)) (node (lf 106113677893785) (lf 179227241136199) (lf 7449960491) (lf 123155772080156)) (node (lf 1384489) (lf 1008921229187940496) (lf 141303419363565) (lf 138554572243056)))) (node (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 9076798001593970114710) (lf 811091)) (node (lf 1543675923) (lf 132504104607913) (lf 123710025195679) (lf 572024230268092478)) (node (lf 1286173) (lf 69823350956063) (lf 131407143297191) (lf 3342661)) (node (lf 55528088969251) (lf 8560262138234951729288) (lf 110016382146554406048989228) (lf 138550008840236))) (node (node (lf 22541666230281) (lf 486415151055323148) (lf 123159866687688) (lf 1859795)) (node (lf 1677893637) (lf 1466515) (lf 436899747296051232) (lf 141304224686305)) (node (lf 10671579287) (lf 17114325167) (lf 57731273269289) (lf 3211615)) (node (lf 95119098552453) (lf 6241755149) (lf 9298240007368015970476) (lf 125357748158536))) (node (node (lf 42334217805837) (lf 16040452267) (lf 16846119067) (lf 17114783975)) (node (lf 118207768879251) (lf 9076653869361651925158) (lf 7181475939) (lf 3227913)) (node (lf 35736342700049) (lf 55530505183301) (lf 128108608430249) (lf 92369177608216)) (node (lf 96218610196643) (lf 53331750363153) (lf 140203773452463) (lf 138552827412566))) (node (node (lf 5435957261) (lf 62126769446953) (lf 139103322218653) (lf 2089211)) (node (lf 396334361072549896) (lf 1126004372394033306) (lf 130307497681093) (lf 3178789)) (node (lf 123705863905425) (lf 15436792007) (lf 15772442795) (lf 100066832859176)) (node (lf 468400752277372964) (lf 14698602707) (lf 132507192074417) (lf 468400752277372964))))) (node (node (node (node (lf 141839281831940) (lf 92919941079177) (lf 52232641372183) (lf 9445818464107210014896)) (node (lf 5436088337) (lf 97318524526761) (lf 69825498701915) (lf 8389607532)) (node (lf 119307280507017) (lf 2072749) (lf 8707908163813707907236) (lf 3326247)) (node (lf 2886000675) (lf 44535120437257) (lf 68726792478821) (lf 123156577386536))) (node (node (lf 11074084997) (lf 1342130966160039970) (lf 5973401673) (lf 2056437)) (node (lf 5570256915) (lf 8855301943827497320592) (lf 140202699579551) (lf 9445881521099734106302)) (node (lf 2214846487) (lf 12953575599) (lf 9076870068535266164902) (lf 3195211)) (node (lf 24741763391493) (lf 1794253) (lf 139104127639781) (lf 126456051843126))) (node (node (lf 9740205143287027277828) (lf 7449485359) (lf 8255152219) (lf 2023543)) (node (lf 85771907383428) (lf 294932) (lf 123709890961569) (lf 1157563658807279808)) (node (lf 14966841503) (lf 35738356162593) (lf 7047258153) (lf 3244397)) (node (lf 1368103) (lf 15906513101) (lf 69826438291503) (lf 1753174))) (node (node (lf 112710479093893) (lf 26941189365801) (lf 68725718605853) (lf 16577650871)) (node (lf 118209782210711) (lf 106115288719529) (lf 15772459235) (lf 3211535)) (node (lf 87046201075363972919820304) (lf 125907571875973) (lf 1080992019110461640) (lf 125354526933016)) (node (lf 127005875314855) (lf 132505178579145) (lf 62129722499121) (lf 139653010145376)))) (node (node (node (lf 10872832132) (lf 101716168335497) (lf 4353854988144777674774) (lf 9445818463007429755056)) (node (lf 11879456905) (lf 132504104607919) (lf 69825498701855) (lf 2089087)) (node (lf 7969822186296669536392) (lf 16980123805) (lf 1892455) (lf 3309873)) (node (lf 11476967587) (lf 3837319128084159954952) (lf 62129722662957) (lf 100067101294636))) (node (node (lf 11074183301) (lf 11745452195) (lf 53332287234073) (lf 2056439)) (node (lf 14161207443) (lf 417811) (lf 1843297) (lf 9408965512754617893054)) (node (lf 4228112407) (lf 106115691372703) (lf 7047274597) (lf 3342667)) (node (lf 3020201989) (lf 1679437) (lf 132507057823917) (lf 1572928))) (node (node (lf 110511187370117) (lf 7449600047) (lf 14832853203) (lf 974903)) (node (lf 30238650343447) (lf 531458844581576742) (lf 8302034753247350751392) (lf 3252619)) (node (lf 35736342749209) (lf 4362469408) (lf 62129453998121) (lf 3244399)) (node (lf 56628003282983) (lf 14832738445) (lf 132507192090855) (lf 1966192))) (node (node (lf 148437157003280) (lf 62126769446959) (lf 68725718491165) (lf 8389615707)) (node (lf 18143619768341) (lf 105565532897448) (lf 1876069) (lf 3326223)) (node (lf 123705863954585) (lf 56630687899719) (lf 7315742763) (lf 109961632350236)) (node (lf 819750800968704162) (lf 123709085524113) (lf 508967238012370992) (lf 139653278580836)))) (node (node (node (lf 2483101701) (lf 128104984289417) (lf 9076798002144061571222) (lf 1007715)) (node (lf 14027202705) (lf 132504104607917) (lf 12913288357382577635358) (lf 572024230805094494)) (node (lf 14698127515) (lf 35738356211743) (lf 4353900032388126785574) (lf 3178821)) (node (lf 1351717) (lf 8560262142083443769540) (lf 68726792429613) (lf 123156845821996))) (node (node (lf 1122313) (lf 59926672416805) (lf 123709622509721) (lf 2056419)) (node (lf 1677893651) (lf 12282388643) (lf 436900847076180000) (lf 141304358904033)) (node (lf 10805829783) (lf 12819292335) (lf 62129454243913) (lf 3293523)) (node (lf 95119098552483) (lf 6241755205) (lf 139104127590605) (lf 1638472))) (node (node (lf 110512261177481) (lf 16040468655) (lf 16846151899) (lf 7986798679)) (node (lf 10256777031044749778962) (lf 105015642742935) (lf 9445746396616225063072) (lf 3350935)) (node (lf 35736342732817) (lf 17248559281) (lf 128108608659625) (lf 3252619)) (node (lf 10846928735012546469922) (lf 62128917192781) (lf 140203907735727) (lf 125358687682646))) (node (node (lf 11678236816) (lf 35737416605713) (lf 123709890977949) (lf 2072827)) (node (lf 18143619751945) (lf 1564843) (lf 486445941139456036) (lf 3277079)) (node (lf 123705863938201) (lf 127008023060679) (lf 16040960235) (lf 125354795368476)) (node (lf 26940786663461) (lf 6107619411) (lf 132507192107217) (lf 139654889193596)))) (node (node (node (lf 4630683653) (lf 8560118005452542083208) (lf 1777753) (lf 811059)) (node (lf 3422724115) (lf 132503030800529) (lf 140202833862871) (lf 572022031244836926)) (node (lf 51129505521685) (lf 11732417495893667069982) (lf 9076870068535266394310) (lf 3211591)) (node (lf 3020202019) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 139649520484396))) (node (node (lf 40133852274697) (lf 486415151055273996) (lf 123159866572952) (lf 1859763)) (node (lf 1946329093) (lf 3422855189) (lf 123710025212121) (lf 141304224686273)) (node (lf 12819095707) (lf 17114325151) (lf 7584161893) (lf 3277151)) (node (lf 125905692598437) (lf 7315496973) (lf 1957999) (lf 126457259802696))) (node (node (lf 9887797112474236461060) (lf 12819226791) (lf 9224371956933029675162) (lf 17114783959)) (node (lf 100615985504407) (lf 9076653869361651925142) (lf 6778806307) (lf 3326217)) (node (lf 53328528744465) (lf 55530236715013) (lf 132506789388489) (lf 94568200896536)) (node (lf 100616656707747) (lf 62127843385361) (lf 1080995317913796782) (lf 139652339056726))) (node (node (lf 2214731785) (lf 62125695639569) (lf 1008927827197264028) (lf 2056427)) (node (lf 396334361072533512) (lf 1581229) (lf 125909316706469) (lf 3227941)) (node (lf 123708011454617) (lf 1646665) (lf 9224444023324234498218) (lf 105564391079976)) (node (lf 468396903785332744) (lf 14430134419) (lf 141303419347153) (lf 468396903785332744))))) (node (node (node (node (lf 1204357) (lf 128104447402149) (lf 4353854988144777773126) (lf 8892402629997261095088)) (node (lf 5436219409) (lf 132503030849709) (lf 53332690034719) (lf 8389607516)) (node (lf 6789122479188201341064) (lf 2072733) (lf 9003056068993060733092) (lf 3195179)) (node (lf 3422871587) (lf 3837319128084159971396) (lf 59930565189677) (lf 125355600674856))) (node (node (lf 13221568645) (lf 129204361732267) (lf 48934106505241) (lf 2007267)) (node (lf 10134659219) (lf 1466419) (lf 1008928926708973726) (lf 9445881521099733975230)) (node (lf 4228128799) (lf 12953575583) (lf 9076870067985174806694) (lf 3244363)) (node (lf 55528357437477) (lf 1925325) (lf 130307900350637) (lf 131953610063926))) (node (node (lf 9740205152083120300036) (lf 4228243499) (lf 6376087635) (lf 1040503)) (node (lf 1237015) (lf 1499191) (lf 141302345441489) (lf 3162371)) (node (lf 1318945) (lf 4362584112) (lf 57731139051561) (lf 3309933)) (node (lf 30239321546787) (lf 14832738501) (lf 13503521126143666995246) (lf 1835104))) (node (node (lf 918820095555379332) (lf 35737416622125) (lf 68725987057741) (lf 2056315)) (node (lf 963857191877664914) (lf 106115288719513) (lf 15369789603) (lf 3244303)) (node (lf 88521357631641) (lf 125907840311429) (lf 1080992019110232232) (lf 138548666662936)) (node (lf 127005338427555) (lf 132506252353741) (lf 508967238281003088) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 101716705222821) (lf 122610110881943) (lf 1007735)) (node (lf 14026940553) (lf 106114751766697) (lf 69825364451415) (lf 69827243663455)) (node (lf 7969822190145161576584) (lf 16979959965) (lf 61029808136231) (lf 3277119)) (node (lf 12013838499) (lf 114912455614661) (lf 68727060930637) (lf 109962706092076))) (node (node (lf 13221666949) (lf 1053937981860438178) (lf 6510288921) (lf 2023651)) (node (lf 14161240211) (lf 3691405347) (lf 53332690051105) (lf 141304359002353)) (node (lf 6375596055) (lf 140200686117047) (lf 57731273498697) (lf 3178833)) (node (lf 6778363941) (lf 5436448837) (lf 139104396091597) (lf 117660629778496))) (node (node (lf 110512261111941) (lf 11879702699) (lf 16846135515) (lf 8523800679)) (node (lf 47832447000599) (lf 531458844581576726) (lf 9445746397716005191840) (lf 3260675)) (node (lf 53330676293663) (lf 12953575601) (lf 7047028777) (lf 3285391)) (node (lf 56628540153895) (lf 1712209) (lf 140203907735787) (lf 2064508))) (node (node (lf 1302673) (lf 35737416605737) (lf 12839366271999406604316) (lf 8523833451)) (node (lf 13745439023113) (lf 105565532897432) (lf 59930162520101) (lf 3178773)) (node (lf 123708011454623) (lf 179226167279687) (lf 7449960547) (lf 1277980)) (node (lf 1035923583082487970) (lf 132505178546321) (lf 508966138500743216) (lf 131956831289446)))) (node (node (node (lf 4630585349) (lf 6789194545579406164104) (lf 9076770979996205891734) (lf 1007699)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 123710025195735) (lf 572024230805094462)) (node (lf 14698111123) (lf 69823350956087) (lf 4353927054535982366758) (lf 3227973)) (node (lf 24741763391523) (lf 7969930299079227113608) (lf 59930162339885) (lf 125355869110316))) (node (node (lf 22541666164741) (lf 216197523944275980) (lf 119311441666201) (lf 2056403)) (node (lf 1946329107) (lf 12282388627) (lf 436900847076114464) (lf 141304358904001)) (node (lf 12819112095) (lf 12819292319) (lf 7047274569) (lf 3195229)) (node (lf 125905424130211) (lf 7315497029) (lf 139104127590573) (lf 117661166649416))) (node (node (lf 110512261243017) (lf 11745452199) (lf 14967070875) (lf 7986798647)) (node (lf 10256777044239291965458) (lf 135801968320663) (lf 1859683) (lf 3178761)) (node (lf 53328528777233) (lf 9445602264933327044768) (lf 132506789404873) (lf 3187075)) (node (lf 10847144907794660253730) (lf 53331750395921) (lf 140203773485287) (lf 126458199326806))) (node (node (lf 1187857) (lf 62126769446957) (lf 139103322218701) (lf 17114816747)) (node (lf 48930482233365) (lf 1466539) (lf 468429893160960036) (lf 3326231)) (node (lf 123705863938193) (lf 14362935495) (lf 16040943843) (lf 126454307012636)) (node (lf 26940786647049) (lf 5839151123) (lf 132507192107185) (lf 26940786647049)))) (node (node (node (lf 4630814725) (lf 8560118009301034123400) (lf 53332287348809) (lf 679987)) (node (lf 5570207763) (lf 132504104607889) (lf 123710025162911) (lf 141304358756543)) (node (lf 144131132739452940) (lf 11732696719620923834398) (lf 9076870068535266394278) (lf 3227975)) (node (lf 55528357404707) (lf 8560262142083443753096) (lf 132507057873125) (lf 105565330604086))) (node (node (lf 40134926016521) (lf 8707655931444491223180) (lf 1794139) (lf 1728691)) (node (lf 10182728842672787832836) (lf 409636) (lf 123710025212113) (lf 141304224555201)) (node (lf 14966579355) (lf 140200551833775) (lf 62129454227529) (lf 3318163)) (node (lf 125905424130181) (lf 3984911095072614285324) (lf 69826572574823) (lf 131954818023496))) (node (node (lf 86321394720901) (lf 16040452263) (lf 1810525) (lf 17114783927)) (node (lf 118209782161559) (lf 9076626847213796245654) (lf 7181492323) (lf 3178765)) (node (lf 53330676293657) (lf 1459208065542299652) (lf 132506789388457) (lf 109961363914776)) (node (lf 127004935774371) (lf 62128917192721) (lf 1144045712696983726) (lf 126458870415456))) (node (node (lf 3288473609) (lf 62126769446929) (lf 1135028616763637916) (lf 2056411)) (node (lf 84122774184073) (lf 1581213) (lf 130307766132933) (lf 3211559)) (node (lf 123708011454609) (lf 44535120453701) (lf 1941613) (lf 109962437656616)) (node (lf 468400752277372936) (lf 14698569875) (lf 141303419347121) (lf 468400752277372936))))) (node (node (node (node (lf 1335429) (lf 97318121824393) (lf 4353854988144777773078) (lf 9445818464107209818288)) (node (lf 2951695242168969035784) (lf 106114751783081) (lf 69825498701911) (lf 8389492828)) (node (lf 7969714099905612644488) (lf 12953428125) (lf 9003074083391570215076) (lf 3178801)) (node (lf 3422904355) (lf 3837319124235667931144) (lf 68726792478765) (lf 138549740404776))) (node (node (lf 11074117765) (lf 11611234467) (lf 5973401625) (lf 2007251)) (node (lf 14161191059) (lf 450611) (lf 1144037465621479582) (lf 9445881521099197104318)) (node (lf 6375612447) (lf 17114341567) (lf 1908841) (lf 3260747)) (node (lf 2751766533) (lf 1925339) (lf 139104396091621) (lf 138550679928886))) (node (node (lf 92918464454789) (lf 4228243495) (lf 8255168603) (lf 974951)) (node (lf 30238247673875) (lf 30239992635415) (lf 123709622460577) (lf 3195139)) (node (lf 35736342749213) (lf 4362584096) (lf 7584161865) (lf 3162479)) (node (lf 56627600613411) (lf 15906480325) (lf 13503584177088541573166) (lf 1867876))) (node (node (lf 918828892453707908) (lf 35737416622121) (lf 53332555702301) (lf 8523849851)) (node (lf 963870386419851410) (lf 101717107875993) (lf 15772475619) (lf 3260687)) (node (lf 123705863954589) (lf 112163609419908) (lf 7449976939) (lf 100066027552796)) (node (lf 127005875298467) (lf 132505178579089) (lf 508967238281003056) (lf 131956697071716)))) (node (node (node (lf 872488965) (lf 97318121808009) (lf 9076798002144061571270) (lf 974947)) (node (lf 11879587985) (lf 97318390276241) (lf 69825364418591) (lf 69827243663423)) (node (lf 7969822190145161560200) (lf 1564735) (lf 4353927054535982596166) (lf 3326271)) (node (lf 11476983971) (lf 119310502125765) (lf 68727060930605) (lf 1409068))) (node (node (lf 13221798021) (lf 1417261) (lf 5973286937) (lf 2023635)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 53332555735073) (lf 141304359002337)) (node (lf 6375858207) (lf 140200686117039) (lf 57731273498665) (lf 3244369)) (node (lf 6778298373) (lf 6241787981) (lf 139104396091565) (lf 131954281152576))) (node (node (lf 92919001391241) (lf 11879702695) (lf 14832853147) (lf 8523800663)) (node (lf 47832446984211) (lf 531454995955236886) (lf 9445746397716005126304) (lf 3285391)) (node (lf 35736342732825) (lf 17248559295) (lf 132506789404901) (lf 3309935)) (node (lf 56628540137507) (lf 53331750395977) (lf 140203907735783) (lf 2080894))) (node (node (lf 1433745) (lf 26941055115281) (lf 12839492372788972978204) (lf 8523833435)) (node (lf 48929945346069) (lf 105565532782744) (lf 59930430971941) (lf 3227925)) (node (lf 88521223381137) (lf 179227241021511) (lf 8255299691) (lf 117658213859356)) (node (lf 1035927981531652258) (lf 132506252353681) (lf 132507192107241) (lf 138553901154406)))) (node (node (node (lf 2483134469) (lf 8560118009301034123428) (lf 9076798002144061472918) (lf 1007667)) (node (lf 1204243) (lf 106114751733905) (lf 140202833862875) (lf 572024230804963390)) (node (lf 981871590655615122) (lf 69823350956079) (lf 4353927053985891008550) (lf 3293509)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 68726792233005) (lf 131952938975276))) (node (node (lf 40134925950981) (lf 486415151055323172) (lf 123709622395033) (lf 2056371)) (node (lf 1946361877) (lf 1466531) (lf 436900846807679008) (lf 141304358772929)) (node (lf 14966595743) (lf 17114325175) (lf 7047274537) (lf 3277149)) (node (lf 125905692565667) (lf 7315628109) (lf 130307497500845) (lf 123158724870216))) (node (node (lf 900803498022609028) (lf 12819226795) (lf 14698569883) (lf 7986667575)) (node (lf 100615582834835) (lf 7010591510958326464662) (lf 6913040483) (lf 3211529)) (node (lf 53330676293661) (lf 1613893) (lf 132506789404841) (lf 3219847)) (node (lf 10847144912193109418018) (lf 62128917192777) (lf 140203773485231) (lf 131955757547606))) (node (node (lf 2214731789) (lf 35737416572945) (lf 123709890863261) (lf 17114816731)) (node (lf 396334361072549908) (lf 1466523) (lf 486445941139210276) (lf 3178785)) (node (lf 106113677861009) (lf 15436677319) (lf 16040943787) (lf 139648446742556)) (node (lf 216195324652584968) (lf 1522266157846519826) (lf 141303419363561) (lf 216195324652584968)))) (node (node (node (lf 9463472261) (lf 8560118009301034107016) (lf 6510288983) (lf 549504032302579762)) (node (lf 3422740499) (lf 7084346957107568115856) (lf 140202833862815) (lf 140203773386943)) (node (lf 414348759850500108) (lf 11732696719070564040734) (lf 8781695141208057757862) (lf 3260743)) (node (lf 6778298403) (lf 876635) (lf 139104396091627) (lf 1490998))) (node (node (lf 40134926082057) (lf 3288719399) (lf 6376104027) (lf 9224480056518695862450)) (node (lf 86321931657363) (lf 409620) (lf 123710025179345) (lf 141303419248833)) (node (lf 12819095703) (lf 140200551833759) (lf 62129454227497) (lf 3342687)) (node (lf 125905692565637) (lf 14027432133) (lf 62129856897071) (lf 138551887888456))) (node (node (lf 95117487743109) (lf 16040583343) (lf 68725987057755) (lf 16577781975)) (node (lf 100615985488019) (lf 9076653869361651826838) (lf 6913024035) (lf 3195149)) (node (lf 53330676293649) (lf 1459221259950268420) (lf 128108474212521) (lf 1245208)) (node (lf 100617059377319) (lf 12396644407632368042000) (lf 1974385) (lf 131956428636256))) (node (node (lf 5435957257) (lf 91882494582086001678942224) (lf 1826911) (lf 2072701)) (node (lf 88520954929289) (lf 2072769) (lf 9003074085041039229124) (lf 3227943)) (node (lf 2617548835) (lf 40136939708425) (lf 68727060930667) (lf 1376296)) (node (lf 468400752277356552) (lf 119861130453138) (lf 141303419314385) (lf 468400752277356552))))))
set_option maxRecDepth 524288 in
private def p2447921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a394c7570e811ba63ab87348dbf1d5c36f46e18eaa1b82372c7550e8d0fde39983f687431ca41d0406b8dd201aa370c6e100d51b36372806a80071b34001487985ce21e23fdc6570ff51ff632a87fc9237158448d49338cb224ca459c6ad11652266295889884770ac411d48778aba21da425c2e3109525ce19b897290530954414492184b224824bdc32d0d6a0d524bcc5bd12ef135c28849758cbe0dcc28d490186e62402373c6e700d5225e00188970de125ce32e86790d551c3615582a9034e1b2218dc70d063525c631686210a0d1b1e363800292df011c10a496d8b7a1a524b5c1cd03f525a623f86aa909f023c42744e589ca06424b3c6330a39259630d84f28d8b000c0d886c50eaa1be242dc85b05c1258e14a828500e5018602880608e470e842e287230eae1d22071c66301c60b6a226c44d08921a924b0c63705b1257e00686c892bb0374208495b80aa043a4acc6390c6a15ea4abc5cd0d45123e2d58502891b123c246883c8def01ac37087550ded25562d581bb0a05105e2ea86a288231044317841692a70c74386c70d00d51b9e3a686e692a30a9c412494f8c92192c3d0406187da01822d8c5b10c0d25362aa85cf0c1111f608c847c92970a9c40f4949832623f24a3c57d08ba1a1a4a2c45d124d21e616d82d901b621e24a1c1df05b125062258449081d24fe1e283c1072524f6195832900e524ee0d681a10f091d9e47e82fd0ecd24e60d088fc90930a5c4244937867a0cfc03946a981ba0432353c04f01291426354862b0d4d140e28486250a0524d61eb85ec926707842ec851c9263222c416492f8ab613fa45bc04d116d24b62c7868692570f0430549298c220afa493c6670d09243e270890e924b0a641aa492391160afa490c5770459247e32081bd0a012476113819092370a6c48cc0530439245e1f9848108092456333869692271d5436280028e2b1d4c38a491180aa087236cc7530db1243e32c85cf0a35243631586210b5a1a22428c2e310a1242e20a841707f2129a484c4690d091cae39583a0920f0a9c167425b87b20e2209ac2dd05b6096c09a4905816e03ea481c62b05b1240602a839891ff137426f880a91fb0a9c15e48fb8196031c36548f98afa141a47bc0cd0cae0b3247ac36b0a2523ce13a834a8dc71b8c03548f184ea239a477c4d70a1d23b6136834a91d70f84035872d0eaa1b82474c1e305b1239e0ab834a91cb09b40ff48e38a9e1402470c3d70971237e07082dc8e4b1c941d048dd829e0d1a46dc0dd0829236606e82da91af0c3c16c48d5807e03ea469c0dd05ce0b6a468c5530a01233e07f8214919b076c16c47278e6e1b3e1d086cf0e4d232e1b18504919306f410d85010a0a0f1c0128366918f152c1eb8388918b037416e48c389c2197c1b985510a41209632a8824918313cc3098682917f14bc0e681f8917b073429c81fa917705dc14b82e906a90c7e035831f0e1b1b9c3a6870c9173162434148b7837a086a45ac137011e01ca376c003017a1b143aa86ec91671734458c59f0c0122be24a83f9081d22b615382cc91570a9c41548a9862a1a5a453c45d0d0922961448072914702c440848a18b3a138c27f489f8b9e078c28e489d8c661a8a432c67110c90a2e14e828b00e5226e06e83730829226626b84f2912f1d5c363489586f215641ba48938cce1a0a34dc13d08aa129a34cc69b0c1a1a62448c6110c2e1a5a447c25d04a60872446c5c10d25222e30b86849113096c10e48878e460e82442c65d05b5206619c88189107126c32d86a4910301f41a543258ce619e43f9432386460c9243fc4870d2d15ae19b82da8477077c19982d6844708d411d856b044521f610e8189043d21ee19082da90f3077c0394877852206ec10f4875836a086a439c4e109fd21c62da850090df169c280486d852216bc305486b878e0f14344486983c6086a433c6710d1121962e786a290c710dc3e2471f8e9a1c7a430c67905f1217e33385930d05217618782f890b71464355485983b60acc16e4857865a197435148558c96214e15382ca864b0c94039485183be2136426832905bf18c416f484f84a204d609a8072909b0ca416b484b850e077c10e4849850e01ca423c65b082521160dd855f04311c163ab870490870fa41cd484189ae14ac27a483f8532182241ec06b07421b8c3ab872290770c541a2483989c2154c28e4837829e0d2a2fcc1cd0a2117d613085f90bea07e40c98500906b01ac02286e10eaa1b52419c6550a22186c16746eb8e421b4e03586d30dd520c623484b2905f064c15e482d83420af2030c061012920ae0d682bc9053063c0f7482782da05f40394825839a0b2a3ffc6550ffd208e2d5850090430a6c027821c903f06a415e481d82ba0d1a40dc3ef099d206619d8072902f055c1a3481587fa18fa409c1a509e51b2e001806b0d8e1d5c37146c980061b2c3644811854e0afa407c2a7058120360d684f29017000c1d086c90ea61c92404c10501620afa403c26106891b4600186d30da12016035827f0dc21d54383480382ea059c03948018aae078c10e47ff839a144430d82ca8ffb07442df85108ff7034424483130ff3101c30e82cc8fa3118424084b28f6f1edc20f84290f691ede3e884230f6d1fde3e2841f0f851fb63f687e50a621f9a3f6c53b0a561fb23fac2750689) (ReplayFast.packedGroup 6 0x2a8e1ac835b10152a86243887f0c2a101209fc2dd027e0b6254fc02d06cd2a763338692953719e419b86a28a53162c0d6852895330ad407240a981521d1a54bc1df067a0b6254ac6530c26144a549c21700460872548c5750c7d233615988cc93a32744204404d809a0d8c1cb4a8f83361b2253fc58f112502a60548a7e8b87193418b85c30d292a360268a8b837a087a396c66712d90f8639683e095131eac13a878e950f0f342584a85865e174c3514a838b1214a626b852909e525e632689789503015410f442b82ba10aa53fc13901c929f624b86770d4929ee15981e705b900860848021021929e610b808b043529de05b875e94eb199c48448df856a237a16fc1bd036a002a16bc2df05ad22a632288a88a47197c2ac83730a4510ae01f842b01f5270633b865b13811e2e3c581a10ef129ce33485830d0529c62c981ad12c929be0d6853b12c929b62308483096529ae2348a69816e248a530c65914c128be2318a2e94330b0c15e80b50176185c154888b0d921a0c231846b1431299e0d6859314cb0af4531c6170d05244e489871306b929862ec832f0d4521a6173886882670b9c0f1821d021e042c09988a494bf090425c84b3010a04bc3664a5d8dfe1b3252dc243047e144252cc1e30cc20b9c16c48658d5a19644324a578c36207a436c6b910d929360cf81af0e6a293252ac0b5057d294e15e861b09e9293e0d48a4e94a3067c3644a4f835a09fa526c2bf016a1b1a525c54f09c2190427f4a498b96139c4ba4a4784060e5a0f5c4e1118607ac4ba4a4580fa01fc2f64a43802a0d7a487c54f121d290624d86b30d4128fe03f807b096d28f64e8840494770a9c4dc470782fe0af20e4c31106261b4c37087070392117c2328a110e5628e613f8a378cd2161c34141c98dc21c1c34286870cd219ac0e4883d0b2e09fa51ac2a711ed1d7613e81c98b1a1d720e2c1c9038a1b2a519c61d08110b2616480f89463117c517c66b0d0928b63428683076e117c3924a2b868a0d2c4f483111453057c41e4a2784ee28960af834a9447050407344818912120441e4a21816e0b0a50fc2c3057a287605c873494371b8c36686c70e6a02cc15f496592ca0af250cc5830e49285e13c853f035207e250ac2ab0d8d284e18b83191079283e2bf8a0e942309ac3ae883d141f19a4341470d85861c3415f4a0d804200ac10d4a0b82a220c2504c1c30a2916fe29985bf0bd51a7606e88db082218f434e82da92f314a44bc4a0780361bb2170c2b30cc2079c170489d8cb2173c359889d0a4928161eb84b6940725b4309850e9217104420a890b0c7a050c0714a0186d614524fcc9f909fd1b7637086dd00b527fe336866f107927f6019838893f71864287498387ba260a210c0cd084223dc30e840693f300bc1b349f782ae12d24fac36b0a1d152e1eb854b0bd527ce2c585e6930b09c44c249f184f226124f7c4e10a4127b6339868890df157443749eb85f20bf408b49e98626279e0a6834680070b3c165800302561bcc06949e58d8e1c6c1b649e384aa2792160c1af0581194632889e293cb063c11648a5853622924f1c2a7062a0b3243dc2b110f5275e2c289d693c30f3430249df856622fe15a800a8b63069413888be855b0ab415786c687cf0a541f385b08baf175c35149dd839a07f24ccc64f080a266434948138b26204a0f5c25d03d5276e2c786828adb15b430f49d9861e1422122c2450471275e26c881293ab092412181f893a7090c39149d18c32144a4e7c5cd0cea1a82164c2c903f9273613383170689272e33084e903ce1472140c70b05011d162cc83a10e89272604080fa938f09dc4e2c1590695221613085e68e4f10bc3d9446d8e4e11b226dc32d1109066626d8198938713842a8850093830fe431f49bf82b21b324dec14b068d26ee0a880f6937302dc15f49b7903e1f1a344c6410b4e1a224dac5ad075126962d789a48f2f1e5c2d38794936705741a54199833213ca4d8c12b01ed26be0ae89ad84f20d2a4d5c155097126a613c8344934f07e400981fc8fbf1abc35687de934b16d43f349a384c207e2248c7390921268624380d4912f225c06a4127824a049c34b41638dee058a4cfc5bd0c9a1a4a4cec3cd096d24be1b0892e93370d842a884fe93330da42dd851a932f06841614995862e0c6436649938ae6176a129c2530bb5264627085ed0bd615f42dd84ff0a360d5c4c7c369070921fe327887e92db19344b6498d8d9a1c741b7498b8caa0734297898989ae144a4c3c483091620f20adc03902b603ea4c2c03f0a9607fa4c1c3d31079260631c840e92ff09b41a24195838a06540fd43718dd60dc24bec2750bd90f1e2828501078e0d9a150c06d0541221e0d281fe90c319642ea851a8ebb09ac2bf883c8eaf0fbc359860a8417070c16780c5020e082c08447558baa139c2bd47538cfa116a3a6c42d08521d723a3c2b1066e21823a0c2b9056e002a39ec05107da025239ac2a905561b22023c04701291c46343868308c611ac33487248a3f147c3168522822b045400540658052019237cc9130d921be4392859103611c3e388870e8e071c4438146f58e221bd236dc7110db50fde39e83f687431cf41d0406b8e7a01aa38bc73d0e2d000e3a680028dff1d4c37f46fb8ea61bea377c7530ddd1c763a9871c8e671d5c44346c78eae)) (q (ReplayFast.packedGroup 6 0x3a4321882f0936148c3cf482f8d6e190c417894e904f292c07185db104e0a5c4bd482f83c60cb4171852305ae0b6424f8a988a47078c19682e312c21a92281cb29168e148c59f87ab02a2078c0a086431692126c41788e50b9e1f34453815103c6190c4f783690f9605442a987270c221ecc2a382bf057a2b5c0c9857d0a060d5c1c3838501e6178c1a548e58c8605440a08b49107223943e688a78f8e183445348e58aae239244ac525112a1472494c5570b9e147a472c9671481148e59f83370a4520be218855906e6260429045238c920504357867111061f0a0a0c6470f92192c3cf88e5167e0544074864303c60cb417182d90c5218dc15a856b0282192430687cd0f861f2c29188b904361f1a0a0c64302a2078c59f88e5065a0b8c16c863705ae18443588a610d4a0504424807306aa0224417821491cb1f1432387c9168e10b43248b3f02a2183432181e315261eac0ae87cd0f86148c3d98929017202cc50e87c70aa613844f7851d06d2173c3e58b2b163e0f5c3c7834b037609844fe82188a47230c29188e50f8d2d1e325879e963f1f2c32487c30a762c7a595c15d11e61f2a58fc5470f8e230c3d94a93925202dc50bc3050ed9278632386490fa926e63068611057a2c7c341498583c62a4c4ef48e58b9e229e45c87ca90af06844c241518c2205444dc876c82a30bf40a8481f86e6154427083f907f6002c1d4836313360f0c2828023072d15ae35a85cf10ad05463bf81510f550f9e158856a82a3054459f89e1142e229c3e5881f09361acc32586470f921e7c3d985cf0a9a00fc520850911ca19d433b89370f1e0f9c1d4481f8c92191c3088b2b103d229e30687cb0d660fa45a4849b0862229c2644a1793c2054459f8a170f9a191c32186711692126c5a34b498c921f0a5a3c6a10f92173c3e54b2b86ea1f5448787d6958b2d1c3e44a178d5e1acc3f849e18c96191c30882790a9226a41a582bf138e0af409280f3032e07f41238a5c935f173c2aa860082a31f143d5877f02a226bc56287cc935f057421686490c8e2cfc4d78b2b0f92243c2e7854f168e0da43d9854d007e23b41a5878f04c216ac4f0838882a3192c59f80e905de190c0a88a171653191c3e44a178f8e1e7c158833710ca0b643e581c3142d054633f815d085a192432389ad0f922d1c3d9803f11da05445944b478f861f2c1b9890e943b28745288aa6968b19e4158863e968715342a487bc96831ab4344481f903e1f4a59fc6450f9d2cf649b86a50d46128c2e9807296771f1423c876c958b1dfc56287c6967304ac07c4b37861e0d1a59ac4e103761412599c24114352c7e0c98b1e9663070c597c30f05ad23960d088e4965b173c28e4b2b8bbe26ba594c7cd164f1e3c186876c964b0c3c4414b238e7e124a590c4b9087e124a4d7c77f135e1f2a58fc57d0a012c7652f8346904706ec270882296371834484421b8aa6138416f88b704352c6604680930439114e229863e8ea7139c33d8752962f0fe40894b15818a21ea3ccc36300151e5e3cb87990b561fc2589c4b3075e12da588c0c5161f0ac416e4b0d82ba23ca4e2c27d1389234e33182b111a52c2e03f85ea9357057c13e834a87bb0f744d54b0986d61012365c17f0d952c1e2c68ac0960b1634581c46b0d0d2b5656a82c294bb29740eb49058c2a267a0a8c15112092c06062840a95ff035c16e4afd8c26144246cc66311b12bee18a881695f3187415e4af7810a20f2512c27314492bd60af86d295e706840fc4af185ca198c06e887a95df02641674aed84e620f2575c73304ca2ba613986e295cf06b444c4ae5855e031c1674333827e0ccc0394ae3861e26a2570c77f15bf150c3e34add8c36183c165488783ba221a56dc66710fd2b662d285b707512b5e306868284b700f412d4ad581761cd2542c63715092b4e30483c30c052b460d682c2959f1a5c1258692959b01ac3a74acb8c661a924abc67512ad2b262ce8500958f06a437c40d58dce1bcc06a48138a5e204a562c1a9143a06a430b82bc95871644560c4650d0d287616182bd143a2a9a556c1a7032e1b2248ec5a90b3a0ea237bc2e505b5058637b8160910f0adc27481b3123915162a2888695430a9c32a81cd059d2a5e2e986028ea708a42d085cb0af5044e08987529137198c44d4a1184fa2842099c557026527ee3278aa08ff3195c3fc44218cae1082464c65313f522de45b88c8913710d444d405785c6015a0f5c55103d525be147896e809b157c0264a8d8abe2a32542c6b51509292e32e8a969483196c52048db8cc6236a471c4e111c521be320886e933713844cd492f8b5224ba46fc66311bd29263318aac934b155452448618b4e292a3cbc9a50f2d1d5633a87548793139c43040658792019255fc18f03d92af6310862d078d047e1dd811e81cf039c08649eb86b606bc27a40bd803202f2296c4d70a5a13ca09cc2f9027227aa55dc53306d627ee4fd8408957318b43108500956f078c33089ee956b0c84559c2b105b125be0dc896e916f157c45b49ef8aa627ba558c58f0fd1015e42581df050e015c011821680af01bc02b884a81c724f40718072843729e402b821a86670ac40ef833305b12abe27481dd0a3926262968988955b0fec070841895570f640af84b895530f6425b48f58a5a135c47a4aa794e628b2552c3d90715) (ReplayFast.packedGroup 6 0xfce1f987bb0faa1dd40ab884d0696101c404834711f2281430e8317132a01ac15f82bd0e1602ec547827e87e71a34203840b0c2a0fcc3b586970d26170c0ab83190b820d2c25b8b1315ed1a363da876f02ae23e44048347062e1a323c4c2e10836038421a87c30f92121c182876d02ae29b41a58347096e2c4c404860f862e02144ff888d107903863b880e10c1e10e23c1c891057d1a36589876f13fe1b4c53686930b821caa307c76d02ae0d1c18788d281c30b841bb877101c210e20b7c04f02de0412070c2e70cc6216430780e083cf184c346851081c30ac406e866305ce0b740f380e103b6253a3bbc4ad068d095612a8abe8ee31eac3b882e10eee1f8c3ee87830fc2199c2e188db0fc61e0c3ee853701d204644d487928eef1dc44db841b108e1e243f9877702ae11a4473884d10b62c724dbc77f0ee21f3c3cdc7cd124e2734404846508be1e6c4d6c3010f1d1e6e51b8a2911d91dc63d5879b0fc61e0c1828771118f213442d89cd118d26a6136897f034223b44e6831903fe268e03d81608f371dfc182879a8ed71dd41b5876a9137055c42688e7068e216c44d479b86061e6a2fec273069517ee2d3855b0a0102562fe85fb0129260644a86151622101a170c2e10f55235e0ab8347061e2aca170c2e111ae260421c4895890e078c330887f0d260c3c2dd82d90c76225246bc2e703c6198402a855910d208740c98261057a0d1415288d693030b9c0f1866101ba237c50e82dd0f460c3c4b3c2a5068e0afc0a280b1129f0414024800a91f3055455442e185c21eaa475c3050f610b8617087c491b71dc4426885b118f21ac1a58347113709dc4ca486b828e054c366485b955a2002426c2ab14a91e4e180879285c30b8421a837b083621343e788090efe27343e1876d090e055c1a589ad162612dc13b88ea909b0b8421a850b060a1f3c40487c30efe1f3424389cd124e224c54e84a388be11942b384a30e45202618c89e685c30b1417088090836211c3c487c10eee1fcc0ab883108d2239c1a3812f1556099c18f48478eda203653a87cc90130b84181879b0efd200656a82bc8f371db43c7826d11cd0f161e2869a85c30c1418088010f121f043f9879b0a9a24c451b826d034220b40ff845f08ca0b8439248018602142c3bf87cd0f1e199c493889311da28dc2c7845f08ca12b432147a38cc229ea3c5c1c313451d860a684b28d3721842d38367005e238a09fc2e703c619842ab85210c760b7409f81031001190e56787230d25079e08081e68c1f02fc247c0c100150b8601b873480630d9401841e782de04d2070c3fb01c202bc34d8a4882832ca4325879f091e050454980dd0c1e28720a0cb3f066e0504324876103ce1e041738b3f0c860b8450e87d701b6260402788008c1f0cdc59f456b8c5218ec0f187a313bd123e0f3877e85c319240f3878103c60b9c59f860f0c86287416c88cd01ae036c31d8629001626043d1896f0fa61e4429d858b1019079e325879f1526123c0f38b3f0c1a190c19682e51692037437b82e1109a18ec3148637056a15ac3e687cb0f1622e43e3478b8c1a18443e6800b0f960afc4ed80b10f1e04140df8683004a23e23adc02d0a09123e247875b1012079c0f8864b0c220af4184878a90132cfc0f386b10ce229843088643065a0374172816913fa20223adc1e702821844184882d0eb5123e0f386490c220c24416879083cf05040f38b49091e10cc3af448f8f56123c30887c50f9a20b458d867f8f1e16d6180876c894726ac41e448f8946192c3cf864109c213ac59f867f1692079c20d86110c86211c21a848f057a20b40c985b50f2e238c3e545b58c220af40c9882d0c92191c4d689a9024a19043e2878f0f6626ac2da83d7105e141c125835706e20e12423c64103ce050430882bd105a064c3ad85b5138610ea0f3c64b1526079c3cf8643167e2d2424d80dd108e104431e8635066e216a0f3c1e7094718444db448f96861ab44b344138d5a253a0f3c7ab15262cfc32586490c8e1834308864316921e7c3e280dd10d61f340f386271136236c20987b306d2128c2a68429118e1f2c2e7854f057a20b434181930f1e15f4247896306ae18141e6838483cf192c3cf80dd09c22cfc32486470c22079c3d988c71372153c3e5486b81ba1f14338864103ce1ecc463886b0f95231e2148279057e0d2c0588145029a057c4d4854b020e092c0198371118d079e1b9889b0aa2230c1e481e7103d21ae2e786ad0b4e21aa54cc27911cd2a4e0a0875e909b0b940b481e91099209e17381e3104e277c16e4a1d85ce078c16b41518cee054220bc675082d27f61aa86a50116128c039416982ee05a4039486b89c2153c43089750c02180c435809307e1274e2508b1690e319040dd8870935f0c441358344930b08a43aa4801914a20024c0c1e311ca01cc31d82958bb22252030c29502de01824b3c6710b9e153c2d38b3d12c318040498602929f243c2d3886106ea0e344d748e5926e21e243ac1db10e922de18785bb08fe1422453c05100e520be13c854a904f012417381e305ae0b744c28a0d109e04123d1c553116d148e02480210216213c01582148a07159c4e9415189421a920a0c64302a2050428186470c962cfc35b852313c21e8c24d832d05c61a9428486370cea209a291c50302822cfc35b864b02a2))) (q (q (ReplayFast.packedGroup 6 0x16f4299850e908700bc0054437886e0b9c02a88d311d2210a4dfc19b10152406348850e838b00dc0e2413f88d61a12099c661027e078c099804f06651c0e381875087ff1f6406e8764815b02b41ff48718aa621c23dac1ab0f6921a613288688f3719843cd433385620cca297c6550a5d239632e88e4904f1564480441d8ca6107240fc627103d04fe21b813e87e719341f947e58c9a1f923cdc553104d1a763298aba8c1b198c34e41e78c1a079a297c52f0f351a6e320869a920310d448049078282241a06fc2b501bd1d76029875c8bf719042fd48f58ca623d2411c54f104526e632e8b44936f154c59a48ad828222b21f3c65d07cd105e32c84168f2f13ac3cb487189c221c24d4c04f0429268615582be933b15240fe49838bce17ac1d883de930309f44bec1530695194615682cc822319441a38811022223f2462c663118925de56c850091b7052c46d47f7868a0d1c13e826b0fed257e0a589be929f00fc0fe411182461b2a06fc0df022202ba09fc43306ea04fa421c3791085247e027810e921709d44f949058afa226247cc62d0af523be042807d0711210e2b0884291d7059429a836b0d221452474c66111d1236e0ac86e291af1a2c1a08730917f16ac30548a9876212e244ac2590bb9211e12385108e63211c3d546db8db61cc2434ca3715d921860d481a10e890f1634483c510c1214e2718500908f02f4429875f0f8a1f340ae842d0696211c404881d112621a411989ac90a71f1405e885310121d7c0ae881d06960c5c43483050eda02dc15f80fb055221d603e8013143521a618a815d057a0b0c50f82a9055602e44ca86c700fa1cf437889a101f1214e216875e909f27a45758a2a902b27a451b8aed14551b2e00c88ad01321b2a0e2c03d038902f605e87ce8f6b066c3da46cb868a0d1c4298081047e1b2a3b8c34b0fde1dc23fbc1470eed1f962de8a02817b02f43e247b789c6168c48f47778dc61b345268800817b02f43db879f0f561ddc3e6453d8a7a162c1eb897c8f6f1eac3db8afb142d1f7629588ee8ec3122c3b047d583762ae23dbc0bd0f3d1ed63638a250dc51c8e39a819b0579107620e853906d628f21eac9830b8a1c8c3a883d50da51dde3338315124e1ddc45443f38b7a0fca3d1c2b910291e6e0e689768f23269c0214789829a2bd23b9c08302c11cf604087888c1f295c15e82c313d60aa415586ec891f0af416182a90556281a05ec0bd0f9d0fce2888613133d0b764828406817b1f143d5879b017a0fcc30782e70fee1f0c16e80c50ee50b760f1866105ce28743d182dd0a4622fa1f9c3f3091e1f0c3e487910f99123e3cd80bd0cc6123c42343f38f560c1439e83f28ee7121c203861511291dbe2a982df10d11cf605e879b0c1e1dbc20f873c8edf078c33082e711ae1dba39ec487017a1e6c17386610c1e078c4c0460f83c6198417380dd11be287442c852300150fce1f986410c4218a43cd82e7017a0c143e3860f01ba236c16e836903861cf2247c2e70fba02fc24743f3860a0fcc331860e8ed70dac3d943f3860a0fcc307475d8ac223aa307c7c30f92183c3b643f38f360b9c06e80bd161e070c1f988db06d21cf639e87c889f714a43c743f38f3602f418283f309f60de434687e50ee6183c3e9468d80aa0b9c2af887507360e641b1800b13be035c0868091026913ee17380bd0fba1f1c2af82e700aa037408682b10ce6234c09a884f01222a3410f839d018613ec053863e87e71e6c17380bd06ee236c34682e703e20ac424387b707e51a3617387b50faa1dbc3db853511ce055c4268261068e1a34158830f0d2221e416d8075009e035c3b5899487e70fcc06282db0eba1db2247c2e701ba1f7442c848e82cb14d41b58b0102c923ae1f6839a91b70374485479b8f361f1244dc12b080d1e6e3cd87aa87ff115c1ff479b8efe216c44d879b0ed92236187897e90b7231c50b481394ae13d23f7c84d10b51f7633180dd12161f4408587dd06ed1da647587688fc7135c40947e194ea1dba3eec04b13bd1f4633180dd0216042404481348f270ed4489460f82ae121c20f834b10120d1c25b8b130fa2183a3c8c667090e107c493846508be170c54e88090b8220f40af834b0f13021425b477586061e3a3b8c2770d991d760ab8b368e7b135c29585128ddf1d242e340bd817a1f3a147c3f501321022141c1b3042a0a0c14780728d8312344cf40bd817a1f12251c347068a0204132816085c31b1c37e81d282cb101430a86190d2e2cc428940bd817a1eaa070c049018205bc082816500e502f63b881f105c2106c074873d0d821dd407080c501ba02f4241848b090e1f643ea86670d06249c53a83b7095a1dbc1a585c30eba128c13983010f21128e245806b130e1c2c51c40bd87e6046405e87ef0cce249c54e889310122b3c25140bd8f12101c205861d0c2a0fd41b586930f7e170451682bd057e1bbc05e47898fb21ed43338927153a170c404846508be170441e815f15511dd620d84350f861f243e684870cce249c232845f153a267c2e18809112616ec2e087cb0afa20f42b0815f133a180239ec77105ce0b8420d8789018a037406b80db0202040c21c87c30f92121c20386150d2e267c158830f0f961584452821f043a21f416a800b10f2009c39e476b9002064c10a81c303b6144400584df12bd) (ReplayFast.packedGroup 6 0x173c3e444e789ce1f22270c4e10f910de628583788bbb142c2ee45638a16158a1bbc50b06ed153e2a787c88acb142c2b24a3985321574305412382460d1a4b5c03f12d50b0605c82c08e071c0c2e44875945e283c43a4285850a2a5a51ac25f0bb928ce0d08a2090eb2c1443a4a2980aa0374354885102d128162c488e188d21a1a135c26b06862384502845f025e20f2080c16902022142512c05505d2087a50ec81b0e491aa621a86a894170c841aa4a0385c60a6435a897b0cba22ec0b48a8511c927e60248a8a842f076c10b40f7857e0aa4161815d01ee03ec1a3834b025601f40098b3293cf1ab443349c58cd6117c34049a98c5a2b2a073c06d0116039a441c883102d22062a18880895f0b9c15981db135223921d7c58f141e1a0c34385ed0cd612bc1d749bf8d0a280c34149a3868a07e40ff8125048e268a440c593034a230243ac7ef0e4919260a780b711ba0afc1a58319062e0aa4161887501f5107644080fa872f206c50f43718c8e14d41b5839681ab0dc40e680d4806f153432481cd06d6107442989170a2a122430d84df09ba2b74167824b019e00da4dec19705520af2468c1a111a1268605989a091a3163c53248af89c2234205ec14107f2103c45784a10179096e134827b0dcd03661fd80d9082900de12d883d0dc60f3c3638037071126362be81e681a70b3c165812b01a525f633a8a910d45253e4d78b0511920c4c47948c9941e28bc582883d142225f22ebc6750bad193e0e1885485bb193c16e48b784f607f212bc6a304ae15ea397c5cf1535102e29c894e872f03341cb88c9116e102a38ac7150e5d24a61f68608923719ec31f45038cce191448a8695068a224c2f0850290071974401490b946e240634384650e4923ce5178345068e051c50847558cba0b6448d8936882f1d541798416915b162445648d78aae22fe32c8b2c915b14ec4604407880e1014068898c8c1f09c4307428383b60a0a44fc55d117d227632e8557113d220e0ae842d08d226cc1208a2f0d0e1a1450584b9076219a40978af6852b078414a479594e628dc3ca486d82f205a405e48538c920dac29a85128eaf049459c4751959a171a247c31313790ee60ac85fc81e30d1c07888ac8677235c0d58a1e848b0c44132834484671a2c3c787cd04660cec12287c5085a05741a5827304ca207451b831f02ba04bc2da8b130966242c05c80b308be26fa122c33b0f1e1a2c1a084ab0d661f2c544858f106e23cc4e287f5029628dc34186870cd611b418f83b904890cee3c78341091e1f1435987cb151226bc3fa834b0626056443642338f9a1e3c19d875104661f123a8c78f14ce1f1c51b865d068212ac33c83370ea21a8c3e585bb1512163c2f488370d06240434347518aba197433c83370d4a1a8c53e849f0ead15de2d4860a86771f343c7879f091e1f14153833b0f860afc05c88d7146a28dc188895f11e615da19dc78f06761f2c3fa8679164915de32587c3084e03343e5868b06960d1c07b80f904e60994187831300221b8c3698577055a1d441bd82cf0b8e0dd40e1889d0f920dac29a88c8891f05741a582730392207219dc6790936220c520830f06720cec039848f11ba1db22d2c5a510a523be0f18928842f06d410b423391de08cc4d949b9818a22b24d8c7250cd628b246bc73511ad08ce2cb85870466242e15e8a1f0c2e1c9422f868491df298c15f80b911de1a0a480c66b075f0ebc23648f78ce22d02477c66b146e1a0c343861708ca1c9446bc2bf016604ca296c1ad0a5921b647e819b10d91d5e2e985cd00e60ea414d85a90ead21b647e81ab143520d613a890b1562179a40dc1af14a1204e2e6857a872f195c47b405380a60e5a401c33705b11eee2d4855b0c01123e401881b08e6123c2e683a88aef01f4136883484b315dc12c85da8c1f14fc0d281f8815b15dc2ba8747015a26e22dac1251361123e40184771035005e11c8237002e016a21bc57713c508fe2cb868683b326544af85fc832307640c841e793f21402099c7230d910446099878f022216d2099c1110f8e10dc40984ab0c8a123a088c75f086e204c463860f0efe1f1c32287bb0f1e1fdc3e581e7026604443cf41e78a4e150443683e90f6504ce3bf82e70fee1f2c3228345068e054c0a38805047e090c34a86990c2e079c15f87c9016204ca3ddc7c7035a0d141a3880104ca21aa307c7c70f9a0d1c50c89270236279a247c1ad09460d1c15e8617024d10de2478a17061e0c543cf875f05621f1c18b83191026235c3e5860f086e231c3bf460f85621d7c3dd87b30c1e1dfc17388d30eee23a43e181530f92108c1a5836b11dd235e4c08776891f123c409c64511ad123e3e389010ebe0c54187879f0f9a0ac43338a1d0d0616243e584370efe06a4463848f10252876158853b15c210dc3e549018f8e0c543cf830f0c8a1d7c3d987bb0562183c3bf82e711a623a43e187c90846135c1b5890102c9183e0d488c70c1d124639984910c85204e0d488128f770ac429585430a821eec52c877c8843121c21043e196260f8425b4a0780da12a2281c893124e0edc21f85029407117c4f549fd9126249c51b83b708d927ae2cb85870e5523de06688f68e630504398470d943e2ab4059870c93cf067c0d781ad057e224c5398a2f05561be247bca3311ed276e2718ac8939b)) (q (ReplayFast.packedGroup 6 0x1eaa0f2c1f115c214dc3d586410f9a079414fc6670a06231c18b8319144e1db43698301137e1e3a0f2c1f115c219043e6854d0f6614dc29387ab0c8a140c463876d1126249c1db845d03ca1d7c0f4c9c70e1a26520f2c3e90c821f3433384e10d16177c43181e502e607a4265400989c2172c4ed88a10b3a19ec2bd8753001207ae0c5884283d315f423f86210f561a5c34983150b76159c3cf851d0c0a190c18081e9087a281c14f41e583ca218c06e88c306e610440f488b083cb155443183e9134a197c1b98393118607ac1cd836103ca0ea4453894102d6114a253c455094d1a7635c817d02da1a7238fc71f0e75255632c8a56923f1acc1308963068a127c4ec43af869604942c785e7075e092c46449118b76146a0e0c3e509a500260028009038123fe51e81e311be0dd2475c1e31071126649e86f688b329dc3b642a180e20a82163c61b058e144a229c49909951146228845288af115c22c863e919f0fac0be84d087270dcc2188392916310d424e8073114e0fac1cd4091899a0244264486d8cb6126c4e7481d87d2182a1ccc39b07320efc1d447c589361a8234ec07305161744304465790c605ec269464d8c9a23aa0b2c64d02c91096326869c880f195c2034371884a0dc23ddc65301ed14e629c896a8e630ba4467470b8c9a2732135c56104d51b66174891e81b310d406c429782ee0a5a361c2e514510f8e1f187ba8d7f01bc43644ab8aba25521d0c6bb074110e62558438887712ac21d447b895611ea35ec4ab0d850fc625583f0894f12ac25344a589561292268c4d10f89132e26587c4899f133c3e244cd899a1f12264c4c90f89134e26987c482f305e43e2417d82fa1f120b3c1670f8905ae0b587c482db05b43e24495892a1f12239c4730f8911c623887c48987130c3e2417b82f61f12219c4330f8910c621887c4897f12fc3e244c189821f12263c4c70f890fbe1f787c4898b13143e243eb87d61f121f4c3e90f8912f625e87c4893b12743e2449f893e1f1224cc4990f89125e24b87c48937126c3e243e587ca1f1223bc4770f8911d623a87c48d671acc3e2417382e61f120bac1750f8911e623c87c4897712ec3e246b98d7e1f1235bc6b90f891abe35787c48a431adc3e245178d7a1f1222fc5cb11610e8635686b90e610b0632085b3133509fe32f83730a41046e08d82be84d70a6448840f788462c22022c42d02ba0d2c40e80450d0e1a1425c8a5f058219ac1d885e306761d12022c15d085a050407b80b913420d2c40e824108ca117c02289b10d9e0e8440588ff0676287c39d870b0e9e05fc13f85c700d201f439e851701f2100c2494045885a26ac22f846502ba0d2c40e80f7136209ac50880b90db201143ab490195121f2a391ca73120107660ae834b103a0904404872303b12a2e34884b28e470574216834b04e603dc05c872314352876493845f08ca202443447318e621f3a4c5ca1d0e8922f645e837f1315233e0b481df119e2142542c2e71509048e153814111fa0afc09182cc950b035c1f34a818ac22a0253ec2b515fd235e29d8589115a1a0c0d7819f0c2613c44d082c10766244a38ac4e903ba235a1d6c3ad06ba1c541ef48cb8abe232a48fc177123d29ee235823e94df164c0d6852b118114ce299836b1529200e158880294c7298c4164a6d8496171a488c2e9122129962a784e1117d298632c85cf0d4503661b980d894b3169c4714a578b9e1a8252ac04f0219294632e8a9a8fbf177c3ef8671146b196451a4a4d8b1629ba51ac5cf0aae258635189611031282649e835494070cb4501497b85ca25ea02dc04300b61b7c36b49bb84e22bca1a8c2e906a221244d1c0db05ad1a762de853106d6282434e46cb8cc22ad2327c30f0c9d0ade1a581a1134508ae06d80728247048c3654191856e08ac0c84297852e1a9a44ac8fd10221c440d580b50265122e4ef80dd05ca0082093c48b024e12ca1f6c0b713750b0653989a114ce222c3428687057a0b04335819f158d014e2b083ed00a51a761b585350b7a1a740628b2f0fc9142e2858a3484a7142c12947c98a16225212cc50b04b11cbe39787c8852b0a543e448af915e1f2244ec89d0f91105e20b87c891af235c3e448bf917e1f224c9c50b132523be47787c894832abc3e448e991d21f2251ecab70f9121c643887c8878b0f143e4476f8ede1f2234dc69b0f91278628589e0907320e43e4456b8ad61f224c2c9850f91208e41187c8903f207c3e4487390e61f22209c4130f9126de4db87c8904f209c3e4479b8f361f2212ac50b04a9086e10d87c88ea71d4c3e44887910e1f224f7c9ef0f9125d64ba87c883d707ac3e449a5934a1f22471c8e30f91219643287c8921f243c3e4499993321f224cdc99b0f91270e4e187c89397272c3e443c987921f224c8c9910f9124ce49987c8929b25343e448c391861f220f2c1e50f9107a60f487c883c307843e445198a321f220eec1dd0f910dce1b987c88ba317443e445d98bb21f222eac5d50f91172e2e587c889d313a43e441e383c61f2232cc6590f91197e32f87c88aaf155c3e445538aa61f222acc5590f91198633087c88aa315443e445558aaa1f22414c50b105107b628581ec8bb7142c2ed41ef8a1607ba292c5250f91147e28f87c88a3b14743e445218a421f2228dc51b0f911fb628587ec8b9f) (q (ReplayFast.packedGroup 6 0x218c0864191805a03f4173819106420d5414c87ca85ab0fac0ef802d05a90fae01682e70e7a0dbe424834d13450b5606d82d3117601ca0c8c05f005a1b2c16a81910e790b5602f86cb05ce21241a680db05ae06460e181018a621f3c24383f281fb0dbc398405f805a0ac4472832d117500b636582b100be06440ef816905aa0de4080802d01fa1f6a16ac2e701ba295437740fd85ce18343e1402d87d61ecc02f819103be0424158816902020fac28b80fd05ce036c424821f0a4e01cc16a80d70d9610041bc81db03861a34540802d0a421ac400580c107fd00b62008379005a002a28bc2e709b61c5c08643eb82021b2c0c881c305620b9c1ca80c509b61f3a1cac42306d614d41a8c64713a10406365864700be06440ef810903860b9c1a88395018a036c07e8849043e149c080836b08462742080c05f0322077c084839501fa0b9c06d8849043e149c03982d501ae1b2c1a8840106f21a2c0ed81c30f66002c3468a81005b00b4080439580be06440ef816905ce043402a87b305ce0d4428b86ca82030e5408083ea86a3017c0c881df02d20ac41738351021a013c37787c286a303743e1410982d20b9c36c822b0211064615882e706a20854024804f127a21e431682d701ae036c0c880728a2f108c0b286b9084a1f2a0c8c19100150b7629987bf0d76145c3de841f090e0b72299c4230a66059435c87f28a67059428b43538eb62af2081c7d702061f6a02fc6cb05620b9c1a9834f11b2017c02a8863144a2a042af82150a4e070c08086b105fa0ffe3e587c70eda28143e641018f9e04043eb810392f21f4a080c48707e61f2a02fc2b105ce0d3c46c83530d96040420d80e90a66216c06b80db0206085410f81c303be076c3a7856300e625ec35d85ff0d4e002c02e805f07fe1f8443f87b90f82217c3c6487f91ea05943f547e18fc21f6a42dc2b105ce0d3c46c83530d9610e43fcc81d0a2e1fe2326c7bd0f7225e43e04533869e0d4c15882e70a66087c4fc804f157a21e2299c2b105ce0d3c46c86cb0aba14cc3fc84390a2d14ce2ae82b105ce0d3c46c835308361b2c081821503861ecc3e584390f861484299864d0f9d0ffe062864707fe1efc1b588530c3210223fcc8d90836136c16b81c30f9e1f343d987cb0f86199c326c64d12d91fce3f887f30f7e10943ec474f903a218c2b1473d85ce0854398804f14111cee1618a370356202a0b5c17902d601ca38ec3790b6113a650c81af033e13a234cc62110321a922f6c27304ca1b3228fc86b0ee113a639d874e8953070c483427f89d2077413f44218d9221aa1dac3a307ca133c0a184a886bf1a0c1da835e880f218c4ad4069955a1b32020c0690f9a29d402083150f56101617e876c87ab0df4258436f850e05a20eac1bd119507161b784b282ab159c2e2407988de12ca034c041062a0bfc3d540418842121c20f864b0ff221fc34c889101a2033c30a866f0cda16ec1658405038609241b4850d0a3e0f5429384b100d21b84035840713fe1b5438083b307160714020800103a901a6243864b083e21fc33786990cda1fe406888910596092430a84050a1a0f5425884b7038616ec1b4851f0a4e2b6c0348a3f02aa0e2c1d986cf0e6e11ba03bc07700f212da1b7c083096101a60348487083e21fc34c873d0c2a19bc336840507aa0dbc258871b0e3a1ccc3a583b70bda171240ec6b902f60d5239ec4870e79201e18a81228edf09dc4ee46cb85c6078c3654753834e02e44074039807222da3a7c6830c2e184c334866b057e13c434380b507662a8c489473b8b22160c2c48a2f109a262a38bc0550f8115a62b485670b451bbe331893d1286038a263c6b9098d093e12781ee8d7f1aa406e86bf026905be39986ee81bf035c05f816f01be01ca00dc01d00360b0a33ec9e9144e1b3413383110689175e4a5879e8b631e6c06b876e8b4714d44fa43af875e0d120bac17500e5105e2d1841689ef07e42f381930afa270a24ec4ff077e18021e9c9eb158108ce0f88232875b05b424e84d0849b094412688f90bad0d7626683c109a10596211848702c900562d88271034a14ec2c583ad0bda179c0ff89d513ae13dc1eb83d3002a17241ae87170e9d0eb629d858b034a09c40ff84f70bda291400a838307590cfe19f849f0d4919ee32289148c87258c303417d82da05f403945d1822209be0d68a2084c70c5407841a387d20e6a0cac1cd007e14e420581950346098c13788fa898f0fbc2638a088b97125c1d444e58ac22072257c65b09361a9222fc65d095e0b9c10f8049009e002c49b82b510f1114e24f869f114a1822208c66111d50c061db85670e890a7e0ed84e483d711c40f4c4750751079633986410d6e0f12030c7ab03e2149c29b85490a9a2b843e587b309c20794497829f07d210443e680610ebe07a428140618a6e07c457084e10a9a1ecc2a487cb03ca24bc22f83a90f56149c14f83e908221f34449857d0a0213fc030830f062a1e7c33082b10cfa115c31f82f907fa07aa030c5270a6e07c457085490f9613842a687b303ca24bc14f83e908221f343d5892708ba224c2be886308be0ea440386050ba20d1c4bf81450f1e114c03980610601117e2a487cb0a6e07c4570852703ca0022208c6730d6e1a2422f847107510a7e3d5829f0727216c3e64301918e1db214fc537053e) (ReplayFast.packedGroup 6 0x2aac1ec809f887e12da043c12f062612dc1be81b280ef05340af86e2802f14f4214843906b2027c0b785850a7a10a4323854109ae10e41ac809f02de15c42e0807906b622640ce80770dbe1ba42378aab002e021c0a682390965021e55586c70b821b4c366873f0dfe124c25984b106860df40d982ad0ca202841da407788521bf439c834909261b8c03b827302be0f6451f80868693191c214814d13d206cc1be84b7047304bc1a3416f8e661b3c1a487490e6e09cc2e3846f0ec220f204fc22f09d6164c42f89c50f2a05ba03cc43906b2135c2a0864708520dac47a850f122e092403c87e30b26205444c8723033a1bfc0d940798c8e150421488f509ae0dac2878249122e10e41ac853d013e275c03c409f8e661b3c39587490e6e1e242e3846f151627ea03cc6470a8210a447a84d706d6143c124891708720d6c1ac809f04e604b40bf88990b0a1b3c39584810e6e1e2403c412d8c8e10a41b5850f0492245c07b87fb109e1b8c36382ad07ea0ed207bc64706d6143c12481b305c21c041fa806b081204b407b409f8c8e150421488f509ae0dac2878249122e10e41ad83590a7a0d242c28571113208e40ce845505c20fd41da809f081111563fd834b02be1b721a4c7330d9e1cac3a487370f12171c23783491556284a21cc4d70a8206b427a44258496211a20cc24703a50ffe26b89890a1e09244c385c70ea21d24242873287f719642e7896082eb242c34181330c2e06ac15e416782ce05d21f5c1ad02f101063e180410f3d04f622a813d09490f2e359886c876b15bc2b641d18ffa07441888adc859b0c4c166436f8f2226721a9c34302450cf63fb8981135e0c4c3bb43358b9a15ec17986a28657175435542dd9372041216dc4e10a0a141c2a785b885af15f427e84f91222179216ac47f0f750b4e1d089ec85a319a43358724855f004400c81fa852b0abc577427f84c207f20f9c6f104f607cc37180d301a20b3a121c64b0a6e17e2080c1e30ab20402115c6b909c908564e38a1a8413135c2888a5b048e0d12103c1db0b8d080e33c813a84031acc4a641db8496090c1a241b38a1e144c12481d2834710b4324418d93420b84154870683130b9c330855303c629f419982df14f105e615e8a5312ca0aa4155801b0f2502fe47a80bf0b4505962ac827e82871acc257413b8d662982084c4e7123502a605483e682071ae40be835482030b8c195893d1092246202fc56100bd03f624b8471099d038645f85cf0aaa0dd429240af83c61984010840105ce239449b863b05ae0a5411540938c7a18bc43c405f80aa218c0d1402185ce1f0c06e866310b202bc07e830f004210d402f837703c6237c4b388c480bf1f0c07080fd056a024c05880dd0cc6040c20c847f061e1e0c02f40e18f86037433182e710b2002c3e180dd01fe02bc173813b01c20404084413b809203f405782e701d2077c19e8251042a06f408887ce821302bc59b80fc82071f0c31e83fb0cc60b9c06e8859001623140ef80e101fe03f418780af068e04060ab876c8043008407e8145061e0d1c057402181fa1f0c06e82e7021a008402a804f13be23140ef81e3020601ca07fc0fd0f86198c06e82e7086603fc4ef88c503be078c080813500e60fcc081c14306ee2572080c04f02f2043207fc7c3086603f433180dd05ce0084291817905a204d207ec8d30f8502be01687aa81270b9c3e8843301ba0fec0578a4902760f9c253404d951a024c02640bf84920b8202fca850f9d014e2de87f504ea0c5c18c85eb0696179c1d880830b0227fc36040478a6a1eca017c2e703b6085c45280db066a0b5a016c2e70d9600bc02a805f018a0374016820f01fe013c49e8355008e06340d981b5040608140398a4b0f861f1c3e782070f1d011e016802f00be035c011800a805f0b9c081884b02d20624017800b056a035c07e810d017e1db419082d7005a08040e182e709b61b2c46c83550f86011c1f987f8808f1f3c08087cb0d762032017c103109605a401686cb05ce06f4017802b004e03f408480db01ba21240398379043a011c16988bb098a10e40298164840f217c16e4189805a0b9c0c4836f10f9081619589a28207040c2b0855f0f961f1c01681930d962264541858b0f9a0646184878e82cb06e43e584fb0f8d040e016820504221b2c17387b3020606440de802b004e158c07e8a0301ba1f3c3e1816502f62074087893d098e1a9a0c8c02d040a084436582e7001606340d981b5118a1e3c3e385630f86280c3e7816510be05ec40e86b90f9a24f418583ef076a0a5a081c2e701ae0c8416b40fd85ce21440b4810480bf00b41738203009e24f416b402d87960b9c1f581c305621b2c32383ff005a017c36188d90f7a0c3c298842480bf06443e1402d87fe1b2c32383cb03220b9c16a80fd040e04141f581c300be00b4158837b0a6a121c3eb8425061e0d5416d810304120d4a243c6cb0a6a0ffc1e582e707d6070c15888d9061e191c21287ca87ff064402f8af10fb50f2e07e82e7005a0a6450543b580ce0f2c1da419185ce03f416a819107e6081c01686cb0562017c1f58105021a106c19083fe884b16f457e896c87ff070c1aa82db053208241a983ff090e1ee421287ea890f23d432643ff8f7a23d43f343538c4218b41a9420787d603f401682e7009e081c50443f380aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd401f40398a6e1ffa01bc1cd0a6e192c41982430a2a1ffc09584df00720c4401e8037019e100c034827904ee0d0c37083e080d3269c0fe86c9147e1b3201ec5370ffe00e412184df0c360734419864b0a2a00d40748311062a04ac0e685370c9601a401e86e70de600fa034c64b06a6269c33e82bf052a1b2201ec76f00fe00f4034871f06d901a659084b6807f034c04c8810806700cc13f4039807e090c26e84df0c26186c26a81cd0a6e1ffc297864b006a03a440882bd052a0abc55686c70de2034c01b8a2d0c96204414a82bd032620b43c7803900d21fc418487ae80d31f3418485fb0f5100e63258039048207ca01fc2430c2614bc01a80e9007e1fa448483b4807f090c30d825c8073152c0fe85e70bd601fc1d8836f0b361ca436b4035827e00e401a842d033a073429b864b15ca20cc12185150ffe031406584d509be0da4076824102b60db41bd803f0a7206540c980c700d21e5c0358aa506ae25c4283843b0c4e190420a87d880d7090406580eb085601aa01cc1cd0a6e03344194035827e074401c819d09d6073429b864b15ca20cc12185150ffe184c26f8035085e0db438d87530d8d00d629b81cd01da0904065809f06da1c6c39086c70da600d415789c8813f090406581cd0a6e065404f80eb00d60d0c46a409f807e020404288d507160abc368871906bd01ae03582808073073429b80ef1066090c3ff80390592032c30984df09ba10bc01f840b0a7203ac07d826902c6027c00e838b07a2178c41e84630d0107460e880698a6e04fc0e680390c960b245728833081614e4065826900d10b2629b81cd0072192c57282430a2a20cc26f80ed06da032c13486ea83a31f3409f819d0c82074416486b713da28ec59d42c9833a04fc0e6853703e21ef42b285390486064c26a88330a0206543cb41d1833a073429b87cb0d6e169c2ad83e90c8227b4305860103d615d42fa419d8a5e1f1a0adc71b0e421b1c36982af02b503be13c81cd03a200e44d3809e81db102c4d389e481d703b407582af0592090447d40c7827e073429b82a71296254455082bf0196031c07680eb01de0b240fd8243033a24e43428241155a137434183b70d9a1d0c01c8598827f04fc2978762827f0e243b283b510ea0ed41c484eb0eca0a9c121882d0fde28bc30984dd0e2204fc3a243b5854e073429b8aa1057e026412182af09be1bb21cfc2af052a1bb21c4c2a704bb20b43ba4003852a000a0c7c803153602a412e818f03d90e1613889f28707125426641018202061a1bec3e90aaa1a721adc55d03cd005e295801707d50d262a783178b521272186c6b30936255217dc55512e9057e2328645068a0d2c0af84ad1426159c54e42ad8526199c50e89bf0f120d2a149c6670b860c5c281426585360fbc302425191261cb42c6857f062e0c64464899f124e08fe21f846c847316ac3c742378e8218fa11ac6470fb908c62ae87d48377157c0dd8a2484470e24521838484370fa432b41d3861a1e3a0dbc1b70f1d016e51b89bf0cd60f4c515400f846a08dc00783bb00b502360dd878e80df182456983f1163201bc04681c790fa07ba0d9c58f0bcd06763238afc830f15ac47441858912226a0c1c34504e628dc25186d3145e27ac581872a82df28c4122881508ca08fa0a6c0dd0c4218a417286f709b61afc028893c825b19e440c86aa823b2b3c0e286e2814719cc1e240a191fe078c10d409f839a19542fc883309be23ea04ec2930f1d021e17d878e810711a44fb407984a21a8a03bc0410f9d00ee01d8389010603e200bc017102e01e4132801702ae191c2a0842911da10e41ad83590a7a135c03b80a1101227a40978129096e0df44c4850f010e22642c287330e9229b2043c19d0462074c170811d0dfa026c04e83b50e6501de32385410852135c04f808700ed028626b85410c8e10a421c835b00f2099413986cd0dfe1b8c00b815711da02840c186d30e7e0d6441e85851132067411881d30d9204b418a8493096e0df428783b5013a028c08e40a189ae1504323842900f209cc13286d30e7e005c0ab88ed0872262447a851106fa028425b8691092501e6473801680ef0df428740178c8e150400b826509ae10941a2401788720d6426b85410c8e10a400b850f0a220df41bf81b300f21bf403b84b9013e053423787370d9e161444c819d03a601dc1a589e915d105362c988c1102a06740e940798c8e1504214843909ae005c287837d0a2201e41ad8359029a05bc38081870c3e061450a409f813e12e20c3c18707ee0274568416f8852191c2a084d708720d6403c80170a1e0df40a6837f036614441ad81830c3e061c39985850a590536374816f0e6619a4336846f097212c40a68789164506ce1368544830f111422084b08307061415681d282df111c22184b0802f10e41ad83590a82191c214853d002e06944eb826d03f2151428681c7007a0e0c1ff84b7029a01dc36e87050445005e29e8647085210e41ac835b002e0e7c050814d02be01dc3a886dd0e0a120c3378697068606b426b8223046a061c0c1861f131211041ea40a1887214f41a380878852191c2a080a1073e135c0b786ff010e1d44348868f062a12cc25b844106fa187c4c481850365021e32385410852135c2428087096612dc221844106fa187c0c2898882df1d2c4ca85c68143) (ReplayFast.packedGroup 6 0x127c452810e80bb017425d86b70b9a167c0608607093e19c41268073011622d4452828b0796044c32e82eb01ce0484089865d0d6e19641e5875f0f3e1f0c1b887b28243044c32e849f0d6e17342cf80c10c0e2294459855b021d044e2bc86b70b3e19c419a410f8f8e175c3bf405d8d6e167c338805c8183127c2cf86710d6e12f41f789e700e61894310825680c7167c35085090c5a0bcc2bd405d93ce1894310833480631adc2d684750c0e07044868079116900a61c4879e803f0bf400f89ad0c6e18c40748031060a00a423984770752017408887cf05e20cac35286ab0d6616ec087405d806200a4239847707520ac44d683050c52007c31b8631023203a402e87cf05e20cac35286ab0d6616ec3e582750a620d2c3fa81b30bd604943d389af0ee501761cc8383037a0a32014c2b1135a0c14314863d003e05c406086310c7603a4089817300c6009c014805d07520484283859d0ae604b41cc87ce824318f4089817300c60ea402e86370c6204443e782f1065604b42dd85cd021f1fb441a87ca80630c141a0801f135a18dc31880310f9e0bc435286ab0d7a17dc2f88629054a18ec41582bd032614043e34031855a1f3200fc9ad003e0a9441587c6803f26b418282fd0c5218ec00f87cb04ea1f3446883af0efe151c0ea87b2803f0ac417e834100621e7c0b880c1057218a431d801f0c6e18ec17b82f50242112448e810f06ca204c1d4410f8c5218ec4a48506803f007c0138029021e14142ae82ea80630ac417e89ad02e20304314863b01d21f3c17b839902220e0c0de855d009200c41468505075200a4224812087331f2c13a838b90761e7a17ec2fd0f550e2649c877e821f043c082840d144505ce17b812082e326b40b98305056205c43d5816f8f3e05bc3e6403180c600c21c1c79f0efe0c544bf437f8ef222ac3c2418383060c4c1a58a2f14f621a20a9c15310790dbe509859711250d7e145881c84030fa41004183848a0d1c46e8147030502f621a80550ac2269432f8373017a0e62073c03701cd027e04f876c86af11c41c14353854e0af44f489af0f690d0e1a1846908090d0e343833f8b1e021a120c0b711ba20dc2da8241063d0c2607f840110c6015438e868c83af02dc3b6411f88d6047a0ccc58b034a183c4ea89d703321c0c0eb41518cb60542183c357131e0b5a181c95f0839069e44986670d2a19ec21f8300832f14dc323881111fa07340918aa10622065c0d3839f138e23ea16dc531055f09d41d7401184da00420b0c16106761b32008c9bd002103ce33882ae802306844cb882d11da07fc00882ab01e61bb2166c23911c50b262a383ae837703ec0dd42af8742033451a42a391561dd2150c0a509c90a4632e833e846b1ae410d41758d0a222c343866910c20af2099c1b503ba0862034c175146e04cc0348a2c843b0f942bb4103853215741718057020508264d08397040f2a9c56182d081a30344166405b8f12016a0e3c3a903ce12844d4418d838e087206ac52b09ae13c4343868307660b42040c1a9033e06bc26b852b02820aac39a86c70e121d2c37e80d5068a0d1c52d8081149d0356536809b8832144200dc1410a5629cc26b8a6f11fa210416182bd00360aa404d873509d21b1c3a586ed02f2081c21785a3041208d428888db06fe06341a380f90eae271c06a40cf8b9a0a04067860707de19d440c86a2851b15744ed42858c8216cc23a8866846308c43c741bb83761e3a117c22f05b50a0e321878e8503247c3c74233845e08ca13fc22f054109ee117890084ef26dc3c74269910e1e3a12ec2850f1d096e4c2878e84870a0c3c7423d95b21e3a116c89f0f1d08a62d2878e844f12ac3c74225845e10da0fec9770f1d07ee438878e83eb208c3c741f392de1e3a0e8c22f13c506fe11789208373258c3c7419d90ee1e3a0cac8450f1d058e112878e80cf08bc033415b84521e3a09fc22f0b710436113878e81f70a343c740ef845e0a8a076c22f045903ae11e878e81a716dc3c740cf8b421e3a066c5af0f1d032e0dc878e818f06fc3c740a585221e3a04fc3070f1d01ae32d87c480d3165c09982d080870aa439d403f85fe1fc201cc3bf10e500d62958178806716f4001c035006610040014037821a02940874033807200cc29b81cd006e07f4138827900d200fa01bc033006e00d407481cd0a6e192c0218515013e17ac1c0836f0db6260a021c039006609e4138878f00860c0c3d84043806609c4043403f8f1e1f6418487ac807300cc01b803501d2073429b864b0072090c28a88330c3604ac01f80c704b61bcc021836b01a6026403540438072073429b864b106604ac04f8515006a03a401b80c704d21b8436a81f500860abc40740c7813e179c2f5858d07020f7c36d836e813f09ec585406b870217ac0fa880e807f00d429b81cd01d200cc01c864b106604ac121861b03fa096c379803f0a6e073401981fd00d309a401c8833025609ec36681fb019e2ab2019c379006600d4001c0e9039a192c12184df054e0af440881a7000500f61f4855b0c1500ce3e5824309ae00f401987c6807b00dc0e685370c961acc55082430a2a184c20186930f9d00ce3258537039a280401b803512721e3c2d587b310c60fa42ad839b0066182a01bc1cd0a6e20cc01b841f0486186c325803501d210a428a836d0e42)) (q (ReplayFast.packedGroup 6 0x6c3e3404780a601dc0308a7f008d018603b80530cce25b4281404780a6011c03080770cce0c540498251135a1db4324842701ee1c9a049c9090cfd01de0498053008e199c03b890903b219fa049c29300a501de02984eb100e024c03b809b0cce19140d386848137014c0238061100e024c03b8319135a201441b876c80ef011c03b833b132901de0238077068d024e3e580930eda26b41dc80468127014c023815900ea01843bf868b02321924213872701ee0fa42fe855d0472023405282270c0a0194075815b0f9101de46e814b02c1018614989c70e1a257c4ca8346808f1d7c04980770f961a2c030877f00a6201c3cf802105ce1004059830f030e011c1bc80550136017a059c05300ee1f2c34580610efe149c403879f05ce00bc1a2834704c205144fc800b01ae1e6c023805507e6026e156819c8127024c403879e81271d7c03b87cb09d6014c33386450d060a4c2be86850136024c0d382b1061e0c644d6876d118e1dfc402823100ea21e2049c2610c8a014c33386830d0a0edc2be829300ee1f2c136858704e61dfc01082e70aba123410b89f90cf61a4c005830f06de16ec06b8a2f1462099411d876d0126037a04dc053068a0c641a586670d061a141db82930ebe026c2c380b3145e054a059c0530cce1a0c3af809b0b0e0d14187834b0d0a0edc03b87cb0166033c5188441056e1dfc010818911a61eec1bc80d580be1eca067c6670d0a057c4fe40b3895a08fa04dc67f00a619141a2834b0cce1a141498683058a01dc27588c7145e046c435877f0602186c15486ff0136062203bc0530cce1a0c40382930b1e1e7c03b83450632232433f407780a616342bf86670c8a09e413e85e10efe1a4c246802080a70d043e683930efe01dc01887cb010209ec059875f02220e2c01081890a62014a05eca4d0f8d02ce04087cd00ee00c41a0827b0696053c50b40818eea1f3203bc7cd060a1db4040811100ee239a040c1a30ed901de13083930efe1f34339868b06821dd413d80310b4e15741d0830503b20b4c30586030ebe0f0423d83a7089e02040da81bd037e1d0417c850b0d36062405e807681031904339886f14b218ec3e4850b05f101f63598679007a0a440dc403b8d661f3a00dc1410412006c217872700fa16243e5803b0b0616444d0839705860af40bc888b0e960b4439280f50a56020421f834b0d26098410087ce80fb082400d842f00fa235c3e5407d80fa006c21386830cca199c3e7830d02760c3c19b80f10f4102060ed85c480fb1a0c30b82bf01660e5c06a403b83521dfc0a084ef134213b42c185910afa006c39383e90bbe067c0d781a9035a109c05285610542181435985bb0f9e199c14982630d2a249c349831905c210fc28884908037006c15f811303ad006e5398a670c2e186c15482a7111622e434187cb0afa164404082c3016e11b421e843f00761f3c00d86b3019d00ee0a082c301721a0c45c82930cf61a4c18c821502820a4c16180b913420e5c50d874b12be05541a5852b00fa05e407c803b112d020630b868311160aa45398a67134206a40d782bb072e1be421e843f01021f3c149867b06062652040c6170d0615f445c87cb054e29cc533868b0d660204067c6590b9e033c140860707ca0ea2089ca671359043e12386cc81fb126c3e740f78efe1f0c3cf83731479039e31b890281c3200c0e88746818f24f41a683ef0c150306063850480c301843d585270f9e153429b854915be03043d987cb080a00c43e686670d720fa41be84e101c2134c10d84cf083610c453b847f0f86204415f879f0c3a19844cc40e1806225143e640c18182033617f87cc81930c2c3b640c18f9e02fe53a8404812300c43df40618f9e0d04030406b8cea1754035408982c615ea031c8110f3d00ee1b588f50a8202fc07b80c9007500c601887cf05fe1adc04489ed0c82169c23c81eb0eda1eac463877f0aba018c14687b7007a064c10681b5041e002c1448a210ebe218c0b58036811300c43e782ff0f8e1dd4182876d0ba21eaa03cc8ab0f8d018e2cf83a509c619041ad405d89b21614279403185fe19c435b80630112017423a828507ca24340e08091006201e409b849b0b76173c0b5807306f21f1c060875d05de1dfc0c785d681831f1c3d984d713c2168c3e140798ba601e430340918112018c33886b701221a644f340898b5a0176031805d0d6e0ea424b847109920244044406380ba018c24b89b50d6e19c403184bb0d1203043af87c7060a1dd4137876c8183018c24d86b70ce212ec34489e701821f7c1fd85270c42189407081c3093e12fc2e782830c0e09840668865035a07e419b837e819b1e1449d81f88183018c25d86b70ce21a243e380630936218c3ba87c308fe1ecc0d68af90f75018e35b806307de1304044c8190ce21a9428486210be6219a031c05d0ce21adc03186a50a1218bc2e9808900e603042618131121a116c1d440c18d6e017406040898d6e017404480c1899e03f40f440898ce2018c35b86a50a12174c32e862112aa130c0b3816b011e022434488670eda1d7c06685ef05da0634519837e811729dc408406380ba19c435b81eb066e1a243cf82a30f8d017633886b700ba1734031405d8ce2167c2e686b700ba15ec4ac86250c5a18ec4be83370b3e19c42e6805d0af6138c35b80c10c0e) (ReplayFast.packedGroup 6 0x3640b28798803f005c004800f0efe190402387cf04661d7c0c4879f054e1544270893302821f34029865906821f0c0b7816b10c6007c3e5827b004620e42dd80d10b1e253c1a582450ee617a2011c2a70282228c105401f8d6604ec1f4845312a9003e1bd8017001219043e6805309c2011c3e788d103421f2c53285cf05f6070c007816f111a04ea007c5cf04da196439789730d6604f43a3834b144e08840ab815d001e07da004c05b0f96005c00f855100a6138402387cf0cb2002411c82cd012e21cc0db87a31085002602387cf002e012402d87cb0826007c270892f0aa2014c32c800907521e8c035877f04da01ec1b1822f09fe008c013834b028a023c24b8451056205ba047c5cf0cb2255404a812c80f7011c3e78659002e1384029801f00b61f2c497800907521e8c02484130b9e15443a0800b08a2272c4aa816f0d6501ae27081d50e2a002a004c0470f9e005c024805b0f96104c00f855100d6002202dc01f002e011c3e7805b0efe09e42a4808f012e068441689bb0fea23b449c81ff05520494123807b14b9025e11e899b04b60ea2047c05b0efe005c00f855109c2023c1528741105a0d8c060408f808e1f3c32c801709c2014c3d1805b0efe152413c801f0aa2114422b80630b76179c2be89c310e6210c0db818b10ba1fd2031c65912e61474355864f0f3d016e00b801f0aa2014c27080470f9e19640ea8063011e0ea402d8a4100160ff411b408f802e007c2a8808f011a08a2047c01f002e13840ea8551008e1f3c32c85d51482002c04b84110f3e01ac20b83530d5d01ae00f801709c207542a880470f9e19642ea8a4100161044499823302de1d7c0b5886300aa0ae408480ab014e041a031c017003e154402387cf0582266c1b080d3078608cc3af8055073a16c40b7886280b7011c3e78659002e016c4f785d5003e13840ea85511266177c029834107461d0431f845107fa112c16f800b115e1414134838f07220e3409f813301de023c18284cb11e21db202dc0470f9e175400f801709c2075402986590a320774005805b0f460ea202dc55109c2266c1b083c3148e1412024c017003e154402984e1008e1f3c32c840111860dcc4ba8ac503860f242dd80490efe07540b2800b103e0ae431f404984f2152427b403990ea19fa00fc01f0efe011c3e7801700a600e404987cb0f660124040801f0efe1ecc02387cf002e014c01c80930f9621d43b689ad009309e42a381a1069627c415b897f03f226040a387ef021d007e3d98341008e1f3c00b80530072024c3e5854709c219642a9801f06ea146c2dd805b04f601242f386af050a263202dc7b3008e1f3c00b80530072024c3e58547003e0dd402d879f0aa6138432c808d03f609dc45781fd0f9a15f416b843d129e283c34383d108d9007e02387cf002e154c27089330072018c3af816b00b61e7c3d9805301261f2c2a3843300d61f34024808d129e07f41e3876d003e2702035c6af050a0d5c03583a88127243c186837480c700e400b80470f9e018c3e581e5046607d2031c7b3085e005c2a980470f9e19642a380930f66016c3cf80170aa600e427083d107b6018c04681fb115e07f43e6857d087a283c4a7846d0d0d018e3cf82a700c60af44d7848f0172066c50d405b802e154c01c87b309c2011c3e78341113a10440f18a3d0f9616ec2ea83750a8e016c13d80490fea179c3578285061e15f40e3405b8aa613840468277115e0f1c012857d110a086201cc7b30852011c3e78659002e00e43bf855300b61f2c1eb85470127264413a808d04ee0c1c457405b802e00e43bf84e1008e1f3c53281f5113a070c3cf805b04e6024c3e681c910a9024e35680a280b7239c3b683050f9a091402d834a80731ecc00b84e1008e1f3c04980390136243c2a7869b06ea079c3e6857d04721674343826d11ce0ea422e89d30ed9026e3d9854d0f9609e404d801191ce004204dc3410f66024c3e5809b0d7a09e44738b268137014c02387cf0cb22b8c3514093808e1f3c2dd85cf105e1f2a01cc3ab0a9a014c00b84e1008e1f3c32c80390136024c1a486a315c61f2a04dc54d0852005c27080470f9e196427581c314ca14943e5836907ae20bc49a82230492159c38986e50b9100e600b826104f209b43e582390a9e00e43024093802e0d040fc819301261af4473876d0342074a049c5a911c5014e023801b8cf21f3a00bc01b0f8e014c3e580170efe2b84049809b14e21f3204dc0470f9e219449c83370f3d005e00b879f00f2006a00bc0530f96006c3e380470f9e197404d80210ebe08cc01886ad002e1cba04dc01b00a61f2c3e380470f9e1004049889d03c623bc31d83750eaa0b9c3af81ad0466288450b40938f8e006c00b80530f96006c3e3803114de1f3203bc401084e107c211837901aa1d7a029c0bd0035012615787cc8037006c3bf87c7135a1db40d48a190101006e3e3801b0a5626b43b684e90101006e00d875f0f8e011c3e780610f3e012404b805300ee1f2a024c01b0ebe1f1c02387cf00c21e7c04987cb014a155c38a807700160124065881104320264254409380361d7c3e380470f9e0184029879e80ef011c3e780f30f9a048c47e830f1036081c10140618cb20b9c0f180af14fa01b402781f30486002a029c33d0cfd006e00d8080808f014c02381110037))) (q (q (ReplayFast.packedGroup 6 0x34202cc3cf00b1037e042884881b303f404a40d58a36025c1ba40238332008a069c29d00ae0d52068c06100ae024a067c06b01060d52065c02d05c61d9458a83ec800f001c506824f13f1031e15e82a70d961e9a062c02f06a900d60d28034818724e43d340c185ca00441af40bd80621f32033c06706460fbc14b40b981161e7a05ac031128e1f3204bc0fd008e025a052c045014902ce3c380030f4d026612f8099031a01f6027807b80fa01ec03940af8ac20fa435c883e815b24f4194834d07de026430440ab808a01ac04a40a9809a01241d440598b2a119c02c83590779029e2aa8928814b016c04940a380ca024a050c1190185019e08c80668137046408b40998d16177204bc6a10f9d025635287ce81271a8c3e7408f8a121f3a042c49f0f9d020e29087ce81030ce43e7407d86621f3a03dc32f0f9d01de25087ce80eb17643e7406d864e1f3a035c32d0f9d01962e987ce80c717343e740618b9e1f3a02fc69f0f9d016e19b87ce80af1ad43e740538cb21f3a026c6770f9d012633a87ce808f196c3e740458cba1f3a01cc127023900be1a780c6804f00b4081400d801a0282012c6530b45008e29f838480431844163401f85c6040200ec2990455005e016805680230b94102400f80021eaa006c021147a10041ba400b892e1f3a004c0bb016a202a000c009135a0024182800b02de0002004c0090002002c3cf876d02ae00343bf801711ce205c4f4881111fa09841888459016a02ec0c98011001e14c429a87cb100a1ecc11c822700ea01540328195105203aa008ca8f0bd9003e005879f00021db447e8811017602d440b88e70012055c00680470f9e19e4323801709d61b1426f81cf0a2216ec040830f0efe00040ab800b0f3e005c02387cf08d2253c0e486870f9602142be84b5046225a2006c95106260c443b8400b8002011c162800b0efe00344d6876d0eea1f345188a27153211a40ab88e7102e05d43438267023e04a418f400d80161dfc13680090a6e0044000400b808e1f3c32e8009002e0ac419b800d0ebe2a1443c88d305ce00841bc880307ce23340e180c500160e5402687b2801b002400687cb03e20004023800f0eea1f345078044801f00343e58b0d000100361588001008e1f3c0068261053623944d9875e801b003c00b855d008e1f3c000800d003a1d7c01187cd003e220c33f40238b521ab449588f6803b157454282e7005e27e4005400f808e1f3c19b82b10cf219740008017074e138c2ce85cd0af6255c4b9815b0d5a007c3af887911a601b4252400d802e157402387cf00020ea400686ad0f9a0074007801f0ebe0b9c01789f90229007e02382330f9d007604689ad08be1db4009ca6b0ebd003e02387cf01c20b9c119875e801b005c2ae80470f9e0cdc33c865d000229443528151089a174c23f813d11ee1d1c3e6800d046603b4017875e801b08b44d683cd01061db2000c017008e1f3c33c800f00261e7c32e833700021574359895705221a944528497043a0ea2000c0130f3e00743e6800f0012005c3e582db00020234158810d053d000600e87cd0012283c16d8531008e1f3c009879f0cba003c0f88647002e26b43b68b05145e23cc39287330dfe200400f800d000202ec0058419057e2a1430b861b0ebe1a0c288842511b617841a5401f8df607c432384eb0e6a06c415f817f0302116428980ff06121daa009c01d0f9a003c0048017008e1f3c16280130046007c3e54023811a15743598239014a089c150825d043a0d9c003802503de0862009c01d0f9a204447e81230046060c00c819b0622004a011c0470f9e00743e6800905b61f2c359800f04661d7c33c8647102223f4091801903360c3c37684af0f860de403b828f00be1daa00ec0470f9e005c1a08031003a1dd43e5879f04f626bc408834b11fa00640cd8a17002702d4210400f8efe003c3cf800912a223f4550881106260c4404c8aad0a3e065a007c0090efe011c3e78679002e0d0419b801d0f9a004c177880304aa02a40a1800f0f95007619b865d0cf21904357828514a212bc35280ad0b95004e02387cf066e197400486790c8e005c00987cb02861acc3e189570d4a125c1d483ab0b5200743b68a2f0fde1c4439285870ad201f43d9401d801214dc0748119135a09b415b40138012003e16d80388013007401187cb0026003c00b80090c821f3402387cf129e21d43cf80f713021dfc030875f084e0902011c017002615440078009028219043e6805309d6011c3e785df121e08e4562836907f61acc2348157083e245c47086850cd222a43a24013802e002432087cd00a6138402387cf0f66004c3e5854f0b9e024c214801d02ae20c423f8062803b003c33f401380461e7c00b80090c821f3400780470f9e004c01382c28027011c3e7854700461e7c00480170c821f340078027057e0aa4155803909d61dfc3628061147a004c00e875f06d210bc1c34027935a1db422c887500c21dfa011c017001219043e6800f003f253c33f400f802e002432087cd00a6011c3e78341001e1ecc00f877f04661d7c0c4879f00461f2c13d82c880470a9c0a08a650126070c15f8295048a27a43da88fc803f003c3d98017001219043e68053008e1f3c2a688d104da1f2c0088092801f005c0048641008e1f3c32c800f0efe08cc3af801f104e) (ReplayFast.packedGroup 6 0x6ac400401f8f9a0134202801f000e00b4234892701a6029a00fc405003e0dec01d879f000e27841a08041000e0734001853708d2222c3428053104a0b3c3098615083e092c0c2851312a6100c0e2403b8efe001c202804d02120154174805908d2007c020892d0f9609ac14c8057007620a406d818d0c6218ac447809305f100ae05d8068803f1f3402680070c8e10d4202805100ce0b9400f866301ba05340bb81350c76277c03e804b021600ac048808d014d019e200837b06821dfc53a8053800e191c29b84690d0a222c309879f000e073441282cf0a261094095836d063a1c3c3904051880a11a402c8055021229d4023803b125a1f2a01dc00705d200b414c805701020632011c08d00a5007600e83e90d7215f405a809b00f2133c1d488930015007e172866301ba1aa421a80510916126200bc6330c46030a003c00f05fe001a006ca330efd001e0078405001a001c00b87cd005a007c0118060803f00b4053817b05ca035c35c8071013a031200bc0870f9a001c016846912621dfa006c00f000e005c3b284050116003403a4017800e005c2028013003e003401d401f803e00ea00bc00f01a2001c00b800d0ebe019c3bf401781a202fc00380170ebe022e00f80758f0e019e5198086802f007c53b80df014e1dfc4cb8052801b078c07980ef001a005c17183750c52038c07f80c714f10136202801380261f3201bc0670809001e003800e803300dc050400785fe00640688007009a1f3401dc00f0076029a026c00701a21f3400c879f001e03d43e58111001e01d40be8083009a022a003c007001e00a404340a78efe21d43e540078f9a003c068801901e61e7c043808b000e019e17486b90532043440e810100cd01863bf88d10f9500ee06b80a70075014e35c83e9013a01c4305403b80a6188c07480610076040c054405380a603a4030803b01a90346202800e8033003c17f8018814f018402b80a701a20a74070401980321e7a03ac05300ea03c200cc7cd054e28c415f82bd0032021c034884d0809045617f80bf801e02fc3e640f183c203c2089c8570f7d017602e87ca8223163c44a40079126163c3e54001800e0002027c04f0001043e51c8000821b08740004027804e000200fc01f000104260dd8000807b00f40004107847a0002081c317000104064fc800081ff23fc00040f38aa60002078c839000103be51e800081d3138400040df8aa2000206bc54f000103461f180008193079c00040c785be0002061c92f000102964b880008137167400040918a0a0002046c55b000101f61b1800080f316a4000407789c60002038c239000101762ae800080b3157c000400d8002007c171800c809b00042a9808d01f60ba410f807d06a90006000800e807302443de401585fe1e9a000c0870f8e29343e3801510be0004052403581861e1a000c035000229d400a4001806a1f1c07980cd002a000401a87c7035a19143d7804d02f210a402c884d057a0b0c400805d0c2e0aa405d87250d8e120c2308038809b1f1c2958543009900d600a803510be1f1a01ac40500690136000877b0aae01e43ce81e30cc20b9c4108332806b00043b440238cc20c8407f401b808e013403b809480230044078807101d20324047401581ae1f1c01a8053001e03bc00a810101de00d4007809b0f8e06b406f80c6802b150c538801b00da03443f880150045031e063878682031f1c526801b001e1f2c02b87c7006a01840d680e90ecd03de3bf802d0f3d032631b804d11b2129201ac035001e1f1c0648a6f0eca09bc20240c9801e1f1c01a80c901e709bc3af4035806a003c04d87c701de14a407981a503e21f8c3df8841117a1e9c06987f081e714ac0798a710f0d03ce01684051156037c3d340ef85fe003a01ac7c70a5200d407740d3808a015c06940f180ca004201ac37b006a1f1a077c00f01de1f2c02b837f008a034e040801185ca01ac022816901a6004403940ef8f8e03bc29487ca81df1f1c007805505d200b414c80570ac22a040c6819300ca241430140df8b26238206dc8890319033e04180ab01be033a04dc00f05fe003c041809b01b601ac17180e5019e0a644248085011e03dc05540db8f8e036c3d388ab01ad036602380d881b7026c00787c701de1f2c043859301b503be00780ef0f8d03b613080ec81df14ec538808681db2124042808f0b7606ca06dcae701e902be03280ae81371f3400780830f8e035c2c9809b00f21de403581ad115a1f2c06d808f1132018206dc08505162594293852b01dd026e04d80d68023036c00881ed05661bda06bc087001d026e44087c680b7020c0bd82e500d60d5402280ff04fe006c158887b00b603c406b809a81cf006c0794009945e002202dc0450036028c02d80ed05f102f631a8096814b02f43e540a380360292040c01b0102028a053c0570aaa029c56980e081cb01ac04182e3005a01140b6817d03be214416c80e7056a02ac07e80e481ff0b941af80db10f503e6172881c81ef18dc024825311d103d614c855701df020c07740f380da0252078c00b0155017e02f84ce8127006c0478093008e04f2077c0610c122b4c1f780e081db089416c40eb82f61ae4268404f810605ec027807b06aa0a6442482870426083c042808f1326176c55c8049012903a6035804501250386029807b0152)) (q (ReplayFast.packedGroup 5 0x5ec04180fb06aa0c3c07b881101620b72005c79f00260e243cf800700160c3c4a8801c80170004041801d0f3e001c0e680030b76023c00580fd010a041c00f87bd00321f5a00fc28307de0f9403980a9075201dc044401d8efe004e0bd808300ba0ba43e580131249006e0bd808301da0d5200cc0070a6a191c1b5842306a200841658853061e186416a808e801b00240088001003a1d7c00d8019001a021c17f81130f0d0036192800c803b006400e840480330064003800100220024041801f0efa1d640118045004e1e0420280b7057e186c05185bb0049009e04180fd01cd008e00f87590ef228ec202401f8f960024008801b000201ac013401b81721012009c299010601ec1f7810f0c1202d402f4009800e00441a080130a6e006c004801f0b7a00cc0438271034226ec0ff85eb039601fc01183810fca1c2c18d8613025e267a011c00105fe1efa00fc087007e001c01881a10a6e24e43d3832101f21e2c060401b802600663af808714661012004c013010e068453182bd0586161c2cb82a900121012009c013010e29fc06640138022021c00987cb0efe017401b4013810e00443e58031080a004c3c3875914d202dc231846b0035004e008805d01721ae40008027000e02b404d802e80230bfc0088013080a001c214864707ae14c43e68469160e283c518890907ba12e43098149107a296c2df401380020d0c3df401185fe045400980190f96001c03582e5005a015c00840198026045420287cb0032021c00f80348033001c02b800105d2017414c801900de01940b44019800e015c00082e900ba0a641aa806f00c60262009c11500021d340098023008a10143e5802b0eca28cc06580188057015c234890912621a1c33280190afa02ac087847f150d008e0098405003e1d9451d87a6803f11a4518884d0056248a009c013013d00663c38a6b0eb1000617f8000801b039417180ce80031f3400680190001005e01680228003005c2ef8405000200b40534001802e177c20280a7000e007c0bd8863080a01641748000802f001c00b803a8047016c0434019801a101401e8022800301542038001003100f653f81090bbe029a011c007004600ee1bc87cb003e218c202823507d2023449f80eb089211f2011c01f10c61f2c11a83e90d720eb405a803c801b1014006801d8ebe02dc15f8617067e1a0a006c03b003e10143af87cb00460034057817d0039006e4268043057d005e00f8083086203f4467807b0036036402483a9002e1f2a01dc927080a118c235875f016e00ec3e5833f112500ee00f84050076008a01ec28b007900ee44982bf109a161c154880b0e4a) (q (ReplayFast.packedGroup 3 0x2c00185df000a159400a801301fa011c219840f06ba18e4313863507f20ea40648573012d005600580148027020c000801300520642009c0070f7e02cc3c387d90b76073400c400580220024006800b00da001c174804f0006177c0bd808300020d544248287010a023c12c8253132601dc1d283a7009202543188621019208440528367153e001409c81048007001c041800106ee00e4009801b00061e9c01887a48007001c0e680030b76006400e80fd008e10cc05e840e803b1f6401887d680371f2c01887868017004400680090016177c00d8061010d006e00e806d000e0ba4298801a803b001c174804f03e2) (ReplayFast.packedGroup 0 0x3c0088009001a000400b84048003001c008800d02f60024041800106ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447921 : (runProg 6 (evenMask 217) (s2447921,get4 s2447921 0) p2447921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h42 h58 h60 h64 h90 h93 h94 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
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
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2447921 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z997,Z2170,Z2906⟩,⟨(R u7 Z342 7),Z1206,Z2383,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z579,(R u94 (R u93 Z1534 93) 94),Z2589,Z3505⟩,⟨(R u1 Z821 1),Z1825,Z2757,Z3991⟩⟩,⟨⟨(R u65 Z63 65),Z1023,Z2230,(R u121 Z2930 121)⟩,⟨(R u1 Z402 1),Z1231,Z2420,Z3258⟩,⟨Z700,(R u93 Z1580 93),Z2644,Z3651⟩,⟨(R u26 Z875 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2783,Z4042⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1137 7),(R u37 Z2281 37),(R u121 Z2977 121)⟩,⟨Z477,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2472,(R Z3313 u124 124)⟩,⟨(R u71 Z749 71),Z1606,(R u60 Z2661 60),Z3811⟩,⟨(R Z911 u90 90),(R u101 Z1933 101),Z2817,Z4113⟩⟩,⟨⟨Z287,Z1182,Z2333,(R u121 Z3040 121)⟩,⟨Z535,Z1393,(R u121 Z2516 121),Z3382⟩,⟨Z780,Z1750,Z2692,Z3952⟩,⟨Z950,(R Z2034 u39 39),Z2863,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1003,(R Z2194 u171 171),Z2910⟩,⟨(R u71 Z365 71),Z1215,Z2389,Z3205⟩,⟨Z595,(R u94 Z1541 94),Z2593,Z3547⟩,⟨(R u65 Z840 65),(R Z1843 u164 164),Z2764,Z3998⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1058 93),(R u60 Z2240 60),(R u121 Z2934 121)⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1244 26) 57),(R Z2434 u103 103),Z3262⟩,⟨(R u7 Z719 7),Z1584,Z2648,Z3668⟩,⟨(R u26 Z879 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2791,Z4067⟩⟩,⟨⟨Z181,(R u7 Z1148 7),(R u101 Z2304 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z497,Z1358,Z2482,Z3321⟩,⟨Z762,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u60 Z2665 60),Z3820⟩,⟨Z922,(R u101 Z1938 101),(R Z2832 u39 39),(R (R Z4135 u42 42) u106 106)⟩⟩,⟨⟨(R u7 Z304 7),Z1189,Z2345,(R u57 Z3110 57)⟩,⟨Z546,Z1437,(R u121 Z2529 121),Z3388⟩,⟨Z790,Z1765,(R u37 Z2706 37),Z3965⟩,⟨Z961,Z2054,(R (R Z2883 u64 64) u184 184),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1009,Z2218,(R u57 Z2922 57)⟩,⟨(R u71 Z369 71),Z1221,(R Z2404 u39 39),Z3231⟩,⟨Z626,Z1558,(R Z2616 u179 179),Z3613⟩,⟨Z859,Z1848,Z2770,Z4009⟩⟩,⟨⟨Z87,Z1088,Z2254,(R u121 Z2938 121)⟩,⟨Z440,(R u121 (R u93 Z1274 93) 121),(R (R Z2456 u64 64) u176 176),Z3294⟩,⟨(R u71 Z733 71),Z1589,(R u60 Z2652 60),Z3696⟩,⟨Z887,(R u37 Z1908 37),Z2795,Z4077⟩⟩,⟨⟨Z185,(R u71 Z1163 71),(R u101 Z2313 101),(R u57 Z3012 57)⟩,⟨Z512,Z1378,Z2486,Z3327⟩,⟨Z771,Z1641,Z2676,Z3825⟩,⟨Z935,Z2023,Z2839,Z4140⟩⟩,⟨⟨(R u71 Z330 71),Z1195,Z2358,(R u121 Z3132 121)⟩,⟨Z553,(R u94 (R u93 Z1474 93) 94),(R (R Z2562 u58 58) u178 178),Z3424⟩,⟨Z796,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2716 37),Z3973⟩,⟨Z970,(R Z2059 u103 103),Z2887,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1019,Z2222,(R u57 Z2926 57)⟩,⟨(R u1 Z389 1),Z1226,Z2412,(R (R Z3235 u64 64) u191 191)⟩,⟨Z652,Z1563,Z2639,Z3641⟩,⟨Z868,Z1868,Z2776,Z4015⟩⟩,⟨⟨Z158,(R (R Z1100 u30 30) u150 150),(R (R Z2270 u106 106) u124 124),(R u121 Z2942 121)⟩,⟨(R u26 Z454 26),(R u121 (R u93 Z1280 93) 121),(R (R Z2461 u64 64) u176 176),Z3304⟩,⟨(R u71 Z742 71),(R u93 Z1594 93),Z2657,Z3752⟩,⟨Z902,(R u37 Z1914 37),Z2803,Z4108⟩⟩,⟨⟨Z267,(R u71 Z1171 71),(R u101 Z2322 101),(R u121 Z3036 121)⟩,⟨Z523,Z1389,(R u57 Z2493 57),Z3353⟩,⟨Z775,Z1724,Z2683,Z3940⟩,⟨Z944,Z2029,Z2850,Z4145⟩⟩,⟨⟨(R u7 Z338 7),Z1200,Z2371,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u93 Z1499 93),Z2573,Z3488⟩,⟨Z802,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2745 101),Z3982⟩,⟨(R (R Z992 u28 28) u148 148),(R u121 Z2102 121),Z2892,(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z999,Z2188,Z2907⟩,⟨(R u7 Z343 7),Z1209,Z2385,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z581,(R u94 (R u93 Z1535 93) 94),Z2590,Z3506⟩,⟨(R u1 Z823 1),Z1831,Z2758,Z3992⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1049 u5 5) u29 29),(R u60 Z2231 60),(R u121 Z2931 121)⟩,⟨(R u1 Z405 1),Z1232,Z2427,Z3259⟩,⟨(R u7 Z710 7),(R u93 Z1581 93),Z2645,Z3663⟩,⟨Z876,(R u101 Z1891 101),Z2784,Z4045⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1139 7),(R u37 Z2284 37),Z2999⟩,⟨(R (R Z491 u90 90) u106 106),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2474,(R Z3316 u124 124)⟩,⟨(R u71 Z751 71),Z1614,(R u60 Z2662 60),Z3813⟩,⟨Z917,(R u101 Z1934 101),Z2824,(R (R Z4132 u42 42) u106 106)⟩⟩,⟨⟨Z291,Z1183,Z2339,(R u121 Z3041 121)⟩,⟨Z538,Z1425,(R u121 Z2519 121),Z3384⟩,⟨Z782,Z1754,(R Z2694 u124 124),Z3954⟩,⟨Z952,Z2049,Z2875,Z4152⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1004,(R Z2195 u171 171),Z2911⟩,⟨(R u71 Z366 71),Z1217,Z2392,Z3211⟩,⟨Z596,(R u94 Z1542 94),Z2594,Z3550⟩,⟨(R u65 Z843 65),(R Z1844 u164 164),Z2766,Z4000⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1060 93),Z2241,(R u121 Z2935 121)⟩,⟨(R u65 Z428 65),(R u57 (R u26 Z1245 26) 57),Z2435,Z3263⟩,⟨(R u7 Z722 7),Z1585,(R u60 Z2649 60),Z3670⟩,⟨(R u26 Z881 26),Z1905,Z2792,(R (R Z4070 u42 42) u106 106)⟩⟩,⟨⟨Z182,(R u7 Z1149 7),(R u101 Z2307 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z499,(R (R Z1363 u28 28) u155 155),Z2483,Z3322⟩,⟨Z764,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2666,Z3821⟩,⟨Z924,(R u101 Z1940 101),Z2833,(R (R Z4136 u42 42) u106 106)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1191,Z2349,(R u57 Z3111 57)⟩,⟨Z547,(R (R Z1442 u90 90) u124 124),Z2541,Z3390⟩,⟨Z791,Z1773,(R u37 Z2710 37),Z3968⟩,⟨(R Z964 u67 67),Z2055,(R (R Z2884 u64 64) u184 184),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1015,Z2219,(R u57 Z2923 57)⟩,⟨(R u71 Z370 71),Z1223,(R Z2408 u39 39),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z635 93),Z1559,(R Z2618 u179 179),Z3632⟩,⟨Z864,Z1865,Z2771,Z4010⟩⟩,⟨⟨Z141,Z1089,Z2256,(R u121 Z2939 121)⟩,⟨(R u26 Z443 26),(R u121 Z1276 121),(R (R Z2458 u64 64) u176 176),Z3298⟩,⟨(R u71 Z736 71),(R u93 Z1590 93),Z2653,Z3704⟩,⟨Z891,(R u37 Z1910 37),Z2796,(R (R Z4105 u42 42) u106 106)⟩⟩,⟨⟨Z186,(R u71 Z1165 71),(R u101 Z2316 101),(R u57 Z3013 57)⟩,⟨(R Z515 u3 3),Z1384,Z2487,Z3328⟩,⟨Z772,(R u94 Z1647 94),Z2677,Z3854⟩,⟨(R Z938 u3 3),Z2025,Z2841,Z4141⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1196,Z2359,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z557,(R u94 (R u93 Z1475 93) 94),(R (R Z2563 u58 58) u178 178),Z3427⟩,⟨Z797,Z1799,(R u101 Z2729 101),Z3974⟩,⟨Z971,(R u57 Z2076 57),Z2888,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1020,Z2223,(R u57 Z2927 57)⟩,⟨(R u1 Z395 1),Z1227,Z2414,(R (R Z3236 u64 64) u191 191)⟩,⟨Z665,(R Z1574 u29 29),Z2641,Z3644⟩,⟨(R u26 Z869 26),Z1869,Z2778,Z4016⟩⟩,⟨⟨Z159,(R (R Z1102 u30 30) u150 150),(R (R Z2275 u106 106) u124 124),(R u121 Z2943 121)⟩,⟨(R u26 Z457 26),(R u26 Z1296 26),Z2462,Z3305⟩,⟨(R u71 Z745 71),(R u93 Z1595 93),(R u60 Z2658 60),Z3754⟩,⟨Z903,(R u37 Z1915 37),Z2806,Z4109⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1172 71),Z2325,(R u121 Z3037 121)⟩,⟨Z525,Z1390,(R u57 Z2497 57),Z3359⟩,⟨Z776,Z1728,Z2685,Z3941⟩,⟨Z945,Z2030,(R Z2855 u103 103),Z4146⟩⟩,⟨⟨(R u7 Z339 7),Z1201,(R Z2377 u106 106),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R u94 (R u93 Z1528 93) 94),Z2577,Z3491⟩,⟨Z803,Z1818,Z2748,Z3984⟩,⟨(R (R Z994 u28 28) u148 148),(R u121 Z2106 121),Z2899,(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1000,(R Z2191 u171 171),Z2908⟩,⟨(R u7 Z344 7),Z1212,Z2386,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z593,(R u94 (R u93 Z1536 93) 94),Z2591,Z3519⟩,⟨(R u1 Z825 1),(R Z1839 u164 164),Z2760,Z3993⟩⟩,⟨⟨(R u65 Z65 65),Z1053,Z2232,(R u121 Z2932 121)⟩,⟨(R u65 Z415 65),Z1235,(R Z2430 u103 103),Z3260⟩,⟨(R u7 Z713 7),(R u93 Z1582 93),Z2646,Z3665⟩,⟨Z877,(R u101 Z1892 101),Z2786,Z4046⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1143 7),(R u37 Z2287 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z493,Z1341,Z2478,Z3317⟩,⟨Z758,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2663,Z3816⟩,⟨Z919,(R u101 Z1936 101),(R Z2829 u39 39),(R (R Z4133 u42 42) u106 106)⟩⟩,⟨⟨(R Z295 u69 69),Z1184,Z2343,Z3105⟩,⟨(R Z541 u67 67),Z1426,(R u121 Z2523 121),Z3385⟩,⟨Z785,Z1757,(R Z2698 u124 124),Z3958⟩,⟨Z956,Z2051,(R (R Z2880 u64 64) u184 184),Z4153⟩⟩⟩,⟨⟨⟨Z35,Z1007,Z2203,(R u57 Z2919 57)⟩,⟨(R u71 Z367 71),Z1219,Z2394,Z3225⟩,⟨Z597,(R u94 Z1546 94),Z2613,Z3610⟩,⟨(R u65 Z845 65),Z1845,Z2767,Z4005⟩⟩,⟨⟨(R u65 Z70 65),(R Z1072 u69 69),(R u60 Z2242 60),(R u121 Z2936 121)⟩,⟨(R u65 Z431 65),(R u57 Z1250 57),Z2439,Z3292⟩,⟨(R u7 Z723 7),Z1586,Z2650,Z3689⟩,⟨(R u26 Z882 26),(R u37 Z1906 37),Z2793,Z4071⟩⟩,⟨⟨Z183,(R u71 Z1158 71),(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨Z503,(R (R Z1364 u28 28) u155 155),Z2484,Z3323⟩,⟨Z768,(R u94 Z1634 94),(R u60 Z2667 60),Z3823⟩,⟨Z926,Z2011,Z2834,(R (R Z4138 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z320 71),Z1193,(R Z2351 u42 42),(R u57 Z3116 57)⟩,⟨Z548,(R (R Z1443 u90 90) u124 124),Z2548,Z3412⟩,⟨Z794,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2712 37),(R (R Z3971 u42 42) u106 106)⟩,⟨(R Z966 u67 67),Z2056,(R (R Z2885 u64 64) u184 184),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1017,Z2220,(R u57 Z2924 57)⟩,⟨Z386,Z1224,Z2409,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u93 Z644 93),Z1560,(R Z2619 u179 179),Z3635⟩,⟨Z865,Z1866,Z2772,Z4011⟩⟩,⟨⟨Z155,(R (R Z1097 u30 30) u150 150),Z2258,(R u121 Z2940 121)⟩,⟨(R u26 Z446 26),(R u121 Z1277 121),(R (R Z2459 u64 64) u176 176),Z3299⟩,⟨(R u71 Z739 71),(R u93 Z1591 93),(R u60 Z2655 60),Z3743⟩,⟨Z894,(R u37 Z1911 37),Z2797,Z4106⟩⟩,⟨⟨Z187,(R u71 Z1167 71),(R u101 Z2317 101),(R u57 Z3014 57)⟩,⟨(R Z519 u3 3),Z1387,Z2488,Z3351⟩,⟨Z773,Z1657,Z2679,Z3866⟩,⟨(R Z940 u3 3),Z2026,Z2843,Z4142⟩⟩,⟨⟨Z334,Z1197,Z2369,(R u121 Z3142 121)⟩,⟨Z559,(R u94 (R u93 Z1478 93) 94),(R (R Z2565 u58 58) u178 178),Z3430⟩,⟨Z799,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2738 101),Z3975⟩,⟨Z982,(R u57 Z2080 57),Z2889,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1021,Z2228,(R u57 Z2928 57)⟩,⟨(R u1 Z396 1),Z1228,Z2415,Z3247⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1577 u29 29),Z2642,Z3645⟩,⟨Z871,Z1870,Z2780,Z4035⟩⟩,⟨⟨Z160,Z1125,Z2276,(R u121 Z2944 121)⟩,⟨(R Z462 u42 42),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2463,Z3306⟩,⟨(R u71 Z746 71),Z1597,Z2659,Z3756⟩,⟨Z906,(R Z1931 u166 166),Z2811,Z4110⟩⟩,⟨⟨Z284,(R u71 Z1174 71),Z2329,(R u121 Z3038 121)⟩,⟨Z529,Z1391,(R u57 Z2499 57),Z3372⟩,⟨Z777,(R (R Z1734 u33 33) u42 42),Z2686,Z3948⟩,⟨Z947,Z2031,(R Z2858 u103 103),Z4148⟩⟩,⟨⟨(R u7 Z340 7),Z1202,(R Z2380 u106 106),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z574,(R u94 (R u93 Z1529 93) 94),Z2579,Z3500⟩,⟨Z804,Z1819,Z2753,Z3987⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 Z2109 121),Z2900,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1002,(R Z2193 u171 171),Z2909⟩,⟨(R Z360 u136 136),Z1213,Z2388,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z594,(R u94 Z1540 94),Z2592,Z3545⟩,⟨(R u1 Z828 1),(R Z1842 u164 164),Z2762,Z3997⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1054 93),(R u60 Z2233 60),(R u121 Z2933 121)⟩,⟨(R u65 Z422 65),(R u57 (R u26 Z1239 26) 57),(R Z2432 u103 103),Z3261⟩,⟨(R u7 Z714 7),(R u93 Z1583 93),Z2647,Z3666⟩,⟨(R u26 Z878 26),(R u101 Z1901 101),Z2790,Z4048⟩⟩,⟨⟨Z179,(R u7 Z1146 7),(R u37 Z2290 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z496,Z1355,Z2479,Z3319⟩,⟨Z761,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2664 60),Z3818⟩,⟨Z921,(R u101 Z1937 101),(R Z2830 u39 39),(R (R Z4134 u42 42) u106 106)⟩⟩,⟨⟨(R Z298 u69 69),Z1187,Z2344,(R u57 Z3106 57)⟩,⟨(R Z545 u67 67),Z1428,(R u121 Z2525 121),Z3386⟩,⟨Z788,(R (R Z1760 u97 97) u106 106),(R u37 Z2703 37),Z3963⟩,⟨Z958,Z2053,(R (R Z2881 u64 64) u184 184),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1008,Z2217,(R u57 Z2920 57)⟩,⟨(R u71 Z368 71),Z1220,Z2401,Z3226⟩,⟨Z598,Z1553,(R Z2615 u179 179),Z3612⟩,⟨(R u65 Z849 65),Z1846,Z2768,(R (R Z4008 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z71 65),Z1076,(R u60 Z2243 60),(R u121 Z2937 121)⟩,⟨Z436,(R u57 Z1251 57),Z2450,Z3293⟩,⟨(R u7 Z725 7),Z1588,Z2651,Z3691⟩,⟨(R u26 Z884 26),(R u37 Z1907 37),Z2794,Z4075⟩⟩,⟨⟨Z184,(R u71 Z1161 71),(R u101 Z2311 101),(R u57 Z3011 57)⟩,⟨Z509,(R (R Z1365 u28 28) u155 155),Z2485,Z3324⟩,⟨Z770,(R u94 Z1636 94),Z2674,Z3824⟩,⟨Z932,Z2022,Z2837,(R (R Z4139 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z321 71),Z1194,(R Z2354 u42 42),(R u57 Z3117 57)⟩,⟨Z550,(R (R Z1446 u90 90) u124 124),Z2554,Z3415⟩,⟨Z795,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2714 37),Z3972⟩,⟨(R Z969 u67 67),Z2057,Z2886,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1018,Z2221,(R u57 Z2925 57)⟩,⟨Z387,Z1225,Z2411,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1562,(R Z2620 u179 179),Z3639⟩,⟨(R u26 Z866 26),Z1867,Z2773,Z4013⟩⟩,⟨⟨Z157,(R (R Z1098 u30 30) u150 150),Z2267,(R u121 Z2941 121)⟩,⟨(R u26 Z452 26),(R u121 (R u93 Z1279 93) 121),(R (R Z2460 u64 64) u176 176),Z3300⟩,⟨(R u71 Z740 71),(R u93 Z1592 93),(R u60 Z2656 60),Z3746⟩,⟨Z897,(R u37 Z1913 37),Z2798,Z4107⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1169 71),(R u101 Z2320 101),(R u57 Z3015 57)⟩,⟨Z522,Z1388,(R u57 Z2490 57),Z3352⟩,⟨Z774,Z1712,Z2680,Z3868⟩,⟨(R Z943 u3 3),Z2028,Z2847,Z4143⟩⟩,⟨⟨(R u7 Z336 7),Z1199,Z2370,(R u121 Z3143 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R u94 (R u93 Z1479 93) 94),(R (R Z2567 u58 58) u178 178),Z3469⟩,⟨Z801,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2742 101),Z3979⟩,⟨(R (R Z991 u28 28) u148 148),(R (R Z2086 u33 33) u42 42),Z2890,(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1022,(R u60 Z2229 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u1 Z401 1),Z1229,Z2418,Z3257⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1579 u29 29),Z2643,Z3647⟩,⟨(R u26 Z873 26),(R u37 Z1885 37),Z2781,(R (R Z4041 u42 42) u106 106)⟩⟩,⟨⟨Z161,(R u7 Z1135 7),(R u37 Z2278 37),(R u121 Z2945 121)⟩,⟨Z467,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2466,Z3310⟩,⟨(R u71 Z748 71),Z1598,Z2660,Z3757⟩,⟨Z909,(R u101 Z1932 101),Z2813,Z4112⟩⟩,⟨⟨Z285,(R u71 Z1175 71),Z2332,(R u121 Z3039 121)⟩,⟨Z531,Z1392,(R u57 Z2503 57),Z3373⟩,⟨Z778,(R (R Z1737 u33 33) u42 42),Z2689,(R (R Z3951 u42 42) u106 106)⟩,⟨Z948,(R Z2033 u39 39),Z2859,Z4149⟩⟩,⟨⟨(R u7 Z341 7),Z1205,Z2382,Z3158⟩,⟨Z577,(R u94 (R u93 Z1530 93) 94),Z2588,Z3501⟩,⟨(R u1 Z814 1),Z1822,Z2755,(R (R Z3990 u42 42) u106 106)⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2112 u97 97) u106 106),Z2902,(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447921 ok2447921)
