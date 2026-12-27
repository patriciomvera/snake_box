import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2470910 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (lf 56627600613411) (lf 8560262142083443769540) (lf 16040960235)) (node (node (lf 918828891648401540) (lf 131952670539816) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 531454995955236886) (lf 53332555816989) (lf 572024230805094462)) (node (lf 53328528793629) (lf 35738289143856) (lf 130307497681093) (lf 3277117))) (node (node (node (lf 4630814725) (lf 2064519) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 1925325) (lf 139104127639781)) (node (node (lf 1695919) (lf 17047060606) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 52232641470535) (lf 2056419)) (node (node (lf 10268893321) (lf 16107823216) (lf 10268893321) (lf 10268893321)) (lf 106115288719513) (lf 123710025195679) (lf 141304359002337)) (node (lf 106113677910173) (lf 9445602264933327044768) (lf 131407277777123) (lf 3195211))) (node (node (node (lf 1368199) (lf 126454038577176) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 15906480269) (lf 62129856929895)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 9076798001593970114710) (lf 7986798647)) (node (node (lf 14698143899) (lf 126459138850916) (lf 14698143899) (lf 14698143899)) (lf 1564735) (lf 436900846807679008) (lf 3227907)) (node (lf 3422855203) (lf 13758963909) (lf 7584161895) (lf 3342685))) (node (node (node (lf 110511187370117) (lf 126454307012636) (lf 110511187370117) (lf 110511187370117)) (lf 129204227498147) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 1286277) (lf 14362001475) (lf 1286277) (lf 1286277)) (lf 1499315) (lf 123709622509721) (lf 2072827)) (node (lf 6375596055) (lf 106115691372703) (lf 7181492323) (lf 3293455)) (node (lf 6778331173) (lf 127008023060679) (lf 128108608659625) (lf 3309947)))) (node (node (node (node (lf 1204357) (lf 1695879) (lf 1204357) (lf 1204357)) (lf 30239724199971) (lf 8560262142083443769480) (lf 16846282987)) (node (node (lf 647185) (lf 12886310976) (lf 647185) (lf 647185)) (lf 7449468967) (lf 12470404365078690807826) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 131954818023496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841255) (lf 1826911) (lf 141304358953151)) (node (lf 18143888220177) (lf 106115691389105) (lf 1044961022799544484) (lf 3277119))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 1925315) (lf 132507057823949)) (node (node (lf 3288473609) (lf 109963377180726) (lf 3288473609) (lf 3288473609)) (lf 62126769446953) (lf 4353854988144777773126) (lf 1859763)) (node (node (lf 119307817394327) (lf 17047347326) (lf 119307817394327) (lf 119307817394327)) (lf 105565532782744) (lf 140202699612375) (lf 141304358772929)) (node (lf 123708011454623) (lf 581699) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 101716168319113) (lf 647239) (lf 62129856897071)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 53332287348761) (lf 17114783927)) (node (node (lf 51131384602653) (lf 131956831289446) (lf 51131384602653) (lf 51131384602653)) (lf 69823350956079) (lf 141302345441489) (lf 3293443)) (node (lf 11476967587) (lf 13490495621) (lf 7047274537) (lf 3178861))) (node (node (node (lf 110512261243017) (lf 11544100904) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 101553310987325458780586000) (lf 9372022478413690945710)) (node (node (lf 47830433718291) (lf 15301640259) (lf 47830433718291) (lf 47830433718291)) (lf 1466515) (lf 14564270233) (lf 2056427)) (node (lf 10805829783) (lf 12819292335) (lf 15369789603) (lf 3277079)) (node (lf 95119098552483) (lf 1646665) (lf 132506789388489) (lf 10470088732)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 745551) (lf 1941613)) (node (node (lf 1187975) (lf 1409103) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 14698602707) (lf 811091)) (node (node (lf 18143619768329) (lf 14362992726) (lf 18143619768329) (lf 18143619768329)) (lf 135801968320663) (lf 69825498701911) (lf 140204578693311)) (node (lf 53328528777233) (lf 141300197744801) (lf 61029942616103) (lf 3227973))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 5436448837) (lf 132507057627309)) (node (node (lf 5436219409) (lf 123157516910646) (lf 5436219409) (lf 5436219409)) (lf 11216124826914795094032) (lf 135804653084887) (lf 1040503)) (node (node (lf 14563877001) (lf 131955757547606) (lf 14563877001) (lf 14563877001)) (lf 104465551409306) (lf 9371954918371161129118) (lf 141303419248833)) (node (lf 123708011454621) (lf 1630403) (lf 9076843046387410583718) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 16913006656) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 6510288969) (lf 1144050110474928310)) (node (node (lf 10537361549) (lf 139654083887216) (lf 10537361549) (lf 10537361549)) (lf 11732417495893667069982) (lf 1153045214564909216) (lf 3211529)) (node (lf 15235080355) (lf 125907840311429) (lf 7047258185) (lf 3244399))) (node (node (node (lf 1207006482650996740) (lf 13087604776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 130303739076749) (lf 123709085556881) (lf 508967238281003088)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 409636) (lf 6376104027) (lf 140754468946156)) (node (lf 12819095707) (lf 17114325151) (lf 8634112179769926238370) (lf 3211559)) (node (lf 125905692598437) (lf 3837319128084159971396) (lf 1080992019110461640) (lf 1409159)))) (node (node (node (node (lf 873787397950718084) (lf 15436144742) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 12175328519692063703106) (lf 1639370194860933196)) (node (node (lf 1302663) (lf 15302230116) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 1728709) (lf 2056439)) (node (node (lf 48380189523976) (lf 15302516836) (lf 48380189523976) (lf 48380189523976)) (lf 9076626847213796245654) (lf 69825364418591) (lf 9445881521099197104318)) (node (lf 53330676293657) (lf 869299194036617376) (lf 4353927054535982596134) (lf 3227975))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 468400752277356552) (lf 7315497029) (lf 139104127393965)) (node (node (lf 11879456905) (lf 16912924726) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 8191327264458147414166) (lf 8523800679)) (node (node (lf 10671595675) (lf 126458870415456) (lf 10671595675) (lf 10671595675)) (lf 137450900242586) (lf 53332689952801) (lf 1157563658807279808)) (node (lf 123708011454609) (lf 55530505183301) (lf 62129454243941) (lf 3178845))) (node (node (node (lf 79791760533807327459983364) (lf 13892812828) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 1286291) (lf 647235) (lf 1286291) (lf 1286291)) (lf 417827) (lf 15101272279) (lf 1702429936633856090)) (node (lf 6375612447) (lf 12953575599) (lf 1859683) (lf 3162383)) (node (lf 2751766563) (lf 56630687899719) (lf 62129453998121) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693907596) (lf 132506252353681) (lf 141303419363565)) (node (node (lf 84023517546408279781031942) (lf 17046683715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307581975) (lf 14967070875) (lf 2089087)) (node (lf 14966841503) (lf 1581121) (lf 486445941139456036) (lf 3178801)) (node (lf 1026913085091496068) (lf 3837319128084159954952) (lf 7449976939) (lf 12886007872))))) (node (node (node (node (node (lf 286725) (lf 647175) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 7969930299079227113608) (lf 15906726115)) (node (node (lf 918828892453707908) (lf 16912810024) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 1728595) (lf 9445818463007429755056)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (lf 531458844581478422) (lf 53332555702301) (lf 572024230804963390)) (node (lf 35736342749209) (lf 35738289143840) (lf 130307766132933) (lf 3309885))) (node (node (node (lf 1122437) (lf 17046683655) (lf 1122437) (lf 1122437)) (lf 6715398561535624495238) (lf 1794255) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 105565330604086) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 52232641470487) (lf 2056403)) (node (node (lf 12416393367) (lf 2064463) (lf 12416393367) (lf 12416393367)) (lf 101717107875993) (lf 140202833862871) (lf 141304359002305)) (node (lf 123705863954589) (lf 1153027619828400288) (lf 135805726957799) (lf 3244363))) (node (node (node (lf 1630343) (lf 131951596797976) (lf 1630343) (lf 1630343)) (lf 128104984289447) (lf 1062963875027648652) (lf 69826572574827)) (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 1777753) (lf 7986667575)) (node (node (lf 14698111123) (lf 131956697071716) (lf 14698111123) (lf 14698111123)) (lf 35738356211759) (lf 436899747296051232) (lf 3252619)) (node (lf 6644080675) (lf 125907840344261) (lf 62129454243913) (lf 3244383))) (node (node (node (lf 110512261111941) (lf 131951865233436) (lf 110512261111941) (lf 110512261111941)) (lf 15772000427) (lf 53331750363153) (lf 8855513644349823500462)) (node (node (lf 85772108710020) (lf 14362894422) (lf 85772108710020) (lf 85772108710020)) (lf 12282388643) (lf 119311441666201) (lf 17114816747)) (node (lf 6375858207) (lf 140200686117047) (lf 6913024035) (lf 3326223)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 132506789404873) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (lf 56628540137507) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 647199) (lf 1409091) (lf 647199) (lf 647199)) (lf 7449600047) (lf 1761491) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 16913072200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 53332690034775) (lf 141304358887647)) (node (lf 35736342732825) (lf 106115691389089) (lf 1062975421309026468) (lf 3350935))) (node (node (node (lf 13221601413) (lf 11543969816) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 1925339) (lf 132507057823917)) (node (node (lf 5435957257) (lf 12214460470) (lf 5435957257) (lf 5435957257)) (lf 62125695639569) (lf 4353854988144777773078) (lf 1728691)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 12819194011) (lf 122610245099679) (lf 141304224686305)) (node (lf 106113677893785) (lf 680003) (lf 9076870068535266394310) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 11544002588) (lf 40133852209157) (lf 40133852209157)) (lf 128105521225897) (lf 778319) (lf 69826572574767)) (node (node (lf 1237139) (lf 125357211287616) (lf 1237139) (lf 1237139)) (lf 132503030833297) (lf 5973401673) (lf 16577781975)) (node (node (lf 414348759850500108) (lf 16913317990) (lf 414348759850500108) (lf 414348759850500108)) (lf 69823350956063) (lf 141302345441441) (lf 3326211)) (node (lf 15235063971) (lf 125907571875973) (lf 57731273269289) (lf 3195245))) (node (node (node (lf 6198790635083801870468) (lf 100066832859176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390292621) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 30238650343447) (lf 15302418532) (lf 30238650343447) (lf 30238650343447)) (lf 4094058533) (lf 123709622395033) (lf 2056411)) (node (lf 12819112095) (lf 12819292319) (lf 15772475619) (lf 3178785)) (node (lf 125905424130211) (lf 44535120453701) (lf 132506789388457) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 745539) (lf 62129722712165)) (node (node (lf 1302673) (lf 1695916) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 14430134419) (lf 811059)) (node (node (lf 48930482233367) (lf 15033172047) (lf 48930482233367) (lf 48930482233367)) (lf 7010591510958326464662) (lf 53332690001951) (lf 9445881521099734106334)) (node (lf 53330676293661) (lf 141300197695665) (lf 61029808365639) (lf 3293509))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 468400752277372964) (lf 6241787981) (lf 139104127590605)) (node (node (lf 9731940489) (lf 125356540198966) (lf 9731940489) (lf 9731940489)) (lf 11216124835161333678096) (lf 122610110881943) (lf 974951)) (node (node (lf 14564139161) (lf 16913186902) (lf 14564139161) (lf 14564139161)) (lf 137451705614506) (lf 9371950412022486253726) (lf 1157564759124345056)) (node (lf 106113677861009) (lf 1728707) (lf 9076870068535266164902) (lf 3227987))) (node (node (node (lf 40134926016521) (lf 13087506460) (lf 40134926016521) (lf 40134926016521)) (lf 8560118005452542083208) (lf 1827023) (lf 110621361574202983892762670)) (node (node (lf 12013723795) (lf 139650862661696) (lf 12013723795) (lf 12013723795)) (lf 132504104607889) (lf 53332287234073) (lf 2056315)) (node (node (lf 87971467575436) (lf 17047715966) (lf 87971467575436) (lf 87971467575436)) (lf 11732696719620923834398) (lf 1153045214564843680) (lf 3227913)) (node (lf 15235113123) (lf 15369543813) (lf 7047258153) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 109962437656616) (lf 86321394720901) (lf 86321394720901)) (lf 792728653582860428) (lf 132506252353737) (lf 508967238281003056)) (node (node (lf 47832447049751) (lf 16107724912) (lf 47832447049751) (lf 47832447049751)) (lf 491556) (lf 8255168603) (lf 17181942010)) (node (lf 14966579355) (lf 140200551833775) (lf 1876069) (lf 3227943)) (node (lf 125905424130181) (lf 3246987285079943315464) (lf 1080992019110232232) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 16107044871) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1695949) (lf 132507057873125)) (node (node (lf 1433735) (lf 15436447846) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 1777861) (lf 2023651)) (node (node (lf 396334361072549896) (lf 15435874383) (lf 396334361072549896) (lf 396334361072549896)) (lf 9076653869361651826838) (lf 105785658223678075989245982) (lf 9445881518900173848766)) (node (lf 53330676293649) (lf 1153027620231119024) (lf 4353900032388126785574) (lf 3260743))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 7315628109) (lf 9298240007368016167116)) (node (node (lf 14026940553) (lf 139650191573046) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 9076798002144061571222) (lf 8523800663)) (node (node (lf 10537361555) (lf 131956428636256) (lf 10537361555) (lf 10537361555)) (lf 1126004372394033306) (lf 53332555735073) (lf 3162371)) (node (lf 8264866511433774596240) (lf 55530236715013) (lf 7047274597) (lf 3195229))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 163834346455083) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 10537345157) (lf 1695811) (lf 10537345157) (lf 10537345157)) (lf 417811) (lf 14564384969) (lf 17114833147)) (node (lf 2080595991) (lf 12953575583) (lf 6913040483) (lf 3211535)) (node (lf 55528088969251) (lf 98530627489893313900199942) (lf 7047028777) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 8855446076609906966728) (lf 141303419347177)) (node (node (lf 100615582834835) (lf 17047249022) (lf 100615582834835) (lf 100615582834835)) (lf 279253416822489110) (lf 14698569883) (lf 69827243663423)) (node (lf 1318945) (lf 35738356260913) (lf 468429893160960036) (lf 3244337)) (node (lf 1026915284114751620) (lf 114912455614661) (lf 7449960547) (lf 1597447))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 8560226109437932765320) (lf 16846266603)) (node (node (lf 253969) (lf 139649252048936) (lf 253969) (lf 253969)) (lf 7449485359) (lf 6107619411) (lf 1007735)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 1567305453124927564) (lf 572024230268092478)) (node (lf 53328528793625) (lf 35738289045536) (lf 1062977070778040516) (lf 3326269))) (node (node (node (lf 11074084997) (lf 17046757502) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 1925327) (lf 139104127639725)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 47834326425623) (lf 2056371)) (node (node (lf 14563877015) (lf 2064591) (lf 14563877015) (lf 14563877015)) (lf 106115288604825) (lf 123710025162911) (lf 141304358904033)) (node (lf 106113677910169) (lf 1597507) (lf 131407277777095) (lf 3260747))) (node (node (node (lf 1122313) (lf 16912678936) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 1695823) (lf 62129856929839)) (node (node (lf 1204243) (lf 13893107776) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 53332287348809) (lf 17114783975)) (node (node (lf 981871590655615122) (lf 16913301604) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 141302345490649) (lf 3260675)) (node (lf 3615787041520735256611) (lf 112713432342661) (lf 62129454243881) (lf 3277151))) (node (node (node (lf 92919001391241) (lf 16912711708) (lf 92919001391241) (lf 92919001391241)) (lf 11745452195) (lf 62127843385361) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 15101272265) (lf 17114816731)) (node (lf 3468267126628559306774) (lf 140200686117039) (lf 15504023779) (lf 3211543)) (node (lf 6778298373) (lf 8486430125394151096454) (lf 132506789404841) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 647245) (lf 15772442795)) (node (node (lf 647215) (lf 1597612) (lf 647215) (lf 647215)) (lf 12819243183) (lf 1794259) (lf 1007699)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 69825498701915) (lf 141304358756543)) (node (lf 53328528777241) (lf 141300197744825) (lf 1062977070777794724) (lf 3178821))) (node (node (node (lf 1351813) (lf 100065759117336) (lf 1351813) (lf 1351813)) (lf 22542605918217) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 3288604689) (lf 13893025846) (lf 3288604689) (lf 3288604689)) (lf 62126769446929) (lf 4353827965996922093590) (lf 1126035161941164210)) (node (node (lf 119309428007063) (lf 125358687682646) (lf 119309428007063) (lf 119309428007063)) (lf 16845889691) (lf 140202699579551) (lf 141304224686273)) (node (lf 106113677893777) (lf 811075) (lf 9076870068535266394278) (lf 3211601))) (node (node (node (lf 40134925950981) (lf 100066027552796) (lf 40134925950981) (lf 40134925950981)) (lf 6789194545579406164104) (lf 909391) (lf 69826438324327)) (node (node (lf 1269907) (lf 126456722931776) (lf 1269907) (lf 1269907)) (lf 106114751733905) (lf 48934106505241) (lf 16577781943)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 69823216672815) (lf 1153045214564909264) (lf 3350935)) (node (lf 11476983971) (lf 15369609413) (lf 7584161893) (lf 3342701))) (node (node (node (lf 7379382255801213173892) (lf 105564391079976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304007577771) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 4026941476) (lf 1008925627905540248) (lf 141304224768237)) (node (lf 14966595743) (lf 17114325175) (lf 15504007331) (lf 3178789)) (node (lf 125905692565667) (lf 44535120453641) (lf 128108474212521) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 876611) (lf 62129722662989)) (node (node (lf 1433745) (lf 14362706006) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 14698569875) (lf 679987)) (node (node (lf 17593863946248) (lf 15034081376) (lf 17593863946248) (lf 17593863946248)) (lf 9076653869361651925158) (lf 69825498701855) (lf 9445881521099734106302)) (node (lf 35736342700049) (lf 141300197695649) (lf 61029808136231) (lf 3342661))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 468396903785332744) (lf 7315529805) (lf 139104127590573)) (node (node (lf 10805715085) (lf 126456051843126) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 122609976533143) (lf 974935)) (node (node (lf 7969822190145161576584) (lf 139652339056726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 137451705614490) (lf 1843297) (lf 1157564759124345024)) (node (lf 123705863905425) (lf 1859779) (lf 9076870067985174806694) (lf 3277139))) (node (node (node (lf 40134926082057) (lf 109961632350236) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 1958095) (lf 132507192090855)) (node (node (lf 10537345171) (lf 13422362691) (lf 10537345171) (lf 10537345171)) (lf 1466419) (lf 6510288921) (lf 8523833451)) (node (lf 2214846487) (lf 11732696719070564040734) (lf 9445746397715736690848) (lf 3326217)) (node (lf 8338730055520019054755) (lf 8412634141899923931268) (lf 7584161865) (lf 3309935))) (node (node (node (lf 95117487743109) (lf 11274936360) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693907620) (lf 123709085524113) (lf 508967238012370992)) (node (node (lf 84022336846697872777953286) (lf 2064451) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 14967070931) (lf 16980590828)) (node (lf 12819095703) (lf 140200551833759) (lf 59930162274341) (lf 3309863)) (node (lf 125905692565637) (lf 3837319124235667931144) (lf 1080992018976014504) (lf 12214919222)))) (node (node (node (node (lf 2483101701) (lf 16107233392) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 1679555) (lf 139104396091627)) (node (node (lf 1433759) (lf 16107536496) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 14497235140) (lf 2023635)) (node (node (lf 48380659310600) (lf 15436734566) (lf 48380659310600) (lf 48380659310600)) (lf 9076653868811560468630) (lf 123710025195735) (lf 9408965512754617893054)) (node (lf 87045020344130017658339344) (lf 1153027620231119008) (lf 4353927054535982366758) (lf 3342663))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (lf 92919941079177) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 11879587985) (lf 12885450816) (lf 11879587985) (lf 11879587985)) (lf 132503030849705) (lf 9076770979996205891734) (lf 8523800631)) (node (node (lf 14698127515) (lf 16913268832) (lf 14698127515) (lf 14698127515)) (lf 4362575901) (lf 436900847076180048) (lf 3187075)) (node (lf 1335331) (lf 11953832472922519257092) (lf 57731273498697) (lf 3244381))) (node (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 11745468587) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 1286297) (lf 1597519) (lf 1286297) (lf 1286297)) (lf 3691405347) (lf 14564384921) (lf 16980599019)) (node (lf 6375596059) (lf 17114341567) (lf 7181475939) (lf 3244303)) (node (lf 6778298403) (lf 98531217785703672605851654) (lf 132506789404901) (lf 3195259))) (node (node (node (lf 112711552966797) (lf 125355600674856) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693858444) (lf 8265082710607389065360) (lf 9445818464107210014896)) (node (node (lf 118207768879251) (lf 13422420040) (lf 118207768879251) (lf 118207768879251)) (lf 531458844581576742) (lf 16846119067) (lf 69826438225983)) (node (lf 18144022470681) (lf 35738356260897) (lf 486444291670442020) (lf 3309873)) (node (lf 1368103) (lf 128107132035269) (lf 8255299691) (lf 1105987))))) (node (node (node (node (node (lf 1106053) (lf 1105999) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 385041) (lf 12215222326) (lf 385041) (lf 385041)) (lf 4228243495) (lf 5839151123) (lf 974947)) (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 135802505339063) (lf 1567303803656044572) (lf 572022031244836926)) (node (lf 53330676293663) (lf 35738154827808) (lf 1062977070778040484) (lf 3244351))) (node (node (node (lf 1155205) (lf 85772107743256) (lf 1155205) (lf 1155205)) (lf 8486322024707295297670) (lf 1794243) (lf 139104396091621)) (node (node (lf 2214731785) (lf 13087719478) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 52232641372183) (lf 1859795)) (node (node (lf 88520954929289) (lf 17046683727) (lf 88520954929289) (lf 88520954929289)) (lf 101717040758936) (lf 140202833862815) (lf 141304358904001)) (node (lf 123705863954585) (lf 565315) (lf 131407143526567) (lf 3293515))) (node (node (node (lf 22541129293829) (lf 139648178307096) (lf 22541129293829) (lf 22541129293829)) (lf 128104984289445) (lf 663631) (lf 69826572574823)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 6510288983) (lf 17114783959)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 141302345490593) (lf 3285391)) (node (lf 11208532131) (lf 15369576645) (lf 7047274569) (lf 3318163))) (node (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 15771984035) (lf 62128917192721) (lf 9372026984762097385646)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 1466531) (lf 15101272217) (lf 2089211)) (node (lf 10805829787) (lf 140200686117023) (lf 15772459235) (lf 3227927)) (node (lf 10773348921001831055364) (lf 8486466157489704943750) (lf 128108608430249) (lf 10469212167)))) (node (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 876621) (lf 9224444023324234498218)) (node (node (lf 9961593105864873607174) (lf 13423181896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 1728659) (lf 1007667)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 135802505322663) (lf 53332690034719) (lf 140204578824415)) (node (lf 35736342732817) (lf 141300197744817) (lf 1892455) (lf 3195205))) (node (node (node (lf 1613957) (lf 105563317338136) (lf 1613957) (lf 1613957)) (lf 26940786663433) (lf 1679437) (lf 139104396091565)) (node (node (lf 5436088337) (lf 117659958689846) (lf 5436088337) (lf 5436088337)) (lf 11215908654132681310224) (lf 4353854988144777674774) (lf 2023543)) (node (node (lf 12416458905) (lf 126458199326806) (lf 12416458905) (lf 12416458905)) (lf 12013887643) (lf 8265145767599913156766) (lf 141304224555201)) (node (lf 123705863938193) (lf 1614019) (lf 8781695141208057757862) (lf 3244369))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 1712335) (lf 69826438291503)) (node (node (lf 1466515) (lf 131954281152576) (lf 1466515) (lf 1466515)) (lf 132504104607913) (lf 5973401625) (lf 16577650871)) (node (node (lf 88521223397517) (lf 16913399920) (lf 88521223397517) (lf 88521223397517)) (lf 69823216672799) (lf 1013431976446263456) (lf 3178761)) (node (lf 12013854883) (lf 13758931077) (lf 62129454227497) (lf 3211631))) (node (node (node (lf 7379454317793297612932) (lf 11274838056) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 130303739125901) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 47832447000599) (lf 15436636262) (lf 47832447000599) (lf 47832447000599)) (lf 491570) (lf 1794139) (lf 140754468946156)) (node (lf 10671579287) (lf 17114325167) (lf 15772442787) (lf 3326245)) (node (lf 95119098552453) (lf 48933703852041) (lf 132506789159081) (lf 1409031)))) (node (node (node (node (lf 1597603) (lf 15435874311) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 876635) (lf 1639371844329750604)) (node (node (lf 1695889) (lf 15033794656) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 1777875) (lf 549504032302579762)) (node (node (lf 48380659310614) (lf 15301640271) (lf 48380659310614) (lf 48380659310614)) (lf 9076653869361651925142) (lf 69825364451415) (lf 9445881521099733975230)) (node (lf 53328528744465) (lf 141300197630113) (lf 4353927054535982596166) (lf 3211591))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 468400752277372936) (lf 6241755205) (lf 130307497500845)) (node (node (lf 14026940557) (lf 131953610063926) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 9076798002144061571270) (lf 974903)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 137451705548954) (lf 53332690051105) (lf 1157564758318907584)) (node (lf 123708011454617) (lf 1613893) (lf 1908841) (lf 3342675))) (node (node (node (lf 79790579942186610048679940) (lf 10469629980) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 1712209) (lf 140203907735787)) (node (node (lf 1253523) (lf 13423370312) (lf 1253523) (lf 1253523)) (lf 450611) (lf 5973286937) (lf 8523833435)) (node (lf 4228128799) (lf 12953575607) (lf 1153045214162190496) (lf 3326221)) (node (lf 1351717) (lf 1630279) (lf 7584161833) (lf 3342703))) (node (node (node (lf 95118293082253) (lf 13892911144) (lf 95118293082253) (lf 95118293082253)) (lf 8707655931444491223180) (lf 132505178546321) (lf 508966138500743216)) (node (node (lf 84023517438318590189256710) (lf 2064579) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307680279) (lf 16846151899) (lf 17181941996)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 486445941139456068) (lf 3195179)) (node (lf 774711505958748292) (lf 3837319128084159971336) (lf 1925227) (lf 12885426183)))) (node (node (node (node (lf 4630585349) (lf 2064391) (lf 4630585349) (lf 4630585349)) (lf 127005875298467) (lf 1794253) (lf 132507057873069)) (node (node (lf 1695903) (lf 2064556) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 1761367) (lf 2023603)) (node (node (lf 10805780631) (lf 16107044943) (lf 10805780631) (lf 10805780631)) (lf 106115288719529) (lf 140202833862875) (lf 141304359002353)) (node (lf 87046201075363972919820304) (lf 1153027620231053472) (lf 4353927053985891008550) (lf 3162443))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (lf 128104447402149) (lf 15906480325) (lf 1957999)) (node (node (lf 14027071633) (lf 13087801408) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 9076798002144061472918) (lf 7986798679)) (node (node (lf 10671579283) (lf 139653010145376) (lf 10671579283) (lf 10671579283)) (lf 173727132655644) (lf 436900847076180000) (lf 3195139)) (node (lf 2617548835) (lf 11953940561512599404548) (lf 57731273498665) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 11611234467) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 1253509) (lf 1695939) (lf 1253509) (lf 1253509)) (lf 3691405331) (lf 123709622509769) (lf 16980599003)) (node (lf 4228112407) (lf 106115691372719) (lf 6778806307) (lf 3260687)) (node (lf 2751766533) (lf 98531217821735768159698950) (lf 128108608659657) (lf 3219847))) (node (node (node (lf 918820095555379332) (lf 126455112319016) (lf 918820095555379332) (lf 918820095555379332)) (lf 1433647) (lf 8855378520966094717072) (lf 8892402629997261095088)) (node (node (lf 100615985504407) (lf 13893173320) (lf 100615985504407) (lf 100615985504407)) (lf 531458844581576726) (lf 1126021967331868826) (lf 572024230805094494)) (node (lf 35736342749213) (lf 35738356162593) (lf 486445941139210276) (lf 3326257)) (node (lf 30239321546787) (lf 128107668906121) (lf 4501501009324950700074) (lf 1597575))))))
set_option maxRecDepth 524288 in
private def p2470910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c3c4c789011d1d7e3e9875e866f0c9c1cc4331866e1a941984b2d83ae25f24c4c6b113112cae0f0889896530b5c4ca4b278d6a1adc4574b2585ae0bf2591c341073d2c861ae839e963f178c32c8680963b05ec1cf4b1b85ae263258cc5650b0d2c5e0f082f0962b07c42b2858894430c5c18a80ff14412c4e10c831495571ac45554b1181ca12aa1afc36106be028a587c6b7116926964d285db0b8e21fa4d2c9a510e5278616689e086eb0dcc1ba80a2961b040409a471b80ca030a38cc71b0d321c62585c2e10669090e12183989613118433b4b078d120bba578c56515e12c16072850909752c0e3058268960307a412f827295ff097c0ea450b890a142c2544afd8fb61cec00247918fb21e4257dc2810ce52be6077811895ef01a412a4af588c219d2579c0e509591d4e3ec875295e31b1432c85aa95df1b142b686ac93cb0c7c4f24aed897a12fc248853095d70b041cd47a98f521062574c1e10b9e08e2573c6110de92b9616b830095c71a7424e4ae188c60fda4f3c319062e0a5c4f34adf8d4e16d256ec1d704992b6e34c831495b315842b1897a95af03ac073874295ab07844be4ad388c20fe2568c1e1128d2b3e07786c305fd2b360d689ee95970f642cd4ac9858e0adc0514973855e25cc0474aaf89a62aba563c0ef022d1d6e3ad808e958b0f64561c55b0b2d2b0631c8aa0957f087418a4abd83260e1a55dc5dd0b0d2ae62308542956f041418c49898d6e22ea3d1c7a308311e7e20c89890f3d2ad62ad85769567040425e4ab186820c52557c18d155b015408e4aab8d662532554c1d705e12a9e093824c954b085418a47a5879a162a3a3c4190e8e1e92551c1fd0b352a8603e827c953f0f0426d849c953b015426b81189537039408b4a998d1615e254bc26304f52a562ec8a9388c20fda4cac6c113292a4601b803906012a3e0b78144951b081c2e5823495170b841ab8334951306cc166832507410d5604783550f131d7c3e98788950f05b4542c0bd01452a0e1e6849c950315941e385df0b1129fe0f983d30b1129f628e8491096d29ee07f80a294f3123424e42bd857a028a53bc61b0ace1612030c0610792101a505c6db141529d61e0849c94e70b4c15f80a294e311dc0514a6f817a0a3c051473d8e7a1e7c20c4a6d8c8e14443424a6b8ab615e2534c7df0e7d299e15684670ced29961f385e707c5298e19a84f90e392986300866505360a541994a2f8dee1bcc30e862d145d25b635e83470c8e17144b64a5f8bf217ec2bb470782e613e4298470587ea02ac1f846858e0e1a143824a5d8d121a3c3814a5b858229024ffc1b713fd296632686fe94af292c0518a5582720dac19a4a4b84ba292a529c3c70b0929463238670949f1a8437a4a4d8f421062525c36906652926364831692ef0dbc4bb4a478dc21b9c3994a459196189c4674a438a461b1c38b4a4183d2093251fc25f067128f61a08347066a28ee37086e712a527be1ac89ee947314443814a3782ce287619a833902d6287251ac2b5014528ce1b68316946308641b48312945f1b7c2164a2d90ba21944338a2b8e422812514c5110a81289e1b283670145289612a81c704ad288e1ab8316944308640514a1f858a07c412b4a1d8526028a50dc1eb04a5286624586c70979285e2b28584942b18d42c34a138d661ad443f83e110f128463138586941f1a8c37a4a0d843a094a505c6590e29282636784ba8f371f4c3cd4a0787c21b2c25e4a058db61bca501c31714031a6419a49ff8e5e0e8a4fec3c70b1127ee10a82e3063127e610a824c93ef0d8c364871493eb0d841cc49f38ab616ec2bd49f180320ebc1d88406888309cc13a844100fd27be1ad80a293cb08644f2835f13db1a7c18d49eb842a0b8c18949e9851a279e0b580a293cb0d7c18949e38576086412a49e18576028a4efc35d0669277631786f0939f15a44e749db8d8e12ea4ecc9d905820b1446749d991120b3c44e49d78c6a1bc24eac1f10bda09423bbc7df0eed274e19282c1049927462398408939f035c00c49cd8e4223224e5c2cf0d0127262b786ac938f05cc0a249c58c9219044e1c08f08321d6c3ef87a093830c5418c8175021526fe36d86f0937b122c25e49bb8dc21ab24dcc5650bc216b24dbc16f01a204224dac5110a7d26ce0c583869363122c25d49af891a1ab24d6c6110de126ae10385989353133c48049a7891612da4d2c5c9120d268e022811a9343023c02d87590fb61d3a4cfc6c10b321a4c180499d817609423b1c79d0e9b023c3a6876293370734113499985920e7a4cbc1a90372028a4cac20705f9264e24584c09323075c176498f8d8225b24c6c1e105d9262e0cc838293131cf43e4c7c90c2d261e0c98382930b125435649838bd60b4412b80bb0d051d0e002808f0e7e1f7c3ad4741800a1d0c3a0498185ae0bba4bfc0e505fd25f616b82f092f7001420c87410fb21e8a4bcc325074525de1b880a292eb023c15889738eb21f6c3bc4971865609e20d1c1af0346028a4b7c5e5043a0952214c429003125b610385990d260bf24b5c20d0c9216624b4c4ab0d2a0bfa4b3c45d0a06150a4b2c5010a1614fa4b1c2d712c30cf4177495f92be131c268890092bf24ac265890292bb131c26a883a92b7130c26384d1120225661e3849c92af25544a085c1128525562e685bb1291) (ReplayFast.packedGroup 6 0x1b7436f863900192f4600a80170fa52f3e35384b6979b0aa41c24bcb802e00544194bc9802e00543ef4a9580aa134c54a4bc7840607fc56b4bc588921d8c1ef4bc38c2215e232fc6c50cbe16aa5e0c16f01a204325dfc07704e52ef649b81dd11ca244c40787429777197c2b5860e97730e943dd8742976f155c386854e976b0b8412f81e9042a075434d8319062a03fc1b480a300ca0b0c1264bb386ae0c845d88399056e2b2407f8bac97630b041928398975f0f4c018863b04f92eb61708313062e1a64366833304be08925d5c25f16c6005a5a7c2e9169e00525d4c91509aa20e25cfcb9f12292e9e47f84d112292e9641984cf0fd12e8e4ae892b099e20f25d0c6eb09fd2e7e2638910973b211c26b890c86570cac1c7827893532e744d48834973b132c26b883a97372e6441e84d712052e6626a84d110692e5e25c84bb0d960f925cac5670d592e4e17482e7084d2e2e09e86eb15152cfe16c82db0e8129963758141151529363588aab043e1f6a51bc6eb11c60cd2500c2e106da277e37383329337017406148fb8dce277a479c2b7058e23ca47bc69f140123ce4f780a302720cc2477c2e7067123ae42481e110bd239e16b82fe8b5f16bc34d85b291c7050c21348df84f209cc30f862b002e00340fc48dd802a1fea46bc727167d229e2688ab8911b026451b4019903a0062408c811114d21c6410888c90671f9441948538fea21c23fdc7f910a51fa640687fa8fc320643f047df8fd21f7a3eec8150fb91f6e41287da8fb31fb43ec47d38fe21f4a3e5c8010f9522fe36f8b9290131144532442d901210b23ddc8070f751e2e019878a8763010c1d843a58ffa0e923ffc04113350f9e22883e687c711441f143e588a20f923e3c8090f8d0f7e22483de87bb11241ee43db88920f6a1efc3a907bd0f761d483dc87b70ea41ed442d8ffe10b200bc01708590036006842c802b0054216401991e60062453c8e70031223647b8018906720cc00c4871914e0062429c8bf00311fee47180188fc323bc00c47df90a600623eec8eb00311f6e47d80188fb321c400c47d3911a00623e5c8d700311f1e46f80188f77237400c478b8ff60062213c42700310ec61d88018874b0e9400c43b38766006220ec41d00310ebe1d78018876b0ed400c474b8f161d2a3c2c78b0f091dfe3c5877e8edf1e2c3b747578f161d5a3aac78b0ea910663e38418811f1f1c04740058f8e00123c9c7c70f251d163e9874489131f6424447738fb21dca3b3c7d90ecd1e663ec87988f4f1f7c3d347b78fbe293239fc7df0e7d1ed63ef87ca8f671f7c3dd478f8fbe1e3a3acc7db0eb11b663f086d88f4f1f7436c44898f6612223b0c7b709111d763da848888331e9c20c408f8ec2023a3acc759011d1d263ae808e800b1d2400247458e8a00123a5c74b00092cfe5c58b3e965f0aa45974a218646288256bc03715ad295e1708a568f4311343d04ad9875a2b62517c3af145d298622a8a6094c71bac5314a37813e28da4e7c3b5139d268601a89a094070b84501496b8d8225aa5c5c2c917152e4e24684fe80c313a40304a978c4a2a5a535c5bb14d529961d88a6494970b845254a3185c228c250fc5eb143d278e18f89e2841f00e410740f5806e03d2108c039042112261d5848888d7111c2354651889a1942329c44d0ca5146e225851a877f0e9c1df43bd874e0ef202dc03500b5016601a805880af00d402b43df80760f7a1eec03b07b90f6e01d83da88d3111c23440f9806e03e207bc03701ed2e261b68b8894df11545374a8788a62a1a035c03d00d501b601e806c88ff113c23f447d889e11f2240c44f090111ee227847a821700fc085410d807e0432084c03f0211266e148899a844b0104112466388aa198a111c0410445089e02082268a63114c29843d5875e0f52332c4550cc9199e22a86668ae30ed42b8453388a614ca297c4530a5d0f9e1d883e687c70ec41f1466988aa19a21f2c3b107c901be01e806e96070a54581470788a61c1a4dbc03f136d2df6229844f16f92e461b1872707412e3e3238b8d8ab616623afc75f011d29a60028a690ec92e2e3938b2097131b24373871c970f0b6c16c81df0e811e263c48350970b03bc1804b838d36162a5c0c21b05391cfe39f800496ff01741264b7d8a9e24525bdc6470e012de6103823496ef0eb434b4b758ba6175c4a149e98ce219dc32182ab138509861308274817b02f44f44b738ad207525b8c6930af12dbe08283168edb01a4460473b800a079c39d87db0ed92db62bc8b6b8d260bc25b4c2c301450b2e308827a85730b2c15c80a296cf07f41804b6584be0cca5b1c6e906652d8613081d48f43106432887a10fbe1f3a5afc6cf020e0c5a5aec6a50e2d2d6e01f8041104a1b2418e4b598d4a0c525abc01b0e812d5608084b896a70b8401f804106252d461708b4f8dd2098c1994b4d9052078441f4b4b83c2250a5a4c6a10b152d1e315858c967f2cfc59041cf83a2073c3564b45828a0cd25a1c32707452d0628c851713852cfe373835d057e1c9c539813906620cd434f82e716061c5259ec5650bba16123b5c76b011d2cee363871c833b023c0ce876b8eb21f6c3b54b398c5607c42c64b3788a6113c2aa44bf840e191c2ce44b989721a7425f4b358d960f8425f4b338e7a1e32598c5df0b092cbe15182ab06a7)) (q (ReplayFast.packedGroup 6 0xedc5b5857a95fb2bf43c683bc9ad7356c2bc4d698cc20d9438a4d6783c20bca6b2ca9b063928361918a0c9ac702a41aa4d61864603fc09a4d5f850a0a042cc4d5d8e3e1b145054d5b8d26263268dc1e51a3535661768d578d2615ea6aac1dd0e81354e36d871f0de535460f082b09a8f06b46a34d4f8caa15ac2d64d4d858a2a826a5c23d0809352634684aa9a8f06840514d458aca18ac0f8858694e32c7c0bc8a7096bb02a4055867694df0d8c364839d07362d745374d4382f6045a6a0c01f077d2bc62ee8af082f31964362871302f21c5269fc0ab014e150269ecc81095134ee1ec84a89a730b5c1764d37858a19f269ac1bf05d934ce16b8ace9a6302540364d2f87b212ba696c19702351d0e10181ff0e8534ae11681189a5305dc0844d2781ca0f5c25e4d258d8203bc26683d906021a542564d238aca15a41134d21854e066c1c34d1f81c20f5268ec7491a372cfc1774b7196e20bb25aec16902da2d7268cc2a91a2f173c0f082329a2b075c1794d1386920d2c4e14d038b8a340a688c64b0c86270a687c2f3170f2e1c1774d0d804600b41294d0b88c2170c5284d0983fa1672683c48b12b1341602984651a01340e32486749a03170c1ec83f699ff1d9c07a4cfd8b721ae43238ac2971f16e45c74ac58d76191c5624a8d80aa0b5c3608207151a0c040ef81d915ad33ee288851306a933e61db857696bb2d7418b4cf785c61b3410f831c99eb1bd4350858699e711842a04cf1897a12dc0bb8cef81960422676c33d070533ae5bd868b0b2d33a61c286851472061c0cd864b0c861b5c4e18beb17b210ec29e4aed897212f457686ab02f22d7a673c3d90b39337e36a8cde99cb0d2415283849817184c6054ce389161272670c64716f61a1436a8be299bf1b5c4e14cdd81ca12e266dc29f04993366348859699af15ac3564cd58dae1bfa5ecc46717b1334e07784c9159e1a542554bf783c22fda668c4ab0d1a28e2667c3d90b2d333623085d90ce9332e36f86f29993144429e4cc78d1a323a002c005067d33164b58ad69987189c3788a2f0d421612660c2a917bd32fe2b285b0997b1b846264a118bd6284265dc3451973061c1c14cb78e7e32d63cb83da995b0a446564cb383ca0bc2658ccaf10e22d961738b64995f0ba409d833499571af46554cad839a09a215ec2d1057932ae16b834705fd288e1708a22956307f45584ca987b61e643d14ca783c215ea3b1c5990b2e08143b183da994b05a40844ca3893a328601783d4821b034c0864c9f8092047264ec68f0e0129ee190835f062a0c5c1108a7a99371214243897a84cf099c0ea4c9985c60b941d74c9781da03a43a142dd85ba0b7c39f4c95877a1e3c3a84c93840e08da648c3470d7a1c0a647c6bb0a221bfa646c1050926281a645c2a9136532262fd8696938b19dc339846708ba2712643c39d07460b1c5134c8585120a141194c838aba15da640c6910b3531fe3d1855f0e8131f61508349070131ee3d18799138614641ed4c798bc631de366856d043e16b263ac28b138531ce07c811a98e302b408e4c6f854e31b60ca838698d70614075811a98d3190c3804a4986c62922633c05507ed319654887f298c7111c226867098c30d041c14c5f8dc21bca62ec19700a2047262dc7790565316617e8bc705fd315e0ca874898ab15a42c541e38092078c11c4c5383060e0a628c18d022d313e4928017001a00544384bcb8dbe1b7441c800d1795313631386ee98971b7436f862d97b618b2624c04f031204725eecbdd188f18bc31c892097b7189c31989219242005c0068015003118b64a189190c5a005c0068bda988b3114614c62f1851311644e86271131237646e888898870aa40cc838698830aa44444c3f869e0d343ad4c3d83c22db261dc1851873057c08b4c378316045a5e5c8390dba1b7c5e54beb8cee2fac233875a986b08cc00e82368c8b1cfc3a0875b0c8a1e8a619c055046930c601b80350235143e287853e985f1c8c397893e939b27344694c2d985a2544395893e985b1c8438f893a9857111c2268674985318d44a14c278332308a612c3b3076a1ab2002c0050f05308e223844b0a81308649387231185307e397872d12753076218854298370acc1194c19894e165a60bc9130e56247a60acc1311a61c7c4674c138e461cb44a84c119142251c607c6350de929a653480f88ed7055c0ac8702833f1dac0cf4c0d889a112c37f4b7787562dda5f5c6770ce611745f54a4f949e162a604c8771811302e30a87a29813003400b80150fb1301e32386b90dfd3016309855d0af12cc632186130ce50f0e1e18b3098071b74600c6210de92ffe1d1839d06c22b225fec1fd01ca0c725e9c8c517a52f260068bc897f700dc01a811895d301545744bf986920d2c3a44bf78ab616fc2bc4bf588d61cf43d54bf38c02198a5f8c315063205d4065810a97df22b400b800d002a214a5f6c29704490a3e147866297d7190c3db4be987ae0fc251cc6bb14712dee35c8b7a97cf1d243cc83dc97cb18bc37b4be38a1a14544e14be1809e065c08e4bdf80aa176411c4adf95be13025eec893113a18b45e8c00d17a12f6e00a87dc97a7005c00a800d0ff5237637986df0dee18e431288c517a6005c46e4bd988ba270a5ebc4b90976010c2488493002e0eca5eac50907ae12e25e9c6f30dee) (ReplayFast.packedGroup 6 0x1ce439a8bb7092e1ab40e5827b0c222d2c5df4b6984e2004458082c3017a0a3470d81528b7309c40088c5f159a054c0b885b916d22c022dcc27118be00440058a3f04be387c2dc8b4b910607844a24667969622022dcc27118be2b340a9832d1c3a00440058a3f04be387c6ca8011001628fc12f82711c3e2514008800b147e097c1388e1f159a054c1968e1d0c2209e40b8828d0146030413d81cb0b720d04441894b0ab62ca42bd88b9076e2804333860f0886005a6cacc5f177f253c4a28d9512952b36008800b147e097c13880bd177e237c566817b0682220c4688bcd129d387e0f688ef04f53876173825f06660ce40b882710022002c51f82b9177e237a3d2c1ed0c6e1e9270ac87b055224ea14bc297070923be3118e14852f0664422427184be00440058a3f05ce01f403b801713de25dc2b788ef0dd205c452b8377052e0a6c138860e977f097c008800b147e0b9c0f48b01177e01f400b856f11de0a5c70dc17101453866008800b147e1b8437a8e178c72189400b48df84f218c446f4e158c6e005a2dcc5b91c2a25042e289429c2b16fc2e789488b7321f444085b910fd384e12f82e700220a5c13988f306ed2b860298ae09c230cf41794a3f827a1bac5c98a3e9c1b0aac1518be293bf0d744ef435986b20cc24b8c7f5115a25c40d689ef1c1936663528d989c1b25c445687f5034229cc6a38e0d110d383e340843d0cf9383612e8331027a053c706827892e3221c16489710732383c03d80d902a2214c12f83309c1f037407080d9064e2c044294971910e0b243fa88ad13de01dc0a98971027a3836318861f17dd382e09e81529c131c0c14586fe91df1ba4477461b8c36161a703c25d04e53816375813d06692d8e3038b629c071d7c3b480f89c03251c1a388b29bff077c0ec87409bfb0c8418b4dfb89ca2eda57fc2e70ada07a457f4df985ae1b0410383009bef18c430f8c4e9beb04f45d04df38b9a19d26f8c6e10ddd37be31788a098f7013c69643cf875231ea015c3cf005537360288dcc99530ea46544bb580222ed2149c00f0525099e2b782669bdb010402185ae9bd7114422a85ae99d3144467449e998c627a24e2cc2b138931ee2258c7a8c8b11343224baf867a2af2015c02b175d37362698ae09b5f0e9c6d74dad8d7636b267dc44b19f534462268d1097b3111c5ec49698d8625a23a1c0390e85334e3618cd2992f00dc64b4b4188962d0261dc4d518752ee63c58bb897c7112c5f14cd98d7e3362654c44b195136fe3538dbe8207003c0814d458bba351257ec3a715f905e638f817899370eac64d4bb586462ed25d5c2e71755279e6d489e69b0317846c04dc5863e3712681c2a31a052b162dc8ac49a9b18c46a642618c460982149c6eb0525371e1618dcc9b4f1a7c6e347ab8bda1eaa6ccc7271b31311e3648da695671b3c5594abb8aca2aea133c2e704cd0f0e2b283c2978b00ec5e24a4d949a2622446c09311192ade3678ab6967b189c59e4c2f8c4a311a5edc62117b5273661789cc97771b8c5dd4de98e5a2f9232fc56b0cbd2f464498bd09af71ba46bd4809808620221f3c04307cd0f9602183e484c307b41304de78d3600ac014858a946f24a40068a369bcb07341124de384c60ce26f0c0ef099231426efc4610b860fc26eec46107e10eee1dd81e50af528de4948017002a1f6a149c14305d2004c004842b146e0a4c19c4ddb86b209a26ecc5c307b2336666c84ac9baf1a6c2c34dd5843a1b3465f4dd3859a2d225bfc2cd16fd37461ab8dcf85c20c526e6c1ef16fd372e367816e995314442868ca89b9317b42c24cbf8bc232fa6e3c6ab061613026e2c9e304320aec6e28025049d36ee1ab86e11b7527066d489c087c7010c1f14dc5812a01b44f14dc386be2d7c0514dc185c208641b483149b7f127401780cb076936f62888cf29b770b84545816f062d36e635584b69b6f0b3402e82569b6b170c3238d7e9b6715b410b85ac9597118c2a045bd8b7a156c5654db188c60fe26d7c3b9077625ea6d6c51114721a342544175863205d418a4dab85ca042a66dc1d719b536a601f80410631369e10c837306293696161805d1b4707bc12b4aa585c62a92640cc81095905be068816e9b431ae41a4864f0e011eae03181f304ad11ae3d5846a9b3f1dfc3d44d9d87c2101a149c29304d1366e1ab839a9b330d9432e87149b2f14543814d958ab616e42bc4b8f8d722e3a081c2e506be040c0514d93998e12aa6c8c55b0b721662081c103062d363e03482569693019c12b4a2f8c4e28bc5a486f09afb06646be416f82de042a6c6c04b0239362e13281d49b13008c09a4d8785c60ec20fcc009002607e26c2c24f0172094a5b4c28d16d1360e19e88d0956f0b9455b4d818aca07cc0f583b10b612f2642c8bc893db0aa41c0431393da0c4a6bfc3d90d7614442cb868b0dfd2a160b38a848b671b2c2f383e10b6535f602a84d3023935ee37086eb189d0a5e149829703a9125624a80cd09fd34ae69583009af3078416d82f09aef1404286853e8ebb1e8c3ae86d50d2d35d60fe824c9ae7118429e4d71824a0c6263fc55d18fd0c6e19282cd05760d7c05180ff063535a608086cf09ba26f253dc6c51ad127fe19282c113fd29c6280850d0a79282e3668a7a82f31b6c0bc86c5141629cc1b28a709adf2b9c2bc4d6d893a))) (q (q (ReplayFast.packedGroup 6 0x106c22a8297115a090c7298d7b1252034c084810d066a0cc435486ab05ce16d42608269123a264c488410d883635ec211809f021a0ccc17382e90f8e0512086cd95124a21dc0508425021a244457a8deb0bce391447f826909962ec44ff817b1b7a245257ac92506f221dc21180a1013e109448e8993147f09a40098a3f0289264e6ca8647124a21dc46d8805176227fc0bd81ab122a38dc42c8a6d0a22323c6bb834f069a150436a8bd8821b24941bc887708a2108c050809f084a114c2608493028a28fc0d58bb104d1042643b8325124a106c6bd83790846028404f8425089e114c0848bc101a205145b481ab122a2ec41cc829f021a0ccc51f8268821b3654228845308aa1aa435585b5096e247427185c10c8e2bd447f4109883635ec43b84510142027c2128453066a0cc435582e7021a12dc13481291761034e20d8d7b052e027c4c989b70212034c19a49939ca624a4492841b1af6090c43b845108aa264c48e8e5b15be37ac2da85e70d4e26a468f872f0de5347e47f89111072365420d891509da11842888541031a127468f885893270a5c72989291b7620e46ca8647132624442678e4b122a14446c94e4b924a38a63978e4a9bfb1bcc4924dbb907222b407789931221369e3a5879c966f06ac5d84243852e2cdc12187ff115a07f45928e291b4d090e20d8d7b10ee0c9422884230142027c22a833106661aa417382e9044e05142d581ab0485369e488892508aa114c5a58929115a0d341a78d9506f221dc72388db100a111421287ff195a396c5d889ff123205ec0d58915173e173442c85111aee15042338bd912e62cc259bc1fd115a20e44c9891101de2b924c9c99308a2027c229841b1af60cd435582e9021213024c9c45108a626dc4c94297924a1b846ca89251c8224a443b831f1cba247432385c108a2114c73081fd0b3216742ac868b180e2cdc6dd8da7052d36ee43b831f1b76249259bc877063e397448e89251c8224a46fe89110a220f6448a88ff0e5e13ac59b4dfd88a2114c0808da71bf9398643b8e5f863e374272ec87708a2115410e83150d5216d272dc87708a2115472d4b7d89ce2df272dc5650bc216aa677ccef0971386e43b8451089e17b470d4e59868223da6a5c8770bc237ac228844f078e352c5404e57863e0c4a43bce4710ed39567238877043a37aa729c45308aa1b9c1ae871c977f114c22a86b10d6e2efc4944e5186822d92727c6e1181d2b7e228845308aa2b7a726c6e11249392e62f8924948f291c48c4e479c8e224a6e5c3151b960c4a724c32103560e62723cd95124a175c37086f5181e184461e89189c8b114422a81d3039a16d2721cdff05e5390622984550db61b2438e4e3f8cd61cdc62f4e3d8e421bca3e3c0db0f8d157e3468c06838b157c0e24e3b839a088a71cc0e5095d38de22884530986269c5cf4e3581f60c62719c6db0e3e1bc24c3c33d130d38c605889c29b2b24946ca8e2f8dc21bd25aacb55175138b6228845309b238725e7cbcf0b690b2e14f82ca9c5707bc013827c894b12942cd4e2988a2114c3658e2789ba269a712c3210d9e388e0808a2296ab114422984c316aa2e7a59bc1b7166d38860f082349c3f2604456415181b205443e382e703aa1a8419c4e1d8d9e269a70dc3c70801384e37c83769b2b108c2128bdd12492efe5c488ac976f1a3c17742df85be039c1804bab82a604ec07087c696eb1adc5924adf8d962b7a5b4c72f0362154a5a5c35d160b1c8c38c4acd8dea291e31a8892947f224c46286e105ce097c160833902a22c024e0c1eb03d218f2479c3471a65237e0ba8dc1014516e65ba8880860707844a042fb86061a2417d432d853e0e0205cc6cd043e33dc091831480d702e4035428d8d261a1c17e427b960a1c0a138c011001628fc12f82711c3e0b9c70c827b0ada0cdc2dc8a4703aa075c14689450ba60cb214bc48b0d590a3600888df051a09c405e815302e2028c06082b905ce097c13d8a4711e60a7c1a083371c32004c4688acd0d9a280439a80dd06520a5c4e0893d09b2155a566ce1904be09ec173856d148e1ce40ea4a4791be09ec19b82710b723864008800b147e097c70f81fd038e09cc14f80bd02a605c415c89451a2e253a46fc27b066e09c42dc8e190022002c51f825f1c3e237c10f8945146b2b5445c48df84be00440058a3f16ca1a6413d833704e216e42b68e1905ce387c0ea81d7128a174c19688f301ba25f41948315117109c6008800b147e01f41388baa866f085c57f432d96d60cda165c341070109ee008800b147e09ec5d5807d04be0cc409c832d059616e670c8882865b004458082c314690b2e12f827b06622d943508011001628fc5d587a500fa386411480dd029a0cb4165433784f209cc30881d70af10b2e5b2869904be0b9c4a282cb12950cb612f833102720044564832d066d0b2e0f08229065225f445c831517ee071c165432d84be0cc409c8011001628fc5d5807d16ca1a6435182e715920e7c13c827311be291c21f81c7093a0c7426c816e84f7386413885b9159a054c196817104f61c2470e869b0e6a0d5c709873983ae125a13dc2711c322da4008800b147e097c70f827b04f209cc46f861103ae2efa24bc97d117109ee5b485b90022002c51f825f04e2387c70c82e7017a0a344798153065a05c470e80a30182) (ReplayFast.packedGroup 6 0x2a6c25e4bab95a22eac3598bb308aa113e181844e97672b445d584db0916281c0728455176a2ecc2298936976b114c4654bb389aa066408b4bab8db61a1c35986b5125e2eac49681e10ba635ba5d5c5730bbe159420d8a5295a31ac456888849753177450e4ad18d622ea44a986b10d6a24d426c848b1556262441286af19c621643708c990d5a113c2b28ad097531ac4469893f17522eac35886b509b624d25d4c6b111a624fc5d48bab9afa24325d4c6b10d6a24d42458959174f114c4a34b9f807e010c25e4b7d86ea1c5c38a852d0cba028a537ca6f13ed2da60af811a96ab0a0c68e4b4f83fa2d2e1a083128447071c1114b3b83c228144a24b25875e1272582cb2b10d12bd6174881095db34a425b4adf8a862b36278851a959318442c348df85520e1a22ac48b08a9025e04b88de93c3025c4f04a85812e3862539c0971c2d23be04b88ee84e3025c1384a57812e2a1218dc097063528be04b8a2e8207025c0814a47812e370a51fc09715d9289e04b8d4682f3025c0bc4a21812e321a50ec0971985282e04b8a0a857b025c15e4a0f812e2ffa006c0970019005604b801493df025c5a749e7812e2b224d9c097176926b604b8bd6802f025c00b4997812e2eca1afc09706bd02f604b80bc86eb025c1ba4977812e25da4c9c097144d235e04b88d69253025c51042b9812e0ae2492c09713cd247604b8a729233025c4cb4915812e2872488c09714ad23fe04b89ee8147025c05141a3812e068a46dc5650c56294a1e2c063078a3672462c625146d22b631b81f507a21632449cd8310c921de0f7802304a12166017849c907302ec0608254900b2b9c2bb47c7852a1992376c0cf05ce214a2e7c4f70d59115626d895888a71a2458b445181ca288a227c68905e111162e785788867062c08e4425805e3262211cc45113e18ac4a7441b925a18d444a43cf8a7e10cc2a042978c5e1bd20e0c6e1188a1bd20a8c2e10631027e01f8dbe812f2efc04f81511c9a249404b86f482a336542e085cd123a352c48c40978c22054448a809f07d20f3c4928097118a365453381c10ce619dc145845d148e18444628e4d06823654492866b100a111422984550de61cdc720871d115a1b141a2891d0eb629ac2ad878f03ca0ef42bb41c1918a39341a089251b2a19ac1bd86f30e6e390470f4151813e0f3c04b88c51b2a24947238805088a113c22984e51c36153448c87210b9a24a41a38349115a1f1c48e8a6b0c8e07746c88673041e0ab43b98bf8813f3934492809f159a246204fce4d124a2b9c2b9809f038221640a88892838323fc492841b0382283c651409f8ae623fc1e78341124a36543358423013e10942278453083618f40a8885903820a5c2a68ca30dda1aac2478b44852f025c462833d1b2a23fc2ea83cf0682249446d8805088a114c22a8915174e0a5a0e0c097118a0cf46ca85d5079e0d0449288db100a111422984550986070448a82978dc2064c5338abd08c2259c4538cf3054a19c428081630dfa270c49486410e3a1b1448e41c189860cf46ca88db088a136427389111072062c4d982ef05e6045c6c682ad054a070464b41519b2a23fc2ea83cf0682025c462892508a61154228829702a224a43908718852f24941e78341012e365433586e10de61cdc14b80dd09d917fe1ec8dde88a3365447f85d5079e025c46288db100a111406e883909ae114448a819914ce11846798d8d0cee058c1bd82a51a391146492844f08a61534390892902a30d1c0a888ac879f249404b88c50bfe216462f83cf115a0b5c17f80e508a2244407780dd107111466ca866b08a2114c25c848b09b213043638736879f36544928097118a224c2ff8859083635ec60789190b9a1bd43088c5f0cd62014227845308aa2e24494873702a20fa4272854f02f60e1467282ad0f8e24745bd864719fa156c36a86d70d0a19c42bb8431079d1f1e43b85e71ca90546716891108aa114c5c48929124a106c6bd8c0f12321bd43088c5f10ee365422888ff158a247410e86cd066e16d42ac86a70af2328c0eb854b1756009c13781508bff0cf41c1817b0316064c41c8b7d12290ffe1568c6c852f114c22a8b3a84871e641ed410d855a0e12084c6430bfd034e055867481430ab41c34097924a114c22a8097169624a204bc0a101a624446ca834108a2114c20d8d7b06ae22b44738b2501ca07f456f84b9123a1704323810906ae22b4492841b1af625f40eb8097071a1bca04bc877012e0934127802307fe04c40364109924a365414f838f135a19ca069c9251c52127c6ca80a10682249443b8915173e28e42888a6d0da61a2c34686d50dae24741ab84ab115a03c459281fd1bd616dc2f085e7123223fc5738805088a15e42bb81dd1b5d0286492887701a61a740848929014220e4121872f17520a5c488810d115a1b4407782d7060207f46f585e10bce347a086c109125221dc18f86cd021a247214bc0a101a61b3c6ca810912521b2c48e85c1124a090c39789150d321bd43088a5108c20a5c47f47858f0a0cfa14bc451013e114c26d8cee84871a646fe410d9b2a191c2e0891516aa1444647868b0d1a166425581fd01ca0c4a084c92508a6115458240a181a621dc34c869f06f2249421180a1013e10941998335147e21dc211809f176206ac06b814481a71144050842508a6)) (q (ReplayFast.packedGroup 6 0x341a083c0dd10cd01ae357806b03f6041c35986b70d0e1ca42198b95116a148c1b1831f0e2e1c6455286a50dc6350c2d244338d6e1abc03581070d0e07ec08784710e52148c21988b90e521b6c52144718e521abc2388b268d0f041c03586af13121c3c55545a5988e291c3318919059a2e42238c21d06c60c7c2198313062a149c6d54433843a0d8c18f8b590e2d0c162da88090b590b462ea83f08347179432c85ae820f2c1c08381a30d662c3a0d1c10715562e540fd86e70d6610cc4a54107820e068c35b88b88347041c4c48a2b03f5041e0fd806b0d62043c357847112a61b9c6ce8893113e13642458b9f0a4613644d3848b05a208745cb8105020e169438e837306ea0c140d182c31b8e153c1d880bb1481169633085a50146068c161854f10ee02ec1d881e904a111c60fd806b0d62043c23886e70e421a1c6ce4471904a234c19e8867114228ec19b8911035e0b0c03b8153027a04ec3ed81ef13362a5c2388a3694df1c8c36d8a6e9a87003c00387e0932326441264c778c7209a25eac911027a07bc1618ac100192a160728bd483f72a1435981fb0d6e22d46ca894b00d60c7c1b1872315d6226a5cac6b30d6a24ba542c1fb0d6e2a14458806b0d5e1c3a542c6b703f636545428a0511712a160358d9503f62a1410e8363063e0c4c072803f020e278426a8b7d9a860e62542c1fb00d61abc593870f843a397a32fc6e317290b4610e848b09b632341f085e70b662e7c25b85b10cbe14a438786a90ada30941e2800c83f71adc35a86b31b2a01ac3578a85119a231c45188d10916087436d870b05a2233c2f286591a9e37b463b81fa85a32a140358d9511a2232435786b3119a1adc45186b5118e1b6c10e82d1118211842ea86f50c2219c431f88890c7218945e9852917111c2e2f0856514fe37ac35642d18db6122c26d83e10b6612dc38586f283f71c7c5be871305a214a4340867d1c1e02ec317800d03f609426e1c4b51711367635a86b31b392a165428b069acb37bc4a185d112112a166e1848b0d6e1acc6ca86b10d5e0cf46dd8a851aca24f451688970db60db417086f5066a2d4431c813d190d2a164a5886111361b6c542836d1766303c5a885709acb36546e186b7067a36ec03586af1ac936ee24588b9109a221c36d86f50c7218946dd8bee9acb066426a821d1ac937ee1b682e1063935961b682e11ac937be2ea85cd120937ae10e8bbf197d370e35a86b31b2a01ac0878d9d8d5e2c9c4978933043a1b6c1b682e11b3a0cd26dfc219014536f668385889b7714a46fa4d9d82de0c726cac06b0d5e2624555821d1cbe365254fc48b153d365635889530dc21bcc35887371bde1bd26c9c4930d59361e3758d06977f0b946c34ba98d5e2efa035cba900d61ac44428883140b1c8c502445388a624b26b7c6b1174d290e1ae8a429a971b844eb88a0884b122c26c86ad084a338a643c015001a005c4084ba997521b9c6434d4783ae08d2694c5db0ba624124b8c971116d341e1e983cd198710b400a8017075d321e5d48c871a0e330a68fc015002e00343f04c8797521adc35a86b30d5e341c45c894b190e24ca683cbcd00d52f5e31989be979b1c8c3794ba997521b845e1c6b112a52ea63588ba70d621abc4c48aab0d6a24d42458ba8967721643ed4ae98ad21ab2568c3cd0c6e16324edc3c9075d10ce390868680d701ac2198ad11456220a035c43315a201ac4ed4a3385c228ca4edc6b5118e148c35988cd0d5e122c26c89a713b60f840728a9d11811a1e1b68a4280d71a1c35b86b50d6610cc568810f0d5e2ba40358a05198501ae574806b1676148c50288b91296253c24584d90aca177432c89db0e320c342d64b3b87c624bc578893080d72ba403584df1a0d01ae49884e500d52ba63908725129d1a1e154843315a21a1c59d8a2b128a2ba44854b3b8d6228ac35b86b50d661abc4a58933091615945eb46878bae0aa435a843315a21abc68f8cc30db61c84343852314861c4c1a0863f179a19d40bd84571bf51a1e39086db0d0e24b43778b3b1785347e5158a1280d70f1c23985e908161004035845507cd346606580e280d72a0458f802500d52eae0fe8d18886710cc4418bab0866330a677c689131a2512661c45312892eae35b86b50d6610cc56886af175624e44588c8712552eae35b86b50d662b443578bab119a231c4518c878aca2efe2458bb38dce2efa5d5c6b312961ac45d586b70d6a1abc2b28bb318db122c5eb4bff802e1f2a5ebc8b914762efa5d5c6b514271154499443395a2043c36d8a13086621b443d88730d661ad435b8b9b10fe21e4435848b175622045e0c36d1ab92eae0cc8cf30a122c1c19e88490dea21a431c86251bea30225d4c565177d10ce509843317561acc4668ba912712eae2198a1315a21b6c35989a5119a24e45e08bab129110ce5098ad108662f5c49b88c9120607846a98e1517be24ea5ebcad1142610cc5da8ba99afa114c4824433821e2e6c35b86b50db61abc2b28ba91192240c458892b00aa122c35682e305ca204421980e110b92ea62b286b70d6a1b6c3578ba9118e228c2458bbf85c21ab25d4c6db177e1c7c5d44bbf977e2f046be890897830aa437a8c0f0c222c244474bbf8bb6175c4844bb39afa24025d5c71f1899284e3578bab10da21ec35a8a1309aa066443c848b09b6) (ReplayFast.packedGroup 6 0xb840a8831502560d041c0829f1a2a0932063c6cd098619e446188bd0fee234c43688c9172a031c4278b0f11a2390c26e84e9118e230428885db0d0e1ecc0c08d77079e15043d182e10dc21b546478a3902be12ac257848307d61ab452f856511951ece5878e43176e38243a4468783222b2a063cb950cf22324469886d09861fdc46186cd05ea043c0a384dd09d20f8c46388c10a222bbc29f83cf0a82118c58384ab018e057c3438a38818f031c3b287690f661d7c70486d70a0d2c1e34a82ee8d0f1b4c34388d095df176c28887f711862bbc58381551a921daa583cb9f03392bbe056805308c62bbc11c83f90c7e075c0f083b7199a232c2118b06973f2edc7044b958cf203744498b5b8dc214b444447c18f821f5c28384170ca12bbe0568053047208dc0f081fd119615942da46798cf22bba59ecb27070e0e0c595c2a717f12c9e0bf818f0e912c3e16d82ee960f15942c54aef927a225c550c6e10a5919e6274867893130d2c65c40c781ea031c177470f88922f9a33dc3a91b5a238233cc0dd0cf2224c44188650326237c708894f03ae07844a28423157519e606e86cd0dc21a2426e83e30de61bd439b86110cf619e431786270b5615643878b0510fa21cc2e885788e1f212c0c98e1111be075c0f08b05113a311455d4689867a14b442546878de61bd439b86110cd618bc3138c451a522cac6b5452d98be1bd4317873688e30d04668444f891a37d2110c6cd04420da418e412f8dba335a039c56d0d0d00960128031080901ae03986b3025e24e455586af00d621045ca86b70e1e22d2097c073172a1acc35b88b500d62104357847100e62e5435986b7116a01ac420810115561abc09783231465110e0ee873e825f01cc359887f089e01cc35988cd00e61acc09789490d6e22d40358841172a1abc26e848b1ad2037c5cf83e5078e17a444d89cf0c561612097c0730d6621fc1548b950d6e22d4035884102022aac35886af175e2184373836d05c237ec5ad889b04e2244404a822480e71adc0398443117101ce039812f0a5a04044c487348a5b110c035884480e7110c039888288e30c84711412f825e0db403586b508e220ea221c6b708861abc0978b2700d620b4039886b0fea1b6c34488a30e4629ec1928bbb0a5a0d9c4f083a28a5b2a2429687168d13110c03586b7105a1a2406e8961109926261b6812e901335a4388c0df0761110e22188090e2204ba404c443025e0db4238c6b500e621e410e8323025e1abc39a8b53154a03ec07f87e91012371c44a4443825e01cc0358829088620bc3918363063e2bac4154443825e0db403586b1025e01cc4148b070db60cf4413882b05c20cdc5a88d4316b60cd45ea883280e7110c35b88b908e21ad40398443064224cc3578e2288e301ac221884488a703844194443825e28140394425801a005c587407388a601cc221845300e61adc03584710aca1094229444389ba01ac221447189ba20b2229c12f0d6a11c422947118db6122c6b480df01ae0ec45df8aee80e71c445da871100e6262467780dd112526265838aa10e2204bc35b833d1b7601cc19e812f131203745e0886293131abc0978073067a040415480dd10be262468b4aa18e2201cc35a892d03c21ad434482ed067a037442d49d7817619fa4c4c1fd1bf51c46039812f0d6e1ad43578989118e1c4445149899312159409786b70d5e275c5834a4d85522eba388c48b01be15940808d6909762efc356871119ee34324ebc48b0dce0cf435682e11b75262635a812f08e31b9c4998c0f112901ce0358073088720fc03586b7105a08a4194882f025e1abc422836d05c2357418a8bab10850f4639089d680e701ac35a883b025e20bc114832900e6159435b86b10d5e28ac636407380d61adc41686b5107604bc357883d00e6210c32c8af11b8628ca039c06b0d6e20b435a883b025e1ac435782a90bae2ebc41386e706da0b845198b5b062a2d7c08281fd0442087c11980a31066075c039882b16a20cd409e800d0c6e0f4455080c1088510965d4812e863307bc450412f8d6201ac42386b5126a1374358806b108e109435886b5126a122c42c812f06311096238842486331ac435a8935131204043578d6901ae2efc526831888e31ac403588470d6a24d44c481010d5e0c8451144258d621ad449a806b108e2624357842512a211c459e888488e30404191821d0bca11c46a74b3d8d622e9c3588425167a25425e1c323043a11c46a54b3d8d621ad449a89890d5e2f0c3138b3d157607b44504b3d8aca20943138b3d0dc22aec01887db1932364a212c6b10d6a24d4035884709ba1ac403588470d6a24d44c481010d5e10946b78885064608746c48d4f956e0c6417187da9a9732fc5df83188e6b0c8c10e8312884b1ac42b2842512a61ac46a544258d6219ac35a8935104a26243578737084a1cd258fc477163d14b629680a29a871b9c6574d3787a607d42c54d0d81ae0ec2623c4c10dbe14c25ddc1b3034a028a5acc5e51a6d28560f88a14961f00544194a4386860a941c04a41801a005400b87dc9437098c5dd496f912e18946434919857a25ba404c21d06460dd405186a90cc20c12387c10109c2148c4d84687843e16c21bacda906ea24a22d2c215143511c6191821d1a1910ce02f8d89017a00b41264425884a338c36e81fb8dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x2e1a112c0dd01be035c0918ba9176e031c59984c70a220894583cb0716212ede370885b0efa1fa40c988951ca20e0a5d4c6e105c21b3c080848b02a236a461281d1137510061e385e908012e1e4248a59867a2962091c0c7170e048c06f80d70ff62344508c6e11752231c4448b65068229b437a862f119d1e1e28884aa86a3131c2888b0f1c861e1c5db8e091472323c1a8864d030235dc5084c7d985e1bd2636c43915f92ea637082e10d9e122c35684bb03a62ea25c3c2e1170e21d443787eb0246037406f80d710921f640c9833d14b221e4367848b18da26ec4414c6d83a2318418e4a5983261444263838713120e0c2a083cf12ca29625dfc0b10a812e1e063812301ba089418cc89318fa262449582ef05e621443f3885705b20b6c0ef873f1a421d6a112c58f01ba1b841128b3305de1a3c18c8b8710b6037c06b8a391ca21f7a599c6e101ba1df419e85110632037c06b87df16ca2ace1a08c6c844b1b8417086cf15660bcc599819307060d041124b8783260e0c17985c905de1a3c34982db181a2af4153822b0b3600ec1d48dff17f12cce37088eb181e212a559c33d1096037c06b848b0fbe12ec12f8ba894230f3c3d1492b83260e0c1c382a7124623d440f8e11170e2fe23d9c3830326219218cc895109619e43f78891111614440c9833d06961ecc153838686170a9c3a442258dc2073617081cc82571aac5df8ab2824b156c2dd859a818f0494469893f018e089426e8935129a13a4486892b09862534274890d07b2142c2e388250646039407d80ff025612bc2568cd90a261a442cd81fd14220c641854a11929a24341ec85c7104a249c47c8823049a094c14f82bd12a217c423089c51bbe19042b98d0108722ccc6a0492b87b2171c19180dd10ce064c19e838306820c4c0fe8a110b350c2e3ed88a103d2093415a82c30145009607f806906460af412a8257061a0c2c012847712511df619e885a824b1df446480c7044a04944954cd799ae2042495c93909ba13a44954cd79366225a495c1311256130c19189030b8e0f6406e80df01ae2d3c42e881119ae0cf4708821519b60e0266bc3410dfa34241894c758e7e1dc4107477d8efa31d428884dd118d31d63be80c7119a130c63a80e50202231c2748d2f118131d63be80c7119a089419184c309ba231c27488c10b8e0f645a7c4a90d1a1a443818b4f0b351df606384c30efa13a463a80e50202335c288893299af252c4998cd7095d31d63be8225018e130c26e8c7501ba252c44983ab19720bbc34a84a919af0f64485477d824a1df25abc8e110160bcc0eb824d03fa08542cc87e90ac62d5a668ccd1102e246c483886103260cf41c3898907061a1c679834912e933461d58cb9175e12ac257868d090a11245e087030dfe36840c9833d069619341c38541079e38c265cc90110b6064c19e868713120e0c1a48bec8efb13a43be4a59869202c466f8a5913851df611280c70efa31d606e851106461374497890110b6171c0c9833d07060d0437e831303fa1664508c69305dd1df61128323018e130c63a88171236241c17080dd10c2064c19e8687070e33cc4c4838312920d041a482f3062e023c0eb869b0efa28446a8894098eb089406e84dd09860c8c37080d701be31b41a089eb06261f2c3f481fd07b2171c69e4c6d94ba1a141778647067a2fd637a88630c5e212a5f6c3cf1846202c42d8cdf0e9a35dc37f864d0f510ac61c1833d0562216a5f3c9b311292eae5a98dbf06250ac6288885110ae29b43818685070a0f3c36a86d70c9e367c1584ba98e0e0ce215cc62b057209f2595c2e102a22fb418b49a585c20ccc18a82911bc9089611288d1044a24f411280c701ba224c4a98883098613a44d284dd07562cac5d5844d1752246a5d5c511175e262428888651756242a5eaccff17f12ea66bf88fc8ed334fc11c43ab87520eac47085110951089606384c305ea043c11288c30fee234c43688c9119a172406e884f09ba231c28884e911820f646bf8687095e12a4327868d090e28e40af875f0ed203d259ec6f50de6189c39b4225844a24fc344c91311ca203c43d80dd10ba19ee19e8b0f1c8631f459e4225818e130c33d882311f2249c442894d01ba219c0c9833d161e390c1c38383054e0a8426e84e90e9224d4486851302be34ba0e6c1cd044919ee26e80c70986037433d887f10ea21bc3f5884910f2064c19e851109d2269443986871afe26241c18965079e193463a467b81ba137406382f509d22cac2618511175e19ec1a5810f0d12064c19e8b0f157a308c1538bf90f661d9c1d480f5095d1a26261851110c2215437083d90d122c1c254467b8a2219ec51c8dad0d0a1b5436b8449174e2ea40c98bc190c22ed61ec88549657202c48788e110b6064c19e8b0f157a0e0c7218b2a975f00dc01d84ae97571a1c3d94ba988920e141e78ba905420f643d04ba9870a0f3c2a082a717e92e9e15485d719d1073618e81cd066519e633c8b9f867a212a112c31d06660a4411246798706064c42540c78986031c191867911a6232426e8b95918e144410e86cd159519e606380dd15de19e257fc19307060d046e74aef86460874366833d10960b840a88aff1b52025c07d8dc70fbd2b2e565868d16220542565c511043a1b3451c86ff068218fc18a86a9060919e6366821d0646) (ReplayFast.packedGroup 6 0x374543caa1109502e632380b894b3344466f870094231a1438186d71a2127ee0b88144930b0ba44c249f98c8e1a124f5c2070b9216744cf83d719b9276e1038b8c93230a04142895f993a0bf249fc237124b30d402c480981ca1b2c17d82ff03fa1a3c52e87010a1218fc5e747b38d3e36e23bec03700720bea39ac6e10a5a221a388cda707b916a621d857e8abf18d46f84311815a2efa158c7730421089634b86fb0b31041e2ca8684804b0094083832311a624fc06e886703260cf411286cd043a0e1c14f838306821cd4552831501f61f6c16a805f1321089601288d3020e0374433833d127e064c191822500d20e1c14f80d701be0bcc3ed81d713f104ae19186cf025508964a6833d032624341f284d11ad224d41ec838306820c8c06b80df05de1f6c34a8af313d5041e012888511a6041c49f8193067a237c4a881219142254c3178a3b0de902f613888a0817316643458c06804b009405e80b8818f157c25540bd81ae037c66b4025804a234401280b9018e02f406e8121098e24ca090c9330a22224c583832301be035c44982ef0f660b541a08b53062e27ac34e8b24817b02e419180c70d9e040411289fb01ae1c42012c0b90646031c01287f9017a0ac446384c7172902f63fc80b90646031c46680bd07ce231c28884c71562230406f831100d21fe4191813501ae1fec4f5834102d629b409088ce8623039407d80ff095604843468c07119d049606b80df0ff502f64668323018e1b3c11283e506461b3c08080c702a207f411283d7017a0494465402581ba0c440124433843a1b342f08d8114190c4606380b906461b3458882b10866131c1884433843a1b34191877d15fe216a188c511018e02e419186cd16220ac410e8aca8563087436683230202089455b873513f610cc1d8424387ae2a8a090c0690621009612180dd004a1b3c34c80b9018e0484263851107ce0eac5d782b1123621840c9833d0a820f3c4c48387070602c41a483190eb2337c1798779191e190c6a842b18a22131c5d783230b76284422483d914b2215403482b101ca00fc07d80ff09561a346038863062317bc15e806116650ac619180d701be1f7c55989ea8243090c06e80250d9e1a7405c8323018e1df4497885b03260e0c1c38341053e048403482b10622095412685ef03ae1cdc53586111be10ac606f82b08243216c0c985bb07060d041c3855b11c20c8c4af8cb90dfa16640fe83130242156c2cc81fd053e09340eb8d6c879701a41e5424381ba009436783e70172031c1218069150e0f2e1e385ed080d090e367895f0d9e08a417a810f0486205c48d892f120e2184288868703260cf46688b0f13122f541c142438d9e0eac19183cb0a222ebc12188551782171c50843cb8d9e1a7c34d83230efa24b442d80df03262af41c1829f06822d4c1e58065056203ec07f83110fd2028c0f58d8a8797037c3678323056203ec18887e903d60932158c32313d6035c3f442438326308c52c4025818e02e419183cb165603744048b1107ce01a41918025125e218428884c703260cf417083830a820d0422b8aa5062e100c07d89da804b0fa4191855b0b760094263877d121e202c42d819307060b841a08315125207f4052859b04862fe2012c5bb0ab601a41918229075624942888a11175e112452c82e10b520ac406b886301fe17bc15e8025166728944f8492587560c8c3be885b1312064c55e83831abe0b841a08315125207f405285990dfa2fb2158c135124a0c5c0bd80a506820ac2404c80901712cae05c83231622031c1f2822501ba2caa1e5c0b906462c4406380dd166620241f383cb150f250448b881311d2217c52c892c879701a419185ed0b4a102420383cb13e2326407d8135017e2492404c323025704044fd80d7101102f61918069020204d4588812b017a1eac06b8ba882570c8c0348101026a0c5c18986ab0256086425d8a870f552cce05c83231622031c1f2822516572cac191822905c214444af8cd101ca0c5c1a08dad130e2f02595c3230efa2404497890f1016238442d895f0b8e2af40c98b0f053e0e0c65c82e106821bf44948317014a019407d8b5717f12c4601f804102a12ac62e383d9142128fe6da87ca942338e45a7492b890612a22d4c6471b222ac45364225820228fa05cc225017221b446885a911961a260f085d30cf31b845738b6c8b531b8459e447182be12aa091cd3f046d02e6238812310fe037406f80d710921f640c9833d05c6318405c447188e21a2406e886488e324ac09180c701ba28442d48511098e2ebc1d584710326308c33d44718d9a035c06f80dd05c2215c3ef80b90ada0d041b589bb0cf212340a284708b5316a442d4a11902e23b448d867b10c124ae09180c7093e1b3c08080dd01be035c4de848b02560ec44dd856d0b522182344c33d125516a60c9833d07060d0434485a9121e202c470867a8b531b341708101063a26f424585a913751a2640b88ed123619ea238c6e1098e0cd41a08ba718f90d466ad857a8247048c112c6891191048e112886d0246231c26385110fee22f446180c705ea037406f80d7109e1fec1a888930dc2284444480e508e22d92091c22502460404367858f1656004c0058ba911a10c661e789651385089606e82250632220a112c0d701be03740918ba9176e089443a886f0fd6)) (q (ReplayFast.packedGroup 6 0x33bc4444e9189ca14d4246895918be27346168721128e1734412849d076e35b40f08885114238bc30885770d26156c177894d067a0cdc6e78866972b10b400b800d002a0ebc1d9849c845b08b45ca40c78d76031a747c649040a1672746c0531d170aac11b4d2d80a234b2677c62519dd3a260eb89d904ad3a1e636857a9a53172c6944cff99fe2222742c0cd0669361e3748d868f5f1e443d74e838dce0ccc711871488ef11dc3404e818dd21ab273fc48b0fad114e2298271105539f61db8a789cf71444257452d8a5a21126a8c2e11aa139e66e588f69c6f1b2471b4e778e5a28ba6f7c6411bdd0d66513825d06b133fe1388cfe9ceb224c1794e73891a2562738c6271c5d39be31b86230029378e06680cf1bc539b63088e2e9cd70a1c1a94e6989b2338a733c4ab095203cc3874e658c8e1714103899e9cc71bfc342828319bd33fe07080d90ff52b362f58cfe957333cc5668ab89617051c0cc84d50d62224444586e10dea1874277848d027a37d4284853f079e141c3df87470daa3244381888706822c2a730c6c50b6216d432c85f49cbf1b6c37a4e5d8fc216ec3ee4e5b82d2042a72ac4dd19c5394e0b08d949ca31ad41ec85c70b3539360f0823896d3055c5b448098916136c4044e4b886e15da629c34518a5044e1c181131b29391e4858a81129539164c088868c5318a43414e4399e6242a65cc62319713906352871c9a2b0ba468a4b6f85ca2dba71dc0e50a1212ba6fdcd071bf5068e10e81a29c7307ac1274ddf87520e9c46a8ddf11d935560f28d5486e71b2410c837306392f76477858a857b0af4162800f000e00443e9461d985e2f7430e889c93bb1c7c4ee4bdb930222c2316cbdb0c5a18744a14e3786da0c52718c5c10b3138b619483169c5331f470f4e238c160a543314e1f885a00546cf4c3982ae30e24e3c4f9138d096e31f8b88838b096c0e24e1b8e56317a109c21303a9380e3748e029bc71ba46f14e198c2231142e98c3c9c2f1cac5f24e15801e001c4194e11867a357c5d4435183c20d424dac2fd05fe08341058ad6899313244da4cd38a22334a661c859093a0f04661446b879e11ac2a04e07891e0062701c607067137f62778d0699f3156c67c4dfb8c5216126fbc6eb0d5937be2b085968b87170c2e288729bd707f45c74de581b203844084dd981b200626e7c49d10b203641d74dc790b2038a6e1c2a518ad186e2b3861a9b7f17b45eacbd513f936ee32385c30b2d00c601883ae9b731a8c37486eb1a0e12723a1c04d0e8536b606f80189aaf0bb41db8d569b570b845a88e050849114e06c845294e729cc37a4da9807600e42cd4da78d9a087418e4da1874e0eb447485cd0af5183630681d30ae1327635e8c9d159d367e00680171849257e0aa876b0d1e0bfa0aec64b0406257a0adc15d02b6297417f4d9d8d2615da5dbca97004e2eda50ac5e114292bbe577886097830cf45e049eb8d8227aa5e1c6cd1785025e17080968b7f1b042df43758d920dd250ec72d14390c2e19e830a8633308c18c4a59970e296213dc06b04f5117e226845e96231afc588479f888e1e7a05cc6b901712ede2108bb6977f1ae45df4c7f875a31fa385c6cd0e152f0e2f08bc2812f36a404b49db8d7e376215cc007057116fe2df89da86eb0c8c1ba43c58bce0f12572c06b15c91c3e01d870e94ab0b8452a45bd8d7e16f25d9c6c917652c562f08b1491b7177446d47a58ad21e926cac06b11cd088617082209b271b246fd4a338d9228ca039c6cd00e5108e2b984228ddb0b843764d8b8c5e37da6c4c2911c7528562b28a149aff2b2c67488989ae700d401c87eb055235be2eb82369ad719cc33a843508d1357e156818f070d356e0c58cec96330b7417f41958bc22c62086c19502193546366831497830e041c182ad054a2f026a7c773041d352e3198bd097ff00540068bfe9a931b7436f8bc89a8318e437b4c578306315a69ec3a7075a15da694c055046d2d262f782bd169208641274b498bde0af45a480a29a43116c5a049d18bde274268dc3a9075a165a68ac0cd06752d1621586e916892afe3668abe9a1b00dc70142b983ea0ae267fc62b0d0533de02a85db04710fce1f983f90b8e0f7a5e5cbcb0c7220aa67ac2870b3133be31c8bd299d718fc33f4ce98c661bd23d8c7550f61337631a8cf499b734fc08d4489967e122434b4cd983fa335e022825099a3189413182749973159c2c34c7d8c721bd2630c0a9003a3472296c6e10a5a20aa5f6c6d70a1a1c0a2d4c4370b512f5606f89ce8e87014c3a1430b870e343c1854bcf954222825e0c17f17512efe3238cea8e6b07a410b8250804b009439a88a3177e2caa52fc5d114bd2efe39a8b5a8ec31d2c3b04bb78c4a098c54b8275058601fa39ac0250e6a2cac45c4aa39942338a39acaa313021cd2551c33d15452ea63a48ba79a360bca561c5bb15852e560df8210970f1134225868496af07bc1284b4f83de07a44294b3d83e2375a599c2b51c0d2cae06e8b2591262602588c4c50b960f6469e4b078a2213146b9427b84f6239a57fc56f0fad2bce37086ab091a123c4fd82630dea18e45e449fb866627ec19c4acb97a2300c44c4abd8c4a10b255bc0d701be1f7a559c56d0faf0b9c4dd445f97b219443d087d708be1d3239ac0250e69202650383e110111e7e21a879e9547) (ReplayFast.packedGroup 6 0x25f400e81bf177122d62db83b707aa15dc2f3855b0165201618386b7100a00944108841860e010401e8011000e003c4be81d70fa6393c40a8ad513a61fb2402c30705ae0044003800f05de03743ef833d0ff21fd650288208fcb2084261830700860044003803f001e21043fa88010996135c40687e5137a037434c87df13020cf4379872f0ff11fd642084c3116a205440287f50ba61fb245ac4c3008600f41e38959080612342368c030859201642084c30022001c0078805174a0c1c0088007001e03743ef898115aa0cf43f687d313fe1fe2402c043007e122c4de8e69140e1a641db88050165210626180430022001c01f800f1022131c268880d1002122c4de8a070d3202cc6718455076e205472e88058ab620123fac5b7008600f420383c713a220542e6881c8d5f18d43e943078fea0c1c01f80410022003c00382e1063a0d5c3fd83410d5e38544208d5b0fbd21fe31787f090832084170803f00820c741ab8d9310fe20843708011001e001c17086f518be1f4c54b848d027a37d419c854704de382a357c03f0082364c4128011001e001c170831d06ae1fec0a887fd100e00cc19188b4860f1fd401f80411b261b34420834106ae0c1c41088250022003c00380b30d5e1a6434e88cd0fbe21fc70d86f5103a191c34285090fa637d463e8abc919b004400780070ff62334012894092932b9c53548cd802223344a0cd5b1c29233601e803f09ce04d40bd8cec908321043fa88cd12732084483c72f18bd2336367880d119a1a6401f80411b2620941708011001e001c3fd84cf0ffa201c01989070fbe246e19e8c60920f2084476c09b00221bd41998e0516c631dc21648cd96a600fc0208d93104a1ff440380330022001c00787e506420c8c3fd88b58fda19ec44dc0dd0fbd21063fa8b530d5e00fc0208d9310821f94190802490831fd40088007001e204401f80411b262d4c420882110ff2a843f848418fea1b340598379063e1fb42e48841103a208434c88618e5a1bca420c7f50d9e203401f80411b26209428884c70d9a02cc35787fd100e00cc06380b914da210407682870daa1b5c3c48bd9032e1502420c043008200fc60387030dfe20641a0863f0d9a16d4354831c8fc31b2c36380b313f2209202ec05d16ad02ce4a580b312721f8475188cc902f0c94652839d059a23fa3f0c94b113621040598939123623b440b84e701ae3a547178c5f10c2189431c8721067a347c4a6848d130219ec42c88b510fe26cc3f048419d32252c74988cd1a8202cc49c872b12921c844a68841123623b440b833d0316241c1c18ce51c222502749c94b113602cc74e4e1186963842175c06902020bac4f28bba8f0f131c3c34de38dc2265c5258bba98770ca41938c0586ae0b841994b0d88ce0aac33b4a979c52296e31286f488871d2422189c2830311845388b070a22140c2a0868703023444731867482532eec09489e4879713a41e5495580d20c9412b492f81523442221cd5518090d664be8443187d0c0e1a08bb085d7138c5864259829a0d62084c3a3073a0b1c47f40b38166226a064c2e706ae3a5c54540b38192378c3f0825f1d2a038c755881912961b847278c5f16ca3a4c1a0838d071e23fc1ab88b512fa075c1818b7504e621fc0fe80b314b5032674a88610036037c01680271082252c7278c5f1c5e2a5c30886391a3e13bc246885909860324466833d031a3aac4a4891b11da205c1c38d5b18c20bbc1ff82a518760b5c1aa40c992820634755894900d6246c47688170e4625344aa811716da259c18181dd10fe0b0413982591d360bac0848c7f12f61b54064410981ca03a4073892f116a1b3c18f8a2281931a5c2bb80c915fa04246d74e9b85de2c3c3478693021225ea6f1ceab1292378c466894b019a0ba474a8861123623b440b86e11c9e0cd44a083411781378e74a886101ae21040c680cd05d23aac4a4806b11da206440b88fb1bc625344a586e11c5e2a2c19a8639116a0d0447f8d1f014a135408b88bf01d614241e78a109b330e7474d83a297230c946524a89863e0b3c3938b910d922a245dd8d9906e938e610a8e38891301ac2444eab9296226c14bc6e1052d2d561798199022e04741c1838702be02a400e8b549d5310ec2a14ea78bd2294a752c18501d6045a0aec34d02b93a8e3978d419a82226a750c47309ca100274fc9b7097105660758117187205644b4417d81d605f408b4e9d92721cbc6a0cd410de61b7c36e8d1e9d370d6c48e4bdd87460e741b089e08933123424c8bdc9d33226c4308e9584e2038474a4e97863e08546e54e9581b21f82749c94901be035c3f088cd01ba21840c9833d11be260444d887f136622d26b1c4c508c614f2477c8ef18a92f76353848f17ba0eca483c907123623b440b818b18c2356c177838718720b5c1418d63023931860c58d5b070e0d2c1a482f318c20472483c4cf09ae24bc22a89069b872fe41c18dc307011c4625584a901d21c42588c197009e150c0588238809b176c35a820707b22c44728850b0b3a144c34985630ac20a34180828b01e2013222cc06b092212dc53e8529004903f624980fd0979013657089c30eb6116439f804d07ed32961d1839b036623fa07bc30105fa057c07b411f823e032c6524e9183fa2dd271ec4e50dc23a4471e88a11c5e18e43128b9499df))) (q (q (ReplayFast.packedGroup 6 0xde43ee88330d621be4012841d084e10a43c548f386f21aba3eec3790d5e21c23c5c4e717291abe00387fb12320ecc1da87bb0f160e94357833d18c21f6c376cbb31302214a357c007083a35ec3fd83b3075e1f7c6e78c5f0dea252c408872b1cd228ac27287e90fb61f2c47988530dda1abc0038019083a109c21487dd0c7a2b142d68e289297001c48c87fb0fbe10746bd86f50766373c1da878b074a109c29a8199022e1f4c30e8aa1181e1be45d987dd10a603bc4be80eb01ce1fa46aa84db0f862ae43e5494187b2171c32389db01ca2d2c5df493995da12f248cc007075e0ecc261849c8b1f23b4199428f8b1e0a3a306c58f0c1923b62c78e22816735440594809901202ca0cac1950165236e2c78e82919b163c5f9487f8b1e377a0d1c1a3016521066d380b2904b36cc0594821957e02ca40ecdd50165206650a80b28e6b1cd40594815956602ca406c58f134910ce21980b2839b163c0e64221844202ca097c12f0165201e4dc80b29003286c05947ff963e02ca3fecb5901651fe648c80b28feb163c555470b8e1602ca3f8cb15016501ce03980b28fdb2f0c0594305860a02ca1e2c3c501651f9659a80b28f03236c0594337866e02ca2d9c5b301651c1e6c080b28da329ec05946cd9a8a02ca365ca1701651b1655d80b28cd335740594663941a02ca0bcc1790165198657880b28cb7282c0594659991a02ca1e1c3c30165195663c80b28be72e0405945f1950202ca2f3ca070165086e10d80b2842f085c059421f843e02ca1f0c3e10165179632d80b28bc7198405945e18caa02ca2b6c56d0165087610e80b28bbf1b1405945dd8d9602ca2dac5e5016516c62f080b28b5f179c05945ad8d9a02ca2d5c5df0165169e2f180b28b47163c3ff45a18b1e198a113c58f044d16462da80b28ae316bc059456b8b5a02ca2b2c5b1016514e62d580b289ef163c4ab44c98cb202ca258c5a3016510b62d080b287eb169c05943e78b1e15c21f2c56b01650c1e2b280b2820f163c1f3409b8b1e19a204cc58f0be1010e2c783e48083177405940338b1e17ca008c58f0da1003e1a0839a800f0c1c35b8033020e0fd42168011000e003c41087d31c2e393c40a8a2b103a1b841bc830705ae0bd404d8099008601043fe8807002220941bb8665068e03744768e150d521a7c659810d0b6a26d4059442d8022001c00786e91042296c3e943f5820e0c1c16b8011000e003c4b087de820f00cc49c87f8807f0e7c1ce82c1064d00f611980a9046900ce4108033108200fa019c03f060e1adc0128011001e001c3f284c909ba203427488011022010c02087fd100e00cc01e87ed009a20643e988210db6303c4ee8e2f102a398440e861103c21564222403d904200fc18386b7004a00440078007099213a44008811008200f436d86f51aa6184440e84610baa19dc14f813301032b744be403f860e0b5c2c8880d0992136c400848b01021f940088007001e2044410803f0c22041c43f881c807f164440684c909b6200424587e50022001c007881107ea207404c8043007e38cc37a8699188d0fd6021803f19e6142437a86990981041e021803f19e6142426086cb0d8e02cc6858824812301545bc4081860e1adc3f280111c2a1e044be81d70222001c0078811031a1f7c0cc87f9032e05ec2c8880d0992010c3fe8807007e122c26d88010102130436586c7016620942e3809106820d34546842d0fd902460cb83070ffa201c5ba89b500420fe41fa8539020d02062c8880d0992136c40083070d6e1f940088e150f0225f40eb811101ce001c0078811031a1f7c0cc87f9030a065c0bd8041007a12c40408b7501221fb427b825105821fc227bc30716ea06fc3fe8807006616dc27b8815196626d43a588190f3a17941ef8a93103913de2db8307008601043fe8807197e02cc4da802107f217ac230881c81230c1c3fe880703be2f1a040c4c9060e004470a897d01ce1fe4003800f01020d343fa87da81030d040eb809901221ff44038033000e1d244668d550e0e14c440a849b083e13dc0a9833506620204354826f0b151e06003800f0022204470a818d033206140cb83070d6e201c01982ff06020a1c3af8781067e2602216c011000e003c34f869911da0ccc70287d30582098c1cf842d1a9a1cca466c80700661be41a94591860e1adc3f280111c2a1324003800f1022201c019849f01de13b42c88159022e065c0cc82d71a6639ac1804805832e336a3f0ca6b004215da2c8c3e9060e03bc2888cd31cf612ac1a6834f0d2a1a341808c8f0b2a18fc40c870f1bda31ec2f387ec89930c1c35b87e50022201470a8007001e2044403803305ae132437c8591101a03bc0ac8d330602046408b8287014e06641a945918d8e2332264c7e1060e1adc00888051c2a001c0078811104a13242c8880c919b010c01f89bc89930c1c35b87e51a6603bc16b8301050e1ff401985111cf60d3c264853d0956065c3468485191e18fc2ca881908be1c3c6f6864307d6297c40e85dd10291f8618386b70fca00444028e15000e003c4088591119a20322c8c043007e12e42848307137a338c36586c7076e02cc41287071cb21f8452e87030d0a208440e82fd0d1638bc2c886110c4e15dc40a48cd860e1adc0088007001e03bc0ac8119022e029c29b84ab12d21a542438301050e) (ReplayFast.packedGroup 6 0x24a607d8a32922717bc6c7490385ca38d23d7c5e913f911a621883bd0f5e11a2473c1b31325196e0d9865a91cb01a451581eb03e6035c4ee48c98ad20ed245ac32515ed22c65818590912f0f8407e487b89921c4a42ec2a506860e1241ec4db0bcd07ee0fd889690230c7c3708d9b06ae2a2c1ce82bb142d203e032813487ab0d7c49442b1943604d20fdc8e7127a07ec37088c91bd225bc43d89af0dea18e464382b103de07a406b8810856337a460789370dea18e4308896f10f60c9416082b101be22d44aa83d48563123424e80d70262037c2748257049a204404c821683f724f447389af119237a44b7887b127627040fd8937107a1bcc4e68a9710ba0ac440788b0907b1b8449e41fb8c6a293c0fd8c0e901f0c7c37082e106ae2a2c4108deb1b950ac641e88c91bd224ec035880f11ca244c16b82b10b82191c4be8e4f1c5e24dc30881e5155619cc33880b113f50ac616b883d10f601ac40788e51226206449b85cd12fa07940ee8e2f0c2218e46438aab1206297c0be8b5d15ae1d24158830092072e6c2d7890295570d343258afb16e9297e08e811903122b5a52dc56d0b5a0b8c35649c1927a239c4648de912de21ec49d81d703e224dc33cc5cd0cf126be36e8a5a92df24ec71786110c6a24dc0f08b6b0889239e49e88e7112e2aac43d896f1276225c17786931c5e393c308893714be1112473c93d11ce25be14b8896920712342618ba310b2179c2ee83e1019633c4039881091cf24f455988e710ba225c19b8de491cf2acc1bc8c5f0e6e239c210842b12de397a473ce2f0bbe1b8419e893b101e239448986111abe240c4d789371782225c1a08639066e25bc24688e700362dc458789c111620b845d98a63157310b402e49c194860d145de405d8bbe1ab4531833506660fd42f1814104da017405148e791ce238c19a49af8dc218cc2d8830714fe321c47389ae920724ec2db85d50b9a240c49b85f10c6a18cc1838a7f1382321c14986ec95672acc6f88ab306f2397c39b4ab386f2317c39b88970c6a18e44b7848d15262f6c555c33d10ba2a5e1388de4952728043068bb2951b23fc19a4a6f86c629ba4dfc621137d1eb63d68d6a94bf0784727893693f726d41a78972871f0c941c789e1137303fc18949718c8e17041ec8d091281239e1738af490130e6419a813913c11e862d68dd08e370d047484605864620821c6c10914be06944f3421385ce09941094359859a1c6a0e8c067129d072e009825f04e227ea033c8cf12e20d643028a8d0dc229844a888e7152615cc2ac86b118be24843708a8d0c22019c00c83e7018a26e419c8a8b066a22dc1a087a1126220245ba89091aca15dc6ed86b1123e206c61784ef117e1424381897d037e1b546d740678ae6072c0e881d30ada0ccc53588ff071e0e34333824f049a019c04c4a93928630a4316856905260062473c97112a2233c1ac8a8d0dc2298462288e710861ac43708a8d123e23c44e8834111fe0d5c05288b705ae34cc6598931136a181a473c9210dc22a3430888e712622a4c45b835713a12a4e30887a10682274654686e1066a227430e8b6511c5239e24589d10d591e86358881b11e2131c28888e701e62dd451c868503fa1a2c34686d70daa0a2425483d70b2a15c422f87a10b6e392c29e49d18ae613742ee8ae309ee33e2303c48b0bba1ab2302ca8d1c06181c302842b019a2a3400c89d113f52a3617382e90031248660f8c5e86b324844678951129e317c1ac838f004e00b4139889c86b31b846028c5f183e0ccc355885901c2130c43180df06b2210c0c68d76924325444678607129e1b8462f8c1f151a2a2c549892114ca12345c5885910c6130c1ab82e10d62006c308891f11e2037c421818d022e039444e86351852097470c80a31102029418f88211b96288c27b8a6b0ab607f436781dd0b3224c43278c969527181c0058009083e18e4134809d01c20512546ca8d083e1872546ca8d01c2218a546c6071242123442c84ef18be307c1acc4c3116e1af400d8611123e206c47880df108606342118c4512fa3784628811d03ba24c407384db12123594028835915ae2dd414487010d161b546d78576911b23fc051888d073125c646789710e46253a003c00717b9205e003881685d7001c1754a89800e378a094c0070251096600382588213001c0844a81800e366253dc007172129be0038a8894d3001c5ea4499800e1262018c0070061297e0038ca494af001c6cf4a47800e373a515c0071b7d289e0038b489443001c5374a1b800e2eea3fcc0070ff1278600389e0942f001c52b431b800e0c6a50ac007148d283e0038a2682f3001c0bc4a0d800e3262505c0071441196e003865a940f001c61249f9800e283a471c00711c527c60038b9293cf001c4f343af800e0eba1dac0070769109e003842693bb001c4f84429800e10a21d9c00707651076003841c93a7001c5cb4997800e265a1afc00706bd25de00389769327001c4c948d7800e235a494c00712512476003891c922b001c48a4911800e244247fc00711fd273e00389ce8147001c05149d184e222724dcc0cd0031269607089c692e3317c4a74961842e15c24abc6f318961bda4a6c03714d1252e451897110991dae28a876b0a7d246626d84b68ddb1f74419889b0f161f6c003833d07660ed4376478b800e)) (q (ReplayFast.packedGroup 6 0x25c2319c6c31ccd17660ab895e8b3f1afc4e040918b9602420aec6bd02b9159601c8c748aaf107c6fd415b8d7a056a2aac33d15dd154e192893c8aa313a4472454f8116330a2a6c6bf1a75152e2e28e8e8a93176474645478d7639ea269c4d31a59151635c8dba82d705ac49d44e389c6225a1acc1b306b10bae19082ea800f0c7c00344b5811612d229ac5eb1671009639680248a6314d439941bb8a6a06ea276c53509d914be29a873688fb14d423e44818a6a120223dc53508f5149e29a85308a4b14d429741fb8aaa07ea291c54f03f514862a981fa8a3f15440fd451d8a9a07ea275c55703f506d60da81fa837306e40fd41a7834e07ea0d4c1a903f5139e28e81fa836f06dc0fd44d989b207ea272c54b03f5138627081fa89bf13ac0fd447988f207ea23ac54903f511ce23a81fa88df11cc0fd446d8a4a07ea226c54703f5112e29381fa889314840fd44478a3e07ea208c52303f5103623781fa878b11b40fd43c38e4a07ea0d7c1af03f50c0e2a281fa83ef1cc40fd41f589ce07ea0f3c72b03f506c639081fa83471ca40fd4149836207ea046c72f03f5022e27281fa811307ec27284b50de501ce0a488fd03ce01cc48b83070b5607dc04440738116230c0398875089a111c035808d0346247c37980258e3e1cac01241a3855237ca045c14911fa079c035808b0b56068a045c14911fa079c0fa86dd07ca07dc045891683ef188452941f580d602240d1c91701160236225844d0da61b6c37f892681171bcc03988750ba60de446c8411081a02340458803088e1cb4610891f15ce27a2044c073029223f40f38307034617c4529808903ae18d436f848d005a07dc52d897d1155068e31983c280e7079c03988191121022600b8015001a1eea039c14911fa01cc04481e7004a245c2268447034607d448f85cd05a339b433841f58cd21c7c3ff897683471134223829f1be6247c33483710579022648b814911fa079c2268447034620dc044829f059e37cc48f408980e607ec26a814911fa079c04486e1122e113422385cd15ce19c20d1c3790b5e05e448f85cd18560a7c53d88b51122308410d8b8714360c0a0bcc72d059e29ea044c91f02f20b44493407383ce052447e85af0896112403581f50112241c4618a87181a22ac369868d0b5a0874254890f05c20f8426f83d10cb229f403983e50f760f1452b408983ce052447e85af098615940d180888acb130c41b84cf121e17741f0848b137a216449b80cb00e61eea044c8c303ea079c04485ad150e22aa044c14911fa14d425a80df01ae1eec46188d9081a022c0448803089601ac3798c1714222a1c1a088ab06462a9225ac6a30dba1b7c66143d18bba0f842b241f5829238f447e41a393fe22420a4c1490baa318c3088e2f124506560f881948293247c0a481fb1c36248a0a4c1f510ea01ac29a84d102921be401281a3123e0b3c168c923170e308c39683411639068e1e886111246303436986f482931344224844703460edc0a482d1123d068e0fa887503ce068c48b87f111210f462ea8c628347249c22684470ba2052448f86710c22397c4914149924e13440fa88750292079c264844b089201ac34a82d7095222ac487821d03462e2425a8d9282931344611817b0896111c29e89270292215c46b88c3152e1dbc41b41f58892111c2ed81f5106e0f441f8806b076e24ac2cf81fa925701ac22584491caa243c25486950edf112c223853d1846052406e88568b3f112c22484e71cd2243c495849c87a3111c22481f5106e079c26184cb121e1774245892301ae216440a87ba83eb176c4fd414982920bba0f3c44b0892111c035859f0d261a442ad856307a207ec0fa88fd0b8e2704268890f07e20fdc00f83b7081a0efc671879509ba1dbc41b82f100aa079a0fac9d5124e167c2ad89170ab21134224844700d60f1c50b891f0b82167433886111b92162c43a8207112222ac0fa81ed0f76123c5d94a17912218ac75343d193aa249c2cf855b122e224449186e707a127562cf868b089611344d7c06b0dfd167e035859f122e16ec4d7459f80d6167c48f85c1135d167e50b88750bd61134224806b135e167c2e381fd11fa275437c8923143a28ac01249d5945607ec4ea883709aa2a5c4618927106e07ec22584470a8205ec0c688d710ad2a5e26a8c2693ab2754162889093ab01a44ea8890950f0d1c5c34a2b9d4211540834a1780d617244d749fb89ae319a4e0c4cb1a7526be224844d0b2d262e02d8b689003189440048c58dea31f4462498985ce1fea012c02516b62342296cb0f09aa01ac628818d05de047417989810d1e0b6400e852d129a144451c8d3f1c121e22296cc391b2d00960fd8025033213546188c230a5a262443388f9067a2d524c4c52d03f6009426a8199184630c44d7898915422e7a4c4c52d03f6009426a819900d6308c4c4898b070e2c3c1418347138221441d58c51093e04740548d0c938307ec01284d5033230c4611852d135e318454349af90ca23d44498c608a5b14b4012889f01b209c407087dc8a5b2f3c55081fb004a38fc585402580d60094296477b815a1dec62b82b284871b3c06580cf063a090c25e496f85ae07840358d7917be1cfc1558c3f18b10b0e2668d00856b0b0c15a80a2927b286c10c8aa713c924ee0b48167140524de2ee83e119e1) (ReplayFast.packedGroup 6 0xb0444c470f80060d1c2c9812312fa22440eb849f075619440bc86f90dc216dc18388190b1206443108a6914fe341c1f1829313e2109c53089608ca3075c2db886d0ca222042ea85cd10e629a443e465183ae39dc14b8b048c670c94313450b919e232c52286c488771734465881911110eae41788290756210c2e6883f103220aa1d5cde910550bde0678e8483872bc429f41238246174c2eb81c083230c1c2c341238d6e131c24f83ab1122164c001834d069e0d1c28881c30566048c155846705f219d429e8677095617e421d84850e8e1efc0c842b38a222ebc24f83ab05661c3c319850b198e06763218d1117b20f3c29e850303390ace2888baf093e0eac0c0819d19e5070e3a184c70a221adc5d7849f075622442c98003069a070c0918d3f05f207fc25584af0d1a121c64782b30f2e1f3c1ee86510d0e358c6d8840f0f8200843a542b383be1cfa0c8c53d0a82064428341c38a220bdc5d7849f07560d341a78347106e1d643bc874f127e12ac25480f105f20acc61a82370e7e0fb40e1853d0a821a5c0ce8503121d24fe3a484871bfd1d3e1a7834d0eb21de43a783470e1e151c17c82b3127d1d0e35b84c70a22000c5d7834d069e0d1c3b487590ef2306c001834d069e131c28886b7175e1da424f83ab0b260be425584af090e1d0c38747698a22131c56e87688e87000c1a6834f068e131c3a1823915ba2bde3ac8c5a9123164c001834d069e144426386b701de12bc402870f153a144407786b7098e12bc1eb800305ee0c040fe859309561a34647863f0ae216dc1a6834f175e201404787d50eea1c3c2428691093e0eac1a38211037e2bdc5838d11087623944484af78b6e19442fc857915ee21f42da894295ef16c402088808b27000c28884c70d6e164c07782f7095612bc180868d0b2a323a2c9c0030a22131c35b8af7044b081c2e484a5044a0bde34a82f7095508961128300894b144434885930951089625282248b271a2c2c98c8e9607000c28884c716052bde00183470a22131c57b8b03818e170417c80b895ef2bdc57dc86d0fa2220257bc6f90c4e117e22f8af590861f463968c5e8c4f1b8455386f288bf1b840bc81d183a21bd202bc6270de9000e6698511098e127c35b877d075625a451c868514ba03cc078868d0dae1b5431f82fd095207f414483d70b2a15c422f85b70a7a1f443ac808f0c66243c3a78775086e0fe43a18057000608423e8c5110d6e131c51c86d70efa127c1d586850daa25a40798a5d05fa0a2434684a90b2a117c29e854103fa18fc1eb85710b6e1f4469f819107f210dc50b4af1815e14f2577c63f0ae11f460428511098e127c1d58a390d0a2b7434686d70daa12a422f83dd0a7a1e5c3cc87b70fa210ec33b86508247144456e812295db07dc0db83a095bb14441884ad99cda19da56bc2a71925295e18f808d000e295c0d489e107352afe18f82cf157e07dc1cd4abf83ee295a296c1170a5a046255ec73d0e9d1e8618f821d0f412aee05383528ffb18ac3fe4ab383be25f216ec2dd16320bf407381ff0e7d07e6192808180ca2dd40fe808080130d5c00480cd11ed00261ab8b5105d2004c00489531476393c5458a4b11c604fc06880a3146e279c18b80790c720c7c0fc827c9563013c74547c98e7a1f22553c0250a5d2a861ab8a8b1c92372a54bc5ed13f92856367835f1626285206dc02105e5035606d80d50fb52a1e2bf84690ced011e155804704711fb66aa891f01421d22219c7ed01f610ca53ec5c7199d297e47f83328d87029436146bb8996144435d4a5786be06e40034a53882212da515c2070b9203bc4cf4a1d835206e40514113868e044a50bc5070e7a1ee24ffc1b10de527ee23c81fa8e5317bc39449e98d8e104438b49d582120e6c0dc88fe8e6f16b439b49c389f2149a390c1f7037206a439049c18c3636f23cdc79b0f8921ee2ef887a8e5f1774245872e937f0ef43c8c7910f4526d606f80d710a5268664a805a8f1f1e3c1de497b8dc22f5c4df8e1e92ef1d043a449758c7e14e2296c0a7033d01ce039852c8ef701cc3bd496f80e625ba4b9c07314bd246e039891a92e301cc6e1418180e60602221c0730885257e0398b54809b01cc026493d80e6302a49dc0731cc524ae039897a8d8701cc361492780e62f02491c0731a251d0e0398742923f01cc62b491980e62ea248bc07312e90c2e039830a921f01cc66f467b80e619ea483c07318fd1e260398788833b01cc0ce48fd80e62c9a472c07312e51d76039875c91b301cc67048d780e63472461c07319350d4e0398352915701cc64b489780e633123b1c0730ec522460398bea833f01cc0cf487580e6316242bc07317f120de0398c3e900f01cc4e1441980e6106239ec0730e791d1e03987468f6f01cc3db47a980e61ea23a6c0730e991d7e039875e8eb701cc3ad408f80e6023a3acc0730eb11e8e03987a28e9301cc3a4480380e62cba3ffc07315b11eee0398ad686ab01cc1aa476f80e6268239bc21d100d1cce04686f687ab1a6435283d48e632f4c00a8017001a1e2a2e7c14701c513f63088d0a89eb13d42e744fb89f613f435645ab8b560c1c529407380e6248a397c3e1123102fe28f80bf0a391cae0468c5e8e5311bc34147258a3a13ac0b681b90e43028c48e85e50d011b0e36089b48d771ae455846698d72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e200cc08303ea072406b87a1025604a421487e903d20b3c166823b051e00641ea838f13ee14fa0f4c1c9010607d44f18a1b064609540fe89f501ae1e8409587e9084e10a43e583230a4a0c3c072830914de0d8c3648a490b423902041c1c901ae1e8409589e314360c8c0418d6101ca278451282550f961fa40fe830e83931e84095810701ae278c50d832309d201846b089dd13c22892018c7a102520c8c123823f05d617bc08380df09d2035c0188403039207a41ab81b307a107a61af8481083a2b8c55241c98f420bac08384e908060c8c06b8473078a0d7c5718aa50852109c5ca408386460ac2018c0d70252091c0188a0d07fa0f040e481e9010606cc1ea835f0665020e19180dd01060d641ba423f8f4204a406b85b9047e14cc3ed8a6f013207c43e945338f4204a40f481eb013229bc450423f8b72035c3d080431ad2154c094823f0fd207a444a423f8df2035c3d080431ad204a411f82470646132c32881b703ea358433184270a66199c4a080188ccf06dc57681f713f60d7a331c1b70252091c3d0832303d6026457681f706be11e427546518f420c8c35d45b9805a04a22a9c129005a035c3e581e9111d0ac64f282b0847b04a4191823d00ca0d7c18943f581ae037c3f4412982520fd4003453f947e1f6a21ec51101710fd61128552861f132c1ec85c7061b1acc640424180ca0dd2094c129061e086450d8323061a04d4032824106eb0d7c1cc430d861e086450d832301fe0c344f08398861f0c8c1c7824d00ca0d7c1fa42e580ca35d2094c1f505ca1e8419184e902520b341c78375042a037c18441298a7e1e84274812905ca0c8c1cc835f06c60194298824d04ae085418780990dc210f406b8a06887b00bc013899b08f610f4527453f82520d5c2ca4309808635a4184431b926224d45c7892c8613035c3f487cb0d761f6a172c32306360b94126855306120e62252c0df10e10b9617182e5094914b60178a0c894b0b04219c0df0fa50c6e34f843304820c6a219c06506be0c8c1fac55307310f46191839884db0f943008607060906d6353856a825b253c059889d07a222dc096833d10c61b8471789110c3a06bc03b8e0a825b0f4445b889d129e0fd4421812d0dc238bc17081b50c3a09b419c84c3091a04f40a18dc6825b0fd44218433025a242426b81b5913a253c05988f110361b843798c2d123606d4431412d825a250c4a780b3011638bc308861d091a127417783b71b3910ce1fa8843025a0f4445b889d0b6e16e427b8d65043a21dc059808b113a253c717833713a210cc1a08d5b10c50fd609683d1116e22741fa85b9094a35921fac12d12860f4445b889d129e38bc3088b710a5a26cc333412d8a7e2272059c94f0166393c44e40b3929e0de444e83d1116e19444c383410dc20b8419a86f30a5e1b2437a861d13a2123427d8a6310b22a4c21683f500ba02cc6c9812d065119461e888b7129e0de44318c5f0dc21bd4170861d0bf614ba319c4d909161b1c52941b584e206d2219ce07148d06d60708dd8834f06d40d380a2879701a409583cb020e10ca1d9c48f076512962db84a500d2198c06b81ef03d200622fdc36d1c09151e30e86ee88ff07d4091847f0a390f4644e82d705de0cf443183d1129d14fe727894e87a309c41bc80dd01b2114c07086ae842f15b410b83d08a5b035c6d644a58b6e154427b445f891a133c077834712d214246fa8c3703390afe04582bb88de13aa0cec0030fce067441380ef099e32ac6ca834f069a14b20fcc7850f51074604686f2833b000c0ce884903a22c940db884b05822ec41a081f911fd07460e886e117e907460ce8849000607d406b884b1c9e38bc579885f0c22216424e85cd11360edc55a8336833b067456a885e833b000c0fa897d03ae212c06f80d70fbe36e4173825f16ca1c6c5b9400388be019c001834711a2164c08782f505ae1adc2638c6511ea0d341a7851102f606ac50d853f079e1504432850108ae25f40eb819d129e0afc15d81d1094a220c192891312160f6472882f90a8d0aee4a782bf03ae17942fd888303c2251421182ba8bf70afc19285b50436093a0cec51108ce06744878c8e88bf019c001834711a2164c17a82d70d6e131c63288f506821be42fd845f10ca25f40eb86330cd614c41ce8325110607842eb89450302391a319c1d7129e165444181e1128a108c36245fb80ce000c1a388d10bf6164a22fc0dd0b250f7622f83dd191e1e5c36a87b68bf70d0458181d1129e220c2cac3250755117e37d8697094a117a229c453104d164e17a82d70d6e131c632806700060d341a78511108a03bc4028ae5095612bc047868d0eea323c2ca897d045a0462285ccff109d117e2fd83dd08771e643d143ab859e0e6215dc0410cfd089615d8a1a83a3000c28884c70d6e0892091c4e912b1019e00183470246019c57d8003068e019c0e882b3919e0a5c44441d180060d1c448806708bd064637081d080cf000c1a384c70d6e019c1a7834d0b262244159846715ba2b62033c0031122048c1a3897d03ae16dc2c986f90756194431980670876142c2e8876d1d11019e00183470b2625f4448812303ae0eac32885b702f21c3c3a183e91aca019c0c8474383ae16dc48489d912a91c3e00183470b2625f44488123075619442db85d50b9a1c3c0eb890512aa) (ReplayFast.packedGroup 6 0xd52027c889009e0cb4415404f809e042e44e8215113d013e44480130452043c19485d305c207846208cc1113e393468b81e30dc2013c0fe8e370dea12fc3088a868027004c44f409783fa2e3410e4013812e20ac00988991112042c44785d1025e0b8443482f50dc207a411f86f518be1844012889d036a22842978a6104ce156c3238cfd0aee0fac33842678b5a0874136863d087e090c182856d01b2096e07087d28487136467141b58dc227fc0cc8cf308c2142412d8670821704bc0098899012e20ac170888905ea227c37081e9047e1bd452a81b511420db46a185fb14022d8c5e88cad153e042c6c941b5913e025c17a88891056004c44c812f03d208fc62f8025113a21a437086f50b9a1fbc44583e90c22060c121810d05c21be42978a61011606d42ad86470aee1f842348670836b16b410e85af036a0882121c61114aa0b841a0837b1c0a2d8c65783330ce62f446568a9f021621046c986471141060e2e68b0f16e20ffc3f681e503ba060c39f83830ea2262a11fc88b10962e7c0c58b0f1ab60bbc1798117023a30e41c382d903ca253405488aa83d31b840f486f518be1844012889d0b9a19cc325828b11420e140cc89fe83d30a940f44215804a317a107c28b050a0e02097c0971056130c26a84cf112a122c367812f09ce37d415884ba825f083c04b882b099e2254367848b0986004c44c82e1111201ac44587ef042a22742e6889f137604bc57f88590ab21f4c523824310960d0449342158dd219ac44f80250a8d07ce2cb81f30b35083e04b882b099e225424584d7111e130c66141f38512083a009c0ff00261a8c246889f06ea1bd2009c0131806227a057cc01113d004e44e888900261be42b98869015e0d041b486650e6e191c44f86e116f61a14347850905de2e7c6fa8d7e815f02bc0e4c6e1113d02be44e88890026025c41582e110d201ac17a888b0fde1c2c2e0864703e602bc0e48a970d5a223c36784d7112a276c53e83d901d2102c2b1859d0692083c2b28773123e36320e4c06b0c8e17042ac85690b321f4c00d8335066615cc444888b04d209fc10a889f173e33a409e8aca815f07cc17081c91112004c04b882b10d2222c3f7869b0d9e2a5c4d4891b015d07ce444801310d2025c415888b0fde07ac0f987dd047e1b3c44a84cf123632bc425423f812e20ac444886903d607cc3ee82e103930ccc65682670639004e04b882b05c221a444488a10d920db437380ff002607240f987dd091e197c16541c991421b9c1b686c905c2072432f823f05970ccc6568d9304cf034419a423f81fe21a445086e7012e1c2c36482e10cbe004c1b687d30b1e2e2411f8269134a0cea11fc09d06e6042c2598858842b2c3c2b282d91a6907264348097114203fc00982e100d61a9c241848f09162a5c3e98895111e26a41f183d3103a162c1ec859f0a1212b45c480e506e62332009c0130ad207ac10a826717662a5c1098d9309160f8c085881d02ee16845c440ff9ce2227a057c0d91095025e057889910d2025c1e5888e812f03fc4348097042a07f4057889902a204ac728855901ae29fc3e940ff812e07f443480af1132054409583230bda17ac447823f113a132c0728a330cd2228204bc869015e22640a8812b06460b8471b88a1012e17b42f5888f113a132c4a04097815e22644348323012e1a6c53f82cb039203fc07d80a30fa607ac10941c99462072418942cb90d20c8c0578899012e1a6c53f80650b4a035c3e940978646240c04b80651b0a16940f987d282a30c8c2d685b1043a240c04b87071b0902be434832305c222240a8888f00d212ac057821d0b5e18141658254815f12ac4348151111e01a4095849f0646222417a87ef0b76041c21988a109d2154c20385ef113a2e3c32385b903ae0774126829f070e0e046f980af0692353c42b45b985da35645b882d905b6036c636440784a6101c0eb8d568aa7035c095849f020e07f410a8b8f0fa622742f78060886721a419186c912520db4552843289570cb4444415191120544196c0dd173d07a662f8175804a22720a8c06b10d204ac26585d106460b8417a888b0fde0bbc349869505b20b6c1dd874103d216b410e832d02a2025c0ba8e3703ae039403287f911422dc4255889d0a2e24f20f4c5bd03d229f2196c86906460b8444485ad043a181404b834100ca0cb4126453f86fe2ab2299c1e70de512fe335852f0de510a61b681cc88171c04342868b18310ff62d7821687cb15a454b422194b6291c42585ad093a216429687d3025e035c065882b044209a468a834106ae356c444438f87c2179c1c789a687ab0f9474043d18b8a12fa1c7c1770a4d0dd63108d4a86d70c4447243618816136c083435983ee28741d0430f8d561a74247848b1cb60c5a184c399073614c450e42eb89b226f215ec5f712550ac642c8d18852f0b8473c8dd0851f0f94307424789f613fa122c2c5122509061f18590847f04ac1878128847b132c334412b825608f20e3c6e706da0b841998335138e071a11ecbe707e908ee013899a83d30a242b241c986d6028a094c0d70251071e4768b888253037c3e589b3111d049e44782971215020e02f8da280630c8c10a8e39057a03fc1b58312803304a400c8245064608f40938240803300c40418129005a0062041c1290646071c51289e106c2)) (q (ReplayFast.packedGroup 6 0x7120adc9251add004662f801102e9046e075815b0a2a0592008c11b00220cf411f40118ae61b840098887109635fc6018011027a1234447812301c2115441589f1112a28f4699411b8cd6317c009888711161fbc44c85cd1c5e1844109863d0096223c16b837510962a7c06e889510562b3c07784cf06d207a46598347068a060c450837d0362046c533876e84b70ef400f811c84270d4400988871132222c3f783751096084c17382e904b5084e3f7888b0026221c44c8e2f06ea212c16b86030b9a2d8c701834102e2084c4dd848b112a2b3c1b942138682317c00983790d3a1c241bb8aa7071e35b452381d704250e3e009888703ea13644158d3311290dd619e89271abe290c1a2891886e7037441543698ae608a41a8cb05002625f444343498026221c2ed80dd10562acc02a888b0fde0094391889d11420cec44c8e2103fe25ba19dcc0300210cb607f888e865302e428489ea85f705cc4e142ed8ce20a1447242eb80260b5c4434293830a143a136c9070eb908b602887ba838308b43b98748809703fc0088899017e1b8462f86f5004a227431e843f038206c412188a1009622520e0c0ff1056004c44382d7196618442e880bf11161fbc23086710cee0a1456a897d1d4a07740868c5d11c904360cc8a670f76045a025c013110e20ac07786b711161fbc2c9808d03ce222444e863d068e04342178969193a0bec28b851905122962008c04b114200440e042698362317a0e0c013110e0b5c44f82ef173e317c39188888023012c45086e70022122c36380e101b21f4c02bc56905ce1ab2008c04b11421b9c00880ff07d2015c24e84ed13fe227a02bc8a10dce12345e88ce9113d012e008889f0096212c2b980ff07d21b8437a81c118be35fc308848d0526113c24e80e1060627c43e98d0b09da15a4303404b8096227c44486f901fe20ac00988870dc2015c37a8c5f06ea14bc22f82431129012e07f882b0026221c05f888b0fde227c37080570dea317c44e861106ea02342ea84ef08c2063475286710cee04744b3892e8023341c44f82690d321a7c02588a101fe20ac1f48013110e015c37a889d0c22160c530801105ae09b2008c48d07d2004468584d909ce22fc171c9b713a509b600988870d6e177444a83e301de2d9c2b8426987a612344f88d870d5a15a40acc2930fa5012e24683d3076e03fc41580bf0dca126c025815913e21ab20acc48d0026221c07f882b017e0fa435b83070ad2010c3e98cf1092a225428480ef1a5d012e00988870d6e222c3f785df0d8e171c44a80ef07b23494105820d02b212b408c8705090e012c4bb40ff913e03fc44a8013110e317c13682690006222439188a0859718442c1858112ea19c2148c5771906156c329426d811a2224134c32d047d099e30e86f6847f004c72240ff847e037c06b80dd0fa6212c13380ff1139099e00988870ad2122c4c0833d113e222462f86e10fae1c8c04686f50bba13f4450423f87d2227c26e8ce3154610fc71740bf87d2130c26584d709a22254415823f113e338c05f8aa3087e1bda05fcce3091632f437083cd0dde0dd427380bf08fd08fe26b882b09a2004c443889f01ba02344448b9f130108e636382ea8457179414e409f8ce6027c338422183ae04ba0e9c5090a4503de3b282ab04561d6c07b80f30601072635b85c9135506d641b8874825f176c619410b897a124429340f583ee0e741cd81a91239013e60282e1072e283c1488aa08027013c1ab8012809f013c08540db83ee1ca2063c48b09b60e3a053c439086a0fe2027c04f113d027e05888e4809f013c450809f014d02be1718ae8813f072404f869d0b5a1b3c44a801311161fbc32385c10dea1bcc308808d14a219cc4ad851114da323c058845d0506031c0af890e813f072400980af10960b8454583330dea1bcc6018375011a32b427d8315063a074c04f832101ca130c628882a815f15cc0098b8b1afd029e02788a1039222640538b05015e004c2e681c905c22a2c19986f50c222d8c5358579195a156418a831d0c0e0c840b740af929216b2053c013113217340358019063e20ac05385ad0d9e191c44a8097099e0c4c07280c70a22295a053c013063e22641708059904237ac18a404f8dce004c5e6889e8027004c44e804f01fe2262009c04f1132004c44485d71882016444f8b9f0dc20b8467480db1056029c1c280af068238145e840db89560162053c8990dc233a40cc89ff18be1bd44508acb0c22123422786730606191c11040599112004c62085d711161fbc46f89ed02ae016411b8239050e077c0538c6f11ad029e00988891882175c02c89ed046e0a1c46f815711161fbc41580a71a1e1d22053c8df031e037442540599112004c4f688df11161fbc05380591a1e215a02cc0131112237c05389ed02ae31042eb82f511161fbc1aa8287051608cc61a81d900b22c3c62180550e7e1eb202cc889002631042eb89ed11be029c0ab82f50fde0d54143823303b230d444580db00b21d44587873e81b7004c444806b1882175c4f688df014e055c17a87ef06aa0a1c11981d9051619d461a888b009e228444c83ef07da1674587873f0eca03d418386e705c22ecc3038483095a2252027c01311120bd444587ef03c2174c0858c411c9a345c027835111be0bb44f680db02ae029c59f828710ae) (ReplayFast.packedGroup 6 0xb842788843096e004419a8b5116ca144c7178c7d104e1094526848d14c6238c27d882915262ae2278c24109e2211a289cc7d1b55143e06486f680e3143c0d8808d108e01c4417450f8dee2f2c37945058c4a0042279c46f0b4e1c8215cc6e7066a298c0a088e30b42028c03a82b889e3354c42244ad87b21212232c6310021113e1e1841110f5090642280710df2079e1bc862680e301c442241d381162562064c639002101c63708071019220fa09bc1e7189901c60388533108501c61bc80110dea189463e8731091a184437985cd09e201c441a808b095a216422984f30ab21a2c4f886770d5a115c2d6882d068e32440e9838480e315cc1f48071194229e2038c4ef0b9a1f8c41883030482113c41380710d16157427986730cee192c09b414b9336028a09bc6b108b611945a089230e0501c645f8137089e209c27785cd0fc620c42bc857700420ee42798673166219dc32587b70f521cf4232875b0eae1ee40bf80710a0a052a279c7e310620a94156833d124e0d2c48c44f186f2156c2dd853310860044256808b04822b1441a44bf83ce120a25cc83f096f393c00844b3802212b637a8c7d0c2218943988e7d0aed12ae40c8010895314bc62f44938cee0a1433844878c560042242c6b31585120e5f2801088ff18bc00844718bd62cf2234c5c50c8e1184233845d044a11a405c86850dfe0814345868d0daa243c2cb87b707de32d2234c5c50c8e1184233845d0a2214543b1856117c632a42a5445f9826000c046443d89b60da2219c781002110be0fb87210d061484224891c83db07b400843b1802e003400a83b0881715b41da41f183e2004205dc6811c1e11f441c80950176101e512822687f7175458443ef8a2611c20e9c17b03a50fae23783c30a390f762888c8f044a1a14347868d07ba12a20abc6150c26175c358846100aa0fe42ba8cf70cde38341558cf30d0a055c49d43e599c612d424584b7137a33c427382b10a5a153c4e48a4687a3338c36384110362269c1fd851c877f2d4400841c39c12070c3ad4373968e00421b5c9f900210d6e10386c11356267c2b187ba86930b24008433b8f321d22196c6ab0d461244249833316ca281c13188ad00190ca661c878885831c8c192801105822bac47383a286370b04008404b8dc2012c064cc0f0021012e00888110e5a006418f835705c21b845458dcb03fa28843d084f714ae3014306832d0636086402580c906f20b041cc888d02f605ac194843d03210cb618f835705c21b84545881100961b3c5af8b6f09f60512194c229014a0c7c00c8357052e07f43d087f50e5a211c60988f910ce251c00484d50fb6051400d8da509de02646c8811d12ce0fa43208abd00b50bf64658943128a1cb44ab42eb874e1e441df42bd890a1a5c279854c84cf13644d3424189b220ea0f5c1eb0a8508962868cd483d713c42a040ff851633d2063c635002102fe2b6821f0b5a1954120404f83d60f92025c31f009e0d5c17088088027119433b401180222224063888f113e004c1b981d08027031c44780ff09ae227c05f80111112004c44387ef140a012c450842108561b7408d8acb04ce1bd437982250ba211843088349069a19c433b86fd06d503fe07f882a844b227c063888f0022222400988870d6e1fbc502804b1142108421586dd1806000c56582670dea22542e8866b08c21844300860302360bac33886771a160bf414485dd03fa15ac2c885f507ae08a46e688e481ff031c19640bf9096031c4478013110e0b5c17880ff018e223c05f8013110e0044444889f0dc20744194888b0fde06341bb822518a2259c6c685011132039c02581dd05790ca6008888910c22272136c7c3031a0b5c35b896706ee33cc280826d0a350896063833b111d031e063889e842f2b941438ea5022e2aec08c40c7818e225400888890026221c0448003140a2282063c4db018d042e53d8225102d031e0638c5f113d031e0088889018e2284391889e818f004444480c7113a1cb444f40c7818e042a0acc5d70c8e0ca2063c35b0df20fac1e8821707c2004c063836900c205621e8c013110e0f4417fc5c105fd0f462e086470df20fac33585310dc208a40088013110e1fbc1a7834d15ce027a1adc3eb093e0fa40088013110e222c3f785b7021608a42f685af1132191c2ad896b05fe33f41a783db013e1e643098615127a32a436b8c0685ff191c35b8b7b0d1e2efc17f8a850d09042e3358013110e21a41f78b290df2004c44383e10bba0fac008888907a20d6c6ca80e502161f921f7c8690df20fac33585310026221c1a086e107a20fbc19a82fb080e12e41eb83ca880f004c44380e51cc90fbe00988870d3e1aac6fc8d2707950f461f585310dc2004c44385dd07c20f4435486ab05ce1ecc2f382fb01ca2b9419881fd11610f46199833505f60f4430587c687d70044444808d113d0f462ee84b70f661a9c35185911b120cca194c20706510f2e35b83d0871f1424603411b830a0d3c08d4377831a229a133c01111122274396826686e71b740254369891624da0b9c4f902e61492063c5dd018d02260468088836b1cfc0da435188de0f0c208851c847f022c24e40ff81fe20aa109c08b1ce50046008889e83d317f464441c592d608341a1828c82eb0d1417f416585ae2b945ba815f0eb61d243bb873f1aaa))) (q (q (ReplayFast.packedGroup 6 0x115467188b3076e16ec2ad81ef9cda15da0e4c4d5105a037c26a882d098e22bc26888a90bba138c429840b1cfe22e20e2c273002101862ee84e307c201a42d783fd00c227720adc1ef0021056636784f0826b228c095886c81d7191c01040b78daa31a2055c3a9075a166a048c9990021014e41380ef10b5013616b8b23132900860298021009a02ac27086b70b7e07244f5868b0a12104437f894712a6108c71740538042043c10385c90d6e02dc048834500a6167205bc021009a02ac27080110b7e05644f5841111a602dc0468952816f13840db80b712a6104428f40b78cd61b842af894713d21b1c505841113260d941c4871303f602dc47688cd04f102e60658134815701342df80eb0b92081c05582370552034c15182ab046a024435b8d1b0b3a267c01d815f01e237fc3a440ab81d60134010810f040e172435b80b90b3a02ac33a83ed02b61ec46b540b98b7e03ac15480110172234472788ca8173008402681b70b7e03ac15480d3053e02441a082070b920e7c04681a312a60f2c6fc84a70171034e49988c708361cca055c2ab01a5014e01d8343055219d411b80ab07da014c0ad413781be273a075c107009a008410385c90d6e03ac499894f19ce242c26f846f0b7e10044a240eb81d601340968921119d03ae25f804d809a130c10385c90d6e07242df859d133e1a2c1eb80e501d627ac28486ff026e28644a3413783921a2c35b804d098603ac4f585090dfe081c2e4899f09a2167407283d7137a1b1c22a890c81ef23bc00840eb840e17244cf804d098e072435b8021021e13442ce809102be00ec2ac85bf125a24044be81d70f5e03ac49840918b92263a029c7530e91013610385c90d6e267c68d81c90b3a263c01b815f0ac602441a18053009a03c425380f705520a9c1bf875908d503de61a82370e8234fc3a440538b92263c04881c90d26081c4cf86b70b3a0d0c1a3815f006e081c2e480f700a61d7c3a687c50f3a029c1ed83ed13020dec11b40f786fa0bba029cad70156014c053879b07b5029e56f854081232cb40488067039215642e4898f040e267c0af80370d6e1674010810f01ee03ac0018803014e08ca075c5c9045204dc14182ab0e9a1e741ed83e908c200cc5648670814f07242b085c9131e081c4cf815f006e1adc2ce85bf0042043c07580f1026e0a0c15582310e9a1e743e683db08c219c40538618826f333433a83db08ce1e743aa815a81d7077c0e485610ac61a4c2e4898f040e267c01b86b70b7e346c010810f0e7e03aa07bc0110452253c31a85870b160f1c019409180ce17244c78207133e057c01b866b01ee075c0488025145d03de119803d05062bda048c01100ce18ac2e4898f0682072434586b700422344164827501ee0e7c393895300061bfc048893281ef097450d40eb8d6e03ac14180f6815b2ed442d40678b7e251403386f90b7e17244c78207039215844cf815f006e008408780ad100603ae66682370ce619d4055843502b618643da8750815b354c4a140678b7e072434586b70042251c03386ff125a024628484dd13d5008610385c9133e12e435b8d1b145604dc26a859d05be00dc07581c90ac6263c28c828306020f6c0488055038a02b4569802106b507162e48207006e146414180eb038a0f6c3cb879d0e7e1d340248c70838b0a0c0758037015a14fc57b40ad815a2ab209bc4b9026e071426b8258838b04dc11c88f5103e172425c8207156219ac0e2822904b207244cf83e900aa34a404885590ac203ac01982a303ae1d24008835b0f3200841f9845b0b1232e46fe8806847312e411c81c484b317241038ab10d6e0b7c68d81c90b3a267c2b1803b0a320f6c07582a3067508e611c8259078e084c045895908aa2b8c355828d126a06c44bd428d92da022446342598086240431984d902b2243211cc66b04520fa4048803303ae33740084137838a15cc25c822905ea08e41f480910086075c12c86e1026e24c4019848b09b233c46eb862d09ce3a7c45f4259838a08e449983e9008618cc4a984d90916253c25c809103ae071410385c9131e267c4f58341068e039423684e711a212f4008842303ee1a7c5c1899904b20f3468389ef168908e614686e1026e08e2146ca13121508e649884551211071625c828d040e172435b82f5131e267c2df859d01ca03bc1eb892d038a08e470041c5897216fc0e282fc851b13540e282070b921adc16f898f133e346c0e4859d006e03bc07585630a320a0c180828d07b50c063ce8be10e990a362df8d7d05f9071610385c90d6e071426a82df133e346c0e4859d156200dc07780eb0ac61464151874906b61e6402483db046a118401083f8838b172435b828d0552081c0e28d1b156230d41ad428d8b7e251446581c9040e172435b859d0ac61a4c40988e9040e172435b82df060203bc28c86b7040e1a4c18080eb01de0a341a08563011a204c474829f05460aac3a487bb0f320e7c1ed817b09ae327a28ccd29186a32da25cc8450b7e12e2131c2630021145e36484f0855f156c32386bd19fa25ac11283db0f3a1e643bf893d0ce219cc23382ae8a2739b468544fb848220ba278c513105213c441784b7107e1b841ab82e115162bd40088b511c5e31f4308842509f615645a6844489fb13f437a451389e2012c41744f180e2090442386db06da) (ReplayFast.packedGroup 6 0xde4428819d1a160aba148c05d027f0744432410d821e26dc426813f021a219c0ce885b0916136425d80cd138d0436125805d0346236c086413f80ba04fc43386e7179a2192129c2330ce60a041418b74811f23943ac808f013e19dc3c687d508ba0a4209fc10f136e2134125886300ba1744114885f0b9a0de43f386f9033a046c17d885b0916130425d83d709b621542308dcd0486184409f42439556239433b409183ee2874048414b82e60cd20a1c1f5064a203a099c3b717d20b2a07ac1f706e603d2098c24310b504360d186e70da20d0a056cc5504be0b9c6c38a5f058e09d202ec84f0ba2217c02e855b0b7621444328215094e317c3708863015a27fc549884d12fa075c47581dd03ca13c471784bd0c222f242bb83b7093a130c086882701be04c4274813313e202641178252815b218c2e8885f00ba156c2dd88670a5e12cc67e84d9011602b209fce2f10c903ce1df82e10dce1b241bd8441066a10a415c80d1151d03c623084d107f101e61748333066a09740a1813f01460fb415a807904f90176078885f00ba219410a867910c503c602e84b71ce9017602e8865096e085442f85cd10c5017602e82d501e2224c17740f180ba03c4170884c81e3179c42484ab10be07940ee805d0d561a9416a86a90b96213c17487df01e2219c0ce885b18be2a9c26c885881e31f9c428821510c612ac42f844300d615444ff8e2f097a21643088bc90986299c277810d104e0964274885b10aa03cc078846103fa19c431f830480bb179c42484430b96213c428805d109a0f54449814b0956129c431885f137607740f285591c5e317c3088577076e1274261842d0362043455b8826821b066442e810c885b213c4338aa7195607d4121805287ab01744c0884c80bb0174431824b842a21920a5c215112501762f38849043a075c22185cb109e19ac2f9885f0bee224c2aa86e1094e0dec1ea89bb0ab238bc62f84bd0c222f242bb83b7093a01743328aa709b2022c18184e508ea2fc41f188bf092a15c44718141004e092c0a5405d86da298c216805c8bef079442485f7088716b422145f790ca129c42887e71376156471786110aee0edc24e82ef09860b5c59f884d043a17dc41383ff12be25c451645f7864635c22f9c4ab10c9179e11488eb0ba312dc43245cb90ca1b8425385cb14b6110a2e5c4a71029171624386c4888705944264291877a0a42207c48b10790d0e1ae86e70346287438b8b2108960e5a14ec25d0be505962ef85dd10ce067442d40f196ea2b941a180f10886103c0b2405d866e1b8435386a9066a38bc02e88e2845f07f42d18b7506820a72112c5bb0d66191c5c78469044a08146f98a51055608bc309861511b22da440345bf83b21eea2d2cab10f75118e231812f19ee0a0457b414b8a42052a2d0c29f05c2196a2cfcbed0a1a38243c4459786ae02422c9c59310cd03de0f680f68b27038406c80bd0fb503a607481168b2326042c1c04b1175038e2068628804f009c071458189b22a8a0cfc155033d0dce47f81b9150105d624383730b0a00b44e740f381e605d22bac12b115d101e2e58cce84ab101c12a4015802e00522b7c5eb0c3508fe1e4823e802b0054006856d8fba20ca21fc97f135908de21f849c802308dc00842b985720042238c4710021020e0418010865b0cb40084245848a00422b0c7fd0021157e4ea80108013002400845539a6e00422a8c80100210e361c6801080bb017400841cb839600422a7c8c500210ad615a8010832b065400845478fe2004224cc4990021150e39a8010866f0cdc008453f9512004201fc03f0021042608480108a6b2b0400845339cde0042296ca73002109ce13980108a4b2b3400845219666004228dccb90021146629a801089e32edc00844df969e004225ecc7d002112e66688010894f2bcc00844a395a20042250c6cd002109c6138801088db38ac008446b90ee004222fc8ad0021116e6c5801084c30984008444196ca00421fec7a500210fce658801087db27bc00843cb976200421cbc9e700210e265d6801086ff26cc008402b80560042195c32b00210df6580801086f7292c008435b943e004219dc911002101d603a801084df09bc008426b84d6004215bc2b700210c06311801080f701ec008425f84be004213bc277002109e613c801080fb01f4008407980f2004217ec637002109d613a801084fb09f400842c98c3e0042162c2c500210b1e1638010854f06dc14fc99700210a763708332851b0d5c40641918322253a144c3410d8623fa0c8c12d032109ce2b78b6080ef01dc0084239825a233a0f4ca1b036608e4085808d03d213442638259120107a61398a1b036608e40858391072e06ac0bd808d058205e41bc81e908be096449841e985ae01ac548827f0dc20a2447c8867121a259c2ea846119e607ac11886f504b2184449a8671051a07a425084a307ee36545ae8352851b19c43db88070f9e2d7468086528513000c37086f50c22096448084610511096626e8258851317546858671043618fc14e825d84ba0042139ca1b036608e400c89b484b3122c67180d710b20eba11cc6e105ce099452f423784e62dd41a08b37176206cc0138440846b09341278069013108ce144828b16e908c60b18e528393072445c41fb8bda15420e4c1c9098e22bc26888a90986)) (q (ReplayFast.packedGroup 6 0x210c1ba845280bf017c37a43c3867a009c1e183d50dc238bc138805f897a017a138c27101b2038421341b1836200221eac33d01b90f0e19e8373804e0d8613880e101b221c21a1c4210aad0cee01b803915ca1fca197c5631c610ca62ef83e114a50c26330844f07c50bee16285b5010502860508ba712e10a3e131828e85d710c421a857e8413124410442e387860022165c21301160f1c23785e9080229dc1d885570d4e2a0a160c2711a8603842b642bb88220022030c4e900c10ae616781f702ad00460fe85a300210a4623084d10ce2204c11483790236190c1218b5d032e36c44538d8d086e0baa13dc6a515b503ce1b680f284db0d84202405d83ee017212dc3010aa5092e0fb86cb0bca178450e8d07085e11e405184490936147a117cb8b004d01f603e8026842f1234104c2e11bed07ce25f890a83d3139c17184fe83a30744485413d827a009a0e8c10f1352130c0e884b71545079e18f8a1483a3043c4d484c30916242c11b8e2e838f097450e803e833b256422a81210d4e123c2a987e882cb16b44208e2c82b720944b085dd07c5055e0db89788293056c290414387b23202090c3c7042603da05ec06b0462176467940b9921636d4499408f804e0ecc523405f8a0a0052004c9530242254405c805f0012317c4e68963017a009c370854f091a37d41818a4680bf04844a8805f0bae17342e085d5110a251c486808183e217c202fc0090102211c090895112a6017c47c8823011e009c3708c11027f0b5c17884d5031a047400e8c5101ce378475281dd1aaa1cfc3a287c304da1d44053846700b5023e4a981e7011d03e63b78118811f002416b8081108e1354090895112a60bc40eb805f110a234c18d853501f23a9441184b70dea251c3088cb304a6023c098c19716ba0472047c08f11ca2c2207cc6dd0dbe28da06ac1d912f90206040888500bf017c4a381e112fa0022040c9530102035461684830321035625b8947001223e441180f9017a0dd406a802681f3020446989cd021502f600488f910460dd413880268103020405cc05f128d02064a9862706360c9400480b903d20e641a0808111fd02e64a9862718be1cb418d83250ae6002416b84e9017202f45548234817b02e400482f5045e0ba417380df0fb502e6034831b064a16bc19b8083116a1f6c10d8a1b017100264a980090c4e02f2004c0090b06221205ec953096e02f40988846817b251c05e80f88263254c37084bd1c5e141451b848d0012221445d837f03ea035c59d40f9824206444a985cd01f239b45b840f98012254c44288bb14ae234c19e80270dc20cec2a781af00ee382a05ec00912a6221445d80f914ae234c19e80bc81f3251c0048121032217340f281dd021e254c45d806b11f2208c587874b0e7e1e743b880f90986135c2678b9d126a0f6c36783e507c2156c0f940f9928e07940ee895301f202f605e802681f323e44118b0f0e7e1d9400481210322254c442859111a6062c1ff8d5b070e045c61c8283115603e205ecc5f139a038406c80bd11e50026004859281bb0374013410d898a17fa004c953001208544a840099176254c086833d11a614fc1ab80091476211c22087db003630442eb88f9104607846bc82f10d260b642bc857b0e96184430a87950e662abc26a818d04b504362eb895300be251c0f08b7100eb28ec573405f896e254a02ec08b09e60aea015c149004f0174432802b140a009c433402b80ba0744046850f1a91009e02f88270ba2009c475884910be092c43185cd10a21f9c26a82250056216c03a88550bea04bc54a846102ae07f41eb8aef0ce101d624584db1ad900ae3f38851004e212412588630ba2217c02f882709aa0894475806b0b9a1da4015868d0dae2a643c3861502ae03b468883dc8057174442f824b10c61734013884911d61da4288805f104e135402e802b00d60de43f38a391c120ca202fc05d10ca00ac29f884c8057174442f802715aa2122013c24b00ba009c4138019064a2134015831b071a014c1e581b7143614c412e86e713be0cc4220869f05d2271c3ef871d00be056c14c824c80a70d041ae88ff0722365429880e5028500ae02e8027104e006442682290dc20b040e88867033a216c37a82590c220ae419b402780ba174442f802719660b5c426804b10c9009e02e8851004e0d041ae835700a6219c426819d05ae0a2442d84430916136413d86d3027d009e013802a80a7092c431805d0ba208a4035885f0b9a0de442887e706820d741ab88ff10ce2134052819d023602dc5f682d705122dd46ca885b01ca039c245883d10aa11841218615100e0824495402b8496017418d833111ee0974131825f021a21340b286a505d21f7c02981d1068600ac433819d0261014e125805d0662097c0b282e90fbe0434426826304ba135416b810f00ba0de43f3807510b6014c0ce8217159d01d6355885909aa092c43186a500ba0c6c26d8855038e2f2423d84ff0a5614240518cf300ea05ec4cd41c78d4a12f44324165866a1b84432410d8662097418d82e1063e012c47d8308804f043c125805d004e1e84170831f0096372c18d8219061228cc06881c6804f043c02e810d05ce0ba43ef832f0636056c01381c4821b213402e8229021a1a640b2829110ca1bcc71787230c22219c15cc24b10c6174442f85cd00ba) (ReplayFast.packedGroup 6 0x131442280ef099e2df2262c1b7073112ee1a083571a6622e2259c019092d0d6603b807b11fe110443882e902762a32166c3a3073606b447f41e7930222e202cc6cf0032211418f835705c2079c5118dc100b20b34072894f06b23144256c1ad073105de0bb89450786017c42289811172126c44184a981ae0dfc252449b8786359a24ac693077506be26c81ae881712f424d417786f205dc24a84a882ef0de402f84fb078612fc0fa823908161b840bb440b86f2017c27d80d701be1e2a0bbce2f0a5a1104308848d14f20d041db817713020bbc459868f16f6296a0bbc5cd1b3a0bba050c0df02ee1cbc05085dd13e2102c27a44ab87862602254c2150471129e37084bd1be2332c24dc5050e61018626d806106d110863708c5f0dea11fc210449586f219ac2108c5e8923022c23bc6a314ea35ea239c2bb0652099a216c30908590d9e1b084008537220c01088b884ab0a6c04d825500ca0d961b38365014511c62f7846f03ee272a00ac01517a511a6184836308090ec61b086a106a20d2c1d8853888bb0e6c1cf8a1b064d05de20781770e5d113e09e8a8a88970c940d583a28893169c23b4447919e12fc46844438916136419482bb05ba274a1f2cc5f0dea0f9445f8cee886f01dc01343c987920f1c46583b7019e0ce41f4825f086e04944174437886e2342067c0cf131110de03588bd0dea317c3088025119e17342bf857719de07940ee85590d22156c4f888bf0c0e142446384cf059510d646889cd11b909ae013826b06610ace15988d088630db41df442f81c20eca216c36d0801106e1b6858f083510ae12f8183027a0ce2214c4cd15f1106e51d836d001106be2458237154505de0bb841a829328ec2024063827204ec09e82b503061fec031807b0292028c0d784730185109e03e827c83770f8420041538c7e12b41eb4147828e06ea03fc14700fd05160a38144804f054c01341af835e009a0d0c1a1004d01de03b802680f701ec01340e181c2009a0a6c14d004d06b60d68026835706ac01340d981b2009a09cc139004d053e0a78026827704ec01344218df214ba20fc6f90a61106e37c852681371be404d44118df21992004c71d0011101e3898008880b1c5c00444018e2a00221ffc71900110fce22580088347068c004436f86de00221b8c37100110d9e1b3800886cb0d9400443ed8a5200221f5c5e300110d761ae800886c70d8c00443e58e1a00221f0c65d00110f6e32b800887af1324004436d86da00221eac72700110f4638f800886e71c8c00443618bbe00221a8c6e500110d2e371800886531b1c00443098d92002216ec4db13610b6e36d800883871dac0e142cb975e1c42160cda90ec50af635c846885631df416e4297869a2642147c6bf057901ce02f807282871afc0a142718d7e29f2134c4d51d49096e35f840681e3175407840ad83da02b2107c3a7137d07461ab8296803f007c4d041cb89ae2ab20cec3c313d90666375898483171ba4147418385ce072a018c5eb0061036e16780da825b0b14292411380323712079c56704b5031e243847081431774271408589ae074202fc18306c2060c47a881f014204b4042805f0ae60f0c013818b12360024587896312be0bcc177811d0dce22e4165801d05b20c2407982290e75028602f84b7078602840638c8b06e502866ad80a0818f031c0c580a0818f060c44180c7010a060c47a8c310682044c004891b004e03841f94113878602140898387054a30c41a083ff021e1be4160835512c6009a089c0851871031e1e1808500be07c40c18387054a30c41ff86a1152e242c6c680c7069628ea063c8f511ad02a62238008810b017c08784c309ae1354267808503a1017e02f80a1804e060c1b0405f80be060c4a2405f83160f0c1c380c7099e13540c5810f0786028409684bf103e23d402f80090cf6044c177838305b20b6c141834b122e02a4179811503ca2532050c4d50316043c0c1805f014200220c1c10f0dc200d2063c18b021e0f0c1bc8d5b05de0d0414182d50d260b5c179811d1872045c5fd81e103ca02a448c80e50ede0d5448b83a9114a15140b240a1878623d440f80a0810b084c042819c80bf135c0e884cf0986017c0ce84c309ae133c0e88945078623d440f8933091618cc19483d70b760d444a780c7090a2c3c2dc820f0cde355448f8386818f156c2dd881f11ea0f0c035894f030629aa02fc4d703a2133c26183c300d6184402f8085018e23d440f893308b6122c3198329129e13dc1eb8a6b0ab6060e0f081dd03ca12142cd8b0f041e159462987ec818f130c26b81d100be2514042c2fd0602005202fc41f0856084c22383eb0c7500d61ea8e2f00be00d404284c309aa135c26781d107a2106a042c05f13fe0f5402f8e2f078600d4063881311d2257a01ac0851c5e11fc0968611078617345878b711a7a07841c18387006a0a943f6816313fe13546798182806b00dc01a8114810b0664134405f80be0f54717847f025a184424683c3001209c42e68b711a7a021401d833b19fa296c5fd848d0986135c26781d114f221644058659075d02161e18b0f1aaa25c404380850fd909c6717847f06f212a4004805f07aa38bc13880c7102623a424683c3004e246c2618113099e0ac4459841b09ce28221eac241001220c43f18517105a38bc063847f107e)))) (q (q (q (ReplayFast.packedGroup 6 0xb6c1e18375070621ac1a083bf05c20cbc25e8c09066a037c47141a781ba20a2059c0c9034d01d6131807505b6019c01a8237057602cc1e886f28577019c16d82a903260e141a0844101be035c376423785b6037401a407584c6007456a88a300ea07842e982db097a10c41708bd3091a08dc2bc426f80be2342131c88304de234211bc5590ab60d84356414987d60d9a033c14905b6019c0d186f2834b00742e68190829b0ca40d241498292019c0b9814c835308dc651414d8622052403381a3029a0dbc1928a3b0346071c01f833303521a7c13182ba86df068c171c31b06e50aee0d18a3b038e0ccc19882e90289052603381a302920e4c03381a302920d8c1f9839705c505261b7806703460aec1ae83ff0c7e0a6c0a442bb9172043c28483f305760e5c49984cf01de25a41a08388872728ec234414986c205221c4c1a31476157c0e38c3a85c728ec1bd82e286e700ac1cf431586ba06dc0d1831486df019c0d18071036e0d7418ac1f5073e0e5c1f9851e86230d74033430f86ba0e7c1cb83f302910b8e50e839e82a70d245a14101834603ee1ae803e80cf019c21a805f108a10d408082e3003a22e409580dd01f6054c0c840fb86460c2447a881f124e0d0455282e1062203ec25242e3895610d2148c30f0521098e0548404837f1ad435b81348203040413141a78a0a3022080c4350202017c0384101803a10d418a836f047212fc19e8373117204044998153837e0b8c25f83e102a6069c15f890a837f0b8c0df4373963600721b7cd7300ce0aa447a833d124e343c68b8387050e23f2197c36d08810c5618a886d01ba017c414431584de10d2148c0cb014509be24d801c80e301c4422426380ce220a0dfca3b085906ee51d836f0375007600e894483630c7c00c835700d6132450e417383460c7c0a6c31b0abd0406080844282870c24170836d06220c5407281fd028503ae0d681a1014609740a6833080d70c6c18f8398805304e4135401d803a232c014806b078200944a18a4d10fa05dc16d805f107e03ac459830902560b841b6849f066a18140b9841a81d7007425588ca80d70074465817700cf0b6c0d886f280530074465805f01ba20fa00ec44b07821cb44a1808d06e601ac4748813005213540c68c51023a03940338229009622cc001897d01ce24b400e873b037e03ac2078647065d03ae1e08373011a00a42258067009622cc7178611031a13546bb872d128624146b2829080cf0f04046844b0052063426a8373023a011462880e51aee1cb44a189670dc221f40e58905097a019c4598a8b180a0d5c1bd825f04c60e245208393072a12344718a651c5e2164051826f09b6030c49684571451019e06a806680530f041b9808d107e03ac43e80191166000c496844b0e5a250c40986e109ba12f401481b3866e0962014c31b06f2170432382ff06820d3c1a683cb013e06cc50d861104ba00a2075c3c10e5a250c1b9808d0dc214fc459800301d624b425e848b09ba0284651442b85ce10aa225c6e11c5e12f42828a41027a009c0d6891501c227c2213c0c9084d009e09e8437004e23fc1378330878337c428280c9199629021cec31b08950e361b98c5e80cf13540c68c9f11d2204c0e58be1022e3784134890501ca039c496864500ce103a1bbc8071256039c63d43718c7e00841eb4347951a04e405143458d6e2e1218bc1ad01450c4e1cd839d056e2872188c30906da0c5a187ca3b06e20b72065ca3b06de032a17cc3d109050b7609c8334856319ec06e402984f209d4014807e84f7131c664409d86c20f5c1b283b101390996132805f108909962dd86b30ab603fc1f4804309a215cc0bb8883068209942de83d903fa121431f827b095622e213dc309064609ec1898e3b001109960bb89330652207c441812b11720d141e184dd1c4e03f428482b10326099408f42b189a20e1c6798311122d099645c8341068e28ec220425781de039447a82f9040e0ac43cb8933081e0f7c570890a834b0aec2024167877a320a09dc2e1147610ac545813b023f0384438409d87ae0f542004081810222e416b809d1b060bba04ec8b9121608a401788f5103e0de408f809d1089047e03584d106ee063462882690a0614046c6811d01ce1ffc028896b112e2394403820b065e17e44e240cb84ba0cca04ec3250cd60e3420f835d0059020648584d10102024c468805f09522112049c019063e21142288c5081030c2436780b8805f175448585c10bae220c2e68081128900b618d8399023e00b40d580d7094a06cc50d81a505ce09941988a5f0dd60512016c3990736059c05a81ad005a173c06682f70196280c51d8d7b1172107c2328b2d04f900b60d68093001600bc0168db716fe0274422817b09aa045c072825711720c3c51183090d9e107c24e8a2709d9095e11488f5103e0bd411383c082cf0e6404e8845073608a447a881f014606840b5816711720cc416e802d0046095c12685a3078316d42d8894f083e04fc4a242dd87320274051816711ee05ac45c816902da06841cd85cf091e0bdc51d8003083e24cc16e84c112fa01b402181d70b6a095a04ec095013a051c07080d9029a21c41328330823f0e6c1cc8a1d037206dc015844d09ca132445c811f098a25f449981d70916338c290885913a60f0403f44c985c2086473c8dc0898b) (ReplayFast.packedGroup 6 0x176002805d00be090202ec05d11a201c446087f7117a0014358801d001e173404284a70dc238bc308840b035e123446381a9158a11d42728303066e2e8409e88e30282006c15a8b6d03ba036c451837b0476028a06dc25301b5017618d807100ba1cac043842b06fa01f46bd40999af60d62043c0d9023d017600286b1003a003c2e6808503620cec18d872b11ea242c45c82d712fa05f465981dd00ba026406d80870c960a5c129834d1be618546998a1108ae24cc28484d90a45036e0be897300a2042a04cc17b143a047408b827f0459017647a8005003a17343358099171e07f42ad8085121622e41dd820d041625f44b981d719ad00fe06c803e801f064425f800502ee111c44182b9097e07dc1a48845157e22e416b800f00ba036c4998acf068a0d040fe8091038e08aa06dc5b509b216040fb840d0e49017600e84bf108a22e400286b11216021416b88f50ab6017449980ef07b209c456786fd095d017616b801d196607dc1a4897d0512075c0e381af04e9003e25f8abf117207dc1a4800508de03ec04585ef01b611c422d846505920174275851d013606e42738299052a24cc083846b001e102403f8249038904d600286d503f102ce37986df01661bda088c1ad07220436051825d0661042e3ad87490e7e1dcc10882de80c321ac03088ae81f707dc01582be81d724c421e890880e722f43fb807309f5034626480be81971ac416b80d5156606d205ac36306120c6c51d8a2305c21e84545839902d2106c27c80d10289024e403875b0f1e320a03ac185032e14ec0d34067829e0cc201fc0e110a500d61ea834900e900561ae8a3b04520f541a4837108ba100434f80ca802303742294005802a019c00e814b103e001400885d303c200d426a818d024900d6114884514762b5445c830906420a342d040118296220c002801d11ea207c00a80670022135401a81d714760d7401f83d5129e04fc049403f821e220c18d88f5103e0e6c1cf831f117204fc6f0819112660ca4202816d07da051c22d80b504f900d64be8092802300540a58883108a00d40eb803f07aa004418d81348023052c00a801911720c9418d8011046900fe441810b108900ee2d78954806b052c00a84b31105001600e814b002a00d4002813b117100166bc88f5103e0de458d8ab301aa001201ac14b01ba211403384d5002a220c01a88b906c60c7c035817b034206b454d8baa806b00740a5806701ba211401d801507aa06944a788f5103e0b5c659803f006a118426a82d7196625f413480eb02322b946ca84d3050e0702075c1dd01de039c6aa873f0f861e5c05383df02220fda01ac4d5121603045728d95050e045c0cb8034807f052c00e80dd108a019c26a803b05ae32cc00a83d5034a253c441831b11ea207c1bc855b12d600fc1f4809912fa075c0ee8165032e1eec08c8cd915c900fe2ad896b05ae32cc01f81dd09aa05940cb87bb006900fe16b8cb31a7229ac4f98615067e0ef43c98782807700540a5888306360374422806709aa007403a831f007e0d8401d894f01f605ec0d081ad0716028c0a483eb04361a841ff83050a1216cc721403b86c2220c18d803a807f0c6c03a831f11720b5c42288f519660434075803e82cb045c07387bb0e8204c423381eb1279003e0078d3282970e3400a409391720c24049413586ba0f2c50d83eb053904966bc8c3d05e2327c557869305b23a1a086c3410d860d9207cc3490075030607280ef081e24ca05fc1a1062d01d61cd83a3035a0d92034c35d14760c2418f8dc115160b8409c834713c212b201dc3d514760d740dd839f080a05b418b403589aa09a407c4015817e0aec00a80bf00ea019c00e80c1006a01a201bc01f0aed00d601a83c303260e1c15682a507060b6c1a085cd0452110437a82590c2215d469e8b71098e07940ee8b0f12ce25942b2810d006e00ec19d82e1061a1812086cd3d0e9633ec495879519e6059a01ac2db0069030600a806700d200740c9885d0d6e0bd41e182d70676357c65d83750eb6104c20a87a716ed01a605f8237002b02fc00a8c15032211fc16d86f0802b02fc16d80670cd601a40878125021a228c184832f0862030425e801507ce0822086c14b003a019c03488bd0fee043403a412580ce01a426a810f00ea00740a58125114604d4628414b817e0b6c37a8cef027a0f9419a80e1019d04d607282e106da0592092c8bd0fee0436114813e80d319ac05f807500ce00744178135093e049403488a301830c2416d82e106da052c20d40698b9a127c0838229037e19ac45e87f705b612f408688c109d201a4736855b14d615dc0eb83b7080629e424080c109722f4a086c2d70ab6131c2e6828f021a09c472883bb07721904105841911861b6434b4125905e0cdc0924135905e01d411488c7026a01d426e848b017e216416d84bd05ae13742458329045206fc092818308822bfc1f68341087d02fe468805f11a201d41148067003a207c4228263032212ac45c832302560f0c05f85bb030e242c2dc81d70489061e2ad881f04ca09c41c18381050a066c0c38916817f04ac24f832306120f5c05f821d05f6240c4384263908a098c25488b884c723d440f837501ba21120d3c2ed0ced01d603a886d00be098c0d382bb85f206420d3c07510da20a413181a700ce064c00e87eb10de)) (q (ReplayFast.packedGroup 6 0xa600e803d105a2b540078005003a00f402486e10de6009442181a5105a000c01484fd055d00a60078005007a012437086f3004a210c0d2882d000620ec3f18001087a20d423080bd14e22b9c0078461000a000c3388029048500f60248001001e001400e84d506761b8410a803715aa2abc45b8225007900de000800f042a069426a818d023a0cec00e819112ce014457380610262156c01b4051801e00040c6800509aa259c6bb846119e6014428a8d1105a101860078001031a135410a819112ce069408e833b003a2b9c0988b6d0196007c0ee81e519060182024c845001e0014358801d0002063426a881f11722b5416b888305e2045c6bb8cb30636039c02485cd12ce0222024c001001e063426a8005022e039c00e82d71966207c17881dd0e8a1cfc6bb8de10ec21d040eb811d15aa220c358894f0126156c2dd86970eba1b540244093808a207c2da80c104a2242c0fe8051106e2dd2024c0490a0630742bb4049801e1354000818d000a35dc3e4879f1d5100f600784d5000a1ac400e8001031a35dc6188c9f007a22dc4548967087a22bc28883dd01d215043218907125619b410781db0af900f600784d5000a0074000818d1aee30c464f85d30006046c075815d12ce00f43098b0d012500f6403837703fe2ac2014c643005100e623183f88003000400280390002017c285403981ba13ea008c00502ee2342000c001075a0e9c00e80110fa206940f7401191ea0006008801d00021f440d281e11cda0122014cb5d01e1004600080111c5e18443e881a501920122008c03d003a00442e981e1009100460008029007a0014358801d0022003c2e6833b06f2012407a81d703ba07940cb8185016e094c01c810a80c3003c26a80050d6222a40308511079e230c16540f5803a004400080290b9a0cec02481d7019602de435831b016d032e00e81e503ba003c26a85cd04a60592024cb6d003900f6736800080531f440c8400180220de40078005003a1ac426a881f0092174c0f08001162200a41128bf713e610e401e84170dae143430b87b5038500f600e8bf70ab635e40078005021e1dac3e4864d0b32323c102820105821d2407a87408053003c00e80490ba6004401e84d5000a07840008b11103e1ac417a8379019600a436b82930b3d032e00e85d3001e135400282eb0a7a09ec28489330e5e242c02a83b907f100a600e80490ba6004400281e100021ac41bc810f019615742bc86110bf21c041a08028821f007434781351319032e3db800f003a174c26a80051622207c358876b0386201c2848511190a24cc380872f050633dc4854001807a0124008881f05ea032c00e8005001e07842e985a91af213542838a170f7a157436a87670af217e44d78c8f0a2a14dc000848881970074002800f0092174c3588bed068200a43088c3c805301f40338029010e097c13c4049802200f408780cb11050006000804918e503d624a8cb281a303643ec40cb863e0d5c068806a807b00440078005003a1ac426a881f11720b5c65980f50ba607846bc80cb18f6095c01e40f591060c6c03e837d010d019e0d081ad072e23fc051825d00ce09e2078c00f08c2134400e83f701e20f7c1dc843a81b70e74335841e819f038406c8832819b0b5c58b801c8193075c17083570dc2012c1df82dd089e0e5c2138c08816f109c37084b917de04f43798e2f004e06840884099809620a2014c029072d01f603e809881671b841bd40b1858e0e5c09c88ff04d50246192831b07960d0447f82e516e902360db80190642220c046836a80770c6c01d4089803a07740028d550e7e24ac49e8643016e2cc433880b1106d00e6002801d0ab6191c4b5809e801f003c01c800502ee234402ec689003900e601c800f003a0784153872b092d014e374818280270aac009404791ea242c45c805502ba25ca01cc039008e02244a7805306ae0244248837a80a7011c0078229064e014a01cc04700e2003c031801d03c204bc01c805d05e1018e0f9890880bb00742e981e10d2615ec1d38cf7025e072c1dd8281167e1dea029c01d15aa03d445b404780e2014c02e82f507d2007400780051af207842e986b106f20224178881f0d1e1a4c16c84450af6185457e804703c60a8c33787010dfe058c3c4405d80a6007400780891469014e00e800f03c201c402982f500ba02141bc872b1216207c67b805505460aac08e819f02310176042801d001e07846d08d7905e2312434982d900ba1cac485405d83c2174c67b8a9d03960eec15188ab02aa2532029c00f003a2b5439588b8801f0014007805302ee21b2029c00f11060234059400f801e0174031800500a605dc46880d7096a037c3fd80dd000a38bc067825f08820dfc064833902e20ad4709837d012a01fa031c05d01b600140bb88d1096a022c7178cef091a29e411f83c900c603342e740db836201c4007801d0b9a00141bc805d0116022440f88f511720b5c65980db0ab6191c4b5828901f60d3c04f8611165a022418d827504be11b4438849105ed03ee69982ff1265036e002801d00ba022447a881f0d620c6c2d780c1066e36541a7834d010e2b940fe82d7196625f40eb81dd04a2042c02281890229017602e80db000a07d40bb88d11c5e33bc24681a881b7003c02e8053803206dc18d866b0796055c04680531171) (ReplayFast.packedGroup 6 0x764695899517c2008414587ba808f1a84354804b1c3d00de18f804f006e0c6c0a480a1049e028c6e983b504321a6c0814041806e00ec0a480a30282032c02c869b0d421aa40088e1e805f018402d85b71a8d003605b800c805301f413e4027821202c41cc88ff00ee0cac21b401383ee054a008c13d004e06b40d088ff0219000e09c801100060d8408882e1042e28ec356801301e60514044800c803b022404b8c4e8023000c45c804106c222e416b801102220bc40eb802914760d7422081990949005e0d1830e8007005c0018011103e23d446881310562220a00bc0030b420042001c8f50005004e24683b3014e087c09f8273002d004609c8845002216b408880130112025c10b8c4e8027017c46887a1110616b4088812d12162a7407282e1042e0d5c1df831d018207f4110805a8023004409c88f4802304e4009801111722cb4422805f11a2068c00e801b864e0d741894011908a004c02380571216017c46888b906c200444a7802f08c2014c4418a9500aa006a008c3d507ae048c00840578e72042a009c139002500f601e8190803b0d840888115013a00744f8802480a7051c0998134808f130c4ae83691731000e00188b9008312ac4684013800609bc27d4003802622e4596800303ea044406f80d7021e12940a88d7b04be0b9c220871b03a900a60148c4f0182055a014c111003a025c079805b00a621c404b82e90051000e00189330916177406b84a5014e35ec02b401d812a032c0604013803a22e459688b9108a253c08580850026021c020888301aa2acc02340418222045404e8147026a21c407480eb05d20664471860711ee12ec49940138216242c4a7802f108a06f4020888302ba2acc056861100261eec54e40418016045418d80cb022a056c2a18d31082100e620f82cc803b0de4088866b008203dc024812501da01840eb801d076e22e440f88451216220c04285db00aa046c01c41578112016a000cd2300010556464800082a32a0c00040f381e60002056c0ad000104ce0998000829f15bc000414b82ea0002071c0e3000104860908000829307c400040d39ce60002002c00501a504de09b8000818f031c0004147832a00020a2c553000105062518000827f07b4000413b83a6000209cc4b7000104d62a38000815f02bc000405780ae0002018c031000104c60a88000825f0cb4000404f809e0002096c5ab000104962e2800082471584000411f8426000208cc1230001045e0fd8000822b16c40004111860e0002087c4990001042e2f8800081ef10cc00040418082000207acb73000103c607b800081db128400040eb9b0e0002074c5330001039e0968000819b315400040cb8a360002064c519000103066838000817b108c00040b788be0002059cde7000102a61308000814f0ff400040a393fa0002050c7ab0001027653f800081330d6c00040978602000204ac5890001024e2f4800081130bf40004073879a0002035c3d3000101862c2800080bb161c000405b8b16000202cc58d000101462b480008097159c0004049890e000201ec5eb000100ee1e38000806f17b4000402d93060002014c001060e154c056818b1b0e0ecc25886ac804b0d44054848d048d007e1a58016803b00040fb8041090e0d24125867c803731ac00d842907be2f143cc81970f86029a00dc203054635ba008c001060e01041a1836107ae0f5404e83b10ad614e4203809505a6112411183e307da2702007c455000100162b980018036004445e8001003a23d410a804b11e221bc0f08da08003006c00888bd075a0e9c1d48005003a0004418801f10de003c47a8cfd02f223c200fc5d3194d003e00d8011114a00044188005001e000c0d988e08003006c0088005001e229400188e1074e0ea400e800109aa314447a80e5042a23c40d28cfd081e377446a401b82ee0012008c01b004a004200dc01f003600a429f8e250642003c00289330d76242c274829f143611dc1bd40298036168400fc01f11a2009600784210009007e00d800f003a007c2e9833b004a07240168029115d00b600286b1001e00740f085d30a221da4178868f0d2a297470483ef0f1100a600e81e1091613746b64025819a007e00d8005003a009400f886b06360c940bc8191005a2e3c0fe8029046900b600780050d6207240bc81a50fe6000401688a9030206cc457402d807600a606b84de803f006c012800f000a0074001801f0b7608540c88513055d007e002800f0006006c01286e1005212f443c84dd003e2a8a014c01b000a003c0d98003066e0fd2012c8b911060c9418d84b303ae29ec04883910059007e00780a10009006e000800f000a009400d80730842360a00dc00f0052006c26a815912b9006e01486e1097a017401486e1013200740078005000206346188d77023a0d5c02580b3042a2a2c1df8441181206940c8814111c6259c02880a300362b9c052805b003e1d4464187b68053003c01484d5108900a6007801d0002207c422818d0052220c2e981e1024900a60008005001e0d5c422801d0d6231440c6881f063e01643d0806b03a224cc2dd816b028e025c28880ed014a19343278318804b00040078005003a009427d88a300e6360c56a86e1006d00960078005003a012401e86e1105a1bcc00180251076210c0d2802909a220d421e8ad5055d))) (q (q (ReplayFast.packedGroup 6 0x2a740728357025e073426086d3071d002e00180550c8e346c1ec82c3005234146f7854b1a410026000800f00c61cac4a7807103ee08a40e5817b0b2e004a003c001001a000439588830006003c004849f1352001c35980010e561704323807112160f644ed8bbf0b3a0394077834103fa395c45c40078002003c004849f1352002c003400980020024006c1b70e56023444188b902920242004c00100120de4002400980021cac44180030636052400680010e5600242e08647001e010c1bc84d90916054440f8845010a35ec0d888b901f60d340be8341013e1104308827d00f221c40598938801b00043958883001e0c6c001804309b2122c0a88859011e02a45ca84e704ce387434c81e88013000c000819103ee01241a4800d036e004443c803d02920064192867d00120e82008c1b7032207dc25f84e11106000c1a48049001e010c01e80c9018e052400c83250cfa020c07e83a1049e09541d7848b0c12073a006c00303220d2400081f7001e010c0068085135220a401e80c70292038c133814f09ce1092005c00b0005003600180070002002e0c884bf001a171c4418003069201240fb803d0192039c0a4867d01c60edc22b847907f2011404c8251063e168c14c822704ee002c03f400d897e00ba003c191069200040fb802b000e0dcc1ab80128013053c12a400783ee039c23c803d073a0b8c1af801c8003009c1c68009004e001c0168007001e00ec001800f0002001c33580330012009c335800306120d8c0078a3b05c208bc0e6837b077e110401f82dd0522003408280bf072e01dc037841d08f6030a003c009000219ac013831f016a002400c80068013009c1c68001004e0de40048011067600bc00188b90536220c3248035000500460078057002900260008027001e0de45cc833b001200bc2308011000620b44148d03006b081c6fc8b290a920102008c0030b82003c43f800911720a6c4418649040e37e455980d50b4900260078057006a114c00184610636052411485c1067619ac007837900120d9405281ad00ee09f430880890cee124c01c847b11ca030c0c281611345002619d8009147600dc044809700222fba004c00308c208a42e08379147600dc30883fb04a619c431f80390a1208c400488e50d3e02941484039800611842e08cf300ea14f201bc4410636052413e807900f605541d7805a806b0d7418d800f147600d4044809700222ffa01ac441029209f403c807b0f950056001831b02920c940d583cb06ca019403b824d0b460712000c001004e0e32000c0270002005400c802d8642014a00ac94f004e000401688b9002a220a016c00307aa003c192803d059e00b405d83e1143500b600183d5001e0c9401e82cf074202ec1ed82548003253c0078035004e000448583d500720124007831f007a0524073802d028211f201ac02700020c2407c81908003003c013802f006a06441ea83490002220c557801510590006024803d0292039c0a0867d00ba11f41f08001133900d6013894f006a0c9c01e801c805f003c485402980061534348825a804f04e401380590052014401380030d72191c00785c31a362e643358033103e242c42280b91106012c5578611006e00ba028c02700a20166001800f0642010c6b4890b0d7624ca028c94f0052003c01d8027005201240288059001e13b402480e1015a023a02cc049005e0124056402f801e0384367845301b21f2c1d78155153a015401782e106ae2ff2028c0ad01c2034201bc051027e0172014c029006d015e0408002806f003c0138019063e064401e82cf0226000c0a480c9013201240a7806b00da026c4eb4027827200dc01380570006003c19d88f5121622e414d888309a2191c3278b2901be1bf41a7868712fa02f43a480ad1bfe0314438405781ba009e01b8027001e00ee4858039908a2abc4414027864e009c15b8349017e107c0844027807201240338026806f015c01d8037007a0c940c882cf00b1015e01b80db00ae00da02cc0030092052413a85a3049d015e0c882cf007a06ac1928379129616541a08b7503fa05241274037806e00a6014803b8006003c04040298006003c18d81491216342c3088028806f064401e80370006003c5cc80490192052447a890b1172211402e806b05ae063435081551b1a0a2403c4037807a064400ec003059e003c02480c9029209f4035827500ee168c0368250801f04e40078037026e047c090801d028a035c4384023854e0a6a010c1a314760d740a68933108a06c408088b902f62b1a007c003001e041c01b80210116047c01d813b091e173c0118403078a03cc5ca4037806e13a401d811901be034c07883b280a7000c1b1830914762032027c03b0126052a01bc00f00422114499895d031a00dc441804f18a20474072804506ae014c001830914760732029c003007623d440f85110a82115c15e826d0126253a01bc0211bc200dc45c404f800622e426a88f511060a6c6fc823312fa2acc5f085be8043008401d808b024210bc24e402181ba0082003c35700d20c7c26480bf000e0eac20f404182be0d4a010c02100760104043404b80060af45284041845e03c201fc003151605bc0e64021807600842618ce312b90086020803b004204fc07880110199008606780030d66038401f80d905ae25f41d287d903be) (ReplayFast.packedGroup 4 0x22e4002800903ea05441848025003e02ba005c0030b921acc17782d50d2636a4179867b03ae02ac00583a4801f00040028009047212fc595400d827200040028003001a170459588831172045c007812b0646132c11e8142801b220c000800504720374003833d01ae129401881e68017097c0fe80f480130024006800b149a001a006c001000a000c008823900161acc027800903260f0c1c383830542003410a800500060f0c0c98043103e23d4485830b1976058c0af88b91ad234bc499401180020aca005c139000a000c00580091106045c040400b800208e410a8003000a000411c804f008602f4441890b007a031c064814909a201740398047001624cc26e8458801f001409488a8801b1344093400b80060f642e38049007a0b140648149076e01741f8855908ae33ac138400981ba001609c80051089001e000813911a1001613780018002001418a8005000201c400381730612003c1c6890b0012220a003c001001e001400381a3071a008400d4009839605ec00b40078006010c23989a8800b000400380050006002432382290e56008a004c72b129e0d240fb872b036e002415388b88013013400140058006001c1148001001e002433580330006003c03880850b92191c11486b300860de4395881f12160a6c00580050d9e)) (q (ReplayFast.packedGroup 1 0x5fc0c78da9033a03fc1aa86471a3619ea000c0050002002411c800701ba037c06b800d097e0cf40058049001e055417782d505e6075c087805b075e) (ReplayFast.packedGroup 0 0x500061acc00380dd001a172400082a907860bbc4c083870d26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470910 : (runProg 6 (evenMask 217) (s2470910,get4 s2470910 0) p2470910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h26 h28 h58 h60 h62 h64 h74 h93 h94 h106 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470910 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,Z1865,(R u101 Z2729 101)⟩,⟨⟨(R Z296 u69 69),Z3995,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1135 7),Z2061,Z2910⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,(R (R Z1365 u28 28) u155 155),Z2333,(R (R Z3233 u64 64) u191 191)⟩,⟨Z762,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2573,Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3936 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R u101 Z1892 101),Z2784⟩,⟨⟨(R u71 Z332 71),(R Z4016 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,Z2181,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z574 74),Z4125,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1426,Z2412,Z3293⟩,⟨Z787,Z1657,Z2621,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R u101 Z1941 101),Z2807⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,Z2222,(R u57 Z3014 57)⟩,⟨⟨(R u93 Z641 93),Z4153,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1553,(R (R Z2460 u64 64) u176 176),Z3321⟩,⟨(R u1 Z819 1),(R u106 Z1749 106),(R u60 Z2652 60),Z3749⟩⟩,⟨⟨⟨Z182,Z3975,Z182,Z182⟩,Z1056,Z2028,Z2850⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4087,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,(R u121 (R u93 Z1274 93) 121),Z2256,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z723 7),Z1585,(R u57 Z2499 57),Z3388⟩,⟨(R u26 Z879 26),Z1799,Z2677,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1869,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z306 7),(R Z4002 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1148 7),(R Z2086 u42 42),(R u57 Z2922 57)⟩,⟨⟨Z540,Z4110,Z540,Z540⟩,Z1378,Z2382,Z3244⟩,⟨Z769,Z1637,(R Z2591 u122 122),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,(R u101 Z1899 101),Z2791⟩,⟨⟨(R u7 Z340 7),Z4038,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1200,(R Z2191 u171 171),(R u121 Z2943 121)⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,(R (R Z1446 u90 90) u124 124),Z2420,Z3300⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2636,Z3670⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,Z1010,(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨(R u1 Z402 1),Z4072,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1223,Z2230,(R u121 Z3038 121)⟩,⟨⟨Z668,Z4158,Z668,Z668⟩,Z1562,Z2478,Z3325⟩,⟨(R u65 Z843 65),(R u106 Z1753 106),(R u60 Z2656 60),Z3810⟩⟩,⟨⟨⟨Z187,(R Z3980 u22 22),Z187,Z187⟩,(R Z1072 u69 69),Z2033,Z2858⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,(R u121 (R u93 Z1280 93) 121),(R u106 Z2264 106),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z736 71),(R u93 Z1590 93),(R u121 Z2523 121),Z3427⟩,⟨Z891,Z1818,Z2685,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u37 Z1879 37),Z2753⟩,⟨⟨(R u71 Z319 71),(R Z4006 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z551,Z4117,Z551,Z551⟩,Z1387,Z2388,Z3253⟩,⟨Z773,Z1642,Z2601,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3946,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u37 Z1906 37),Z2795⟩,⟨⟨(R u7 Z344 7),Z4043,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1205 u22 22),Z2202,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u74 Z587 74),Z4143,(R u74 Z587 74),(R u74 Z587 74)⟩,(R (R u93 Z1494 93) u94 94),Z2432,Z3310⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),Z2644,Z3696⟩⟩,⟨⟨⟨Z159,Z3966,Z159,Z159⟩,Z1019,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨(R u65 Z424 65),(R Z4077 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1227,(R u60 Z2240 60),(R Z3050 u124 124)⟩,⟨⟨(R u74 Z683 74),Z4164,(R u74 Z683 74),(R u74 Z683 74)⟩,(R Z1574 u29 29),(R Z2484 u110 110),Z3352⟩,⟨(R u65 Z853 65),Z1757,(R u60 Z2661 60),Z3821⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3986,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1121,Z2052,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z509,Z4095,Z509,Z509⟩,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z745 71),(R u93 Z1595 93),Z2537,Z3500⟩,⟨Z903,(R Z1839 u164 164),(R Z2694 u124 124),(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,(R u37 (R Z1888 u5 5) 37),(R (R Z2778 u22 22) u62 62)⟩,⟨⟨(R u71 Z327 71),(R Z4011 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),(R u106 (R u74 Z2152 74) 106),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4121,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,Z1391,Z2401,Z3261⟩,⟨Z777,(R Z1653 u94 94),(R Z2616 u179 179),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1911 37),Z2799⟩,⟨⟨(R u71 Z366 71),(R Z4048 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,Z2218,(R u57 Z3010 57)⟩,⟨⟨(R u93 Z628 93),Z4148,(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R u93 Z1498 93) u94 94),Z2444,(R Z3316 u124 124)⟩,⟨Z804,Z1724,Z2648,Z3742⟩⟩,⟨⟨⟨Z163,Z3970,Z163,Z163⟩,Z1023,Z2022,Z2837⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4081,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,(R u57 (R u26 Z1244 26) 57),(R u106 Z2250 106),(R (R Z3129 u29 29) u62 62)⟩,⟨(R u7 Z714 7),(R u93 Z1581 93),Z2488,Z3382⟩,⟨(R u26 Z866 26),Z1773,Z2666,Z3854⟩⟩,⟨⟨⟨Z289,Z3991,Z289,Z289⟩,(R Z1126 u94 94),Z2057,Z2887⟩,⟨⟨Z519,Z4101,Z519,Z519⟩,Z1358,(R u101 Z2317 101),Z3211⟩,⟨(R u71 Z751 71),Z1606,(R (R Z2563 u58 58) u178 178),Z3545⟩,⟨(R Z914 u90 90),(R Z1844 u164 164),(R u37 Z2703 37),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3917,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,Z1866,(R u101 Z2732 101)⟩,⟨⟨(R Z298 u69 69),(R Z3997 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1137 7),Z2064,Z2911⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,(R (R Z1366 u28 28) u155 155),Z2344,(R (R Z3234 u64 64) u191 191)⟩,⟨Z764,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2579,Z3603⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3937,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z964,(R u101 Z1895 101),Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4035,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1189,Z2183,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z575 74),(R Z4128 u62 62),(R u74 Z575 74),(R u74 Z575 74)⟩,Z1428,Z2414,Z3294⟩,⟨Z788,(R Z1658 u94 94),Z2625,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,(R Z1957 u110 110),Z2808⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,Z1220,Z2223,(R u57 Z3015 57)⟩,⟨⟨(R u93 Z644 93),Z4154,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1558,(R (R Z2461 u64 64) u176 176),Z3322⟩,⟨(R u1 Z821 1),Z1750,Z2653,Z3753⟩⟩,⟨⟨⟨Z183,Z3976,Z183,Z183⟩,(R u93 Z1058 93),Z2029,Z2855⟩,⟨⟨(R (R u74 Z487 74) u90 90),Z4088,(R (R u74 Z487 74) u90 90),(R (R u74 Z487 74) u90 90)⟩,(R u121 Z1276 121),Z2258,(R u121 Z3142 121)⟩,⟨(R u7 Z725 7),Z1586,(R u57 Z2503 57),Z3390⟩,⟨Z880,Z1813,Z2679,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1870,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z315 7),(R Z4003 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1149 7),(R u121 (R u106 Z2093 106) 121),(R u57 Z2923 57)⟩,⟨⟨Z541,(R Z4112 u62 62),Z541,Z541⟩,Z1381,Z2383,Z3245⟩,⟨Z770,Z1638,(R Z2592 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3941 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R u101 Z1901 101),Z2792⟩,⟨⟨(R u7 Z341 7),Z4039,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1201,(R Z2193 u171 171),(R u121 Z2944 121)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R u93 Z1487 93),Z2421,Z3304⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),Z2641,Z3689⟩⟩,⟨⟨⟨Z156,(R Z3961 u22 22),Z156,Z156⟩,Z1014,(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4073,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1224,(R u60 Z2231 60),(R u121 Z3039 121)⟩,⟨⟨(R (R Z674 u10 10) u142 142),(R Z4160 u62 62),(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,Z1563,Z2480,Z3327⟩,⟨(R u65 Z847 65),Z1754,Z2657,Z3811⟩⟩,⟨⟨⟨Z188,Z3982,Z188,Z188⟩,Z1105,Z2034,Z2859⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R u26 Z1293 26),Z2267,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z739 71),(R u93 Z1591 93),(R u121 Z2525 121),Z3469⟩,⟨Z894,Z1819,Z2686,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,(R u37 Z1882 37),Z2754⟩,⟨⟨(R u71 Z320 71),(R Z4007 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z553,Z4118,Z553,Z553⟩,Z1388,Z2389,Z3258⟩,⟨Z774,Z1650,Z2606,Z3639⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1907 37),Z2796⟩,⟨⟨(R u71 Z361 71),Z4044,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1206 u22 22),Z2203,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u74 Z588 74),(R Z4145 u62 62),(R u74 Z588 74),(R u74 Z588 74)⟩,(R (R u93 Z1495 93) u94 94),Z2434,(R Z3311 u124 124)⟩,⟨Z801,(R u101 (R u65 Z1703 65) 101),Z2645,Z3701⟩⟩,⟨⟨⟨Z160,Z3967,Z160,Z160⟩,Z1020,(R u101 (R u71 Z1999 71) 101),Z2832⟩,⟨⟨(R u65 Z427 65),Z4078,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1228,Z2241,Z3105⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4167 u62 62),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R Z1577 u29 29),(R Z2485 u110 110),Z3353⟩,⟨(R u65 Z856 65),(R u106 Z1758 106),(R u60 Z2662 60),Z3823⟩⟩,⟨⟨⟨Z284,Z3987,Z284,Z284⟩,(R Z1123 u94 94),Z2054,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),(R u37 Z2290 37),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z746 71),Z1597,Z2541,Z3501⟩,⟨Z906,(R Z1840 u164 164),(R Z2698 u124 124),Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,Z950,(R u101 Z1889 101),Z2780⟩,⟨⟨(R u71 Z328 71),(R Z4012 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),(R u106 (R u74 Z2158 74) 106),(R u121 Z2936 121)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4122,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1392,Z2408,Z3262⟩,⟨Z778,(R Z1654 u94 94),(R Z2618 u179 179),Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R u37 Z1913 37),Z2800⟩,⟨⟨(R u71 Z367 71),Z4049,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,Z2219,(R u57 Z3011 57)⟩,⟨⟨(R u93 Z631 93),Z4149,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u93 Z1499 93),Z2450,Z3317⟩,⟨Z806,Z1728,(R u60 Z2649 60),Z3743⟩⟩,⟨⟨⟨Z164,Z3972,Z164,Z164⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2023,Z2839⟩,⟨⟨(R u74 Z477 74),Z4082,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u57 (R u26 Z1245 26) 57),(R u106 Z2251 106),(R u121 Z3132 121)⟩,⟨(R u7 Z716 7),(R u93 Z1582 93),(R u57 Z2490 57),Z3384⟩,⟨Z868,Z1787,(R u60 Z2667 60),Z3866⟩⟩,⟨⟨⟨Z290,Z3992,Z290,Z290⟩,(R Z1127 u94 94),Z2058,Z2896⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2320 101),Z3226⟩,⟨Z758,Z1608,(R (R Z2565 u58 58) u178 178),Z3547⟩,⟨(R Z915 u90 90),Z1845,(R u37 Z2712 37),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3918,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,Z1867,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z304 7),Z3998,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨⟨Z535,Z4108,Z535,Z535⟩,Z1373,(R (R Z2350 u42 42) u62 62),(R (R Z3235 u64 64) u191 191)⟩,⟨Z765,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3604⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,Z966,(R u101 Z1896 101),Z2788⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,Z1191,Z2185,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z576 74),(R Z4129 u62 62),(R u74 Z576 74),(R u74 Z576 74)⟩,Z1437,Z2415,Z3298⟩,⟨Z790,Z1659,Z2626,Z3666⟩⟩,⟨⟨⟨Z141,(R Z3958 u62 62),Z141,Z141⟩,Z1008,Z1958,Z2810⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,Z1221,Z2228,(R u121 Z3036 121)⟩,⟨⟨(R Z647 u69 69),(R Z4156 u62 62),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1559,Z2467,Z3323⟩,⟨(R Z833 u145 145),Z1751,Z2654,Z3754⟩⟩,⟨⟨⟨Z184,(R Z3978 u62 62),Z184,Z184⟩,(R u93 Z1060 93),Z2030,Z2856⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,(R u121 Z1277 121),(R u106 Z2260 106),(R u121 Z3143 121)⟩,⟨(R Z728 u143 143),Z1588,(R u121 Z2516 121),Z3424⟩,⟨(R u26 Z884 26),Z1814,Z2680,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R u37 Z1873 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z316 7),(R Z4004 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),(R u121 (R u106 Z2096 106) 121),(R u57 Z2924 57)⟩,⟨⟨Z545,Z4113,Z545,Z545⟩,Z1384,Z2385,Z3247⟩,⟨Z771,Z1639,(R Z2593 u122 122),Z3632⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3943,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z973,(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨(R u7 Z342 7),Z4040,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1202,(R Z2194 u171 171),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z582,Z4141,Z582,Z582⟩,(R u93 Z1489 93),Z2427,Z3305⟩,⟨Z798,(R u37 (R u1 Z1678 1) 37),Z2642,Z3690⟩⟩,⟨⟨⟨Z157,Z3963,Z157,Z157⟩,Z1017,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4074,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1225,Z2232,(R u121 Z3040 121)⟩,⟨⟨(R u74 Z679 74),Z4161,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1571,(R Z2482 u110 110),Z3328⟩,⟨(R u65 Z849 65),(R u106 Z1755 106),(R u60 Z2658 60),Z3817⟩⟩,⟨⟨⟨Z189,Z3984,Z189,Z189⟩,Z1106,Z2048,Z2862⟩,⟨⟨Z500,Z4093,Z500,Z500⟩,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2274 u124 124),Z3186⟩,⟨(R u71 Z740 71),(R u93 Z1592 93),(R u121 Z2529 121),Z3488⟩,⟨Z897,Z1825,Z2689,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u37 Z1883 37),Z2765⟩,⟨⟨(R u71 Z321 71),(R Z4009 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4119,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,Z1389,Z2392,Z3259⟩,⟨Z775,Z1651,Z2613,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1908 37),Z2797⟩,⟨⟨(R u71 Z362 71),Z4045,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,Z2214,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z597,Z4146,Z597,Z597⟩,(R (R u93 Z1496 93) u94 94),Z2435,(R Z3312 u124 124)⟩,⟨Z802,(R u101 (R u65 Z1704 65) 101),Z2646,Z3703⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,Z1021,(R u101 (R u71 Z2000 71) 101),Z2833⟩,⟨⟨(R u74 Z467 74),Z4079,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1235,(R u60 Z2242 60),(R u57 Z3116 57)⟩,⟨(R u7 Z710 7),(R Z1579 u29 29),Z2486,Z3359⟩,⟨Z859,Z1761,(R u60 Z2664 60),Z3824⟩⟩,⟨⟨⟨Z285,Z3988,Z285,Z285⟩,(R Z1124 u94 94),Z2055,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z514,(R Z4099 u62 62),Z514,Z514⟩,Z1341,(R u101 Z2313 101),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z748 71),Z1598,Z2560,Z3505⟩,⟨Z909,(R Z1842 u164 164),(R Z2699 u124 124),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,Z952,(R u101 Z1890 101),Z2781⟩,⟨⟨(R u71 Z330 71),(R Z4013 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1177,(R (R (R u106 Z2164 106) u110 110) u122 122),(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4123,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,Z1393,Z2409,Z3263⟩,⟨Z779,(R Z1655 u94 94),(R Z2619 u179 179),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3953,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,(R u101 Z1934 101),Z2802⟩,⟨⟨(R u71 Z368 71),Z4065,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1215,Z2220,(R u57 Z3012 57)⟩,⟨⟨(R u93 Z635 93),(R Z4151 u62 62),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u26 Z1512 26),(R (R Z2456 u64 64) u176 176),Z3318⟩,⟨Z811,(R Z1734 u42 42),Z2650,Z3745⟩⟩,⟨⟨⟨Z179,Z3973,Z179,Z179⟩,(R u93 Z1051 93),Z2025,Z2841⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4083,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,(R u57 Z1250 57),(R u106 Z2253 106),(R u121 Z3136 121)⟩,⟨(R u7 Z720 7),(R u93 Z1583 93),(R u57 Z2493 57),Z3385⟩,⟨(R u26 Z873 26),Z1788,Z2674,Z3867⟩⟩,⟨⟨⟨Z293,Z3993,Z293,Z293⟩,(R Z1128 u94 94),Z2059,Z2907⟩,⟨⟨Z523,Z4103,Z523,Z523⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2322 101),Z3231⟩,⟨Z759,Z1609,(R (R Z2566 u58 58) u178 178),Z3550⟩,⟨Z917,Z1856,(R u37 Z2714 37),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,Z1868,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z305 7),(R Z4000 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨⟨Z538,Z4109,Z538,Z538⟩,Z1374,(R (R Z2354 u42 42) u62 62),(R (R Z3236 u64 64) u191 191)⟩,⟨Z768,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3609⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3939,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z969,(R u101 Z1898 101),Z2790⟩,⟨⟨(R u7 Z339 7),Z4037,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,Z2188,(R u121 Z2942 121)⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,(R (R Z1444 u90 90) u124 124),Z2418,Z3299⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),Z2633,Z3668⟩⟩,⟨⟨⟨Z153,Z3959,Z153,Z153⟩,Z1009,(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨(R u1 Z401 1),Z4071,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1222,(R u60 Z2229 60),(R u121 Z3037 121)⟩,⟨⟨Z652,Z4157,Z652,Z652⟩,Z1560,Z2471,Z3324⟩,⟨(R u65 Z840 65),(R u106 Z1752 106),(R u60 Z2655 60),Z3756⟩⟩,⟨⟨⟨Z186,Z3979,Z186,Z186⟩,(R u93 Z1067 93),Z2031,Z2857⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,(R u121 (R u93 Z1279 93) 121),(R u106 Z2262 106),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z733 71),Z1589,(R u121 Z2519 121),Z3425⟩,⟨(R Z887 u22 22),Z1817,Z2683,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u37 Z1876 37),Z2748⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4005 u22 22),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R u121 (R u106 Z2100 106) 121),(R u57 Z2925 57)⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1385,Z2386,Z3251⟩,⟨Z772,Z1641,Z2594,Z3633⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3945,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z976,Z1905,Z2794⟩,⟨⟨(R u7 Z343 7),Z4042,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1203 u22 22),(R Z2195 u171 171),Z2999⟩,⟨⟨(R u74 Z584 74),Z4142,(R u74 Z584 74),(R u74 Z584 74)⟩,(R u93 Z1490 93),Z2430,Z3306⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),Z2643,Z3691⟩⟩,⟨⟨⟨Z158,Z3965,Z158,Z158⟩,Z1018,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4075,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1226,(R u60 Z2233 60),(R u121 Z3041 121)⟩,⟨⟨Z680,(R Z4163 u62 62),Z680,Z680⟩,Z1572,(R Z2483 u110 110),Z3351⟩,⟨(R u65 Z851 65),(R u106 Z1756 106),Z2660,Z3820⟩⟩,⟨⟨⟨Z191,Z3985,Z191,Z191⟩,Z1112,Z2051,Z2863⟩,⟨⟨Z503,Z4094,Z503,Z503⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2276,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u71 Z742 71),(R u93 Z1594 93),(R u121 Z2532 121),Z3496⟩,⟨Z902,Z1836,Z2692,(R Z3901 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3929,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u37 Z1885 37),(R (R Z2777 u22 22) u62 62)⟩,⟨⟨(R u71 Z322 71),(R Z4010 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),(R u106 (R u74 Z2147 74) 106),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4120,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,Z1390,Z2394,Z3260⟩,⟨Z776,Z1652,(R Z2615 u179 179),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),Z2798⟩,⟨⟨(R u71 Z364 71),Z4046,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,Z2217,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,(R (R u93 Z1497 93) u94 94),Z2439,(R Z3315 u124 124)⟩,⟨Z803,Z1712,Z2647,Z3706⟩⟩,⟨⟨⟨Z162,Z3969,Z162,Z162⟩,Z1022,Z2011,Z2834⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4080,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,(R u57 (R u26 Z1239 26) 57),(R u60 Z2243 60),(R u57 Z3117 57)⟩,⟨(R u7 Z713 7),(R u93 Z1580 93),(R Z2487 u110 110),Z3380⟩,⟨Z864,Z1765,(R u60 Z2665 60),Z3825⟩⟩,⟨⟨⟨Z287,Z3989,Z287,Z287⟩,Z1125,Z2056,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z515,(R Z4100 u62 62),Z515,Z515⟩,Z1353,(R u101 Z2316 101),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z749 71),Z1604,(R (R Z2562 u58 58) u178 178),Z3519⟩,⟨(R Z911 u90 90),(R Z1843 u164 164),Z2700,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3935 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z958,(R u101 Z1891 101),Z2783⟩,⟨⟨(R u71 Z331 71),(R (R Z4015 u22 22) u62 62),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,Z2170,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z573 74),Z4124,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1425,Z2411,Z3292⟩,⟨Z782,(R Z1656 u94 94),(R Z2620 u179 179),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3954,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,(R u101 Z1937 101),Z2806⟩,⟨⟨(R u71 Z369 71),Z4066,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,Z2221,(R u57 Z3013 57)⟩,⟨⟨(R u93 Z637 93),Z4152,(R u93 Z637 93),(R u93 Z637 93)⟩,(R (R (R Z1524 u22 22) u29 29) u62 62),(R (R Z2458 u64 64) u176 176),Z3319⟩,⟨(R u1 Z814 1),(R Z1737 u42 42),Z2651,Z3746⟩⟩,⟨⟨⟨Z181,Z3974,Z181,Z181⟩,(R u93 Z1054 93),Z2026,Z2843⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4084,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,(R u57 Z1251 57),Z2254,(R u121 Z3137 121)⟩,⟨(R u7 Z722 7),Z1584,(R u57 Z2497 57),Z3386⟩,⟨(R u26 Z878 26),Z1791,Z2676,Z3868⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3994,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1129,Z2060,Z2908⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,(R (R Z1364 u28 28) u155 155),(R Z2325 u110 110),(R (R Z3232 u64 64) u191 191)⟩,⟨Z761,Z1614,(R (R Z2567 u58 58) u178 178),Z3551⟩,⟨Z919,Z1864,(R Z2722 u181 181),Z3914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470910 ok2470910)
