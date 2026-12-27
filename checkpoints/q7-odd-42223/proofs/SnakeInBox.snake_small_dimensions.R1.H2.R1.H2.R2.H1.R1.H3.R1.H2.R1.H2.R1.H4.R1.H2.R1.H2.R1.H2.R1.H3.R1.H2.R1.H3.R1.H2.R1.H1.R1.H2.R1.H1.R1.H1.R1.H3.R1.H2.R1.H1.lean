import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2448026 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (lf 29140078338053) (lf 35738356260897) (lf 140202699579551)) (node (node (lf 112710479126669) (lf 3309935) (lf 112710479126669) (lf 112710479126669)) (lf 128104447402149) (lf 44535120437257) (lf 1908841)) (node (node (lf 47830836387863) (lf 1278031) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 12396576851988690042896) (lf 17248936173)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (lf 7010591510958326464662) (lf 5973401673) (lf 2056411))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 1153027620231053472) (lf 1153045214564843680)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 6715326495144419672198) (lf 13892911144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751733905) (lf 6107586579) (lf 1153051262549885104)) (node (node (lf 10625756967207516225552) (lf 14362001475) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 864792845495992488) (lf 123709622509769) (lf 572024230268092478))) (node (node (node (lf 319495) (lf 3260743) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 55530236715013) (lf 55531981545509)) (node (node (lf 14026940557) (lf 15033491552) (lf 14026940557) (lf 14026940557)) (lf 3984766962290204688396) (lf 1794255) (lf 1639370194860736556)) (node (node (lf 972865490711134344) (lf 117659287601196) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148170915) (lf 119311307530437) (lf 2056419)) (node (node (lf 8265006124671624773776) (lf 126457259802696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4094074925) (lf 6376087635) (lf 17249067233))) (node (node (node (lf 79791760605864921497911300) (lf 3244381) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486285992611741450374) (lf 8412670170696942895236) (lf 61029808365639)) (node (node (lf 945853788618670227) (lf 10201194520) (lf 945853788618670227) (lf 945853788618670227)) (lf 7449600047) (lf 15906480325) (lf 15906480301)) (node (node (lf 10738704524) (lf 126455917625396) (lf 10738704524) (lf 10738704524)) (lf 12148162724) (lf 122610110881991) (lf 7986798647)) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 69825498701915) (lf 3326211)))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 35738289143840) (lf 1843297)) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 128105521160357) (lf 3837319128084159971336) (lf 7047274569)) (node (node (lf 47832447049751) (lf 15033663584) (lf 47832447049751) (lf 47832447049751)) (lf 11215841098488869093392) (lf 15101206733) (lf 17248936145)) (node (node (lf 14966579351) (lf 117660629778496) (lf 14966579351) (lf 14966579351)) (lf 9076653869361651826838) (lf 6510288981) (lf 17181917420))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 565315) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 1105987) (lf 927837191354318982) (lf 927837191354318982)) (lf 128654538793122) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 13745439023113) (lf 125355600674856) (lf 13745439023113) (lf 13745439023113)) (lf 7084346957107568115856) (lf 14295916691) (lf 974899)) (node (node (lf 123705863954585) (lf 15301640259) (lf 123705863954585) (lf 123705863954585)) (lf 4228358195) (lf 123709622493337) (lf 141304358756543))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 97926090784102505085681668) (lf 486444291670442020)) (node (node (lf 14027071633) (lf 15436144742) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 1925339) (lf 15906726117)) (node (node (lf 972878685320454280) (lf 139649520484396) (lf 972878685320454280) (lf 972878685320454280)) (lf 1482805) (lf 14295908548) (lf 1859763)) (node (node (lf 2885984291) (lf 14362001487) (lf 2885984291) (lf 2885984291)) (lf 4362592311) (lf 14967070931) (lf 2105537))) (node (node (node (lf 110512261111941) (lf 3277151) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 98530627489893313900199942) (lf 4353927054535982596166)) (node (node (lf 29138736029701) (lf 123155503644696) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 663631) (lf 69826438291503)) (node (node (lf 4228128799) (lf 13087719478) (lf 4228128799) (lf 4228128799)) (lf 30239992635415) (lf 9076798002144061571222) (lf 17114783927)) (node (node (lf 24741763391523) (lf 125358687682646) (lf 24741763391523) (lf 24741763391523)) (lf 106115691372719) (lf 69825498701855) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 106115691389105) (lf 53332555735073)) (node (node (lf 385055) (lf 1278087) (lf 385055) (lf 385055)) (lf 8560118005452542083208) (lf 128106595147973) (lf 7047258153)) (node (node (lf 100615582834835) (lf 94569274638376) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 15101206673) (lf 15906709681)) (node (node (lf 53328528793625) (lf 139650862661696) (lf 53328528793625) (lf 53328528793625)) (lf 101717107974297) (lf 5973385241) (lf 2097388))) (node (node (node (lf 13221568645) (lf 3326257) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 1614019) (lf 106993846205060452603936802)) (node (node (lf 2214731785) (lf 1695751) (lf 2214731785) (lf 2214731785)) (lf 33538124898341) (lf 745539) (lf 8255299691)) (node (node (lf 396334361072533512) (lf 100067101294636) (lf 396334361072533512) (lf 396334361072533512)) (lf 3557187619) (lf 1744981) (lf 811091)) (node (node (lf 123705863938201) (lf 17046683715) (lf 123705863938201) (lf 123705863938201)) (lf 279256165601591322) (lf 1008925627905638552) (lf 9445881521099734106302))) (node (node (node (lf 40133852209157) (lf 3342667) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 112713432342661) (lf 1062977070778040516)) (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 6241787981) (lf 15906676941)) (node (node (lf 120407060603027) (lf 13087703092) (lf 120407060603027) (lf 120407060603027)) (lf 32988906012692) (lf 52232641470535) (lf 1040503)) (node (node (lf 3422871587) (lf 15301640271) (lf 3422871587) (lf 3422871587)) (lf 35738356211759) (lf 1126021967331868826) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 3195235) (lf 110512261243017) (lf 110512261243017)) (lf 57727649128457) (lf 7896134315035445444742) (lf 4353927053985891008550)) (node (node (lf 10182836929063844724740) (lf 11275567144) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16040452267) (lf 1712335) (lf 17114718443)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (lf 531458844581576726) (lf 1777753) (lf 2056315)) (node (node (lf 55528357404707) (lf 126458870415456) (lf 55528357404707) (lf 55528357404707)) (lf 140200686117023) (lf 105785658228184424664121374) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 141300197695649) (lf 436899747296051232)) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (lf 3154485291) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 118209782161559) (lf 11274838056) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 6107603027) (lf 1153052362330144944)) (node (node (lf 53330676293657) (lf 1597519) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703145) (lf 5973286937) (lf 69826438225983))) (node (node (node (lf 882795696314450053) (lf 3195205) (lf 882795696314450053) (lf 882795696314450053)) (lf 30239321546787) (lf 1613893) (lf 15772475619)) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (lf 33538124849165) (lf 1695949) (lf 1941613)) (node (node (lf 101715631349897) (lf 109962706092076) (lf 101715631349897) (lf 101715631349897)) (lf 3691405331) (lf 414379549934633028) (lf 2056439)) (node (node (lf 123705863905425) (lf 116561655005256) (lf 123705863905425) (lf 123705863905425)) (lf 549472143243821082) (lf 1794139) (lf 9408965512754617893054))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 125908377247941) (lf 1062977070777794724)) (node (node (lf 3422740499) (lf 105563317338136) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 5167947789) (lf 15906480301)) (node (node (lf 87971467575436) (lf 116560312827956) (lf 87971467575436) (lf 87971467575436)) (lf 101716973740197) (lf 4353854988144777773078) (lf 8523800679)) (node (node (lf 11476967587) (lf 17046683727) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 1567305453124927564) (lf 3252619))) (node (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (lf 468400752277356552) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 17044108140563) (lf 12886179904) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 1712209) (lf 140203773485287)) (node (node (lf 10805829787) (lf 126456051843126) (lf 10805829787) (lf 10805829787)) (lf 105015777091751) (lf 48934106603545) (lf 1007723)) (node (node (lf 55528357437477) (lf 139653412798566) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287591070) (lf 140202833862871) (lf 3293455))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 35738356162593) (lf 8265145767599913156766)) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (lf 101716705222823) (lf 3837319128084159971396) (lf 7047274597)) (node (node (lf 47832447000599) (lf 1695900) (lf 47832447000599) (lf 47832447000599)) (lf 26941055115281) (lf 12396644407632502292496) (lf 16040960177)) (node (node (lf 12819095707) (lf 12885549120) (lf 12819095707) (lf 12819095707)) (lf 9076653869361651925158) (lf 48934106505241) (lf 17114816747))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 9445602264933327044768) (lf 1153045214162190496)) (node (node (lf 1433759) (lf 12885426183) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 8560262142083443769540) (lf 15638241481)) (node (node (lf 7895918115861830975622) (lf 116559507521576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460905) (lf 102157552558725185994768402) (lf 1007735)) (node (node (lf 88521357631641) (lf 14362894422) (lf 88521357631641) (lf 88521357631641)) (lf 833265998702641304) (lf 123709622509721) (lf 572022031244836926))) (node (node (node (lf 581639) (lf 3293511) (lf 581639) (lf 581639)) (lf 30239724199971) (lf 55531042086981) (lf 486445941139456068)) (node (node (lf 10805715081) (lf 15301640199) (lf 10805715081) (lf 10805715081)) (lf 3984766962290204639244) (lf 1925327) (lf 1639370194458083372)) (node (node (lf 972878685320454294) (lf 123156845821996) (lf 972878685320454294) (lf 972878685320454294)) (lf 12148170899) (lf 118761551708356) (lf 2056403)) (node (node (lf 8265006124671624741008) (lf 139651399532616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738221977645) (lf 8255168603) (lf 17249067201))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707295297670) (lf 8412670172895966150788) (lf 61029808365607)) (node (node (lf 29138736029715) (lf 13892780056) (lf 29138736029715) (lf 29138736029715)) (lf 4058562945784431853606) (lf 13758931085) (lf 1957999)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 12349513892) (lf 119311441649815) (lf 7986667575)) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 53332690034719) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 292768064666468384) (lf 53332690051153)) (node (node (lf 918828891648401540) (lf 10200743943) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 3837319128084159954952) (lf 7047274537)) (node (node (lf 84022336846697872777953286) (lf 15302099044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215908654132681342992) (lf 15101206729) (lf 17248936113)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 9076653868811560468630) (lf 53332287332377) (lf 17181917420))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 581699) (lf 6778806307)) (node (node (lf 1187857) (lf 1597575) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 8560262142083443769480) (lf 1049465172316979368)) (node (node (lf 396334361072549908) (lf 126455112319016) (lf 396334361072549908) (lf 396334361072549908)) (lf 1466419) (lf 14698602707) (lf 1007715)) (node (node (lf 123708011454623) (lf 15302418532) (lf 123708011454623) (lf 123708011454623)) (lf 4228358187) (lf 119311307448473) (lf 140204578824415))) (node (node (node (lf 1630343) (lf 3244363) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 97926681079912863791333380) (lf 486445941139210276)) (node (node (lf 14027202705) (lf 17046683655) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 1053962173398220994) (lf 130307900350637)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 14497259716) (lf 1728691)) (node (node (lf 3422855203) (lf 14362992726) (lf 3422855203) (lf 3422855203)) (lf 4362592303) (lf 14967070875) (lf 17248821441))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 98531217785703672605851654) (lf 4353927054535982596134)) (node (node (lf 46730922074117) (lf 125354526933016) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 647239) (lf 13503516619794991923246)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 34638307581975) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 29139809902627) (lf 126458199326806) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372703) (lf 69825364451415) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 141300197744817) (lf 436900847076180048)) (node (node (lf 647199) (lf 11274616839) (lf 647199) (lf 647199)) (lf 8560118009301034123400) (lf 110514274869385) (lf 57731139051561)) (node (node (lf 118207768879251) (lf 98967321215016) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 8265082710607389065360) (lf 17248919729)) (node (node (lf 53330676293663) (lf 13422362691) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719529) (lf 6510288969) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (lf 8412526040113556504708) (lf 1630403) (lf 15504023779)) (node (node (lf 3288473609) (lf 1105999) (lf 3288473609) (lf 3288473609)) (lf 33538393350181) (lf 876611) (lf 7449960491)) (node (node (lf 119307817394327) (lf 105564659515436) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 51132995624981) (lf 811059)) (node (node (lf 106113677893777) (lf 17047249022) (lf 106113677893777) (lf 106113677893777)) (lf 549473243426603050) (lf 977398781112287384) (lf 9445881521099733975230))) (node (node (node (lf 40134925950981) (lf 3178833) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 125908377215173) (lf 1062977070778040484)) (node (node (lf 3422724115) (lf 94568200896536) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 7315529805) (lf 15906676909)) (node (node (lf 119857371906203) (lf 109963242962996) (lf 119857371906203) (lf 119857371906203)) (lf 29140413874196) (lf 47834326425623) (lf 974951)) (node (node (lf 6644097059) (lf 15302516836) (lf 6644097059) (lf 6644097059)) (lf 35738356211743) (lf 53332555817045) (lf 3195139))) (node (node (node (lf 6198790635083801870468) (lf 3260771) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 468400752277372964) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 10182981044251920580612) (lf 11544002604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12819226791) (lf 1695943) (lf 17114718439)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 531454995955236886) (lf 53332287348821) (lf 8523833451)) (node (node (lf 55528894275619) (lf 139653010145376) (lf 55528894275619) (lf 55528894275619)) (lf 140200551833775) (lf 105785658223678075989245982) (lf 3211535)))) (node (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 869299194036617376) (lf 141302345441441)) (node (node (lf 1433745) (lf 12080021511) (lf 1433745) (lf 1433745)) (lf 3020251171) (lf 119310502125705) (lf 128108608659625)) (node (node (lf 100615985488019) (lf 13087604776) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 5704933395) (lf 1071986469257216176)) (node (node (lf 53330676293649) (lf 1695939) (lf 53330676293649) (lf 53330676293649)) (lf 106115288703129) (lf 123709622509781) (lf 572024230805094494))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (lf 56627600613411) (lf 55530505183301) (lf 15504007331)) (node (node (lf 5436219409) (lf 14362001415) (lf 5436219409) (lf 5436219409)) (lf 59927477723173) (lf 1679555) (lf 59930565189677)) (node (node (lf 119309428072601) (lf 11543371820) (lf 119309428072601) (lf 119309428072601)) (lf 417827) (lf 414379549934632980) (lf 2023651)) (node (node (lf 123708011454617) (lf 117661166649416) (lf 123708011454617) (lf 123708011454617)) (lf 549473242755448858) (lf 6376104027) (lf 2105599))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298467) (lf 125908377182341) (lf 1892455)) (node (node (lf 5570224147) (lf 10201096216) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 7315628109) (lf 15906676941)) (node (node (lf 10738704538) (lf 117659824472116) (lf 10738704538) (lf 10738704538)) (lf 101167217918116) (lf 4353827965996922093590) (lf 8523800663)) (node (node (lf 12013838499) (lf 17047347326) (lf 12013838499) (lf 12013838499)) (lf 4228309039) (lf 1567303803656110156) (lf 3260675))) (node (node (node (lf 1207006482650996740) (lf 3211631) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 97318121824421) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 30238247673875) (lf 1278019) (lf 30238247673875) (lf 30238247673875)) (lf 26941189365801) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 10805829783) (lf 139650191573046) (lf 10805829783) (lf 10805829783)) (lf 100617327796375) (lf 53332287348809) (lf 1007707)) (node (lf 29139809902597) (lf 1144019320927797406) (lf 123710025162911) (lf 3326223))))) (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (lf 55528357404677) (lf 35738221944865) (lf 9371954918371161129118)) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160359) (lf 3246987285079943315464) (lf 57731273498697)) (node (node (lf 30238650327059) (lf 14228357204) (lf 30238650327059) (lf 30238650327059)) (lf 35737416605713) (lf 123709085556937) (lf 17248936169)) (node (node (lf 14966579355) (lf 13893107776) (lf 14966579355) (lf 14966579355)) (lf 9076653869361651925142) (lf 5973401625) (lf 17114816731))) (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 1153027619828400288) (lf 1859683)) (node (node (lf 1695903) (lf 12886007872) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 7969930299079227113608) (lf 15638241449)) (node (node (lf 1253401) (lf 117659019165736) (lf 1253401) (lf 1253401)) (lf 11879653521) (lf 14430150867) (lf 974947)) (node (node (lf 106113677910173) (lf 15033172035) (lf 106113677910173) (lf 106113677910173)) (lf 864792845495894168) (lf 119311441666201) (lf 4686022498755334094910))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 46734412128261) (lf 486445941139456036)) (node (node (lf 14026940553) (lf 15301927012) (lf 14026940553) (lf 14026940553)) (lf 130303739076749) (lf 1794243) (lf 15906726117)) (node (node (lf 972878684850667656) (lf 125355869110316) (lf 972878684850667656) (lf 972878684850667656)) (lf 12282388643) (lf 14497259730) (lf 2056371)) (node (node (lf 1335331) (lf 14227767375) (lf 1335331) (lf 1335331)) (lf 1423172670715232300) (lf 6376087579) (lf 141304358772929))) (node (node (node (lf 92919001325701) (lf 3342685) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 1630279) (lf 56631493189671)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 15906480269) (lf 69826438324327)) (node (node (lf 2214846491) (lf 105565330604086) (lf 2214846491) (lf 2214846491)) (lf 1499191) (lf 9076798002144061571270) (lf 17114783975)) (node (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672815) (lf 69825498701911) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 35738289045536) (lf 53332690051105)) (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 114912455614661) (lf 57731273269289)) (node (node (lf 84023517438318590189256710) (lf 15436316774) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524526761) (lf 123709085524113) (lf 16040730801)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (lf 106115288719541) (lf 5973385289) (lf 2097402))) (node (node (node (lf 9463472261) (lf 3260721) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 680003) (lf 7181492323)) (node (node (lf 2214731789) (lf 13422362631) (lf 2214731789) (lf 2214731789)) (lf 26941055131685) (lf 630851) (lf 7449976939)) (node (node (lf 396330512580509704) (lf 139649252048936) (lf 396330512580509704) (lf 396330512580509704)) (lf 3691421747) (lf 14430134419) (lf 1007699)) (node (node (lf 88521223381137) (lf 15435874371) (lf 88521223381137) (lf 88521223381137)) (lf 8254906429) (lf 123709622395033) (lf 140204578693311))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 117111747322053) (lf 130307497681093)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 1062944631225090188) (lf 1679437) (lf 15906726061)) (node (node (lf 1270064574955216914) (lf 105565196386356) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 33538661720085) (lf 1761367) (lf 1126035161941164210)) (node (node (lf 6644080675) (lf 15033172047) (lf 6644080675) (lf 6644080675)) (lf 4362592287) (lf 14698569883) (lf 17248821441))) (node (node (node (lf 110511187435657) (lf 3342687) (lf 110511187435657) (lf 110511187435657)) (lf 57727112241161) (lf 98531217821735768159698950) (lf 4353900032388126785574)) (node (node (lf 46732801155093) (lf 126454038577176) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 778319) (lf 13503584176538449985582)) (node (node (lf 2080595991) (lf 12214460470) (lf 2080595991) (lf 2080595991)) (lf 279253416822489110) (lf 9076798002144061472918) (lf 16577781943)) (node (node (lf 55528088969251) (lf 139652339056726) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117047) (lf 69825364418591) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 141300197744801) (lf 436900847076180000)) (node (node (lf 9961593105864873607174) (lf 11275395112) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034107016) (lf 119311039013063) (lf 7047028777)) (node (node (lf 100615985504407) (lf 100066832859176) (lf 100615985504407) (lf 100615985504407)) (lf 12953460911) (lf 1728595) (lf 17248886961)) (node (node (lf 35736342700049) (lf 13423370312) (lf 35736342700049) (lf 35736342700049)) (lf 106115288719513) (lf 53332287234073) (lf 69827243663455))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855876) (lf 1728707) (lf 15772459235)) (node (node (lf 5435957257) (lf 1695879) (lf 5435957257) (lf 5435957257)) (lf 59926672416805) (lf 876635) (lf 4501501009324950700074)) (node (node (lf 119307280507017) (lf 11543273516) (lf 119307280507017) (lf 119307280507017)) (lf 450611) (lf 46734814781461) (lf 679987)) (node (node (lf 123708011454621) (lf 13422420040) (lf 123708011454621) (lf 123708011454621)) (lf 549473243426603034) (lf 1008925627905540248) (lf 9445881521099197104318))) (node (node (node (lf 22541666230281) (lf 3211601) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 117111478853765) (lf 1044961022799544484)) (node (node (lf 5570207763) (lf 98966247473176) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 6241755205) (lf 1941709)) (node (node (lf 119857371898002) (lf 12080242740) (lf 119857371898002) (lf 119857371898002)) (lf 270245118056103956) (lf 52232641372183) (lf 974935)) (node (node (lf 3615787041520735256611) (lf 15435874383) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956087) (lf 53332555767885) (lf 3219847))) (node (node (node (lf 7379382255801213173892) (lf 3178861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 468396903785332744) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 10182981059645083369476) (lf 12080873524) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16040452263) (lf 1827023) (lf 16040911023)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 531458844581478422) (lf 48934106603593) (lf 8523833435)) (node (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833759) (lf 123710025195735) (lf 3244303)))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 1153027620231119024) (lf 1153045214564909264)) (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 7181017131) (lf 128106595147913) (lf 15638257865)) (node (node (lf 118209782145171) (lf 109962437656616) (lf 118209782145171) (lf 118209782145171)) (lf 12953460909) (lf 6107619411) (lf 1153052362329948336)) (node (node (lf 10625612834976808763408) (lf 14227767363) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 101716973658265) (lf 119311441764553) (lf 572024230805094462))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 55531042054213) (lf 8634112179769926238370)) (node (node (lf 2951695242168969035784) (lf 14362402902) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3984766962290204688420) (lf 1794253) (lf 59930162339885)) (node (node (lf 119309428007049) (lf 13892943916) (lf 119309428007049) (lf 119309428007049)) (lf 417811) (lf 396363501956268052) (lf 2023635)) (node (node (lf 123708011454609) (lf 123158724870216) (lf 123708011454609) (lf 123708011454609)) (lf 4362575925) (lf 6241869907) (lf 17249067233))) (node (node (node (lf 79790579942186610048679940) (lf 3178845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875364007) (lf 7822338331541218279556) (lf 61029942616103)) (node (node (lf 10403111059) (lf 13087473688) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 14027432133) (lf 15906676909)) (node (node (lf 87971467575436) (lf 123157382692916) (lf 87971467575436) (lf 87971467575436)) (lf 12349513906) (lf 4353854988144777674774) (lf 8523800631)) (node (node (lf 15235063971) (lf 117661971955796) (lf 15235063971) (lf 15235063971)) (lf 4228309023) (lf 1826911) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 3244399) (lf 86321394720901) (lf 86321394720901)) (lf 101716168335525) (lf 44535120453641) (lf 9076870068535266164902)) (node (node (lf 47830433718291) (lf 1597596) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622125) (lf 53331750395921) (lf 140203773452463)) (node (node (lf 12819112095) (lf 12885450816) (lf 12819112095) (lf 12819112095)) (lf 105015642742935) (lf 6510288983) (lf 2089211)) (node (lf 55528894308389) (lf 1581121) (lf 140202833862815) (lf 3178773))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 35738289143856) (lf 9371950412022486253726)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 128104447402121) (lf 3837319124235667931144) (lf 57731273498665)) (node (node (lf 47832446984211) (lf 14362574934) (lf 47832446984211) (lf 47832446984211)) (lf 35737416572945) (lf 14027432137) (lf 16040927409)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (lf 9076626847213796245654) (lf 53332287332425) (lf 17249034477))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 1597507) (lf 6913040483)) (node (node (lf 1695919) (lf 1597447) (lf 1695919) (lf 1695919)) (lf 128654538801323) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 18143619768341) (lf 123156577386536) (lf 18143619768341) (lf 18143619768341)) (lf 12953460881) (lf 14698586323) (lf 974931)) (node (node (lf 106113677910169) (lf 15033983072) (lf 106113677910169) (lf 106113677910169)) (lf 864792845361676440) (lf 123709622493385) (lf 141304358887615))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 55531042021381) (lf 468429893160960036)) (node (node (lf 11879587985) (lf 15435874311) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 1925315) (lf 1941739)) (node (node (lf 7969822190145161576584) (lf 126455380754476) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388627) (lf 118761551708356) (lf 1859795)) (node (node (lf 2617548835) (lf 14228774996) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 4501428942933745877018) (lf 2105569))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 1695823) (lf 69826438324271)) (node (node (lf 2214846487) (lf 12214362166) (lf 2214846487) (lf 2214846487)) (lf 34638307680295) (lf 8191327264458147414166) (lf 17114783959)) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 53332690001951) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 35738154827808) (lf 53332689952801)) (node (node (lf 385041) (lf 1277959) (lf 385041) (lf 385041)) (lf 8560081976655523119240) (lf 119310502125765) (lf 7047258185)) (node (node (lf 84023517546408279781031942) (lf 17046929534) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702701) (lf 14027399313) (lf 17248919785)) (node (node (lf 35736342749209) (lf 126456722931776) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974313) (lf 48933972287513) (lf 2048236))) (node (node (node (lf 11074084997) (lf 3309873) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855906) (lf 811075) (lf 6913024035)) (node (node (lf 5435957261) (lf 13422878792) (lf 5435957261) (lf 5435957261)) (lf 33538393350187) (lf 876621) (lf 7449960547)) (node (node (lf 396334361072549896) (lf 98967589650476) (lf 396334361072549896) (lf 396334361072549896)) (lf 434227) (lf 14698569875) (lf 1007667)) (node (node (lf 106113677893785) (lf 15436636262) (lf 106113677893785) (lf 106113677893785)) (lf 4094058539) (lf 1008925627905638600) (lf 9445881521099734106334))) (node (node (node (lf 22541666164741) (lf 3293515) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 125907840344261) (lf 130307497435301)) (node (node (lf 1543675923) (lf 10470227992) (lf 1543675923) (lf 1543675923)) (lf 1062946280693858444) (lf 5436448837) (lf 1941733)) (node (node (lf 87421711769747) (lf 12080144436) (lf 87421711769747) (lf 87421711769747)) (lf 32988906012708) (lf 52232775720983) (lf 2023543)) (node (node (lf 2886000675) (lf 15034081376) (lf 2886000675) (lf 2886000675)) (lf 8523358271) (lf 16846119067) (lf 3162371))) (node (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 127008023060679) (lf 4353927054535982366758)) (node (node (lf 46732801122309) (lf 139648178307096) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 909391) (lf 16040943847)) (node (node (lf 6375596059) (lf 13893025846) (lf 6375596059) (lf 6375596059)) (lf 531458844581576742) (lf 9076798001593970114710) (lf 16577650871)) (node (node (lf 29140078338083) (lf 125359358771296) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117039) (lf 105784551419033653416149022) (lf 3326221)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 141300197695665) (lf 436900846807679008)) (node (node (lf 1187975) (lf 11543085063) (lf 1187975) (lf 1187975)) (lf 1400875) (lf 114912455614601) (lf 15638257893)) (node (node (lf 118208171548823) (lf 105564391079976) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 5839167571) (lf 1153052362330144976)) (node (node (lf 53328528744465) (lf 1695811) (lf 53328528744465) (lf 53328528744465)) (lf 101717107875993) (lf 6510288921) (lf 69827243663423))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1859779) (lf 15369789603)) (node (node (lf 3288604689) (lf 14227767303) (lf 3288604689) (lf 3288604689)) (lf 59927477755949) (lf 12175328519692063703106) (lf 15906726115)) (node (node (lf 119309428007063) (lf 13087637548) (lf 119309428007063) (lf 119309428007063)) (lf 3691405347) (lf 51132995510293) (lf 549504032302579762)) (node (node (lf 106113677861009) (lf 13893173320) (lf 106113677861009) (lf 106113677861009)) (lf 549473243426537498) (lf 1008925627771322520) (lf 9445881518900173848766))) (node (node (node (lf 40133852274697) (lf 3244369) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 125907571875973) (lf 1062975421309026468)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 7315497029) (lf 1941677)) (node (node (lf 87971467575436) (lf 13893009460) (lf 87971467575436) (lf 87971467575436)) (lf 32988905898004) (lf 4353854988144777773126) (lf 974903)) (node (node (lf 11208532131) (lf 15436734566) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 12839366271999406669900) (lf 3227907))) (node (node (node (lf 7379454313395251101828) (lf 3309933) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468400752277372936) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 1237015) (lf 12215091254) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 1958095) (lf 17114718383)) (node (node (lf 3468267126628559306774) (lf 125356540198966) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015777091763) (lf 5973401685) (lf 1040507)) (node (node (lf 24741763391493) (lf 139653278580836) (lf 24741763391493) (lf 24741763391493)) (lf 864796144030826654) (lf 140202833862875) (lf 3260687)))) (node (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 1153027620231119008) (lf 1153045214564909216)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 7181000739) (lf 119311039013061) (lf 15638257833)) (node (node (lf 118209782210711) (lf 11274936360) (lf 118209782210711) (lf 118209782210711)) (lf 11879686289) (lf 5839151123) (lf 1153052362061512880)) (node (node (lf 10625756950164884619280) (lf 14228676692) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 106115288604825) (lf 119311441764505) (lf 572024230804963390))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 46734143692805) (lf 1876069)) (node (node (lf 10805715085) (lf 15033171975) (lf 10805715085) (lf 10805715085)) (lf 3984712917445207425036) (lf 1925325) (lf 1639370194860933164)) (node (node (lf 828750302635278472) (lf 116559775957036) (lf 828750302635278472) (lf 828750302635278472)) (lf 12282405043) (lf 414379549934518292) (lf 2023603)) (node (node (lf 8264866511433774596240) (lf 125357748158536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362575917) (lf 8255152219) (lf 17249067201))) (node (node (node (lf 79791760533807327459983364) (lf 3195229) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6715398561535624495238) (lf 8412634141899923931268) (lf 57731273252903)) (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 15906513101) (lf 130307497500845)) (node (node (lf 10537353356) (lf 125356405981236) (lf 10537353356) (lf 10537353356)) (lf 101167217918116) (lf 119311441748167) (lf 7986798679)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (lf 8523341879) (lf 53332690034775) (lf 3293443))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (lf 92919941079177) (lf 57729796874309) (lf 9076870067985174806694)) (node (node (lf 30238650343447) (lf 13423050824) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 14966595743) (lf 13087801408) (lf 14966595743) (lf 14966595743)) (lf 135801968320663) (lf 53332287348761) (lf 2056427)) (node (lf 55528088969221) (lf 35738356260913) (lf 140202699612375) (lf 3195157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x277a4fdc4530a85 0x239a4fec9dd0afa 0x26f24ffc57d0b2e 0x26ea500c9e70b02) (w 0x2806500857d0b26 0x280e2ac873506e1 0x281608485e707a6 0x1d8c081857f0ab5)) (q (w 0x19ac399836e940f 0x131c00d4a098482 0x1a7c12b8292898f 0x83c10f801a9417) (w 0x283e10c835a941b 0xc243f888871055 0x1f8c3f04a11812a 0xc9438f47e1800e))) (q (q (w 0x22144254a138a22 0x285600384b70fae 0x26c1fb4a178886 0xcb41a84a198132) (w 0x2876295856e9437 0x1f5a50fc32f069d 0x1f6600387d78fb2 0x2543e988890fe5)) (q (w 0x541184a21800e 0x7e43224a238016 0x1072513c627144b 0x1fc1674a298732) (w 0x28b628886209457 0xaa2517c1990811 0x76616782cb03b2 0xd3a518c32f06a1)))) (q (q (q (w 0x1d845044a3383fa 0x1b4c11386529413 0x28de21c853c946b 0xdba51cc1e7069d) (w 0x6f40544a3b8482 0xc742104a3d8356 0x2906101834e947f 0x1fea521c1f5069d)) (q (w 0x21143f1c0950fc6 0x29161ce83628ff7 0x26fa523c0c30849 0x1ccc1b94a498d4a) (w 0x1f92525c7610cd6 0x25403087f1110e 0x293e34589c0949b 0x1512528c1b90151))) (q (q (w 0x14942b24a538a52 0x60406e812094ab 0x2966352865294af 0xd0c1ae4a5b8442) (w 0x297e292856a94bb 0x1e2a530c3d5080d 0x150432a4a638efa 0x222442445418e8e)) (q (w 0x299604a84b70fe6 0x1c7a533c3df0f3d 0x292448e4a698646 0x29ae351895e9493) (w 0x28364ca88af1419 0x188a536c52901c1 0x271c0544a6f8a16 0x8844df4a719172))))) (q (q (q (q (w 0x142c2554a7392a6 0x267e4cf801a94eb 0x29de1ce839f1299 0x209a53cc7450f1d) (w 0x29ee40188279112 0xa3a53ec5ab0289 0x1e2a53fc21d0d4e 0xc8c4994a818dba)) (q (w 0x22244064a838636 0x19ea542c803101b 0x1d9c2b44a8788de 0x2a2e28b853c9513) (w 0x13742314a8d8aee 0x1512547c4ab0952 0x1b5c3c54a918a4e 0x2a56107835a9527))) (q (q (w 0x8ca54bc39d06b9 0x2a6614a829303ae 0xe0254dc3110151 0x5f40544a9d87d2) (w 0xe22550c2e9153f 0x2a741f483898e7e 0xd4a551c253153b 0x10cc2544aa5865a)) (q (w 0x2aa600d8aa78862 0x2aae1f687690f61 0x2ab631386830c8d 0x2abe1278345070d) (w 0x2632558c4530ca9 0x1f2c2124ab3955a 0x2ade2948546956b 0x2ae6237876b0ad5)))) (q (q (q (w 0x201c420c87f1081 0x2af637987b09577 0x1e2255fc2570521 0xfd41c24ac189c2) (w 0x1b5c3904ac38ed2 0x1b3c3294ac58636 0x2b26109835a958f 0xa42565c21306c1)) (q (w 0x87414a4acd8422 0xc4c1494acf8636 0x2b4e12980a895a3 0x2b5614981d70529) (w 0xfc61f783f10151 0x188a56bc6a915a9 0x6c456cc50b0b5a 0x2b763c084ca95b7))) (q (q (w 0xcac1c24adf8efe 0x2b8e2f2879e95c3 0x1512572c1b10281 0x1b3c4c64ae78a4a) (w 0x2bae191842495d3 0x263a576c22106bd 0x212425b4aef8d42 0x2bce36b82c695e3)) (q (w 0x1e3257ac6370ca5 0x11bc2b74af78f8e 0x2bee3df8a6295f3 0xd4a57ec76f0709) (w 0x1b4c32c4aff865e 0x114c581c21d1603 0x2c1e2298650960b 0x2a4a584c5150ad1)))))) (q (q (q (q (q (w 0xf7c1b84b0b8f8e 0x1f1c4ef4b0d8eba 0x1ca4397879e961f 0x2c4e3bb83b29623) (w 0x1e863d187230f41 0x1e8e1a887350a79 0x2c5624380b50905 0x181258bc5170ab1)) (q (w 0x190a58cc1850b96 0x103258dc6ad0d5e 0x19ea58ec0b30162 0x2c7e2378ab90e8e) (w 0x2b7636386d515b9 0x11c2590c7910f1a 0x1f4a591c4750d42 0x9145104b259112))) (q (q (w 0xdc41b78107048e 0x2ca63138644964f 0x2cae19783bd069d 0x2cb608c846f0ad5) (w 0x2cbe3e88847096d 0xbae06382eb0151 0x2a2598c50f0151 0x150a18ac327062a)) (q (w 0x1df455e4b33889a 0x19d43a087b0957b 0x1bcc12b8676966b 0x19c22a84a8966f) (w 0x2cee18980a89673 0x159259ec5270a85 0x19d259fc5f50a56 0x1c5a5a0c6ef0c72)))) (q (q (q (w 0x1b3c3c44b438d8e 0x2d1e08b8568968b 0x2d26111845b0ca9 0x18cc22986990ca9) (w 0x2d3629385489697 0x3cc3e788870ff9 0x31c05440f3800e 0x2d461118290969f)) (q (w 0x6dc190839f0845 0x8bc006823496a7 0xb740b48094845f 0x8d620784070162) (w 0x29825aac0ed06ad 0x9041394b578786 0x1041b94b598d0e 0x1a6c1464b5b807e))) (q (q (w 0x28ee3b08a3a96bb 0x1dac23786990cf5 0x4641c34b5f8c66 0x29460d48a5096c3) (w 0x1954270803108b9 0x2d2411182910ca6 0xf241c5897a96c7 0x2d961808407078e)) (q (w 0x2d9e1e0832f1485 0x2da637184650cfd 0x19525b5c72b0c89 0x1d043c44b6d88ae) (w 0x16c2cc812c96df 0x2dce0c0815496e3 0xaa25bac7c713e5 0x150a0efc2ed03be))))) (q (q (q (q (w 0x2dde3a1844d0b3a 0xdba5bcc2410cd9 0xb3a5bdc23d07b6 0x1f744264b7d8112) (w 0x213643187dd896e 0x9e25bfc3bf080d 0x1f244c841f783ee 0x2e0e12783829703)) (q (w 0x276c56f87431665 0x582599c77d1366 0x6bc3c88b8589ca 0x2e260c6840e970f) (w 0x1df44d989db15b9 0x80c52c89f695bb 0x290c496834f03ce 0x1e4252cc9490e82))) (q (q (w 0xa5c1dc4b8b95ba 0x2240af82cd0296 0x2e3e0768352971b 0x243a5c8c44f0ca1) (w 0x10f43214b938efa 0x2b7c35c86db13ee 0x2e563be89b313b6 0x276c5cbc7c91641)) (q (w 0x2caa5ccc77d1366 0x3b429e4b9b83ce 0x2e7e34d8652973b 0x290c101892d13ee) (w 0x79c56e8b8d1292 0x2b7c3b887411656 0xef44d989db065e 0x2e5c4c84add8efa)))) (q (q (q (w 0x276c5c9896315ba 0x27da56ec77d1366 0x2b7c36d8b950c4e 0x2e563be89b313b6) (w 0x2cac0f38b8d14b1 0x2e545cc8991077a 0x270c56e89f90d12 0x258c1978adf0ee2)) (q (w 0x1df44d989db1726 0x27dc353865294b3 0x1d045218203125a 0xbe45c44add83ce) (w 0x252404482cf02c2 0x2b7c59581e715ba 0xef44d989db065e 0x1d4c4fc4add8efa))) (q (q (w 0x2e4c56e8962971b 0x2b7c36a8a590efa 0x29663be89b313b6 0x1df452c8b991321) (w 0x163c02d813094b3 0x2e561e3838295bb 0x14fa5d0c1190709 0x10f45454ba3887a)) (q (w 0x2e8e2c38ba29517 0x2e9632387310a79 0x4aa06ec0dd16e5 0x9ca5b9c58b0332) (w 0x4642b54ba7846e 0x2eae3a187391753 0x9ca5d6c6270c85 0xc041df8279046a))))))) (q (q (q (q (q (q (w 0x1f5443a87f30d82 0x12dc42388490fa2 0x1f1c4c889f30ba6 0x18a429c8791172e) (w 0x1b54323864b0e62 0xd840f38289125a 0x232c4ec874506ba 0x276c56f84cd1362)) (q (w 0x1df43408a591366 0x1f5642584b6846b 0x8d2425c75712f5 0xd7211ac43d0b1a) (w 0x1d141b04b978e8a 0x4741c34baf94b2 0xefc1e48a2e9763 0x23bc4c8897b13e6))) (q (q (w 0x1e441cc838f0f8e 0x192c35c835d152e 0x2ebc0f382191292 0x10f452c877d0e8a) (w 0x121c02980f09767 0x19ec3e884650ffa 0x12dc11b80cf108e 0x4942e9836f06e2)) (q (w 0x26441d289f30792 0x1d0439c87c90f8e 0x2ecc49682350692 0x27e4314833506ca) (w 0x191c3988539155a 0x1e445d2874506ba 0x26c456f84cd14b2 0x1df44d989db13b2)))) (q (q (q (w 0x1d5c21e864b0d72 0x1e423e8c1e70b1a 0x1f445d748478daa 0x8dc232867a8fa3) (w 0x27e402d8275090e 0x79c1c88aad11de 0x1d0439c8baf06ba 0x8d421e8a590e8a)) (q (w 0x1f444bd8bb3125a 0x8d6347877d0b1a 0x1f4619a83c91475 0x8d44fb86db0f21) (w 0x1df44d989db15be 0x2ed634b86529767 0x9e45dbc1e706c1 0x16c52c86950e8a))) (q (q (w 0x195a5dcc77d11de 0x252411382cf09c6 0x2eee3a082f90602 0x25245dec22706c1) (w 0x25ec1e48407077e 0x2e5c5dd8bb90722 0x27dc36d8a590e8a 0x26cc4ed8adf046a)) (q (w 0x296c4964b978efa 0x1b6c52c8741172e 0x276c56f823513ee 0x1df45c0877d1366) (w 0x1a8c32842359766 0x145c29d4a5b889e 0x276c4d98b209703 0x1d1410c8360972f))))) (q (q (q (q (w 0x1f1c3c84bb394b2 0x66454b88ee9773 0xefc52c87450812 0x2e644c88bb31292) (w 0xe3c1ae4bb38efa 0x2ee44f94bbb92f6 0x276c56f86d51766 0x2df25d9c77d1366)) (q (w 0xf245d94bbf8dc2 0x2eec3be8b991322 0x29663be8a590e8a 0x1a444fb86db1721) (w 0x276c56f87410d02 0x24b411a89c31366 0x5125c8c77d14b2 0x1a041394bb38232))) (q (q (w 0x8dc0eb82310ca2 0x21c06e894916ca 0x56c27284e30112 0x1d143a0873902c2) (w 0x2e644c88adf0f02 0x276c0f38a59125a 0x2e245c9877d1366 0x2d963be8b991322)) (q (w 0xe2c11b8b9104e5 0x1ce41e383c912f6 0x79c52c892d0e8a 0x2524044815f01ba) (w 0x2e644c88b65077e 0x1df44d989db15be 0x63420687811726 0xefc4a4808902c2)))) (q (q (q (w 0x2e644c88adf16ca 0x2e4c3be89b313b6 0x25ec3e889f896cb 0xbbc38d838b0d3a) (w 0xb2c06e82ed05e2 0x141c044815f03b2 0xbe418089490daa 0x1d1439c8b9316ca)) (q (w 0x276c56f87810efe 0x264411a89c31366 0x1df452c892d1732 0xb3604482cc846b) (w 0x55211ac235175d 0x1d0c2a44185830a 0xbc60fe8b2a85db 0x2cca52cc439090d))) (q (q (w 0x1df411a89e50b56 0x2d96180840e9667 0x2525c4c32f1481 0x11642a447f38fe6) (w 0x8d44f28adf0e86 0x2b7e3be89db1366 0xdc25c8c4670cd9 0x19b25c9c1030ec6)) (q (w 0x1cd429d4b998476 0x2eb25ddc353175f 0x7f45524bad887a 0x3fc07d8a209783) (w 0x2f16396853a9787 0x2f1e316862f1429 0xd6a5e4c0710951 0x3b40984bcb8e7e)))))) (q (q (q (q (q (w 0x2f3e3a3867e979b 0x2f462b4849b0add 0xe1c1c282f3153d 0x2f4e27f8488953f) (w 0x2f56292859d0a89 0x2f5e19783bd06a1 0x12da5ecc6b90f1d 0xe641b1485190a2)) (q (w 0x152c29285b497b7 0x14ac3024bdd8a92 0x2a8a5efc56b0ada 0x1bcc33a4aa38726) (w 0x22143f44be18eca 0x2f8e03882928fd3 0x20ea5f2c2d506dd 0x1f3c003483b910a))) (q (q (w 0x177c2ab4be7910e 0x1bc1494be98a3a 0x88c3294beb864a 0x3dc2ee856897db) (w 0x2ebe5d7835097df 0x1eba5f8c63317c1 0x3dc2b44bf38de6 0x2fde394835097eb)) (q (w 0x10925a8c06916a1 0x145c2ad4bf98642 0x2ff6396853897f7 0x2ffe27b84f10e3d) (w 0x194a575c39f15d5 0x1a94600c6c50c6a 0x1edc39c87b49807 0x1ede08c81468f6b)))) (q (q (q (w 0x30161f983f50151 0xd3a54dc3211535 0x293c48e4c07865a 0x1a54344892a949f) (w 0x12c33e4a4f949e 0x7d44944c098092 0xf1c51d4c0b8406 0x25bc49089d70f6a)) (q (w 0x2a2606c4f709ea 0x15a2607c3eb07d2 0x1d445c64c118e96 0x304e371879c971b) (w 0x2b4a60ac1190285 0x2b4e1c28383022a 0x14d639885350c8d 0x97a60bc1fd06a5))) (q (q (w 0x306638d8677061e 0x306e28b85770a71 0x108260ec32d1465 0x1bcc38f4c1f831a) (w 0x10c42314c218d3a 0x308e196836e88c7 0x30963aa875712e5 0x309e2c4857713cd)) (q (w 0x2512614c32d1475 0x79c1474c2b83fa 0x16242c888e8985b 0x212e3a8884a985f) (w 0x19b259ac6f31669 0x21fc3fb45558aaa 0x251c5af89448fef 0x30ce02681409863))))) (q (q (q (q (w 0x30d63b5846f0ad9 0x159e2b3873d0ad9 0x15b63f888871025 0x19fa61bc095033a) (w 0x1dac33f4c398dc6 0x17742b34c3b8c66 0x1a5c33b4c3d917a 0x184c23c8556987f)) (q (w 0x15b62b680949883 0x310e3e186f30e31 0x311631986970ca1 0x2992623c5350a71) (w 0x286a624c5ed0bd6 0x144438e4c4b81da 0x3b45dd4c4d864e 0x313e076812a9777))) (q (q (w 0x314646881fd11d5 0xe0a629c1190acd 0x16445dd4c558e8a 0x315e3a287b29777) (w 0x31663b7811f0709 0x20b6416887f102d 0x1bac424888910f5 0x17743cf4849896e)) (q (w 0x1c3eb880e98b7 0x39c51047d7829a 0x317e34b865898bb 0xc3e18f830f0151) (w 0x17f4310870d0f69 0x142c2d0861c863f 0x1ccc1a94c618bf2 0x2062632c64518c7)))) (q (q (q (w 0x1c10587cf110e 0x206608e83848f9f 0xb2a633c7330c89 0x1d0433b4c698db2) (w 0x31b631b81e498d7 0x2a82637c0ed06a1 0x10f43254aa1818e 0x120a639c69118e3)) (q (w 0x10f42434c75887a 0x31e6031828a98ef 0x195a3e9c7d3000d 0x40c1b94c7b8e76) (w 0x1c592880298fb 0x1fde3fb8094964b 0x11bc5e44c7f900e 0x145c08185589793))) (q (q (w 0x1dac23786749903 0x32162fc861e9907 0x108a643c6270cd5 0x295a211c3ed0f86) (w 0x13d458c4a57808e 0x11ce21984729633 0x11c237fc4f70dfd 0x10cc23a44718866)) (q (w 0x180e27a860288eb 0x18f2303c4f50c0d 0x10c4230463d886e 0x117e218845e88c3) (w 0x27f2302c4f50c09 0x12413149fd984e 0x97e024825e84c7 0x482130c04904c1)))))))) (q (q (q (q (q (q (q (w 0x11c0914121808e 0x144e27885128247 0x1ca03ac04500e9 0x11403b4073808a) (w 0x1176218845c80ef 0xbaa564c3411591 0xfc08642eb89ee 0x43e01f810e821b)) (q (w 0x11a2281c4e90a05 0x10c23544698086 0x11b6021846c88d7 0x17a02ec03d00b9) (w 0xf4030405f807a 0x1126214844880c3 0x17ba2f8c4ed0be1 0x13b42f945ef89da))) (q (q (w 0x1bae27786ea8be7 0x1402225c4290895 0x13bc376450189d2 0x18c621786308ddb) (w 0x92a291c42d0a45 0xfc085424b8082 0x92602082488217 0x2b3a126c0410499)) (q (w 0xcd45864acf8d4a 0x2b2e1a08aca961b 0x2ca2591c4331645 0x16ac59c4b298d06) (w 0x309e29385d09673 0x2c7a5f5c6a917d5 0x16445e64b1f8ed6 0x32062bc8c80979b)))) (q (q (q (w 0x289a526c03d1499 0x2a9c5474a278d0e 0x2a9e2188b20951f 0x2f1a590c5771701) (w 0x13bc4244b81885e 0x28163b18a049093 0x2f0a5b1c00f16c5 0xe5c5694bc3807e)) (q (w 0x2f1e2bd8c4095a7 0x2c9a604cc091831 0x1f6c0034b278ebe 0x1e3ef80068fb7) (w 0x2523efc7f50129 0x1fe404a47f18fe2 0x12de42784b6812b 0x148a3fac85b0a45))) (q (q (w 0x21c4318452390b2 0x213e43986308ff3 0x202a318c86f0c61 0x221c3f8480b910e) (w 0x18c644386308fe3 0x1ffa3f6c8890fd9 0x222441c47ff9112 0x2166444885e9073)) (q (w 0x2bc23e9c8890fa5 0x22243fc485b9112 0x20fe442883e8ff3 0x2082402c8851009) (w 0x21fc3ed4821910a 0x213e43f884e8fb7 0x1a421c86b1085 0x21ac04a400790d6))))) (q (q (q (q (w 0x12de43584b6812b 0x1fba291c86b0a45 0x20d440447ef906a 0x207641a881c9013) (w 0x20c2412c8351049 0x10dc00d4831906a 0x10c6218801a886f 0x6a25dc4bb0035)) (q (w 0x109c00d4435886a 0x10ce219801a884f 0x6a262c4c50035 0x266400d4835914e) (w 0x21ae4cd801a90bf 0x6a437c9950035 0x246c00d4871926e 0x21fe4d9801a90e7))) (q (q (w 0x6a442c9ab0035 0x26bc00d488791fa 0x229e4d1801a9113 0x6a47ec9510035) (w 0x25a400d491b92fe 0x237646e801a926f 0x132a00dc9a70035 0x3c2654017802e)) (q (w 0x6600c84ca801f 0x11a2265c8ab0995 0x10ac23544698856 0x11b6215846c88d7) (w 0x11aa234c4eb08d1 0x13ac236446b89d6 0x21ae45a886a88db 0x11c2239c4f308e5)))) (q (q (q (w 0x13cc23a447189e6 0x109e454842688eb 0x20d2219c04b0865 0x22cc42f48358076) (w 0x132e45a84ca90bf 0x309a455c4f31645 0x22bc43748b58f02 0x21c644c887090df)) (q (w 0x21fa439c89510e5 0x2314442487f919a 0x221e4488886910b 0x229a444c8c91111) (w 0x22e44cf4891917a 0x22e644e88fc914f 0x24da47ec8a51235 0x223446e491b9142))) (q (q (w 0x6e460801a91bb 0x23f249bc7631901 0x10c42a44951802e 0x25fe00b88a692d3) (w 0x19e633c873b0cf9 0x242a4cac32d06e1 0x15224ccc8f103fa 0x18ac39b499b8e96)) (q (w 0x268e3148736933f 0x15224d3c4e10a91 0xccc3ec49ab89c6 0x1dac23949af8662) (w 0x27b24d9c5670ad2 0x23a2578c9f30afa 0x16164ff89e70b0a 0x27fe477859713e5)))))) (q (q (q (q (q (w 0x2c8e4db8593139d 0x3066213885f1441 0x26944e688bf1441 0x31063a18544984f) (w 0x320648f89191441 0x32264f78691124d 0x322e3b286f90ce9 0x9e2646c75d06dd)) (q (w 0x1fec2364c8f83f2 0x8e45e14c9189d6 0x32562ee87b29927 0x25fa649c23d1925) (w 0x1774584497f8032 0x6400b88869613 0x6400b88dc992f 0x326e649836e9933))) (q (q (w 0xf7c3ae8335161a 0x2dfe1808b7e993b 0x43264fc7470ac9 0x2a1606b814d150a) (w 0x328600b801910e1 0x1dfc3c086e1001d 0xa82651c78d0f22 0x1acc652c0071052)) (q (w 0x31de3498c76994f 0x14ac29680190869 0x32a62b385690096 0x32ae04a88810dd5) (w 0x1e741dd82db0d66 0x175430c4cad8eee 0x328c00c8950995f 0x1e4437086cd130a)))) (q (q (q (w 0x23f2651c78d0f02 0x32c600c8017001e 0x6400b800f1171 0x1b1c36a87811967) (w 0x32d64ab87910f1a 0x221265bc51b0a75 0x3c6504cb9802e 0x32ee49e86d51943)) (q (w 0x32f614d862f03a9 0x4c25e7cbcf0add 0x299265fc055032e 0xeea660c5e10bd2) (w 0x20a440882a1029a 0x1e42414c0950fee 0x10f45d24cc38dae 0x189c3364cc58d26))) (q (q (w 0x1d841208687198f 0x1f7c41f846a9993 0x2b8e3ad8ae29997 0x333627f84fb1981) (w 0x31760f581fb18b9 0x17544284ccf8336 0x1f84669c5d319a3 0x335e21e864699ab)) (q (w 0x336607380ef1429 0xd6a66dc4390c8d 0x1ddc5714cdd867e 0x3386179826099bf) (w 0x6400780171235 0x255c6594ce392de 0x24bc35c8a249967 0x1ddc1e78ae299cb))))) (q (q (q (q (w 0x1b6c3648cb299cf 0x1404597885299d3 0x189c343864499d7 0xf5c1ec87de99db) (w 0x33c62f4810e99df 0x582679c46b0aad 0x23f400b8cf58112 0x19443298037042a)) (q (w 0x1e3c3a0877f0f02 0x19d267bc9850dba 0x4b267cc4650dc6 0x30aa67dc03f007a) (w 0x3c64b4c2b83ea 0x32c64c28cb0992f 0x1e3a4bfc00f12fd 0x194267ec77f0d92))) (q (q (w 0x1e7a67fc44f0d32 0x174c29d4d0187c6 0xfac18a4d038a32 0x341e1568b129a0b) (w 0x3c00c801710e5 0x342e1e7879e9a13 0xd8a686c0ed17ad 0x8dc61c4d0f844a)) (q (w 0x344637186769873 0x5c162877f0f1d 0x21cc1a1815106c2 0x5845658089010a) (w 0x3422689c92102b6 0x17542254d099242 0x1f4c28d853b0a7a 0x1cda68ac7f31072)))) (q (q (q (w 0x345e0f6862b0a6a 0x340268cc7c91299 0x345a68dc7770bd2 0x10bc39b4d178676) (w 0x13b43cd4d1d885a 0x18b442d4d1f89de 0x1cdc29d824d0baa 0x16c185851b04ee)) (q (w 0x20ac41187d30d2a 0x1fc404a87f31a2a 0x34562c88d031a3a 0x23e44c6869719ed) (w 0x1ba43e4898f1266 0x347c68a83e10f3a 0x7ac5b383650eee 0xcbc1a981fd03f6))) (q (q (w 0x1d4465f8d1b19f6 0x1f5a68ac0ed0b22 0x15b40d04d2181ae 0x5a40b5879e9a47) (w 0x1b9c42787369a4b 0x1f643ce851b0dd2 0x348c40a881707c2 0x347468f8d250342)) (q (w 0x135422541a18eee 0x1f4c28d853b0a7a 0x213e3f887f3106e 0x34063bb81731a01) (w 0x32b42e2c5c51a41 0xf843cf879d0dd2 0x2b740958d01109e 0x1ddc68e8d1f0342))))))) (q (q (q (q (q (q (w 0x198c13b41a199f6 0x16ec318879b0d16 0x20ec43085d9096a 0x14f426a844b106e) (w 0x16443a887370a76 0x3486592810e8c63 0x1762691c5170a36 0x207c42c87f9096a)) (q (w 0x122413b8665049a 0x14f431884d50d2a 0x2e469187370a76 0x1540968131016e) (w 0x34540d0808f011a 0x7ec0fe8d1d19f6 0x3b4197835303d6 0xd942c887510eee))) (q (q (w 0x7241e283b88343 0x171a318c33b03d2 0x171e28c85d30bc2 0x1f4a0d0c1a11a31) (w 0x179408746659a2e 0x1cdc3138cac8ff3 0xcf428d80d7109e 0x1fdc403810f000a)) (q (w 0x4c4206804f05fe 0x6646738b7315ba 0x34561e787771a3e 0x348e28c85bb0a75) (w 0x3454693c7c712b9 0x1d44686894f1136 0x5cc0954d298b22 0x6542064d2b831e)))) (q (q (q (w 0x34ac6944d2d860e 0xf3c69687770f3e 0x1e3a694c5910ea2 0x32cc3bf8d2f8d9a) (w 0x34c60e288b902a2 0x60c0c0876d15c1 0x1ba40548961195a 0x1e7468f87f305a2)) (q (w 0x255c44d889d0eee 0x17a469341818296 0x21469887d30302 0x5840ad807f0112) (w 0x34b469480e501d6 0x226c4a788f5125e 0xe9c5bf879f1a1a 0xd940d083fd079e))) (q (q (w 0x25920c0c7510eee 0x34740fd8c9d0f92 0x1ddc68f832f06a6 0x4aa0d0c7511a32) (w 0x2b863bb8d251a02 0x2034693c14d1959 0x348c07d823d0fe6 0xcd45868a3b06de)) (q (w 0x6841e78d290f3e 0x2b8467d87771a3e 0x25d20d0c5910ea2 0x17ba694c9650f96) (w 0x7ec5c987d310ce 0xcbc1a98d1d03d6 0x25343e5895c9a63 0x3ec3cf8d231a62))))) (q (q (q (q (w 0x4c40ca8d2907be 0x68402a8cbf025a 0x1d443bb8cfb15c2 0x34b468c41a18b22) (w 0x252c4a783df193a 0x6040d080ed01d6 0x6063a887771a3e 0x27dc0d0c6dd0f1d)) (q (w 0x1eec4c84d199292 0xf2c2034d298f92 0x43c0964d3185fe 0x201c2258001009e) (w 0x33ec3f887f7106e 0x34d61e684089a67 0x1eec4b14d37831e 0x34ee6948bd71a73))) (q (q (w 0x60469d80ed1a71 0x10b4214853c8303 0xcec19e87d29a73 0x216c357879a9a77) (w 0x14ec39b85d50c1a 0x34f66818d391a3e 0xf7c69fca3b1959 0x9ca6a0c7771a3e)) (q (w 0xa6c0e78d438616 0x191435d885a9a8b 0x2d7c4c68ba50886 0xf1411b823b131e) (w 0x34e46a283b903aa 0xa6c49943b98c62 0x9b44c681d519ee 0x26241dc86810d22)))) (q (q (q (w 0x18c43e4898111f2 0x2dc4096804f0fa6 0x146c0a68d41021e 0xd2469e87310a2e) (w 0x20cc4158d031a72 0x201c3f9880d0fe2 0x1ddc68f8cfb0fee 0x9b62c8875115c2)) (q (w 0x34cc3cd86e519e5 0x183421f844710b6 0x14ec29e87d30baa 0x1cd419a833b067a) (w 0x1fcc3ef883f04da 0x2b8467d87771a3e 0x16443a88d031a72 0x1f640f482be84db))) (q (q (w 0x111426c84d7078a 0x204440587dd1066 0x32b41d9814d101e 0x14fc29d87350a36) (w 0x1ba416d86e705b2 0xf843cf879d0c1a 0x1ddc68f834904da 0x340c69c8ae119f6)) (q (w 0x216a136c5910ea2 0x14f439b84430c52 0x34e4002851b109e 0x198423543b98fe6) (w 0x17942ab87370f36 0x340c1dc810f0a2e 0x1f7c41f87f7100e 0x347c3f98d3b1a3e)))))) (q (q (q (q (q (w 0x5321dccd390eee 0x35c0878803101a 0x1f8466840d79a06 0x1cd419d833d0a76) (w 0xb6c37380d70776 0xee41f0879d19be 0x4ac098804f193a 0x347c681826d15ba)) (q (w 0x34e45708cfb0eee 0x262a06bc5910ea2 0xee63e4826d8f8e 0x1f4c40f40d781ae) (w 0x35c65f83b8878b 0x13c64e40d78b22 0x347c0cc8d150262 0x34e45708cfb0eee))) (q (q (w 0x17621dcc3cf1a5a 0x145c546853b09aa 0x1fdc42e88690bde 0x1762222cd230fe2) (w 0x135426cc7dd10c6 0x34e428b8a8d0a76 0x14ec26a853c8c63 0x1cd428d8d269017)) (q (w 0x219c406885b1016 0x1ba437386310bde 0x34b469183b9088a 0x35c1e7879f0f3a) (w 0x347c67d8ae11a72 0x35e2c887510eee 0x1f621dcc44b1519 0x17cc39b80fd0676)))) (q (q (q (w 0x140422586170c52 0x34e429e880b10b6 0xf2464d45ef9a06 0x1cd428b851b021e) (w 0x17bc3bc885a8c63 0x21a440386311016 0x1fdc3ef883710a6 0x340c69c87f10fe6)) (q (w 0x13b430b45ef8332 0x33ec2f7463189d2 0x4c40278add16e6 0x17be2c881990c62) (w 0x20ce17f83cb0819 0x17be69481990bde 0x20dc19d899f0895 0x213e4288b2f0fc2))) (q (q (w 0xcec3bc829f0775 0x215c42a87d910b6 0x185c30a85d50a02 0x5cc07c816d009e) (w 0x2b74095813102e2 0x33ec2f780930322 0x24e2c88d031a72 0x3e621a84370e99)) (q (w 0x21a428085f30c2d 0x20cc3f887f710a6 0xa7e0cc859115ba 0x4c22f7c7bb1195) (w 0x17bc14f4833809e 0x202c3aa8d031a52 0xa7e2c880930e4e 0x112a434c7bb13b1))))) (q (q (q (q (w 0x1ae442b86451076 0x9c430b878f0a02 0x2b740988d2b04de 0xf3411a8191081a) (w 0x1eec68c4add8b22 0x16444198adc9937 0x202c14f8d290322 0x24c39287270a7a)) (q (w 0x14fa049c59110d2 0x2dd214fc4d1099e 0x24e0498add8f76 0x24c56e8591197d) (w 0xe92049c18101ae 0x35e1b08363067e 0x89c16281611215 0x24e4618894096eb))) (q (q (w 0x1d543a9864516ea 0x2dd60f386b90e4a 0x34743e98d171935 0x9e411b805b16ea) (w 0x35c3f981e704e6 0xf2c1d683cd0f1e 0x103c20683bf0752 0xff411a80eb01ca)) (q (w 0x191464d43a98bde 0x18621d6c78f0d72 0x110c21e88570a02 0x345c32587d90a6e) (w 0x1c94395842f1936 0x35c35c81e7075a 0xff41d483010f1e 0x164443485ef0332)))) (q (q (q (w 0xea607280eb046a 0x326a1d6c3bf1935 0xeb61d6840f0602 0xc1c13c81e701ad) (w 0xeb434883a900aa 0xea611a83fd0332 0xeb619f838d06b9 0x35c49982c502c1)) (q (w 0xea469445ef91f2 0x199633287f28753 0x1b5c49a8897128a 0x2ab43754b758d9e) (w 0x1f4c44084290966 0x4ba618c7f3012a 0x30c264dc03f007a 0x18bc3364c319a2e))) (q (q (w 0x347c19d8cad19a3 0x19b43754cf38eee 0x33cc3e9842f0966 0x4bc02d826b08d2) (w 0xd741d28365021e 0x3945ba878f0e8a 0x22043f9879d01d6 0x20fc3fb8807012a)) (q (w 0x1ddc68f8c9b0fbe 0x4bc19a810e96eb 0x2dd43458271195a 0x1fdc4068807029a) (w 0x178417f8c9b0fe6 0x1e7c696840d16fe 0xff41e7819919ce 0x164468f8d1b01ca))))))))) (q (q (q (q (q (q (q (q (w 0x1852138c7510eee 0x2ca46564b758ba6 0xb0c4c683af0756 0x1ae42f786cf057e) (w 0x79c3a887771a3e 0x52c0b0807901ae 0x26321d5c8f902b6 0xb44618801714b6)) (q (w 0x60c1fc879d02aa 0x1e0406e838b078e 0x1e3c3a087390efe 0x16c11b89810756) (w 0x259413c8273067e 0x35c0ad8c9d03ce 0x39447c897d130a 0x1ddc68f879301d6))) (q (q (w 0x19944c643ab8ea2 0x228c2f786cf05f6 0x16c13a43af92fa 0xe2c4c082370ccb) (w 0xeec00b83c714b6 0x345c6a288fd131a 0x1f4c41581c50676 0x3ac07287f30fe2)) (q (w 0x30c64c2897d1146 0xf84679c2d90f39 0x1dfc3c080dd1862 0xebc3c787410e72) (w 0x79c45180e50756 0x52c0b080d70066 0x259419f88f902b6 0x347c3e4897d193a)))) (q (q (q (w 0xeae07587510eee 0x296c1d7c781002d 0x85c319878f11fa 0x26044c78cfd0d9e) (w 0x1a4434a868b131a 0x35c0b080330756 0xeae3e488f9130a 0x9e40f387c901ad)) (q (w 0x1dfc3c089509863 0xcc3c78acb0112 0x35c2f7893302c2 0x1f242f7c8f9130a) (w 0x33fc04549518606 0xcc15586cf0c66 0x17bc4c6898f02c2 0x1f2447c80d71302))) (q (q (w 0x30c434886950d16 0xeac055805512a2 0xea43a88d1b04e2 0xea61e78b7e84e3) (w 0xeae4a1822713dd 0x6c1d7c77f075d 0x2b2c04482250f1e 0x24244a181610dae)) (q (w 0x9b22f7c7c7139e 0x1f2406b85ef0752 0x604049827115ba 0x9cc01082768127) (w 0x9b63dd88ee8303 0x14ec138c80b09b1 0x2df400c44d99a46 0xebc46e45ef8426))))) (q (q (q (q (w 0xebe4718acb0f1e 0x235419783bd0769 0x214044814b075e 0x1b5c467816102b6) (w 0x1ddc1e783a911a6 0x1e0464c426d84da 0x23621d7c8e30efe 0x24e049826d0f92)) (q (w 0xd6a136c1710255 0x19124a8c33f071a 0xf943f94c3183da 0x6642074c9987ce) (w 0x34561978c6e99ef 0x349e2ac80f70709 0x23da651cca31265 0x32ca5c2cce3170a))) (q (q (w 0x24ba695c77f0f02 0x8d43c64d338752 0x34f6367890a9a77 0x18826a0c6cf1289) (w 0x1d5458b4d458a16 0x3526367895e9a8f 0xbec14c807b057d 0x216c42887f30fde)) (q (w 0xafe67d85d3197e 0x1f8c126830304e5 0x1bac43e88831042 0x1e6c3cf83df07c2) (w 0x18a429d82bf09b2 0x110c22387310c56 0x7e45d28b290c8a 0x33ec57087771a3e)))) (q (q (q (w 0xafe2c887511a72 0x1b5400c800f1971 0xafc65d47ef93a6 0x1b3c3f786b90dae) (w 0x1e443c6877f0f02 0x2b862848620857f 0x9e265cc6d51961 0x32740948cfb8606)) (q (w 0x32e41d68b85161a 0x1fbc1d4864b0852 0xd843678cbb03ce 0x1b5c3a2877f0f02) (w 0x4a63c886b90f1a 0x110c21e8629109d 0x7e432585350c8a 0x1b5c659892f0b72))) (q (q (w 0x253c6a486c70daa 0x1e4435c81291136 0x39407687771a3e 0x4a63a882bf01d6) (w 0x1e0415fc6cf0fdd 0x14d63c8878d0efe 0x1fbe3bf87811961 0x34ec09486910a69)) (q (w 0x3c1d741298126 0xebe3c0877f11c6 0x213e3c8878d0daa 0x25fa049c0930252) (w 0x1f244c34129938e 0x279436b893f0752 0x33d4482497f8f76 0x1f244c383a9127e)))))) (q (q (q (q (q (w 0x1e3c3bf87810252 0x25fe3dd89e512fe 0x2e161e783bd145d 0x320a6a5c7810251) (w 0x1e043c64d4d8dc6 0x1b5436381291a9f 0x24c4bf8d518f22 0xf761ee83708127)) (q (w 0x25fe3bb83350769 0x9da6a9c2df04ed 0xe26aac279038e 0x6543ef4d57810a) (w 0xdbc64983709ab3 0x108418f83149ab7 0x7de02781f6863f 0xe342128d05083d))) (q (q (w 0x35761df8b649a0b 0x244257cc76b15f1 0x3422689c3bf1a26 0x1e3436a86c70f02) (w 0x14ac3a64d5f8f22 0x102468988f09ac3 0x6641e78d0d1226 0x1f1c3dd8927125a)) (q (w 0x344c3e489169a27 0x24c49188d11abe 0x30c63158c309a27 0x24c26b1cb5b113d) (w 0x14e26b2c361044e 0x246a6b3c42d0852 0x13b43094d698686 0x16c2444d6b89d2)))) (q (q (q (w 0x213642685d69adb 0x35be1838195081d 0xd826b8c6e70f39 0x20bc1854d738682) (w 0x35de1ef83ba9aeb 0x1f4a6bcc3df0f39 0x35f63f98d7b83d6 0x2e926bfc3351aed)) (q (w 0x19da6c0c44703fe 0x360e3b6863b04b6 0x361617f83d7080d 0x15ba6c3c36b04ed) (w 0x17e45f94d8988ca 0x1f5431587d89b17 0x363e398866c9b1b 0xf7619a80ff07b9))) (q (q (w 0x21225bdc33516f5 0x5941da4d9185b2 0xb7c16c827282cb 0xcf428d87369b27) (w 0x267e19d899e9b2b 0x209e413887b0dd5 0x5961e681650811 0x365e0b381730c29)) (q (w 0x28926ccc3390e6d 0x146c29e4d9b8c52 0x367e3198a349b3b 0x36864de846f13cd) (w 0x27b428585a10c45 0x5826d1c9f31386 0x1d546d14da58116 0xd0c3a64da38ea2))))) (q (q (q (q (w 0xf7c66f4da78a5e 0x36ae35787369b53 0x36b608e852d1571 0x89c6d7c22b10e1) (w 0xd741b183430682 0x190c39885389b63 0xbd617a825e9b67 0x1d6c2ab8cf90f35)) (q (w 0x1d6c2f2879a9b6b 0x36e637186689b6f 0x36ee1ea875d0f3d 0x151a37dc6fb0f61) (w 0x17e452a4dbd8e8e 0x114c6de86549b7f 0x2de63b08b789b7b 0x1a345bc87331475))) (q (q (w 0x2d660fc8b5896f3 0x370622488390fcd 0x370e19b83390fa5 0x40608080fd1441) (w 0x37161a283470861 0x147628e851f1429 0x371e19f8391070d 0x1e726cdc6bb1b35)) (q (w 0x14243114dc98e5e 0x1fee3fd84689b97 0x1f526e6c1fd0c8d 0x37462348dcf907e) (w 0x318e0fe8c631b99 0xdc26bec1fb1af9 0x2cea6e6c32d07aa 0x81c1a94b3b864a)))) (q (q (q (w 0x5c4403810c9ba7 0x37561b9836f0fb6 0xf4c6ebc1930811 0x2b1e3528ac69bb3) (w 0x376e2a4864f0f1d 0x2d126eec22117b5 0x1d2c2a24ddf9716 0x3dc2ee89b29bc3)) (q (w 0x3796319867a9bc7 0x379e10a8229098d 0x19426dccdb90f5d 0x1b3c3c58aa70e82) (w 0x2de62338b789bd3 0x2d62631c0ed18c5 0x90463e4b598602 0x37ae0768bc098fb))) (q (q (w 0x10325fcc1b317f1 0x119c3344ded8332 0x37c601b845c9bdf 0x33662e985d519b1) (w 0x1562676c1fd19d9 0x40c2bf8b930e6a 0x37ce22a85468aff 0x5126fac7750f35)) (q (w 0x1d32018c5470062 0x1cc43344df78c72 0x37ee21d84829bf3 0x150a6fec77514c9) (w 0x3640854dff8a4a 0x380e588836e9c03 0x37f2702c5170aad 0x1fac03d4dfd8ee6))))))) (q (q (q (q (q (q (w 0x37c432847eb8fe2 0x1d2c0c58c589be3 0x381e2b3856b17be 0x38263c787410ca5) (w 0x382e3c6870f0f1d 0xd143b6825b0715 0x315e62b83849c1b 0x383e3a3873b1751)) (q (w 0xe12708c6b10e6d 0x2ea42b3874b0f52 0x33c08547a98232 0x385627d8a649c27) (w 0x299270bc2370cdd 0x318a70cc3d707b2 0x5fc62b4e1b887a 0x319c1a74c5782f6))) (q (q (w 0x26bc07183509c3b 0x387e3f987df0fa6 0x29926dcc5dd1b71 0x4fa710c5e70bbe) (w 0x66c2074e23831a 0x2992713c3071c4b 0x103c6ec83d10336 0x99c1a74e29880e)) (q (w 0x38ae196840706de 0x38b61ea875d1845 0x1f4a6c3cd87025d 0x4b4717c0e501d6) (w 0x38ce1958bb69c63 0x1fca71ac7350ab5 0x8e45104e379b86 0x219c2f84e39847a)))) (q (q (q (w 0x38ee233855c8be3 0x155a71ec4670aad 0x2c430b4d8f9b1e 0x62c3d84e3f816a) (w 0x390637987650f5e 0x390e2fc87c10f5d 0xbaa5f8c69717e1 0x1da420f841d18ae)) (q (w 0x390459842eb87da 0x142c38f4b319842 0x315e0d280a89843 0x2df2722c72d0ab1) (w 0x18e433b4e478636 0x18e46414e498dde 0x6cc62b4e4b8dde 0x393636a878e98af))) (q (q (w 0x191a727c6971b3d 0x2b12728c34f0e66 0x1ccc5194e538f8e 0x1eec3b28abc9cab) (w 0xb6416a866a957b 0x396641087de9caf 0x5240a2817b1675 0x396e1cb82570526)) (q (w 0x39760a4817b0289 0xa3a72fc3971415 0xe5c55f4e61846e 0x2f9c41b8448957f) (w 0x10f42c68ba49cc7 0x399e35c87909ccb 0x4643b7859f14bd 0x29f60888a7c9cd3))))) (q (q (q (q (w 0x190a6c6c6291b19 0xd4a735c53d0e62 0x39b60fe833301c6 0x2872537c5a714dd) (w 0x224421980470ece 0x1d9c6b04a1d898a 0x1b7457d4e6f8f0a 0x29405383fa95f7)) (q (w 0xbbc17981e49ce3 0x16c2ca81309ce7 0x1a84237867c8b2b 0x5e45a7467d8ed6) (w 0x29a63e48a68969f 0x1794334872b0f35 0xe0273ac4670eb6 0x240c64b43818712))) (q (q (w 0x844219867a8713 0x2ec2481c6330446 0xef42044bb1868e 0x386e3498e1a992f) (w 0x249273bc3450865 0x39e649189270ae6 0xe1a006c00d04c1 0x1eca73dc34504b6)) (q (w 0x151273ec5f70f0a 0x16ac2a54e7f8b36 0x19dc24c867e9d03 0x16560cc85949d07) (w 0x2a9c3c587410cad 0xb4c5104aa78d9e 0x66c20183b30392 0x3a1e03782949d0b)))) (q (q (q (w 0x2622744c0710529 0x13d43d745798af2 0x17a43cf4e8b89ee 0x32663ae8c990fe6) (w 0xfbc746c6f70f61 0x114024829287df 0x3a4623784a89d1f 0x19e2749cc570835)) (q (w 0xd0454a4e958dc6 0x83c10f887e9d2f 0x3a6e11182949d33 0x1ba43ce4e9d80d2) (w 0x3a863ac83d71d3f 0xe0c149806f181d 0x95c1c34e8f9d1e 0x1a422b84a69d47))) (q (q (w 0x2e0e1a28b829d4b 0x18c753c21b0529 0xbc1494ea98632 0xfcc1c14eab851a) (w 0x1241c34ead84a6 0x87c21a4eaf808e 0xd1c0914eb1841e 0x3ace58c856e8247)) (q (w 0xe0a75ac18b0add 0x155a75bc387030e 0x3ae62f28ae30e5a 0x3aee21d84411429) (w 0x2e4275ec4ff0915 0x18625c8c6850c4e 0x15ba75fc4ff0336 0x1522760c52d023a)))))) (q (q (q (q (q (w 0x1c2c1464ec388be 0x331a762c2570cf2 0xc4462b4cc78d0a 0x1592763c41d083e) (w 0x31640544ec98e96 0x12c2384c59981e 0x3b2e3a48c5888e3 0x3b363a5837b0add)) (q (w 0x3792767c4390905 0x2fe46074de58d36 0x1dc43c74bf99d8e 0x95c3508e8e9d8f) (w 0x2d42747c7490e76 0x17846e84b518d4e 0x3a3c5434dd18bca 0x3b2a543c2570d42))) (q (q (w 0x2a1c33d83210622 0x1a843b6825708de 0x2a1e10d8c788623 0x15bc70385250b6d) (w 0x95c3b68de498f3 0x37e66fc855a9d1f 0x3b2e0c585c90c09 0x3b4631386850c89)) (q (w 0x276c00c801710fd 0x110410386469da7 0x3b5e10f835e9dab 0x335e313868519ad) (w 0x243a76cc3c31291 0x13c71b4edb8362 0x3c769404f80aa 0x66c3ef4e3793b6)))) (q (q (q (w 0x101c20783cb1da7 0x11ce02584729dbb 0x22aa23ac04b08e9 0x24f465048ab8096) (w 0x322e31c8c8a9943 0x350276fc7c91985 0x1b3c6224d418dae 0x392e34e8e4a988b)) (q (w 0x2ec2760c76f1d81 0x1b5c65d4bb18ede 0x32460218c909977 0x296a6a3c5771a8d) (w 0x18cc67f46d18da2 0x171e3ba85c694b7 0x2ed267fc34306c1 0x1dbc5d44bb58c66))) (q (q (w 0x390e3b38e429753 0xfba756c7691d59 0x1a9c74e43ef8f86 0x3a963538ea49d3b) (w 0x3b32342c6851759 0xc645434bad8e7e 0x32f619d8cbc950f 0x2cd26afc7c91abd)) (q (w 0x1b647234b358eca 0x240e34d89028db3 0x2d8a596c5a51659 0x3abc54f4b5196a2) (w 0x2d8e4498c80953f 0x1472049c2650125 0x10a4731451d885a 0x2fe61c98bf89903))))) (q (q (q (q (w 0xc426e8c4ed1ba1 0x1d7c6fc43118726 0x33062768cc09bf3 0x312260cc8351831) (w 0xfc0804c4989da 0x15fe3b1857e8203 0x280a71cc0411c71 0x13b47104a038ec6)) (q (w 0x1d6e3ad8eb89c43 0x3aea666c4ed1999 0xf40274e478852 0xc7e3e6831e809f) (w 0x136272dc69f1cb5 0x13b422244d989da 0x13cc27b8678888b 0x12402586789cc7))) (q (q (w 0x39fe2928e7e9d73 0x3742596c76f1659 0x34e426c4dd18856 0xe7c035813e89b3) (w 0x3b3610189489d77 0x3b8635c86d70c8a 0x3442328c7470ca1 0x1d746e64d11846e)) (q (w 0x1d8412083729b9b 0x1a4c6474ee3865a 0x3b965888a3a991f 0x67a0aec08902b9) (w 0x168c30f456d8ada 0xe541c24ee78bf2 0x7ec0f587d89dd3 0x3bb602d812e9dd7)))) (q (q (q (w 0x3bbe4fb83d512ed 0x552778c6c719c5 0x1f243c84ef38306 0x1b1c6a78ce29deb) (w 0x3bde3e48ef50daa 0x58277cc0cf025d 0x364a77dc1b300fa 0x2544404efd83ce)) (q (w 0x65c02a812e9dff 0x1e7c170879a9e03 0x35a61a08d689e07 0xd82782c085059d) (w 0x1b1c3c84f079336 0x3c2e10183569e13 0x15245ee86a30ca1 0x1c7c26f87188ca3))) (q (q (w 0x37466e8866889bf 0x32da786c2ed0f1d 0x3ac6c04f0f81ca 0x1b743c0878e9e23) (w 0x32361ef8c8c9e27 0x56c0af80bf0115 0x1cc43cc85569e2b 0x160451d866d0cde)) (q (w 0x1a3412084670ec6 0x3c6602c8bd29e2f 0x6253cca7906c1 0x1b3400c46df8dbe) (w 0x40c7764f1b8dc2 0x3c761968b929ddb 0x1912365c6cb0dbd 0x33c71c46df83ce)))))))) (q (q (q (q (q (q (q (w 0x3c862368f189e3f 0x3bc0738b251c25 0x359c07387d2964b 0x2fbe5f7879e9e47) (w 0x3c96399872506dd 0x3c9e28b81030ab5 0x2782794c5f908e1 0x67a795c9230d22)) (q (w 0x1ca41b64f2d902a 0x7f44b0436d86ea 0xc3c634437593ea 0x257c348891298d3) (w 0x3cc61cc8e969e5f 0x3cce3e581b50c41 0x2f3a646c3351919 0xc8c5ff4bcf8ed6))) (q (q (w 0x80c5944f358d4a 0x3ce634f8e629e6f 0xe2279dcb2913ad 0x80c3224f339e66) (w 0xe6436f835a9e7b 0x3cfe3138f3c8dbf 0x1cfc19f8e8b1ce1 0x3cfc4ab8a290dbe)) (q (w 0xe641ae46df8c4e 0x28a479e89569453 0x1a0431386df0e8a 0x13dc3e48a690646) (w 0x3ce44eb86b909e2 0x101c1568b289453 0x29a64ed87770766 0xcd41e483f70f6a)))) (q (q (q (w 0x29427a84f706ca 0x39c64c283bf014e 0x337279ec7691d15 0x80c4ab8f3f871e) (w 0xcfc1ae4f4183ce 0x3a2a7a2c38f1e87 0x255a745c77d0f76 0x275c35c8f451e6e)) (q (w 0x1eec5344f479e72 0xf2419a83bf0d72 0x3d1c4b78e7112de 0x130c15f8a29130a) (w 0x3ce44eb86b90982 0xbf418287f29453 0x28a449e4a6990b6 0x2f2e13d8bca9453))) (q (q (w 0xcfc1a0867504c5 0x13cc05384f70e92 0x2ffc13d8bcb06b6 0x39c466e896e84c7) (w 0x1ae434f828113ae 0x2d5a131c26307fa 0x95c5ff896f05f2 0x80c59489d70d3e)) (q (w 0x1ed479e83f696af 0x13d427b89db1716 0x2ffa052c0a7014a 0x255a141c2850506) (w 0x1ae4052826316ae 0xafc1fe8283127a 0x29651484c10986 0x98e1ad87450dbd))))) (q (q (q (q (w 0xa1619783c1069d 0x98c4ab86df8406 0x1a0434f828113ae 0xc8c79a871f13a6) (w 0x13dc14180a5130a 0x28a449e86b909e2 0x98e19a836e814b 0x276c4c2896f07aa)) (q (w 0x95c7a08f3a8507 0x276c3a882370506 0x130426182bf0f76 0x2943e4893d0d72) (w 0xdca052c9211452 0xfb43da4283819e 0x29636b80a49453 0x2d5e4b783351819))) (q (q (w 0x275c5e5cba71cc5 0x24f40fc83011652 0x26144e986910d72 0x2ffe05286cf0dae) (w 0x3cec4e986911795 0xbe418e893d03f2 0x1ae427884f70e3e 0x904646431d93a6)) (q (w 0x2ffc3e4831c9797 0x28a218ec0a50d9e 0x238a514c4f509ee 0x15c40c689cb1dda) (w 0x1874310859b0b52 0x2d5a5ffc4f109ea 0xdb25abce8b0eca 0x7e479d4c0d81ee)))) (q (q (q (w 0xdac23d827499bb 0x179457185590aae 0x271c5ff89cf1ce3 0x192c3958731087a) (w 0x26dc4e58581144a 0x1a0466e869d0ed6 0x276c4b7875703f2 0x3bb607b856e99bb)) (q (w 0x8dc4e583730a4a 0x10f433f8e71138e 0x1894399872b0e62 0x289432589b71646) (w 0x273c59489d70d3a 0x1a0427984f509ee 0x271a738c75703f2 0x2ffe4e98c7117fe))) (q (q (w 0x2ffc4db869d1e75 0x2d5c4ed8cdd1ce2 0x7e4340826512de 0x39a44e54b5793a6) (w 0x11ec66088e30aae 0x9d417d830300b6 0x10ec33f823704e6 0x289432586250e62)) (q (w 0x13dc4e78b231b36 0x1db44cb88b109e6 0x26dc3a88c71138e 0x275c34e8f3303f2) (w 0x2d5c51489db144e 0x13c427a84b91976 0x29435c84c10986 0x274c18e870f0d02)))))) (q (q (q (q (q (w 0x130602d8c8e8973 0x1d3c3a88e8b13b5 0x1d943b68cdc9453 0x289411b86250cfe) (w 0xc0459489d704e6 0x1a0435c84f309ee 0x24f40fc89d30e1e 0x274c25c89850dae)) (q (w 0x296367831d014a 0x21aa18ec9851dea 0x2f3a25cc213044a 0xdc44eb823701ee) (w 0x13d427b8a3b06de 0x3b540794b2389e6 0x154e2a9866c96af 0x3c12435c21f10d5))) (q (q (w 0x9041b64bff8436 0x39c60cd87e299bb 0x19fa782c39106b9 0xf1c5174c9f993e) (w 0x14c4d787de9e67 0x9e40cd819305ba 0xc045b2840704e6 0x24844db81f51486)) (q (w 0x22c427386a50d46 0x3cd61e18681132e 0x33bc712c3051c49 0x3cee1018b2a9e73) (w 0x3cd64e78f3513a6 0x64c02f87e90fbd 0x103c11f80230162 0x2ab4180827304f2)))) (q (q (q (w 0x1a7435489d71242 0x1a0445884e708ee 0x3d061d489da9e7b 0x24f413286ab157a) (w 0x29744354f47878e 0x24841ce8e9706c6 0xd72435c4071e8e 0x10e421e89c71336)) (q (w 0x1a7c1ce89d7155a 0x26dc43583011242 0x18fc49e81251e7a 0xf3c4ed486b863a) (w 0x102417c871d0f76 0x29427884f7081e 0xd8c0f3886a936f 0x26dc0cc88e3073a))) (q (q (w 0xc7449e8f3512ae 0x7e443549c7939e 0x66447189c71242 0x3cd44ab89cf136e) (w 0x3d02435c31d127a 0x2484194871d0f76 0x13dc43589d30d4a 0x294053809d09e2)) (q (w 0xefc18e893d07fa 0xd8204ec31d127a 0x339c4e58ec10972 0xcfc4e784f309ea) (w 0x12e63b48e8a8653 0xca625c832913b5 0x101c20480d11d09 0xf3c3bb83b5004e))))) (q (q (q (q (w 0x346c5958bd7077a 0x265c45884e7065e 0x276c194895709cf 0xca651489cf0972) (w 0x1eec25cc4e713b5 0x1e2c4e7831d1452 0x1df425c44e7814a 0xc7451489cf09ce)) (q (w 0x276c3dd87b48973 0x13d427b83c707aa 0x272c7768b0c89cf 0x1d0c39c877115c6) (w 0xb1a279c4f309ea 0x2b2c49082a90432 0xcd467389cb1646 0x1e2c38a80a70986))) (q (q (w 0x273c51480a509e6 0x1e2a261c96f09ce 0x13ce3be84e78f76 0x12e44ab84c313b6) (w 0xc74052809d0652 0x2740528bb8813b 0xc763b78ba0813b 0x9da194c3cf080d)) (q (w 0xcfc78244b9847e 0x398c51d89d68987 0x130c4b7825f066a 0x24846f688e31596) (w 0xef449e89570636 0x29c1e78329077e 0x273c4ed898505f2 0x1c5c3e487bb0f8e)))) (q (q (q (w 0x29427884f70e36 0x4441c3409d813a 0x29e71787f2814b 0x1572194c221158d) (w 0x63468944f181ee 0x13de294843489eb 0x1da435ce590499 0x192a016c157005a)) (q (w 0x2140af48b18872 0x24860e38a2091c7 0x24f6003881b0411 0x21124abc21f06c5) (w 0xf24203496f8fc2 0x265e21e8b9c930b 0x1b0a4dbc3cf192d 0x185a35fc6bf095e))) (q (q (w 0x152a361c61509a2 0x142c25149c788a6 0x16744fd49cb8d3a 0x106420a8384939f) (w 0xc2c4188844882b 0x10665ec86428617 0x2a6c209811f0701 0x3b45b94413813a)) (q (w 0x275e4818b5c93a7 0x3a424edcb190ad1 0x2a2228c06908a2 0x27451e40a9813a) (w 0x28a604e8a509443 0x2f7a18ac09d0629 0x27454f4a3d813a 0xc3e04e830e94a3))))))) (q (q (q (q (q (q (w 0xfc254fc09d15a5 0x27460243f1813a 0x2a8604e8aa095a7 0x62591c09d181d) (w 0x2746544019813a 0x5e04e801696bb 0x3412007c09d001d 0x27418f4ba1813a)) (q (w 0x17be04e85ee863f 0x37a259dc09d1675 0x27462b4bdf813a 0x303e04e8e5a980b) (w 0x2cc262bc09d1c0d 0x2745fc4b31813a 0x316604e8c5897f3 0x2d3a553c09d154d))) (q (q (w 0x2747494b4f813a 0x1b2e04e86ca9953 0x2a6a682c09d1e35 0x2741884a9b813a) (w 0x31e604e8c788623 0x273a04ec09d18d1 0x31044f249cf8a4a 0x21b42f94c69846a)) (q (w 0x302c61589109bd3 0x381e3be878c9817 0x265a72cc199025d 0x1bcc33b458f8b1e) (w 0x398e0eb825e9cb7 0x3a2e11b83c70701 0x4ba748c3c70811 0x2a4c49c4e9382e2)))) (q (q (q (w 0x277c2c789ee9ddb 0x2e2c3c64f058e4e 0x27dc70d89e49e37 0x1241c04e1b925a) (w 0x2fde0768bf69e6b 0x2aaa79ac0471e69 0x386c4e142eb85d6 0x3cf623985649c37)) (q (w 0x1ec430086f70151 0x15aa37bcad30f66 0x27b27a0c0470096 0x3d1e3a8875515ce) (w 0x3dc7a38c4f13c9 0x212c3a7846f18ae 0x27fc3aa89ed171a 0x26444f98199024a))) (q (q (w 0x2b9c4f24c4f8ea2 0x313c4e1805b179a 0x27cc0cc875513da 0x3582627c7511322) (w 0x1b4422b8e371b8a 0x392c4668c450c66 0x3d1e3948c169ac3 0x8d47a38d6113ed)) (q (w 0x1d3c2ce89e501da 0x1d544f68b8d1096 0x58c3024f478ea2 0x18542ed810f0b72) (w 0x21142ee88591012 0x11942368c79107a 0x10e4245848709f6 0x38c07b853117ba))))) (q (q (q (q (w 0x1a5402d8595025e 0x313c7a389c30b6e 0x1d3c4f989ff0332 0x1d4c4c8884b024a) (w 0x1d443aa89ed0eae 0x272c2268e3693ff 0x2cfc2d0846f1c96 0x27b45c6846f0b42)) (q (w 0x2cfe3a787510eaa 0x10e44fb869118c5 0x1d3c11a89cb1ac2 0x16845c6846f1096) (w 0x27943a8875513da 0x27b24e5c751167e 0x27fc3a887551cfe 0x313e34b8bde967f))) (q (q (w 0x386c3a88b8d15ba 0x27fc30489cb167e 0xd241d38751125a 0x114c62249cb824a) (w 0x2cfe5ec864493ff 0x1e32631c7bb1689 0x35863be8c798f76 0x272a65cc6c71971)) (q (w 0x6443749cb9ac2 0x3d1e34e8be09c37 0x31127a4c0f7025d 0x1a7438b4f4b8872) (w 0x28cc4f44f4d8de6 0x28ce51989e09e9f 0x2d127a8c50b0c39 0x1ef45f94f538efa)))) (q (q (q (w 0x1bcc7214bf38efa 0x3d5e3e4878c9eab 0x1a4466d4f599396 0x2b7c4fb854903fa) (w 0x1d544f685250e4a 0x336e3a889e51eb2 0x22227acc7bf0f19 0x3d6e00b8019001e)) (q (w 0x2aaa7aecf591395 0x336a555c7c30de6 0x642184f5d9eba 0x11642658f5f802e) (w 0x2aac6124f6188b6 0x1a5434889be9ec7 0x336c3be8f5c9ecb 0x3d76694878c99b7))) (q (q (w 0x1d4411a89cb07fa 0x6400d4cdb99b6 0x22427b3c017001e 0x3da600780170032) (w 0xfb43a98abd1255 0x24b44e58757122a 0x39da4e5ccdb0ea2 0x14b43a64cdb868e)) (q (w 0x2fb46e289031cef 0x2b7c3678c45158e 0x23343a7869b0c66 0x272c5c6884b04ae) (w 0x2fb63a8875513da 0x1a3c3928ee10f1d 0x1d544f68bd51386 0x1d445f689f70ea2)))))) (q (q (q (q (q (w 0x7647668b2a9ed7 0x19dc271870b0dea 0x1a7c71b8b7717ba 0x2e2c3bf87810f0e) (w 0x95c3a78f6b0e82 0x27b44e58b8d1096 0x2fb44fb89910eaa 0x1e3a385c751024a)) (q (w 0x27b433e8b778e02 0x8d442582570eaa 0x2e344e5870b13ca 0x279411a878d0ea2) (w 0x270a5eec7510e16 0x1c2c4f28bdd0b1e 0x1d443938bed13ee 0x3aac52380748b1f))) (q (q (w 0x1a7c3e483230526 0xc441c98257024a 0x2e3442589cb0b1e 0x1d443aa89ed119a) (w 0x5ec05f81c28623 0x3b0205fc15b02be 0x94c054458f8bfe 0x95c66d8de48e17)) (q (w 0x11c459d8b308e4f 0x2af433c8e4107e6 0x309412b877d0f76 0x291e34f86f31d72) (w 0x1b5c0078233051d 0x1c7c38c84df018a 0x1bdc3d783250bfe 0x1d0431980c58f76)))) (q (q (q (w 0x95c6c18e490cee 0x1bcc75c83490e9e 0x272c1888a470d3e 0x25d47998abc8467) (w 0xc441de87570466 0x1b5c52089468467 0x1eec6ef8a6313ea 0x1d4439483bd0466)) (q (w 0x1d32119c7530622 0x1a6c3198b490e4e 0x3166c180c49663 0x1a7c3798e491d72) (w 0x149412b877d1662 0x8cc4c7898912ca 0xc444e583490e9e 0x8ce3ab87550ea6))) (q (q (w 0x123e2a2848f0a91 0x18ec07c8451001d 0x322c2ff87ab0e92 0x19f47a085650cf6) (w 0x16746d6846f0d42 0x3d8a228c2570a4a 0x336a3d5c3830e8a 0x1d2412b867b1d56)) (q (w 0xe0c3a28aaa9693 0x2f7612b83ed0726 0xc4477b89cb0e9e 0x27aa5f6c7570466) (w 0x1072645c7530eaa 0xfb41c987c30646 0x2fb43a9875712f2 0x8ce18889cb0466))))) (q (q (q (q (w 0x2fb63aa83bd1311 0x261a6d6cabd0621 0x39240624ecd877a 0x1a7c37987bb1ea6) (w 0x95c5f683490e9e 0x23f2062c3111396 0x440048013077a 0xef44b240c5818a)) (q (w 0x263a062c757018a 0x1df40628e49877a 0x261a062c7530622 0xf1c0628233145e) (w 0x3143948c6f1b5a 0x36b45fb89e29b5b 0x3163a98233018a 0x19dc4de86331e09))) (q (q (w 0x95c34f86f30cfa 0x3144f889e712ea 0x8cc18889cb0e9e 0x3163ab87550ea6) (w 0xc440628bdd1ded 0x8ce3ab874f1396 0x2f7600880091111 0xbae3df877d05d5)) (q (w 0xfb41c98b8317ba 0x1d5c062823312f2 0x272c3a783110ea6 0x8ce1de8990818b) (w 0x2fb2188c3bd11f1 0x8cc3be87bd1b16 0x2fde06287510e9e 0x2fde5fb87531c91)))) (q (q (q (w 0x1d544f68e7f0189 0x31bc4f24dad8ea2 0x1d445fb87291b5a 0x1be431c867e9b5b) (w 0x362c52389ca8c73 0x1d3c6d6877d0f7a 0x31ac72146f9818a 0x362e379867898d7)) (q (w 0x39262388dad8d3e 0x22ae33f88ab0ced 0xa32635c69f18d5 0x31aa782c1e705f2) (w 0x1aa46104c6b8de6 0x3cce63789e29843 0x295423987c11ea1 0x322c2fc874f0b36))) (q (q (w 0x3ccc37c80c5171a 0x1ca45fb86f90ea6 0xe4c62a87b28df3 0x48a5fbc25707da) (w 0x2fdc1c083830bfa 0x48e12b83ed0726 0x316451083210845 0x2fe448743219d5a)) (q (w 0x212c06287cd119a 0x108e3a889cb0df2 0x1f143a781231849 0x48c2fc8bf28247) (w 0x108c4e581250e9e 0xc82091c6f9018a 0x1ecc5c1874517ba 0x25e42fc83ed0726)))))))))) (q (q (q (q (q (w 0x108c3e281231916 0x31437c87530eae 0x3baa062c74f1396 0x1a4c323412381ce) (w 0x119474a4321887a 0x1c941904423846e 0x1be603281448643 0x4fa4e5c69b16a1)) (q (w 0xe041c38b491542 0x2886032839704ae 0x3a125eec06d0151 0x1c943234bf38326) (w 0x9c0738d7a97ef 0x31563948351069e 0xf1c37185dd0f69 0x1ea623987a898b3))) (q (q (w 0x2a7a566c24f1599 0x19ea6bdceaf15a6 0x1b7432b4e8584b6 0x11c42468f4c9d2b) (w 0x12365f886cf188a 0x3cce38b80cb0e31 0x1fcc7a6c3071db9 0x1c8c3948d3102ca)) (q (w 0x3d8e37e88aa9ea7 0x15a27b5cb3b1415 0x1d143a183850f5a 0x5c00c88848f5b) (w 0x3440794f6d801e 0x3dc60d680a89edf 0x2b9a7b9c01711b9 0x9540544f758b3e)))) (q (q (q (w 0x2b0406585129eef 0x311464187170e32 0x1eba38bc6330d2e 0xc82560c7850bfe) (w 0x69c0544f7983fa 0x1e0430241b7836e 0xc9c3904f7b8ade 0x3dfe30080a89efb)) (q (w 0x151a7c0cc910911 0x95c1c04f8388b6 0x3de44fb4f85872e 0x3e2666d83869f0f) (w 0x3e246f24f8b98ae 0x3e361a2887e9f13 0x39da7c7cbb1070e 0x2ed401b887f1b8a))) (q (q (w 0x23343678c4515be 0xf0c5214f918c66 0x3e445da82151292 0x212c394874f0d9e) (w 0x1d444c8875513da 0x95c5108f889f27 0x3e4c4964f89872e 0x23343a786971f12)) (q (w 0x1d544f6884b0232 0x3e563a880c511de 0x1d447cbc2f113ed 0x3e2a7ccc7511322) (w 0x95c7c5c69f1442 0x1d3c7cc892d072e 0x27b44258119119a 0x1d4406288ef0eaa))))) (q (w 0x1f1c3048da29f33 0x27b473f89e50642 0x27dc0fe8f990eaa 0x3e3a6d1c7511f2a) (w 0xe5c12b869f1442 0x7c7c119119a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(6,1035923583082487941),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(22,60452489807402487522656393),(24,65289853518022462789566597),(39,1582191373794627758048966672064521),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(57,756688309946753156),(58,900803498022609028),(59,900812294115631236),(73,116558971207721),(74,14942214005766452543494),(78,7563944286425543966854),(82,74355727132375418844422291),(83,14124629646585805067005501169647878150),(84,95668115996806),(95,8265006122472333050007),(98,7986389017),(107,864790645533081752),(110,14631002263),(121,207993875130454222513822023684),(124,75566940325728392431321220),(128,1764762774112797123438590556241924),(133,10256632915856673923090),(134,10256777031044749778962),(135,10256777044239291965458),(144,819742003801809042),(145,982950083301467680192250159110),(148,1053962173800874068),(174,923333042105458842),(178,549474892694044703),(192,468400752277372933),(194,122610177499282),(208,16779092141),(219,869290396399902854),(236,8707917141872414662796),(239,15704875175),(251,3837138964855463813125),(279,1026919682631073957),(281,1144019866924589109),(282,16845357141),(292,10846928735012546469922),(293,10847144907794660253730),(294,10847144912193109418018),(303,819750800968704162),(304,1035923583082487970),(305,64875347238950),(310,3246910701343672049684),(312,17614218285756137261368010798925365268),(321,4353679326865300561939),(322,3557138468),(335,396363501889232916),(351,130307833151588),(358,8707786535833684967581),(373,1148524020201087110),(374,16846069956),(376,55529699713065),(378,1076460377775333538),(389,12064458881523320717328),(391,97318390186118),(392,105563585749045),(394,106114751643782),(398,7932955736791659724953),(399,9408852893623653761158),(400,4390779999839381168164),(404,125909249466537),(438,34088551759894),(442,8486529193584326156325),(448,855785096552431766),(452,128657491853468),(468,69823350808617),(469,8264956587270854148140),(470,12953510069),(471,138002400739352),(476,802215371812533100444062482436),(482,10883876259756947587076),(494,64874877280281),(503,1148555360443310255),(504,1148524020670529670),(521,5213111640692832034953682929107078),(522,77682560577619534917410966),(524,1125957088226066500),(529,1044962114592628775),(531,89070240825411),(536,887298196832829572),(537,109412279795844),(538,950348591616016516),(539,1022406185653944452),(546,1947346557157528768147616300138502),(548,11953868503918762827780),(549,11953940561512800755716),(552,631423777496814392977974026409),(558,954875284611965060),(559,1026932878649892996),(560,1026937276696404100),(561,1026937276964839556),(564,179226167279687),(565,179227241021511),(566,179227241136199),(568,14362935495),(569,15436677319),(570,15436792007),(582,1153061707843412182),(583,117112082866375),(603,14942340130748496445506),(604,3837386664484639416328),(605,923326993851793540),(608,3726571092053426774041),(609,12282405017),(610,986377388634980484),(611,1058434982672908420),(613,128657491853447),(620,32040076422540174180368404),(623,1153052362061488304),(627,17114808556),(632,5571448186699267104838),(633,2089196),(634,116559508078625),(635,959382729979379844),(640,1513254010118275088),(641,1513262256791060496),(649,1008921229187940496),(654,262469585527588075253608267780),(657,14942268070955837972498),(666,2097252),(672,8560320693827207323812),(681,292185285143130405016711774231),(682,292185285143130409415026720791),(691,999917878962077846),(694,237708063293524588112805756934),(700,7896071203610115440665),(703,3579091736497542848537),(706,123159664853081),(711,9408825884121054503059),(714,3578997148809330630676),(738,235228555994759613458237407236),(739,572010485097603098),(759,584378428746742609997659922589),(760,14462814860124271362078),(761,12913288357382577635358),(769,1008928926708973726),(770,1144037465621479582),(771,1144036915530088606),(792,53332220174368),(796,9408947492308324499622),(798,1053968771944571042),(808,8707894650265174311064),(818,3837251552646923583513),(828,1071984270166769830),(830,8781690628810659405990),(834,486445391383535689),(863,200118431940652),(865,436900846807654432),(869,1067479020399337635),(872,125909249663177),(876,923333042709495965),(879,6778429485),(885,1648378493627318318),(886,1648386740300103726),(891,633902378359595173931130159238),(892,7969822195092963901573),(893,77380661420849021597499567),(895,1144045712696983726),(901,6752269531134546804870),(907,633900866759553770678539518167),(915,74357461333486680052932740),(941,4685909892270431715390),(976,69826371108926),(977,3247009800328629886996),(980,42706621988175374125989668514421989529),(981,42374132410399674562227208282933870711),(982,631425289207495738173727105174),(986,1153061708313116862),(987,65289927187904618030112904),(999,2028404381750012634529708617285636),(1000,56629211357225),(1001,14499438098204019703812),(1002,14610298737421724516418),(1003,222849155601905810708910620676),(1004,14647012050793696116740),(1005,14794586003383372529668),(1006,14794766178158820032578),(1007,14610172612439680614406),(1008,15089733908562725355524),(1009,15089787958356128956422),(1012,3252489),(1013,193141617416327572405648146436),(1014,3219725),(1015,138002401067072),(1016,14351918195407746891782),(1017,14462598659850004201478),(1018,15052948535398095282194),(1019,14794640053176776130566),(1020,688333048816540419273290604562),(1021,212949263467218820030055710726),(1023,3219733),(1026,3252503),(1028,3350807),(1029,396363501956341780),(1030,3219739),(1036,74356870862036485904154771),(1038,3350821),(1040,3252519),(1042,3350823),(1043,1346637318593495086),(1044,11145132046658270196459551353708275680133247008774),(1046,2498849),(1048,3350833),(1049,3246811622151467204613),(1050,89070240825351),(1052,3219781),(1053,3252549),(1055,3252551),(1056,3285319),(1057,3318087),(1059,2097357),(1060,33551602663466231138893870),(1061,17047142519),(1062,262472305979671137239970709570),(1063,17181114392),(1064,15053020595190753755202),(1068,3219805),(1069,14499618272979467206722),(1071,89070240825423),(1076,17248010319),(1077,2068998914540794743476858210353158),(1079,900808995714924616),(1080,774708206148550700),(1081,756693807639068712),(1087,1144003375592931454),(1090,1026909785281298532),(1091,89070912028804),(1092,1035916984536039526),(1096,963859390498111574),(1107,954852191243370580),(1109,74357719596934553090203814),(1112,887268507200036900),(1114,122060489269402),(1116,810737003167514676),(1134,729666712316706840),(1137,95118293155973),(1150,864780198695960640),(1153,74357461333478982599090322),(1165,819744202422255670),(1168,12961311711839042777250506621497425924),(1179,423386199433338905),(1182,1338767792904755849467804898082820),(1192,106115154485412),(1195,101167217844357),(1204,7859258820392257634436),(1207,12064467880474358890500),(1215,571991241563496474),(1218,35738154885168),(1226,531458844581601302),(1227,30528623955077412745027609),(1228,1026913084486623269),(1229,14295793843),(1231,549504032503906339),(1233,4501537037571811065906),(1235,130306423800013),(1237,117112082899085),(1239,14647012061241271173124),(1241,67103352950441143751065734),(1243,69823350874144),(1251,125908578640073),(1253,69823915709445276012167301),(1255,125908511531209),(1257,3579051192005664382998),(1259,609136323243927384943985213586),(1261,628947897159993720095984803990),(1277,1031443076219551945),(1278,123159665344601),(1279,127008962683081),(1280,123159665246297),(1281,3468384250457521315862),(1282,3579064714899979952159),(1283,3579060208551909056537),(1284,4058752127206357917737),(1285,8523224525002375504008),(1286,7379512873936181411912),(1287,828761849185280169),(1288,193133457167108237248782532614),(1289,9445804950009054306449),(1290,2150158270771006118228631549427716),(1291,144296506903552030783294527340900364894212),(1292,105565935550609),(1293,32989040254996),(1294,77077212341178725563400278),(1295,4026966052),(1296,4990047236498757693006849277739141),(1297,1026915284316102803),(1298,3984965149814423920681),(1299,486445391383207977),(1300,1013405584475758726),(1301,8707655931444088512657),(1302,1153045214564450449),(1303,436884902144081945),(1304,4026966036),(1305,68916593515856473413271593),(1306,1044961022799421613),(1307,887257510808535060),(1308,90713736257586),(1309,463904850171019305),(1310,628947897159993720095179522198),(1311,1153027620231028896),(1312,454896551270432813),(1313,270245118056177705),(1314,99517145055385),(1315,1148544912935166071),(1316,1049448671051579432),(1317,4058752127205888016406),(1318,193140408490553001469529890820),(1319,126457260343401),(1320,74355727132375418508853392),(1321,14497259667),(1322,9076798002144061595846),(1323,100065961246871),(1324,7268485587786221010952),(1325,1062976521022054601),(1326,12349513875),(1327,9076770979996407218326),(1328,571992890830938160),(1329,17181958380),(1330,2150158270771006118235229424582662),(1331,572024230804963383),(1332,17614096554156082120668578286408024070),(1333,1049449226176331828),(1334,959364587500781715),(1335,1153045213960806560),(1336,954858789118541908),(1337,7379458828537267028020),(1338,8560302678878136615048),(1339,833258850064269364),(1340,15839174820),(1341,2449687),(1342,64382716314359581811826824),(1343,69218419556783805007446152),(1344,140754267447469),(1345,97318120980524),(1346,3320801259330159706135),(1347,6789181034780523896965),(1348,9408839395470833500310),(1349,3726638667490998689812),(1350,47834460618772),(1351,574473094970082794893887996036),(1352,14698610901),(1353,17181917357),(1354,828761849185247395),(1355,99517749076121),(1356,4706083584322330994628697533776004),(1357,869292046204256390),(1358,7121271975400382447766),(1359,609123930057148854766536884358),(1360,105015240040582),(1361,869295345141883030),(1362,30240126828564),(1363,17181745316),(1364,574469467638996418572978274436),(1365,1148555359436677303),(1366,56631627382820),(1367,9076626847213192241302),(1368,8560320698775009566884),(1369,8412580045369423429668),(1370,1013416031379914912),(1371,118761551593619),(1372,8523368657784919367830),(1373,2679063),(1374,17114652862),(1375,70126220757662197494259848),(1376,9445881518900173824215),(1377,9408668240540568117398),(1378,1153049061915730089),(1379,125909249368228),(1380,101167217877155),(1381,12148121763),(1382,70126146975197199200444552),(1383,1031425481348817032),(1384,8560118008751278309512),(1385,1148522920622030982),(1386,8560118009301034098824),(1387,7416419876731041898632),(1388,1153045213155164313),(1389,1153045213155139737),(1390,17248010336),(1391,16846200958),(1392,1153045214564819104),(1393,572024229395619902),(1394,8302007697010741919880),(1395,14497276117),(1396,130305013612608),(1397,1153027618821636249),(1398,1031425481885761705),(1399,8597088067438211022912),(1400,1144037465016746073),(1401,96768634470564),(1402,1062977070777532579),(1403,2048225),(1404,8523395679382683590806),(1405,140203102052525),(1406,7932955736791659724950),(1407,3557064724),(1408,1044961020786090148),(1409,1044961020786090153),(1410,8560320691627378450601),(1411,8707908163813708046537),(1412,9076770979992178516051),(1413,16779059373),(1414,8523276310),(1415,141301472034900),(1416,69825297104947),(1417,571991241563455530),(1418,3837319124235667931153),(1419,4353854988144777797654),(1420,139653010940059),(1421,499958389490360388),(1422,35738288791561),(1423,70126220906306276448059542),(1424,50583374045204),(1425,869299743725060230),(1426,14124386227962115924295612256487645190),(1427,140210792108072183817423701499176711929860),(1428,59380540940324),(1429,4362510372),(1430,8523364151435908800665),(1431,14352044320389790793794),(1432,619044377104023640624369950889),(1433,138002199421054),(1434,9445881511203122495678),(1435,77078097843478997297979561),(1436,8560248627436069265541),(1437,97318121750662),(1438,120411020501188),(1439,1125957088226066468),(1440,1108014716520554694),(1441,1153052362263036112),(1442,17181917413),(1443,74357129233564152391524505),(1444,609136625549169268745078964393),(1445,1040457422299799716),(1446,14698586308),(1447,797232802361991302),(1448,70126147164348933305843845),(1449,9445602264932320223377),(1450,382838957232390169),(1451,1159776240684575314030217704103534202957479942),(1452,3800484178484351311913),(1453,64874877435911),(1454,609137229680181815514833797252),(1455,1040457422434017446),(1456,74356870835014338048475289),(1457,415961757322706005379592093700),(1458,292766964148150304),(1459,3557138473),(1460,9076838540034976899143),(1461,554002134774620196),(1462,8560320698774203957381),(1463,17181802723),(1464,328785314464317460),(1465,3579051192003785310228),(1466,3579091738698311180320),(1467,17249026287),(1468,3800421132488084480041),(1469,64874877411369),(1470,8707786537483153735837),(1471,35738289020969),(1472,255045572327589054522597621764),(1473,9076653869361651851427),(1474,572010483352510489),(1475,1153034217501991065),(1476,55529364168749),(1477,17181925502),(1478,17047535735),(1479,382835108740366361),(1480,4353895527688249614374),(1481,391847256133091353),(1482,9076626847213796245567),(1483,17181950078),(1484,35667149065323534627446819),(1485,11073495093),(1486,3247009808025748152345),(1487,8707903660214080315556),(1488,9445602261084834889862),(1489,3726679202636424093716),(1490,31435797948646748888268820),(1491,752158315597078564),(1492,7969961829224420925593),(1493,9261238420732495978649),(1494,8191322751510859112615),(1495,3394597273063037247508),(1496,968375087236694163),(1497,7969961814929762885768),(1498,129757876101284),(1499,12148162597),(1500,1933537),(1501,414377898519330841),(1502,125906229543085),(1503,923334692245373085),(1504,454893802491289620),(1505,1582191373794443236556237485244420),(1506,553993337607725076),(1507,292183169190877664491053064261),(1508,574474001664461016664517189785),(1509,69825901027369),(1510,382835107532316680),(1511,71939609662749817773015190),(1512,74357129229057803381031049),(1513,31435650374687562276151304),(1514,14430150857),(1515,4362510356),(1516,2048109),(1517,106115020169380),(1518,7416374830838089588870),(1519,17181769957),(1520,1148545463832297670),(1521,70125113957525223174881433),(1522,4353710854812276760623),(1523,14351864145614343290884),(1524,4353868500592994476102),(1525,905324691513983121),(1526,963875881360007221),(1527,4990007617582793217391287194861591),(1528,140203236565190),(1529,11145031676969329415328679643775731340345331466244),(1530,9076798002144061571095),(1531,535985537040285732),(1532,9445602261084029558918),(1533,4353827965997123420182),(1534,553993337607725124),(1535,8707655931444424056965),(1536,129208187396260),(1537,129207985578148),(1538,869290396399935622),(1539,32989040255012),(1540,334877398370301189759007086386948976476322),(1541,1026915284315185189),(1542,83017289097254),(1543,69823435900436328175698054),(1544,9076798002144061317270),(1545,1076430138118160446),(1546,7969961814929762943129),(1547,454892702778335252),(1548,3286111874179291240596150509764612),(1549,50583374045252),(1550,454896551404675113),(1551,1153027620231053345),(1552,9445804946159153053865),(1553,531458844581601318),(1554,14362787959),(1555,554626153516774707917492453380),(1556,463904850171043881),(1557,1026915276597567525),(1558,8560081976655522889765),(1559,123155503587413),(1560,486445941138989091),(1561,972865490711134217),(1562,8523395679932774949014),(1563,193137990638882247014325813254),(1564,9076838540037124382759),(1565,8781690636508180562086),(1566,7969885235041178214486),(1567,9076870067985376362662),(1568,16846094549),(1569,9408902454662783312048),(1570,15504023748),(1571,257522056942901639629253148693),(1572,2576128491667288936085706539925510),(1573,382838957366747161),(1574,9445804952208077758609),(1575,17181761765),(1576,8412471985915394564120),(1577,8191327264457341984921),(1578,973056839557686194383595315206),(1579,5152341173534668555019712390946966),(1580,1153061699789250623),(1581,1004372544080232510),(1582,115708966064848249896642402167256806195206),(1583,1062976521021980836),(1584,1153061707440644297),(1585,17114808549),(1586,3984965149811403948052),(1587,486445941139071012),(1588,139654822822014),(1589,77078097838972098397413542),(1590,8449410519962276364451),(1591,382838957232504857),(1592,3984965149813551734820),(1593,3984951630217771032612),(1594,31435797948646749693878342),(1595,30528623955072464741277704),(1596,2089210),(1597,1112518865702125732),(1598,35667112099754152328241177),(1599,10293634499191645536262),(1600,207996898847158477818741964804),(1601,8781695141208057897161),(1602,9445881507353825304736),(1603,4353927054535982620710),(1604,1026943871617933408),(1605,15436791927),(1606,8523276326),(1607,3726571092053426774024),(1608,3763523139640452431888),(1609,1582191373794258791633498526580740),(1610,9445881521099733712991),(1611,35738289086496),(1612,7951019038277249810684646955024390),(1613,48380659310599),(1614,314460346467187013344116736004),(1615,609138438938069845619039060134),(1616,1053962173263740972),(1617,140750373781548),(1618,2150098839976533167854894152990724),(1619,2251510887994791519974630409420804),(1620,58337681387912967446831238),(1621,274854729019061305799199555590),(1622,21103888009982114734779485821702635526),(1623,3579064713801475137568),(1624,1053962173263904832),(1625,1053962173263806516),(1626,17181343796),(1627,414379549934125075),(1628,130306759196736),(1629,130307833151532),(1630,463895503181217827),(1631,3579064689608527872017),(1632,2576128492272046993798200480104454),(1633,2097325),(1634,30528623955072462795079700),(1635,4353895527687310065702),(1636,463926291654434857),(1637,252563344724350988826827685894),(1638,2576128492272047016320048250077190),(1639,8861301564168602421879240508575940388307591143430),(1640,4353900032386247475235),(1641,123314344747336099095494722),(1642,17614238568164229386743440200291106820),(1643,463926292661215268),(1644,17614238568164229386743450646725435398),(1645,109413689352324),(1646,463904850170945558),(1647,69825498636350),(1648,1035932928931324066),(1649,1053962173263822902),(1650,586837986629301299864293244969),(1651,69825498636353),(1652,1067479020399394868),(1653,262470492148165809933201719312),(1654,486445391383273513),(1655,119688341966159519812812806),(1656,688333048816540436867087261714),(1657,4686022498752112500783),(1658,112711552991389),(1659,436884902009765913),(1660,9076843046387409870919),(1661,3837125451857222836232),(1662,1925349),(1663,12148048019),(1664,69826907463703),(1665,436899197540278292),(1666,130306759041187),(1667,38385682439273085002948645),(1668,1053962173263708200),(1669,572024230804963393),(1670,46733606690841),(1671,101167217877125),(1672,9076843046387409870887),(1673,116559508144280),(1674,46733271146521),(1675,302093036734689096261987229717),(1676,1144051752762114092),(1677,69826908004383),(1678,67078128689202),(1679,69827176611919),(1680,1744450650320982405170890815881220),(1681,427891998285537300),(1682,572024230804463647),(1683,40877614983828106290012294208568352850),(1684,17248010304),(1685,138002400968756),(1686,292768063391211537),(1687,16779141293),(1688,35738154819625),(1689,6641602555494697173033),(1690,35738154696735),(1691,35738154688537),(1692,48384216424468),(1693,17180901461),(1694,15906078820),(1695,172883050090956037222796190724051727155206),(1696,15905620012),(1697,6166110030382789580446917625937936),(1698,1153045214564786336),(1699,51682885672982),(1700,130304208306228),(1701,1130532163559194708),(1702,8560329705974398525551),(1703,2097371),(1704,17181605972),(1705,4095645585116200509448),(1706,468400752277348360),(1707,7231902889800170012805),(1708,980472087565787576298069237766),(1709,19607695129203419520865495694713159684),(1710,35737148137504),(1711,12953387048),(1712,255),(1713,100063477383175),(1714,8449428540408904204332),(1715,50583441154115),(1716,819754649997312054),(1717,53332488683599),(1718,31435318297265438485454873),(1719,292766963879583761),(1720,4686022498755132506159),(1721,12148048035),(1722,14905257468874591666192),(1723,4686022464116690862106),(1724,572024230805094455),(1725,631423775762676315617599103120),(1726,12961311729172319095035640455412973574),(1727,572024226576678938),(1728,31435797948646747076198405),(1729,1071984270166646947),(1730,571992890830872617),(1731,2109588495269298967992738181750792),(1732,9076798001593969721415),(1733,1148545463832068262),(1734,2048768509300306193827614299308036),(1735,292185285143112391168226803750),(1736,33551602663466231138893873),(1737,499956736397221924),(1738,549504032302604307),(1739,436899747295649815),(1740,4501537032622733451283),(1741,481942341511651369),(1742,396363501016350739),(1743,1044962122512375981),(1744,8523404677778193956936),(1745,628943363392914143423492431913),(1746,7527046289180872278148),(1747,9224480046622621212819),(1748,69825498636343),(1749,4501537039771236974642),(1750,1148544911861424294),(1751,69217681669002059599462444),(1752,125906430894124),(1753,32644834507276465109377092),(1754,40878466961410817424006821977403351122),(1755,572024230268117079),(1756,42540468498610612043376402009982492742),(1757,572024229194113079),(1758,8560320693277451428004),(1759,77078097811945552831226054),(1760,9777152703221035737092),(1761,14499438109751106387972),(1762,887309743919513732),(1763,9076622342513851834518),(1764,572022031244574771),(1765,1153045214162165920),(1766,571992890495377430),(1767,12064648055249806393410),(1768,172883050740102098074403659647592524513352),(1769,454892702778163205),(1770,160627567726412864958653021312499385942020),(1771,436884902144081951),(1772,436884902009823263),(1773,1126025815219912869),(1774,125907034874025),(1775,17181745278),(1776,14497259699),(1777,65289927305007552445276183),(1778,9076838541686392299686),(1779,8671001134076987064454),(1780,15053110669932885622814),(1781,3726625139097782788121),(1782,436884902143983641),(1783,35667370430758769427931209),(1784,584377824689863854081204355237),(1785,972894631594893445),(1786,572022031244836955),(1787,9224480051571229081778),(1788,33249297426088779860983830),(1789,31435797948644000713482310),(1790,2576170576490284032236265043787782),(1791,118761685950660),(1792,10256632927401948676119),(1793,4686004471159463534630),(1794,4353854988144777797702),(1795,2097407),(1796,129757943210148),(1797,2048233),(1798,1040435979809480854),(1799,8375794705194437501081),(1800,4353931559784541732914),(1801,10256632915856673923093),(1802,144295842289544234805191366354358583296006),(1803,6161744005855139651654),(1804,21103644591356310488466182758950109190),(1805,70730204146716229030150216),(1806,3984965149811873849380),(1807,106179065827373837923690248959914928029700),(1808,2150175607069896720337866078683142),(1809,828746454143139873),(1810,436884902009741329),(1811,436884902009708561),(1812,144295842289536806560234485352461299482630),(1813,35665710034617308832768041),(1814,571992890495377446),(1815,118780098020886115820675078),(1816,7971204877374129493704384326991878),(1817,12147122213),(1818,4353827965996116631574),(1819,1144042962843959422),(1820,1582191373794258791636246970105860),(1821,35667112131297494144983062),(1822,35667112131297494145056841),(1823,436900846807162889),(1824,1153061709118496927),(1825,1148555359906701527),(1826,4538430518571532214294),(1827,2150185509078721673959301611405318),(1828,9408879926766961238182),(1829,129208120172745),(1830,2048205),(1831,127008962420909),(1832,3837377668281373466660),(1833,1044958822568140969),(1834,454917992216961065),(1835,4353900032388126613551),(1836,3579064702802667421704),(1837,9408947490659057287334),(1838,972878685253345416),(1839,8523220017553987543176),(1840,8560081976655388672039),(1841,819750800968704165),(1842,3837377677628094578708),(1843,2097261),(1844,968391031162069145),(1845,32644834507274265884655636),(1846,454892702174224403),(1847,1148542164492017842),(1848,1012664271464551554390421651462),(1849,8338788606713825362083),(1850,38387453524891685003911241),(1851,9224480046622352752787),(1852,8265105231901643972648),(1853,9076838516946373992598),(1854,9445881518899301408958),(1855,15101255893),(1856,117111478845593),(1857,74357719596934553291792550),(1858,74357498236005667501957283),(1859,70125113957525223174865041),(1860,70125113957525223174865049),(1861,828762946816958503),(1862,9445881521099733713071),(1863,1040457421293019305),(1864,105007723020320),(1865,3246910701343672049672),(1866,1031448572636536996),(1867,101167217844387),(1868,9371761233896812986494),(1869,70126146975193350909526149),(1870,8449514110450958409861),(1871,4686022498754864070703),(1872,572024229798092847),(1873,74357461130824696754151574),(1874,8449545644995675234437),(1875,70124486732196270763475077),(1876,8560118007651766509701),(1877,8560118009301034123397),(1878,9408668240540568248489),(1879,1107986675685277831),(1880,7785341243557791547526),(1881,628947897159989213746773057686),(1882,74356870952116175569674390),(1883,9076626847213796245663),(1884,130857454854279),(1885,7121204408760111644817),(1886,31435650374687562141933576),(1887,3579082729848782200849),(1888,999917328065290387),(1889,8412674679794598215812),(1890,636371306413510685737667076260),(1891,1933435),(1892,9076798002144061472947),(1893,1144037465621422271),(1894,954868679756455989),(1895,7268485587786690797638),(1896,486445391383437348),(1897,980477830443131667243044421638),(1898,3837377684774920298501),(1899,828761849185247365),(1900,9371720677853955072053),(1901,1144038011216011390),(1902,980477830443131674940632449030),(1903,1581229),(1904,76775533869730625353433141),(1905,463901001746030614),(1906,4685936917165052977193),(1907,9445881507353757745305),(1908,74356059205296692592320662),(1909,119988322805682997972582406),(1910,1153058956982681644),(1911,9371972910221762240575),(1912,1067472972145934390),(1913,119859586490514),(1914,1933505),(1915,12953501750),(1916,3246771085906261729288),(1917,106113409360005),(1918,743154968391180329),(1919,13540261456164526620678),(1920,3579064689608527888401),(1921,572024230804963375),(1922,8560118005452541141029),(1923,117111143178404),(1924,2097387),(1925,454896551270391828),(1926,15839436996),(1927,414379549934166035),(1928,31435797948646747076239365),(1929,15369724077),(1930,918828892520923268),(1931,38387195193896963911598121),(1932,31435650374687562276347921),(1933,2097278),(1934,391847256133115929),(1935,12961311734122568021084137928221917188),(1936,6612323053149803382191377652981777),(1937,7971214781801839203305697019215876),(1938,54429986775078),(1939,35666558697448435058401305),(1940,1148541615004516551),(1941,1026937274548166740),(1942,14610253670086147768336),(1943,1026919682362122292),(1944,106115020169379),(1945,1153052362330144913),(1946,104465954168967),(1947,486445391383273517),(1948,8032148669135369084971806485749766),(1949,55529699713069),(1950,74357424408491479600349384),(1951,100617462030500),(1952,1108004270019068039),(1953,12349530293),(1954,12282405033),(1955,1148544913740734662),(1956,680091924392255496),(1957,15504023621),(1958,8032074386990134681109812731846662),(1959,68916667311839967506219049),(1960,1153045214564909257),(1961,8032804784005983379220659112845318),(1962,1148555359436939479),(1963,2048193),(1964,17114808513),(1965,1053968771273293926),(1966,16778248256),(1967,8634058123378244501636),(1968,1053968221517553861),(1969,631423777496863933121885970598),(1970,125357748199465),(1971,1053965472738410592),(1972,1053962173935091798),(1973,69822255308815611099938950),(1974,1053967671761666148),(1975,207993875130467734962172903428),(1976,6420192104062886551686),(1977,70730204146695338711875608),(1978,14430150809),(1979,8523156962210663760006),(1980,4390779999839381266473),(1981,5152353559584448564614699204984982),(1982,9445795942808658911377),(1983,9408843898517953052806),(1984,17282032968886920589289217169884839944),(1985,1031443076219551877),(1986,8523251546599669833878),(1987,628942453377806695176321015849),(1988,4990047236500454856520821634154630),(1989,23204081798745632893491867720311469444484234920070),(1990,9371770246592350683262),(1991,628947897418243615933353631870),(1992,628947897418306683921262461054),(1993,76775312972720882177187881),(1995,9371972879433087754281),(1996,628943363835780147171822592053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2448026,get4 s2448026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2448026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c3a6855f0cf5 0x18cc34b8f91068a 0x270c11a8f871f23 0x368c2cf85a513ca) (w 0x212c3a78f8f125a 0x1d544f680c511de 0x30544f64da38ea2 0x212c6d183950eaa)) (q (w 0x3e563a880c511de 0x27947c8c2351f21 0x212c3a78f950b3e 0x314477875513da) (w 0x167c4f28f870ea2 0x27b47ca85a51386 0x1d4406288ef0eaa 0x3e1475d8b229f2b))) (q (q (w 0x23346d18f95125a 0x1d544f6884b0232 0x368e3a880c511de 0x368c76d8f931f31) (w 0x3aee3a880c511de 0xe540db825d1539 0x27943a78f90953b 0x368c54e8ebb0b3e)) (q (w 0x23343aa89ed0232 0x212c3a880c511de 0x16944f289c31f0e 0x368c54e8ebb0b3e) (w 0x23343aa89ed0232 0x1d4442580c511de 0x2a747c7892c953b 0x1d3c42588ef13da)))) (q (q (q (w 0x2a763aa8751018a 0x297c3a68f8319b5 0x235c54e874f0f5a 0x239c29286330eae) (w 0x2af26d1c0c50eaa 0x1bcc34b867706fa 0x235c54e874f1b46 0x368e06286330eae)) (q (w 0x5946988c550fe5 0x3c643918729077a 0x320c23288df0d2a 0x30bc379869717e2) (w 0x2a744748da311ca 0x239c44588db11c2 0x368e31980c50eaa 0x19dc3da837d0f59))) (q (q (w 0x1bcc34b87c11c86 0x1d3c3198da30bf2 0xd241d388d9153a 0x235c3aa88e704ca) (w 0x23626d1c0c50eae 0x314662880c51656 0x368e13280c51b46 0x123238bc6cf0e2d)) (q (w 0x3aee54e8e438f76 0x18fc54e8d4109cd 0x3b6e54e877d0786 0x2ed2435c04110d5) (w 0xd3c52181e71a82 0x3b6e76d863f0e52 0x313e3a88d29189d 0xbc44f44f839db6))))) (q (q (q (q (w 0x28ca7c3cf830eaa 0x3e0c1de872915ce 0x383c7a34a339f0e 0x3e3e54e846f1e8f) (w 0x26a43ec87d31ea5 0x7f40f589d11186 0xd4407780e7069e 0x36847a34f938e52)) (q (w 0x7f45fb843d137a 0xef47c98c8913de 0x36861328a9d0eaa 0x1d5c6d082f112ed) (w 0x28cc7c38f831b46 0x1d5457389889467 0x1d5c7c789649b43 0x28cc6d187551312))) (q (q (w 0x3d1c19089809e8f 0x26340fe8da1130e 0x1232190cf831466 0x12361908a9d0f7a) (w 0x27a434881fd0c89 0x1c943c486b9091a 0x2a743de877d0eaa 0x28a4773448d8642)) (q (w 0x1ef42b3804b1453 0x11c5144a338bf2 0x17e43d786fd1466 0x1d3c3be87bd091a) (w 0xc861908da3153a 0x123654487431ea9 0x1ca45f68ebb1e9d 0x324424146fd8eaa)))) (q (q (q (w 0x9940628c509453 0x31547758f529467 0x26a44f789e101ce 0xd3c0fe89d11186) (w 0x1ca4519859f06a2 0x3b6c1de86fd0642 0x26325f6cc4f1467 0x167c4c38bed1ef2)) (q (w 0x31446c85a51302 0xc8651986fd0642 0x1bf4190877d1ea9 0x647b94321953a) (w 0x1efc70346fd801e 0xc8654e83211467 0x2a725f6ce670c89 0x3445f94c4f957a))) (q (q (w 0x10241a78ed518a3 0x1a3c1a883b5080e 0x114459888df11d6 0x1c8c394874f0a4a) (w 0x236c470877d0e4a 0x23a43aa88e71116 0xef41e3832111a2 0x11460628a9d189e)) (q (w 0x101c2048bf3069d 0xd44077872581ce 0x1c8e1de87230e52 0x313c1e3845111ca) (w 0x23a444588db11c2 0x2aac46c4451818a 0x2a743be80c508a2 0x1a845cd8abe88a3)))))) (q (q (q (q (q (w 0x291c492472980e2 0x291e1908a9d0eaa 0x247c7ba87231245 0x249c19088931232) (w 0x291c2288321122e 0x1c9a62acc4f078e 0x1c9e3a482571396 0x167c73480310865)) (q (w 0x1a0472d40318232 0x2a1c10189429397 0x2421e8ad317ee 0x277c4de801b13de) (w 0x3daa543c257153a 0x229c6d0c00900ca 0x217c3914da3872e 0x368c6d08427106a))) (q (q (w 0x2a741fa83c7150e 0x368447e4723872e 0x1c9c01889cb0e46 0x1d243a58345165a) (w 0xe5c12b8bb1070e 0x46462783f518aa 0x114454e874f148e 0xc654e877d1556)) (q (w 0x1146004869f1441 0x3bc438c472391fa 0x390459d84df1582 0x1df4379869f0f76) (w 0x3dfc3d944df9142 0x137c48a49cb96a6 0x1d5c3a78031184a 0x3922018c321153a)))) (q (q (q (w 0x239c54e89890e52 0xc844928257018a 0xfb43d544df8eaa 0x24941cb825709be) (w 0x1d54062874f11ce 0x4fa26fc321153a 0x158c2448729809a 0x168c246456388ca)) (q (w 0x234449281190bf2 0xc8454e8755018a 0x95c635448d8062 0x2a74018848d09be) (w 0x2d1c054448d8e9e 0x284c3da874305e6 0x1a7c3e08f5518d6 0x137e2d185f90de6))) (q (q (w 0x309446b89151142 0x2a741908031091a 0xc63ab80c50e9e 0x2e34190c77d18c5) (w 0xdd4595448d8062 0x263c1a4892b091a 0x5121bac7530062 0x39a423987ab80e2)) (q (w 0x291e1cb81190b3e 0x1ac03887a90ded 0x4643d68145008a 0x25e41ba8b8d072e) (w 0x322c06288ed0eae 0x1bde01887530e9e 0x1df43dd8a93128d 0x10f43478bf70406))))) (q (q (q (q (w 0x27d437b85a51382 0xdd452389e3091a 0x25e406288ed171a 0xc464587530eae) (w 0xe041f7826086eb 0x3ba41ca83450e8a 0xdd43a78b8d07da 0x3144768c8b0232)) (q (w 0x1d4c018875712f2 0x2a8c3df89ca87df 0x3ba479a874507de 0x1d3c1ba83ed072a) (w 0x3144768119171a 0x322c3a9875712f2 0xdc25340318062 0x18ec74240c5805e))) (q (q (w 0xfbe3bf8df686eb 0x14b408e89db01c1 0x2c64760448d868e 0x1bde296811d01c2) (w 0x4ec3d4c1ad14a1 0x272e7758ed28f5b 0xcbc1de83cf0769 0x39c5f949db8eee)) (q (w 0x2a1e5eb8407148f 0x1ea254ec1f51655 0x3bc5f947a98266 0x2f5c5958aa381ce) (w 0x3c0c424879a9557 0x3adc09a8f6a9583 0x1a7c33d8749070e 0x2cb61cb82570eda)))) (q (q (q (w 0x5f409f802f00ed 0x60c0164b478132 0x4fc12e83f90132 0x1db43d48387070a) (w 0x743928350805b 0x224c4398777079e 0x1c96489891f1232 0x1b3c22e80371769)) (q (w 0x158c2b74b53988a 0x10242ee860f031a 0x1a543bb83cf0f3e 0x158e2b885310b5e) (w 0xd3c4db8d1b199d 0x22b44c989b506a2 0x1c946c2856312a6 0x2fde1de89128ac7))) (q (q (w 0x24bc612c6d70f1d 0x31561de83bf189f 0x1d2c1a383450ac6 0x1db4016832b0e8a) (w 0x158e29885af0232 0x14e2631c1930c29 0x311c5d1443f887e 0x18ac66c4c47887a)) (q (w 0x191c6238cc50c52 0x582645c1fd087a 0x1e043bf800f010e 0x333e1de88b8810f) (w 0x1e3a62acc55010e 0x2fcc2034cd98d9e 0x26dc46189d11352 0x39c0fe8777079e))))))) (q (q (q (q (q (q (w 0x2fce1978351069e 0x102405b860f1451 0xf3c68d879f080e 0x257c4a9843d0eee) (w 0x361466c8f6517e6 0x1c92514c54d0cb6 0x2caa392c913065e 0x368600e88b903f6)) (q (w 0xf3c4db8a871655 0x22e42138835065e 0x2a1e3b880871a3e 0x28a26d1c6970cf5) (w 0x31543928da1150e 0x158c09d85310b5e 0xefc4974a298ae2 0x1acc1db4a87877a))) (q (q (w 0x10243068d671092 0xf1c3cf879d150e 0x1dc4168825d0716 0x224040878f0152) (w 0x5c266816109ca 0x52c0a8814f0b8e 0xd1c29683ef01c2 0x1db432d8a290022)) (q (w 0x4ec29885af0232 0x56a040c5710ac6 0x171e00a87811de6 0x1b8c514c7770f39) (w 0x171c3a6855f0cfe 0xd1412d8e0d078e 0x4643b680810c76 0x158c09d85310b5e)))) (q (q (q (w 0x158e3b68e7a8103 0x28c645c8ccf1461 0x31560fd80ef06ad 0x1ddc5554bf397e6) (w 0x247c48c8893065e 0xef45f984070812 0x368679187f29557 0x66c30681fb03d6)) (q (w 0x27dc3b68f909c93 0x24b44e186951916 0x258c46589b113b2 0x14c42d785710102) (w 0x225c3068da08103 0x347c3cf819b03d6 0x2cac5bf8d1b17ae 0x36143bb83cf136e))) (q (q (w 0xab42034c5598aa 0x1ddc1e78b2b0766 0x315662a8911065e 0x315662a8d331225) (w 0x291a699cb671291 0x2cac5eb840703f6 0x1ddc1e789b7148f 0x1b1c65d4da1865e)) (q (w 0x101c0fd8c509cf7 0x26dc5958bd7076a 0x22dc1978777079e 0x1912742c9c5133a) (w 0x35047b28c2b1caa 0x1e3c35c86d70d9e 0x3d84271845e9d77 0x1dfc3c0808705da))))) (q (q (q (q (w 0x7d4161408782c2 0x1e3c75d86b90602 0x4ec0b08079010e 0xb406e815a80f3) (w 0x1db43a287810f52 0xb45b38eba805b 0xef4742802d80f2 0x339c49240798102)) (q (w 0x3b6e491859f0587 0x256a03cc08100f2 0x25642cf8ee799ce 0xb203cc08100f2) (w 0x258c49689e5077a 0x2502016c08100f2 0x167c5b3807999ce 0x24b2040cd331d0a))) (q (q (w 0x248a040c0811db6 0x11f46a94d339d0a 0x2b8c3ad87a11bfa 0x13ec20281930802) (w 0x179475f86130c2a 0x354e180827288fb 0x1f7c67782ff0819 0x223c4808da09d0b)) (q (w 0xef448788f111f6 0x3b6e67389069b43 0x243c1de8d330b3e 0xb601688f51b42) (w 0x340c40587730fa9 0x64c2008e1315c6 0x133c6e74ee98a2e 0x184c3b9877508d6)))) (q (q (q (w 0x1794571875b1836 0x10c5fd88ba9de7 0x1d6c4d04f47807e 0x1dcc5714f4f8856) (w 0x24ec665875a9ea7 0x361420383011282 0x332a7aac19b0326 0x17947024ccb89d6)) (q (w 0x2cac0918bd69ee7 0x3dcc4e489a10fbe 0x3d1c0c9819b1996 0x11dc32d8d85136e) (w 0xd42091c5710b4a 0x3de6709810b01b2 0x3de26ebc3d91bad 0x3dcc6a3846b1576))) (q (q (w 0x49409189250bca 0x169423b865b06ca 0x16ac69985711bae 0x34c462e8bd68247) (w 0x232c0c9819b1656 0x2aee4f289d91362 0x2cac5eb83cd18b9 0x103c204830705fe)) (q (w 0x276449689e51576 0xef409188cb1362 0x1cda091c02d0b56 0x2b8c35783d91c02) (w 0x216a55dc7731b6e 0x317630a86c30ba6 0x66c7748d851995 0x202455d8c5d0326)))))) (q (q (q (q (q (w 0x11ac41e8845107e 0x179428b8f731a8e 0x258c489895b12b2 0x48c44d894f12aa) (w 0xb423b85a50b56 0x196c2b88365024a 0x48e1de895c805b 0x11b4421c8431045)) (q (w 0x2dc2b6424d849a 0x26dc0b28e01880e 0x4941978777079e 0x249c6c288bf139a) (w 0x3ba64ae83bd13e6 0x3b3c622402d805a 0x1fdc2368f030c1e 0x67440a8817107e))) (q (q (w 0x153432d87771a36 0x322c4c685310b5e 0x26444be88a31306 0x15c44c589810d2a) (w 0x355412682769d9f 0x23c05b80591e32 0x26042a686951d9e 0x15c432d83650b5e)) (q (w 0x112a126c5311316 0x2a3400080d9182e 0x2024709810b1016 0x59c41e88451072) (w 0x145c7b98d4708d6 0x11dc2d289890bca 0x196c1b28125049a 0x9364c589910ae2)))) (q (q (q (w 0x2ed241cc6331b45 0x1ddc1f0879d1dfa 0x1afc3cc86b4951b 0x185430c83bb199a) (w 0x1cdc28c8533029a 0x350c3bb81cf03a6 0xd4c07380ef0fb2 0x74e5b3832f0d2a)) (q (w 0x3bac32b851b146d 0x20bc0e981e7069a 0x1fcc04a8879101a 0x1b7454687e30fbe) (w 0x18cc1268b671266 0x228c4c18c8b131a 0x1a544a6899112fa 0x15c44c589171302))) (q (q (w 0x346c4c841d3805a 0x122a32bc02d1316 0x74c02c84ff1e96 0x1a54645898d0cae) (w 0x228c4be89831302 0x253448b898b0ae2 0x365408541d3805a 0x36dc57186af02e2)) (q (w 0x211462e88090ee6 0x3dcc6a3846b107a 0x11dc2d289890bca 0xd94092824d03a6) (w 0x15c44be89830cb6 0x262c4c88917129a 0x18cc33f41d3805a 0x9dc0fe8237131a))))) (q (q (q (q (w 0x93605b805904f2 0x1b8c1268d1b186d 0x4943bb8db71e06 0x179445189830eda) (w 0x9364c589911312 0x220c2ed84b50dd5 0x346c3f1465790ca 0x1ddc6db8f030cae)) (q (w 0x1854361861709fe 0x26042f28695049a 0x167c2d584711312 0x260c32d81d3130e) (w 0x245c4a685711146 0x74e016898b1322 0x2a344228f210fbd 0x7ac36e8eeb0fc2))) (q (q (w 0xd3c49980e701de 0xcbc68d8b6706a2 0x322c2d7898d0a9a 0x260c32d84770d2a) (w 0x14c42b888a312fa 0x74c4c88917129a 0x3172126c02d1316 0x3de40b381711ea6)) (q (w 0x11ac41e88451012 0x26242f28f731a8e 0x49412689810b4a 0x25f44c1865b06ca) (w 0x262c4c8894d0ae2 0x3baa126c1d3005a 0xd441a78559019e 0x674397872d102a)))) (q (q (q (w 0x317a0cec08f1e06 0x7d421c898d1a82 0x9e424581e703fa 0x195e05b805909fe) (w 0x34920cec19d186d 0x195c0ce81671c8a 0x1794451897d1306 0x290c75d419d8d2a)) (q (w 0x3ca32bc72f0ee2 0xd441a781fb03d6 0x176a35fc7350a3e 0x21643fb8f030eea) (w 0x20367bc8803100e 0x20340b8865715c5 0x185c27f86bf0ab2 0x17940ce86150d86))) (q (q (w 0x167c2d589891302 0xd94092824d130e 0x15c4451897d1306 0x262c4c88917129a) (w 0x2d22016c1d3005a 0xf1c20382f90d3e 0x1db408c8f85070e 0x2e520cec39704ae)) (q (w 0xbe41a784070656 0x1a8455f829303ce 0xe5c12b876d00e2 0x9360138f6e83a7) (w 0x2cac5eb83b503e6 0x27a41978777079e 0x22aa32bc8bb1342 0xf1c37183830e92)))))))) (q (q (q (q (q (q (q (w 0x95c3b68ae30f36 0x339c32b46bf8bca 0x16bc23885311bca 0x95c3b68125033a) (w 0x11c4596465783a6 0x195c466819d101b 0x67601683bd03a6 0x2ec42b184511171)) (q (w 0xe5c12b876d0232 0x3abc75b8b3a88a3 0x258c2288ee68caf 0x388a0cec02d033a) (w 0xf1c00d840900ca 0x4645d88f850ac6 0x74c406839704ae 0x2574460802d0246))) (q (q (w 0x158c3914123833a 0x95c3b681191762 0x1ddc35f419d872e 0xe5c0ce84519312) (w 0x48c4c58991005a 0x8944a0402d8986 0x6762f28d468247 0x23f235fc2250035)) (q (w 0x22aa391c2170456 0xc04203480d85ee 0x22e2417c3c3102b 0x2044ac48659656) (w 0x167c2b88a8718aa 0x36146eb89ca8103 0x229c43289b701ce 0x333c213885f106a)))) (q (q (q (w 0x20404288b91462 0x1bdc09d859f02c2 0x219601685a508e6 0x241243cc30f059d) (w 0x2194455c8f51b42 0xb143c748658b3e 0x28c658c815a9397 0x39cc3a38a378ade)) (q (w 0xfe40c1815a951b 0x5842e389cb151a 0x34143c745c78ede 0x28da4e5c74d0a56) (w 0x78c4e54a8d8e86 0x1dbc54685c70716 0x169423985c78102 0x22ac432813b005a))) (q (q (w 0x2fdc39248658b3e 0x169401684730dee 0x171c2cf88651246 0x1694239886511e2) (w 0x22aa2e3c13b005a 0x171c3a5856f1462 0x11cc2cf876f0276 0x272a2e3c02d0b4a)) (q (w 0xfe40c5856f0e86 0x78c2d284730102 0xb41c282f304c2 0x171e3b785c7070e) (w 0x202392c7770f3d 0x171e2e38745184a 0x219636786a30ca5 0x384c0cd880519dd))))) (q (q (q (q (w 0x17945908d470c2a 0x32ca5a4cd6b07b2 0x1145ee4b958daa 0x185c1838cea97bb) (w 0x1fda5fbc40d0d86 0x1e8420486e90336 0xc142074c179bae 0x201479c8c1698ab)) (q (w 0xf0c6eb8f79100e 0x202c4038e12982f 0x392262fcdfd0fee 0x26dc5eb879f1d42) (w 0x27ac3bb8b2b1a36 0x256c45d89c913ba 0x64c0cd8c5e99d7 0x350e6738cea9a0b))) (q (q (w 0x350a6aac7391849 0xb0c0168571079e 0x119c4244d438b8e 0x10343618bf705fe) (w 0xea403c4d8589d6 0x1eb40438c249b43 0x15726d1c5ab1aaa 0x244423385e5182e)) (q (w 0x247c449891d124a 0x368c6d0892b1226 0xd940928d430b56 0x305e2e3802d0ae2) (w 0x1dd43748d051b09 0x179457187a10ee6 0x3416275842b0a2e 0x350e01f80430ab9)))) (q (q (q (w 0x3b6a722c46711fd 0x368260bcc170b8e 0x1d141618da1984a 0x194a2e3c5c7182e) (w 0x3b4a60bc2cf0e2a 0x10240738eeb0326 0xef45eb8b2b1a62 0x392646589d91362)) (q (w 0x39c7758f4d0fbd 0x2f5c59583cd0796 0x368c4f28e49077a 0x24b45b389491362) (w 0x2a021e6c8cb13b2 0x7f44fb86dd182e 0x21fc0428b2b03ce 0x1d243a28347068a))) (q (q (w 0x24b45b38949079a 0x171c48785c712c6 0xf3c05b8406879b 0x26dc69881650ada) (w 0x5963bb832f077a 0x592058c0b10ad9 0x249c45f89cd024a 0xf361e68ee88b8f)) (q (w 0x372540c19d1281 0x4646d0815b0f02 0x46416183cd0266 0xa8c6364c17879a) (w 0x21fc05489f704b2 0x21403f81e703fa 0x3e3203fc1611656 0x25240b0807f010a)))))) (q (q (q (q (q (w 0x305c4b1892d16ce 0x4cc08a8111008e 0x46476d807f879a 0x3ba403f890f079a) (w 0x245c5b3894c80ff 0x32c458c815c8267 0x1dfc3c087ad0ade 0x24cc0d087450e86)) (q (w 0x2604645898d0266 0x167c2d2898708e6 0x25342b8876f0232 0x245c451897d1306) (w 0x198439b415d9316 0x3dcc3bb832f1b6e 0x262c4c8898f0a2e 0x5c470a84828547))) (q (q (w 0x1cb42a48ae30872 0x3c6437286e90a2a 0x39d42ae8be90aae 0x261c2d5898108ce) (w 0x5744c485e50546 0x1a2c451897d1306 0x25342b8802d131e 0x1fc4c58991122e)) (q (w 0x1fdc403810a82bb 0x1fc0ae88f8879b 0x5766fe873680ff 0x26dc5958aa3080d) (w 0x17942ab47ad97ae 0x2a8e215842d1342 0x30da60bc8051ef1 0x184c6928c378172)))) (q (q (q (w 0x1fa6d0cf030c2a 0x167c482407f8986 0x33866708dc69b47 0x157478c851f0799) (w 0xd940928d1b0aae 0x179423388a31306 0xf363458e750dd2 0x1ac21a8eb50151)) (q (w 0x93c179813f00ca 0xe141c387a90dee 0x4643b783971d5e 0x38563bb8d0a8f53) (w 0x1d2c2b78e498bba 0x1dbc23987a91ceb 0x3ad629885af0232 0x19409f817d07f1))) (q (q (w 0x11cc37b8eb5110e 0xe1c179824f005a 0x16bc08c876f070a 0xbce03f83970a62) (w 0x1e7475086e51981 0x3b3e71184089d77 0x3b4e1de8065079e 0xd1c1a288f5110e)) (q (w 0x16bc08c839705e6 0xb403f8eb50a62 0x3cd4385838085e7 0xcbc1de87ac8e17) (w 0x17944ad8777079e 0x2a8c7a38e1509da 0xbce2b882f30b4a 0x3dc237bc3470ded))))) (q (q (q (q (w 0x6b409f47ad8346 0x10d44b44eb580d6 0x3b6e0c689b692d3 0x1d2c3d44ee9827e) (w 0x101a77ec76f0ade 0x1ddc1da89b718a2 0x9c1de832f079e 0xef41a8834f18a3)) (q (w 0x22ec4d08f21865e 0x3bf47a5c95b1e73 0x1774016847300fe 0x3bf670a85e509da) (w 0x3bf42f28da3120d 0x27726d1c2f31c2a 0x16942d58efd99ce 0x3d2a179c2f31b46))) (q (q (w 0x46470a84ed0bca 0x1b946db42f385e6 0x38560d180a89b47 0x1947a5ceb5027e) (w 0xd1c47e88f91e9b 0x3cd41c0838504a6 0x1dbc5578725078e 0x3d2a7a9c07f072e)) (q (w 0xf1c1c08253114a 0x26242d7807119be 0x1fc1cb85311ea6 0x8dc6c74f4b85e6) (w 0x119c66f83c70702 0x16ac4c489810d12 0x15c47a589870b3e 0xb44c7807f072e)))) (q (q (q (w 0x3a2c3364f4b85e6 0x155c39687310f3e 0xbcc7a588f89d17 0x3d4e6a389889e97) (w 0x261c2d58e3b1301 0x3dc08c89891ea6 0xb44c785711e96 0x1ea447c4e3b85e6)) (q (w 0x1694239856f0e96 0x17944c4876f0232 0xb41798e3b0bba 0xcfc3d442f380fe) (w 0x1a243418a728f53 0x270434789f49c77 0xe5c7a14e3b9c76 0xbce26182f29e97))) (q (q (w 0x3d4e107821f1121 0x87c4534f6f86c6 0x23f27b8c363041e 0x6a7bfc20f043e) (w 0x1dbc55786f71da6 0x3b4e2d28473072e 0x2f5c1d981c90499 0xcbc1de8b2b076a)) (q (w 0x26940928777079e 0x922126c531117e 0xe027c1c7d3103e 0x385e1e387991c2e) (w 0x38527c3c24d0b5d 0x1c47744e159d6a 0x3b4e76983971f0e 0x2cec774cb9b0515))))))) (q (q (q (q (q (q (w 0x156c398866d046e 0x23044de868908ce 0x279c4c5895d0ae2 0x2dc17e856c9f0f) (w 0xa2a7c6c409080e 0x3a847004f8f9676 0x1ddc1e783bd136e 0x262c45f89cd024a)) (q (w 0x16ac4ef8d470bda 0x45409a89e71f0e 0x257476980f70232 0xb44f8807f072e) (w 0x6a179c2f31316 0xbca4dbc20f043e 0xa2a179c07f1e96 0xc3410d8e0184a6))) (q (q (w 0x3b4e00480651e9a 0x3e1e1cb8ccf150e 0x1c2a7c8c3bd11e9 0x4fc051818d1d22) (w 0x21fc7c380651e9a 0x2abc46686f71d6a 0x243c1cb876f0232 0x3a443d4890e9d23)) (q (w 0x325a3d4c5a508e6 0x68c64bc70b078e 0xe5c75a813f031a 0x3142878a9e9d23) (w 0xa4c14a837d06f6 0x45403883971676 0xfe21bec8cd0d52 0xe5c106828b061a)))) (q (q (q (w 0xbe456b4a9f849e 0x2a7c4a483c3080e 0xdf443f8b83078e 0x3a4408a8111072e) (w 0xa4a1bec99100e2 0x2a7e46686a91676 0xa2c18683190151 0xdfc54f4ad7841a)) (q (w 0xe5c748811506fa 0x16bc48780711322 0x1fc3d484750a62 0xdf61798991005a) (w 0x2e0407981c70cd9 0x147c067855a86ff 0x133c015837f153f 0x121c2448b2b17ae))) (q (q (w 0x232c0928e91009a 0x243c23389d91362 0xdfe2338be90d12 0x79c10d8ed9069d) (w 0x3e1e4668f8e9db3 0x21fc1e18ad71291 0x3e1c0f38ed9069e 0x1cd4398866d046e)) (q (w 0x44408a81350ab6 0x1a24466839701ee 0x27942d589c308ce 0x270c1bf857113f2) (w 0x15c41be89e50b56 0x1fc3d489ed13f2 0xbcc4c889f3005a 0xb47a58962805b))))) (q (q (q (q (w 0x1da016c07f05e6 0x3b2c0a0838b001a 0x1d2c05180990346 0x11cc5d48a3d0ace) (w 0x2d92006c1190ede 0x3b6c0a040778786 0x2f5a03fc02d0232 0x10ac021813598a2)) (q (w 0x342a179cb2b09d6 0xdf6340866d0e56 0x3b2c1c5823705e6 0x2ea42b3874b0bba) (w 0x1dbc08c807f093a 0x1ea6016865b001a 0x113c365808b02b1 0x1c6a0acc6550ca6))) (q (q (w 0x75c1c5444f8dae 0x159c3a584351d96 0x1b2e08c876f1752 0x2f42628c6d7059d) (w 0xe2c73987471462 0x2f7466d843304b2 0x1dbc2468119147a 0x1fc03381391736)) (q (w 0x28c6016865b001a 0x2d725e8cc0b1655 0x2f44152c2a519ea 0x14ac21a81e502b2) (w 0x62c0c185690e8e 0x1143b7837706f2 0x2cac4e58c0a86ef 0x159c2958b1902b2)))) (q (q (q (w 0x4643b78ba91756 0x4d24e5c65b001a 0x4d646189a913a2 0x4d431386830cd9) (w 0x272c24986551656 0xe2c11b826103c6 0xb4006806d00ce 0x196c3b781190146)) (q (w 0x1d2c66d8ba883c7 0x4641bb81e28927 0x4e45cd876f091a 0x19c2498a3100da) (w 0xb432d800d00fe 0x22aa03fc7a905e6 0xe4403f81398a62 0x78e2f08b7480ff))) (q (q (w 0xbce59788750d81 0x2ca415583778886 0x8be0f3822f155a 0xbbc2048af3150d) (w 0x19560c683c71542 0x1dbc3a58e490ad1 0x24bc17b844e8f53 0x8dc17c83010716)) (q (w 0x2f7424b827504f2 0x113e1c8804d093a 0x189c33486e5045d 0x25544a78a6b0d46) (w 0x8be23289130d16 0x175438d84f90c31 0xbe41838cc10dae 0x103449786e30dca)))))) (q (q (q (q (q (w 0xf3c1d4879d0f3e 0x2a4168822f0eee 0x5040c681ad03c6 0x253c44d81e7089e) (w 0x12c32d800d0f52 0x244c345876f147a 0x8be1c8802d0232 0x1c6c36a86d71b49)) (q (w 0x9641c582e905ee 0x2f7424b80671172 0x1b60a0806d093a 0x189c5358b6d12bd) (w 0x96433684330c4a 0x2a432a838b046e 0x12c117806d035a 0x1dbc2468a3d08ca))) (q (q (w 0x4643d489130d16 0xb432d800d0722 0xbfc3fd837c80db 0xe2c11b8277060e) (w 0x2ea42b385dd1d96 0x11dc08c876f093a 0xbfc3fd422f809a 0x189c13b866d060e)) (q (w 0x5641c5895f046e 0x1b2c2958b191d96 0x226c5d48e0f0ace 0x22e4026847712aa) (w 0x123408c814100ce 0x33020acc3910ede 0x1e7c55686e50886 0x8543bb895f0f3a)))) (q (q (q (w 0xc1c18083c7125e 0x9d413c838b047e 0x253c44d81e703ae 0xa940f242598d16) (w 0x15a41d48747125e 0x1ea43b783790316 0x1b4c4af41e59172 0x189c371871b125e)) (q (w 0x19b433782f90602 0x7941c5823704ee 0x564232849704b2 0x13403388b9045e) (w 0x2640b181a30282 0x196c006806d013e 0x255444d876f091a 0x1fc3d489130d16))) (q (q (w 0x23d401683910232 0x33aa036c39100fe 0x1b4492807f879e 0x1b61c885310cb6) (w 0xc1c1ff8c1719dd 0x384c1dc415987b2 0x334c3ea88091076 0x7ec333879b0ee6)) (q (w 0x179413c827703fa 0x1754345846709d6 0x368c53241638ba6 0x174c0b18e3f18be) (w 0xf5c5a481590baa 0x2a8c28b8d0507b2 0x17946a38d430a9a 0x1b20accf7309d6))))) (q (q (q (q (w 0x291c204406d99ce 0x1b20b1c3bd065e 0x1b44658406d8b12 0x3c4c66c8cfd0e82) (w 0x21d43608ced131a 0x1b942ea85d3165e 0x25f44c1879b1b42 0x79649985891146)) (q (w 0x39344328de71961 0x14ac39b8627131a 0x15a43a385150e86 0x24cc45281e50bba) (w 0x1dbc246800d0ede 0xb409282a31312 0x23e42c489170cb6 0x25343bb8b67065e))) (q (q (w 0x7960368391122e 0x3dc08c819d1311 0x30ca036c06d03ca 0x7d403b8279031a) (w 0x2ec30b40778602 0x8be7668d3283cb 0x1e412ccc411849 0x1dc117807995ce)) (q (w 0x1de036802d0d16 0x1dc4918ae70585 0x1e203bc06d005a 0xb0c11782a3953a) (w 0xb403b8119054b 0x2b9c4ad407780da 0xb403b895919ce 0x320203bc06d0722)))) (q (q (q (w 0xdf6198837989ae 0x9621dccc410f1d 0x2d9c49983ff805a 0x125e2f28558889f) (w 0x2534036844f130d 0x1b603b89170722 0x5140a180c314a1 0x336a03bc76f0232)) (q (w 0x1dc0a2849d80ce 0x1dbc08c800d18ae 0xb0c0ac807e801b 0x4942c48139001a) (w 0xd2432d802d06ca 0x256a03fc06d045e 0xb467388ab001a 0x1b403f84c30cb6))) (q (q (w 0x1fe1d488f2801b 0x4e622986a30945 0x2b9c26182a51dcd 0x360068531005a) (w 0x1dc0a2849d08e5 0x5663b7811918ae 0x42c0c68c5d1005 0x3dc3728d950286)) (q (w 0x3dcc6a38db70cc2 0x1ddc09285891a36 0x113c4a642a58bca 0x114c55b88fc889f) (w 0x349a24ec22b042e 0x10e42a385150e7a 0x263466f8aad078e 0xf340f38981093a))))))))) (q (q (q (q (q (q (q (q (w 0x261c227833f06be 0x26242f282a50afa 0x196c016836502b2 0x245c4be898300da) (w 0x130c4ae400d801a 0x273445f816500db 0x344c58927024a 0x1ddc1e78162801b)) (q (w 0xa9646389ad13aa 0x1dc42b485dd1a15 0x33645f943cd8e86 0xb408c83bd079a) (w 0xf34612444f8ede 0xb422783a9125e 0x25621e6c1190ede 0xf361e6822f845e))) (q (q (w 0x23ec44789011e41 0x2b9c1e6444f91ea 0x264c79043cd805a 0x195655d8c5c893b) (w 0x1ddc1e78d1f02c5 0x27f41178f471546 0xf34773802d0546 0x247c79041638986)) (q (w 0xa8e48988931232 0x2f1c60d416382c6 0x130c0b143cd8a2e 0xa96152896082c7) (w 0x2c640aa85cd0ad1 0x2140b0815f0346 0x1e7c1e38e0d11fa 0xb424681190eee)))) (q (q (q (w 0x322c4c641a38eda 0x1d0c4c081a10d2a 0x25f44c18569186a 0x1b2e4c385891146) (w 0x46436585dd0345 0x2b020d1c76d005a 0x1cdc2ea85d30d5e 0x179428b8db71b42)) (q (w 0x260c09281a31312 0x1ddc4c788a312fa 0x16245b38933065e 0x3447c894d130e) (w 0x1562006c163122e 0x96449941a382e2 0xb44a6800d16ce 0x362618163122e))) (q (q (w 0x25740b1c5c71315 0x316a006c4c3001a 0x143c25545c78eee 0x13c62788e8a8d97) (w 0x339c3d4c9c91e71 0x2c04032845c8ff7 0x8743528acf0db2 0x1a2423384f088bb)) (q (w 0x22ae088814489e3 0x27c05083f91e69 0x5661cb81589397 0x4440a380c914a1) (w 0x12a422b8aa91b8a 0xe5c3538acd0956 0x1fec7734a3180e2 0x3401681590ff7))))) (q (q (q (q (w 0x2a8656a8aa8948f 0x3c8255bc0450289 0x1a9c2544abb93aa 0x2a82560c07108a6) (w 0x1c43548b3b1672 0xe5c08c8f8a9543 0x1fec579c2570eda 0x3452383971396)) (q (w 0x18ec40647fb805a 0x1a6c4818abe901b 0x562481c2570eda 0xe5c0a24a47805a) (w 0x261c28a8544957f 0x2afc07b8d470ab2 0x15f4278898100e2 0x291c4c483970bca))) (q (q (w 0x291e006802d131e 0x22945238af308a1 0x341cb802d0ff6 0x1fee3d4895a88a3) (w 0x1c4523cedb0291 0x26f407b87aa9603 0x1eae1cb84f1162e 0x262c1e1845d1285)) (q (w 0x2014796445d92ba 0x11742048f790172 0x121c244843d13de 0x3dc70b8abf009a) (w 0x26f434484670ab6 0x145c1cb8365024a 0x25744ef87ab0bda 0xb400684511316)))) (q (q (q (w 0x1c41cb8a4688bb 0x27c44ae845d1316 0x340ac845113ce 0x25744c5824d005a) (w 0x2c04500424d88a2 0xe5c0168159049a 0x11444ae898b001a 0x2a82126c4511212)) (q (w 0x117603888ab1cba 0x158c1c383470035 0x20345c145638eda 0x44408a801b0152) (w 0xe5c032806b0ac6 0x158e12b876d1182 0x2bcc2b188c1181d 0xb4228824d1182))) (q (q (w 0x360068f4b001a 0x83c75884310a8d 0x5141af8ed7008e 0x83c27b8544849b) (w 0x1146032804506be 0xe5c22888ab0499 0x8a46ab44f7867e 0x64c69a454788ae)) (q (w 0x18fc11a8d188ac7 0x26444968b671f2e 0x34c46be47ab801a 0x291e2618962901b) (w 0x3ba23d5c00d0f56 0x103a550c253061a 0x1aa41e1829305f2 0x94c4e18aa11292)))))) (q (q (q (q (q (w 0x6b42ad80a908ce 0x52472e80f7031a 0x16241cb88cd1d22 0x5644f6851713f2) (w 0x1eac4c889f3121e 0x1fda0d6c00d005a 0x50c4038e1505a2 0x182c27f853b1c26)) (q (w 0x2fec24485e701ee 0x270c34484670aae 0x145c0d6804d00e2 0x4944fc815913da) (w 0x2764465802d06ca 0x243c3d58397119a 0x6b600689f30b12 0xb400688cd181d))) (q (q (w 0x3b12550c7ab035a 0x8d434f878903ce 0x174c6c68ee10c8e 0x306c07380ef0baa) (w 0x27dc347843d1516 0x1c44e184711bca 0x95c57989ed1542 0x232c01681ad0eda)) (q (w 0x162446689d91362 0x1eac1cb800d13e6 0x344f2800d148e 0x2d9c4a483ff035b) (w 0xffe006892d001a 0x1eae198833301e5 0x130c00683ff12c5 0x9c0e380f287ff)))) (q (q (q (w 0xd441a7866d148f 0x156c39a87310a3e 0x1a24233837f01ee 0xdfe4d888cb024a) (w 0x11d41bf845d1385 0x27e40ac89ed15e2 0x27cc1cb8531119a 0x39420acc4f712c6)) (q (w 0x152c4a484390406 0x37944fb868f04b2 0x2bcc0e989c308e2 0x8cc0ac876d04ae) (w 0xffc27b8963119a 0x344c8802d035a 0x1d2c2e3856e801b 0x24420accd65005b))) (q (q (w 0x3820d6cbbd077e 0x354a1bfc52d1d66 0xdfc48d88710482 0xd840f3822b042e) (w 0xf3c346802d177a 0xffc01681ac87ff 0x2edc556402d879e 0xffe4b88977087a)) (q (w 0x6063fb83070301 0x43440188071b86 0x13bc374842b0bd2 0x19b419c8b11007e) (w 0x28ec66e8a091e4a 0x1a341ff845d8482 0x2a2e00681250b8f 0x2a2c1ffc3d507fd))))) (q (q (q (q (w 0x1d2c51b4a8b801a 0x28de23b84731516 0x2a2e0f386b914f1 0x10f431386470d0a) (w 0x2a8649189290d12 0x11cc006802d146e 0xefc498402d88ee 0x6b4346845d146f)) (q (w 0x25da55fc3cf177a 0x1a3422e897119ae 0x3bbc66b897095e7 0x335c4944b0187aa) (w 0x2afc5808af31246 0xb439f836103ce 0xd82016c00d024a 0x2f2c48b47238e46))) (q (q (w 0x340168abf92ca 0x11741808158805b 0x56634683cf080e 0x2ce620383011ac9) (w 0x56439f83cf08ba 0x85c43941598d1a 0xdfc1b08b498456 0x2dd63a28cd896bb)) (q (w 0x1ce466c4b5d96ba 0x4940ac8b5d1707 0x171a0acc00d0742 0x2bca1ffce7507fe) (w 0x1cfc1b081e71602 0x4940ac8aa107fe 0xb455f800d0742 0x4ec23b85af08e6)))) (q (q (q (w 0xb600683a1026e 0x24741ea8a4f08b9 0xf5422e415992d6 0x25cc49283ff8d16) (w 0x56609281590b4a 0x5644c085a51311 0x251a016c00d005a 0x36ea2e3cbbd077e)) (q (w 0x15bc2ee8aa18eee 0x2c0639f874b15e7 0x101c1808bbd128d 0x1ae463845c78b8e) (w 0x1d0c5aec1e70f1e 0x56c58c856f06c2 0x1ce45ae83609757 0x2c042e389f51756))) (q (q (w 0xf5423989c1149e 0x27ac4f189790b4a 0x4ec016892b131e 0xb600683a1026e) (w 0x28ec2ac8d0512e1 0x2b8c3ad8b110e5a 0x1e822e3c5e51a86 0x1cbc1b78f730cce)) (q (w 0x4942e34b019b76 0x2d7600683cf0ae2 0x245449183d51601 0xb45ae8b018bca) (w 0x19aa5aec00d0ae2 0x2afa5d5c7370f2e 0x212255fc00d16ba 0x1e841b78b5d847a))))))) (q (q (q (q (q (q (w 0x1cbc3b987750baa 0xf546dd8ef3178f 0x24ac4c789e312f2 0x11dc55f89ad13aa) (w 0xb42a685e50b5e 0x28da016c571001a 0x191a51bcb39177a 0x1e7c3958abf976e)) (q (w 0x364c18387f29673 0x18343ce885b081a 0x311c39586290baa 0x17a42f0843d0c8e) (w 0x2f76307840c97a3 0x227c59c8bb717a1 0x10f434a896d12ce 0x16944b58a3712ee))) (q (q (w 0x28de2b8897312e2 0x1d3411b855f1875 0x1e843b8836f0dc6 0x1dac3198dbb1622) (w 0x8dc2af88389673 0x1cbc3b8836f0e9a 0x10d241cc76b0c66 0xdfc2b78c3b0092)) (q (w 0x138c6224bf38ed6 0xfbc3c0801702c2 0x2fcc2af84330e9a 0x18cc41c879d0dc6) (w 0x2ce42ee88398ed6 0x25025f9c1370276 0x8ac10b8bf3077e 0x20e25f9cbbd06c2)))) (q (q (q (w 0x21c42b0c37f0ac2 0x4ec3b584070602 0x3d542074c0f826e 0x22ec4a084770602) (w 0x8ac10b8c0f0b5e 0x196c2b88bbd06c2 0x2fce0068a3717e6 0xdc40c9819b1e3d)) (q (w 0x35ac588861506de 0x251421e8938981f 0xd840198160982f 0x191c3958dba9867) (w 0x24d449c8c1717a2 0x3d944a288971276 0x1d342af867e9877 0x36ec3d087710dc6))) (q (q (w 0x33c29d455f8ed6 0x1f4c6e1851b06e2 0x2e944df4c579ace 0x315c029801f0046) (w 0x157c276860d0fe6 0x64c0cd8041047a 0xc04206827304f2 0x71431d81d71876)) (q (w 0x79c2b88f650462 0x1e743598cc098b7 0x1ddc5bd83bb099a 0x52c0a88f6d066a) (w 0x221429680e107de 0x359c75f8c471186 0x10f47b64c5d8ed6 0x32443bf87810906))))) (q (q (q (q (w 0x22418382ff0f1e 0x182c0b0840d058a 0x79c32d8c5d0c1a 0x29ec15042c58bd2) (w 0x1e7411c810d0d66 0x32345868b7b0776 0x3840a583350eee 0xb1443780cd0a5a)) (q (w 0xaac1098aa10bd2 0x15c47b28c3318b6 0x32446fd42c586c2 0x17a4307823d14ca) (w 0x103413980590bc2 0xc046478d9b0abe 0x8c449f863b03ae 0x22dc0f385710cb6))) (q (q (w 0x157e4f089c5133a 0x1e7411c86b31051 0x1ddc6468b7b0776 0x11940a58f19066a) (w 0x334296837f01c2 0x2a8445385e10bd2 0x30cc2af82ab0426 0xb1445b89c51372)) (q (w 0x15c47b2876b06c2 0x10341378c46858b 0x120c243860f0c16 0x1694162455f887a) (w 0x28dc09b813b024a 0x17c00f8d80858b 0x66c11e87df0fd2 0x103413982790326)))) (q (q (q (w 0x111c32347e98d22 0xdc43998dc314f7 0x1fcc0668805021a 0x84c2f488910fbe) (w 0xc044a08aa1044a 0x79c3f4830705fe 0x1a444d088bb1392 0x27744f4847706c2)) (q (w 0x15c409282c50b5e 0x13bc65542c5946e 0x2c443d087731ac6 0x2fcc1624a379b76) (w 0xb16016800d0742 0x122a5f9cb7f1271 0x9a41338dbb17ba 0x24c41b78c3b0eee))) (q (q (w 0x99e7b28c171272 0x36ea5eec08502c1 0x10cc5794c338bba 0xd0c3a5873f1ad2) (w 0x99c5ee8af38682 0x4ec2b885a516fe 0x3a0a61dc32b026e 0x1ddc11b879d0dc6)) (q (w 0x30ec4b985af06de 0x30ee39f832b0e92 0x229c5bf8bdd127d 0x4ec0068b751876) (w 0xe8416283410686 0xb161e7802d001a 0x3bcc41e85d510b5 0x13ac23587730eea)))))) (q (q (q (q (q (w 0x15347a78f7315c6 0x1b8c34e867896eb 0x155c3d0823708ca 0x36ec397872d06de) (w 0x196c5ba89710bca 0x303c29d4bdd88ee 0x30ee1128360981f 0xb4006857117b9)) (q (w 0x2f76162854d0b5e 0x21140cd88090ca9 0x3dcc2358ccb107a 0x25b44b88517162e) (w 0xf641eb889f12ce 0x16bc23b8bdd07aa 0x494162854d0bca 0xb432d8571001a))) (q (q (w 0x8ac10b8838858b 0x4ec59c85dd06c2 0xf5401683a1026e 0xb14492800d122a) (w 0xb7c410824a87af 0x18ac79287d50f3a 0x136c2e9872b0c52 0x10f43258c470c8e)) (q (w 0x24a43478bb707b3 0x247c48c892307aa 0xb42b883d70cb6 0x247400683a1122a) (w 0xf5e16289250b4a 0x2c6c32acccd0905 0x1a0434b8929087a 0xb7c2b7867708ca)))) (q (q (q (w 0x36ec3ce85dd0dc6 0x1d2c1b782370eee 0x24741eb87490656 0x15c449285a50ed6) (w 0x224c48c802d026e 0xb14491891507aa 0x11dc2d743d7801a 0xf541eb854d16ea)) (q (w 0x3416289151246 0xb16016865b0ae2 0x1c8c00580150ac1 0x33c1b843d78ed6) (w 0x17542e987331b1a 0x7e46238cc50c8e 0x260c00e8c3b1266 0x261c21e88a312fa))) (q (q (w 0x3c945ae879c8ac3 0x191c2ea85d30e56 0x10f40fc8d9b188e 0xfbc0448cb09073) (w 0x14b4070815102c2 0xd843b5821311fa 0x26342b088391266 0x15c44be865b07ae)) (q (w 0xf5e1ef8695130e 0x365462b86af19a5 0x3c643f18e391932 0x8e4371867f08ca) (w 0x346c00e879d046e 0x1ddc1ef8c8d16f6 0x1d241a1834111fa 0x1dac4c0869507ae))))) (q (q (q (q (w 0x260c09b813b0b4a 0x344b288a312fa 0x1baa1ebc571130e 0x1e843b9836f047a) (w 0x15862f28ae31622 0x15820f2c0b703c9 0x11ac41f887d07be 0x16bc4c484771ee6)) (q (w 0x259448b898707ae 0xe84016865b058a 0x3422016c571001a 0x6043e942c58d8e) (w 0x1ba40868803100e 0x282419b833902e6 0x90451d8ee519ba 0x2a34705418187aa))) (q (q (w 0x9ac2b6840c87af 0x2dec5868c8d02e6 0x2ce62438b151542 0x6821ebc76b07ad) (w 0x32aa5aecbbd0e8a 0x27bc21e8b1b162a 0x1e744a1817316ba 0x1ddc5bf8b7b161a)) (q (w 0x277c1ea88bf139a 0x249c4de86951316 0x27c41eb84651542 0x15344de86950302) (w 0x22fc493898b0ae2 0xf5e2d789cd134a 0x1d1c3a18b770ce9 0x1dac0ad8b190ade)))) (q (q (q (w 0x2c64546878c9633 0x10f459c4a8d8ed6 0x1a541ea88bf139a 0x2ce65bf89429633) (w 0x277c58c89ef16ba 0x2c664de898b07aa 0x2dde33b82371919 0xf5c54684651631)) (q (w 0x26f434a818113e2 0x249c4c585710a9a 0x16bc4e689a5117e 0x3374792855487af) (w 0x1556120868b1dca 0xf542aa869d13e1 0xbd2546c9271316 0xbd633d867503ae))) (q (q (w 0x1e7435684431891 0x319c323830705fe 0xdbc79282730e5e 0x189433b4b1987aa) (w 0x1e7439b82370dc6 0x145c19a8777191a 0x262c1ea855513e2 0x2c425eec975124e)) (q (w 0x2c661ea836f1632 0x191c0838447142d 0x1cbc395877306e2 0x285e3d0879d0bd6) (w 0x306c62dc4db0c95 0x1abc4248c5d8886 0x17ac3ca83690e6e 0x19e4232855717f6)))))))) (q (q (q (q (q (w 0x8f411c8a170dc6 0x33644f78b19046e 0x1cfc39c836103ce 0x22fc4d289cd17ba) (w 0x15c42aa89f10a2e 0x2a34493898b07aa 0x344ba85a513ce 0xdbc7198b1886d3)) (q (w 0xda41eb4a1787aa 0x277c1d0813b026e 0x494016800d12ea 0x32247278b3886d3) (w 0x279c2aa89f106d2 0x4dc1d083d70b4a 0x262c1ea81250276 0xb40068975124e))) (q (q (w 0x259c4b68f20805b 0xda64a58137913e 0x315c40280010219 0x3afc6cb87f30fbe) (w 0x2a3622e82a487af 0x322c4fa4b39824a 0x26b44ea89611382 0x2ce25eec45d118e)) (q (w 0x341b485af0a9a 0x11744f14b39949e 0x15341b48a4f1672 0x117600681250b5e) (w 0x2dd20acc15913d5 0x133c29c4b398b8e 0x1f8c6fe8cd30c26 0x171c4f14c578336)))) (q (q (q (w 0x11dc2d281591672 0x15c4006812508ba 0x1b8c3b8879c82b3 0x1a5c5a986771c9a) (w 0x11763198c23046e 0x20437182151811 0x137472687710f3a 0x31143678b530ca6)) (q (w 0x1dac00686330d2e 0x3c2040c1590b5e 0x146c604c7db1002 0x2e8c29c81ed03fe) (w 0x2f425d1c43d188e 0x2df462fcdbb03ce 0x382c38a87711a56 0x253c44d86d7196a))) (q (q (w 0x157a640c95f12aa 0x1dc46dd879d19f2 0x24bc6408c250e82 0x2aac4a7895f1072) (w 0x16bc3b5865b0102 0x342b8815906d2 0x254c22e8aaa8103 0xda42d7876b0102)) (q (w 0x3632040c00d02b2 0x174c395842f1a3e 0x191c07380ef0baa 0x7f421e8bc1188e) (w 0x17746c4855e9903 0xdbc1b68b1101ee 0x1a5422e89529957 0x341b480811eca))))) (q (q (q (w 0x2060ac85af0ed6 0x10346fe860f0f3d 0x121c241826b09f6 0x183e75f8d971922) (w 0x120c13586110819 0x2041174cdb890e 0x196c5ba87fa8103 0x25bc2354ceb88ee)) (q (w 0x16942b88cea92df 0x33d60cd8a3699db 0x308c5028bf7047a 0x17946dd87730eea) (w 0x25644ce89c513ba 0x11dc2d28ced12e2 0x340ac865b0102 0x1b8c61f40818ae2))) (q (w 0x24cc0d087710f3a 0x18cc611823716ce 0x322c4c68c29131e 0x228c4c389810d2a) (w 0x5663b5897d1306 0x15c4614898f0b5e 0x187f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048942596),(6,9371954901326381654134),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(22,345764107577363285127564784482007359938678),(24,974901),(39,1582191373794627758048966672064521),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(54,1008906932113375284),(57,756688309946753156),(58,900803498022609028),(59,7969961814929763090585),(60,7969952776388654669868),(63,774704906338050089),(64,1557183106043505383344147431000760404401965956418947760169),(67,1130520617881436317),(73,116558971207721),(74,14942214005766452543494),(78,7563944286425543966854),(82,74355727132375418844422291),(83,14124629646585805067005501169647878150),(84,95668115996806),(88,237708063293524588112805699590),(95,8265006122472333050007),(98,8560226109437932511365),(107,864790645533081752),(110,14631002263),(121,207993875130454222513822023684),(124,75566940325728392431321220),(128,1764762774112797123438590556241924),(133,10256632915856673923090),(134,10256777031044749778962),(135,10256777044239291965458),(144,819742003801809042),(145,7896021705798877626412),(148,1053962173800874068),(153,864790095776448557),(154,68913457641441878597869605),(155,6715186853313629306933),(156,8449581680390435315910),(172,172874362942803432791580435364330368166326633425707049),(174,1416257949668587551536609857461702753658208262),(177,67706930204832396812746805),(178,314465787076142179538849431558),(192,172880724449083081785109934608185095815174),(194,122610177499282),(206,572010484829167638),(208,16779092141),(209,35666780062882019517390879),(214,69217681696025300120870952),(219,869290396399902854),(233,571989053424550845551147974709),(236,8707917141872414662796),(239,15704875175),(241,4685909893919766388768),(242,436900846807425041),(251,3837138964855463813125),(279,524944611737927279855950004289),(281,1144019866924589109),(282,16845357141),(292,10846928735012546469922),(293,10847144907794660253730),(294,4381527892462762608930990872215688),(300,14497259693),(303,819750800968704162),(304,1035923583082487970),(305,64875347238950),(307,170628125935528867784519207840727637753733218562310185),(310,3246910701343672049684),(312,17614218285756137261368010798925365268),(321,4353679326865300561939),(322,3557138468),(335,396363501889232916),(337,6641584541098335281192),(338,569506824419089999982695555113),(351,130307833151588),(353,7895963138110584791080),(354,1067472972145819688),(358,8707786535833684967581),(373,1148524020201087110),(374,16846069956),(376,55529699713065),(377,32947139699609123953328172),(378,609136625549358428175966994597),(389,12064458881523320717328),(391,97318390186118),(392,105563585749045),(394,106114751643782),(398,7932955736791659724953),(399,9408852893623653761158),(400,2089189),(404,125909249466537),(436,6715425560588701933622),(438,34088551759894),(442,9076843046385531412643),(443,2211045120615058318880037296160812),(444,269896318663066720822047588356),(446,2210990642487842662560749511032836),(447,628947897159989207148361072787),(448,855785096552431766),(452,128657491853468),(468,69823350808617),(469,8264956587270854148140),(470,12953510069),(471,138002400739352),(476,15839461589),(482,10883876259756947587076),(486,35666890770370808653717577),(491,5926178715325494948825951782294711962166855020802816289726470),(492,778596042343690642022935424289930035455796109915833303076),(494,64874877280281),(503,1108014716453273778),(504,1148524020670529670),(511,2576158204646452404358483781427224),(521,5213111640692832034953682929107078),(522,77682560577619534917410966),(524,1125957088226066500),(529,1044962114592628775),(531,89070240825411),(536,887298196832829572),(537,109412279795844),(538,950348591616016516),(539,1022406185653944452),(543,3394597273064513806341),(546,1947346557157528768147616300138502),(548,11953868503918762827780),(549,11953940561512800755716),(551,810733703357276225),(552,534854479060395826285521346697),(558,40878446674045225068073391680569925685),(559,1026932878649892996),(560,1026937276696404100),(561,1026937276964839556),(564,179226167279687),(565,179227241021511),(566,179227241136199),(568,14362935495),(569,15436677319),(570,15436792007),(574,11601829017109211777988228838293073516571255971846),(582,76775866352538295909933203),(583,117112082866375),(585,7969961814379738636420),(587,38387748641263419956805654),(590,495214402687944545093315633158),(603,14942340130748496445506),(604,3837386664484639416328),(605,923326993851793540),(608,3726571092053426774041),(609,12282405017),(610,986377388634980484),(611,1058434982672908420),(613,128657491853447),(620,32040076422540174180368404),(623,631423777496859430071611629702),(627,17114808556),(632,3732416491514034475475223639154761),(633,2089196),(634,116559508078625),(635,7969952807180618244249),(640,1513254010118275088),(641,1513262256791060496),(649,1008921229187940496),(654,262469585527588075253608267780),(657,14942268070955837972498),(666,2097252),(672,8560320693827207323812),(675,8449514104402369118341),(681,292185285143130405016711774231),(682,38387748668284466287271977),(687,141574248110186152124839807446498358575145),(688,7423676387373565113074112522543145),(689,53330676514847),(691,999917878962077846),(694,237708063293524588112805756934),(700,7896071203610115440665),(703,3579091736497542848537),(706,123159664853081),(711,9408825884121054503059),(714,3578997148809330630676),(738,235228555994759613458237407236),(739,2364126737711252508667925644005696769951604760),(759,584378428746742609997659922589),(760,14462814860124271362078),(761,12913288357382577635358),(769,1008928926708973726),(770,1144037465621479582),(771,1144036915530088606),(775,3506484846171188075998380412349506657887694072741046481247531615345893382),(792,53332220174368),(796,9408947492308324499622),(798,1053968771944571042),(808,8707894650265174311064),(810,1416241617112200621566693666721034888383152134),(811,74355727132375419582750886),(818,3837251552646923583513),(828,1071984270166769830),(830,8781690628810659405990),(834,486445391383535689),(863,67706524398987372758450272),(865,436900846807654432),(869,8560262138234951311496),(872,125909249663177),(876,923333042709495965),(879,6778429485),(885,1648378493627318318),(886,1648386740300103726),(891,9371954913971772252307),(892,7969822195092963901573),(893,77380661420849021597499567),(894,1053962173263577112),(895,1144045712696983726),(901,57430765657765662059315344),(907,77380476899356842233954519),(913,8449473576405178662976),(914,69826907979838),(915,74357461333487230077264041),(916,828750302635278345),(941,4685909892270431715390),(976,69826371108926),(977,3247009800328629886996),(980,7895778474032449986613),(981,207993875831552096154192756740),(982,783714856385847430),(986,1153061708313116862),(987,65289927187904618030112904),(999,2028404381750012634529708617285636),(1000,56629211357225),(1001,14499438098204019703812),(1002,14610298737421724516418),(1003,222849155601905810708910620676),(1004,14647012050793696116740),(1005,14794586003383372529668),(1006,14794766178158820032578),(1007,14610172612439680614406),(1008,15089733908562725355524),(1009,15089787958356128956422),(1012,75586034004680468006624550559210089085457916697444358),(1013,193141617416327572405648146436),(1014,3219725),(1015,138002401067072),(1016,14351918195407746891782),(1017,14462598659850004201478),(1018,15052948535398095282194),(1019,14794640053176776130566),(1020,688333048816540419273290604562),(1021,7896017181306113409089),(1023,3219733),(1026,3252503),(1028,3350807),(1029,396363501956341780),(1030,106179065928803219218377066674079066619910),(1034,292768064666443817),(1036,74356870862036485904154771),(1038,3350821),(1040,3252519),(1042,3350823),(1043,1346637318593495086),(1044,11145132046658270196459551353708275680133247008774),(1046,2498849),(1047,292768064196681769),(1048,3350833),(1049,3246811622151467204613),(1050,89070240825351),(1052,95043462200157549075065359410391665532256977093500969),(1053,3252549),(1055,3252551),(1056,3285319),(1057,2679079),(1059,2097357),(1060,33551602663466231138893870),(1061,17047142519),(1062,262472305979671137239970709570),(1063,17181114392),(1064,15053020595190753755202),(1068,3219805),(1069,14499618272979467206722),(1071,89070240825423),(1074,125909249630372),(1076,17248010319),(1077,252563344060155608334577418256),(1079,900808995714924616),(1080,774708206148550700),(1081,756693807639068712),(1084,8707642415697001283718),(1087,1144003375592931454),(1090,1026909785281298532),(1091,89070912028804),(1092,1035916984536039526),(1096,963859390498111574),(1107,954852191243370580),(1109,7969822202789545271432),(1112,887268507200036900),(1114,122060489269402),(1116,810737003167514676),(1134,729666712316706840),(1137,95118293155973),(1150,864780198695960640),(1153,69823915515782244624121992),(1165,819744202422255670),(1168,12961311711839042777250506621497425924),(1179,423386199433338905),(1182,1338767792904755849467804898082820),(1192,106115154485412),(1195,101167217844357),(1204,959355790870757508),(1207,252561531298705554139634515972),(1215,571991241563496474),(1218,35738154885168),(1226,531458844581601302),(1227,30528623955077412745027609),(1228,1026913084486623269),(1229,14295793843),(1231,549504032503906339),(1233,4501537037571811065906),(1235,130306423800013),(1237,117112082899085),(1239,14647012061241271173124),(1241,67103352950441143751065734),(1243,8264956589474239889504),(1251,125908578640073),(1253,1144019870817902727),(1255,125908511531209),(1257,3579051192005664382998),(1259,609136323243927384943985213586),(1261,69823350874138),(1277,1031443076219551945),(1278,123159665344601),(1279,127008962683081),(1280,123159665246297),(1281,3468384250457521315862),(1282,3579064714899979952159),(1283,3579060208551909056537),(1284,4058752127206357917737),(1285,8523224525002375504008),(1286,7379512873936181411912),(1287,828761849185280169),(1288,193133457167108237248782532614),(1289,9445804950009054306449),(1290,2150158270771006118228631549427716),(1291,16534653530256505156115628077037127809711158378502),(1292,105565935550609),(1293,32989040254996),(1294,77077212341178725563400278),(1295,4026966052),(1296,4990047236498757693006849277739141),(1297,1026915284316102803),(1298,3984965149814423920681),(1299,486445391383207977),(1300,69826908110910),(1301,8707655931444088512657),(1302,1153045214564450449),(1303,436884902144081945),(1304,4990039804325714370577877165088902),(1305,2089153),(1306,1044961022799421613),(1307,247746667006453188351885506676048682795024),(1308,90713736257586),(1309,463904850171019305),(1310,628947897159993720095179522198),(1311,1153027620231028896),(1312,454896551270432813),(1313,270245118056177705),(1314,99517145055385),(1315,207993875314980211695542222854),(1316,1049448671051579432),(1317,4058752127205888016406),(1318,193140408490553001469529890820),(1319,126457260343401),(1320,74355727132375418508853392),(1321,14497259667),(1322,9076798002144061595846),(1323,100065961246871),(1324,7268485587786221010952),(1325,1062976521022054601),(1326,12349513875),(1327,9076770979996407218326),(1328,571992890830938160),(1329,17181958380),(1330,2150158270771006118235229424582662),(1331,572024230804963383),(1332,17614096554156082120668578286408024070),(1333,1049449226176331828),(1334,959364587500781715),(1335,1153045213960806560),(1336,954858789118541908),(1337,7379458828537267028020),(1338,8560302678878136615048),(1339,833258850064269364),(1340,15839174820),(1341,3837377684775725465605),(1342,64382716314359581811826824),(1343,69218419556783805007446152),(1344,64683877601354501627150358),(1345,97318120980524),(1346,3320801259330159706135),(1347,98967589756989),(1348,9408839395470833500310),(1349,12147597349),(1350,21011093276582647823646059775897187328533729714200),(1351,574473094970082794893887996036),(1352,14698610901),(1353,17181917357),(1354,828761849185247395),(1355,99517749076121),(1356,4706083584322330994628697533776004),(1357,869292046204256390),(1358,35737685041193),(1359,4353827965996116385811),(1360,69825297129527),(1361,7895778485578060464195),(1362,30240126828564),(1363,17181745316),(1364,574469467638996418572978274436),(1365,564551437484467110399026118709),(1366,56631627382820),(1367,9076626847213192241302),(1368,8560320698775009566884),(1369,8412580045369423429668),(1370,1013416031379914912),(1371,972878684850667655),(1372,8523368657784919367830),(1373,569490805229620367418743758854),(1374,17114652862),(1375,6678523052597913075780),(1376,69218973125754597615673497),(1377,9408668240540568117398),(1378,1153049061915730089),(1379,125909249368228),(1380,101167217877155),(1381,12148121763),(1382,70126146975197199200444552),(1383,1031425481348817032),(1384,8560118008751278309512),(1385,1148522920622030982),(1386,8560118009301034098824),(1387,455614226734465457947457683590),(1388,1153045213155164313),(1389,1153045213155139737),(1390,17248010336),(1391,16846200958),(1392,1153045214564819104),(1393,572024229395619902),(1394,8302007697010741919880),(1395,14497276117),(1396,130305013612608),(1397,1153027618821636249),(1398,1031425481885761705),(1399,8597088067438211022912),(1400,1144037465016746073),(1401,532369229696033565322461044801),(1402,1062977070777532579),(1403,2048225),(1404,8523395679382683590806),(1405,140203102052525),(1406,7932955736791659724950),(1407,3557064724),(1408,288589690493619209703621491334016441786408),(1409,1044961020786090153),(1410,8560320691627378450601),(1411,8707908163813708046537),(1412,9076770979992178516051),(1413,16779059373),(1414,8523276310),(1415,141301472034900),(1416,69825297104947),(1417,571991241563455530),(1418,3837319124235667931153),(1419,4353854988144777797654),(1420,11601985131855003127344389604771019599228814262278),(1421,499958389490360388),(1422,35738288791561),(1423,70126220906306276448059542),(1424,50583374045204),(1425,869299743725060230),(1426,14124386227962115924295612256487645190),(1427,140210792108072183817423701499176711929860),(1428,59380540940324),(1429,4362510372),(1430,69823472861486167660634246),(1431,14352044320389790793794),(1432,619044377104023640624369950889),(1433,138002199421054),(1434,9445881511203122495678),(1435,77078097843478997297979561),(1436,19366926235330580429290906030772298197707790819352),(1437,97318121750662),(1438,120411020501188),(1439,1125957088226066468),(1440,1108014716520554694),(1441,1153052362263036112),(1442,17181917413),(1443,495233748711197223085636001942),(1444,8449424029661579591720),(1445,1040457422299799716),(1446,14698586308),(1447,797232802361991302),(1448,70126147164348933305843845),(1449,1040457422232715464),(1450,382838957232390169),(1451,1159776240684575314030217704103534202957479942),(1452,3800484178484351311913),(1453,64874877435911),(1454,15369412781),(1455,1040457422434017446),(1456,74356870835014338048475289),(1457,415961757322706005379592093700),(1458,292766964148150304),(1459,3557138473),(1460,9076838540034976899143),(1461,554002134774620196),(1462,8560320698774203957381),(1463,17181802723),(1464,328785314464317460),(1465,3579051192003785310228),(1466,2576158204344220958474122383917118),(1467,74357719601440902301605943),(1468,3800421132488084480041),(1469,64874877411369),(1470,8707786537483153735837),(1471,35738289020969),(1472,255045572327589054522597621764),(1473,2023653),(1474,572010483352510489),(1475,1153034217501991065),(1476,55529364168749),(1477,17181925502),(1478,17047535735),(1479,382835108740366361),(1480,4353895527688249614374),(1481,391847256133091353),(1482,1067481769178464308),(1483,17181950078),(1484,35667149065323534627446819),(1485,11073495093),(1486,3247009808025748152345),(1487,8707903660214080315556),(1488,9445602261084834889862),(1489,1159776240518584110977876747572421164949241862),(1490,31435797948646748888268820),(1491,752158315597078564),(1492,7969961829224420925593),(1493,2576158204948905274243567503949862),(1494,8191322751510859112615),(1495,3394597273063037247508),(1496,968375087236694163),(1497,7969961814929762885768),(1498,129757876101284),(1499,12148162597),(1500,1933537),(1501,414377898519330841),(1502,125906229543085),(1503,923334692245373085),(1504,454893802491289620),(1505,1582191373794443236556237485244420),(1506,553993337607725076),(1507,1416264758639401655007404495936381226739753001),(1508,574474001664461016664517189785),(1509,69825901027369),(1510,382835107532316680),(1511,71939609662749817773015190),(1512,6378258778879422350995341158354105329372693436100248005279750),(1513,31435650374687562276151304),(1514,14430150857),(1515,4362510356),(1516,2048109),(1517,106115020169380),(1518,11551264978718973268459057498890794893294572201028798292238360),(1519,17181769957),(1520,1148545463832297670),(1521,70125113957525223174881433),(1522,4353710854812276760623),(1523,14351864145614343290884),(1524,4353868500592994476102),(1525,905324691513983121),(1526,1152978685990289444),(1527,4990007617582793217391287194861591),(1528,140203236565190),(1529,7379472288206509555753),(1530,9076798002144061571095),(1531,1182071540700742935863330639093768475816304672),(1532,9445602261084029558918),(1533,4353827965997123420182),(1534,553993337607725124),(1535,8707655931444424056965),(1536,129208187396260),(1537,129207985578148),(1538,869290396399935622),(1539,32989040255012),(1540,163423802475811881415342080004),(1541,1026915284315185189),(1542,83017289097254),(1543,95043462122094050348902664011175413204038174325940228),(1544,9076798002144061317270),(1545,1076430138118160446),(1546,7969961814929762943129),(1547,8412616112100734443564),(1548,3286111874179291240596150509764612),(1549,50583374045252),(1550,454896551404675113),(1551,1153027620231053345),(1552,9445804946159153053865),(1553,531458844581601318),(1554,2048173),(1555,554626153516774707917492453380),(1556,463904850171043881),(1557,1026915276597567525),(1558,8560081976655522889765),(1559,123155503587413),(1560,486445941138989091),(1561,1004372544079798327),(1562,8523395679932774949014),(1563,200569862779104514964201865222),(1564,9076838540037124382759),(1565,99517749108869),(1566,7969885235041178214486),(1567,20463442842079363170850000535214650135074541314089),(1568,16846094549),(1569,9408902454662783312048),(1570,15504023748),(1571,257522057127387096415266742308),(1572,2576128491667288936085706539925510),(1573,382838957366747161),(1574,9445804952208077758609),(1575,137451033493548),(1576,96768634421388),(1577,8191327264457341984921),(1578,292766964148076561),(1579,778599783970514152408370847804517095153691911703765434374),(1580,1153061699789250623),(1581,3837377682026409787428),(1582,3837377678728411848740),(1583,67883441272809033632910244979700592660134769683251211654125658118),(1584,1153061707440644297),(1585,3579091739248066830367),(1586,3984965149811403948052),(1587,486445941139071012),(1588,139654822822014),(1589,77078097838972098397413542),(1590,8449410519962276364451),(1591,382838957232504857),(1592,3984965149813551734820),(1593,3984951630217771032612),(1594,31435797948646749693878342),(1595,30528623955072464741277704),(1596,2089210),(1597,1112518865702125732),(1598,35667112099754152328241177),(1599,10293634499191645536262),(1600,1416257950665893961203115115260769922072256518),(1601,8781695141208057897161),(1602,9445881507353825304736),(1603,4353927054535982620710),(1604,1026943871617933408),(1605,141574248110168820057337192992446127349766),(1606,8523276326),(1607,3726571092053426774024),(1608,3763523139640452431888),(1609,1582191373794258791633498526580740),(1610,9445881521099733712991),(1611,3732416504209231532651395471024160),(1612,7951019038277249810684646955024390),(1613,48380659310599),(1614,314460346467187013344116736004),(1615,609138438938069845619039060134),(1616,1053962173263740972),(1617,140750373781548),(1618,2150098839976533167854894152990724),(1619,2251510887994791519974630409420804),(1620,58337681387912967446831238),(1621,12354654318558390438597558531906405905466314175998725781266470),(1622,21103888009982114734779485821702635526),(1623,3579064713801475137568),(1624,1053962173263904832),(1625,1053962173263806516),(1626,17181343796),(1627,414379549934125075),(1628,130306759196736),(1629,130307833151532),(1630,463895503181217827),(1631,3579064689608527872017),(1632,2576128492272046993798200480104454),(1633,2097325),(1634,30528623955072462795079700),(1635,4353895527687310065702),(1636,463926291654434857),(1637,30830265051100522454581254),(1638,2576128492272047016320048250077190),(1639,6641557529948280332349),(1640,4353900032386247475235),(1641,123314344747336099095494722),(1642,17614238568164229386743440200291106820),(1643,463926292661215268),(1644,2048229),(1645,141573583415041285557721430125512816402471),(1646,463904850170945558),(1647,69825498636350),(1648,4990042272649342409390900605296790),(1649,1053962173263822902),(1650,586837986629301299864293244969),(1651,69825498636353),(1652,1067479020399394868),(1653,314456467961044413875635447481597342261310),(1655,119688341966159519812812806),(1656,688333048816540436867087261714),(1657,4686022498752112500783),(1658,2029540696116864526415051129306673108893311006),(1659,436884902009765913),(1661,3837125451857222836232),(1662,1925349),(1663,12148048019),(1664,69826907463703),(1665,436899197540278292),(1667,38385682439273085002948645),(1668,1053962173263708200),(1669,572024230804963393),(1670,46733606690841),(1671,101167217877125),(1672,9076843046387409870887),(1673,116559508144280),(1674,46733271146521),(1675,302093036734689096261987229717),(1677,69826908004383),(1678,67078128689202),(1679,69827176611919),(1680,1744450650320982405170890815881220),(1681,427891998285537300),(1682,572024230804463647),(1684,17248010304),(1685,138002400968756),(1686,292768063391211537),(1687,16779141293),(1688,35738154819625),(1691,35738154688537),(1692,48384216424468),(1693,17180901461),(1694,15906078820),(1695,172883050090956037222796190724051727155206),(1696,15905620012),(1697,531476438982516743),(1698,1153045214564786336),(1699,51682885672982),(1700,130304208306228),(1701,1130532163559194708),(1702,8560329705974398525551),(1703,2097371),(1704,17181605972),(1706,2023597),(1708,980472087565787576298069237766),(1709,19607695129203419520865495694713159684),(1710,35737148137504),(1711,12953387048),(1712,255),(1715,50583441154115),(1716,819754649997312054),(1717,53332488683599),(1718,31435318297265438485454873),(1719,292766963879583761),(1720,4686022498755132506159),(1721,12148048035),(1722,14905257468874591666192),(1723,4686022464116690862106),(1724,572024230805094455),(1725,631423775762676315617599103120),(1727,572024226576678938),(1729,1071984270166646947),(1730,10140349680523839737973929577654507862107072307232),(1731,2109588495269298967992738181750792),(1733,1148545463832068262),(1734,2048768509300306193827614299308036),(1735,292185285143112391168226803750),(1736,33551602663466231138893873),(1737,499956736397221924),(1738,549504032302604307),(1739,436899747295649815),(1740,4501537032622733451283),(1741,481942341511651369),(1742,396363501016350739),(1743,1044962122512375981),(1746,7527046289180872278148),(1747,9224480046622621212819),(1748,69825498636343),(1749,4501537039771236974642),(1750,1148544911861424294),(1751,69217681669002059599462444),(1752,125906430894124),(1753,32644834507276465109377092),(1754,40878466961410817424006821977403351122),(1755,572024230268117079),(1756,42540468498610612043376402009982492742),(1757,572024229194113079),(1758,8560320693277451428004),(1759,77078097811945552831226054),(1760,9777152703221035737092),(1761,14499438109751106387972),(1762,887309743919513732),(1763,9076622342513851834518),(1764,572022031244574771),(1765,1153045214162165920),(1766,571992890495377430),(1767,12064648055249806393410),(1768,172883050740102098074403659647592524513352),(1769,454892702778163205),(1770,160627567726412864958653021312499385942020),(1771,572010483352567839),(1772,436884902009823263),(1773,1126025815219912869),(1774,125907034874025),(1775,17181745278),(1776,14497259699),(1777,65289927305007552445276183),(1780,15053110669932885622814),(1781,3726625139097782788121),(1782,436884902143983641),(1783,35667370430758769427931209),(1784,584377824689863854081204355237),(1785,972894631594893445),(1786,572022031244836955),(1787,9224480051571229081778),(1788,33249297426088779860983830),(1790,2576170576490284032236265043787782),(1791,118761685950660),(1792,55617340003333672759754888),(1793,4686004471159463534630),(1794,4353854988144777797702),(1795,2097407),(1796,129757943210148),(1797,2048233),(1800,4353931559784541732914),(1804,21103644591356310488466182758950109190),(1805,70730204146716229030150216),(1806,3984965149811873849380),(1807,106179065827373837923690248959914928029700),(1808,2150175607069896720337866078683142),(1809,828746454143139873),(1810,436884902009741329),(1811,436884902009708561),(1812,144295842289536806560234485352461299482630),(1813,35665710034617308832768041),(1814,571992890495377446),(1815,118780098020886115820675078),(1816,7971204877374129493704384326991878),(1818,4353827965996116631574),(1819,1144042962843959422),(1820,1582191373794258791636246970105860),(1821,69521647243951634381611060),(1822,35667112131297494145056841),(1823,436900846807162889),(1824,1153061709118496927),(1825,140203236565206),(1826,900805694293991495),(1827,2150185509078721673959301611405318),(1829,129208120172745),(1830,2048205),(1831,127008962420909),(1832,3837377668281373466660),(1833,1044958822568140969),(1834,454917992216961065),(1835,4353900032388126613551),(1836,3579064702802667421704),(1837,9408947490659057287334),(1838,972878685253345416),(1839,8523220017553987543176),(1840,8560081976655388672039),(1841,819750800968704165),(1842,3837377677628094578708),(1843,2097261),(1844,968391031162069145),(1845,32644834507274265884655636),(1846,454892702174224403),(1847,1148542164492017842),(1848,1012664271464551554390421651462),(1851,9224480046622352752787),(1852,8265105231901643972648),(1853,15906586668),(1854,9445881518899301408958),(1855,15101255893),(1856,117111478845593),(1857,74357719596934553291792550),(1858,8032148663392491718352965956927494),(1859,70125113957525223174865041),(1860,70125113957525223174865049),(1862,9445881521099733713071),(1863,1040457421293019305),(1865,3246910701343672049672),(1866,1031448572636536996),(1867,101167217844387),(1868,9371761233896812986494),(1869,70126146975193350909526149),(1870,8449514110450958409861),(1871,4686022498754864070703),(1872,572024229798092847),(1873,74357461130824696754151574),(1874,8449545644995675234437),(1875,70124486732196270763475077),(1876,8560118007651766509701),(1877,8560118009301034123397),(1878,9408668240540568248489),(1879,1107986675685277831),(1880,7785341243557791547526),(1882,6789163013784072274065),(1883,9076626847213796245663),(1884,130857454854279),(1885,1416263397509954253663455898288411655410941958),(1886,31435650374687562141933576),(1887,3579082729848782200849),(1888,999917328065290387),(1889,8412674679794598215812),(1891,1933435),(1892,9076798002144061472947),(1894,954868679756455989),(1895,55616233081574212418125884),(1896,486445391383437348),(1897,455617249196601954610082660485),(1898,3837377684774920298501),(1899,828761849185247365),(1902,980477830443131674940632449030),(1903,1581229),(1905,463901001746030614),(1906,4685936917165052977193),(1907,7896017181306113237044),(1909,119988322805682997972582406),(1910,1153058956982681644),(1912,1067472972145934390),(1914,1933505),(1915,12953501750),(1916,3246771085906261729288),(1917,106113409360005),(1918,7896161296494189248577),(1919,13540261456164526620678),(1920,3579064689608527888401),(1921,572024230804963375),(1922,8560118005452541141029),(1923,117111143178404),(1924,2097387),(1925,454896551270391828),(1926,15839436996),(1927,414379549934166035),(1928,31435797948646747076239365),(1929,15369724077),(1930,918828892520923268),(1931,38387195193896963911598121),(1932,31435650374687562276347921),(1933,2097278),(1934,391847256133115929),(1936,38386973792431835131060230),(1937,7971214781801839203305697019215876),(1938,54429986775078),(1939,35666558697448435058401305),(1940,1148541615004516551),(1941,1026937274548166740),(1943,1026919682362122292),(1944,106115020169379),(1945,1153052362330144913),(1946,104465954168967),(1947,486445391383273517),(1949,55529699713069),(1950,74357424408491479600349384),(1951,100617462030500),(1952,1108004270019068039),(1953,12349530293),(1954,12282405033),(1956,680091924392255496),(1957,100617462030489),(1958,455614528965879823710009999493),(1959,7895778474032584220734),(1960,1153045214564909257),(1961,7896021708000048857174),(1963,2048193),(1964,17114808513),(1965,1053968771273293926),(1966,16778248256),(1967,8634058123378244501636),(1968,1053968221517553861),(1969,631423777496863933121885970598),(1970,125357748199465),(1971,1053965472738410592),(1972,1053962173935091798),(1973,69822255308815611099938950),(1974,1053967671761666148),(1975,7896035225396269170774),(1976,7822248249101430964308),(1977,38387748641263419956830278),(1978,14430150809),(1979,8523156962210663760006),(1981,5152353559584448564614699204984982),(1982,9445795942808658911377),(1983,7084364968756828586048),(1984,17282032968886920589289217169884839944),(1985,1338772745269375909803418336673796),(1986,8523251546599669833878),(1988,4990047236500454856520821634154630),(1990,1947304460244021115265403127529478),(1991,55616823449457564566225030),(1992,98966516015165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2448026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac41f887d0ac1 0x11dc2d289891ee6 0x25344c38c29187e 0x15c4006808112ca) (w 0x8945bf82668103 0xcac6b482678456 0x2bca2b0c35d06c6 0xcac1b880f704ce)) (q (w 0x99e2b0835d06c6 0x229c5bf8225127d 0x29741ae83630682 0x15c42d782670ac3) (w 0x22445bf812284cf 0x29741ae83630682 0x11dc2b881251672 0x48e2b082670b4a))) (q (q (w 0x202133c0f71405 0xf3c016800d0246 0x263441c89328247 0x28ec47e822b044a) (w 0x29741ae832b0682 0x158634a836312fa 0x26042d28cdf1311 0x259401680810ac2)) (q (w 0x15c40918987001a 0x185461b86128103 0x23f411289328ac3 0x25941ef8080986f) (w 0x2dd2040c00d0246 0x11dc2d289251602 0x24541ea89230ae2 0x20415189168247)))) (q (q (q (w 0x33b655683d8987f 0x24a467cc68f087a 0xd740f3874519b2 0xb42b88c3f06c6) (w 0x24541ea8919123e 0x245c091891d1246 0x3352040c00d0102 0x250a091c62b0c52)) (q (w 0xd0400d8b7f044a 0x30fe1b18a5d06ba 0x30fc0b2c16512b9 0x22fc4e6802d024a) (w 0x344ba892707aa 0x25ca016c0811316 0xd422f408199ce 0x132c0078434987f))) (q (q (w 0x2d342a480170032 0x336427286c7187e 0x4ec043878f02c2 0x3d842a440878b56) (w 0x341667e87430f02 0x3d945b54d1999b2 0x302c4a286b91b76 0xf544178c250f1e)) (q (w 0x2dac3b88dba96d7 0x33943c74b6b8bca 0x36ec3b8872b184a 0x34645b58f2f12be) (w 0x16ac04087fb0bca 0x206006802d0b3e 0x266c01b8c250461 0xd8c68c87450682))))) (q (q (q (q (w 0x20416147fb86ba 0xb42cf80870ff6 0x28dc0cd8d848103 0x1dd41b782c3847a) (w 0x1d6c58887a10ee6 0x2d5a5b5ca0515c6 0x308c083872b0472 0xf7c2f28a0315c6)) (q (w 0x14c468c898d1782 0x253434a88a312fa 0x259409280870ff6 0x16ac4c0859f1312) (w 0xb404089170ae2 0x1fec0b24081801a 0x22fc4e68125010e 0x2044c58927005a))) (q (q (w 0x20600688f6805b 0x16bc23b8b391209 0xf545bf41658a9a 0x1dc462f836096af) (w 0x2d744858c250e8a 0x23ec480888f07aa 0x23cc47f8695120a 0x15c4227808116ae)) (q (w 0x1041b6444f8b4a 0x2ff43ce4b57807e 0xb4227890697fb 0x1dcc3ba8bf6889f) (w 0x113a62fc3d51b76 0x342b8812502ca 0x206016808107aa 0x23c20b2c1931ce1)))) (q (q (q (w 0xb447c802d0102 0x113e34c8d9e8103 0x20601680811211 0xf542f28b7916d5) (w 0x23c447d890711fe 0x1e825b5c57111ee 0x1dd47a785571b0a 0xf546dd872d0ee6)) (q (w 0x345b54b798bca 0x2042d5859f005a 0xb4484802d11f2 0x2fdc0c98c56805b) (w 0x1cb43b987750dd2 0xda2040c79f0f42 0x1cfc7644369801a 0x2d745bf893096d7))) (q (q (w 0x11945b5836097ef 0x25dc5e8855f03ce 0x1a5439285dd17ee 0x25b44b3889f12d6) (w 0x344b989710b12 0x89c3a4886497ef 0x315e5bf8931177a 0xdde59483771559)) (q (w 0x1b5c1bb81e714f1 0x2dfc3ce89310dca 0x178462b89770eee 0x25b44b3889f0102) (w 0x315e23b800d0b12 0x1a6431982f510c9 0xbd2432c46f0ed6 0x15941b087470d3a)))))) (q (q (q (q (q (w 0x11bc39285dd16d6 0x2fdc62b89790ed6 0x25c448a802d06d2 0x339c1e7800d12e6) (w 0x27043b5845c86d3 0x2dda5b5c3d512a6 0x1dc43ce86970dc6 0x2a343b5863319b2)) (q (w 0xffc1ea8b6b0d2a 0x19c2a34a8d8a9a 0x2a3443282a48a8f 0x4942a683ff001a) (w 0x1dac432845c951b 0xffc54689e312b2 0x15341ea800d024a 0x257c41c8c4e951b))) (q (q (w 0x3d941ea8aab129e 0x38e42f48c5e96d7 0x39c0778307080a 0x308c0fe8bc10fd2) (w 0x26d44a989bf1c56 0x10161ea8b571326 0x1e7466d823716d1 0x1dc421e8ba31956)) (q (w 0x253c4af87410e86 0x1dac2028aab16d6 0x4942a683ff17ba 0x2a347b283d516ae) (w 0x327a4c9c22f06d2 0x2c443ce85dd0dc6 0xdb41b882370e5e 0x30e41b74a8d8ed6)))) (q (q (q (w 0x17743a38b110f42 0x2a3407b8c351572 0x264c152876b08de 0xb409283ff045e) (w 0xa961b4854d07aa 0x8be1528589045d 0xa8a152c8030219 0x1754424422f845e)) (q (w 0x1e843b987750547 0x27042f28ae308fa 0x3d3c52789eb13aa 0x11f45c1845c88fb) (w 0x38ac6148c23047a 0x3b9c4fe83d516ae 0x2ce41ff89ea88bb 0x34092847719d6))) (q (q (w 0x2de24c9c9fd07aa 0x27a42f28a0519ea 0x30a46118c81047a 0x2f1a4eac3d516ae) (w 0x2e8c2f28ae30b8e 0x10144ea895b12be 0x4944c9845d1eca 0x27f45ab8f4f001a)) (q (w 0x10161b483d5045e 0x1e843b987750585 0x1d6c57185c71846 0x27744ac85e5140a) (w 0x27f420283d51e9e 0x8bc1b4800d024a 0x1e8416f82a28587 0x1dcc3ba8c23079a))))) (q (q (q (q (w 0x17945808b751b76 0x248c49289131cf2 0x3411782c31232 0x3362117c36907aa) (w 0x10166dd82c38ee2 0xdc46e18735087d 0x2d5c75f83d70fe6 0xc1c1358f80887f)) (q (w 0x9ae306860b081a 0x8e41358d67087d 0x13b42f48c8d047a 0xf54202c695080a) (w 0x2d745f983ff0b12 0x11762a683d5024a 0x3dc5de854715e5 0x21945bf8b0d128e))) (q (q (w 0x15341ff83d508ba 0x159222ec00d024a 0x35543a187711866 0x270441c8947184a) (w 0x16244d689f508e6 0x3d941ea854d07fe 0x10ac2af89a88a8f 0x8e4135843e8abf)) (q (w 0x32342e3c4ed047a 0x157c41cc5e907aa 0xffc2c483d51542 0x157e7b281250a9a) (w 0x1d2c2968c3b0869 0x2b2c2b385690096 0x2c342ee893901ee 0x1dac2af8aa116fe)))) (q (q (q (w 0x151e1ea81250a8e 0x157e56582251111 0x27d43f48301128e 0x2a324c9c1e70b12) (w 0x52c65649d581ee 0x1fa429680e1060e 0x16241b081e71326 0xffc4fa83d516ae)) (q (w 0x2c3407b83350a9a 0x264c39f8c109327 0x30d24c9cb0d01ee 0x264c546c46f13aa) (w 0x2a842ee84ed0bd2 0xb422e854708ee 0x4941b4822f07aa 0x9ac6b385c688bb))) (q (q (w 0x1a542a3cc8d047a 0x17a41ff858907aa 0x1d2c5fa83708b8f 0x2dfc49f49938656) (w 0xffc4f14aab96ba 0x1ab426b8cc096bb 0x319c11e879d0c8e 0xdc41b6872f0e66)) (q (w 0x33046fe89a296d3 0x8f4135860f0876 0x9ae2f483d506de 0x1e7432386ad1c8d) (w 0x1ccc19b833918ce 0x3c64135460f8e5e 0x26e423285150b26 0x177461a85670ad2))))))) (q (q (q (q (q (q (w 0x1ddc586879f01ee 0x2aac79589e1066a 0x267445b83d5005a 0x2d743b5865b138a) (w 0xda422e81250a9a 0x7fc53d426b845e 0x159c232866c83ff 0x1a1c1208cdd01ee)) (q (w 0xb0c3cf445d8c4e 0x25fa4d1c3d50587 0x44c07081ad0296 0x6b61ea83430a5a) (w 0xd844bfc73f1325 0x268c2ee81ad1692 0x2ca20d6c3d5005a 0x1a3c1ec4a7b97b2))) (q (q (w 0xf543924aab923a 0x1dcc3ca8dd096bb 0x66c182840c8f2b 0x3aec372837716d7) (w 0x10f422187950f3a 0x189c34185e1155a 0x24ac5468aaa86ef 0x25fc1b081e706ee)) (q (w 0x6b44948b5d0bba 0x246448f83d5005a 0x9ac49185891126 0x25020d6c22f06d2) (w 0x171c5bf89bb089e 0x268c2f283ff13d6 0xf32135c3d5024a 0x1dd43b98b390546)))) (q (q (q (w 0x303a1e6c7a10f3e 0x27a434881ff0546 0x1dd41b7823d079a 0x1e84395872d0ee6) (w 0x3d3c3cf8ee51622 0x33444842a387aa 0x201c5658225021a 0xc045b487f71282)) (q (w 0x2f443f4830705fe 0xf545ab8f4f03ce 0x1a442f285e909da 0x19dc2488038879b) (w 0x250437180850cfe 0x2dfc4dd80670f3a 0x20e444882370eee 0x1cfc1a1834106de))) (q (q (w 0xf341b087490656 0xffc4f489eb0d22 0x3d3c13582a30bca 0x341ea812513fa) (w 0x3bf40d6822f06d2 0x1c3c33c422f835a 0x1b8c11b878d0f1e 0x11dc3d0836f08e2)) (q (w 0x24ac5ba872f0ee2 0x39e42f28b011b76 0x6b41178923124a 0x6b61b483d5001a) (w 0x34432840511fd 0xffc486858907aa 0xda447889050a9a 0x23fa117c1ad024a))))) (q (q (q (q (w 0x17742f48a8d0a8e 0x8bc48586911542 0x4942a683ff121a 0x23c4482858907aa) (w 0x8be0168369035a 0x241c2f289a30545 0xda40068125045e 0x6b448288f10b12)) (q (w 0x8be05d8a10835b 0x562135cdc906dd 0x1624614898f151a 0x17944c485dd130e) (w 0x2ae45e5898e82b3 0x229429681131366 0x564391894c8547 0x17944c482a312fe))) (q (q (w 0xb0c00689650bba 0x1645bd8c9082b3 0x10f430584830916 0x2a344c08c811746) (w 0x17944c4845d131e 0x1a4439285dd0bd2 0x25f40928159131a 0x342c489651146)) (q (w 0x9046434159930e 0xb41ef81588547 0x6b4006891712ca 0x3dcc21187a082b3) (w 0x1b1c65941ad9846 0x4a636381288587 0x32da1b4c5871915 0x146c08643cd81ce)))) (q (q (q (w 0x63420543ff8a2e 0x108e6fe879c880b 0x19620d6c5730359 0x3409b444f88ae) (w 0xbce26982f288bb 0x124655c846f13a9 0x56401683a900f1 0x220c27e87e280f3)) (q (w 0xb1227ec6eb1092 0x1d0c293878f0daa 0x199c27e42c58a8a 0x155c3d0861705be) (w 0x1dcc3ba836f140a 0xf546dd872f0e5a 0xb122a3c57d0bca 0x1e60ac802d00f2))) (q (q (w 0x149c162ccb90f1d 0x56401685450e86 0x378c3cf407980f2 0x171e5f7899482b3) (w 0x15ec34684671b1d 0x1a2c2aa81808af7 0xea44c5418187aa 0x30944a14555924e)) (q (w 0x1d0c493898b0752 0x1e40b1472380f2 0x1554727894282c7 0x2c346f18dba8f2b) (w 0xf5446084910eee 0x312413344919316 0x8f40268b1d0282 0x2c6462e8279031a)))))) (q (q (q (q (q (w 0xc040fc8d9b081a 0x1361ea88bf134a 0x1d043b88c130cfd 0x99e2388d55184a) (w 0x50467f80670035 0x103413c818d03ce 0x18a44148307163a 0x3dc08481070bd6)) (q (w 0xcd45868dbb0e6e 0x22fc4e6802d0eee 0x249c006897507aa 0x1e44a18acb1316) (w 0x8dc11e823904ce 0x6044f883d5142e 0x4944e689a5117e 0x279c02689430a2e))) (q (q (w 0x344ba89271316 0x12444fe8079005a 0x25743ca89ef1912 0x27c4016872302c6) (w 0x249c4c589df0302 0x269445f800d12ea 0x13603c8125139a 0x58e52e86bf06c5)) (q (w 0x3934133c6c71ecd 0x15143a185270f1e 0xb603c804d005a 0xd3a026cacb02c5) (w 0x3bc79189af03de 0x37f43cf4079975e 0x1fcc03c85d50c1a 0x102417e83050fbe)))) (q (q (q (w 0x1e61e18dd7080e 0x58e3e98e250fe5 0x246a09bc13712c9 0xd8c52e820f043e) (w 0x1c8e4a5839d0923 0xb4391800d026d 0x1a3c6764137801a 0x1fa649a8f208f2b)) (q (w 0x20a6499893b112e 0x301c11b82f91859 0x20e61ea8e2d080e 0x4f61e1813d0d4a) (w 0x101c60382371e09 0xf0c35283d51c5a 0x26a43e9413d827a 0x4340f782031006))) (q (q (w 0x39c5ab8dcd180e 0x10241a8819301de 0x25fe1e183d5065a 0x4f62a68125027a) (w 0x1c41e186a91071 0x43209ec13d0b5e 0x7bc3ed88071a36 0xd441a780ef01ce)) (q (w 0x228c4be81250782 0x26be19689950a9a 0x199c4c749b387be 0x179461187a1035a) (w 0x3dcc35383df035b 0x6b43338aee93ab 0x27f62f28c230f42 0x192423586bb1b9d))))) (q (q (q (q (w 0x174c29b8d8d155a 0x27f41f285610baa 0x2634101835301de 0x2c5c084810713aa) (w 0x262423b85e51ee6 0x25f445189b30b5e 0x494414813d1306 0x4dc1968571005a)) (q (w 0x7bc10080f2827b 0xd446e68c07019e 0x22dc4ce893f0786 0xcb4092813d130e) (w 0x1a94704413d826e 0x275636e821d1367 0x11b43ef8b1d17a5 0x1f4c4208243048a))) (q (q (w 0x4344018807100a 0xc244188cd28487 0x365c6dd840d0ee6 0x24404685e90326) (w 0x90e1ea8b570486 0x210627784ed0f41 0x1c347881b0415 0xf544208b570486)) (q (w 0x81c09a4007838e 0x102430884828417 0x359c69c868f069a 0x184621584291352) (w 0x146c29e843d0269 0x494308800701ce 0x37341ea82ab04ca 0x2cac105849d1c5a)))) (q (q (q (w 0xb45ab89d51082 0x4dc1ea813d0ae2 0x2c9a003c5a50a9a 0x151c5ba8a050336) (w 0x2d6c07781358f52 0x15c47a78477065a 0x4d224ec3d51082 0x275424e8aa50416)) (q (w 0x2d6c09e8f4f1082 0x4dc1ea832d0ae2 0xb400385af08ee 0x311c0918646800f) (w 0x27544c6868f087a 0x260c1a980ef01ce 0x334a091c8a312fa 0x2346cb8c990ee6))) (q (q (w 0x1f4c403810d0122 0x367209ac7e10fb6 0x4d4586420b81ce 0x10f40f982070416) (w 0x260409189d5131a 0xb4092854d0b4a 0x228c4be8983065a 0xf7c4fe449d8ae2)) (q (w 0x12742d789891ee6 0x15c409b802d000e 0x27147904007827a 0x261c45b899d027b) (w 0xe741ad4007800e 0xa6c30683d6893b 0x2c4c6dd840905fa 0x1ddc19a83bf130a)))))))) (q (q (q (q (q (q (q (w 0x4941108a73125e 0xf544208b570a9a 0xa45fe43d78c7e 0x1ffc3fb80f105be) (w 0x33c0868803100e 0xb7c3fb46119082 0x1cb41ff879d100e 0x184642086110a76)) (q (w 0x1d143c0849d19d1 0x2c341eb8cd91366 0x1a3c30743d7805a 0x38a224ec95312be) (w 0x2c6c2ea82bb056a 0x1a3c21f843d0c86 0x24bc4a9895f093a 0x1ccc4208b57129e))) (q (q (w 0x2c442f485e1066e 0xdc4397879d05be 0xcac54b83d506da 0x12761ea812506e2) (w 0x4d428d80cf0a79 0x10f43ca81f1040a 0x253c497895312be 0x2bca307c84116ae)) (q (w 0xe7454b8363043e 0x127407b860f1037 0x15341ea8265024a 0xe74195835c893b) (w 0x341eb849c8c1f 0x15c42d283d7805a 0xdba24ec137000e 0x3dcc3d08b110cce)))) (q (q (q (w 0x285e1ea85e516ea 0x29ce1ce8a5d1edd 0x11dc50b8aa192b6 0x15c4016849d0b5e) (w 0x1f8a24ec137000e 0x3334669848b163a 0x71c16f8b1b087e 0x323468d8dbb0f3a)) (q (w 0xf544208b570eee 0x1e5421fc68f087a 0x4944ea895f087a 0x12742b8802d04ca) (w 0x153409b83d51082 0x16940038953129e 0xe7410c83629557 0x12740168aab15df))) (q (q (w 0x2bce577895a9557 0x2aac2d78477142e 0x4dc0038571005a 0x255c47e449d893a) (w 0x2534555ce9714ba 0xb424e8a7794ee 0x29747b8449d800e 0x2c5e4ac8b01873a)) (q (w 0x1e0168007093a 0x336403c87711a39 0x21045ab832d1052 0x90a03cc3d50b12) (w 0x1a3c1058795040e 0x251460b89351272 0x38b46e6807912fe 0x1e61ea85891082))))) (q (q (q (q (w 0x90e35383bd1071 0x1fa224ec0ef1ba5 0x1e4038824312fe 0x2d5c0168265024a) (w 0x153409b83d51082 0x103405d861880f3 0x1dc42e340bb8336 0x1e46aa8c250e86)) (q (w 0x1e609b83d5000e 0x59420681e50611 0x90e4208cd31062 0x66c23382df146d) (w 0x285c5028f730f42 0x21045ab85e50a8e 0x1ea42a3c3d50b12 0x162471680791e9e))) (q (q (w 0x1e609b83d5001a 0xc1417e8c7f0219 0x2c7a2e3c4071bb2 0xb6411747958d42) (w 0x318a117c40d0c32 0x2a1c2e347a98bd2 0x226c0928b0d0b8f 0x15341ea892f12aa)) (q (w 0x14e42238c088fd3 0x20a639a83370a76 0x18461b7861106e1 0x1ea430883390fd1) (w 0x24bc5b5889b024a 0x1fa62a683d50b12 0x268c3068a870811 0x2a344b0483187aa)))) (q (q (q (w 0x2c4475d85dd1073 0x253c44d83d50e5e 0x268e1028aac92ff 0x255444d83d50b8d) (w 0x5722e3c54d125e 0x2f220aec627048e 0x10e40ae89610d42 0x33c28d81050a7a)) (q (w 0x25fc1b783710b8e 0x1fa42ea883112be 0x226c016812507ae 0x24bc5b58955129e) (w 0x380a082c3d50b12 0x5761ea85e50a8e 0xf5405d87a90c21 0xf5c19c882887af))) (q (q (w 0x253c44d89d512be 0x2c2439b43d78b12 0x151e3b986291b76 0x171e04885e90485) (w 0x90e3d082df0485 0x90c2ee83771071 0x82429e843d12a6 0xffc0028001019e)) (q (w 0x202440e85c7021a 0xdc407b854719a6 0x253c44d83d506de 0xcd44ad858912aa) (w 0xf5c6aa89d512be 0x5744ad81050556 0x340928079129e 0x4dc003802d04ca)))))) (q (q (q (q (q (w 0x1e640d8a728003 0x1e42a68f4f02b9 0x1624307837101ee 0x4006802d07aa) (w 0x26bc4c44001826e 0x263c3ca898080f3 0x16240e382450246 0x1cda082c237065a)) (q (w 0x2a9432081238eee 0x4d4073851b0416 0x260c4ea898d093a 0x162419688a312fa) (w 0x1e449981051266 0x308c01681251312 0x92a03cc99501ee 0x263441283d9038e))) (q (q (w 0x263c2b0869b19a6 0x1dcc16f89810d02 0x1e844fe81ad0cce 0x17947b98ae30212) (w 0x494611899500f2 0x25f44c1802d04ca 0x311a03cc5891146 0x1e2082c5890d1e)) (q (w 0x409b800707be 0x6016800114ee 0x267445b8f2112b1 0x44c38b01138a) (w 0x33c5234001805a 0x3d3c7168dcd180e 0xf541968b5b06a2 0x15c42cf83bd000f)))) (q (q (q (w 0x11740008531024a 0x494573800680f3 0x1e422e80010a62 0x1e45734007877a) (w 0x80c60341358002 0x114c4a089e9026f 0x15f4500854b04b2 0xef403c845d0002)) (q (w 0x2a82003c135000e 0xb4003859f19ce 0x393416140798002 0x15143a185270f1e) (w 0xe746f0835c826b 0x11441264135826a 0x1c09a41ad873a 0x1e000802d00f2))) (q (q (w 0x2592000cf750001 0x3400089891b52 0xb7c6fe4001800e 0x1e63478b1a800f) (w 0x15b209ac39d1555 0x102416a80b702ce 0xd0c1af4209880e 0x38b41de82088487)) (q (w 0x22fc4e68125132a 0x44ba898b07aa 0x26dc1b14209801a 0x9661ce824d94ba) (w 0x4016820912ba 0x2dc16a89208003 0xb620384091846 0xb20b1c1ef02c5))))) (q (q (q (q (w 0x301c07780e70792 0x232c11983511bb2 0x25ec19689d91362 0x44c889f3001a) (w 0x41c013802c8413 0xb0e4ca8a05180e 0x15c42cf835113da 0xcb44ec89b11196)) (q (w 0x2bc4161835087af 0x232c1eb8ae713da 0x27cc19689d91362 0x344bd89910792) (w 0x410489e50466 0x8ce02c8e388413 0x8d461283bf1291 0x279400089910587))) (q (q (w 0xc044c243d78002 0xffe612894887b3 0x27941eb823507b2 0x4006897b1322) (w 0xf5e3638e36801b 0x2a44620878f1c9a 0x3448787fb010e 0x41048963125a)) (q (w 0x297474c8362801b 0x341ecc39d010f 0x6000820912c6 0x9c4ca80cf0059) (w 0x37645348e28801b 0x39b407388e4805b 0x192c32280291b1a 0x82634881fd18ca)))) (q (q (q (w 0x11462cb8c2f11c9 0xfc45b89d31115 0x14f626a8c5a88bb 0x10a44ce8b9d11b5) (w 0x17843cf442d885a 0x1fe471f45478eea 0x200c030808d0ac3 0x2e7422387d30fce)) (q (w 0x1cd41988333132e 0x185c7b98cf08b8f 0x20dc225848108f6 0x8c3e98be71006) (w 0x1cd41988333173a 0x20243fc87a08897 0x1dcc6fe8cd305b2 0xb6463f460f8baa))) (q (q (w 0x183c571879d021e 0x11746b58f208c1f 0x18460008451085a 0x1e5600088e11e41) (w 0xf5413785c70895 0x31bc5aa89d3081e 0x1e540cc8bcd145e 0xef4308813d0baa)) (q (w 0x4228845d085a 0x1cb43b984d8827b 0x23a468689de885b 0x1e7209ec001027a) (w 0x1f9c030444b845e 0x1b843c744518fa6 0x146428d814c88bb 0x171e71f812e8a37))))))) (q (q (q (q (q (q (w 0x2f3409580231a41 0x2b8c5ce85e90c1a 0x1cd419883331622 0x2eec1a98aa50e5e) (w 0x162c07688a312fa 0x261c00088d91316 0x1b744994353827a 0x260c10481f5131a)) (q (w 0x82635c88a312fa 0xb940b08b4f02bd 0x32c404482cd16fa 0x22943c787810efe) (w 0x3654320820a859b 0x3114374898e8c23 0x32fc775898d0fbe 0x228c4be898303fa))) (q (q (w 0x1f64407851a8c83 0x263414b81f30776 0x2a0c36b89d5058e 0x190448b83c11266) (w 0xac3ce879f0bd2 0x3c3c1a5872d0872 0x25f45d7853b0a7e 0x162c07681e71146)) (q (w 0x146e00088d91316 0x7d410482cd1265 0x261c47c85d503ce 0x1f5c1dd42099316) (w 0xa5c01081f30c22 0x27541638131131a 0x24cc541860d0dae 0x1ddc1e08d1b0f3e)))) (q (q (q (w 0x25f41a58209122e 0x3b468181e71146 0xd4c28d88d90b16 0x4f44c589870002) (w 0x44c388d91a2a 0x1b6c3c74297827a 0xb360768afe858f 0x4f4000898711b2)) (q (w 0xd4e3708cb08697 0x1f4a28dc2dd0cd5 0x32fc10487f31e1e 0x25f44c181eb03f6) (w 0x162c0768d031146 0x82646c89871316 0x65c09885610255 0x18443e988030fe6))) (q (q (w 0x27544c681f3040e 0xf044998209122e 0xf7c1f083e31a2a 0x228c4be89830eee) (w 0x261c46c858b01da 0xa5c000813d1316 0xea4469413d8696 0x413280d7044e)) (q (w 0x2061bb80808413 0x1dac1ba86f711b9 0xbd43a4835c852f 0x1e7a14bc297074a) (w 0x10f45e886470e56 0x143c0bc81c28697 0xcc062815f02c2 0x239c3b5846f052e))))) (q (q (q (q (w 0x2044768b750d3a 0x1a44467834b11be 0x238406b820911d6 0x23a4617888b11b6) (w 0x23541e782650002 0x26ca040c001027a 0x1e7a104c6cf0442 0x2ca41bb86b91d8e)) (q (w 0xdfc52b80be852f 0x239c46f876b08de 0xe3c46b815d19f2 0x236c470834314ba) (w 0x446888e9185e 0x83c10f88dc817f 0x239c33e88de8697 0x57467c82370e02))) (q (q (w 0x1d1446b836f0f1a 0xd8453c838f0656 0x23b405f834b06c6 0x233c10488eb052e) (w 0x235444588db11c2 0x446888e9185e 0x20609e8081079e 0x16c68b8a6b12a5)) (q (w 0x226c5b9812f1c5e 0x1a040cc858b129e 0x43c19a8d3e817f 0x1e74371871b017e) (w 0x1b5c408814d0eee 0x24bc3fb87f3100a 0xbe418082ff1d0a 0x255444d8ded0176)))) (q (q (q (w 0x186427c87a903c6 0x162c0cc86150bca 0x5e404d81c2817f 0x344c044815f03b2) (w 0x1b5c612877f1a56 0x99417c8301125e 0xa5c1e7840c852f 0x257404081990002)) (q (w 0x108a14bc13d11ea 0x1c6c49786e305fa 0x257c6a486a513aa 0x41475f84f909f6) (w 0x253c44d87a90c32 0xd2e17c895d12aa 0x33521bac9d5150d 0x18ac31480eb01ca))) (q (q (w 0x10f43478647174a 0x10341a5837512be 0x25544a7889b0812 0xf3c4ae81990b16) (w 0x1ddc1df844a8697 0x1ab4179437f8f52 0xddc15b86170f42 0xbce20481e31652)) (q (w 0x30943ce87411a99 0x2dd44ad8a870eee 0xdd44af82f312c2 0x253c44d8409081a) (w 0x254c354895d12aa 0x162c1a583cf1226 0x20414b89130332 0x326a14bc13d12ba)))))) (q (q (q (q (q (w 0x3d242b342f38b16 0x1b8c38d869708e6 0x17740cc858b0f3a 0x3aec727847c8697) (w 0x1b3c1a589a11282 0xbe451782f30b16 0x103418382ff0602 0x25121a5c5e50332)) (q (w 0x3ac649437598e6 0x4c40978275021e 0x1c6c340858b1b2a 0x1ab435783750dae) (w 0x179418082f9199a 0xbfc3ef880509f2 0x16c0cc82f3060e 0xdd63bb879d0dc6))) (q (q (w 0x26a437586c11651 0x1e741ba84238966 0x22043f888750602 0xbcc18382ff012a) (w 0xd2c27d87770332 0x11dc02d84fb0b6e 0x1ddc0cc840d09f2 0x38bc3988b988697)) (q (w 0x162c345853f0a72 0xdd427e879c86eb 0x11a425684af099e 0x214c3bb834b0a02) (w 0x1fc43f985e5107e 0x1ea430a86190fbe 0x162c0f1863105e6 0x664206830705fe)))) (q (q (q (w 0x309449a8cd28697 0x122a1bac7710ee6 0x162c34a85950a6e 0xd2c392860b00b6) (w 0x11f60008081052e 0x14044298d1b0fe1 0x3cf2259c6310c2e 0x16dc49c89bb1c9e)) (q (w 0x1b4451a8ca08a77 0x1ce43c0853b0d46 0x336467e87410e86 0x43c717812a8a77) (w 0x53465683350676 0x330475d86af1b2a 0x20143f985e503c6 0x17a43fb88110fbe))) (q (q (w 0x1e740cc858b0c62 0x22043f888750846 0x162c31885e9012a 0x664179879d0332) (w 0x17943f183750a76 0x11f425985dd0bd2 0xbfc183834b0baa 0xa5c000840d0602)) (q (w 0x6642c5863105e6 0xc04647414d8102 0x1fc43b98d708697 0x140442a885310b6) (w 0x108e3498c4686eb 0xdfe449891f06fd 0x212466c8a7b1251 0x1e7c16c87710ee6))))) (q (q (q (q (w 0x11f62ea89190f42 0x284407b8b1d025d 0x1e743a182d90ad2 0x24443bb8c251aaa) (w 0xefc2068893123e 0x17742f485e5124a 0x11dc2db837f08fa 0x78c20684090002)) (q (w 0x2040cc858b029a 0x1b3c351871a86ff 0x1e7432486e31252 0x134c29c872d0e62) (w 0x2ec27c8375099e 0x224c48f87a90c32 0x103417c81e31232 0x33cc50844b3923a))) (q (q (w 0x14fe1df84d38eee 0x24aa2b0c893123e 0x3dc3a1837715f2 0x14ec0978c251252) (w 0x15845b58b1d1222 0x17742f485e5124a 0xdfc48e84b308fa 0x2464204840d03c6)) (q (w 0x40a6891f1126 0x2040cc858b052e 0x102429f840c829b 0x3afc3d4884104ca) (w 0x664179814d0b16 0x91408743778102 0x20143ec812f03aa 0x1f7c27e8a4d055e)))) (q (q (q (w 0x1cc43ce82d9045e 0x14e407587350e5a 0xdd425784cf053e 0x78c4208f0f1ace) (w 0x18542f286190f52 0x2ec0cc840d145e 0x66417982650b16 0x2ee040814d06ee)) (q (w 0x1a3c232856713d1 0x14dc07b848b090a 0x284458e8131025e 0x17742f4860b05b2) (w 0x1ddc3cf8ae30f3a 0x103442082f30b16 0x11dc2db83bf0332 0x2ec10482650002))) (q (q (w 0x6642048297029a 0x3634324410f8102 0x30943c789450d72 0x3284283871a845f) (w 0x32ec10c82891272 0x1e043bf836106ba 0x24d4117429f8e8a 0x39429b829f184a)) (q (w 0x284458e813101d6 0x1e742f486e305b2 0x9942c587770f3e 0x8242e985d505e6) (w 0x66420682f91082 0x664204810f077e 0xa5c0a680bb0102 0xcfc1c78a0e8177))))))))) (q (q (q (q (q (q (q (q (w 0x2ee1e780ba821f 0x134a0a6cdc31ab5 0x1cbc64c422f9082 0x5364208d5b029a) (w 0x1c6a14fceb71f1d 0x12342db8499092a 0x309a157c76f0dee 0x279c28b85ed133e)) (q (w 0x6c78880cd055e 0x2ef41d582251912 0xcfc61783611596 0x1b5c3bb810f124e) (w 0xbe418382ff1286 0x1e7c4a1810f124e 0xabe3bb879d0dc6 0xabc206818d0125))) (q (q (w 0x43c49380810002 0xf3c05d82971286 0x126424d828e8127 0x1d2c4c9856f0b6e) (w 0x103417c83610e7e 0x49c22243758bba 0xe9410c8375032a 0x8dc16f89e7009a)) (q (w 0x1e743cf8b9301ee 0xcd41ee8b0d191a 0x24c4ba83d50eee 0x30bc45f82971286) (w 0x24e05d80810002 0x1552138c2711789 0xefc20443779e8a 0x11f64ba83d506ff)))) (q (q (q (w 0xcdc3ce82df184d 0x49c1b8836d0e5e 0x1e82093c0eb01ca 0x10b41b7880b000e) (w 0x1362003c72f0e5a 0xb7c373836f0e6a 0x1c3ce879f088a 0x11f40ca818f024e)) (q (w 0x24c1bb897507aa 0x22fc4d289cd052e 0x2ec0408001185e 0x20611e804e800f) (w 0x9e2049c7a90895 0x24a05dc05b0d2a 0x20ca049c79f09da 0xbfc0a6412781d6))) (q (q (w 0x1d2451a414d860e 0x14c40034297977a 0x35a1bbc79307fa 0x41bb81e704ca) (w 0x237a216c3fd0f26 0x10fc389828f00d2 0x57411b88eb0e1e 0xdbc66c878d11ba)) (q (w 0xd0c1a088d714f2 0xd841c7832b0e8a 0x30bc21688d106c6 0x1e4c1fe800111b6) (w 0x1a61e7837703ce 0x1ddc3cf85e9045d 0x162c2068131163a 0x1ddc049415d8332))))) (q (q (q (q (w 0x28bc159840c8127 0x5760ae822f8332 0x1cdc49a8d8d1289 0x14cc612877719b2) (w 0x8bc0f180930baa 0x57407280eb1082 0x79c1b0832b0e8a 0x10b40cc82f30b16)) (q (w 0x1a61bb83cf00d2 0x39405f8d1b0c1d 0x9bc1838131025e 0x49c1e7840d029a) (w 0x25544a7889b06ee 0x1a446a858b0332 0x1e4c0008531027a 0x73409140bf87fa))) (q (q (w 0x24c49e85330396 0x8bc0ae80e501d6 0x2fc1e7858b0332 0x1a446a889b129e) (w 0x14c409e800106ee 0x2bd2034c79307fa 0x34443ce4093842e 0x13d420640bf991a)) (q (w 0x250c02683a5055e 0x994298813d12ba 0x403488e9079e 0xf3c5bf83fd0f26) (w 0x49e0ca87f28247 0xdd401381950889 0x71c16f89e7127a 0x2e4c07b80fb046e)))) (q (q (q (w 0x32341ee879d0f3e 0x25d43bb8335161a 0x30bc1e78007021e 0x269445f89430432) (w 0x4f44ae800111d2 0x249c3c983fd0a62 0x26120a6c0690246 0x25d41df83351a0e)) (q (w 0x5341e780071e8a 0xff4298813d12ba 0x1a409189270f26 0x8941098872800f) (w 0x87c43840699222 0x1a60348219041e 0x221a091c2211691 0x1c7a0a6c8f1043e))) (q (q (w 0x3adc59d80a905ee 0x2b1a0aec9cb0706 0x5720e5c6cf16de 0xfe404d80750a16) (w 0x1a7c7b58b3b1d56 0x3adc1c189cb0f8e 0x5763b6833f04ae 0x73628b85751c79)) (q (w 0x14e20f1c6a914e9 0x23c0cf42138886 0x72e3e381ca811f 0x78c0a2811908e9) (w 0x2a2117c5ad00e2 0x9be3548b3b1d0e 0x46e08d814f01c1 0x2cec13782530519)))))) (q (q (q (q (q (w 0x16c13b42af8d52 0xbce0e7824a84ef 0x15b2183c18f1ab1 0x1b843c8437582d6) (w 0x1dfc3c0838886ef 0x5c0078e1a885b 0x1dfc3c08377087f 0x3282225ceed1272)) (q (w 0x63c093447d8db6 0x121635b863c824f 0x2c2246c76f16c1 0x1cb4138403d807a) (w 0xdc2058c7730eea 0x47c05442719b86 0xccc1a8411f808e 0xa2a24cc0e7092b))) (q (q (w 0xcfc6b4449b80d6 0x12ce2718c3e895f 0x18e226cc63f1a81 0xc44ca45338eca) (w 0x14fe3e68c4c8a77 0x3b5a2aac73f0e4d 0xe444554561873a 0x16563af8b908aeb)) (q (w 0x332a305c5ab1be5 0x1d7c0e6460f8086 0x18461c88a5c839b 0x31aa08dc3470235) (w 0xe5c6bd46398ece 0x190671d8a4e8c7b 0xa8a324c01315ad 0x247a642a38d0e)))) (q (q (q (w 0x104e20b84128cfb 0x288220bc69b1f11 0x1d9c26f46878012 0x1a6e3b68b3089bf) (w 0x3632357c187168d 0x1f1c661442f885e 0x112e3e3844a8d6f 0xa7a2bdc75f0af5)) (q (w 0x13bc27e429f9d5e 0xda6349836889fb 0x31a20b1c3c302c5 0x1f245ef46dd8efa) (w 0x18f63b4863c8dcf 0x105a151c7610545 0x1db434344178eda 0x1bde3478c708d0f))) (q (q (w 0x32389c587188d 0x8040b1400d869a 0x101c05b837482c7 0x168c60a43758812) (w 0x5b458883708e4b 0x1cbc1b8416f82de 0x23d2393c1671a4a 0x3a5c44347618622)) (q (w 0xd0c03483628f2b 0x3e23f3ca97073a 0x2e4a3f4c00f0032 0x2bf23fbc75d1b92) (w 0x1db475147f9871e 0x10433647fb871e 0x1b5477840438086 0x8ce0298232900b))))) (q (q (q (q (w 0x10c2407cf610a85 0x1f1c5a24811806e 0x20763548e529037 0x2e4a414c4b302c1) (w 0x56458648319c6a 0xc409e41598eee 0x2fe3ae80be827b 0x140a418c1031061)) (q (w 0x1522281c7f110a6 0xcfc5de48338966 0x15bc52b85d09073 0x21563bf8d4a90a7) (w 0x203a43ac3351725 0x203e3a1877f0f02 0xe922bfc5e50afd 0x1b0c28048818432))) (q (q (w 0xe4418e45018c2e 0x1c47246c3867e 0x1d443c983fd0002 0x7f472a8bec9127) (w 0x244e3e38ada9157 0x2466008800911b9 0x20b6184882d033d 0x335a0aec38f02b9)) (q (w 0x237a490c685056a 0x57447689211842 0xea437182f911a2 0x1ddc1df879d080e) (w 0x1e4c1fe86b711a6 0x34920aec7c70ea2 0x3e34204834f0e5e 0x234c1e188df8406)))) (q (q (q (w 0x1f1c0ae88d51986 0x182444588e111d6 0x5763a883cf1126 0x20ac0cf80910611) (w 0x81c1018be71026 0x102472880b703e6 0x63456c419f880e 0x3492103c7c70812)) (q (w 0x1d442048f8d0eee 0x24bc543889b1082 0x1f1c30484c31986 0x7f473386f68613) (w 0x1a443e388aa9027 0x112c48983109057 0xff441788131056 0x24d40cf48138f8e))) (q (q (w 0x330c7288203112e 0x39aa0cfc7c70c12 0x163434786f7069a 0x82c0cf8e67087a) (w 0x1f1c347858d087a 0xe5c0e9822e833f 0x34941ba8b63115a 0x3bc39783311622)) (q (w 0x80c17e8357069e 0x2dc24c88410c12 0x74e3a884070812 0x74e0e982070895) (w 0x244c478881d11e5 0x74c1e1844b0a16 0x224c1848813033e 0x25120e9c15d079e))))))) (q (q (q (q (q (q (w 0x130c4af8cc3105e 0x1c944f442078f8e 0x10240b581671a8e 0x330c4a283c31f1a) (w 0x130c485895f0362 0x1f1c1038929072e 0x5740e988c313a2 0x5761e788930c12)) (q (w 0x74e44987c7109d 0x1d440c0842b1991 0x205c047840c8303 0x17b43ee8d911092) (w 0x3c92047c8410bd6 0x1344321848b04d2 0x23c60d8c5d09b6 0x16344208b570302))) (q (q (w 0x10f43ce8b1b0f3e 0x14e2047c7510d22 0x3d42103c64309b6 0x8be3e3844b0b5a) (w 0x1f1c66183a91261 0x8f4393803c84d3 0xc04139840d04f2 0x2104348875103f2)) (q (w 0x2c3468087e2807b 0x220c41f846d162a 0x23c58d86eb10fa 0x2d5c0c0858d087a) (w 0x1d443488b7b1082 0x74c134803d045e 0x1e7c2ee88930c12 0x1adc49a408f8ea2)))) (q (q (q (w 0x6043bb808e8303 0x224c3048269007a 0x1c8a047c7511452 0x23dc489896b033e) (w 0x23c0e98893122a 0x20b20c0c3cf02ba 0x2dc3ce8d2505b2 0x10243938f8c833f)) (q (w 0x8be5ab88410ea2 0x6041e788930c12 0x1f1c661891084d3 0x1cbc5f2856c8613) (w 0x102405b819f0e4e 0x1d445ab8841080e 0x23c449860904d2 0x6060c083cf02ba))) (q (q (w 0x67e3e38cc3125d 0xefc18487e7077a 0x224c0e9808f0302 0x8ba047c15d079e) (w 0x1f1c6618945077e 0x25dc1e788930c12 0x2152047c08f02ba 0x18245878b0b06ee)) (q (w 0x606261897082bb 0x1824417803d12b2 0x278447283cf1126 0x574449403d811e) (w 0xf6047803d127e 0x224c304875111bd 0x278445b89c5079e 0xf44918b0112b2))))) (q (q (q (q (w 0x330a0aec08f11ca 0x18240ae893f161e 0x2564766808f1126 0x239401e89231602) (w 0xd5a01ec3fd011e 0x2f7a0aec0ef0402 0x1b3c5dc42018d46 0x9a601e8893045f)) (q (w 0x21e2184cdf10ca5 0xdde0048085044a 0x32ea225c20f06c1 0x1e447848781077e) (w 0x1d4400387c70f1a 0xf3c27a840889a3 0x13d62688531024a 0x1d4405884450f3d))) (q (q (w 0x1adc44b84d28163 0x34e405844459082 0xa6c58944d39082 0x17b6717856d8676) (w 0x12b425885d91acd 0x49c42c84d30bda 0x182422282fd1082 0x99420480b7031e)) (q (w 0x13d41e78407000e 0x49e26887510b22 0x49c5ab8f45113d 0x29a093c4f5079e) (w 0x2dc16c80b10ada 0x1e7444d894f033e 0x34dc42084070812 0x49c1e787771a1a)))) (q (q (q (w 0x1d442c880070c12 0x10bc32340a789a2 0x2de1c788f68163 0x1ea093c5dd126d) (w 0x9616082bd004a 0x18c203dc7551c09 0x1bcc3dc418f8332 0x13ac70289c8833f)) (q (w 0x9b60b4826c857b 0x32f215ec4ed0579 0x1fa20f4c1e90476 0x1174217c4cb002e) (w 0x17743dd87b2888b 0x1ef469d445d9a8e 0xd84440835c895b 0x5e406381c28963))) (q (q (w 0x2240b082cb02be 0x1eec66142cb8dc2 0x134e36a838889a3 0x252227ac3c912f5) (w 0x258a2ecc6d716ca 0x8d43c745ed9a2a 0x1762392c0a70e47 0x3d144968d13031a)) (q (w 0x14c4092872509ea 0x29c2f68d61014e 0x358405382c31ac2 0x1bc4570842e89eb) (w 0x13d451745d98f5e 0x35142d9861e89eb 0x17b608788f28b67 0x3182378cf1d12f1)))))) (q (q (q (q (q (w 0x1bc25347258f82 0x19ac35981d480df 0x1d8c41841d59702 0x1fa636382be8e4f) (w 0x14ae29585ff10a5 0x34ea171c29905c5 0x13d605384f515ba 0x18e031821b0071)) (q (w 0x1912409c7bb1525 0x2c240bc2b3056e 0x20762ea85d30a6e 0x204a2f6c5ed11e1) (w 0xb0c27a4813846a 0x36fa053c0a71ac2 0x80c76842c38b36 0x20ae0e387ce89eb))) (q (q (w 0xa32416c73d0a91 0x95c6d6482f8422 0x15242d3845e90a7 0x21e63548b0490ab) (w 0x55a440c59b1909 0x55e52b812102f6 0x10ba40cc3471031 0x3ddc31c442f8a4e)) (q (w 0x18740bd84730a22 0x3d0416188810e4a 0x17e42928a890ece 0xf245c942c38b36) (w 0x65462a4639866a 0x13bc77f86ec9103 0x5a60b48e929107 0x22ae19f838d0705)))) (q (q (q (w 0x1d5423386890cd9 0x6e40db800091bf 0x75c0ed8382927b 0x2556352829483b7) (w 0x37da4b8c5a90291 0x165c476497f8f06 0x222434188849327 0xcfc1c78ed6932b)) (q (w 0x26be3458122932f 0x5524d9c03706c1 0x376a4dbc16102f2 0xd841638cfd085e) (w 0xaa604d82a8885f 0x251a4e5c5a70a89 0x3d8a4e9c945155a 0x7e448b49d584aa))) (q (q (w 0x2ada4fec98d1266 0x20743894a01808e 0x1a3c5d280e701de 0x5522c3c43d0b0e) (w 0x34c39b47138f02 0x4bc00f80f501aa 0x1a7c59b4a0f8256 0x93c3244a178ed2)) (q (w 0x155c084860e8c93 0x41c4b74a218ab2 0x15dc28b8d470aae 0x41c235855a9453) (w 0x1f5450a8a37907e 0x15dc28b8a290bd6 0x291e2cd8dfe9453 0x3c6a52bc7651cb5))))) (q (q (q (q (w 0xb6c3ce4a699a52 0x2b4a16dc3e10766 0x29ae3b4838317d6 0x214471817902c1) (w 0xe3c576437786ee 0x1f2455348e3867e 0x29d62f2855c94e7 0x157209ec13d1321)) (q (w 0x40c3938df918b2 0xdcc170804e8e4f 0x29de1208cdd0546 0x9da53dc7970e6d) (w 0x39440e42778d1a 0x1a4c7888423198a 0x154718883c8847 0x8f40ba860f08d6))) (q (q (w 0xdcc5c982390482 0x40c28b855b126e 0xd4e36683528d1b 0x562349c7771af1) (w 0xd3470f415987be 0x3c22f434d804e 0x1e043bf8549134e 0x1b7457b4a898e86)) (q (w 0x10d42a14a8d8b4e 0x6400780170862 0x289c4c64a938996 0x3c2a54bc917131e) (w 0x1e0c37d4aa18786 0x11542268f5e8df7 0x33c0e38ca69557 0x2c346468b130f3a)))) (q (q (q (w 0x2ade16d802707be 0x1acc0e480d11949 0x9c58983b50f3a 0x5c408640d185b6) (w 0x1222086c37306de 0x1fcc27d87d300a6 0x15aa029cf1914ca 0x6120b8c52d0226)) (q (w 0x1a9c22741858b96 0x167c1cb8bb2889f 0x18cc5cf4ad780e2 0x1c4350829095b3) (w 0x1256071849495b7 0x14a4bfc76512fd 0x3c941b982e1020e 0x179c399862f0c5a))) (q (q (w 0x15ec46f8be90cde 0x1a543aa824108ce 0x15ee09d816080a7 0x2c1a337c44d1d01) (w 0x3ac5d24ae18d46 0x1a24233872681d7 0xd0422547278ea6 0x155c07e896e8897)) (q (w 0x2d3400740fd8ab2 0x264a4b7ccfd08b6 0x264e5c689f10002 0xa8611c88270541) (w 0x61430d856f0b69 0x11cc0af815702c2 0x266c4448455006a 0x1d2c1a185450f1a)))))))) (q (q (q (q (q (q (w 0xd84225873f0e8a 0x49405383a513c6 0x35840004827931e 0x2bc63ab81b115db) (w 0x5840428b7f128d 0xd0444483c915e2 0xe741b0892b0686 0xd944c7882711da)) (q (w 0x157c1b0482786c6 0xf246ec800c8abf 0x18f2444c3bd0062 0xe5c08883471d6a) (w 0x93c24d863c95e3 0xe1224dc397068a 0xcfc00a811119c2 0x35844fc4af58722))) (q (q (w 0x157c1d4894695ef 0x24ac4c78af7067e 0x13346604afd9e8a 0x103469682d91636) (w 0xf3c3ce879f1eb6 0x30943b887810efe 0x27d451184390d22 0x231c1b08d190a92)) (q (w 0x23b40cc833f135a 0x3d1449587930002 0x1c4f18afd0a52 0x263c3048af70ea2) (w 0x251c1d4892a85b3 0x27e419f855f1e8a 0x1844476455f931e 0x186c0b046118abe)))) (q (q (q (w 0x117c25984e10f22 0x15142d3890d0a92 0x278c29480a713c6 0x157c0058611014e) (w 0x2bf64c782d913e2 0xc044e08bb70175 0x2ef42a289470b4e 0x14a416c89f1067e)) (q (w 0x157c57e88e31256 0x263c30880a713c6 0xfac54d42d99ac2 0xb622afc425083e) (w 0x6d448642d9875a 0x27060da8ab48c23 0x1e043bf86d51eb5 0x2ad63e4878d0f22))) (q (q (w 0x2bf63c0877f1eb5 0x4e257fc6cf0f21 0x2c32580c50b0b4e 0x1ddc5334b058206) (w 0x152432088b094cf 0x27ac57385250b3a 0xd2468c89f51b52 0xb644bc882703ce)) (q (w 0x19064868af7156a 0x19044f1800715ed 0x182416c89790eae 0x29b2003cab5131e) (w 0x2edc32546418686 0x10e40d6892b0d22 0x294c2a2854b0e96 0x2e4c47641ad8b52))))) (q (q (q (q (w 0xcd473f89eb035a 0x263c16c89790792 0x39fc4f541ad956a 0x25e41e483351726) (w 0x209e55a898f05b2 0x206e2d4880f1035 0x27d440d882711d9 0x8bc4f841ad835a)) (q (w 0x12b44fc422f800e 0x278c053822f011e 0x263c00389f1035a 0x1ae45dc4007956a) (w 0x136c30c408f800e 0xb7c356884909fa 0x17a40cc836f0f3a 0x1ddc6dd88ed0bc2))) (q (q (w 0x13cc4fc80011326 0xf2419a89ad118e 0x1ae416c89790eae 0x23c55a898f13e2) (w 0x1f1c4f84007800e 0x6b636f89f4811f 0x8be4a3820313e9 0x1df43dd8cc3168a)) (q (w 0x27e4595800712c2 0x2aea16cc00712c2 0x1c4b088c7135a 0x389c40642d985b2) (w 0x206e3678ef4901b 0x209e4fa82d9131e 0x3a6a417c24f105d 0x23245fc48b180ca)))) (q (q (q (w 0x1f2416c898f121a 0x263a4c9c2d9131e 0x251a4fac2d90f92 0xb644c78a411dbe) (w 0xcb40038961104e 0x264c4bc800712c2 0xf0466189469327 0x2ad6003896113f3)) (q (w 0xd3a4c9c9f51326 0x258419781fd13f2 0x264c4958827000e 0xb6616c898f0f92) (w 0xd5a3dbc5a50f6d 0x1e8e07787a30056 0x3c4c0d08f6105d9 0x16ac560482799fa))) (q (q (w 0x27d610e8e949327 0x1e32222cd2f0889 0x3424fccb8715fa 0x15f424b4abb8eee) (w 0x2ade3bb8ab6892f 0x2432560c7bf0f65 0xb644f883231382 0x278c47680a7131e)) (q (w 0x1c19789609383 0x2bde003896106a2 0x40c1b983db0495 0x2fe44bc43db9726) (w 0x207c73f89eb07b6 0xcbc1a781ef0fa6 0x2bdc07480e3121a 0x26b446488c7128e)))))) (q (q (q (q (w 0x23b416c89f10062 0x2704132800712c2 0x6d421243db8f92 0x1f241ed8317121a) (w 0x2e4a18bc2d913e2 0x2ad418b43db878e 0x72c11743178f92 0x27c459581e70d6e)) (q (w 0x72e003896105b2 0x2582117c317131e 0x251a18bc00716ce 0x27c418b88c78d6e) (w 0x8bc18bc92b05b2 0x1a447338c64845f 0x258455a8d14935b 0x29c4c787cb000e))) (q (q (w 0x270616c89f111da 0xb644f888c9063d 0xc7e16c89f10c22 0xe8c1618b9313d5) (w 0xf1c1f6832f12f2 0x1c4b088ed063e 0x1f344e089e3045e 0x1bfa18fc2d913e2)) (q (w 0xfa437842f785ee 0xf1c476800712c2 0x2d9c36989468747 0x25e41c9892b0d56) (w 0x144429f871f1e3a 0x181c26482f70152 0x1c4b088c90316 0xc7c16c89f10f9a)))) (w 0x8bc20883c711da 0x17bc9eb0746 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1144037463540572278),(3,15436521574),(6,160626238498441842470970558828871288004614),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(18,663568504858268763906441035792),(22,144295842289536806560234485352461299458054),(24,974901),(30,1026937271796375576),(33,531481937547378695),(38,1008907483748868192),(39,1582191373794627758048966672064521),(41,17115778057366090004492059910343041030),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(49,7231902892548143808645),(52,815242252061605928),(54,1008906932113375284),(55,70125372288515545213771921),(57,756688309946753156),(58,900803498022609028),(59,7969961814929763090585),(60,499958389288804420),(61,423386749323616326),(63,774704906338050089),(64,1582191373794627735529869023584265),(67,1144015472569950334),(71,141302680043616),(73,1062977070777671843),(74,14942214005766452543494),(78,7563944286425543966854),(82,74355727132375418844422291),(83,5704785945),(84,95668115996806),(88,17282012691426659095524608977703845892),(91,833265448208531510),(93,328789163828871193),(95,609136625549358389139276808247),(98,8560226109437932511365),(104,172883715516260219463102902374840324497414),(107,864790645533081752),(110,14631002263),(117,257522056795314166892698214405),(121,207993875130454222513822023684),(124,75566940325728392431321220),(126,1315882817539224526187935760129796420176756740),(128,1764762774112797123438590556241924),(130,3726679202636424093732),(133,10256632915856673923090),(134,688330328327437770552456183826),(135,100617462063273),(141,945856537733341331),(143,968374536876777616),(144,819742003801809042),(145,1031423831544315944),(147,1004350551364132889),(148,1067472972682985556),(153,864790095776448557),(154,864790645600100416),(155,454896551404675117),(156,8449581680390435315910),(158,9371954912322101182517),(166,6678464537692285845544),(171,6715321991544792301708),(172,534855084482621869633850753079),(174,382838957232463877),(177,132042519677083008819631920249563324235782),(178,123616244075262640916799494),(180,396351403905458184),(183,4686004453566807531547),(184,9076770979995400216723),(192,954862637073203254),(194,14966546578),(199,436897547668693017),(206,572010484829167638),(207,9408965512754148131006),(208,16779092141),(209,35666780062882019517390879),(214,1035953265466318893),(219,869290396399902854),(229,126455179427905),(230,463922444504834121),(233,954846692409614360),(234,88307857872962442733620308713897352272783850657071108),(236,8707917141872414662796),(237,9076653869361651818659),(239,15704875175),(241,8302007721203017785480),(242,436900846807425041),(244,56627869065251),(251,3837138964855463813125),(255,3837377684775725506565),(256,17181745353),(259,257522057164262568514707628100),(260,15369412777),(261,396363501016621075),(265,3726656682439264059469),(279,126456186470502),(281,1582208708279871308746537518120969),(282,16845357141),(289,101167217803411),(292,10846928735012546469922),(293,10847144907794660253730),(294,1008907483748835424),(300,1008905833675956320),(303,819750800968704162),(304,1035923583082487970),(305,64875347238950),(307,1067476271620522080),(308,116556755902488),(309,4686004479955556556838),(310,396351403905458196),(311,60755311621173496046141574),(312,973056536625236998775969464324),(315,3800358068347996520473),(321,4353679326865300561939),(322,3557138468),(331,127558718234797),(335,609122116668419432823647404168),(336,2251609940123301666887350513639463),(337,495452590638030889),(338,14462634679850527547410),(340,128654337392785),(343,60755311661705892692476038),(350,963835197349601359),(351,130307833151588),(353,9445881507353758179497),(354,137453584777280),(355,16779092173),(357,67707409928275702320439448),(358,46732801245209),(364,15435874401),(365,4686022498751978291247),(369,4058562945784431878182),(373,1148524020201087110),(374,16846069956),(376,55529699713065),(377,10847144907794861588519),(378,609136625549358428175966994597),(379,569519823581825731618940321894),(387,119686534126683053747281926),(388,71335183677961896250147016),(389,12064458881523320717328),(391,97318390186118),(392,105563585749045),(394,106114751643782),(395,15436415078),(398,7932955736791659724953),(400,2089189),(404,125909249466537),(421,3726571101399275610120),(422,106179065685379636817495466535520273825798),(425,1067472971340554304),(436,2048763556028991764277431701413894),(438,34088551759894),(442,1947346554134476421422183438548998),(443,1062949029472870533),(444,269896318663066720822047588356),(446,2210990642487842662560749511032836),(447,35738289020960),(448,855785096552431766),(452,128657491853468),(468,69823350808617),(469,8264956587270854148140),(470,12953510069),(471,138002400739352),(476,15839461589),(482,10883876259756947587076),(486,414379549934395411),(491,1144044612111401086),(492,1144013822497071230),(493,860235361274970137),(494,64874877280281),(503,1108014716453273778),(504,1148524020670529670),(511,139654754975788),(514,725115278295793712),(521,636366167076757216118107848838),(522,77682560577619534917410966),(523,69823915515782244624154758),(524,1125957088226066500),(529,16783471058419256573356287085515055110),(531,89070240825411),(534,16845996188),(535,9224480048271486001330),(536,887298196832829572),(537,109412279795844),(538,950348591616016516),(539,1022406185653944452),(543,1053962173263970376),(546,1126035161404031149),(548,11953868503918762827780),(549,12148088995),(551,8707894637617837539461),(552,1460496911638618596537382763282436),(558,77078245480459432440274966),(559,1026932878649892996),(560,1026937276696404100),(561,1026937276964839556),(564,179226167279687),(565,179227241021511),(566,179227241136199),(568,14362935495),(569,15436677319),(570,15436792007),(574,8744810659159844683820),(578,1067479570826682530),(582,7932928714643804045465),(583,117112082866375),(584,828762399142387766),(585,7969961814379738636420),(586,32988905807891),(587,4686004472810408919062),(588,46733271146515),(589,77075773301490041740353689),(590,454910295165779973),(598,140202833068117),(599,99517815881782),(600,7084369478954398359704),(601,125357748953229),(603,14942340130748496445506),(604,3837386664484639416328),(605,923326993851793540),(608,3726571092053426774041),(609,12282405017),(610,986377388634980484),(611,1058434982672908420),(613,128657491853447),(616,2089133),(617,130307833151644),(620,15906676780),(623,77077544409622788701364358),(627,17114808556),(632,3732416491514034475475223639154761),(633,2089196),(634,3984960646213118894125),(635,7969952807180618244249),(638,18445188629502782599727253331441336326),(640,101553347939365898644881424),(641,237708971168674583382570696710),(649,1008921229187940496),(653,35667370430758769427734575),(654,262469585527588075253608267780),(657,14942268070955837972498),(661,631424986976054345316255056024),(665,1148547113099509926),(666,2097252),(669,34088551882774),(670,468429892825489444),(672,8560320693827207323812),(675,572022030372397118),(681,292185285143130405016711774231),(682,8523427187535832834217),(687,77378373727311667160940678),(688,815249400431583365),(689,53330676514847),(691,999917878962077846),(694,571991241563414563),(698,7969817698090406273160),(700,7896071203610115440665),(701,977382834502312076),(703,4685909891718998056985),(706,123159664853081),(707,250093207523070283724399869958),(711,9408825884121054503059),(714,463926292795432998),(729,77379554490086215728234648),(738,235228555994759613458237407236),(739,29319919509874975954878481),(748,5192928283521803709901259981340832),(758,824258248080457768),(759,584378428746742609997659922589),(760,14462814860124271362078),(761,12913288357382577635358),(769,1008928926708973726),(770,1144037465621479582),(773,959382182840967301),(775,3763460089245669244944),(776,1035951622306668646),(792,53332220174368),(796,47833118335001),(798,9408663734191557648528),(800,959366236768223379),(804,55617339989819574940057736),(808,8707894650265174311064),(810,1416241617112200621566693666721034888383152134),(811,74355727132375419582750886),(818,3837251552646923583513),(823,117111747322009),(828,1071984270166769830),(830,55617007930405251917725829),(834,486445391383535689),(835,70126220757662196756037765),(838,160627900459416695916788569122126245863430),(841,69826908110903),(845,75566387153117803982545065),(855,60453338465722317271195801),(859,1843373),(863,67706524398987372758450272),(865,968378385771700377),(869,8560262138234951311496),(872,125909249663177),(876,923333042709495965),(878,16846094462),(879,6778429485),(883,15571132609),(885,1648378493627318318),(886,1648386740300103726),(888,69519949702099002731175961),(891,486444290798067748),(892,7969822195092963901573),(893,9445881518899972260015),(894,1053962173263577112),(901,57430765657765662059315344),(905,137999313756306),(907,77380476899356842233954519),(913,15838724181),(914,140202833797321),(915,633902372935540777143270563865),(916,828750302635278345),(941,4685909892270431715390),(944,105565197140029),(970,6789217063576871780484),(976,69826371108926),(977,396363500479750149),(980,4685909894469522038815),(981,207993875831552096154192756740),(982,783714856385847430),(986,1153061708313116862),(987,64987179224166896868991112),(999,2028404381750012634529708617285636),(1000,56629211357225),(1001,14499438098204019703812),(1002,14610298737421724516418),(1003,222849155601905810708910620676),(1004,14647012050793696116740),(1005,14794586003383372529668),(1006,14794766178158820032578),(1007,14610172612439680614406),(1008,15089733908562725355524),(1009,15089787958356128956422),(1011,815244451554623528),(1012,15906586724),(1013,193141617416327572405648146436),(1014,3219725),(1015,138002401067072),(1016,14351918195407746891782),(1017,14462598659850004201478),(1018,15052948535398095282194),(1019,4685968438514153873433),(1020,64986773391292577327947926),(1021,8523220020303370723478),(1023,3219733),(1026,130306759114806),(1028,3350807),(1029,396363501956341780),(1030,132042519677083010935510340977797804212230),(1031,138004078985429),(1032,887299847174111366),(1033,140199343407189),(1034,292768064666443817),(1035,3837377684774114959405),(1036,9076766462650938220691),(1037,1876161),(1038,141574248110181199457729880137267545161732),(1040,3252519),(1042,3350823),(1043,15369674925),(1044,1026930679425007773),(1045,2028404381750012643538557139468292),(1046,16577634500),(1047,70126146975197199670255779),(1048,35666558697440188184322073),(1049,1026937827123331213),(1050,89070240825351),(1052,125906363785389),(1053,3252549),(1055,3252551),(1056,8523472958),(1057,2679079),(1059,2097357),(1060,33551602663466231138893870),(1061,17047142519),(1062,262472305979671137239970709570),(1063,17181114392),(1064,15053020595190753755202),(1065,1148544911861538985),(1066,68917073730265263478767748),(1068,3219805),(1069,14499618272979467206722),(1071,89070240825423),(1074,8523427204579471048872),(1076,17248010319),(1077,252563344060155608334577418256),(1079,900808995714924616),(1080,774708206148550700),(1081,756693807639068712),(1082,47832917008409),(1084,1031441426146500777),(1087,1144003375592931454),(1088,292766964148019217),(1089,38085258972452033805811718),(1090,1026909785281298532),(1091,89070912028804),(1092,1967586870150014898543850309197830),(1096,963859390498111574),(1097,1008922873286893592),(1107,954852191243370580),(1109,9076667383459068944550),(1112,70126146975193350909665413),(1114,122060489269402),(1116,810737003167514676),(1123,126458937524268),(1134,729666712316706840),(1135,463924643527991334),(1137,125906363785385),(1150,864780198695960640),(1153,69823915515782244624121992),(1161,123708548292761),(1164,89070643503128),(1165,819744202422255670),(1168,3800484189480675581997),(1179,423386199433338905),(1182,76773209737630265895862390),(1192,106115154485412),(1194,8449437544858776797320),(1195,101167217844357),(1204,959355790870757508),(1207,125908377239685),(1208,8301994201055736569992),(1215,1148547113099608242),(1218,35738154885168),(1225,8449568162993812086937),(1226,8486529183691675041897),(1227,100617462030469),(1228,1026913084486623269),(1229,14295793843),(1231,549504032503906339),(1233,463926291520135173),(1235,130306423800013),(1237,117112082899085),(1238,9445187858441464741908),(1239,8449424028011036745831),(1241,108314043498629),(1243,981871040832618636),(1248,126454038577237),(1251,125908578640073),(1253,123709354033353),(1255,125908511531209),(1257,8486529189183997968420),(1258,77078097838972648086167721),(1259,609136323243927384943985213586),(1261,69823350874138),(1274,1031448572636537001),(1276,9445768899766995066982),(1277,1031443076219551945),(1278,8412580083309285474341),(1279,127008962683081),(1280,118759605084295),(1281,3468384250457521315862),(1282,3579064714899979952159),(1283,3579060208551909056537),(1284,4058752127206357917737),(1285,8523224525002375504008),(1286,7379512873936181411912),(1287,45860840600734714319908656366332616726),(1288,193133457167108237248782532614),(1289,9445804950009054306449),(1290,2150158270771006118228631549427716),(1291,1148544913740587177),(1292,105565935550609),(1293,32989040254996),(1294,77077212341178725563400278),(1295,4026966052),(1296,19608181976366408559500213862661472272),(1297,1026915284316102803),(1298,3984965149814423920681),(1299,486445391383207977),(1300,95043462222458291947203576251559880482925205348466692),(1301,8707655931444088512657),(1302,1153045214564450449),(1303,436884902144081945),(1304,4990039804325714370577877165088902),(1305,2089153),(1306,1044961022799421613),(1307,8052408797329839927040204180217875),(1308,90713736257586),(1309,463904850171019305),(1310,628947897159993720095179522198),(1311,1153027620231028896),(1312,454896551270432813),(1313,270245118056177705),(1314,99517145055385),(1315,123709488275652),(1316,1049448671051579432),(1317,4058752127205888016406),(1318,193140408490553001469529890820),(1319,126457260343401),(1320,74355727132375418508853392),(1321,14497259667),(1322,9076798002144061595846),(1323,1148545463832297638),(1324,7268485587786221010952),(1325,1062976521022054601),(1326,12349513875),(1327,9076770979996407218326),(1328,571992890830938160),(1329,17181958380),(1330,2150158270771006118235229424582662),(1331,69826907979831),(1332,1032256),(1333,631410175347205651039383765126),(1334,959364587500781715),(1335,1153045213960806560),(1336,954858789118541908),(1337,15369511076),(1338,38387748641263419956707350),(1339,160630393045845194110829033518820856348681),(1340,15839174820),(1341,38387748704319311962431538),(1342,64382716314359581811826824),(1343,69218419556783805007446152),(1344,64683877601354501627150358),(1345,97318120980524),(1346,3320801259330159706135),(1347,98967589756989),(1348,1130533813900452040),(1349,12147597349),(1350,123709353959550),(1351,574473094970082794893887996036),(1352,14698610901),(1353,1053962174069383372),(1354,828761849185247395),(1355,69521647207922283781292077),(1356,4706083584322330994628697533776004),(1357,869292046204256390),(1358,35737685041193),(1359,4353827965996116385811),(1360,454899300049461268),(1361,7895778485578060464195),(1362,30240126828564),(1363,17181745316),(1364,574469467638996418572978274436),(1365,8634058128326315778182),(1366,56631627382820),(1367,9076626847213192241302),(1368,8560320698775009566884),(1369,8412580045369423429668),(1371,21103887920844991481789430863065423878),(1372,8523368657784919367830),(1373,21103887920845596129166678914748293126),(1374,17114652862),(1375,6678523052597913075780),(1376,9408965512753543913662),(1377,9408668240540568117398),(1378,1153049061915730089),(1379,125909249368228),(1380,101167217877155),(1381,12148121763),(1382,70126146975197199200444552),(1383,1031425481348817032),(1384,8560118008751278309512),(1385,1148522920622030982),(1386,8560118009301034098824),(1387,7933059328928938008729),(1388,1062976521021759652),(1389,69822882502617717389164697),(1390,17248010336),(1391,16846200958),(1392,1062975421309165769),(1393,572024229395619902),(1394,8302007697010741919880),(1395,14497276117),(1396,130305013612608),(1397,1153027618821636249),(1398,123158188466294),(1399,99517413531801),(1400,9408663729242950017171),(1401,7895985679202224095284),(1402,74357424232831849524830355),(1404,8523395679382683590806),(1405,140203102052525),(1407,2097381),(1408,1031448024021803206),(1409,1044961020786090153),(1410,69824827285529),(1414,8523276310),(1415,141301472034900),(1416,69825297104947),(1417,571991241563455530),(1418,3837319124235667931153),(1419,954856040003436596),(1421,499958389490360388),(1422,35738288791561),(1423,70126220906306276448059542),(1424,50583374045204),(1425,869299743725060230),(1426,14124386227962115924295612256487645190),(1428,59380540940324),(1429,4362510372),(1430,69823472861486167660634246),(1431,14352044320389790793794),(1433,138002199421054),(1434,9445881511203122495678),(1437,97318121750662),(1438,120411020501188),(1439,1125957088226066468),(1440,1108014716520554694),(1441,1153052362263036112),(1442,17181917413),(1445,1040457422299799716),(1446,14698586308),(1447,797232802361991302),(1448,70126147164348933305843845),(1449,1040457422232715464),(1451,4161200135),(1452,3800484178484351311913),(1455,1040457422434017446),(1459,3557138473),(1461,436884902143959057),(1462,8560320698774203957381),(1464,328785314464317460),(1469,64874877411369),(1471,35738289020969),(1472,255045572327589054522597621764),(1473,2023653),(1474,572010483352510489),(1476,55529364168749),(1477,17181925502),(1479,382835108740366361),(1481,391847256133091353),(1482,1067481769178464308),(1483,17181950078),(1485,11073495093),(1488,9445602261084834889862),(1490,31435797948646748888268820),(1491,752158315597078564),(1492,7969961829224420925593),(1493,2576158204948905274243567503949862),(1494,8191322751510859112615),(1496,968375087236694163),(1497,7969961814929762885768),(1498,129757876101284),(1503,923334692245373085),(1504,454893802491289620),(1505,1582191373794443236556237485244420),(1509,69825901027369),(1511,71939609662749817773015190),(1514,14430150857),(1515,4362510356),(1516,2048109),(1517,106115020169380),(1519,17181769957),(1520,1148545463832297670),(1521,70125113957525223174881433),(1523,14351864145614343290884),(1524,4353868500592994476102),(1528,140203236565190),(1533,4353827965997123420182),(1535,8707655931444424056965),(1536,129208187396260),(1537,129207985578148),(1538,869290396399935622),(1539,32989040255012),(1541,1026915284315185189),(1542,83017289097254),(1548,3286111874179291240596150509764612),(1549,50583374045252),(1550,454896551404675113),(1551,1153027620231053345),(1554,2048173),(1557,1026915276597567525),(1560,486445941138989091),(1563,58035117806039891999981612),(1565,99517749108869),(1566,7969885235041178214486),(1568,16846094549),(1569,9408902454662783312048),(1570,15504023748),(1572,2576128491667288936085706539925510),(1573,382838957366747161),(1576,96768634421388),(1577,8191327264457341984921),(1587,486445941139071012),(1590,8449410519962276364451),(1591,382838957232504857),(1594,31435797948646749693878342),(1595,30528623955072464741277704),(1596,2089210),(1597,1112518865702125732),(1598,35667112099754152328241177),(1601,8781695141208057897161),(1604,1026943871617933408),(1606,8523276326),(1607,3726571092053426774024),(1608,3763523139640452431888),(1610,9445881521099733712991),(1611,3732416504209231532651395471024160),(1613,48380659310599),(1614,314460346467187013344116736004),(1616,1053962173263740972),(1617,140750373781548),(1619,2251510887994791519974630409420804),(1620,58337681387912967446831238),(1623,3579064713801475137568),(1624,1053962173263904832),(1625,1053962173263806516),(1626,17181343796),(1628,130306759196736),(1630,463895503181217827),(1632,2576128492272046993798200480104454),(1633,2097325),(1635,4353895527687310065702),(1636,463926291654434857),(1638,2576128492272047016320048250077190),(1639,6641557529948280332349),(1640,4353900032386247475235),(1641,123314344747336099095494722),(1643,463926292661215268),(1644,2048229),(1647,69825498636350),(1649,1053962173263822902),(1651,69825498636353),(1655,119688341966159519812812806),(1659,436884902009765913),(1661,3837125451857222836232),(1662,1925349),(1663,12148048019),(1665,436899197540278292),(1666,16846201045),(1668,1053962173263708200),(1669,572024230804963393),(1671,101167217877125),(1673,116559508144280),(1675,302093036734689096261987229717),(1676,1876181),(1677,69826908004383),(1679,69827176611919),(1680,1744450650320982405170890815881220),(1681,427891998285537300),(1682,572024230804463647),(1684,17248010304),(1685,138002400968756),(1686,292768063391211537),(1688,35738154819625),(1691,35738154688537),(1693,17180901461),(1694,15906078820),(1697,531476438982516743),(1699,51682885672982),(1703,2097371),(1704,17181605972),(1710,35737148137504),(1711,12953387048),(1712,255),(1718,31435318297265438485454873),(1719,292766963879583761),(1721,12148048035),(1722,14905257468874591666192),(1723,4686022464116690862106),(1727,572024226576678938),(1729,1071984270166646947),(1731,2109588495269298967992738181750792),(1733,1148545463832068262),(1737,499956736397221924),(1738,549504032302604307),(1740,4501537032622733451283),(1741,481942341511651369),(1746,7527046289180872278148),(1747,9224480046622621212819),(1748,69825498636343),(1749,4501537039771236974642),(1751,69217681669002059599462444),(1752,125906430894124),(1753,32644834507276465109377092),(1754,40878466961410817424006821977403351122),(1755,572024230268117079),(1756,42540468498610612043376402009982492742),(1758,8560320693277451428004),(1760,9777152703221035737092),(1761,14499438109751106387972),(1762,887309743919513732),(1763,9076622342513851834518),(1765,1153045214162165920),(1770,160627567726412864958653021312499385942020),(1771,572010483352567839),(1772,436884902009823263),(1774,125907034874025),(1775,17181745278),(1776,14497259699),(1780,15053110669932885622814),(1781,3726625139097782788121),(1782,436884902143983641),(1783,35667370430758769427931209),(1786,572022031244836955),(1788,33249297426088779860983830),(1790,2576170576490284032236265043787782),(1791,118761685950660),(1792,55617340003333672759754888),(1795,2097407),(1797,2048233),(1800,4353931559784541732914),(1804,21103644591356310488466182758950109190),(1806,3984965149811873849380),(1807,106179065827373837923690248959914928029700),(1808,2150175607069896720337866078683142),(1809,828746454143139873),(1811,436884902009708561),(1815,118780098020886115820675078),(1819,1144042962843959422),(1820,1582191373794258791636246970105860),(1822,35667112131297494145056841),(1823,436900846807162889),(1824,1153061709118496927),(1825,140203236565206),(1826,900805694293991495),(1827,2150185509078721673959301611405318),(1829,129208120172745),(1830,2048205),(1831,127008962420909),(1832,3837377668281373466660),(1835,4353900032388126613551),(1836,3579064702802667421704),(1838,972878685253345416),(1839,8523220017553987543176),(1840,8560081976655388672039),(1841,819750800968704165),(1842,3837377677628094578708),(1844,968391031162069145),(1847,1148542164492017842),(1851,9224480046622352752787),(1853,15906586668),(1854,9445881518899301408958),(1857,74357719596934553291792550),(1860,70125113957525223174865049),(1862,9445881521099733713071),(1863,1040457421293019305),(1867,101167217844387),(1870,8449514110450958409861),(1871,4686022498754864070703),(1872,572024229798092847),(1874,8449545644995675234437),(1875,70124486732196270763475077),(1876,8560118007651766509701),(1877,8560118009301034123397),(1878,9408668240540568248489),(1879,1107986675685277831),(1880,7785341243557791547526),(1882,6789163013784072274065),(1884,130857454854279),(1886,31435650374687562141933576),(1887,3579082729848782200849),(1888,999917328065290387),(1889,8412674679794598215812),(1894,954868679756455989),(1895,55616233081574212418125884),(1897,455617249196601954610082660485),(1898,3837377684774920298501),(1902,980477830443131674940632449030),(1903,1581229),(1905,463901001746030614),(1907,7896017181306113237044),(1914,1933505),(1915,12953501750),(1916,3246771085906261729288),(1917,106113409360005),(1920,3579064689608527888401),(1921,572024230804963375),(1923,117111143178404),(1924,2097387),(1926,15839436996),(1928,31435797948646747076239365),(1930,918828892520923268),(1931,38387195193896963911598121),(1933,2097278),(1934,391847256133115929),(1936,38386973792431835131060230),(1939,35666558697448435058401305),(1940,1148541615004516551),(1941,1026937274548166740),(1943,1026919682362122292),(1944,106115020169379),(1945,1153052362330144913),(1946,104465954168967),(1947,486445391383273517),(1949,55529699713069),(1951,100617462030500),(1952,1108004270019068039),(1953,12349530293),(1954,12282405033),(1957,100617462030489),(1961,7896021708000048857174),(1963,2048193),(1964,17114808513),(1965,1053968771273293926),(1966,16778248256),(1968,1053968221517553861),(1970,125357748199465),(1971,1053965472738410592),(1972,1053962173935091798),(1973,69822255308815611099938950),(1974,1053967671761666148),(1978,14430150809),(1981,5152353559584448564614699204984982),(1982,9445795942808658911377),(1983,7084364968756828586048),(1985,1338772745269375909803418336673796),(1986,8523251546599669833878),(1992,98966516015165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2448026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc5168b230de1 0x1c4b088c913d6 0x27044f187cd14de 0xf1c47682d913e2) (w 0x17d47848f5a85ef 0xbdc2cd8dcb0c3e 0x27c44e089e30f9a 0xc8c21042f785b2)) (q (w 0x27c43e682f7062e 0xb644f8861105b2 0x263c0e583a685ef 0x72e003822f05ee) (w 0x8be16c88c713e1 0x258411786cf0359 0x16a440742f7800e 0x27c43c58b8b04d2))) (q (q (w 0x6b40e5812505b2 0xbdc0038961045e 0x1c16c808e800f 0x1f2c4fc890c800f) (w 0xb644f88007131e 0x4444340078396 0x9a2047c0130012 0x6c444341ad814e)) (q (w 0xe3475741b18282 0x72e4508009095e 0x2462117c1af110d 0x1d143c6426998de) (w 0xbde29384ca85b3 0x21fc18bc7bb1e35 0xc7e00980090022 0x101c59582ad01a1)))) (q (q (q (w 0x22a401d83511626 0xe8e3a883cf0eee 0xcac19f889d199e 0xc7c3c983f90716) (w 0x24023801111fa 0x28404f80490026 0xe54134431f9142 0x31bc45342698026)) (q (w 0xcbc00980110012 0xe9e18f81cb113a 0xe9c446822f027d 0x244538269008a) (w 0x227419780130022 0x2284023831f0396 0x12416c838684d3 0x231216cc7c9008e))) (q (q (w 0x2d9c0fe8871104e 0x4c0048011069e 0xb641c98895065e 0x72c44e88a104d2) (w 0x29cc4624269863e 0xf0476f887085b3 0x4c004801104d2 0x72e18f81cb113a)) (q (w 0x1f240e587390f19 0xcbc1de83a284d3 0x44004826911fa 0x72c3b488cd0026) (w 0x133442a431f9142 0x21c462485451072 0x29c5bf8d2d14e2 0xe441c78919112a))))) (q (q (q (q (w 0x2304372831f113a 0x339c750879d0f3e 0x1cf404b88a90076 0x22f43b680070e9e) (w 0x23f41e787770ede 0x233400980110012 0x27c13483f91e6a 0x228405081cb0ed2)) (q (w 0x19644d780068397 0x9a634086cf188a 0x78a18fc39d1401 0x10620f1c04b008a) (w 0x23144ca83a38c4e 0x1c6ff89cf0872 0x149452f8ab90e72 0x15f42c988bd115e))) (q (q (w 0x2402380110036 0xe9e2b8804b0026 0x1ce421c83a3000d 0x149452f8a471572) (w 0x2c321d1c04b008e 0xe8c45e8a670a9e 0x2a342b881cb0eae 0x33f426543a3874e)) (q (w 0x27ec25285270a0a 0x15c4025804508a6 0x78c348889487db 0x15c41f688c50746) (w 0x3dd444641e3874e 0x22bc2c08599117a 0x299c46641e383c6 0x159c2ee85f90747)))) (q (q (q (w 0x162445e88c1074f 0x440f188a70aee 0x12c0098009008e 0x78e2b881cb0eae) (w 0x159c3b385dd0745 0x6bc44488fc87db 0x6c45488b30076 0x50400980090022)) (q (w 0xcb41a78045008e 0x4444381cb113a 0x111220cc0130012 0x1df4438874b0e7a) (w 0x23f41e185451522 0x106444384af835e 0x2402380110282 0x106644e80450026))) (q (q (w 0x11c00884af0281 0x227402280130012 0x4420c8351110e 0x227419680130012) (w 0x6bc0a044198396 0x11c20c8001110e 0x440e58757008a 0xd8220cc0130012)) (q (w 0x2421784450462 0x1d2c39e85270026 0x106418f8c410a8a 0x13446ae8898863f) (w 0x634500839d112a 0x2400888fd0002 0x5040e587570026 0x185220cc045008e)))))) (q (q (q (q (q (w 0x12c0238b21187a 0x8bc0a3444583c6 0x11402384190736 0x8be00980110012) (w 0xf0c20cc4d110e1 0x24117889d1436 0x12be0e580130022 0x2400882030831)) (q (w 0x2a3c45744198026 0x106405885870d02 0x114459803b118a 0x229c07780e70096) (w 0xc8400980110012 0x23f400084af0a6e 0x17542e98887035e 0xc7c453801b0eae))) (q (q (w 0x227400980110012 0xb220cc1cb045e 0x2e0433483c31c22 0x2fc458180071132) (w 0x11fc23c88c50d4a 0x133c25288af087a 0x145c60d85df0872 0x22f447e80010742)) (q (w 0x13e44438567035e 0x185430c80ef0bba 0x280420c83cd088a 0x22cc01d8047031a) (w 0xd9402580451152 0x2274196801b0eae 0x2418f88a7045e 0x78c0e580130022)))) (q (q (q (w 0x50602280470282 0x1cf43a18f591479 0x8be04f804b008e 0x72c18fc75714cd) (w 0x297c3b383a2879b 0x11c2b385dd0396 0x1ce47ab43a38096 0x22941178f410833)) (q (w 0x441d188a7014e 0x21fa117c0130012 0x25c0e18b0d1582 0x2400888bd0206) (w 0x8bc04f8603078e 0x1d5c00981411232 0x1b3404543a38396 0x5843c784e50996))) (q (q (w 0x2404b83a3011e 0x1e343df887e8117 0x29c49b88a50bca 0x22c54883a3914e) (w 0x72c3ab822f117a 0x4400d81411232 0x8d2045c0130012 0x310445389370bca)) (q (w 0x72c00980090022 0x22f443a81ca888b 0x1cf42a283a288ff 0x22f4222847f0116) (w 0x24008801b045e 0x1d5c00981411232 0x90444a408b8396 0x1d941ae80070732))))) (q (q (q (q (w 0x23320a0c1cb0e7e 0x6c519822f9b52 0x4c0e580090022 0xf361e688cc8747) (w 0x8be0e58783045d 0x1e14265844d0a91 0x199c1b944458e86 0x15647418735000e)) (q (w 0x36dc2f28a750dc6 0x1dc41178445119a 0x40c02487410e72 0x1a8444a422f8396) (w 0x23243078eb91e02 0xdcc6db86670dc6 0xf941f387350e5a 0x17942bf8a750ab2))) (q (q (w 0xf9623b81cb0206 0x1bcc75c84a10a91 0x11fe04588c9088b 0x1286594802b0c85) (w 0x1142252c1970b8d 0xec1368169003e 0x377445241699152 0x191c0cc889d118a)) (q (w 0x8c0958aa508a3 0x72c0f1801f0042 0x9c01484508043 0x84096812f01d2) (w 0x225425281691832 0x11fc32f8241048a 0xf9443f84770aba 0x4c00480110036)))) (q (q (q (w 0xb7428f87310a2a 0x1cd45c9810306e6 0x4b60e5875703c6 0x21fc0cc8a331149) (w 0x5a600980090022 0x4bc00f8e3900c1 0x1fc43f281690256 0x78c45488b30076)) (q (w 0x22a16ec2dd0396 0x136c28e4445888a 0x114c4628b1b0c86 0xec6fc85490872) (w 0x114639885151166 0x11444ca84530a91 0x18642228007048a 0x4ac097801f016a))) (q (q (w 0x179c2a882dd032e 0x147c5c98373025a 0x11dc08185150e6a 0x4400d83e510fe) (w 0x1d5c0f180130012 0x9a444e412d8396 0x197c2298373065a 0x4c0048011132a)) (q (w 0x9a632d81cb0eae 0x1cec63d870f1561 0x1ee43da804f0246 0xcb437182e1113a) (w 0x22a445983731496 0x4443f81cb0eae 0x114c1e380130012 0x1b1428382f68247))))))) (q (q (q (q (q (q (w 0x1a9c25386510a92 0x114c0918241112a 0x1774117804b008a 0x281c13485590bce) (w 0x4400d83e5025a 0x15342da85b10012 0x1d5c0f181030116 0x48e00989190396)) (q (w 0x20b43d987090f71 0xb760258045094e 0x190c17bc6b909e5 0xf1c35482dd0872) (w 0x283a16ec8950c4e 0x29dc16e44459002 0x22cc1348123118a 0x8bc1f2887f1152))) (q (q (w 0x15642f385dd140e 0x15342da85b1025a 0x78c48c81030116 0x4400d81cb0eae) (w 0x67a091c0130012 0xf1c09188c90eca 0x177411783e510fe 0x16d42d8812d0ab2)) (q (w 0x2464081808b0a9a 0x6c0e5875703c6 0x48e00980090022 0x72c45488b30101) (w 0x23243508d8a8103 0x72c0258049048e 0x11ac421824a833f 0x1f6c0cb8444845f)))) (q (q (q (w 0x8bc13480211832 0xce40408895033e 0xdb43978733066e 0xec0918b931e3a) (w 0x21fc29884771152 0x15642f38a0707ca 0x15342da85b1025a 0x78c48c81030116)) (q (w 0x4400d81cb0eae 0x4ba010c0130012 0xf94081802102d2 0x2464045854d0b6a) (w 0x72c3ab81e30036 0x8600980090022 0x13cc3c787391ef5 0x149404f804b008e))) (q (q (w 0x2d32040c021117a 0x1b5436784cb08be 0x167400480810d8e 0x20601088bd0116) (w 0x4443f82351eb1 0x15ba091c0130012 0x4b602580470832 0x3a0c39b8663000d)) (q (w 0x4b43a385150e7a 0x1a4c53386e30bba 0x1240918c8d0eee 0x22c2db8021117a) (w 0x20445380a7114a 0x4448c81cb0eae 0x72c19a80130012 0x2062f28a668043))))) (q (q (q (q (w 0x840e5875715d9 0x28cc04088cc8247 0x167c45e81230396 0x4400d81cb0eae) (w 0x8404580130012 0x9cc05982748103 0x22741cd813e8167 0x48e0d78045008e)) (q (w 0x6bc0228047027d 0xda416c412d8042 0x6c096839f112a 0x22a4459803b0246) (w 0x440048081114e 0x22c2d288af0026 0xfec51f41698042 0x5a41168afb0f92))) (q (q (w 0xe7c44a8369118a 0x22f42d288af025a 0x6bc09183490746 0x27c45488b30076) (w 0x6c0e583650142 0x20445380210116 0x240088013110e 0x8c41638da48117)) (q (w 0x4c004809709a2 0x333c1a7412d8efa 0x4b41ce889d065a 0x4447e800103ce) (w 0x72c3ab80130012 0x840228047027e 0x1d5c2688000825b 0x65e01081cb02d3)))) (q (q (q (w 0x376400683d102c5 0xf0c1a88499069e 0x227419681971132 0x22a4459803b073a) (w 0x6c47e8081114e 0x1d5c00980090022 0x114023813f0396 0x2af4464401b8042)) (q (w 0xcac1fb83c91476 0x6c44a83a106c2 0x114023813f025a 0x8400080a1013e) (w 0x4c004801111fa 0x6e0e5875706ca 0x65c44c83c906fd 0x23f4443801b031a))) (q (q (w 0x22c00980090022 0x14c42d9801b8396 0x246449b85dd0a9a 0x6d43e681cb0026) (w 0x4c44383490246 0x8600d80090022 0x2400d84ad10fd 0x23f40d680130022)) (q (w 0x4c00480110042 0xe6c0a340218a62 0x11402385a30376 0x225412082768103) (w 0x1f3421082f90646 0x1d0c2ec408b8396 0x1f1450e856f0e96 0x4443f85f90ece)))))) (q (q (q (q (q (w 0x12c0098009008e 0x2f3a091c1b5117a 0x4b60258049008e 0x22bc096808b000d) (w 0x177437185670b42 0x11c1fd8a670d26 0xd94050809f0096 0x6d409187930396)) (q (w 0x24640048011110e 0x22f445280130102 0x72c3ab801b0042 0x22342d183a68103) (w 0x8445e8081014e 0x72c3ab804b008e 0xfb47a040218036 0x12c02385250b36))) (q (q (w 0x29c400d81cb0eae 0x25c050809f0042 0x1c9c4e588ae8103 0x72c00981bb1232) (w 0x27c0108a7103c6 0x20445e80970142 0x2252045c01b0f8a 0xe6c1cc891918fa)) (q (w 0x2462091c1cb0026 0x48c4b8841f07b6 0x1d5c02280130116 0x27c0108a710396) (w 0x20445e80970142 0x25c2045c01b0f8a 0x3d82091c1bb0736 0x23242598e7d0a66)))) (q (q (q (w 0x169c04585490282 0x23c2a281b502c2 0xf343e2804b0092 0xdcc50183c70a2a) (w 0x1d5c0f185590e6a 0x29c409189190206 0x25c050809f0042 0x72c00980450036)) (q (w 0x1eca024c081117a 0x1e141e381410f8a 0x5545c9837310fe 0x6d40ad8335161a) (w 0x4402485dd011e 0x246408187570012 0x8453888a50246 0x6c04b80a1013e))) (q (q (w 0x22f40e58013008a 0x18e445e40498102 0x12602481cb0102 0x12444685a90361) (w 0x11c008802114e2 0x25c02280130012 0x8600d80a1013e 0x126022804715c9)) (q (w 0x1f1430f818502b5 0x2c34452887f036a 0x12448c81030c72 0x221c0e58ae7117a) (w 0x6c00480110026 0x2294519887e8093 0x22f40818639161a 0x6c2d4859b1232))))) (q (q (q (q (w 0x2400880130396 0x1adc43840498092 0x4c00480110782 0x2adc57d887e8097) (w 0x30745b388c510e2 0x223409f839f112a 0x11c6258351069e 0xcb402288a90076)) (q (w 0x72c3ab8021113a 0x440048049114e 0x6c0da804b0026 0x102200dc021113a) (w 0x3429d804582ce 0x333c1e48b2b17ae 0x227445488b30076 0x440e587570042))) (q (q (w 0x221a010c0130012 0x4401088a50036 0x2a92004c0130012 0x1a008c0ed0406) (w 0x282c00340138d2e 0x8632d84728037 0x1a01dc65b08e9 0x1bcc00340478c66)) (q (w 0x12e33a80068093 0x1a040c67b000d 0x19e4003408b8cee 0x25e33f8006811f) (w 0x1a04fc65b04c1 0x1a6400340a18d3a 0x4b63b680068247 0x1a0a0c6a1000d)))) (q (q (q (w 0x1dac003415b8d3e 0x59e3b2800682c7 0x1a0cbc257000d 0x1bbc003419f8c76) (w 0x6d637a80068363 0x1a0e5c46f000d 0x94400341e384b6 0x9463398006845f)) (q (w 0x1a12ac255000d 0x2ae4003425784ba 0x9765af800684b7 0x1a130cb1f000d) (w 0x2f8400342699696 0xb6632d8a4e84ef 0x1a16ecd83000d 0x296c00343379886))) (q (q (w 0xe866da800686ff 0x1a1d1ce41000d 0x2af400343a7988a 0xf6e5da8006879b) (w 0x1a1f2ce4b000d 0x320c00343ed966a 0x111672780068833 0x1a228caf9000d)) (q (w 0x105c003446f93ae 0x11ce3438006882f 0x1a23ac4df000d 0x1a6c003447f9c86) (w 0x12b67c28006894b 0x1a257cf6b000d 0x1c5c00344cb93fe 0x137e2aa800689a3)))))))) (q (q (q (q (q (q (q (w 0x1a1f7c3ef000d 0x219400344e596a6 0xbd617a80068a0f 0x1a288c903000d) (w 0x3a3c0034533965a 0x14ee3fd80068a6f 0x1a242c65b0909 0x397c003453f9682)) (q (w 0x2fe05f80068a9f 0x1a2a8c853000d 0x196c4e9455594ae 0x16ce50b80068ab3) (w 0x2a5a2e3cadb000d 0x25fc00345d98cb6 0x180e56c80068bbf 0x2bd2003c9d5000d))) (q (q (w 0x150c45346078cb6 0x10c421a85710b22 0x1e92307c00911ba 0x22442b786e30bba) (w 0x2e4c11b80f7012e 0x10cc6468b0d1476 0xf7c19a8435086e 0x1092308c0090eee)) (q (w 0x65c04046338732 0x1ba31dc15b025a 0x2a4a037c6a90a1e 0x25a445346518b52) (w 0x229a32cc009014e 0x13142638651035a 0x1d443c980010976 0x241fe865911ba)))) (q (q (q (w 0x21cc30888dc8ca3 0xd6c48d83990736 0x194447e875112a2 0x1592308c7390e8a) (w 0x349430a45658b3a 0x3bdc4b2465b8bd2 0xfe01f8d208cbf 0xd341e582fd080d)) (q (w 0xd3c0f783511a6e 0xf04440832f0782 0x198e2348cd0869b 0x19ce08c83950285) (w 0xc52054c0090151 0x2418743158012 0xfc600483f0861f 0x2c8a33ac00915a5))) (q (q (w 0x2425d46778012 0x10d600484348977 0x2aa2263c009098d 0x2426246798012) (w 0x10de0048436898b 0x2e82218c0090861 0x2407c467b8012 0x19fe0048b3a81f3)) (q (w 0x3012343c0091b89 0x2475846978012 0x1a6e0048b4e8d33 0x2a6a34ec0091951) (w 0x24209469f8012 0x276004809c8827 0x11d220bc009082d 0x2425744758012))))) (q (q (q (q (w 0x6de00481b6895f 0x25a2175c00905d5 0x2451846a18012 0x14ce00485328d57) (w 0x9ba157c009055d 0x24408426f8012 0x56600481588d6f 0x1eb2362c00914d5)) (q (w 0x2455546cd8012 0x1bbe004893c8da7 0x2a2004c0090abd 0x107c173817b018e) (w 0x36022800c8abf 0x19f4022c1150151 0xe5c0cb85c68de3 0x1bce2328a588b8f))) (q (q (w 0x107c21283270ced 0xfa40db4327872a 0x10820dbc327083a 0x486090818702f6) (w 0x5ee02484d108fd 0x62c174867507ed 0x1ec43d787191e66 0x11fe1e18e1c87ef)) (q (w 0xfde024815b07ed 0x2cac1e780d117ad 0x3463c78771065e 0x3d9c1978a390db1) (w 0xef43c787810efe 0x27ba268c9090dae 0xd3236cc3211712 0x23a445f89a5139a)))) (q (q (q (w 0x250c1e186d90002 0x13461fe803109a2 0x1e4236cca9d1285 0xaac1de80d115ba) (w 0xc445f89a50db2 0x302c23f40d1924e 0x1b3c4a189ef1912 0x134406886b90dae)) (q (w 0x2b5c0108e6881a3 0x1b1c0d8871888ff 0x13460ad87c90646 0x65c252852908dd) (w 0x132c644446f825a 0x3d9a252c9270d16 0x1f243c6877f108e 0x16746ff46d99316))) (q (q (w 0x1b6606886d88deb 0x262c37fc7811ead 0x932068c0d10db2 0x1b66068895d0732) (w 0x936068824d12b9 0x79c4a182b70c95 0x3444ae83610962 0xdbc7058e608e13)) (q (w 0x1c24195874506b2 0x19fc0618409081a 0x5840bc818d0386 0x27bc34783d502be) (w 0x26f44f984390966 0x2f546b085490412 0x9341c789750eae 0x23a405389df0a4a)))))) (q (q (q (q (q (w 0x3444ae86d91316 0x1c5e6b089f28e13 0x242239ac59d04b5 0x56c04747098e12) (w 0x119437182370cce 0xf5441887f706da 0x262c38b81030eae 0x1c244f385850db2)) (q (w 0x2574126838f12ea 0x257412c88e901a2 0x1ae4273424d81a2 0x249c1d489f284b3) (w 0xf6a273cd61049a 0x1eec0bd45858d9e 0x204c4f9417b8efa 0x34403646d99126))) (q (q (w 0x1c260e5817080db 0x250c4ef80a70db1 0x1afc06b46d989ce 0x250c1fe824d1596) (w 0x1afe068895d09ce 0xfbc3a687810da5 0x2ab4323812d0c4a 0xeac29485490872)) (q (w 0x1afc1d281e706b2 0x250c1fe804d01ae 0x1294068895d09ce 0x25d21d5c24d0db2) (w 0xeac036c06d02d2 0x5a6273894307fa 0x139c4a183fd00d9 0xfe417782ca80db)))) (q (q (q (w 0x1e043bf801702a6 0xe2c0c18c250efa 0x1dbc3208275046e 0x14a42a285b5023a) (w 0x1afc1d281e706b2 0x250c1fe804d01ae 0x1a54068895d09ce 0x249c0b489bd00b6)) (q (w 0x23a405389df049a 0x1f24423404d80da 0x1e443c0826680db 0x262c3e4806d0f1a) (w 0x4c373404d809a 0x6dc0d3831481a3 0x69e023874c82d3 0x114c6de85410a91))) (q (q (w 0x4c0238554836f 0x99e1cf8be2849b 0x11c2165ce6f1ec1 0xe5c2a884af00e2) (w 0xd661738e6285df 0x25a1d5c6a716d9 0xd1c05243ef8dc6 0x77e0ef82c8814b)) (q (w 0xdc2164c6a91d11 0xc46038351001a 0x1c14040400d865a 0x121c3128465012e) (w 0x3c8447740978c8e 0x446d888b11c2 0x18521fcc04d0062 0x70c0b044538f32))))) (q (q (q (q (w 0x2240ec809b0146 0x1345c283f8894b 0x18c464d834c895f 0x26c402685970332) (w 0x1292273c3f9095e 0xef471b840f05f2 0x309436b877f0f02 0x425784e71292)) (q (w 0xfe402681990062 0xfe4257890e87f3 0x57c186869a87f3 0xd4c04484a502c2) (w 0x30943bf87810fde 0x80c0fe8933122e 0x4f447c8d19131a 0x41fc832f069e))) (q (q (w 0x1b7c49943538062 0x4f468c898d184a 0xc3c25244af87f2 0x5840af893302f2) (w 0xc444d384e30782 0x1d0c3bf87ef0a92 0x4f40188001095e 0x2fa09ec35307f2)) (q (w 0x13bc33440bf87be 0x160471e430f89d6 0xfe619089d886a7 0xc3a252c5991ad9) (w 0xea257c0310d16 0x2714273cb01139e 0x244c4804541814e 0x99e19182668c83)))) (q (q (q (w 0xe5c1e18c0712d9 0x29fc14981e71276 0x25b2147c071051e 0x1a6e17c8397130a) (w 0x301c42f8af112d9 0xa440f382110446 0x24ec48083c30d36 0x99c4c1828f0636)) (q (w 0x63a147c6a500e2 0x1f0c6ef418f8b2e 0x23840c7898313b2 0xa3e4ec804d051e) (w 0x27142c887250579 0xa3c32088e109ce 0x4f2147c03113b2 0x238437389830a82))) (q (q (w 0x19041338000857b 0x26d41478793057a 0xc3c3388689046e 0x1a9427784eb0062) (w 0xc3a000c4af123e 0xc400089d10d06 0x13bc018879a8003 0x99e000872b09da)) (q (w 0xfe2147c0a71389 0x431389d104ce 0x99e34a84a48003 0x16344e48ae71389) (w 0x152a15ec5710b02 0x14542a4430f8b3e 0xc3e18789c90aae 0x10e427584ed0062))))))) (q (q (q (q (q (q (w 0x129600083a687f3 0x271421e83a713a1 0xaf4241843907f2 0x13a434a826711c2) (w 0x31d215ec00109d6 0x13a425289d10d1e 0x23821fcc59309d6 0x28cc4c1818f061e)) (q (w 0xfe44e284eb0062 0x63e2c984ed13b2 0x164c27584e90905 0x27420c7c18f0872) (w 0x40c7868f02f6 0x307a0bdc9d90c12 0x210431887c9078e 0x5ec3c9813d0646))) (q (q (w 0xaf448f86090b26 0x63e3bb8d1e82f7 0x3ca43da430f8062 0xfb63e0804907da) (w 0x11d4161828f11c1 0xe8c054428f8f82 0x9dc047874104aa 0xfc44c1828f08e2)) (q (w 0x1243e08a1307da 0x40ad830f13b2 0x13415e891f08ee 0x72c040400182f6) (w 0x1f1c09e417b82c6 0x6c45a1413d8f76 0x9de2d3804c8363 0x132147c7cb0099)))) (q (q (q (w 0x1ef402642bd8f8a 0xc3e3e3804c8587 0x1321f6c5a90099 0x142402643f18a0a) (w 0x11d62fc804c87f3 0x132252c5f70099 0x17ec02644af8bfa 0x13a6285804c89cf)) (q (w 0x132275c50d0099 0x168402644ed8b5a 0x14162d1804c89df 0x132284c61b0099) (w 0x6ec026450b8b36 0x14362fa804c8377 0x1320d5c1ab0099 0x6f402641a98352))) (q (q (w 0x6e60dc804c837b 0x1322a0c6230099 0x187c026454b8c3a 0x136310804c8b37) (w 0x144a2d0c6090c09 0x18242da45138c12 0x70e30481c28b47 0x6fa0e0c6090381)) (q (w 0x18242d841bf8c12 0x16a630485b68b4f 0x4f22d6c6090b5d 0x1a94581413d8f92) (w 0x16c604d86ee8b5f 0x222dac2771881 0x1d7434940098726 0x17d62d287088b6f))))) (q (q (q (q (w 0x38f22fbc2650fcd 0xe540b445f98ebe 0x5be3ae816e82d3 0xd4a020c0411f05) (w 0x41b445fb8ebe 0x6000858686d3 0x1c9a16dc77705b5 0x1d8c51045838b06)) (q (w 0x13c63ac84f08b0f 0x1502002c00503a9 0x1c7a0eac4ed0376 0x17f60548315036a) (w 0x63a23ac47518a5 0x1e34434818f8ea2 0x63e0c789d90efa 0x1592302c4e90e41))) (q (q (w 0x1b4c25146098396 0x9dc28681cb07ca 0x11c165450d89d2 0x90a165c5250bbe) (w 0x29c49945df8442 0x173c3a6461b91a6 0x5a419345cd8b9a 0x64007865082d3)) (q (w 0x1842193ccb1002e 0x1dfc00b8019001e 0x29e22e7cadf0f02 0x2b1a2e7c5cf0db6) (w 0x2a7455d46118e82 0x3b3459583cf17ae 0x22dc4ce8923065e 0x2b7c0d6875112b2)))) (q (q (q (w 0x18463088d050b9e 0x1b6c30ec13d0f21 0x1dfc3088cb1129a 0x173e53985cf0f02) (w 0x18464828c6f119d 0x57c0b080dd0829 0x1056147879081bb 0x173a04fc1d7013d)) (q (w 0x63c526461f9736 0x188e0c78bc28c43 0x1f7a318c18f1939 0x63c3ea4641831e) (w 0x1a4e0c787f08ce3 0x1fca04ac18f0129 0x63c3f1469b831e 0x1b660c788508d7f))) (q (q (w 0x1f7236dc18f10b5 0x63c59746ef831e 0x12de0c784b68e0b 0x2992384c18f1099) (w 0x63c6774717831e 0x4060c781008e3f 0x1faa28ec18f0a39 0x63c70f4725831e)) (q (w 0x1cee0c78e388e4f 0x391a3a7c18f19a5 0x63c76e4759831e 0x13e0c7804e8ebb) (w 0x5923b1c18f1e41 0x63c6fe4165831e 0xb60c7802c8ecb 0xdd23b5c18f1421)))))) (q (q (q (q (q (w 0x63c1834375831e 0x8ce0c78232860f 0x2c23b6c18f1c31 0x63c28140b1831e) (w 0x1e0e0c78a148a07 0x123d6c18f1039 0x63c2114005831e 0x1ebe0c78a288847)) (q (w 0x14a3dac18f10d5 0x63c4064053831e 0xd360c7834c8f73 0x2562006c18f0019) (w 0x2b7c682818f835a 0x6b41d4893e8f7b 0x173c1138adf1a0a 0x6b449147bd8f7a))) (q (q (w 0x1ef40c7c18f0442 0x2b7c30f8d050b9e 0x3b0462489888c3f 0x1e7c3ce85dd0dca) (w 0x2dc23dec97d1146 0xe2c34d80f71c5e 0x8ec3de83c707c6 0xbec1818275046e)) (q (w 0x844c080bb00b6 0x1a2c3a8897d1146 0x23643688bcb12ca 0x13345e589650c0e) (w 0x1d04113893304ca 0x79c3b887390e8a 0x1e0456f83270b9e 0x206c68289870efe)))) (q (q (q (w 0xe2e30e894c8607 0xc9c25d86cf0606 0x187c56f877f0f02 0xa144a643039036) (w 0x87411082859266 0x79c181891707c7 0xc0e40d861f0b9e 0x206c2e781e707c5)) (q (w 0xe9c379808087c7 0x16c13a82370026 0x173c0f387390e82 0xdfc4c086950b1a) (w 0x1dfc3c08adf064e 0x181e68289870d9e 0x323411981730f49 0x371c4b283df161a))) (q (q (w 0x11c437184870226 0x334040808b08ca 0x2592089c98112fa 0x44c11b8c8d0986) (w 0x1d0400983a70872 0x1d442c687710e72 0xc9c1bf89810d2a 0x1b3c3bf878115be)) (q (w 0x181c46c8d05130e 0x12ec1f189170716 0x1e0456f83270606 0x187c40d86cf0efe) (w 0x6b459589588227 0x3414114822b050a 0x2b7c40d85cf03ce 0x248c54e893e8453))))) (q (q (q (q (w 0x24ca142c1ad12b2 0x84410a82850266 0x206c1148113042e 0x44e2e78d0515be) (w 0x252a099c7d90c81 0x370403042158922 0x58c292860880c3 0x33f416380168453)) (q (w 0x26ac0af42858226 0x4b43a643039e2a 0x34a469d437f867e 0x4f478d43e3814e) (w 0x1b5c6ae89488923 0x76451145cf8f1e 0x70c389809b018e 0x138c0af816102f2))) (q (q (w 0x1dfc3c085491c6e 0x173c3a181130f0e 0x1f2418780d70332 0x9940928f1b14d2) (w 0x12444b183e313ca 0x1594050850c818f 0xf8e29281630396 0xa3c0de81ab0bf9)) (q (w 0x28427785410923 0x13a424844ef89d2 0x159610b84328a1b 0x1e322e7c1bb0ce5) (w 0xc3c5a245fd827a 0x21f437546078226 0x1c843d3871a8c13 0x181635486048c3b)))) (q (q (q (w 0x12aa30fc09b0a25 0x1b5409444ab89d2 0x6ac0de80a88253 0xfd425787b28ce7) (w 0x19dc0de800887eb 0x16042f284f08013 0x13c60948790895f 0x37ba379c3c90019)) (q (w 0x44428847138d12 0x9c3ec4417882e 0x125416981c9060e 0x101c2048b2b17ae) (w 0x7261de832f0766 0xdb41b983d3009d 0x80c1e18e50809f 0xece09e8dde860f))) (q (q (w 0xd5a24ac39d0bbd 0x2a2015c02b0052 0xd5e0888eb50236 0x2b42288c30f0f11) (w 0x2c6c441425584aa 0x19a458a817305be 0x10f40e68bfb0b2a 0x21a2efc4670c4e)) (q (w 0x29c4c880878732 0x31423c3c3d911de 0x25242a484b30432 0x10341df82f917aa) (w 0x66429283c90812 0x21c4c883d911de 0x2b744bd878713ca 0x25ea3c3c2091e36))))))))) (q (q (q (q (q (q (q (q (w 0x23bc04389910c72 0x3d143c389ed07b2 0x11bc26f8656810f 0xffa1ecc12d032e) (w 0x24b411a83ff83f2 0x2e5c09e8963010e 0x11bc5ec86f688df 0x28dc4f6446f846a)) (q (w 0x16e420c86710f06 0x1cc43148443088e 0x192c6188e370c4a 0x1c3c3808b290c8a) (w 0x232c39186b90d8e 0x25ec11a8e4d1362 0x29c47784c31096 0x24b4348830f0b12))) (q (q (w 0x34a409e8963010e 0xffc23789c3172e 0x258c043892d046a 0xf5a1ffcb97027a) (w 0x2ccc2d5878f1522 0x24b406388ef0cde 0x2e5c09e8963010e 0xc040fc8ba687af)) (q (w 0x1c3c3808949011e 0x24b43488d290dae 0x11be09e8963010e 0xd742a4813b1051) (w 0x1e3c3a287430dba 0x27b4238805308de 0x23bc2618f7512f6 0xf5c4e18593018e)))) (q (q (q (w 0x232c31f83ff13ca 0x21c496830f1362 0x14e5cb813d12c6 0x27dc043c11319b1) (w 0x11c045405380a6 0x188c41f86628117 0x31e08180ff0c82 0x221a1ebc3431ced)) (q (w 0x221ffca5d1a1e 0xa3c20e4009851e 0x261c983230012 0xffa237c13d17bd) (w 0x135442443ff9592 0x20fc30444df8916 0x1cb43b9855708d6 0x17942be8ae30f42))) (q (q (w 0x2e605c861288d7 0x2b605680af0c2d 0x1a042358e3f09bd 0x8dc3718465011e) (w 0x155c33384fd0c26 0x2c441b782df0e5a 0x1e843b98a030212 0x1dd45ab854d1546)) (q (w 0x17943ab857d15c6 0x174001824a815f 0x208c26a848b0466 0x2542c387650fca) (w 0x1a0430980af0d26 0x1194333808f09fa 0xdbc2ab823705be 0x1cb43ba87730dc6))))) (q (q (q (q (w 0x1e845888109020e 0x2d5c5518a0315c6 0x17942be854d0eae 0x16ac0a440038afe) (w 0x154c5d5405d80e2 0x176c30a40af86e6 0x92e35686ea8467 0x1a444c68edf1289)) (q (w 0x2e605c861486e7 0x19c21d5c2230755 0x36a4303446b907e 0xa3c620878c89bf) (w 0x242c60e831107da 0x15fe3b98daa8aa7 0x1f6437b887d0495 0xdba125c7570f5e))) (q (q (w 0x161e11c862b14f6 0x161c125853d0425 0x145c24e80e70afe 0x364c2a989050aee) (w 0x242c4cc86911782 0x23ec6d4875709be 0x39e132832d111e 0x13a42bb81391209)) (q (w 0x23fc2ab890b09da 0x3c5c39886610c4e 0x90451d8799015e 0x1d5c073803b0d16) (w 0x16dc1968da90a9a 0xb6c1ba831e815f 0x1d5c47c83d50ec2 0xcb41a4888f1b52)))) (q (q (q (w 0x39c0dd8aea81cf 0x23c40928da9027a 0x5345ed40af815e 0xe6c52e88f11e62) (w 0x1abc276814281cf 0x9941b183fb030e 0x107c21282e901ce 0xd941cd81bb051e)) (q (w 0x2bc47a8da90f26 0x1f5c6538d768273 0xc7c2db801d0bd6 0x8f411c877716fe) (w 0xdbc3288109020e 0xd84195834306e2 0xf5444788fb1ae6 0x4261f68a52820f))) (q (q (w 0x89c112803d0ca2 0x41c03f81251596 0x2bc47a8da90eae 0xf203fc13911f2) (w 0xd8c110814d0212 0x1fc478839d1d2e 0x2bc47a813911f2 0x233a03fcda9024a)) (q (w 0x150203fc07f160a 0x22a057c27709d2 0x1a04371865d02c6 0x8bc0bd408b846e) (w 0xef43794107833e 0xc1417e86408213 0x158c0f787d90eba 0x44c01e41399656)))))) (q (q (q (q (q (w 0x61e0538531046a 0x10d209cc3c30271 0xec20b42138a52 0x8be0388ad71326) (w 0x6a60dc81a90151 0x51a0dbc6a7036d 0x5a211ac07109da 0x300415342398f92)) (q (w 0x31b441782e50636 0xe5c1a2824f0422 0x92e0d689b8847b 0x12544a9813d154d) (w 0xa9e032823d10de 0x52c19787770769 0xf0c1e3824b14da 0x87413f89390702))) (q (q (w 0x254c31e89c3054e 0x21bc24a83470222 0x26041cb806500d6 0xa5213fc23d0472) (w 0x5e4153c67f1736 0x9fc1cb8a6d027e 0x254c08883470d02 0x260434189bf092a)) (q (w 0xa9a172c2390d12 0xb9412589c31586 0x12541a3811112a6 0x1a0413f82391302) (w 0x1a2434189bf072e 0x45433e88fe8497 0x21bc458867f0626 0x26fc11e824b054f)))) (q (q (q (w 0xe5c34086890d06 0xe5c11e82a68497 0xc6c36f8938847b 0xb960328ea6854f) (w 0x21bc127820d0519 0xa9c36f893905ca 0x8f611e89bf072e 0xa9e127820f0521)) (q (w 0xe5c153899710dd 0x19454a886e854f 0x8f44a9833f054e 0xe5c1af423d872e) (w 0x287a153ca0d067e 0x834189c9390786 0xfee0f382391302 0xfec437821b0625))) (q (q (w 0x2604153895303ce 0x3cec4c043138472 0x1b5c5ff43fb8472 0xfec49c831b11fe) (w 0x24e409e8cc287f7 0xdf229ec3c309bf 0x29041838b2901a6 0x2922069c2031542)) (q (w 0x254c132823d07f6 0xa40694307854e 0xf45508aad0a62 0xc9431e40d38406) (w 0x137a1bec3450936 0xdf44e1853d01a6 0x254c189830710de 0x8f452486a5054e))))) (q (q (q (q (w 0x2604125812504ca 0x18f2069c8ad0472 0xc34700423d868a 0xc1e57888fe854f) (w 0x260429881ad1386 0x1da42d8430d8472 0x10241e383850e16 0x29b409f818d02f2)) (q (w 0x254c1e1830d1372 0x8e44c08397092a 0x254a186c111068e 0x26fc1cb86df14ba) (w 0xc363a980d3061a 0x1b7c4df8a4904fd 0xfb2189c30d04ca 0x11fc27b89bb19ce))) (q (q (w 0xc4c4a98495007a 0xc34035863d1386 0xd1c11c8981024a 0x864121430d81a6) (w 0x9fc5674313872e 0x270c01e863f1492 0xe5c0928265060e 0x260213fc2391302)) (q (w 0x29b40a5823913b6 0x3b3a183c3470222 0x1ac1fdc3bd078e 0x270c3b4863d070a) (w 0xd1c1cb827f060e 0x260418989530222 0x34c18689390472 0x1da41fd838481a7)))) (q (q (q (w 0x9fe0888347072e 0x16c409f430780d6 0x1ac0888397060e 0xecc4fb43078ea6) (w 0xd1c183863d0dbe 0x165431787ce861b 0x94c1ab431391be 0xd1c1cb848d0a5a)) (q (w 0x1f3c2ef80f28767 0x16041fdc313038e 0x9c48783b313da 0x26c41868bd71656) (w 0xd1c183863d1196 0x1d4c0928265019a 0xfea183c0d30496 0x2f5c5958a9f004e))) (q (q (w 0x119c3a989b11196 0xc3609282650b02 0x7345fd81730215 0x7bc3e980f31006) (w 0x2f5c5958a9f004e 0xd942338581061a 0x1d4c4d888cb024a 0x28c0c68c96861b)) (q (w 0x19433e8eb5027e 0x4643b78aaf10fe 0xe5c487830d13da 0x1ac11e8890861b) (w 0x141423a423d80ca 0x1e7c16d837487f7 0xf3c3bb87510ec6 0x268445d82db865e))))))) (q (q (q (q (q (q (w 0x27b40928f4b12b6 0x26241de82391312 0xdd67a5895b0472 0x32e74e80cb1d49) (w 0x1941cb832512a9 0xdec33e44758446 0xe5c4588b5105ce 0xe5c378449b8e92)) (q (w 0x241c352849a89bf 0x11d623a83750c7a 0x125424dc30712b5 0x8e44c484751122) (w 0x11c429b83750f26 0x84411e829e88eb 0x11d400a8345049e 0x8461ba8769072e))) (q (q (w 0x187223acb2b12b5 0xc941c2826f0c9e 0x18f475681110132 0x115c343849f1122) (w 0x1aac1cb86a7159a 0x1da403884170076 0xeac448426f86ea 0x1bc31e8749068e)) (q (w 0x105c566803b04de 0xe5c10880710d4e 0xb9c26f421186ea 0x79c48382950522) (w 0x224401d806f069e 0xd1c1a285b312b6 0xe5c3a4832b067e 0x65a137c07106ea)))) (q (q (q (w 0x18f4362806f0076 0x9be1ba839704de 0xcfc4ad832b1481 0xb9222bc21113d2) (w 0xe5c22b89410636 0xb961a383451122 0xdd431e809905dd 0xd3c66b87aa85df)) (q (w 0x268445d81251542 0x27a44dd82391312 0x3d4c4ad84578422 0x7433f829503ce) (w 0x12560358099072e 0x1ac1cb832515a9 0x54a24fc3750c7a 0x187453684850b9a))) (q (q (w 0x4fc0dc80c90b5a 0x4442ba838515e2 0x1da41cb88911532 0x18f404c867f00d6) (w 0x2c24a40c986ea 0x8444a0849f0192 0x32617783750c7a 0xa5444882190935)) (q (w 0x32432483191d52 0x18f404c806b05de 0x26241cb826f05ca 0x3261ba87930472) (w 0x137a137caf106e9 0x2244483803900fa 0xa0479f895b060e 0x2624129824f050e))))) (q (q (q (q (w 0xe61ba87930472 0x256c03ec20308ad 0x56c354801d132e 0xa1e064821113d2) (w 0xa560f38f5308e9 0x29411c898906fa 0xb961cb83750ed2 0x29417282871121)) (q (w 0x3240ad86a90072 0xe61cb83750ed2 0x137a106c20d06f9 0x241c153808500c6) (w 0xe5c183823d1122 0xdd43c982391312 0x18e1ba820d15e6 0xa0410d80a51121))) (q (q (w 0xe44a0820d00c6 0xe5c064815b0d52 0x137a01cc3750ed2 0xc6c1cb82a71456) (w 0x189c32186b9120e 0xc6c00d82c90496 0x10e410889e9072e 0x25041ba823d0072)) (q (w 0x6e01c86b70862 0x12fc270808303bd 0x117c53e846280c7 0xa0430e40838016) (w 0x20c27084dd00c6 0x18f41c2806b0632 0x6c1a38111014a 0xdd43b483971282)))) (q (q (q (w 0x187200dc0390422 0x4441c2828104f6 0x20c26e84e10ed2 0xdd41a3863d00d6) (w 0x18e01c83970422 0x18c53682af08c1 0x1ac04184bd02a6 0x444137863d1586)) (q (w 0xdd41cb800b068e 0xaba031c0390422 0xe403186b7072e 0x20e1ba863d0132) (w 0x1f6108807d13d1 0x20c03e836312b5 0x1adc0cb801b072e 0xe40318431003a))) (q (q (w 0xdec33e89068037 0x94c03184310036 0x1ec200dc039072e 0x1c1c38a86750e8a) (w 0xa2c3b48325053e 0x29411e86b70522 0xdd43b483970036 0xa5414f401b8072)) (q (w 0x541a2824f047a 0x8e44c483970036 0x250200ac3750ed2 0xef41df895b15de) (w 0x5611c8989002a 0x2a1c1d98ed31171 0xef41df85f71f22 0xe5c3b78119155e)))))) (q (q (q (q (q (w 0xecc76988fc8037 0x8e41e083111266 0xe5c3b78119155e 0x6c11c894d0036) (w 0x6e11c801b026a 0x3b040c185cb02a5 0x464296835701c2 0x158447e4039872e)) (q (w 0x1dc2d280210072 0x14ec6e387f904a6 0x4645578239067e 0x23e2031c3970ede) (w 0x8e408c83970cfa 0xd5410587ac80fb 0x1a044c6843d020a 0xa2c14981e70446))) (q (q (w 0x2944385832b05d2 0x1f404d80a304a6 0x16942cf8981130e 0x4fc0a285710a0a) (w 0x4641cb801d00ca 0x2534451801b0ede 0xe2031c23900c6 0x94c0cb85a50042)) (q (w 0xd1c5d8881900ee 0x2abc11c806311fa 0x541cb876f0232 0x242c1118ac680c7) (w 0x27d44384077910e 0x221424c87a30272 0x109c41a88b90862 0x241203bc0770cfa)))) (q (q (q (w 0x1dc03ec8a70cfa 0x1dbc40c801b155e 0xe04129831d0e92 0x12b4361847f072e) (w 0x1de03180150232 0x1b3424983ab1215 0x1d2403887b70b4a 0xe5c1c08253063a)) (q (w 0x1da041c0150232 0x12b404180d30b26 0x1f203bc0150232 0x94c3b78819155e) (w 0x464256838108fe 0x185203ec015072e 0x1c2c3a7806b1c46 0x82c0f986010fc2))) (q (q (w 0x1dbc40c830d1daa 0x10ac0218125007a 0x335c5d685dd0ae2 0x34c03e843d1636) (w 0x19b42328ba90b4a 0x18fc335831d0e96 0xe0411b806308fe 0x1a0c3138753072e)) (q (w 0x1dc00a8119095a 0x22e433e88f480ef 0x20643618aaf00ee 0xe5c1c082530ede) (w 0x1c2a03bc0150232 0x15a40a184e70372 0xc743a580770a0a 0x543b78119072e))))) (q (q (q (q (w 0x4641cb86f880ef 0x51a03ec0150a0a 0x314a041c06b0372 0x2a411a818b0042) (w 0x94c0cb808314a2 0x141403e8493091a 0x543b78119072e 0xe5c0a1407d80ee)) (q (w 0x1022041c0150232 0xf1c03180858036 0x1dc0418015031a 0x18c00d8ece8107) (w 0x3e40328077078e 0xe5c08c8aaf0e86 0x543a5852d0ede 0x1dc1e380848037))) (q (q (w 0x1947118063002a 0x18e00a8119072e 0x16844438eb50ce9 0xe5c5578063098a) (w 0x6c2b7818b00fa 0x1dc00a81190ede 0x2ec412980388037 0x6c03b8347072e)) (q (w 0x56c239401b802a 0x840cb8bb10866 0x2abc04185a50036 0xe5c00a81190ede) (w 0xec439783b6802b 0x1cac1da401b85a6 0x13b425540398e66 0x1b6c2f8406380e2)))) (q (q (q (w 0x1e32032c80b1a46 0x1c0224077861e 0x18f433a87490702 0x4b400a854d072e) (w 0x16c40e04007832e 0x1f628780c4808b 0x1682031c6a900c5 0x20e2b585670b92)) (q (w 0x24fa042c28f0c65 0x17941d04099835a 0x24ba052c5170ae6 0x1b2423e40c5875a) (w 0x29540c485a08193 0x2502069c1cb04b6 0x3e62bb88d30b9e 0x186a088c13d0f15))) (q (q (w 0x102209cc92f0986 0x5040834143879e 0x51e10b8dae820f 0x152a0a9cce700ed) (w 0x179413b830f09d2 0x2840bd41838bba 0xd820c4c1e3033e 0x70649781b9867e)) (q (w 0x1dfc3c086d305d9 0x78e73d878e83bf 0x2d3466c8a230d6d 0x7047a281df03c6) (w 0x82e4978139127e 0x1d340f1c52703c5 0x70410581dd067e 0x7064978139127e)))))))) (q (q (q (q (q (q (w 0x1dbc4a481531281 0x24fc0ef81c10ed2 0x25220a9c9330272 0x82e3a881c19ac2) (w 0x15243478439157d 0x1d3431281a7128a 0x12143c7420d867e 0x8440ee83608423)) (q (w 0x834217892f067e 0x24fc3a681531272 0x776497833f0272 0x14741a985e500ed) (w 0x1104389823b0dca 0x83644b86270b2a 0x133c1068cd91289 0x244402d84870912))) (q (q (w 0x119c26188d31e8a 0x1dbc34489410b02 0x35844a481dd025a 0x24bc0a989390416) (w 0x77609c893f03c6 0x10e411b8559012d 0x269c2a482750f22 0x166402d836103ce)) (q (w 0xcfc48884c311a6 0x32847a289450d1e 0x1ce4089877f0f02 0x24fc49781dd0e86) (w 0x25e0a989390272 0x1dac09e8c9503c9 0xf1c1e5877d112e 0x25243b48d370812)))) (q (q (q (w 0x165c0cc8763081e 0x24cc5438935112e 0x32209cc0970692 0xb0c3c487b3094a) (w 0xf1c1e789490ed2 0xc844a440c98226 0x225c1a88b2b1576 0xd245438031126a)) (q (w 0x25140648945065e 0x32609c80971266 0x65439387d70035 0x7243bd8409080e) (w 0xcbc1a880e301d2 0x129473d401b9a6e 0x1df416187890f66 0xf1c1e789490ed2))) (q (q (w 0x32459581f30036 0x2a1c49a88970272 0x6e04b83491266 0xfb462085fd012d) (w 0x1b3447940c991a6 0x18f4756806b0292 0x38e6f0806b872e 0x3cc54f84670a65)) (q (w 0x14c423b847101c6 0x15f41a880270a9a 0x225c3b18949065e 0xd245438031126a) (w 0x540648b2b03e6 0x38e04b893311a6 0x1d2c1a2860b10e1 0x1c42d5827f00d6))))) (q (q (q (q (w 0x1d8c4a480e31272 0x234c0648935112e 0xc4a035c933012e 0x119c54f80e39056) (w 0x251411783d91272 0x25c0188935112e 0x9c4888015072e 0x1d8c4a4877d00d6)) (q (w 0x324595857d06a2 0x24cc5438935112e 0x5404b832f0692 0x6e488801b11a6) (w 0x1a0c00383250a9d 0x126407780e2800f 0x11c429b834f17ae 0x2a1c49a88971272))) (q (q (w 0x25c19783491266 0x244430d80150a9a 0x1ae4a2801b127e 0x21c412980cb09bd) (w 0x23cc0f38af10522 0x105c566803b1656 0x251403580710d4e 0x25c0d68949072e)) (q (w 0x186c00a854d1266 0x1ae00d893f1222 0x81a064c4db0c85 0x1dec3bc86d90886) (w 0x126431387e10e6e 0xd3c0f381f30b8e 0x24d444b8071000e 0xcbc28b849d0062)))) (q (q (q (w 0x186c00a8577012e 0x1a3c2ef8550800f 0x1ac003893908e2 0x252400a854d0aee) (w 0x6c49f81ad0c36 0xc41a48897150e 0x1e4888933012e 0xcc4199802b06f1)) (q (w 0x6e1a78e511c3a 0x19a433682df0491 0xc62858dfe8057 0x25c00382f11265) (w 0x1ae6b78726800f 0x25c26c81130221 0x372003c007128a 0x269c2a487910966))) (q (q (w 0x44c00388f303be 0x328439c87430e8a 0x1e3204bc77f0f02 0x167406940cb851e) (w 0x25c3c640d38a4a 0x1c062893f027a 0x3764a88006812f 0x25c07b81191501)) (q (w 0x6bc09e841e81c7 0xb9c34b40e9800e 0x1c09e841d083e 0x242098a8081df) (w 0x634689841b083e 0x3bc1c080f70256 0x14c407488d301da 0xbac4a4892f012e)))))) (q (q (q (q (w 0x6ac18a4009800e 0x2600488f281d3 0x22088c55f0839 0xc5421240dd81ba) (w 0x4ac3e480068257 0x1c06e813987d6 0x54e0d988f28293 0x3740a480070cee)) (q (w 0x16442c480f881bb 0x3e604b80070ae2 0xa3c20f80e90839 0xa3c09540e9800e) (w 0x3a41f483eb0ce6 0x1a095c00701d3 0x1c33b81530272 0x94c34e88f28273))) (q (q (w 0x2e3c195838304f6 0x1c4888069125e 0x3e406e81e7012e 0x52609c876f1032) (w 0xe0c497832b171d 0x79c04b80071156 0x220a9c0f901ba 0x11a20d5c13901f2)) (q (w 0x2514313866d0616 0x2cc16881ab028e 0x54c11b809f04e6 0xff40a482650d16) (w 0x3e406e81e7000e 0x1dbc40c854d08ee 0x2eca04fc7530272 0xcfc00440b38b4a)))) (q (q (w 0x1f20a3c0f90272 0xe1412b811f0142 0x27c0e581470706 0x21c401780b311a6) (w 0x3743b7881903b6 0x442017c13901f2 0x351c2f289490f86 0x4e40958097000e)) (q (w 0x22ac07b802f1282 0x252203ec139000e 0x145c3aa8769092e 0x1f40d5409f812e) (w 0xbc4a0812b013e 0x2f81ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,30528955996465790372315142),(1,572010484828979255),(2,1315889624848402183258230679008083862689464324),(3,105565398597676),(4,57430765657771710312284204),(6,19949674379627129561587718),(7,128657491853445),(8,3726625139097782820889),(9,15638241382),(10,100616656592982),(11,128657491853459),(12,128657491853475),(13,257522056647681663110960414726),(16,13423403111),(18,663568504858268763906441035792),(21,5963320608758734235036160794886178),(22,17614238560733868625210678562731171846),(23,7416419880579533824044),(24,118211795779680),(28,54429986816026),(29,14362927207),(30,1026937271796375576),(31,212945636025510547506212257796),(32,163424407381515613989675089924),(33,531481937547378695),(34,628931574336877928096916750433),(35,15369789542),(36,17114718310),(37,9076870068534930620518),(38,1153043564357484640),(39,19607451737810179669983394804158087177),(41,17046937726),(46,7859218300091782922393),(47,9740205143287027277828),(48,207996898847158481117142654980),(49,905332388095271008),(50,20937491106743614853318567857196613652),(52,815242252061605928),(53,89845346061669318563222427261487345090564),(54,1679553),(55,905332389907341457),(57,756688309946753156),(58,900803498022609028),(59,2048096),(60,499958389288804420),(61,423386749323616326),(63,85770430505015),(64,9076843043636752203878),(65,628947896864841301967666069601),(66,7121258460752806936672),(67,229),(69,1031442519617773607),(71,1071984267951915110),(73,1062977070777671843),(74,1823983139865886726),(75,100616857354284),(76,954857687525892140),(78,923333042776555660),(80,15638012006),(82,4990047234985534171455083749498965),(83,5704785945),(84,11678236816),(86,436900846807162893),(87,1153038616085397600),(88,2109620689871344523598971118075908),(91,833265448208531510),(92,436900847076179985),(93,328789163828871193),(95,74357498213433238438592567),(98,869295344939597868),(99,10779734354274032176319467837779868041422905065476),(100,3837377684776262672452),(101,16778797152),(104,15369511014),(105,628947896938628286511726772321),(107,864790645533081752),(110,6789226072425930358828),(113,55314702616464405467766828),(115,869294244355055656),(116,7121271975400180547628),(117,257522056795314166892698214405),(119,470472832268429819337064751148),(121,207993875130454222513822023684),(124,100616857395244),(126,1315882817539224526187935760129796420176756740),(128,215421515808933400127878594564),(130,3726679202636424093732),(131,968384432145981542),(132,297273313225777158),(133,10256632915856673923090),(134,688330328327437770552456183826),(135,100617462063273),(137,2056421),(141,945856537733341331),(144,77378373718300618474578066),(145,128108474212454),(147,1004350551364132889),(148,130306759360596),(150,16577388646),(153,163421989087109479419942584324),(154,864790645600100416),(155,454896551404675117),(156,860288696179851308),(158,2105397),(160,128106594902118),(161,69823350931488),(166,6678464537692285845544),(171,6715321991544792301708),(172,65289927305007551975702583),(173,15637749862),(174,382838957232463877),(177,16577650790),(178,15089873537195483340806),(179,17114783846),(180,140750441865369),(183,571991241227755547),(184,9076770979995400216723),(189,8560307181928007909478),(192,954862637073203254),(193,959377230072111191),(194,14966546578),(195,16845021249),(196,968384433085505638),(199,69218825335588534968811560),(203,100616656707686),(206,572010484829167638),(207,15235047526),(208,16779092141),(209,35666780062882019517390879),(211,9224480048271284650086),(212,95668317397088),(214,116556756066369),(216,1153050712794071142),(218,16040452198),(219,1031441426146468004),(220,12282405028),(221,106113677860960),(222,106113677795424),(223,5940563246247708852321),(224,11543756844),(225,7084274890716094791777),(228,36874672761231983685869574),(229,118210990497894),(230,463922444504834121),(233,954846692409614360),(234,9445669824975655346272),(236,8707917141872414662796),(237,9076653869361651818659),(239,16846069961),(244,56627869065251),(251,3837138964855463813125),(255,3837377684775725506565),(256,17181745353),(260,15369412777),(265,117112149655684),(266,828762398336139316),(276,999917329072070758),(281,861635587262143584295285522464),(284,12953510041),(289,101167217803411),(292,10846928735012546469922),(293,7379521881134630510695),(294,140203101831270),(296,131404995551334),(298,8560118008751278063718),(300,17114808429),(302,1031442525658071142),(303,819750800968704162),(304,70125667499472766603804774),(305,64875347238950),(307,360328107062009881),(308,1031441426146426982),(309,4686004479955556556838),(310,396351403905458196),(312,973056536625236998775969464324),(315,119311307448416),(319,631404734627479937963344273461),(321,4353679326865300561939),(322,15369715859),(327,17248559200),(331,127558718234797),(336,2251609940123301666887350513639463),(337,495452590638030889),(338,14462634679850527547410),(340,128654337392785),(350,141304358510688),(351,130307833151588),(353,17249067104),(354,137453584777280),(355,16779092173),(356,7416419876731041906841),(357,77077470577609399957078118),(358,46732801245209),(364,109962437927015),(365,38385830035749170642616326),(366,1071984266945257574),(369,4058562945784431878182),(373,140200686059703),(374,16846069956),(376,55529699713065),(377,10847144907794861588519),(378,609136625364764877852272533606),(379,2089069),(385,7859258825890554134660),(388,71335183677961896250147016),(391,2105440),(395,2089086),(399,8523595831),(400,2089189),(403,1053962173263904895),(404,125909249466537),(411,9408902454660233035878),(421,3726571101399275610120),(422,2435262980845518135302),(425,4353895523839958990921),(428,819752450236145829),(436,250093207523047761877972361222),(438,34088551759894),(441,1026878443696259113),(443,1062949029472870533),(447,9224389965831564861542),(448,855785096552431766),(452,128657491853468),(453,129755258454080),(465,1153061709117907046),(467,15369535590),(468,69823350808617),(470,12953510069),(471,138002400739352),(476,15839461589),(482,10883876259756947587076),(486,17114316902),(491,9224480046622352777363),(493,129757741351014),(494,64874877280281),(497,968391031362732128),(498,129207046316134),(502,119311307055200),(503,9076816006643677257830),(504,114912724066400),(506,77380661420849018107584608),(507,633902378359595185476606435430),(508,14027432032),(509,9408807860375689306208),(511,101167217877148),(514,725115278295793712),(522,15839273056),(524,8781695138458540515430),(529,2048763556935944383391690479837190),(531,89070240825411),(534,16845996188),(536,108312768168068),(537,109412279795844),(538,116009349562500),(539,124805442584708),(543,1053962173263970376),(546,125906229502054),(548,11953868503918762827780),(549,12148088995),(551,8707894637617837539461),(552,8191322758109136601190),(553,38387490386848587113291808),(558,77078245480459432440274966),(559,1026932878649892996),(564,179226167279687),(565,1472735358306844738),(566,179227241136199),(567,15571132469),(583,117112082866375),(584,8560226105037402456160),(587,4686004472810408919062),(588,46733271146515),(592,3984965150914137309189),(594,140202699612256),(599,55617339782617703767531593),(600,7084369478954398359704),(601,125357748953229),(603,1824016129241743426),(604,3837386664484639416328),(605,112710814679172),(608,3726571092053426774041),(609,12282405017),(611,129203489095812),(613,125908377215078),(616,129205569658982),(617,130307833151644),(620,15906676780),(626,1031440876592234598),(628,14027399264),(629,114912455172192),(630,119310501748832),(631,9445701350173046521952),(632,140752119824468),(633,2089196),(634,3984960646213118894125),(638,18445188629502782599727253331441336326),(640,101553347939365898644881424),(641,29017208385589903601303558),(643,8449577170191993077862),(644,141301808111712),(645,119311441764448),(646,8560194579840010862688),(648,16779149408),(649,941364485729419361),(653,35667370430758769427734575),(654,32039744327097051387052036),(657,14942268070955837972498),(661,631424986976054345316255056024),(666,2097252),(671,1108014716520284262),(672,1153040265822601312),(675,572022030372397118),(677,1153043564894748768),(682,1148545463496261734),(689,53330676514847),(690,8449505101601697841284),(694,571991241563414563),(700,7896071203610115440665),(701,977382834502312076),(705,77380660758732454326886425),(706,15369273446),(711,9408825884121054503059),(714,463926292795432998),(717,1153043564894355552),(720,1144036915529629793),(721,977398780306587745),(723,977398781111894113),(724,977397680794959969),(727,125907236135081),(729,1148542162075721830),(730,138003005120608),(731,8523726903),(738,235228555994759613458237407236),(748,68915856024422285364953133),(758,824258248080457768),(759,584378428746742609997659922589),(761,12913288357382577635358),(762,9076766468696171503718),(764,3800452665933491224649),(765,463922444504809545),(769,1062975417483559014),(770,9445795925764081000544),(771,1876064),(775,729666712316706905),(776,7822122132361630359602),(783,941364485729673313),(784,21762362033678585266511876),(785,163424709612943488351884935172),(792,38385829990702727129333764),(793,9445602259984987791520),(796,47833118335001),(797,1017922379719188582),(800,1783450743219552262),(808,729663412842258497),(810,1416241617112200621566693666721034888383152134),(812,729663412841750553),(813,38387896309796549945917471),(815,12214337590),(818,3837251552646923583513),(824,1783483732595408962),(825,106114550341728),(826,140200551833744),(827,106115691372688),(828,70125667436400930001584260),(829,1153027619761332384),(834,486445391383535689),(835,108314177724548),(838,160627900459416695916788569122126245863430),(841,1751925545827958790),(844,950359038520238226),(845,1765436344710070278),(847,106114751733918),(848,117108861190276),(859,108312969625746),(863,1841997538375368710),(869,8560262138234951311496),(872,125909249663177),(873,1053962173867958469),(876,1837526928123854914),(877,1769972933713297474),(879,6778429485),(883,15571132609),(886,1648386740300103726),(887,1806001730732261442),(890,118211795820740),(891,486444290798067748),(893,9445881518899972260015),(894,1053962173263577112),(895,1794241),(898,1751958535203815490),(900,32040076413534074370097218),(905,4353927053985891147849),(907,262470491963644309505084358662),(911,14610393299268996825094),(914,22971287808249521384767492),(916,828750302635278345),(922,7933059333877948137574),(925,163424709428498568361369796612),(935,15053020599040051159106),(940,262473817026188621641226010630),(941,4685909892270431715390),(944,105565197140029),(949,14811038588914364519153670),(950,2576128490155725788161253572739078),(961,262470491963644302907209203716),(970,6789217063576871780484),(976,69826371108926),(977,396363500479750149),(980,4685909894469522038815),(986,30829600855720030204313616),(988,16118228248876286919139836039903985670),(999,2028404381750012634529708617285636),(1000,56629211357225),(1001,14499438098204019703812),(1004,14647012050793696116740),(1005,14794586003383372529668),(1008,15089733908562725355524),(1012,15906586724),(1014,3219725),(1015,138002401067072),(1018,15052948535398095282194),(1023,3219733),(1026,130306759114806),(1028,3350807),(1034,292768064666443817),(1035,3837377684774114959405),(1036,9076766462650938220691),(1037,1876161),(1040,3252519),(1042,3350823),(1049,1026937827123331213),(1050,89070240825351),(1053,3252549),(1055,3252551),(1059,2097357),(1060,33551602663466231138893870),(1063,17181114392),(1068,3219805),(1079,900808995714924616),(1080,774708206148550700),(1084,1031441426146500777),(1089,38085258972452033805811718),(1090,1026909785281298532),(1091,89070912028804),(1107,954852191243370580),(1114,122060489269402),(1116,810737003167514676),(1134,729666712316706840),(1135,463924643527991334),(1137,125906363785385),(1150,864780198695960640),(1168,3800484189480675581997),(1192,106115154485412),(1195,101167217844357),(1207,125908377239685),(1218,35738154885168),(1228,1026913084486623269),(1229,14295793843),(1231,549504032503906339),(1233,463926291520135173),(1235,130306423800013),(1238,9445187858441464741908),(1241,108314043498629),(1243,981871040832618636),(1251,125908578640073),(1277,1031443076219551945),(1278,8412580083309285474341),(1282,3579064714899979952159),(1284,4058752127206357917737),(1292,105565935550609),(1293,32989040254996),(1297,1026915284316102803),(1298,3984965149814423920681),(1299,486445391383207977),(1303,436884902144081945),(1305,2089153),(1306,1044961022799421613),(1313,270245118056177705),(1314,99517145055385),(1326,12349513875),(1327,9076770979996407218326),(1328,571992890830938160),(1329,17181958380),(1332,1032256),(1344,64683877601354501627150358),(1345,97318120980524),(1346,3320801259330159706135),(1347,98967589756989),(1348,1130533813900452040),(1349,12147597349),(1352,14698610901),(1353,1053962174069383372),(1360,454899300049461268),(1366,56631627382820),(1369,8412580045369423429668),(1378,1153049061915730089),(1380,101167217877155),(1381,12148121763),(1392,1062975421309165769),(1393,572024229395619902),(1395,14497276117),(1396,130305013612608),(1407,2097381),(1414,8523276310),(1415,141301472034900),(1417,571991241563455530),(1418,3837319124235667931153),(1419,954856040003436596),(1421,499958389490360388),(1422,35738288791561),(1426,14124386227962115924295612256487645190),(1428,59380540940324),(1429,4362510372),(1438,120411020501188),(1439,1125957088226066468),(1446,14698586308),(1452,3800484178484351311913),(1459,3557138473),(1461,436884902143959057),(1462,8560320698774203957381),(1464,328785314464317460),(1469,64874877411369),(1471,35738289020969),(1473,2023653),(1474,572010483352510489),(1479,382835108740366361),(1481,391847256133091353),(1482,1067481769178464308),(1490,31435797948646748888268820),(1503,923334692245373085),(1509,69825901027369),(1514,14430150857),(1515,4362510356),(1517,106115020169380),(1519,17181769957),(1523,14351864145614343290884),(1524,4353868500592994476102),(1533,4353827965997123420182),(1535,8707655931444424056965),(1537,129207985578148),(1539,32989040255012),(1542,83017289097254),(1549,50583374045252),(1554,2048173),(1557,1026915276597567525),(1560,486445941138989091),(1563,58035117806039891999981612),(1565,99517749108869),(1568,16846094549),(1587,486445941139071012),(1595,30528623955072464741277704),(1596,2089210),(1606,8523276326),(1607,3726571092053426774024),(1608,3763523139640452431888),(1617,140750373781548),(1623,3579064713801475137568),(1624,1053962173263904832),(1625,1053962173263806516),(1626,17181343796),(1628,130306759196736),(1630,463895503181217827),(1632,2576128492272046993798200480104454),(1635,4353895527687310065702),(1636,463926291654434857),(1638,2576128492272047016320048250077190),(1643,463926292661215268),(1644,2048229),(1647,69825498636350),(1649,1053962173263822902),(1651,69825498636353),(1659,436884902009765913),(1661,3837125451857222836232),(1662,1925349),(1663,12148048019),(1665,436899197540278292),(1668,1053962173263708200),(1669,572024230804963393),(1671,101167217877125),(1675,302093036734689096261987229717),(1677,69826908004383),(1684,17248010304),(1685,138002400968756),(1686,292768063391211537),(1688,35738154819625),(1691,35738154688537),(1694,15906078820),(1697,531476438982516743),(1699,51682885672982),(1703,2097371),(1704,17181605972),(1711,12953387048),(1712,255),(1719,292766963879583761),(1722,14905257468874591666192),(1723,4686022464116690862106),(1727,572024226576678938),(1731,2109588495269298967992738181750792),(1737,499956736397221924),(1738,549504032302604307),(1740,4501537032622733451283),(1741,481942341511651369),(1747,9224480046622621212819),(1748,69825498636343),(1749,4501537039771236974642),(1752,125906430894124),(1753,32644834507276465109377092),(1755,572024230268117079),(1756,42540468498610612043376402009982492742),(1761,14499438109751106387972),(1770,160627567726412864958653021312499385942020),(1771,572010483352567839),(1772,436884902009823263),(1776,14497259699),(1780,15053110669932885622814),(1781,3726625139097782788121),(1782,436884902143983641),(1786,572022031244836955),(1791,118761685950660),(1795,2097407),(1797,2048233),(1808,2150175607069896720337866078683142),(1811,436884902009708561),(1815,118780098020886115820675078),(1823,436900846807162889),(1826,900805694293991495),(1830,2048205),(1835,4353900032388126613551),(1836,3579064702802667421704),(1838,972878685253345416),(1841,819750800968704165),(1842,3837377677628094578708),(1853,15906586668),(1862,9445881521099733713071),(1867,101167217844387),(1871,4686022498754864070703),(1877,8560118009301034123397),(1886,31435650374687562141933576),(1887,3579082729848782200849),(1888,999917328065290387),(1889,8412674679794598215812),(1894,954868679756455989),(1905,463901001746030614),(1907,7896017181306113237044),(1914,1933505),(1916,3246771085906261729288),(1917,106113409360005),(1920,3579064689608527888401),(1921,572024230804963375),(1923,117111143178404),(1924,2097387),(1926,15839436996),(1928,31435797948646747076239365),(1930,918828892520923268),(1939,35666558697448435058401305),(1941,1026937274548166740),(1943,1026919682362122292),(1947,486445391383273517),(1949,55529699713069),(1951,100617462030500),(1953,12349530293),(1954,12282405033),(1966,16778248256),(1968,1053968221517553861),(1970,125357748199465),(1972,1053962173935091798),(1974,1053967671761666148),(1978,14430150809),(1982,9445795942808658911377),(1983,7084364968756828586048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2448026 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc1c080ef11e5 0xbe00380c50272 0x4b43b784af1281 0x23ca03ec02f1272) (w 0xeb4003822d1df6 0x1c33b80f901ba 0x16a40108082813f 0x250404f8239032e)) (q (w 0xf1c1f581d715c6 0x25c2988385070e 0x1e4c01780f901ba 0x20e003807d0eee) (w 0x244a28223013d 0xd1449788710002 0x225c041833f068e 0x3e406e81e7012e))) (q (q (w 0x25a004c02f1272 0x4745404083859a 0x234c041892f00d2 0x25c00382650472) (w 0x3dc07c80dd03ce 0x364c34d40698012 0x346c4698b711c5e 0x1a540e280e30f3a)) (q (w 0x1ddc0348911013e 0x225c1e386770156 0x79c04b8007126a 0xbc49c80f901ba) (w 0x27e00480f70ea2 0x21c4497822b1289 0x234c40c80830846 0x24440ce80e31282)))) (q (q (q (w 0x79c04b889700d2 0x2407b802f1272 0x3e406e809f03b6 0x1a54332400980fa) (w 0x241758948805f 0x2600380e9000e 0x2bfc4a28c2b1359 0x234c07683931222)) (q (w 0x1c1c6892f072a 0x1c3e480970012 0x2619c8282800f 0x7e00f802704e9) (w 0x234a034c0e50161 0x142c1f689410b06 0x151203ec0071262 0x16044a085250ae2))) (q (q (w 0x25e09e8afe8107 0x1e4204fc9b308bd 0xfb41878a911cf6 0x24c46b089491b52) (w 0x2c67ba8941000e 0x37c43881e10499 0x174429580210596 0x11dc2d185ff0ece)) (q (w 0x149c22d80070162 0xaf43d940b38f0a 0x2e4c31c83c71266 0x129419a80071262) (w 0x2a4428589410f0a 0x1c49880b111a6 0x59c161807c818b 0x1f654880b3018a))))) (q (q (q (q (w 0x24c2059ca331265 0x188a062c0071726 0x2c5424381cf00a2 0x15bc0a584651aee) (w 0x22c16f85dd0ba2 0x32343ce879f01ee 0x1ddc3ab893506e2 0x24c41ef80c51282)) (q (w 0x1461958745000e 0x44c3a6864d0f1d 0x2c4469808300a2 0x1f44a485270872) (w 0x1522028cf611706 0xf7c06289410a4a 0x14419a83211292 0x1c49880b111a6))) (q (q (w 0x2c34059894880a3 0x1c49881030c72 0x15c3338c9080fb 0x1e4666848b0906) (w 0x152202bc2df0d1e 0x142c02b808b8872 0x32342db831f02b2 0x25042928d611292)) (q (w 0x24d444b83dd00fa 0x1444a2808308ee 0x24c405888d30eae 0x269c04f4083800e) (w 0x2640e0409f8a92 0x16d408988328133 0x29c01e40b38e86 0x5e40058154818b)))) (q (q (q (w 0x13240b0815f08be 0x152404184b3097e 0x2e5ea85251272 0x234c005807d1281) (w 0x8840db400b8162 0x36c402883a51272 0x24bc058800b19fa 0x264084800707fa)) (q (w 0x24c449a889711e6 0xe7402e4007800e 0xa401181308017 0x17a40bb40238892) (w 0x36aa014c0ff02de 0x142c2a240518d62 0x58c069405d8a4a 0x1f2428680ae80fb))) (q (q (w 0x1f6548807c8107 0x39ea02bc43900ad 0x2663c8878d0f02 0xa60c883e70051) (w 0x24cc058c7c90131 0x269c3c84007800e 0x5c00786a081a7 0x1e0406980dd8032)) (q (w 0xa3c06587430efe 0x263436f800681a7 0x584284879081bf 0x253462080b3013e) (w 0x1d143a1811301be 0x14240b040b388ee 0x14a434c836081bf 0x1da071c5491336)))))) (q (q (q (q (q (w 0x2fa059c0d30166 0x56c02980d38eee 0x15bc50c8021079a 0x55c0bc81c3030a) (w 0xd42d1816102be 0x1d2c6f083430d42 0x112c23b87490e7e 0x3967a28965026a)) (q (w 0x1ce43b880bf1321 0x1e3c2798aad0e82 0xa244c68529013e 0xd740f382211efe) (w 0x3d144b280e506c2 0x26da05fc43908ee 0x1e0418184e31446 0xdc3a187ef0226))) (q (q (w 0x1384327845e81cb 0x39601b80e50f1e 0x1a8401a857b01ad 0xd846f083410686) (w 0x11dc05f80e506c6 0x1d0c16240358166 0xd601a8b4d0a92 0x253404b86df1319)) (q (w 0x1e3201ac007006a 0x2ce57f87911512 0x152414280190869 0x2fe4b78cfd169a) (w 0x11dc059c7c90165 0xd043504035806a 0x3d84327815106c2 0xb1c4b780bf1e2a)))) (q (q (q (w 0x2fe089878f19fa 0x3964c387c91aa1 0x1d0c7264035806a 0x4f44a640e98a92) (w 0x39422680e881db 0x26246d48a6881d3 0x1adc5a640ef97aa 0x382c3808cb905ba)) (q (w 0x3d141b085d91446 0x1ae40778965067e 0x3a400387ef0f1e 0x2fe3e480e5017e) (w 0xc3c05f87c901d9 0x2fc0ef878c817f 0x2cc4c040bf81ca 0xd60728035017e))) (q (q (w 0xcda059c1130341 0x1df41e683f70822 0x1c6205fc7bb02ce 0x1240ad83f70d3e) (w 0x1b6a072c3a302ce 0x1bb4441887b0bc6 0x331c33482df1982 0x253a074c6270086)) (q (w 0x10a432382031516 0x103a076c68f0c4e 0x191c077c2bb056a 0x3e6313868f0c86) (w 0x245207fc2e10a35 0xc5c4774111842a 0x4ae79f88d4823f 0x10c34d80ff080d))))) (q (q (q (q (w 0x4e60cd81930ea6 0x248a095c0150255 0x51e49288d11eea 0x2c5c7ba898512e5) (w 0x235c530811e8293 0x47e0a3812b0292 0x2fa2095c5d30a71 0x1484095811f08ce)) (q (w 0x66409c86db0fa6 0x1aec35e80ed01f2 0x8140f882b50576 0x190c0f381f90406) (w 0x1d4c2c980430c8e 0x1db2076c6270d1e 0x176c20580f99d7e 0x21ec43181650dda))) (q (q (w 0x4e636d86ef0db2 0x2814207819b0e49 0x14406c855a8293 0x7c40a480410a3e) (w 0x1aec3598b290582 0x10f421480430272 0x2fa407684410876 0x189c233866905be)) (q (w 0x1d4c34785930b2a 0x156c0b983528293 0x208c28f809502a3 0xb7c021802b0082) (w 0x54e3a984670cd2 0x370c0aac51f00a1 0x2814016869b0fa6 0xb7c5f4804302a6)))) (q (q (q (w 0x1d4c2c984670cd2 0x218c0b28232805b 0x1aec37786d91c42 0xc1401681c71652) (w 0x10f421480430292 0x2fa407684410876 0x189c233866905be 0x1d4c34785930b2a)) (q (w 0xadc1598b28805b 0x176c229875a8293 0x21ec43181650dda 0x55e36d86ef0db2) (w 0x28141b58b6b0d35 0x157428f87d30082 0x119c2c987530bf2 0xd9c0aa87d88083))) (q (q (w 0x66c2ed840d10c2 0x207c34d82491d7e 0x54a0aac2df0b26 0x147c75f80510672) (w 0x55442c87d30bb6 0xb40a480410bce 0x1aec59481f10882 0x2fa42ca82df02ae)) (q (w 0x10f421d84670cd2 0x189c02180ed0852 0x366c3a9868f0b26 0x10f4214804302ae) (w 0xb7c5f480ed0876 0x165431384670cd2 0xb63a9868f0b26 0x1bb42ed87a90e2d))))))) (q (q (q (q (q (q (w 0x4e443d8863060a 0x1022020c6db0dde 0x11e430b813982ea 0x164c0c98dd90056) (w 0x38fc05e41538ea6 0xc140cd815589fe 0x54c2f9869b015a 0x164c021881f10ce)) (q (w 0x36c02840ad8ea6 0x11e40158dc304e2 0x1854309840302a7 0x190443688210be6) (w 0x10a43e986e50d7e 0x18520abcebf0086 0x940ab81930272 0x1fb442c85db1d7e))) (q (q (w 0x110459481f1015a 0x10435986e5005a 0x3b4214843d0876 0x1d4c34786270086) (w 0x10c02086bb0b26 0x10a421d843d0c4e 0x1d4c347859301da 0x5d435f8de8804b)) (q (w 0x184a020c615081a 0x21b441085f302a6 0x10040c981650c82 0x1f4c2ed8ebf0082) (w 0x1b94214804310b2 0x64c0cd869a8083 0x185c23c802a815b 0x55209cc17507a6)))) (q (q (q (w 0x103409c869b0be6 0x10440f8867015a 0x1b9459481f10572 0x110431380430d76) (w 0x164c21d80250292 0x10f401687530d1e 0x176c07c404181da 0x2b443186ed081a)) (q (w 0x10436d86ef10f6 0x189c02180250292 0x3b4214843b087a 0x963a9868f0b26) (w 0x13fc020c5bb0c2d 0x1c7c37640f99d7e 0x744663415390fa 0x16fc2de84790e6e))) (q (q (w 0x178c09c86150c2e 0x1d4c34785930c4e 0x331c0e8802a82ab 0x185c2de84790e6e) (w 0x1e643cb83d50c2a 0x54c41081551106 0x3e425a86270086 0x3e62c987530d1e)) (q (w 0x3e420681490811 0x1dd468540f981da 0x66c44181538bc2 0x9425a80f90326) (w 0x1d4c34786270086 0x64c1d48882804b 0x16424080e90c2e 0xc041398c8f0cce))))) (q (q (q (q (w 0x10c01281f91b36 0x189c34787530b26 0x96076843b0852 0x184a02cc5e11be9) (w 0x922074c5c30b7e 0x184a07cc1d11b86 0x37a20aac5c10b7a 0x1864309819302ca)) (q (w 0x3a436d87730bb6 0x33dc08f40e990b2 0x2ca415882ad03ce 0x1b6c35d86b509ea) (w 0x110407c873702aa 0x3a423d834b0cd6 0xb4012866908f2 0x3b4214843d0876))) (q (q (w 0x1d4c34786270086 0x396408f40f98b26 0x2ca415882ad03ce 0x1aec35a8aa1023f) (w 0x148c36d80d501b6 0x1ad206dc62702aa 0x47e31386bb023e 0x1902020c0410c31)) (q (w 0x1b6402081930336 0x1f4c19980d9023e 0x209406d873703a2 0x3a407c88231042) (w 0x10ec21e84290086 0x11e4335802d0882 0x94334847b0696 0x1a3c2c980ed0c4e)))) (q (q (q (w 0xc1434d40db8ea6 0x3a6056840f1bb2 0x103405e81390d35 0x92407481490572) (w 0x1bbc35d8b2903e2 0x186402085db10c6 0xd2c06d881f015a 0x19a4335847908f6)) (q (w 0x1d4c2c98043004a 0x10f421486270d1e 0x252a012c0ed0876 0x10646b8111073a) (w 0x2f647280e311a9 0xdbc06c8dc30549 0x54020824706da 0x51c20383c3017a))) (q (q (w 0x24422084290086 0x189c07f840d0332 0x10f4016802505fa 0x1d4c34780ed0872) (w 0x7e411f8272805b 0x1a3c01282fd005a 0x19ac37285f2804b 0x2ca40f882490b2a)) (q (w 0x1afc43687170d76 0x1d4c02186411042 0x1b6a016c6270d1e 0x381a020c6bb0d7a) (w 0xc3c6a840918586 0x14740a88502817b 0x190c24180790d7a 0x1d4c34780430cd2)))))) (q (q (q (q (q (w 0x9423385810c4e 0x189c33482df03e2 0x1654233868f0ea6 0x119c2c0868f162a) (w 0x14d203cc9a3155a 0x3c3206cc98d0f92 0x243a06dc6b90872 0x5341b140e980a6)) (q (w 0x3b61328e9714ba 0xe6c0dd828f083d 0x26246d4899081f3 0x1b1c5ca411192ca) (w 0x119c6dc81cc823f 0x2e434d41398ebe 0xf7c58940b99e06 0x7e45564147866a))) (q (q (w 0x257c347895282a3 0x13a4161854a82ab 0x5962f381a282af 0x27720b7c21d000d) (w 0x10da0bbc8e7014e 0x9744e14185833e 0x23a0c8c9ed13ee 0x26fc4f481cb0092)) (q (w 0x12634a8681049a 0x6400780170865 0x68e27481d48343 0x6420d5c6810dcd) (w 0x1b8c34a80490b6e 0x1a444f481cb011e 0x1a0412081ab1eca 0x72c4f441ab846e)))) (q (q (q (w 0x1f20d9c6911eca 0x29c79583e30b3a 0x21c7b2898d13d2 0x6ac348804904ca) (w 0x2a203ec2370482 0x221408b80670d96 0x5c4130819f036a 0x16940b1817b011e)) (q (w 0x3d9447589e90366 0x1592033c6910d02 0x2bfc09e895307ae 0x44c2c283a7006e) (w 0x11c0b1825d0102 0x28d45bf8006822f 0x4f44c4895b07aa 0x11c08b8bdf0f92))) (q (q (w 0x1240c8807d00ce 0x1a543408241046e 0x36a407440498d22 0x1a042aa8049061e) (w 0x2bfc1208047046e 0x15543a08c7880cf 0x1f63408241046e 0x1da0b8c0c51e55)) (q (w 0x19c03e89f71b52 0x5c42da80490d22 0x27dc6d48f6504ca 0x124348806700fa) (w 0x23ac0938f2a82e3 0x13a40d180af009a 0x26342488da9051e 0x27dc6d484e902e2))))) (q (q (q (q (w 0x1240338f6500fa 0x90413286810d22 0x19e13b8ec28093 0x1a03ecac9000d) (w 0xef416d4127984a 0x22406f83b882e3 0x74c1d788cf0f22 0xbe420240df80ee)) (q (w 0xc3c1fc871d009a 0xebc06f8007077e 0x1e74371879f0bba 0x1dc3a883cf0ee2) (w 0x1de03b83af0daa 0x58404e82a90385 0x237425880890236 0x1d143a1877f075e))) (q (q (w 0x2b2c36b878f06ee 0x1c1de88d5119e 0xc9a04ec07707fa 0x27206fc6c70daa) (w 0x20cc0b0409d877e 0x239c0c6852517aa 0x21c4678cdf0812 0x74c03b809d079e)) (q (w 0x8ac0918b6c80ef 0x46e1138006813b 0x6a091c0a10831 0x1a0c01282030786) (w 0x64618787908037 0x213a0cfc6a50611 0x28424841a3861e 0x1f2442741ab89d2)))) (q (q (q (w 0x6de03b88d88367 0x32343ce823707dd 0x8dc371826a8383 0x72c0b180810832) (w 0x7c00480f28103 0x25604a8d74839b 0x1d9c52f89fb0041 0x26320e7c59f0a4a)) (q (w 0x28241518a330792 0x2f2c4fb41d18d16 0x2bfa0e8c2a303a2 0xf245e581d11a52) (w 0x1e3a0e8c68b1412 0x2b820e9c1130fd2 0x75631f898115d2 0x40e4678103120d))) (q (q (w 0x243c1208c8d00a5 0x3d72029c241191a 0x1f443be8241191a 0x3fc171405380a6) (w 0x3fe6c982fb047e 0x1a0edc05519f5 0xc6c00341dd8432 0x78e112800683c3)) (q (w 0x1a0f2c6d7000d 0x1b840034207859e 0x22604480068417 0x8c20ecc1d9000d) (w 0x2b14003420d8556 0x85656580068423 0x2a1a10cc5ef000d 0x43c003421b8556)))))))) (q (q (q (q (q (q (q (w 0x87614b8006821f 0x1a111cc3b000d 0x21e4003422597fe 0x8b62d78006844f) (w 0x27f2117c4b1000d 0xaac51142318556 0x8d65df80068467 0x1a11ec445000d)) (q (w 0xffc00342499a1e 0x1e0598006849b 0x84a01ac2ab0069 0x78c35040b383c6) (w 0x196446e41e38686 0xd82127c017001e 0x1524059c2150166 0x111c07542539336))) (q (q (w 0x93e00c824e81d7 0x13a12bc3410d6d 0x187c38d404f818e 0x2ec16a8094818f) (w 0x21da04ac4ff005e 0x32f400286c1096e 0x7b428c8ba509ae 0x345c618833b0476)) (q (w 0x1631381ff133e 0x39c47a86df0161 0x1e4436a842c8177 0x1842073c7c90f1a) (w 0xf0419785310472 0x55e276815683db 0x18bc3168b2500c9 0x17ec09c8bfb02e6)))) (q (q (q (w 0x223c47f8e450496 0x1da40c3875311f6 0x145c2bb890f0586 0x29c46788f7002a) (w 0xec03180e711f2 0x29c46780150a9a 0x23e429881ad11ee 0x1da41fa406581ce)) (q (w 0x6a41f98e8c83ff 0xfc42a041a98ed2 0x1bec3d984a50712 0x8e6161876907e6) (w 0x8e405484eb0a81 0x29c46784ed0352 0x6b448782c303fe 0x39c47c81870a62))) (q (q (w 0x18bc59283508353 0x2fec0b981ff8e66 0x145c72285fb0272 0x842c683fb120e) (w 0x23c434581a911fe 0x23ec44782c300ca 0x61c05388cf0ea6 0x6b448788f70ed2)) (q (w 0x19607388f90a62 0x4e45fd85e703fd 0x223c28b8e450bf6 0x61c053875311f6) (w 0x6b448788f70ed2 0x162407388f90a62 0x4e647f868900ca 0x5ce0f58331069d))))) (q (q (q (q (w 0x223c1a785630f71 0x23e424c832f11f6 0x5447841a981ce 0x29c46781390352) (w 0x19447b80e711f2 0xbfc25c4139827a 0x10240ba85008353 0x17c0d480ad0d36)) (q (w 0x2f9c3e988570fca 0x1a2c71381730fb2 0x1a6a02fc589014e 0x103c20482d702ca) (w 0x1bc0544165911e 0x306c21c813f022a 0x42c1688d470c1a 0x5940c68193015a))) (q (q (w 0x1c41cb87531006 0x542a6803b0a2e 0x4e423b805f11e2 0x126403285890f46) (w 0x233c47b888f11f6 0xee07388f9014e 0x242c44384d9089d 0x79c0f781f304fe)) (q (w 0x1c40e28331069e 0x42c33a845c822b 0x201c01d808d0156 0x5408a87db0fa6) (w 0x4e423b805f11e2 0x126403285890f46 0x29c46788fb111e 0x243c47b8769030e)))) (q (q (q (w 0x39c47c8531035a 0x111c0788d028077 0x2ca455680cd0082 0x884107890b029a) (w 0x23d405388fb03ce 0x1ffc07388f90b12 0x130c47a404184ca 0x29c46788f70076)) (q (w 0x1e2a01dc0e711f2 0x6b448782c3030e 0x17e07388f90a62 0x1a14252815711fd) (w 0x1b1c36a8d3d0712 0x6b448780a7119e 0x1ae407388f90a62 0x2484485405f80be))) (q (q (w 0xa3416486a511fe 0x91c056876b0082 0xec6ec888f046e 0xbe402f819b04ca) (w 0x29c46788f5073a 0x3413180e711f2 0x23ec4478409080e 0x39c47c803b0ea6)) (q (w 0x23e41e4803a8083 0x23c2020c04101ce 0xec020805f8fa2 0x23e201dc0e711f2) (w 0x221a020c0e700be 0xe441118a5d00fa 0x23e41df8761067e 0x29c467804111ee)))))) (q (q (q (q (q (w 0x10601d80e711f2 0xe7412182490f29 0xefc3b0805f83ba 0x29c467803b0082) (w 0x49a01dc0e711f2 0x35844874041877e 0x23e2032c531035a 0x23d2046c065075a)) (q (w 0x23e4058808d03da 0xf14179408d80ca 0x290c0ae84990532 0xf0464681470ada) (w 0xf7c01d88fb111e 0x6fc0d540a7866a 0x1074061807502fa 0xe6475582930c66))) (q (q (w 0x23c405d815b0646 0x2b6068890b0f92 0x3ec0ed8f110e75 0x7e4348859107ba) (w 0x13f465788488177 0x162468d85470b6e 0xf7c3a8818d0376 0xbe439482788187)) (q (w 0x233c1cd80c3084a 0x2dec0fc8d9b0176 0x3dc11b80ad0d22 0x23ec4478b0d191a) (w 0x34448587c90ea2 0x23447b80a711ea 0x23e46b0890f0162 0x69a01dc03b00ca)))) (q (q (q (w 0x79407240658a5a 0x1fc483408d827a 0x29e0b38163121e 0x1c408385f50cf1) (w 0x3d0c47b40ad8282 0x23e41df88150792 0x2ee12680ed11e2 0x241c57185b50a21)) (q (w 0x177401d89050452 0x172061c7510f3e 0xf2431c8907145e 0x233c01d8905077e) (w 0x1761c788f7073a 0xf1c1e783cd121d 0x17447883bf102a 0x243a02ec8f90176))) (q (q (w 0x8bc05f874901a6 0x79405d839d02b6 0x29e47b80a700ba 0x30c292859f02b1) (w 0x243c6d48777120e 0x2641e487bb061e 0x1d5c0f2803b120a 0x2ec47c8365074a)) (q (w 0x94a05fc26500ba 0x233c0f3802f00ae 0x23dc19f839106c2 0x242c47d888f017e) (w 0x346c3cf879d047a 0x23fc2c98ce70ea2 0x243c1e787770186 0x2ec0f288f90f76))))) (q (q (q (q (w 0xec4828099061e 0x17b4053405780ba 0x15e02e805711e2 0x1763bb83cf0391) (w 0x13641ed40a782e2 0x15c47a82651332 0x1d0404640bb83ce 0x233c02e890f0b66)) (q (w 0x56c0f0828d072e 0x23d447d888f032e 0x23c40f388f900ae 0x223c084405d8176) (w 0x15c47a808d91f6 0x2cac02e88f711f2 0x17602b88f511f2 0x180a05dcb2b11e9))) (q (q (w 0x7d447881e71a7a 0x23e405d82031216 0x15e02b88f500ba 0x19043fe80f504d9) (w 0x37b40fb87d917ce 0x130c467859703b6 0x221c11f823b019a 0x79c10b822b04e6)) (q (w 0x181c01d88fb111e 0x15c345809711ea 0xd8447c88f10602 0x25c47a833f11c6) (w 0x154170804e80bb 0x37b40fb8d8700b6 0x1a2c18081d10482 0x6642cb820911e2)))) (q (q (q (w 0x15c3a988fb111e 0x23e404b88f50c0e 0x15a027c05d11ee 0x17447b88f90fa2) (w 0x23c41108a4480ab 0x23d402788cf00aa 0x1a9410e404f812e 0x23447c4055809e)) (q (w 0x241a02ec05511ea 0x1f3c0e388df0b1e 0x2cac0538027121e 0x18dc21b80cd17ae) (w 0x194c7b0845b0c4a 0x300c11688ff0042 0x223c11384d90d4a 0x241431f805711f6))) (q (q (w 0x5bc13288f90076 0x23dc02a88f5009e 0x35bc311402180ba 0xf440f581fb039a) (w 0x301c120800d1dc6 0x3634587531436 0x1aa013c119039d 0x7ec0f58d311a6e)) (q (w 0x16042ad40559656 0x1763a988ff1c8a 0x241c02e85ab138d 0x3cc01380cf01aa) (w 0x7ec4878055119e 0x2f5c59580a703d6 0x23ec447800d11ee 0x23c401d890500ae))))))) (q (q (q (q (q (q (w 0x23e41de88f90042 0x14c0dc88f6801b 0x23c400688f50236 0x3602780570042) (w 0x79405384f3121d 0x23d447c88fb111e 0x23c43e888f68043 0x23e402b805f0986)) (q (w 0x22c55640278042 0x242c19f836103ce 0xec4828057001a 0x3d4098404f8042) (w 0x188c5f38b1d0ffa 0x3ec72b8245003a 0xdc4206836f110e 0x8bc19a83c90686))) (q (q (w 0x1d4c47d888f11ee 0x3448586270d06 0xec10a834900ae 0x233c0cc85970042) (w 0x13a00ec8f9004e 0x241400e833f0166 0x7940c880210076 0x298c36384d2803b)) (q (w 0x9e2dc80218f76 0x112441d88610bb5 0x190c102804f89aa 0x23e401d80250c8a) (w 0x242c02b86270d06 0x366202ac01d001a 0x1f6401586b10a3e 0x218472287131042)))) (q (q (q (w 0x1c242eb8477120e 0x10e426a804f0062 0x191432184a103e2 0x241447d888f144e) (w 0x189c34187530076 0x74006890b00ae 0x9e01382f700aa 0xec4828b3d0041)) (q (w 0x189c34186430872 0x86006890b00ae 0x186426780b500c1 0x233c0818199025e) (w 0xec48280210b56 0x8143218a27004e 0x23fc31386830c8a 0x344858057004a))) (q (q (w 0x241c2be88f9003a 0x3cfc47b40218122 0x79c51388f10042 0x23d431386830c8a) (w 0x3448580571e6e 0x9447f86f5003a 0x10e401d8905003a 0x1a0c47c80910c86)) (q (w 0x3448580570c4e 0x112010c77d04b2 0xe7400580711cba 0x130c47b400b8b56) (w 0x1d4c00588f116b2 0x6c47a89050042 0x223c01d802511fe 0x242c02b88f9003a))))) (q (q (q (q (w 0x20ec38f400b801a 0x37b40ed86bd0046 0x7e4512830102a2 0x165c01286270d06) (w 0x54c38240278332 0x243c3a988fb106e 0x1af447c80570042 0x34485801d0d76)) (q (w 0x8c0778aac8057 0x9401d86bd0056 0x74006890b00ae 0x2c46781990b2e) (w 0x2dc076402391f2 0x6c47a840d07aa 0x233c01388f10332 0x74010890f0016))) (q (q (w 0x23e402b800d1216 0x4c200dc88f0076 0x1a6c31087d31df2 0x52417e83051bae) (w 0x191425081f10036 0x165c0cc80270046 0x223c012800b119e 0x189c341803b11f6)) (q (w 0x74006890b00ae 0x2e47c8021121e 0x7402b81490285 0x344858021121e) (w 0xefc00e401b91f2 0x23e400d840f11f2 0x841e7890e8037 0x142c2cd402391f2)))) (q (q (q (w 0x1e8438985dd120e 0x23fc01186270ea6 0xc3c01d8905015e 0x242c010890f00ae) (w 0x2c00d818d001a 0x10ec133802c804b 0x1e423385eb032a 0x13e448388cf00fe)) (q (w 0x166c026850b07da 0x23fc47d85dd02d6 0xc3c01d8905015e 0x23e4006890b003a) (w 0x1ba4005801b031a 0x15c010890f004a 0x1e7c3b8878c801b 0xc3c0118753001a))) (q (q (w 0x84487800b00ae 0x3601a800b81ce 0x6e2d281630159 0x3c22006c3c30019) (w 0x2e3c006401d861e 0x861f68a92801b 0x13a405084ed0945 0x80c37b8b29087e)) (q (w 0x10cc15f81e50d72 0x6400780170862 0x8636a80210252 0x342412f8bcb011d) (w 0x1c0c38882e90646 0xe6c33d8425100a 0xc3c0108cb301f2 0x5c219809101d2)))))) (q (q (q (q (q (w 0x6ec36a800f0032 0xd6c3a280ca8043 0x80c6848cb30732 0x1ae45948a2703ce) (w 0x8e36a82bf03ca 0x319c08f800d069d 0x342410681f912a2 0x79436786b90c76)) (q (w 0x5c2198437057e 0x9636a800f0032 0x1512006c00d026d 0x64007843500ce) (w 0x13bc7b44027802e 0x4a437b868d087e 0xc3c0fc8c67004e 0x109c0f286cf0d72))) (q (q (w 0x9440282bf106a 0x6400b860f0046 0x840d186d5001e 0x9e04880e90ea2) (w 0x19cc0de807504a9 0xc8c1cc80850356 0xcb4006402b82b6 0x3424015811f0406)) (q (w 0x8c0128805004e 0xafc00780210346 0x360c886d503ca 0x8631486bb0c89) (w 0x6c2011c3230c09 0x67a013c4e90142 0xb636384bf0c6a 0x32013c30f004d)))) (q (q (q (w 0xb421f400d803a 0x8c39089bf07f2 0xc3c34486830fd2 0xb6191800d0d02) (w 0x3db4018c68f087d 0x8c390860707f2 0xc8c0068681061e 0x22e201ac02d09a2)) (q (w 0x20140d180110056 0x1a3c437863b00c6 0x5c0c2843303ca 0xafc0948019001e) (w 0xb426880350daa 0xc415f4011801a 0x134404187910daa 0xc3c008800d0d02))) (q (q (w 0x1fa401189be8023 0x2bfc00886890d06 0x24a2008c00d061e 0x1052011c6830d16) (w 0x24740138d090daa 0x4400686910d1e 0xae3f48790804f 0x8a013c30f004e)) (q (w 0x4401382d90402 0x2782006c00d061e 0x262008c98d018a 0x211c1934023861e) (w 0x3a4006830f003a 0xf8438b400d8122 0xc3c6a7800c803b 0xa6c14e8782801b))))) (q (q (q (q (w 0x190c14e8758804f 0xed401c83b7067a 0x1e7c2ee88b50296 0xb63bb85b90ada) (w 0x2a018c2fb0f69 0x1ddc0e04035835e 0x74a01cc73d0e8e 0x25da01dc4e5097a)) (q (w 0x9944b589730a0e 0x116348868b0d2a 0x3a40088bd5137d 0x1adc3438064809b) (w 0xe9c2c281d7006e 0x1a040268113022e 0x4b4348869507fa 0x130c4ad404d8d16))) (q (q (w 0x132c0bb8bdf027a 0x27a434a89bb0d02 0x1363458691009a 0x13e348808713d1) (w 0xec02387510101 0x1a2c1ea86910d02 0x398c12880c68077 0x161422c82f506b2)) (q (w 0x3408b83a70d9e 0x156023816304ca 0x1540e582f504d1 0x1a5434082650076) (w 0x134022804f02c6 0xee074868b008e 0x26fc2928c0d0e69 0xf54027803b0022)))) (q (q (q (w 0xff402680450092 0x3a4348868b0d2a 0x25dc0248c8c8023 0x44673800c8077) (w 0x1e041bf401181d2 0x29c4af40458a4e 0x445b383728093 0x9941d68f2e809b)) (q (w 0x444c6804d0076 0x206c01dc0e90d22 0xdfc0b18110809b 0x24c47e852f1b4e) (w 0x32c400686cf0226 0x13e02386d1013a 0x4b429f846500f5 0x15dc07481110bca))) (q (q (w 0x13c00683e51312 0x11bc4a6404f930e 0x1a040268981009e 0xec34586950022) (w 0x206c02381d4809b 0x1a54345803b009a 0x143c7be40118022 0x1360b0800a8077)) (q (w 0x13e2a28de10165 0x2c3a02ac74b0165 0x1e041934057945e 0x176c3c784cd0efe) (w 0x1ab4633805080bb 0x33466081e70fea 0x93c32884cd046a 0x1dfc3c082230432))))))))) (q (q (q (q (q (q (q (w 0x1e3c09287510e8a 0x7944ce88b713c2 0x1b9466689b880a3 0x1c6c02880130d46) (w 0x217402e861909f2 0xbe417f86930d7e 0x151c6968ded0dc6 0x342c3ce8cdf1a36)) (q (w 0x2c3c0f281990b2e 0x1d446a8899d116e 0x1e4c00883cf0eee 0x3b344ac800b077e) (w 0xf3c6a8805707fa 0x58c1eb88a68023 0x11c4ee8037042e 0x14c00183a70b0a))) (q (q (w 0x25641e781810226 0x1dc6a880bd027a 0x1d241af4003807a 0x248c0c78329073a) (w 0x256403b803d0006 0x2f45178d51027a 0x8543284003879e 0x33fc0f081e5044a)) (q (w 0x2564008892303ba 0xefc00583fd1d9a 0x1c01e40118006 0xe00183bf0022) (w 0x3a2003c16d1509 0x354400180118f76 0x8c5c280e88007 0x230c1a680139ac2)))) (q (q (q (w 0x25c00986df1352 0x8e00189868027 0xbb2001c0c50005 0x1d5424b403d806e) (w 0x14628c812a808f 0x1e6a029c58b0845 0x350c07e40578ea2 0x17e32d80b880bb)) (q (w 0x1682030c77d01d1 0x53c00540638f26 0x19e044800a80cb 0x2a035c1a50015) (w 0x3c9c4c4400b82be 0x72c2bc84650396 0x1e6033820680eb 0x114203dc4b30099))) (q (q (w 0x1e7203fc5dd01ee 0x10643718059003a 0x260405080a51312 0x25f44518d1b00a6) (w 0x1a443a8802103b6 0xeec2e2879e803b 0x205c20640538eee 0x3bd202cc199145e)) (q (w 0x3042894081823e 0x80c0f28211040e 0x56c191800103ce 0x20d421383691a12) (w 0x1b400c8017001e 0x1f24015800d0f92 0x63e4808109e2 0x1f240008847087d))))) (q (q (q (q (w 0x7e45ed8d088003 0x1e4435c864b03ce 0x3db421f843d0d1e 0x404c8d5100da) (w 0x1f2478487c915fe 0xe7c01a84248003 0x637f80008057 0x372015c3230055)) (q (w 0x477a86d50d8e 0x15a000c7c91a9e 0x16743718f690306 0x1dc42a181a10096) (w 0x1b543a087430e72 0x3c243c8878d0da6 0x1f24025cd4f0142 0x143c03940578002))) (q (q (w 0x18ec2d384a30952 0x3da46d48ce302d2 0x4050800d0f92 0x1c34210405780ae) (w 0x1cc05484a700d6 0x1a44012803b0cee 0x5a431d86fd1a12 0x960da80a10f92)) (q (w 0x15bc0c5817f0841 0xc8c00d80a90242 0x6d4012825f00de 0x15c0b1812302f6) (w 0x10cc21884bb110a 0x28421a84c7030a 0x600087c90402 0x47848847001d)))) (q (q (q (w 0x211c00c40018f92 0x5a007c7c91e12 0x43e48f09108e 0x256a000c6ff001e) (w 0x16ac027400f99be 0x2dfc49240178006 0xc6d48f7507aa 0x245200cc00d002e)) (q (w 0x6400b84c30752 0xf3c0208a2e802f 0xc0ef801700ee 0x255c3284017801a) (w 0x3c1a00cce9714ba 0x23a00dc21f08aa 0x123c025878f0e02 0xd0c1b0827d03be))) (q (q (w 0x6c22586510426 0x6e00180190282 0x25dc6d48bd513d1 0x49a012c00d0006) (w 0x1dc1e7805903be 0x189c3418019073a 0x6c0068003004a 0xe3c00c401b802e)) (q (w 0x32200bc0170036 0x195430c8c910cc2 0x2c6c35f86d9199a 0x1e3c3bf81d88033) (w 0x70c04d81e50037 0x12cc026800b02f2 0x10341df82f904a6 0x49400183fd145e)))))) (q (q (q (q (q (w 0x4ec1b140258332 0x117c02680370077 0x15242a289a70966 0xdc29380de806f) (w 0x1ea01bc00307fa 0x31041ae85490276 0xdc3c787450e86 0xc1fe8025036e)) (q (w 0x1d143a1809e804b 0xf3c012800c806f 0x29c4ad4017802e 0x36a45ea88bb1342) (w 0x227c4b380a6804b 0x11a012c0251296 0x15140a2851501ee 0x1c40128015072e))) (q (q (w 0x2f5449240158b56 0x961e78cdf05e2 0x16ac0128ae7001d 0x3e0018015079e) (w 0x3c46189a90091 0x34ac3c7400f802e 0x16746ff844d03ca 0x337c204895b0436)) (q (w 0x1dc0098199079e 0x340018017001e 0x4e09e8098801f 0x230c05340159e76) (w 0x13200ac0151352 0x6c04d80a30386 0x1dc0cc840d05f2 0x34ac1e7806707fa)))) (q (q (q (w 0xf3c517401b8f1e 0x3dd403b801b0436 0x6e0068ee7001a 0x37c10d83cf0059) (w 0x254c00d86b903ca 0x540aa895f1136 0x1d4400183fd001e 0x443c6400f802e)) (q (w 0x370c404810c8023 0x375200ac83d108a 0x11a433687330c5e 0x904004801f002a) (w 0x18400840098d16 0x13200ac00f0023 0x5406c401780ce 0x6e1058078802b))) (q (q (w 0x117a00fc2450f05 0xd74111813b002e 0x13c2d580550a92 0x1340f1803a802f) (w 0x15242d584b3002e 0x5e10a8055009e 0xd741b18343186d 0xe946f5894d00fa)) (q (w 0x36ca012c12512ca 0x10e4783402d8886 0x189c594864303ce 0x834019804c8077) (w 0xd41ae83630682 0x7f416640338736 0x10636f8014806b 0x3c4a687c91969))))) (q (q (q (q (w 0x1af401640478022 0x104023402d8baa 0x11a4681846a8083 0x162466b8cc90012) (w 0x16dc2a388488013 0xb400483df16f6 0x847ba80230b12 0x197c3488da91312)) (q (w 0x4d426189170462 0x1044be81b71146 0x440078751002a 0x1f2401580328013) (w 0x240d980410012 0x2c3401380528013 0x1ddc19a83df1b2a 0x32342a3801e804f))) (q (q (w 0x7e3bb83df1b2a 0x25f43a8802101d6 0x1a0c01686271146 0xae00a80110b2e) (w 0x8141ef8547004d 0x1a0c016802b03e2 0x25f42cb87510c4e 0x4400a80291146)) (q (w 0x2c3401c807e804f 0x1d4015c3df063e 0x39942e980688067 0x41421e802d01d6) (w 0x1d4401989810d1e 0x36a44c488a30b2e 0xce0138011002a 0x79c1b0874901a5)))) (q (q (q (w 0x9c0b1815b0066 0x9e0088da91312 0x5401d8a8b1565 0x151c16f80188067) (w 0xf7c18f85b7191a 0x5e40c681c30156 0x12cc347800b009a 0x2f5407189810872)) (q (w 0x4943a880270046 0x2624451897d0b2e 0x4400a80291b52 0x165c78886308017) (w 0x4411881db12fa 0x2c48b80150d22 0x35c12b85488033 0x8c292835d14ba))) (q (q (w 0x262400583a50032 0x49400883651b52 0x79c79f82308017 0x3fc6ca81328033) (w 0x76c3bb81e91a36 0x1a0c0758f45122e 0x443a880150c4e 0x64451897d0b2e)) (q (w 0x1d0459f40278082 0x1ddc00e40298c4a 0xb40148011002a 0x4b47a289170d22) (w 0x642cb8015004e 0x3c004800b0cbe 0xca00ec0410022 0x9e00a8b2901b6))))))) (q (q (q (q (q (w 0x130401781c50061 0xf44c088fd1a36 0x11465c878f03be 0x1a440ed80270052) (w 0x3d141b089170466 0xcfc00c801d0046 0x54020800b0cbe 0x24008800f0ea2)) (q (w 0x2ab4214801e8017 0x10c01680eb0042 0x443a886270b2e 0x357a00cc0150d06) (w 0x640f381f917b6 0x3c00a83ad0cbe 0x10400580090022 0x600580110002))) (q (q (w 0x1e343c881df006d 0x2c00087c91aa2 0x72c01540018082 0x6000800c8013) (w 0x1fbc3c7400b8026 0x25340f281dd0036 0x2c2009c0011506 0x4e00980198002)) (q (w 0x2c00980b1122d 0x2e00880030002 0x35fa009c0350029 0x4464685b70542) (w 0x1b943a7401b8002 0x6c21e8b1a803b 0x242a380071302 0xf7c5868bcb16f6)))) (q (q (q (w 0x36a44c487770b6e 0x1a441328965004a 0x1d4400a800d0016 0x4429880030032) (w 0x130c1c540078002 0xc00c81e5036e 0x1c00080110a62 0x10f402d8ebc8013)) (q (w 0x267c781805d0202 0x3c4428b85e5033a 0x542c487770d22 0x3400580090ea2) (w 0x64298800312fa 0x194031401b8022 0x14b40708ec10f02 0x62447e878f023a))) (q (q (w 0xcfc11181e50396 0x24009894d000e 0x2624000800d0016 0x14c400180190036) (w 0x2c6c3ce40138022 0x13ec41f83e10ce2 0x3af4245846d1922 0x10f402d805118ee)) (q (w 0x1a4400d80131302 0x25f40048d1b0eee 0x14c400580190006 0x1d4400a800d0b12) (w 0x7402f40138022 0x1f4c3f085e51b6e 0x1478886271b2a 0x1ddc34888a30026))))) (q (q (q (w 0x342c4800b0012 0x644be8751002a 0x6e00885310006 0x3c0434d83e11d3d) (w 0x36543e9801b007e 0x346c0098627000a 0xd940048f110eee 0x16240058691000e)) (q (w 0x25f43a88015001a 0x6400880031146 0x1d1411740038a62 0x7944a6878f002e) (w 0x440078ca3027a 0xc00c80230002 0x346c04a848a800b 0x79c4c08f6500b6))) (q (q (w 0x245c0db84390ae2 0x94c02780d703be 0x25343c7810f0986 0x328c451813d03ca) (w 0x443a88005001e 0x64011800d0002 0xe66c80018006 0x181130001)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h29 h56 h58 h60 h62 h64 h74 h93 h94 h110 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448026 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,Z881,Z1609,Z2427⟩,⟨⟨Z288,Z3824,Z288,Z288⟩,Z1000,Z1831,Z2647⟩,⟨⟨Z500,(R Z3969 u14 14),Z500,Z500⟩,Z1193,(R Z2034 u56 56),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z742 71),Z4067,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1388,(R u60 Z2231 60),(R u126 (R u121 Z3137 121) 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,(R Z1656 u94 94),(R Z2485 u110 110)⟩,⟨⟨(R u71 Z328 71),Z3906,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),Z1858,Z2683⟩,⟨⟨Z540,Z3989,Z540,Z540⟩,Z1225,(R u57 Z2083 57),(R u120 Z2911 120)⟩,⟨⟨(R Z782 u14 14),Z4087,(R Z782 u14 14),(R Z782 u14 14)⟩,(R Z1442 u124 124),Z2254,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,Z1728,Z2551⟩,⟨⟨(R u71 Z364 71),Z3926,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1100 u150 150),(R u101 Z1895 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R Z594 u74 74),Z4009,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u121 Z1270 121),Z2145,(R u121 Z2939 121)⟩,⟨⟨Z808,Z4109,Z808,Z808⟩,(R u29 Z1505 29),(R u37 Z2287 37),(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z164,Z3745,Z164,Z164⟩,Z966,Z1762,Z2606⟩,⟨⟨(R Z436 u74 74),Z3949,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u7 Z1149 7),(R u101 Z1937 101),(R u126 Z2799 126)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4029,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2201,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z851 65),Z4134,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u29 Z1568 29),Z2385,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,(R u65 Z19 65),(R u65 Z19 65)⟩,Z885,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2435⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,Z1011,(R Z1843 u164 164),(R u60 Z2655 60)⟩,⟨⟨Z512,(R Z3973 u14 14),Z512,Z512⟩,(R Z1205 u56 56),(R u120 Z2051 120),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z749 71),Z4071,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1392,(R u60 Z2235 60),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,Z909,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3913,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1075 u69 69) u93 93),Z1868,(R u120 Z2692 120)⟩,⟨⟨Z548,Z3993,Z548,Z548⟩,Z1229,(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨Z791,Z4091,Z791,Z791⟩,(R u29 Z1448 29),Z2262,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,Z1734,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z369 71),Z3930,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,(R u101 Z1901 101),(R u126 Z2784 126)⟩,⟨⟨(R Z598 u74 74),Z4016,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1288,(R (R (R Z2168 u74 74) u110 110) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z817 1),Z4116,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u29 Z1554 29),(R u101 Z2313 101),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨⟨Z183,Z3754,Z183,Z183⟩,Z973,Z1787,(R Z2615 u179 179)⟩,⟨⟨Z454,Z3953,Z454,Z454⟩,(R u71 Z1163 71),(R u37 (R u7 Z1962 7) 37),Z2824⟩,⟨⟨(R u7 Z713 7),Z4037,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1355,Z2219,(R u121 Z3038 121)⟩,⟨⟨Z865,Z4141,Z865,Z865⟩,Z1584,Z2392,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1637,Z2450⟩,⟨⟨(R u7 Z314 7),(R Z3898 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1020,Z1847,(R u60 Z2662 60)⟩,⟨⟨Z522,Z3980,Z522,Z522⟩,Z1213,(R u120 Z2057 120),(R u120 Z2898 120)⟩,⟨⟨Z765,Z4078,Z765,Z765⟩,Z1423,(R u60 Z2239 60),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,(R u101 (R u65 Z1692 65) 101),Z2511⟩,⟨⟨(R u7 Z339 7),Z3918,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1081,(R u37 Z1882 37),(R u37 Z2714 37)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4000,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u57 Z1244 57),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z797,Z4101,Z797,Z797⟩,(R (R u29 Z1468 29) u157 157),(R Z2272 u124 124),Z3259⟩⟩,⟨⟨⟨Z156,Z3670,Z156,Z156⟩,Z947,Z1751,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z392 1),Z3940,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1129,(R u37 Z1907 37),(R u120 Z2791 120)⟩,⟨⟨Z632,Z4021,Z632,Z632⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2181,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u1 Z825 1),Z4120,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1558,(R Z2325 u110 110),Z3318⟩⟩,⟨⟨⟨Z187,Z3767,Z187,Z187⟩,Z989,Z1813,(R Z2620 u179 179)⟩,⟨⟨(R Z461 u14 14),(R Z3960 u14 14),(R Z461 u14 14),(R Z461 u14 14)⟩,(R u71 Z1171 71),(R u101 (R u71 Z1988 71) 101),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z722 7),Z4041,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1364 u28 28) u155 155),Z2223,Z3105⟩,⟨⟨Z871,Z4148,Z871,Z871⟩,Z1589,Z2406,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,Z1651,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z320 71),Z3902,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u29 Z1025 29),Z1852,Z2676⟩,⟨⟨Z529,Z3985,Z529,Z529⟩,Z1220,(R u57 Z2070 57),(R u120 Z2907 120)⟩,⟨⟨Z777,Z4083,Z777,Z777⟩,Z1431,(R u60 Z2243 60),Z3231⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3633,(R Z87 u74 74),(R Z87 u74 74)⟩,Z919,Z1712,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z343 7),Z3922,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1093,(R u101 Z1889 101),Z2753⟩,⟨⟨Z589,Z4005,Z589,Z589⟩,(R u57 Z1251 57),(R (R Z2138 u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z802,Z4105,Z802,Z802⟩,(R (R u29 Z1472 29) u157 157),Z2276,Z3263⟩⟩,⟨⟨⟨Z160,Z3704,Z160,Z160⟩,Z954,Z1755,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z401 1),Z3945,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1139 7),(R u37 Z1912 37),(R u120 Z2795 120)⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4025,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,Z1316,(R Z2193 u171 171),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z843 65),Z4130,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1563,(R (R Z2353 u14 14) u62 62),Z3322⟩⟩,⟨⟨⟨Z247,Z3817,Z247,Z247⟩,(R (R Z996 u28 28) u148 148),Z1819,Z2643⟩,⟨⟨Z494,(R Z3965 u14 14),Z494,Z494⟩,Z1182,Z2011,Z2843⟩,⟨⟨(R u71 Z733 71),Z4045,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1372,Z2227,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨Z877,Z4161,Z877,Z877⟩,(R Z1603 u93 93),Z2414,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R u1 Z6 1),(R u1 Z6 1)⟩,Z882,Z1614,Z2430⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,Z1001,(R Z1839 u164 164),(R u60 Z2649 60)⟩,⟨⟨Z503,(R Z3970 u14 14),Z503,Z503⟩,Z1194,(R Z2035 u56 56),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z745 71),Z4068,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1389,Z2232,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1657,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z330 71),Z3909,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1050,Z1865,(R u120 Z2685 120)⟩,⟨⟨Z541,Z3990,Z541,Z541⟩,(R u120 Z1226 120),Z2086,(R u57 Z2919 57)⟩,⟨⟨Z785,Z4088,Z785,Z785⟩,(R Z1444 u124 124),Z2256,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z928,Z1729,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z365 71),Z3927,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1102 u150 150),(R u101 Z1896 101),(R (R Z2779 u56 56) u62 62)⟩,⟨⟨(R Z595 u74 74),Z4010,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u121 Z1271 121),(R (R Z2164 u110 110) u122 122),(R u121 Z2940 121)⟩,⟨⟨Z809,Z4113,Z809,Z809⟩,Z1511,(R u37 Z2290 37),(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z179,Z3746,Z179,Z179⟩,Z969,Z1763,Z2607⟩,⟨⟨Z443,Z3950,Z443,Z443⟩,(R Z1151 u151 151),(R u101 Z1938 101),Z2806⟩,⟨⟨Z705,Z4033,Z705,Z705⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2205,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z853 65),Z4135,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u29 Z1569 29),Z2386,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,Z887,(R (R Z1630 u64 64) u160 160),Z2437⟩,⟨⟨(R Z296 u69 69),Z3895,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1017,(R Z1844 u164 164),(R u60 Z2656 60)⟩,⟨⟨Z514,(R Z3974 u14 14),Z514,Z514⟩,(R Z1206 u56 56),(R u120 Z2054 120),(R u120 Z2894 120)⟩,⟨⟨(R u71 Z751 71),Z4072,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1393,Z2236,(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,Z910,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57)⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,Z1076,Z1869,(R Z2697 u124 124)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z3994,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1235,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z794,Z4092,Z794,Z794⟩,(R u29 Z1449 29),Z2264,Z3251⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,Z1735,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),Z3937,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨⟨Z599,Z4017,Z599,Z599⟩,Z1293,(R (R (R Z2169 u74 74) u110 110) u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z819 1),Z4117,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u29 Z1555 29),(R u101 Z2317 101),(R u126 Z3306 126)⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,Z976,Z1788,(R Z2616 u179 179)⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,(R u71 Z1165 71),(R u37 (R u7 Z1971 7) 37),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z714 7),Z4038,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1358,Z2220,(R u121 Z3039 121)⟩,⟨⟨Z866,Z4142,Z866,Z866⟩,Z1585,Z2394,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,Z1641,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z315 7),Z3899,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1021,Z1848,Z2663⟩,⟨⟨Z523,Z3981,Z523,Z523⟩,(R u120 Z1215 120),Z2059,(R u120 Z2900 120)⟩,⟨⟨Z768,Z4079,Z768,Z768⟩,Z1425,(R u60 Z2240 60),Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,Z915,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z340 7),Z3919,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1087,(R u37 Z1883 37),(R u37 Z2716 37)⟩,⟨⟨Z579,Z4002,Z579,Z579⟩,(R u57 Z1245 57),Z2124,(R u57 Z2927 57)⟩,⟨⟨Z798,Z4102,Z798,Z798⟩,(R (R u29 Z1469 29) u157 157),(R Z2273 u124 124),Z3260⟩⟩,⟨⟨⟨Z157,Z3689,Z157,Z157⟩,Z948,Z1752,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z395 1),Z3941,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1132 7),(R u37 Z1908 37),(R u120 Z2792 120)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4022,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2185,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u1 Z827 1),Z4121,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1559,Z2330,Z3319⟩⟩,⟨⟨⟨Z188,Z3771,Z188,Z188⟩,(R (R Z992 u28 28) u148 148),Z1814,Z2639⟩,⟨⟨(R Z462 u14 14),(R Z3961 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u71 Z1172 71),(R u101 (R u71 Z1997 71) 101),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z723 7),Z4042,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1365 u28 28) u155 155),Z2224,(R u57 Z3116 57)⟩,⟨⟨Z873,Z4152,Z873,Z873⟩,Z1597,Z2408,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R Z1653 u94 94),Z2480⟩,⟨⟨(R u71 Z321 71),Z3903,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u29 Z1028 29),Z1853,Z2677⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,(R u120 Z1221 120),(R u57 Z2074 57),(R u120 Z2908 120)⟩,⟨⟨Z778,Z4084,Z778,Z778⟩,Z1432,Z2250,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,Z921,Z1724,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z344 7),Z3923,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1094,(R u101 Z1890 101),Z2760⟩,⟨⟨Z591,Z4006,Z591,Z591⟩,(R u57 (R u29 Z1253 29) 57),(R (R Z2140 u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z803,Z4106,Z803,Z803⟩,(R (R u29 Z1473 29) u157 157),(R u37 Z2278 37),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨⟨Z161,Z3706,Z161,Z161⟩,Z958,Z1758,Z2594⟩,⟨⟨(R u1 Z402 1),Z3946,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1145 7),(R u37 Z1913 37),(R u126 Z2796 126)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4026,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R (R Z1336 u94 94) u122 122),(R Z2194 u171 171),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z845 65),Z4131,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u29 Z1564 29),(R (R Z2354 u14 14) u62 62),Z3323⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3820,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z997,Z1822,Z2644⟩,⟨⟨Z496,(R Z3966 u14 14),Z496,Z496⟩,Z1183,Z2022,Z2847⟩,⟨⟨(R u71 Z736 71),Z4049,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1381,Z2228,(R u57 (R u29 Z3124 29) 57)⟩,⟨Z878,(R Z1605 u93 93),Z2415,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,Z883,Z1620,Z2432⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,Z1005,(R Z1840 u164 164),Z2650⟩,⟨⟨Z505,(R Z3971 u14 14),Z505,Z505⟩,Z1196,Z2048,(R u120 Z2890 120)⟩,⟨⟨(R u71 Z746 71),Z4069,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1390,(R u60 Z2233 60),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,Z907,(R Z1658 u94 94),Z2488⟩,⟨⟨(R u71 Z331 71),Z3910,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1056,Z1866,(R u120 Z2686 120)⟩,⟨⟨Z546,Z3991,Z546,Z546⟩,(R u120 Z1227 120),(R u121 Z2093 121),(R u57 Z2920 57)⟩,⟨⟨Z787,Z4089,Z787,Z787⟩,(R Z1445 u124 124),Z2258,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,Z1730,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),Z3928,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1121,(R u101 Z1898 101),(R u120 Z2780 120)⟩,⟨⟨(R Z596 u74 74),Z4011,(R Z596 u74 74),(R Z596 u74 74)⟩,(R u121 Z1276 121),(R (R (R Z2166 u74 74) u110 110) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z811,Z4114,Z811,Z811⟩,(R (R Z1526 u14 14) u62 62),(R u37 Z2291 37),Z3300⟩⟩,⟨⟨⟨Z181,Z3749,Z181,Z181⟩,Z970,Z1765,Z2610⟩,⟨⟨Z444,Z3951,Z444,Z444⟩,(R u71 Z1158 71),(R u101 Z1941 101),Z2817⟩,⟨⟨(R u7 Z707 7),Z4035,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1341,Z2217,(R u121 Z3036 121)⟩,⟨⟨Z859,Z4139,Z859,Z859⟩,Z1571,Z2388,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2439⟩,⟨⟨(R u7 Z304 7),Z3896,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,Z1845,Z2657⟩,⟨⟨Z515,(R Z3975 u14 14),Z515,Z515⟩,Z1209,Z2055,(R u120 Z2895 120)⟩,⟨⟨Z758,Z4073,Z758,Z758⟩,Z1421,(R u60 Z2237 60),(R u126 (R (R (R Z3207 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R u65 Z62 65),(R u65 Z62 65)⟩,Z911,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z336 7),Z3915,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1077,(R u37 Z1874 37),(R u37 Z2703 37)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z3998,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z795,Z4093,Z795,Z795⟩,(R u29 Z1451 29),Z2267,Z3253⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,Z943,Z1749,Z2573⟩,⟨⟨Z387,Z3938,Z387,Z387⟩,(R Z1127 u94 94),Z1905,(R u126 Z2788 126)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4019,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1305,Z2170,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z821 1),Z4118,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u29 Z1556 29),(R u101 Z2320 101),(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z185,Z3757,Z185,Z185⟩,Z980,Z1791,(R Z2618 u179 179)⟩,⟨⟨Z456,Z3955,Z456,Z456⟩,(R u71 Z1167 71),(R u37 (R u7 Z1973 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z716 7),Z4039,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1362 u28 28) u155 155),Z2221,(R u121 Z3040 121)⟩,⟨⟨Z868,Z4146,Z868,Z868⟩,Z1586,Z2401,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1642,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3900,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1022,Z1849,(R u60 Z2667 60)⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,(R u120 Z1217 120),Z2064,(R u120 Z2903 120)⟩,⟨⟨Z775,Z4080,Z775,Z775⟩,Z1426,Z2241,Z3225⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,Z916,(R u101 (R u65 Z1703 65) 101),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z341 7),Z3920,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1089,(R u37 Z1885 37),(R Z2722 u181 181)⟩,⟨⟨Z581,Z4003,Z581,Z581⟩,(R u57 (R u29 Z1248 29) 57),Z2126,(R u57 Z2928 57)⟩,⟨⟨Z800,Z4103,Z800,Z800⟩,(R (R u29 Z1470 29) u157 157),(R Z2274 u124 124),Z3261⟩⟩,⟨⟨⟨Z158,Z3690,Z158,Z158⟩,Z950,Z1753,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z396 1),Z3942,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1135 7),(R u37 Z1910 37),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4023,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R Z1313 u58 58) u154 154),Z2188,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z833 u145 145),Z4122,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1560,Z2340,Z3320⟩⟩,⟨⟨⟨Z189,Z3810,Z189,Z189⟩,(R (R Z994 u28 28) u148 148),Z1817,Z2641⟩,⟨⟨(R Z465 u14 14),(R Z3962 u14 14),(R Z465 u14 14),(R Z465 u14 14)⟩,(R u71 Z1174 71),(R u101 (R u71 Z1999 71) 101),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z725 7),Z4043,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1366 u28 28) u155 155),Z2225,(R u57 Z3117 57)⟩,⟨⟨Z875,Z4153,Z875,Z875⟩,Z1598,Z2409,Z3385⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,Z35,Z35⟩,Z903,(R Z1654 u94 94),(R Z2482 u110 110)⟩,⟨⟨(R u71 Z322 71),Z3904,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u29 Z1032 29),Z1854,(R u120 Z2679 120)⟩,⟨⟨Z535,Z3987,Z535,Z535⟩,(R u120 Z1223 120),(R u57 Z2076 57),(R u120 Z2909 120)⟩,⟨⟨(R Z779 u14 14),Z4085,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1434,Z2251,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,Z1726,Z2537⟩,⟨⟨(R Z360 u136 136),Z3924,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1098 u150 150),(R u101 Z1891 101),Z2772⟩,⟨⟨Z592,Z4007,Z592,Z592⟩,(R u57 (R u29 Z1254 29) 57),(R (R Z2141 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z804,Z4107,Z804,Z804⟩,(R u29 Z1501 29),(R u37 Z2281 37),(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z162,Z3742,Z162,Z162⟩,Z961,Z1760,Z2601⟩,⟨⟨(R u65 Z424 65),Z3947,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),(R u101 Z1932 101),(R u126 Z2797 126)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4027,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z2195 u171 171),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z847 65),Z4132,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u29 Z1565 29),Z2382,Z3324⟩⟩,⟨⟨⟨Z284,Z3821,Z284,Z284⟩,Z998,Z1825,Z2645⟩,⟨⟨Z497,(R Z3967 u14 14),Z497,Z497⟩,Z1184,Z2026,Z2850⟩,⟨⟨(R u71 Z739 71),Z4065,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1384,(R u60 Z2229 60),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z879,Z1606,Z2418,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2434⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,Z1006,(R Z1842 u164 164),Z2651⟩,⟨⟨Z509,(R Z3972 u14 14),Z509,Z509⟩,Z1199,(R u120 Z2049 120),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z748 71),Z4070,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1391,Z2234,(R u126 Z3186 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,Z1659,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z332 71),Z3912,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1073 u69 69) u93 93),Z1867,Z2689⟩,⟨⟨Z547,Z3992,Z547,Z547⟩,(R u120 Z1228 120),(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨⟨Z790,Z4090,Z790,Z790⟩,(R Z1446 u124 124),Z2260,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,Z1732,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z3929,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),(R u101 Z1899 101),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z597,Z4012,Z597,Z597⟩,(R u121 Z1277 121),(R (R Z2167 u74 74) u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z814 1),Z4115,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1553,(R Z2299 u173 173),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨⟨Z182,Z3752,Z182,Z182⟩,Z971,Z1773,Z2613⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,(R u71 Z1161 71),Z1958,Z2821⟩,⟨⟨(R u7 Z710 7),Z4036,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1352,Z2218,(R u121 Z3037 121)⟩,⟨⟨Z864,Z4140,Z864,Z864⟩,Z1572,Z2389,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,Z892,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2444⟩,⟨⟨(R u7 Z305 7),(R Z3897 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1019,Z1846,(R u60 Z2661 60)⟩,⟨⟨Z519,(R Z3979 u14 14),Z519,Z519⟩,(R u120 Z1212 120),(R u120 Z2056 120),(R u120 Z2896 120)⟩,⟨⟨Z764,Z4074,Z764,Z764⟩,Z1422,Z2238,(R u126 (R (R (R Z3209 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R u65 Z64 65),(R u65 Z64 65)⟩,Z912,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z338 7),Z3916,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1078,(R u37 Z1876 37),(R u37 Z2712 37)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3999,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u57 (R u29 Z1242 29) 57),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z796,Z4094,Z796,Z796⟩,(R u29 Z1452 29),(R Z2270 u124 124),Z3258⟩⟩,⟨⟨⟨Z155,Z3668,Z155,Z155⟩,Z945,Z1750,Z2586⟩,⟨⟨(R u1 Z389 1),(R Z3939 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1128 u94 94),(R u37 Z1906 37),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨Z626,Z4020,Z626,Z626⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2177,Z2999⟩,⟨⟨(R u1 Z823 1),Z4119,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u29 Z1557 29),(R u101 Z2322 101),Z3317⟩⟩,⟨⟨⟨Z186,Z3765,Z186,Z186⟩,Z982,Z1799,(R Z2619 u179 179)⟩,⟨⟨Z460,Z3959,Z460,Z460⟩,(R u71 Z1169 71),(R u37 (R u7 Z1974 7) 37),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z720 7),Z4040,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1363 u28 28) u155 155),Z2222,(R u121 Z3041 121)⟩,⟨⟨Z869,Z4147,Z869,Z869⟩,Z1588,Z2404,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1650,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z319 71),Z3901,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1023,Z1851,(R u120 Z2674 120)⟩,⟨⟨Z526,Z3984,Z526,Z526⟩,Z1219,(R u57 Z2067 57),(R u120 Z2906 120)⟩,⟨⟨Z776,Z4082,Z776,Z776⟩,Z1428,(R u60 Z2242 60),Z3226⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u101 (R u65 Z1704 65) 101),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z342 7),Z3921,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1091,(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101)⟩,⟨⟨Z582,Z4004,Z582,Z582⟩,(R u57 Z1250 57),Z2135,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z801,Z4104,Z801,Z801⟩,(R (R u29 Z1471 29) u157 157),(R Z2275 u124 124),Z3262⟩⟩,⟨⟨⟨Z159,Z3691,Z159,Z159⟩,Z952,Z1754,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),(R u37 Z1911 37),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4024,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2191 u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u65 Z840 65),Z4123,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,(R Z2351 u14 14),Z3321⟩⟩,⟨⟨⟨Z190,Z3816,Z190,Z190⟩,(R (R Z995 u28 28) u148 148),Z1818,Z2642⟩,⟨⟨Z493,(R Z3963 u14 14),Z493,Z493⟩,(R u71 Z1175 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2841 120)⟩,⟨⟨(R Z728 u143 143),Z4044,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1368,(R u60 Z2226 60),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨Z876,Z4157,Z876,Z876⟩,(R Z1600 u93 93),Z2411,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,(R Z1655 u94 94),(R Z2484 u110 110)⟩,⟨⟨(R u71 Z327 71),Z3905,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u29 Z1041 29),Z1855,(R u120 Z2680 120)⟩,⟨⟨Z538,Z3988,Z538,Z538⟩,(R u120 Z1224 120),(R u57 Z2080 57),(R u120 Z2910 120)⟩,⟨⟨(R Z780 u14 14),Z4086,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1437,Z2253,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,Z1727,Z2541⟩,⟨⟨(R u71 Z362 71),Z3925,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1099 u150 150),(R u101 Z1892 101),(R (R Z2775 u56 56) u62 62)⟩,⟨⟨(R Z593 u74 74),Z4008,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u121 Z1265 121),(R (R Z2143 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z806,Z4108,Z806,Z806⟩,(R u29 Z1502 29),(R u37 Z2284 37),(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z163,Z3743,Z163,Z163⟩,Z964,Z1761,Z2604⟩,⟨⟨(R u65 Z430 65),Z3948,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1148 7),(R u101 Z1934 101),Z2798⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4028,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R (R Z1338 u74 74) u122 122),Z2198,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z849 65),Z4133,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u29 Z1566 29),Z2383,Z3325⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,Z999,Z1830,Z2646⟩,⟨⟨Z499,(R Z3968 u14 14),Z499,Z499⟩,Z1187,Z2029,Z2858⟩,⟨⟨(R u71 Z740 71),Z4066,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1387,Z2230,(R u126 (R u121 Z3136 121) 126)⟩,⟨Z880,Z1608,Z2420,Z3413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
