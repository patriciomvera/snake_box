import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362992726) (lf 155653) (lf 155653)) (lf 62126769446929) (lf 122060556427418) (lf 3522845)) (node (lf 14027071633) (lf 139101174472877) (lf 1585320401457348688) (lf 3375445)) (node (lf 6375612447) (lf 1630279) (lf 69826572574823) (lf 3441021)) (node (lf 22542605918217) (lf 101553901350691461298487312) (lf 16980345020) (lf 116559507521576))) (node (node (node (lf 22541666164741) (lf 139652204838996) (lf 22541666164741) (lf 22541666164741)) (lf 106114751733905) (lf 68725718556701) (lf 3391789)) (node (lf 118208171548823) (lf 106115691405487) (lf 23891312676) (lf 3375457)) (node (lf 14966841503) (lf 128107132035271) (lf 1657386792662171696) (lf 12885426183)) (node (lf 1342104577880981547) (lf 102157552558725185994768402) (lf 140203706269886) (lf 11543560236))) (node (node (lf 24740957921293) (lf 1556664) (lf 121510330736797) (lf 3277119)) (node (lf 119309428007061) (lf 35738356162593) (lf 7449976939) (lf 3457383)) (node (lf 53330676293649) (lf 7315529805) (lf 1007699) (lf 109961363914776)) (node (lf 129754989961356) (lf 12618104422856248672326) (lf 3547567) (lf 12885450816))) (node (node (lf 113261375897744) (lf 34638576050203) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 102265185861787) (lf 565315) (lf 62129722466349) (lf 3457393)) (node (lf 7084274890716363292816) (lf 647239) (lf 8389615707) (lf 10469629980)) (node (lf 1450033) (lf 15101272277) (lf 3490067) (lf 835651)))) (node (node (node (node (lf 2483101701) (lf 1695846) (lf 2483101701) (lf 2483101701)) (lf 97318524526761) (lf 53332555816989) (lf 3162407)) (node (lf 10109185075051814371347) (lf 1135012671898730668) (lf 1585320401457250336) (lf 3490133)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 69826438291503) (lf 3359103)) (node (lf 1333091880732508196) (lf 132505178579089) (lf 69826975096895) (lf 131952670539816))) (node (node (node (lf 40133852274697) (lf 138552827412566) (lf 40133852274697) (lf 40133852274697)) (lf 7084346957107568115856) (lf 123709890978005) (lf 3359023)) (node (lf 1253401) (lf 12953575583) (lf 61029808136231) (lf 3490145)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 132507192107217) (lf 14362001415)) (node (lf 26941055131685) (lf 186923151433810) (lf 3195139) (lf 105565599039546))) (node (node (lf 9887797121270329483268) (lf 1556630) (lf 9298167940976811344028) (lf 3375425)) (node (lf 1269787) (lf 1441187619047604256) (lf 1941613) (lf 3441003)) (node (lf 123705863954589) (lf 7315628109) (lf 8523800679) (lf 117657945423896)) (node (lf 3288719399) (lf 122610110881943) (lf 3326217) (lf 116561118134336))) (node (node (lf 5435957261) (lf 12752224443) (lf 123710025162911) (lf 3424585)) (node (lf 1279072873855819802) (lf 46734412161093) (lf 68726792233005) (lf 3359091)) (node (lf 2751766533) (lf 1695943) (lf 8523833403) (lf 123155772080156)) (node (lf 35737416622121) (lf 15101272217) (lf 3375385) (lf 13422420040)))) (node (node (node (node (lf 4630814725) (lf 16913129596) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 53332555767885) (lf 3375401)) (node (lf 1237015) (lf 69823350956091) (lf 1013431976714764448) (lf 3424599)) (node (lf 10805829787) (lf 1646665) (lf 140203907735727) (lf 3473791)) (node (lf 1333091880732491784) (lf 132506252353681) (lf 14093884496544902398014) (lf 105564659515436))) (node (node (node (lf 79791760533807327459983364) (lf 138553498501216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 20669939748) (lf 139103053766813) (lf 3375413)) (node (lf 153933775577110) (lf 12819325103) (lf 1612349146650951718) (lf 3391845)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 1085498367919587536) (lf 16912449543)) (node (lf 11068532859376786292772) (lf 120960776315076) (lf 3293443) (lf 13893058618))) (node (node (lf 112711552966797) (lf 12416524441) (lf 69825498701915) (lf 3506497)) (node (lf 50031738724379) (lf 106115691421857) (lf 8389501035) (lf 3211631)) (node (lf 88521223381137) (lf 14832738501) (lf 1900760) (lf 138548666662936)) (node (lf 7449468971) (lf 118761685827734) (lf 3326221) (lf 131954281152576))) (node (node (lf 3288604689) (lf 12752216218) (lf 140202699579551) (lf 3195211)) (node (lf 121508719730843) (lf 4899512325) (lf 132507057627309) (lf 3539315)) (node (lf 368677) (lf 53331750395977) (lf 1711436586065690716) (lf 139648446742556)) (node (lf 26941055115281) (lf 6241869907) (lf 3490073) (lf 123158724870216)))) (node (node (node (node (lf 319495) (lf 123159530176596) (lf 319495) (lf 319495)) (lf 132503030833321) (lf 53332555702301) (lf 3506473)) (node (lf 47830836371475) (lf 69823216705567) (lf 7315431461) (lf 3277149)) (node (lf 12819095707) (lf 1477224663142154308) (lf 62129856946225) (lf 10469212167)) (node (lf 1044936280432255112) (lf 5704933395) (lf 140203773386943) (lf 13892943916))) (node (node (node (lf 110512261177481) (lf 17046683750) (lf 110512261177481) (lf 110512261177481)) (lf 20669939748) (lf 139103322218701) (lf 3506485)) (node (lf 119307280507029) (lf 140200551866527) (lf 16175145129) (lf 3539301)) (node (lf 53330676293661) (lf 14631420108) (lf 1085497268139327664) (lf 94568200896536)) (node (lf 103365905588364) (lf 120960574849172) (lf 3449251) (lf 12483084346))) (node (node (lf 9961593105864873607174) (lf 12953526441) (lf 69825498701855) (lf 3195205)) (node (lf 10404368998033204142098) (lf 869299194305118368) (lf 7584194637) (lf 3342703)) (node (lf 123708011454621) (lf 15906480269) (lf 15571026104) (lf 102265050841116)) (node (lf 91277957943850287122169894) (lf 15101272279) (lf 3260687) (lf 1695811))) (node (node (lf 11879456909) (lf 103916399599773) (lf 1843297) (lf 3178833)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 138554371571884) (lf 3219847)) (node (lf 1324083581899038726) (lf 62127843385361) (lf 208915598770268) (lf 11274838056)) (node (lf 62125695672337) (lf 6107586587) (lf 3375389) (lf 139651399532616))))) (node (node (node (node (node (lf 548869) (lf 15033172047) (lf 548869) (lf 548869)) (lf 91880723694654925561987088) (lf 1810525) (lf 3440927)) (node (lf 14027202705) (lf 139101174472861) (lf 12986944728738600452128) (lf 3391829)) (node (lf 2080595991) (lf 56630687899719) (lf 62129856897071) (lf 3473789)) (node (lf 26940786663433) (lf 123709085556937) (lf 139104060407996) (lf 117659019165736))) (node (node (node (lf 40133852209157) (lf 123159664394326) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607913) (lf 68725718491165) (lf 3440941)) (node (lf 14429659287) (lf 106115691405471) (lf 195720318058532) (lf 3408225)) (node (lf 1318945) (lf 8560262142083443769540) (lf 1657386792661942320) (lf 13422362631)) (node (lf 1342130966160048171) (lf 1744981) (lf 140203706269886) (lf 131952938975276))) (node (node (lf 42333143965709) (lf 12752191638) (lf 139103053717661) (lf 3309887)) (node (lf 101715631349897) (lf 1441187619047604256) (lf 7315742763) (lf 3506535)) (node (lf 87045020344130017658339344) (lf 6241755205) (lf 1007667) (lf 10201194520)) (node (lf 1062952877965025420) (lf 12618104422856248672278) (lf 3178761) (lf 109964048269376))) (node (node (lf 1187857) (lf 11585104751532957909034) (lf 123710025195735) (lf 3342663)) (node (lf 119857371906203) (lf 581699) (lf 8389501005) (lf 3482023)) (node (lf 8265006124671624741008) (lf 778319) (lf 8389615675) (lf 13892812828)) (node (lf 26941189365801) (lf 14564368585) (lf 3211543) (lf 16107044931)))) (node (node (node (node (lf 4630585349) (lf 16107044943) (lf 4630585349) (lf 4630585349)) (lf 106114751783085) (lf 68725718605909) (lf 3211559)) (node (lf 117108525703317) (lf 1564735) (lf 1585320401323032608) (lf 3539285)) (node (lf 6375596055) (lf 117661570236615) (lf 110620845065368920025317422) (lf 3383707)) (node (lf 10920688686960707141640) (lf 132506252353737) (lf 69826438225983) (lf 138549740404776))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 8855234388183685070992) (lf 139103322218715) (lf 3178801)) (node (lf 18143619768329) (lf 17114341567) (lf 65427854647335) (lf 3514795)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 132507192074417) (lf 15033171975)) (node (lf 59926672416811) (lf 186922681647172) (lf 3227907) (lf 12482797626))) (node (node (lf 95118293082253) (lf 12953526441) (lf 9298167940976408625308) (lf 3408193)) (node (lf 32437673631771) (lf 1441187619047604256) (lf 7584194667) (lf 3195245)) (node (lf 106113677910169) (lf 7315496973) (lf 8523800663) (lf 123155503644696)) (node (lf 4228259887) (lf 122060287959238) (lf 3178765) (lf 117660629778496))) (node (node (lf 2214731785) (lf 104466222637210) (lf 140202833862815) (lf 3457353)) (node (lf 10478164982626875817996) (lf 5167980613) (lf 110016824881924623630434348) (lf 3391859)) (node (lf 335909) (lf 1827023) (lf 8255266875) (lf 10469818396)) (node (lf 62125695688745) (lf 14564270233) (lf 3408153) (lf 13893173320)))) (node (node (node (node (lf 9592613182895642705925) (lf 17046683727) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 132504104607919) (lf 68725987057749) (lf 3408169)) (node (lf 17044108140563) (lf 69823350956079) (lf 1013431976714698912) (lf 3473751)) (node (lf 10805829783) (lf 44535120453701) (lf 131957436039342) (lf 3506559)) (node (lf 101166882300040) (lf 8265082710607389065360) (lf 14093884496544365527102) (lf 11543273516))) (node (node (node (lf 79791760605864921497911300) (lf 139653010145376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 20669939748) (lf 123709890928845) (lf 3391797)) (node (lf 153933305790472) (lf 12819325087) (lf 1612353544697462822) (lf 3424613)) (node (lf 53328528777241) (lf 1695949) (lf 1085498367919587504) (lf 17046683655)) (node (lf 11068532859376786292748) (lf 990910679573102740) (lf 3326211) (lf 116560715481146))) (node (node (lf 112160656195725) (lf 1515689) (lf 53332690034719) (lf 3522881)) (node (lf 32437673615379) (lf 106115557171361) (lf 7315742765) (lf 3244399)) (node (lf 106113677893785) (lf 15906480325) (lf 1900728) (lf 139648178307096)) (node (lf 4228243495) (lf 123709622509781) (lf 3162383) (lf 138551351017536))) (node (node (lf 5436088337) (lf 106115557187757) (lf 8265145767599913156766) (lf 3244363)) (node (lf 103914654638229) (lf 5704884293) (lf 139104127393965) (lf 3252619)) (node (lf 3020201989) (lf 62128917192781) (lf 208915598884972) (lf 94569274638376)) (node (lf 62125695672361) (lf 6241869851) (lf 3522841) (lf 13422608456)))) (node (node (node (node (lf 581639) (lf 14227914836) (lf 581639) (lf 581639)) (lf 106114751766673) (lf 68725987057693) (lf 3522857)) (node (lf 10256524826167014998022) (lf 11732417495893935505438) (lf 23891640388) (lf 3342685)) (node (lf 14966579355) (lf 1477220814650114056) (lf 62129856716849) (lf 11274616839)) (node (lf 1044936280432255112) (lf 6107619411) (lf 17114710238) (lf 116559775957036))) (node (node (node (lf 110512261243017) (lf 138554572243056) (lf 110512261243017) (lf 110512261243017)) (lf 2523172) (lf 123709890863261) (lf 3522869)) (node (lf 88520954929289) (lf 17114325167) (lf 132506789159081) (lf 3359079)) (node (lf 35736342700049) (lf 1679437) (lf 1007735) (lf 102264782405656)) (node (lf 129754989985965) (lf 990910679573102740) (lf 3482023) (lf 131953878499386))) (node (node (lf 1302673) (lf 12953526425) (lf 69825364451415) (lf 3227973)) (node (lf 10404369013426501148690) (lf 869299194305052832) (lf 7584194605) (lf 3375473)) (node (lf 106113677861009) (lf 8707854109071898083468) (lf 15571026104) (lf 105563585773596)) (node (lf 12819243183) (lf 14564384969) (lf 3293455) (lf 14227767363))) (node (node (lf 10805715081) (lf 139100906021037) (lf 53332690051153) (lf 3260753)) (node (lf 2214846491) (lf 13691846853) (lf 1957999) (lf 3375485)) (node (lf 1324114368627269638) (lf 62128917192721) (lf 139104127525053) (lf 109962437656616)) (node (lf 35737416572945) (lf 14967087323) (lf 3391773) (lf 14227767375))))) (node (node (node (node (node (lf 1161964988953313284) (lf 15034081376) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 91882494582086001678942224) (lf 53332555817045) (lf 3178785)) (node (lf 1812127763) (lf 139100905906333) (lf 1585320401457348640) (lf 3424597)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 69826572574767) (lf 3506557)) (node (lf 26940786647049) (lf 132505178579145) (lf 139104060407996) (lf 123156577386536))) (node (node (node (lf 40134925950981) (lf 14362132566) (lf 40134925950981) (lf 40134925950981)) (lf 132503030800529) (lf 105180088500219139439820828) (lf 3457325)) (node (lf 14429708439) (lf 140200686117051) (lf 195720318058532) (lf 3440993)) (node (lf 18144022470681) (lf 7969930299079227113608) (lf 1657386792527724592) (lf 1695751)) (node (lf 1342130966965370923) (lf 51132995625029) (lf 3162371) (lf 138550008840236))) (node (node (lf 24740957888517) (lf 1507478) (lf 139103053652125) (lf 3326271)) (node (lf 7969822190145161576584) (lf 175926223028272) (lf 7449960491) (lf 3539303)) (node (lf 87046200935750735069642768) (lf 7315497029) (lf 679987) (lf 13892780056)) (node (lf 1433647) (lf 12618104419007622332438) (lf 3211529) (lf 12885549120))) (node (node (lf 1140957193) (lf 11585104751532957909018) (lf 140202833862875) (lf 3375433)) (node (lf 1286173) (lf 680003) (lf 8389500973) (lf 3506545)) (node (lf 3020234789) (lf 909391) (lf 8523833451) (lf 116558702215196)) (node (lf 35737416622125) (lf 14564368537) (lf 3227927) (lf 16912449603)))) (node (node (node (node (lf 2483134469) (lf 16107823216) (lf 2483134469) (lf 2483134469)) (lf 132503030849709) (lf 51133398294557) (lf 3227943)) (node (lf 10470228117) (lf 35738356244527) (lf 123709890961569) (lf 3359063)) (node (lf 6375858207) (lf 13826064583) (lf 110621361578709332567638062) (lf 3408255)) (node (lf 1333088032240467976) (lf 123709085524113) (lf 14093884496544902529118) (lf 139649252048936))) (node (node (node (lf 40134926082057) (lf 15033221216) (lf 40134926082057) (lf 40134926082057)) (lf 483379) (lf 139103053766869) (lf 3211569)) (node (lf 1261025489527685128) (lf 140200686117039) (lf 1612353545167495238) (lf 3539297)) (node (lf 53330676293663) (lf 8560262142083443753096) (lf 132507057856721) (lf 835591)) (node (lf 59926672416805) (lf 1531274456545771588) (lf 3252619) (lf 109963645616186))) (node (node (lf 112710479126669) (lf 12953526425) (lf 1826911) (lf 3440961)) (node (lf 32437539397651) (lf 175926222913568) (lf 68727060930667) (lf 3342701)) (node (lf 123705863954585) (lf 14832771277) (lf 7986798679) (lf 10201382936)) (node (lf 7449485359) (lf 999917878962077846) (lf 3195149) (lf 123158187999296))) (node (node (lf 3288473609) (lf 104466222637210) (lf 140202699612375) (lf 3490121)) (node (lf 1279072873855819788) (lf 5704851525) (lf 139104396091597) (lf 3424627)) (node (lf 2751766533) (lf 1958095) (lf 8255135803) (lf 131951865233436)) (node (lf 62126769446959) (lf 8265118743802991411352) (lf 3424537) (lf 116561655005256)))) (node (node (node (node (lf 73735) (lf 17047347326) (lf 73735) (lf 73735)) (lf 106114751766697) (lf 53332555767837) (lf 3424553)) (node (lf 47830433718291) (lf 69823350956063) (lf 1013431976446263456) (lf 3490135)) (node (lf 14966595743) (lf 40136939708425) (lf 1974385) (lf 3539327)) (node (lf 127555698294953) (lf 5839167571) (lf 14093884494345342271550) (lf 109962706092076))) (node (node (node (lf 92919001391241) (lf 16107044966) (lf 92919001391241) (lf 92919001391241)) (lf 2523186) (lf 139103322218709) (lf 3424565)) (node (lf 1261025489527685128) (lf 17114325179) (lf 13208400242012120989734) (lf 3457381)) (node (lf 35736342732817) (lf 1794253) (lf 1085498367919390896) (lf 85772107743256)) (node (lf 11068532857727317475340) (lf 120960776315028) (lf 3350935) (lf 117660227125306))) (node (node (lf 385031) (lf 1515673) (lf 69825498701911) (lf 3547567)) (node (lf 50029859659795) (lf 7121298999747529801888) (lf 68726792478765) (lf 3285391)) (node (lf 106113677893777) (lf 13758931085) (lf 1769656) (lf 92369446043676)) (node (lf 7449468967) (lf 119311441764553) (lf 3211535) (lf 139650862661696))) (node (node (lf 5436219409) (lf 106115557187741) (lf 9371954918371161129118) (lf 3260747)) (node (lf 8117414157133615939732) (lf 5704818693) (lf 138554573168844) (lf 3449251)) (node (lf 303109) (lf 62128917192777) (lf 208915598884956) (lf 102265856147496)) (node (lf 35737416605713) (lf 8255168603) (lf 3195163) (lf 131954818023496)))) (node (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 68725718556749) (lf 3195179)) (node (lf 10256777031044682629126) (lf 11732696719070832476190) (lf 23891640356) (lf 3211615)) (node (lf 12819095703) (lf 1477224663142154248) (lf 62129722499121) (lf 11543085063)) (node (lf 32438747504683) (lf 5839151123) (lf 17114710206) (lf 117659287601196))) (node (node (node (lf 92369178460297) (lf 139654083887216) (lf 92369178460297) (lf 92369178460297)) (lf 12819308695) (lf 139103322218653) (lf 3359035)) (node (lf 119307817394327) (lf 17114325151) (lf 15638012073) (lf 3408231)) (node (lf 53328528744465) (lf 5436448837) (lf 974931) (lf 105563317338136)) (node (lf 129754184654988) (lf 1761367) (lf 3514795) (lf 138550948364346))) (node (node (lf 1433745) (lf 12416524441) (lf 52232909938719) (lf 3162439)) (node (lf 102815008792731) (lf 869299194036617376) (lf 68727060930637) (lf 3408241)) (node (lf 123708011454617) (lf 1695823) (lf 8523849851) (lf 10469531676)) (node (lf 16040468655) (lf 14564384921) (lf 3326223) (lf 14362001475))) (node (node (lf 11879456905) (lf 139100906021021) (lf 53332690051105) (lf 3342673)) (node (lf 2214846487) (lf 14228717765) (lf 62129856929895) (lf 3391869)) (node (lf 1384489) (lf 101553310987325458780586000) (lf 16980476124) (lf 11274936360)) (node (lf 62126769446953) (lf 14832853147) (lf 3440925) (lf 14228774996))))) (node (node (node (node (node (lf 872488965) (lf 835663) (lf 872488965) (lf 872488965)) (lf 91882494649641645491191824) (lf 68725987057755) (lf 3277089)) (node (lf 5570256915) (lf 864795044787617948) (lf 12986944728738600452128) (lf 3473749)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 69826438324327) (lf 3539325)) (node (lf 10920688686960707141640) (lf 132506252353741) (lf 2089087) (lf 11275124776))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607889) (lf 105181121531399715726917660) (lf 3522861)) (node (lf 117658348617879) (lf 12953575599) (lf 65428391780391) (lf 3473761)) (node (lf 35736342749213) (lf 8560226109437932765320) (lf 132507192107241) (lf 14227767303)) (node (lf 1417261) (lf 1531274456545771588) (lf 3187075) (lf 139649520484396))) (node (node (lf 9887797112474236461060) (lf 12752191638) (lf 8265136760400524181660) (lf 3350935)) (node (lf 7969822190145161560200) (lf 175926223028256) (lf 13355992209000642732074) (lf 3359083)) (node (lf 106113677910173) (lf 5167947789) (lf 1666398940255895602) (lf 116558433779736)) (node (lf 3288719403) (lf 12618104422856248573974) (lf 3227913) (lf 13893107776))) (node (node (lf 3288473613) (lf 11585104749883086422042) (lf 140202833862871) (lf 3408201)) (node (lf 1279039888305635340) (lf 1613893) (lf 7315497005) (lf 3539313)) (node (lf 3020234789) (lf 1712335) (lf 8523833435) (lf 117658213859356)) (node (lf 62125695688749) (lf 15101272265) (lf 3277079) (lf 17046683715)))) (node (node (node (node (lf 4630618117) (lf 16912449615) (lf 4630618117) (lf 4630618117)) (lf 106114751783081) (lf 68725718605853) (lf 3326247)) (node (lf 14228324501) (lf 35738356244511) (lf 1013431976714764496) (lf 3408215)) (node (lf 86441664369572614550798358) (lf 14362984647) (lf 110621361574202983892762670) (lf 3441023)) (node (lf 1333091880732508168) (lf 132505178546321) (lf 14093884496544902529086) (lf 102266124582956))) (node (node (node (lf 79790579942186610048679940) (lf 131956428636256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 417811) (lf 121510733455517) (lf 3309873)) (node (lf 1261025489527685128) (lf 140200686117023) (lf 1612353545167495206) (lf 3375461)) (node (lf 18143888220177) (lf 630851) (lf 132506789224625) (lf 16107044871)) (node (lf 11068262641749675245580) (lf 186923151433796) (lf 3285391) (lf 12482895930))) (node (node (lf 112711552868493) (lf 1581241) (lf 53332690034775) (lf 3473729)) (node (lf 50029725442067) (lf 106115691421873) (lf 62129722712109) (lf 3162479)) (node (lf 123708011454623) (lf 15906513101) (lf 15638143161) (lf 131951596797976)) (node (lf 4228243499) (lf 122060287959190) (lf 3244301) (lf 12885737536))) (node (node (lf 5435957257) (lf 12617998490) (lf 140202699612319) (lf 3162443)) (node (lf 121506840682651) (lf 46734143692805) (lf 139104396091565) (lf 3506547)) (node (lf 3020201989) (lf 1712209) (lf 2072701) (lf 138548935098396)) (node (lf 35737416605737) (lf 6376104027) (lf 3473689) (lf 117661166649416)))) (node (node (node (node (lf 188423) (lf 117661971955796) (lf 188423) (lf 188423)) (lf 97318390276241) (lf 68725987057741) (lf 3457321)) (node (lf 47830836387863) (lf 69823216705583) (lf 1013430876934635680) (lf 3539287)) (node (lf 10671579287) (lf 44535120437257) (lf 62129856946257) (lf 10200743943)) (node (lf 127555698237576) (lf 6107603027) (lf 115457101795695841518534718) (lf 11543371820))) (node (node (node (lf 110511187435657) (lf 16912449638) (lf 110511187435657) (lf 110511187435657)) (lf 20669939748) (lf 123709890928797) (lf 3473717)) (node (lf 153933775577096) (lf 140200551866543) (lf 16175145161) (lf 3506533)) (node (lf 53328528777233) (lf 1794255) (lf 1085498367650955440) (lf 92369177608216)) (node (lf 11068532859376786243596) (lf 118761551593620) (lf 3416479) (lf 123157785346106))) (node (node (lf 385055) (lf 106115288604825) (lf 53332690001951) (lf 3178821)) (node (lf 50031738740763) (lf 869299194305118384) (lf 8389533805) (lf 3309935)) (node (lf 123705863938193) (lf 15906611405) (lf 15571026104) (lf 94568469331996)) (node (lf 7449600047) (lf 14564384981) (lf 3244303) (lf 13422362691))) (node (node (lf 10805715085) (lf 139101174472891) (lf 9371950412022486253726) (lf 3342667)) (node (lf 8117414155484147122316) (lf 97926090784102505085681668) (lf 131957301805228) (lf 3187075)) (node (lf 56628003282983) (lf 53331750363153) (lf 1711436586065690716) (lf 105564391079976)) (node (lf 62126769446957) (lf 6376087579) (lf 3277083) (lf 138551887888456)))) (node (node (node (node (lf 13745036271621) (lf 138552693194836) (lf 13745036271621) (lf 13745036271621)) (lf 132503030833297) (lf 51132995575837) (lf 3309867)) (node (lf 10671562903) (lf 12953575611) (lf 195720318058532) (lf 3318163)) (node (lf 14966579351) (lf 1477224663142137864) (lf 1657386792662171728) (lf 12482723847)) (node (lf 58827831877675) (lf 6107586579) (lf 17114579134) (lf 123156845821996))) (node (node (node (lf 109962438246537) (lf 139654889193596) (lf 109962438246537) (lf 109962438246537)) (lf 12752191638) (lf 139103053717709) (lf 3244351)) (node (lf 119307280507017) (lf 1581121) (lf 131957033337000) (lf 3424615)) (node (lf 53330676293657) (lf 6241787981) (lf 974899) (lf 10201096216)) (node (lf 1062952877965025420) (lf 65427317907479) (lf 3522821) (lf 139650460008506))) (node (node (lf 1695903) (lf 1531963) (lf 69825364418591) (lf 3211591)) (node (lf 120409073885339) (lf 869298094524989600) (lf 68727060930605) (lf 3441009)) (node (lf 123708011454609) (lf 663631) (lf 8389615723) (lf 109961632350236)) (node (lf 16040583343) (lf 123709622493385) (lf 3358995) (lf 15033172035))) (node (node (lf 11879587985) (lf 106115557073053) (lf 53332689952801) (lf 3227987)) (node (lf 4228128799) (lf 14228750533) (lf 69826572574827) (lf 3416479)) (node (lf 26940786663461) (lf 101553901283135817486237712) (lf 16980476092) (lf 13892911144)) (node (lf 62125695639569) (lf 14967070875) (lf 3490077) (lf 14362001487))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212420c1f70589 0x122a421c409089e 0xce2422c3730832 0xe9a423c431088a) (w 0x1eb43d9884985da 0x2136288859c9097 0x5260ab814900c1 0x6fa427c2fd06b5)) (q (w 0x1bdc315485184f2 0x1bfc31948538ba6 0x215e2b1857290ab 0x15f242cc5b90c69) (w 0x1bcc339485b886a 0x217600283310b56 0x10e419c485f85e6 0x1bfc34148618856))) (q (q (w 0xaac15a828690c7 0x10b421f833890cb 0x194e2e0865290cf 0x1ad2434c22d0465) (w 0x21b631b886b8dc6 0x16b42d5486f893a 0x3342e785ab800a 0x16b607680e90092)) (q (w 0x21c611682b50f59 0x1642d486f90ba9 0x3340658873800a 0x21d607680e9008a) (w 0x154a43bc6f50c99 0x1c2c35d48798972 0x21f601a819290f7 0x155243fc3910925)))) (q (q (q (w 0x220e12a888187ca 0x192c442c6ff0df9 0xce2444c2c7110f 0x8d2445c4290866) (w 0x16f4344488d845a 0x224642c8700911f 0x8b42bb8893846a 0x225e09f82c6912b)) (q (w 0x8ca44cc3dd0fdd 0x18244dc22d02d6 0x8ca44ec14f02be 0x594119489f82e2) (w 0x1642da85dc9143 0x9aa2eec6630b6b 0x1bdc2e148a381ba 0x170e02c80330ba6))) (q (q (w 0x15d2452c6e90a8d 0x223c31c48a78842 0x1ba438586fa9153 0x167a455c5470aea) (w 0x1bfc2f548ad8556 0x2cc458c633115f 0x18ee2e0863a9167 0x1c2c32448b5846a)) (q (w 0x22e6264857e916f 0x1c3c45dc6f50d21 0xb3245fc3c3117b 0x115424248c18262) (w 0x231628085209187 0x90a463c6bb095d 0x232e14588c98122 0x1c3a466c28b0481))))) (q (q (q (q (w 0x912467c6bf0dea 0x1c2c38448d18122 0x105409c848491a7 0x1afe37a86be91ab) (w 0x163c45bc8b70e11 0x236646986da91af 0xb3246dc8850db9 0x1bfc35148dd8c96)) (q (w 0x121437ec6fd11bf 0x1aa635586a891c3 0x239624288e38ca2 0xed2443c8870599) (w 0x110c2c048e7886a 0x23ae21b83b491d3 0x904122811d014d 0x175437c867091db))) (q (q (w 0x13f4477c0590662 0x15541eb88ec91e3 0x23d638586da91e7 0x38a47bc3d70aa9) (w 0x235c16248f98236 0x1ace37a86b291f7 0x151a47ec7fd00c1 0xfac2ad48ff872a)) (q (w 0x187637c861c9203 0x8c4481c8550c95 0x1e8a483c2c3120b 0x1f42111c7910446) (w 0x88e11182150432 0x122c46fc8df0d05 0x18d437a86229213 0x188637f86209217)))) (q (q (q (w 0x178c2fac6f90be9 0x243e2108576921b 0x3b2488c3950755 0x16e435249138836) (w 0x2456277857e8b73 0xfac48bc4bd0aad 0x246e37f86b09233 0x1494252891d8dba)) (q (w 0x24861078060923f 0x1802312c6e30c49 0x16ec31b46018b82 0x2496153823e9247) (w 0x1a1a493c6ab0e09 0x182494c6b50dc6 0xd64029492b8546 0x1282029c1b90376))) (q (q (w 0x24b611b835990da 0x912497c2ab0b39 0xf8c2ab493184a2 0x24d637187029267) (w 0x91a49bc6a30911 0x15042ba49398556 0x158c2ba493b875a 0x15742728572927b)) (q (w 0x18cc2db88dc927f 0x155a46ec23b0c67 0x250e1f1894184a6 0xd4e1a983510af9) (w 0x8640cd494585fe 0x125c08a81608337 0x13bc29c4947891e 0x100c2be49498432)))))) (q (q (q (q (q (w 0x8ea4a6c4c91297 0x1bfc2fd494f9206 0x254614085808bf7 0x13bc4a9c2810afd) (w 0x255e454823892ab 0xeaa4acc2b50485 0xa7c11f495b9152 0x23d647a86ba92bb)) (q (w 0x257e15682af00c1 0x16024b0c8d30df5 0x259622189638506 0xb221c1c383092d) (w 0x10f42c049678516 0x25ae25b855092d3 0x6bc0db84c30349 0x17f642c85fc834b))) (q (q (w 0x16024b6c25d1231 0x17f411d496f84fa 0x82610480608bfb 0x24aa4b8c4550b21) (w 0x119c2cf42a18542 0xadc15c80609257 0x16dc34183aa856f 0x25ce12982448573)) (q (w 0xce44bac0df04dd 0x16f62de85fe92ef 0x6dc2ffc4c90af9 0x184158826892f3) (w 0xcc24bdc26f01ba 0x140428f46718ce2 0xe5c20583ac92fb 0x374159826a92ff)))) (q (q (q (w 0x26062a185748567 0x1c04342c6f50d09 0x26162ba83ad1307 0x24b24c3c86d0465) (w 0x150c2c849898a86 0x15a4131498b8a7e 0x165429d8592931b 0x16562a283aa8b27)) (q (w 0x1bc18c498f846a 0xe541e149918636 0x46c1ff84749327 0x265e37a8700932b) (w 0x14924ccc55d0ae5 0x16a24cdc20106f6 0x11542c9499d8df2 0x19bc198499f8a02))) (q (q (w 0x77403045a78b4e 0x13b419c466f80fe 0x89c10980609343 0xee01d81989347) (w 0x18c2108c21100c1 0x125a384c7090e16 0x118c1e549a582ba 0x1fe03f8060934f)) (q (w 0x19062ec86d50c81 0x9aa4d4c059053a 0x1c2c34649ab853e 0x10d41f083ba8d1b) (w 0x4fc44385728777 0x150c29f88fa935b 0x1ac6358849c91f7 0x22824d7c0a30489))))) (q (q (q (q (w 0x1ad424e49b1845a 0x21dc2f649b38b76 0xa2c05882c3136b 0x26de12282410122) (w 0x70a4dcc6ab0be1 0x16bc33a41c380a2 0x19d634c85af8662 0x64a4ddc4bb0a71)) (q (w 0xa043d340bb8176 0x28c1288242937b 0x27061f48554937f 0xb405b49c384aa) (w 0x26ba4e3c133138b 0x95412049c984b6 0x273617683ae9397 0x12724e7c2ed1221))) (q (q (w 0x10544e649d189b6 0x275609f80b093a7 0x90a4ebc01d0321 0xbb425249d984a6) (w 0x277605183d093b7 0x23fc340870b0dd1 0x1ba61ca854d0756 0x2732457c8af0d05)) (q (w 0x4c416348ff9212 0x19ce339833093bf 0x278625089290755 0x19a24f1c3750915) (w 0x4fc18f82cb10ee 0x21dc30a49e586ea 0x6444f3c2cb10ef 0x185637a861493d3)))) (q (q (q (w 0x1ac24f5c8770321 0x1bdc2e945b78b6e 0x185a358c0590cf2 0xfac2aa45bb8b76) (w 0x27be2db864a93db 0x22024f8c25d1101 0xc0c25649f384b6 0x27de45880b693eb)) (q (w 0x8c6116816b0462 0xb1a2eac5d500b1 0x17042f949f98c96 0x17b637a85ec8b83) (w 0x17c22f9c4d70ae5 0x24d435a45f1924e 0x24d6099848a8d6b 0x15cc4fdc6b50935))) (q (q (w 0x214e429805893fb 0x82c03049ff8406 0xc0c2594a018436 0x281646d85249407) (w 0x135c41e4a078ae6 0xf642aa4a098972 0x28364c183a89417 0x248c30b4a0f8aee)) (q (w 0x248e2a283a88c2f 0xbb424d4a11846e 0xc6c37f86669427 0x15041d446838d06) (w 0x285e1f38558942b 0x104c1d44a19896e 0x287627e885c9437 0xeac50fc9290935))))))) (q (q (q (q (q (q (w 0x288e1ca8a2185da 0x15dc512c6b50939 0x740c94a278a86 0x28ae352848a9453) (w 0x15d2516c28b0491 0x28c650d8a2f9306 0x1002519c3770639 0x44c11f4a35885a)) (q (w 0x28e62648584946f 0x2dc51dc8b10469 0x28fe1f38550947b 0x5ac0c84a41896e) (w 0x8d445880ac9487 0xcc633b8330948b 0x158c33bc41b0ae9 0x156e25c855a948f))) (q (q (w 0x8d4524c8a90751 0x293643d86109497 0xf3a527c87b0df5 0x85416b4a5187b2) (w 0x2496125892494a7 0x1a4252ac4ed0af9 0x1a4624285b98b72 0xc641e0868d0cc9)) (q (w 0x1bcc2e34a578606 0x196e379865a8b8f 0x169637b85a50009 0x546025815101f1) (w 0xf0252cc55d0b21 0xf3a52dc39b089e 0x167a52ec091089a 0x265c2ba4a5f856a)))) (q (q (q (w 0x265e11a86358c6a 0x298629f853d1495 0x95c531c2ab0481 0x112c19a844894cb) (w 0x112e1ba85248893 0xf12123c09f048d 0x249c2bc4a67872a 0x5c424e46898d12)) (q (w 0x29a615582dc924f 0x29ae1b683670a6d 0x29b615d82bd00c1 0xf2a537c2211241) (w 0x21bc1194a7188ce 0x18253aca2714e7 0xc8a53bc2a9054e 0xf0a53cc351069a))) (q (q (w 0xfec1e54a7b8122 0x54c0ae844894fb 0x14e41ab833894ff 0x18d62ae86349503) (w 0xea2541c4e50af1 0x185c0c44a85872a 0x1c2c4634a87846e 0x1efc22a87b4918f)) (q (w 0xff41354a898f6e 0x176636a85d89517 0x195a320c64100b1 0x15742ba4a8d8b4e) (w 0xdac1b38494951f 0x2a4e27d85229523 0x228e03082a11145 0x2a5610d820b04fe))))) (q (q (q (q (w 0x18162e986f70c09 0xc4e24083130781 0x147a302c60500b1 0x116c4774a9789f6) (w 0xad41344a9988be 0x214254ec2791537 0x9e44bd404b8096 0x25ee0b5873690a3)) (q (w 0xf3254fc24d048d 0x1c042ba4aa18146 0x1c2c35d84ac9547 0x2a9626481ba8d77) (w 0x15d2553c2510481 0x224411d4aa9941a 0x8d2556c5751557 0xfec2cf49239246))) (q (q (w 0x2ac61268242955f 0x182559c0a50485 0x83c16c8ab5828e 0x11341e54ab78442) (w 0x2aee06f826c9573 0x18255ec27904d1 0x2292106c21f041a 0xac412048a58e16)) (q (w 0x2b064528630957f 0x11942cf4ac3911a 0x18f6385863c958b 0xb52563c86b0949) (w 0x16a40024ac9853e 0x7fc320829a8b53 0x7ac2c68521021a 0x16aa320c58f0a42)))) (q (q (q (w 0x2b361178acb82d2 0x168a567c29f05b5 0x10844cb4ad18556 0x144ce85e2932f) (w 0x17662ec8058933b 0x15d2569c4670921 0x14042574ad5942a 0x2b661c6806095af)) (q (w 0x11ca4cac36b1329 0xdac23b447386d6 0x11d61b5847488ef 0xe4a289c36d0a25) (w 0xdb4337439386ce 0x168e15a85a28cdf 0xe0204ec0170139 0xd7c1be438186be))) (q (q (w 0xc1600d830486fb 0xc22183c01b060d 0x5401743098036 0xc600a8030805f) (w 0xbda019c0150065 0xd8c23042f785c2 0x143e1b2850e88c3 0xdfa285c3650a15)) (q (w 0xd94286437f86be 0xe8617283a08a1b 0x5e204dc0170135 0x640bd41798032) (w 0x170e00a85c282f7 0x2a0252bc54d14ad 0x16cc0024a6b94d6 0x162d880048b67)))))) (q (q (q (q (q (w 0x162009c5bf0025 0x174c02c45b18bae 0x1662ed80588b7f 0x2222e9c5e10111) (w 0x180c08740898bbe 0x76631481d8821f 0x131a1d0c67f0741 0x1b2426345d78d8e)) (q (w 0x176e3758546898f 0x151a2efc6ed0a8d 0x1bbc2a345e18de2 0x22638580888a8f) (w 0x175a0ecc70b03b1 0x1b8c33545d78e16 0x18a637186c08c07 0x19b2335c6e30dc1))) (q (q (w 0x1aac34a466d8d56 0x174e35585d28cff 0x19a22edc6ff0bb5 0x1bd42ef46698dea) (w 0x189e32a86268bbf 0x4a30dc6550c35 0x1bdc32e40138caa 0x182637b86088cab)) (q (w 0x16fa32ec6f70d9d 0x1be42e645bf8dee 0x196637c86588b9b 0x16a234ac6f90d95) (w 0x1be433845a98df2 0x198637986608ce3 0x18322f2c6f30bc9 0x1bcc1d0460d8de6)))) (q (q (q (w 0x19ee36a867a8743 0x162002c69f0009 0x191c2e440598d3e 0x174632385d08b93) (w 0x1912307c6470c1d 0x191c2d946458c8e 0xc1617183048b67 0xc22183c2e3060d)) (q (w 0xd84182430985c6 0xc1e1b08306860b 0xc32184c3610611 0xda4185430d86d2) (w 0xc3e1b4830e8617 0x191e2d584e30ce5 0x1e2234fc16b0ea9 0x8bc2d546ab89ae))) (q (q (w 0x1b1e15a82708d83 0x18401a82170325 0x914120809f0562 0x82610b82088563) (w 0x1b260f684cd11dd 0x1b2e3be877910e5 0x1b3e20d813901d1 0x2da36ac1670321)) (q (w 0x132424e46e1936a 0x1bae0fb85248dc7 0x1492376c16713a1 0x17b451546ef83e6) (w 0x1bce0b3849c8de3 0x1bd6145844d0b3d 0x1bde41483db0fed 0x23ba37cc1ef0589))))) (q (q (q (q (w 0x180c2f746ff86e6 0xb40fe89e48bdf 0x27461ed85508e17 0x22824f2c4db13b5) (w 0x21d2515c64b10aa 0x18e42de80ed0082 0x2a061ed87c290eb 0x1e8a56dc3990751)) (q (w 0x6da4d0c7991342 0x642020c1f10082 0x4f405b41f1805a 0x11644774add804e) (w 0x13bc2c14adf88a2 0x1282571c28115c3 0x14042c74ae585da 0x152c4b84ae78a92))) (q (q (w 0x2ba6573874c92e3 0x13fc3384aeb91a6 0xb1445b8ae695db 0x1482577c5690522) (w 0xdd448f4af189f6 0x2bc248fc1f309b6 0x22f41e04af18cd6 0x17fc24e48bd8b1a)) (q (w 0x1282579c63710d6 0x15a45734af585ce 0x1e7257cc82d15ef 0x15a44b84afb82ce) (w 0x2bfe01687c295fb 0x1b92580c4150751 0x11d41e54b038d52 0x24742904b05814a)))) (q (q (q (w 0x2c2634685e8960f 0x2c2e1ca89d50786 0x2c3609f81310ed1 0x2ca587c8cd0589) (w 0xa444b84b118122 0x17fc2924b138ad2 0x17ac43189cc962b 0x128258bc9c7082a)) (q (w 0x21ac2504b198d72 0x246c3334b1b8d0e 0x2c7e18d84a1163b 0x246c2504b2185da) (w 0xa4c14a85b09647 0x2c9e0b288dc964b 0x8dc25686290c6d 0x2ca633086c1060a))) (q (q (w 0xf42595c5010a92 0x240c1634b05960a 0x2cbe319888c965b 0xeac0078347008d) (w 0x2cce14285809663 0x127259ac6170321 0x540594b3782d6 0x132459b4b39802e)) (q (w 0x1db259ec57d1677 0x2c0259fc28509de 0x2544394b41872a 0xa445964b43812e) (w 0x22c44e24b45911a 0x2bcc11d4b478476 0x12dc3d64b4982d6 0xf643e54b4b8f76)))))))) (q (q (q (q (q (q (q (w 0x1f1c19c4b4d8f9a 0x2d461278552969f 0x2441244b538f22 0x2d5e43586ec96ab) (w 0x2d660b2823b0c6e 0x2d6e4168b411049 0xb7c16c82a91401 0x2b925afc24f16bb)) (q (w 0x2d8e31b8b6190d6 0x11c0cf85a70b95 0x8da2d3c1b70362 0x1adc31d888f0b2a) (w 0xbda2cac4a10d72 0x4c45974b65951a 0xa2c27d859c96cf 0xa444ef4b698a42))) (q (q (w 0x2dae579823293bf 0x1bca5b6c8d90a41 0xa642c84b6f8992 0x13fc265852096e3) (w 0xe5c20283a896e7 0x2dde04880b096eb 0x16325bcc4cb0939 0x17825bdc5010a92)) (q (w 0x2df62b483950a96 0xbd43398b2b106d 0x12845728b7905e6 0x223c4358b7d16ea) (w 0x8dc31c86370c76 0x203c3f2873102d6 0x4fc5974b2b845a 0xf9c2aa4b7d83fa)))) (q (q (q (w 0x5ac0f887f716ff 0x16ec5958831049e 0x20da595c88d0c6e 0x78416e828b15ee) (w 0x223431888d31656 0x298c41f4b2b849e 0x2cae3a8824f1656 0x20a428784a71325)) (q (w 0xdf422684670a46 0x12841f382f30922 0x2de454380ab0fee 0x20c40b58a4303e2) (w 0x16d433e86d9107e 0x192c1628291051a 0x1a342dd886b0cd6 0x215409f81290276))) (q (q (w 0x223459786310c6e 0x8b459587d303fa 0x1d444078731103e 0xdd447f44a78f7a) (w 0x1b6625b8b508a1f 0x21ac0b58ae50fee 0x2b92543c88d0c6e 0x844394b2b82d6)) (q (w 0x2dc04b809503d2 0x4fc4ea8add165e 0xf6c1f388291062 0x26e440787e50e62) (w 0x12dc2a8888d0c72 0x2cac3fb4b819076 0x223431b886b1702 0x2a1e41d8a870fa6))))) (q (q (q (q (w 0xa4458988b7058d 0x1ef42538a869703 0x129e5a4881f0ea2 0x2c042c082830ea9) (w 0x2d72543c639111e 0xe545434b498502 0x5c43c187850472 0x227a543c3db07ce)) (q (w 0xdd458a86e70c76 0x2d243b98a870ef6 0x8b412785550efe 0x18f40d4898c962b) (w 0x122c43a86a10472 0x1d543c684150266 0xb74141828b0556 0x2c540f081e705be))) (q (q (w 0x1de438d877d06ea 0x2d243b98a870ef6 0x8b412785550efe 0x21d64ad82388353) (w 0x256e1ca817105da 0x6a43c283d90f06 0x15541168a870ef6 0x1dfc1278b490ee6)) (q (w 0x2a1e176892c8353 0x1e2425b81710ef6 0x2d445a487730352 0x6a6116877f049e) (w 0x16040fb82850ee5 0x4fc5808b2f0eaa 0xf9c3c18785072a 0x223431c888f07b6)))) (q (q (q (w 0x122437a878c962b 0x4fc1ba8b45058e 0x215432586390d52 0x273c3c14b5d911a) (w 0x12825c2c3d91707 0x170c0058b8782ea 0xb1c10081ed051e 0x8b409f8b2f147a)) (q (w 0x2154325863710d6 0xa4457b4b89911a 0x16742648a969717 0x2e2c3c68a6d0afa) (w 0x1e1424b836f071a 0xc4458a87871712 0x18c4469877f0efa 0x1ddc44686370cd6))) (q (q (w 0x2e143bd4a978352 0xeac1748670962b 0x298427f83f30baa 0x4a409d81ed0a7a) (w 0xb142c8859304ca 0x8b42b48291168a 0x223c31888d30c7a 0x223442a864b0c72)) (q (w 0x1e342338b8285d3 0x2c54248844d05d2 0x2a5c3bd8b5d0f0a 0x223c3bc871b0efa) (w 0x6a43bb888d0c72 0x1b414685c285d3 0x28f416380970016 0x4fc4ea83ab165e)))))) (q (q (q (q (q (w 0xf9c3c18785072a 0xc4425b855107b6 0x223c4dc822d0efa 0x223442a864b0c72) (w 0x2c562ff849a952f 0x1e2454b877b05da 0x223431b886b05d2 0x1e0439b81a90eee)) (q (w 0xba626c86728353 0x2a5e343886b1629 0x1c3a0d4c1a90ee9 0x18a425645df8bbe) (w 0x1dfc19c4b158e22 0x129c0d4878a96bb 0x2e0e17986708353 0x16a45c2c3991149))) (q (q (w 0x2de45c184a09713 0xa5c282858e9707 0xdcc5764b8d8ad2 0x19c2576c5250a42) (w 0x7cc57684cf09c2 0x15a422c8b70899f 0x2bb617288a489c3 0x2dc61b283630b19)) (q (w 0x16425c4cb890ba9 0x2725c7c0ff0202 0xfbc1d4499d933a 0xa341624b91872e) (w 0xa3c1634b9383d2 0xb841d54b958252 0x1a642134b9785ca 0xd0c1d54b998b5e)))) (q (q (q (w 0xd8c24443438752 0x12642904b9b86be 0x7ac0e981d70312 0xd7c1b28522973b) (w 0x5c00a80b4973f 0x2e8e20284849743 0x22325d2c2910df1 0xd0c5cc4ba78c76)) (q (w 0x2e465c883a91733 0x1d325d4c139058d 0x4dc2454bab95ee 0x9c09d80b6975b) (w 0x2ec60b5823a975f 0x1e425d9c6c10ce5 0x16725dac1f303fa 0x13ec4974bb78516))) (q (q (w 0x2eee40683389773 0x1f425dec4ef09e6 0x8ca5dfcb4f09da 0x1cd25e0c22d12f6) (w 0x1ff419c4bc3850a 0x2f1e32d85b0978b 0xa445e4c1fd0589 0x124422685909797)) (q (w 0x204419c4bcd91a6 0xdf6358837c979f 0x16cc358c3990755 0x136426584990662) (w 0x2f4e028835a97a3 0x68a5eac2f309d5 0xd0c1984bd7898a 0x2f662a0856b0ada))))) (q (q (q (q (w 0x2f6e010816d0321 0xf125eec13b0b61 0x16a42e24bdf8d1a 0x13f425640338066) (w 0x2f8e0fb877297c3 0x2f9659c8b9711dd 0x2f9e20e84dd0ae1 0x163a212c6750849)) (q (w 0x22142f9467589fe 0x2fae09d82cc97d3 0x1f7c4774bed83f6 0x1f8c4774bef8e56) (w 0x18bc1034bf18e5e 0x13442b9420780b2 0xbd40b684a08c5f 0x4a40eb88ee97e7))) (q (q (w 0xb142af8561083a 0x2fb42b98579059a 0xc125fac1fd0a42 0x19cc33088ef08be) (w 0x7a414982c497ef 0x2fee09f82cc97f3 0x3ec1324bfd83de 0x2ffe2b188a681f7)) (q (w 0x30060ea81cd0311 0xb1a103c1c9040d 0x26b207dc28f01f6 0x200c5f74c0383de) (w 0x1c0434283ae97df 0x93c53b82d8980b 0x93c15582d8980f 0x302e1ca8a1a9813)))) (q (q (q (w 0x496065812501d1 0x1a1a460c1fd1181 0x1a0c1d54c0d8c06 0x1a0e17182e505c2) (w 0x30162098c050ae1 0x303e4168a0b1049 0x30463cf827f0ed1 0x2612569c3d915a5)) (q (w 0x27124c2c3970816 0xf9c24b4c138262 0xf642a84c158716 0x306627286f2982f) (w 0x223460dc8911279 0x1c0434289cc983b 0x8ca60fc4130aea 0x135c0b585731122))) (q (q (w 0x15cc46d851e9843 0x152c22a858c9847 0x21ac3818572984b 0x30a660c84e5184f) (w 0x2fd2615c4fb0959 0x2164335864b0e02 0x5ac11d863710aa 0x236c2904bf589ae)) (q (w 0x147a616c99911b7 0xb7a46cc58d11b2 0x221c2bc4c2f84fe 0x19cc22e85b0910f) (w 0xf1c1ce85ab08bb 0xe7442e4c31878a 0x134c3794c338736 0x30de01080b6986b))))))) (q (q (q (q (q (q (w 0x30e621484650921 0x124424b846b15b1 0x30ee1c3849695b3 0xbec1d84c3d8866) (w 0x2a144e686f6987f 0x310635188630def 0x12dc3c58b170fed 0x1bda621c54f10f2)) (q (w 0x12f43fb83751212 0x210c33949099076 0x5ac11b8b790d82 0x17044358c3706e6) (w 0x1bdc34586870c76 0xdd43fb83db1052 0x24243c58c410916 0x4cc40787e50e62))) (q (q (w 0x20c4621883b082a 0x17762ee83048def 0x1212484c24f0aa9 0x26e435480b114ba) (w 0x287650e84ac9883 0x287418285a90cbd 0x310e17a82f3143b 0x5b426c84cb10b9)) (q (w 0x1adc62184a10936 0xe544148c410d86 0x1cc429e83970732 0x12ba0b6c80f0fca) (w 0x128424d81810a2e 0xc941e7830e9887 0xdbc00e8c4305ce 0x15341e788289887)))) (q (q (q (w 0x21ac340887b1886 0x24424580b70d0e 0x113434585c10162 0x2c0434286a5090a) (w 0x20dc099841502da 0x2c5c3fb84b71076 0x1fda0b6c8310dee 0x12e425e883b0a1e)) (q (w 0x1054099816d0f16 0x5dc2ee416d9062 0x16522eec4af095a 0x2c5e17686f782d6) (w 0x12dc621c78b0fee 0x19843394c458972 0x21b411d4c47860a 0x1242e685d49893))) (q (q (w 0x3a407681051897 0x2c40848be4989b 0x5dc26d8c4d081a 0x2de424e82c3004e) (w 0x21ac3268a430312 0x26e42de888f0b76 0x8ec31c863710b2 0x1f4c0b5813103fa)) (q (w 0x203c3988b7f049e 0x12fc37b82f305ea 0x5f4622883b02da 0x5a44394c4f906e) (w 0x17b432688c098a3 0x218c4c74c539826 0x145c18c4c5590aa 0x1a1c43d8603095a))))) (q (q (q (q (w 0xc0c51189110d02 0x29c262bc2ed0a9a 0x31542f54c5987b2 0x282a62dc1310162) (w 0x315c4148c5d84a6 0x1e2c25e87f7106e 0x5b4622883b189e 0x154425b830c82db)) (q (w 0x8461128210988b 0x21d6004800b10e9 0xeaa627c175046d 0x218c11b8c5f8022) (w 0x21d405b85eb10aa 0xb3400486e090eb 0x24a42524c6191ba 0x31961eb83ca98c7))) (q (q (w 0xb1c633c9031119 0x10845068bfe98d3 0x2ffe335864e941b 0x31a635c13f1479) (w 0x4b41634c6d8246 0xf5c544848498df 0x27ac1664c718f6e 0x30ae615859a93d7)) (q (w 0xd4c17d4c7390f6 0xed41a882fa98eb 0xd465ff82cc85f7 0x1a9a63bc1fd03e1) (w 0x2c0c2924c798c06 0x10d42c04b038916 0x31f633f86c298f7 0x219a63fc1330161)))) (q (q (q (w 0x2c2405848678f62 0x219c2c04c818786 0xdd409c8b029907 0xf842aa4b03882a) (w 0xe541d1884a990b 0x1e3c0b889e0990f 0x94c3ba4c89850a 0x1a2c2e08c131917)) (q (w 0xe5464487591222 0x95439d4c8985da 0x305c3da8c89191b 0xea445780b09913) (w 0x28fc3d648af8262 0x32262a9857f1912 0x1dd462b84b90f75 0x1a2c2e08c130f72))) (q (q (w 0x100c21e8c870eb2 0x15f43d68a0b0f6a 0x15541f483e70e76 0x23043ac4c8f9912) (w 0x127426d878f050a 0x18dc42c886b0c9a 0x3236646816b0476 0x1eb42cac2ed0b29)) (q (w 0x5ac64687bb096e 0x323c2bf8c8d9916 0x1eca644c7a91912 0x18da644cc8910b6) (w 0xec411d82e7158e 0x10d42a78c890992 0x2b1e129877502d6 0x32342c087b110c1)))))) (q (q (q (q (q (w 0x2b1e3d48ac70f66 0x24a41d34c8d990a 0x1eb2648c49b191f 0x32343d98a2316fe) (w 0x13245638a0b0f6a 0x215411a4ac79912 0x3236563855096ff 0x8d20efc1df0a25)) (q (w 0x288c3d64c939206 0x32242648c8d07ce 0x32265638c170f6a 0x1ecc646c3e10aa1) (w 0x2422563cac71912 0x32565638c8987c2 0x254264bc24f158d 0x2b1a430c7b110c2))) (q (q (w 0x1bdc3ba4c999212 0x1e3c26d87bb0972 0x1eb41768ac710c2 0x32543d98c9907ce) (w 0x32641f387ad1446 0x282c3da8c950f66 0x218664b8553192e 0x1a3a563c4310671)) (q (w 0x325e1e08c9590c6 0x321a64cc3950752 0x5ac2504c9b90c6 0x1eb458b87b2993b) (w 0x327e48483db07ae 0x32860aa822105bd 0x29dc0a3892105ad 0x248612c8ca1180e)))) (q (q (q (w 0x23fe099841511fd 0xdd43d889210eb2 0x21843db84b90f76 0x301e5a884bd0f5a) (w 0x10540b88b1b1399 0xa0c14087590f1e 0xbb443087b7180e 0x1ecc5a884bd0f5a)) (q (w 0x327c3ba825911ee 0x166c15685129637 0x2c6c4e4873a980f 0xf042a08c249637) (w 0x1b0c35f867f0e1e 0x31cc5444c9f895a 0xc6452b8665089a 0xbb41ba854d0606))) (q (q (w 0x1edc25c87bb0f72 0xfac3d68b5110c2 0x24241f287b3072a 0x212a639cb1b0f6a) (w 0x15f435e840310c6 0x166c27d8527095a 0xe54430844d1512 0xc0c2a683e50f66)) (q (w 0x12fc58d87b50f5a 0x31cc48483eb16a2 0xc6c0c084b29947 0x246c30186290942) (w 0xf040c0c68f0d26 0x15341818ca3194b 0x1dd458d87b5072a 0xfac3d682ed18e6))))) (q (q (q (q (w 0x1ee448483e50f66 0x328e46480b098e7 0x18e412782ab1372 0xa043c781650476) (w 0x1edc14187590266 0x329e639873b10c2 0x1abc43d8bb90959 0x5c426d8303093a)) (q (w 0x329c3ba84bd0f5a 0x1534140878f16a2 0x8e2653cb1b0f6a 0x25f42918543035a) (w 0x234c31d866b0b1a 0x122435086ad0d4e 0x1edc3df8a890a02 0x2c6c65387b50a9a))) (q (q (w 0x1d6409982810f1e 0x1cec43087b70506 0x21b437941ad98e6 0x2d643ba4ca78476) (w 0x6b41ba87ad097a 0xa043c78b510f72 0x271a0d6c8610f6e 0x1eb4458c23b1162)) (q (w 0x12e425b877502e2 0x1d643c781ad0f76 0x21843db82830502 0x6b6639873b16a2) (w 0x1272654c311097d 0x6b4343886b1172 0x32b620185809957 0x1ed40b58cab150a)))) (q (q (q (w 0x32ae3d981ad1636 0x12f412c83ed0aa9 0x31cc5a88cab0eea 0x12b258dcb1b10c2) (w 0x320c58d48f591ea 0xf8c48441ad835a 0x1cea639c4bf1637 0x276c3d98c771106)) (q (w 0x1b7430d891b02ce 0x320e1ba85250dce 0x27b2655c13f0595 0x32ac39d89ed84aa) (w 0x14043df859d0516 0x194c36f852109f6 0x1ee437986b90d66 0x1ea40fe88610f6e))) (q (q (w 0x320c3d64caf835a 0x7f443087b7195e 0xb32641c1ad0f52 0x246c59b4caf8ca6) (w 0x16741458cab0c96 0x148427d85010f7e 0x1edc09f87b906a2 0x6b43d481fd10c2)) (q (w 0x1b742018c9a9963 0xdd43ac85251666 0x1ecc3d687b51606 0x155444083eb07ba) (w 0x1e3c658873b04aa 0x7f443087b71906 0x2ec2581c1ad0f52 0xb34641c64b10aa))))))))) (q (q (q (q (q (q (q (q (w 0x21843db813f03fa 0x2c3a64dc1ad0f52 0x6b43d486e70ca6 0x120420284ce9963) (w 0x175414284550f1e 0x5040eb87591352 0xb34162812d0272 0x148c38f87ab0f5e)) (q (w 0x1edc0d687a903fa 0x59411d44cf90c2 0x1d64142878f1967 0x1ea443087b70272) (w 0x32d63258855035a 0x133c65a894b0915 0x133e43087b70f6a 0x1e3c04d822f1141))) (q (q (w 0x115414285e51326 0x26a43ac85b10a96 0x4b409c814103ae 0x194c31d82cd058a) (w 0x133c35086ad0d1a 0x148c3da871f0f5e 0x1edc0d687a903fa 0x7f4658857f10c2)) (q (w 0x2c0c26481ad0f52 0x1edc1f587ad06ea 0x1ecc2aa83dd10c2 0x326c39d82551102) (w 0x252e43183a8899f 0x148a581c4db0a41 0x94c2a94c9b86ea 0x1dd465ac4bd1963)))) (q (q (q (w 0x238c1654cb7899e 0x113414584891973 0x148a65dc59b0b3a 0xd443d44cbd91ea) (w 0xdd409f8525035a 0x6b43d48cb70f5a 0x100c2ff88610f6e 0xb3432886a90916)) (q (w 0xdd40d687a9027e 0x21843db8cb70f5a 0xfec1ee847286a3 0x16742be85550242) (w 0x13ec28087bf0b36 0x1dd412e87b910c2 0x15344fa45ff899e 0x1ee42aa83dd0f6a))) (q (q (w 0x148c36d887b04ba 0x246c50987b2997f 0x132429286dd1102 0x1cec12e8cbf0bfe) (w 0xdd4267877506a2 0x21843db8cb70f5a 0x166c0ef859e86a3 0x2ccc3ac45ff8f7e)) (q (w 0x2cce2458403082a 0x2cca267c4cf1915 0x1e3c1768c550d46 0x1eb41ba835103ee) (w 0x21843db813f196e 0x17fa1a8c1ad0f52 0x21843db844d08aa 0x151411a45ff8a2a))))) (q (q (q (q (w 0x1ab4346863b0782 0x17fc599c4890d42 0xf5c3da854d0606 0x1eb41ba83510f66) (w 0x133c2aa87b9196e 0x1ea443087b7027e 0x17fc52b4351835a 0x1ecc3da82ed072a)) (q (w 0xd4439d888107ba 0xdd426785550f72 0x21843db8cb70f5a 0x100c3408c8686a3) (w 0x149c256857d10f6 0x1134544859b09f6 0xc0c1ca81810782 0xf743ba87b50a9a))) (q (q (w 0x1eec2a9855510f2 0xbb4430831106a2 0x220c3d944cf84aa 0x1542267c7b9099e) (w 0x1eb42ffc4b707d6 0x133e1a887bb099e 0x170411d8185016d 0x100c24286ad0c76)) (q (w 0x7bc3c784ef0afa 0x1cec09f83510f76 0x1ea443087b7099e 0x100c59e4c87835a) (w 0x246c35484851917 0x321c166864b0ca2 0x133c39d813f1512 0x1ea443087b70b0e)))) (q (q (q (w 0x320c3ba4a89835a 0x1bc637889c6990f 0x1eb465bc4b713a1 0x8ec31c89b9138e) (w 0x15fc142875902d6 0xb340f7878f09de 0xd443dd8a89190e 0x1dd4267873b027e)) (q (w 0x6b43d488610f6e 0x194c0f782c2990f 0x2cf427786b90f1e 0x484239842d0afa) (w 0x1eec2ce859b0516 0x133c39d813f06a2 0x6b43d488610f6e 0x330635d86ae997f))) (q (q (w 0x32fc27d8867167a 0x1ed41f6854d0606 0x219e18884cf10c2 0x4fc59ec16b168d) (w 0x1edc267873b197f 0x1dd40d687a910c2 0x331631d8bb09987 0x331e2018a850d16)) (q (w 0x25c664c1cf1351 0x27545d781b10586 0x21644dc86250c9a 0x8ec0f786390c6e) (w 0x1324277816b0f1e 0xf8c3d98cc70afa 0x12dc4e885510f6a 0x1dd46438cc30f5a)))))) (q (q (q (q (q (w 0xd443dd871f0f5e 0x1edc267873b027e 0x94c0d687a910c2 0x2a2443387be835b) (w 0x1eec43c87750f72 0xf8c3d681ad06a2 0x133e0d688f70aaa 0x12dc3ba8b170f59)) (q (w 0x1eec0d6855310f2 0x6b626787b306a2 0x12b21a8c37b0dfd 0x159c2c644cf8602) (w 0x218621683b48dff 0x74433c1e10325 0x19b4335831f0a46 0xb12544c7130e22))) (q (q (w 0x23ba643c7150ca6 0x159456f4cc38ace 0x331e2808ae70b26 0x1b02665c4030761) (w 0x132c1744ccd85e2 0xa4c0f682ca85d3 0x12b443d8664999f 0xe541e04cd18632)) (q (w 0x330e2b28cc299a7 0x11a66ac2010599 0xc3266bc5bf0b96 0x164a66cc30f07b6) (w 0x9141458091117e 0x237c24248bf8482 0x238e471848891bf 0x225a657ccaf0d59)))) (q (q (q (w 0xdd42444cdb9926 0x31d663a83b099bb 0x280416b4cdf886a 0x3024155814719c3) (w 0x12642bb4c09849e 0x1a0437d8239075a 0x17862f088a50c76 0x259a63ecc7d078d)) (q (w 0x100c24b859d0246 0x14041b787bf0af2 0x1b7c290852509f6 0x2cda4b3c64d0e02) (w 0xf9c0fe89670d66 0x338e173849a92cf 0x26a2672c4d71331 0x8ea673c45508ae))) (q (q (w 0x2c941634ce990aa 0x2c3e0fe8b0e99d7 0x33b609f81fd0599 0x27d24b3c4d712cd) (w 0x12b2677c54b0a02 0x33ce2a48cf18a02 0xf0267ac5e50135 0x293c4cc45b98b72)) (q (w 0x293e3dc84d719de 0x135c4b0c9611331 0xb9c6654cf795ce 0x33e626b8b369997) (w 0xb3467dc64b1236 0x33fe37e857899fb 0x281a48bc3db122d 0x252c3514d0189ae))))) (q (q (q (q (w 0x3036606831e9297 0x2cca681c37512f9 0x140c6734b3386ea 0x12b4163899b1a0b) (w 0x1a9c43d86530cd6 0x341e2a686a10d5a 0x194c2568d05058d 0x153436d86e710f6)) (q (w 0x147c0f688f09a0b 0x122c20b8d050a4a 0x23c622b844f1a0e 0x157463886fd0ae9) (w 0x1bf60d687bd0f7e 0x8ca638c25311d9 0x234c52c4d058c76 0x238647085749a0f))) (q (q (w 0xe54518c4131461 0x8ec56682349a13 0x141427f88ee959b 0x7b404b89a89a17) (w 0x157c2b94d0d8402 0x7b436488ef1a1f 0x343e2668d0e9a23 0x23ba689c4bd1265)) (q (w 0x1ef268ac293052a 0x16a2527c1ad149e 0x17540b48d17845e 0x346e0b581889a33) (w 0x5ac2528989184d 0x2cac26b8b4a9a3b 0x8ec31b886b093a 0x1dd40d687bd02d6)))) (q (q (q (w 0x2d2e2aa82531657 0x1ef42098a3f0f6d 0x2d2c2a84a3f835a 0x167c1e482429697) (w 0x2cae25c8b2a9a3f 0x1ed420983d90f6d 0x6b43de8911075e 0x15cc26886729a43)) (q (w 0x8d40ba85430d82 0x1a1431d87010476 0x1eb41768d210d16 0x1ebc205841d147e) (w 0x6b43de871f0f56 0x15045244a3f9656 0x26042ba8a49846a 0x18ec34289229657))) (q (q (w 0x2cae59587070e02 0x2d2c0d687bd147e 0x104c50f884a947f 0xbb418884d70746) (w 0x135c51187b49097 0x28fc3dd81ad0f7a 0x212c2a08c04943f 0xbb450f83d90f6e)) (q (w 0x28fc3dd84d71696 0x1a22425c1ad0f7a 0x1ed43db8c0b0826 0x212c3d683db07ce) (w 0x2d2c0d687bd09ae 0x15e2425ca3f0f76 0x29dc6704a05940a 0x1bf250fc155028e))))))) (q (q (q (q (q (q (w 0x28dc50046fd87c2 0x106c37e82ab05ae 0x1ef43d88a1f0eb2 0xf843db824f035a) (w 0x48c42587b31212 0x2d2e0538242947f 0x27cc51f82d1146e 0x212c3d9824f11ee)) (q (w 0x23dc4f98b4a85a3 0x28dc42587b3049e 0x30a43ba4a3f849e 0x157452787bb10f2) (w 0x23dc3da81ad0f7a 0x24241f187ad049e 0x28fa527c84b0f66 0x1e3c52787bf0556))) (q (q (w 0x14ac49742d185a2 0x1b9c2a188b48a57 0xdd426f8525140e 0xb740f0852b0f76) (w 0x1ef452787bf0556 0x1eb41278b51035a 0x24241f087b707c6 0x281e168884b0f66)) (q (w 0x1eec3ba83750de1 0xaac16e821d042a 0x1d6420d81330dfa 0x281c3c78b5f04fe) (w 0x1cec3d687b705a2 0x24244f983e307c2 0x6b43de87b1049e 0x1492168c84b0f66)))) (q (q (q (w 0xb34327866b09ae 0x1bc609f81ad0f7a 0x153418188f11665 0x1bc410087b909ae) (w 0x1eb43db813f06ea 0xf8c1f087b50e76 0x1ebc2aa88f71102 0x212c3d9871f0f56)) (q (w 0xb443d481ad0f7a 0x1ef409f8cfc8de3 0x7f412a873b035a 0x1ea437882530eea) (w 0x259c3dc46fd85a2 0xb443d481ad0f7a 0x1edc37882530eea 0x16dc30946fd8dfa))) (q (q (w 0x1c7e26b816b1486 0x16c43d5c6c10469 0x1eb4016871e8f5f 0x25aa37ec1fd0dfa) (w 0x33a42f5471f87c6 0x94c43c48f1816a 0x27de4fb823a92cf 0xc346324a078262)) (q (w 0x1d6421b8c3e947f 0x2cf40918131187a 0x1cec16887a907c2 0x1ecc38f87ad1106) (w 0x32fc3d44a4f9096 0x1cec52787b705a2 0x1ecc38f87ad1106 0xa543d747ad9096))))) (q (q (q (q (w 0x1eb437e87ba949f 0x212c3d988830e76 0x6b43de82d10f52 0x21e437887ba835b) (w 0x6b60d6877504a6 0x30aa168c1f31409 0x1bf643d86f1889a 0x23ba3d6c6290d0d)) (q (w 0x1202425c457089e 0x221434745b98b72 0x7ec0a082cc9667 0xbb44c48c1e9697) (w 0x218c1d3498982d6 0x19ca61ec6bd1857 0x15d42b98349080e 0x33862b08574997f))) (q (q (w 0x2ccc2ba4cfd880e 0xc62599c56114b6 0x2db258ec49b163a 0x23ba5b6cae70a02) (w 0x246c24d4d218816 0x170438a4d238e1a 0x349609f8971016a 0x305424a83fb14d5)) (q (w 0xcac01e807b00fa 0x121201ec3e70716 0xb9c1d8407b8826 0x101c20b867094d7) (w 0x34a618183c69a4f 0x1b22695c2590ab1 0x225a364c20109ba 0x1ad44cc4d2d916e)))) (q (q (q (w 0x34c609182dc9a5f 0x1544699c4bd0619 0x15ca69ac3d918b2 0xed269bc55f09aa) (w 0x18ec3d74d3987ae 0x34f61eb85569a77 0x2cb60558b2d0469 0x5e269fc91b1831)) (q (w 0x1222305c5a90c16 0x2aba035c06f00d6 0x19ba603c3fb180e 0xaac16c82d7146e) (w 0x1b403785248cdf 0x70e10c81c2946f 0x161255ac1551569 0x12926a0c44509da))) (q (q (w 0x5d43d544a582d6 0x7340e484ae9a87 0x351e30685b09a8b 0x121403a810d0b61) (w 0x8ea6a4c1cb0916 0xec41acc2e706b2 0xbda6a6c4351a97 0x353e250849d068a)) (q (w 0xbda6a8c28b154d 0x12026a9c5a50cae 0x15ca6aac40908a2 0x5c427282330a86) (w 0x33862078ce09aaf 0xc226acc4db124d 0xdd4240430988aa 0x102422884849ab7)))))) (q (q (q (q (q (w 0x2f441cb83aa9abb 0x157c3174d5f8932 0x5ac11782368c5f 0x358e50a85709ac3) (w 0x327a03fc11100fd 0x446181854b08aa 0x152c1e085410b19 0x1afc38786c30cfe)) (q (w 0x327e3b183388d7f 0x23826b2c55d0ced 0x10845424d678836 0x223c3808ad49ad3) (w 0x127256ac63910b2 0x23345734d6b8d66 0xfe01f80c49adb 0x29a062c3d311cd))) (q (q (w 0x4fc4e24117822e 0x3642b5826491cf 0x35be2ec85f711de 0x1bea01dc4bd0075) (w 0x24fa463c501118e 0x17c40574d71910a 0xdb41b5859a815f 0x231e2a488c68be3)) (q (w 0x12126b9c54915ad 0x11642c8494b9296 0x35de26b849c9aeb 0x213253dc44d14f5) (w 0xa7c16b4d79855a 0x35f631d88689af7 0xcc26bfc68d1325 0x2b5411c4d8189c6)))) (q (q (q (w 0x135c6978d7695ab 0x1f3c0fb87a09b07 0x1f240fb879a9b0b 0x115428088be9b0f) (w 0x1e7245fc3950a9a 0x9026c4c7cb03ee 0x135c6164d8b856a 0x12f41f38d2a9b1b)) (q (w 0x157426b8b6c9a57 0x4e420a894a96db 0xa4c284858e9297 0x5e425a4d8f8a92) (w 0x23bc2d885070c1a 0x30926c8c54910f6 0x2db26c9c5db0e1a 0xa7c1204d95919a))) (q (q (w 0x364e2808d929b2f 0x35da6ccc1170485 0xf12613c4d7184e 0x221433f85730a82) (w 0x135c25986bd0d86 0xaec1204d9b8a9a 0x367e08b86c69b3b 0x106c67fccff0915)) (q (w 0xbec1db4da18266 0x368e35a857885f7 0xed417384030936 0x221449d4da5876e) (w 0x4e467f493b90c6 0x11342434cff8836 0x104c6d18a129b4f 0x166c09084729b47))))) (q (q (q (q (w 0x23d428f4da98b3a 0x36ae0ef859a91eb 0x15da6d6c3030e91 0xdd46d049fb93f6) (w 0x36be0b88a729b43 0xa143c84db189b6 0x1d6c11c81711b67 0x36de1e482449b6b)) (q (w 0x283a6dcc5130b35 0x2ad26ddc3950842 0x36f616f82d7055a 0xf142a3c67f0a8d) (w 0x370615a859c9b7f 0x370e122811d0481 0x11544b885410781 0xbac178885c9b8b))) (q (q (w 0x37263178cbe9b8f 0x1d326e5c3770911 0x122a6e6c7530a92 0xf026e7c3770282) (w 0x35c43864dd18d1a 0x374e28081109ae3 0x2bda55bcab705ad 0xfec61f4dd59512)) (q (w 0xc346328b05066a 0xa045294dd787ae 0x3766141892094a7 0xa0c6edc4450b05) (w 0x9dc6cc89aa9bbb 0x303660683a69b33 0x2ace53b8ab300c1 0x36626efc0a911d9)))) (q (q (q (w 0x24744be4d99853e 0x378e26d8d591bc3 0xb626f2c63b0d59 0x15bc0d4829f04ee) (w 0x11542288c469bcf 0x37a62098b2a988f 0xce26f5c4bd0aa5 0x28ec0584ded902a)) (q (w 0x2e1e1788b869477 0x199a6f7c3750631 0x22943574c2b9856 0x278617689e09be3) (w 0x746364df3872a 0x1eb41d54c6d859a 0x185e30b82328f5b 0x12546fac3fb08ed))) (q (q (w 0x37e620183a69bef 0x622457c421115d 0xe6450e4dfb83fa 0x5042d84a1d872e) (w 0x37f616282cd051a 0xce26ffc7b10671 0x2ef44d04e018f32 0xee12e803a9343)) (q (w 0xf24c2c5611309 0x13c40e1403d896e 0x1b2e38d86ca8387 0xac2451c2751145) (w 0x202c5f842b184a2 0x30ce1728c3297e3 0x354a604c27f1811 0x92c6cb4d5385c2)))))))) (q (q (q (q (q (q (q (w 0x311e1b18c469c07 0x22f256fc36315bd 0x2a4456c48bd8a96 0x2a661b18a9895b3) (w 0x2d0a22ec36308b9 0xd8c4254b43802e 0xd461af83509097 0x287a685c3651a15)) (q (w 0xd8c6734a1f84fe 0x37162a58dc499cf 0x35226e3c2e11b8d 0xd8c5fb4d499736) (w 0x2e461b18b9097ef 0x1902688c2011a21 0x14041bf464196e2 0xc1c19e85bf0cf2))) (q (q (w 0x120403985b10cc2 0x4241b28017090a 0xc4c4b881d71326 0x1a141d387050d52) (w 0x152c22a83c10e02 0x234c612868d072a 0x104c2ae85750df6 0xc4e1718c46860f)) (q (w 0x2fda48fc167123d 0x2e5c5c84bf785c6 0x2e5e216857c9723 0x292a200c0df0801) (w 0x381620a8c47872a 0x2f3a703c2530f15 0x7844eb4e0989e2 0x13241738539065a)))) (q (q (q (w 0x16ec4358b370942 0x18dc11d432d82d6 0x2f3c220808c93af 0xb9c1db83b107f6) (w 0x5ac4eb886b0942 0x1fdc58b881f0796 0x12e43c584b7061a 0x207c47b82550aa2)) (q (w 0x1e2c25b87f7162e 0x2e421dbc5510972 0x18140a249d789fe 0x181625b8932828b) (w 0x138c5c8c40711dd 0x18bc4cc85751c17 0x2af43b24e0d8aba 0xa3c55e87b29c1f))) (q (q (w 0x106c203876511de 0x18bc2b9857509c6 0x1e6c5d888590e02 0x2fec5f681e903de) (w 0x1fec3938ce90c96 0x38460b5828b0fb6 0x414707841b01d1 0x105c2bc4e0f8516)) (q (w 0x383c4778e1389c6 0x2fb40f481ef0f36 0x16f4326870117f6 0x8cc3d9863910b2) (w 0x150c2b1855f0ac2 0x4fc3ed87fb0e4e 0x2072707ce1102d6 0x341c3244e1192d6))))) (q (q (q (q (w 0x179c04e4d07912e 0x218c5084e158bb2 0x386602c86d69c2f 0x1b0270dc22d113d) (w 0x104c60e4e1d82de 0x38862808b069c3f 0x11442c685170901 0x357c11b4e238ace)) (q (w 0x9e44ba4d5f989e 0x22144c082349c4b 0xac519498190aa 0x389e29d85729467) (w 0x38a62bf83570b01 0x2372715cb430161 0x11041d84e2d8262 0x2fe47064e2f85f2))) (q (q (w 0x1c5c3a187530e6e 0x4fc32687010e7e 0x237442c812d0282 0x13cc19c4e318476) (w 0x38d66e987ce9c67 0x1f343e887c30faa 0x389402883389c6f 0x38ee2ae89709c73)) (q (w 0x1fe43c688e70ea5 0x20f471d883a9c7b 0x1e140fe882e9c7f 0x33ee67d8bc89c83) (w 0x1e1a721c30f0649 0x39163c4878d16da 0x1e2c3c48d830f19 0x1c3448d8d769c8f)))) (q (q (q (w 0x1f52724c55d15ce 0x2f2267dce4919f6 0x5ac3c449ef93de 0x392e10481b89c93) (w 0x6e2726c5011b19 0x2a5613c8e39152a 0x393e3c582b31c95 0x394613c8e390381)) (q (w 0x7060e08e331c11 0x1fe2729c255135d 0xc0455c4e55962e 0x21ec4698cf316f6) (w 0x395e14582689573 0x20dc54d88c5107d 0x5ac24e86b30dbe 0x393c0f0883b04f2))) (q (q (w 0x38e47288e330992 0x2cda462c2791c4a 0x93c6cb4e4f9c42 0x38e446281b89b2f) (w 0x389413c81c104f2 0x1a1450841c19c72 0x15c438387010c76 0x235c5e448c58826)) (q (w 0x389419c48d78aba 0x7841068e449c4b 0x1f3c67d87d09c8b 0x34be6978b3699f7) (w 0x391c67d89ef107a 0x5ac72249ef8ade 0xb1267dc2790372 0x2db43e84e45929e)))))) (q (q (q (q (q (w 0x78472287cf0faa 0x33ec4f784c9037e 0x2a6c0e08a9504f2 0x9e471c82b31c96) (w 0x83427881be93df 0x20746f4882e837f 0x6fc72b89ee952b 0x9e471c8e250566)) (q (w 0xace710849c837f 0x147a4f7c1090161 0x276c35986df06ea 0xf9c1ec830a96db) (w 0x370c55f80608617 0x370e1b98cc699f7 0x9d465082a1156d 0x2c1e5838d58956f))) (q (q (w 0x7dc15a883f0a02 0xa7c3e94ca189b6 0x1e9441b82691942 0x2c1a710c811037e) (w 0x94c1204b0789b6 0x9d43e98ca11c4b 0x20dc0df87a51c42 0x38a46f64ca19022)) (q (w 0x90415a826f01be 0x37e650827d04a6 0xdb41b5859b1029 0x38a456385809c43) (w 0x38e67108ac784fa 0x1e524bbc27d12ed 0x7dc6c48e459ba6 0x39143ce4e4b857e)))) (q (q (q (w 0x39162808e4b160e 0x1e7c725c1f7160d 0x3782722c5011c8a 0x12f43f58a1306ea) (w 0x110c3fe82530aa6 0x2b1c404880512de 0x2b1e13e89690992 0x1d143f5813f0a1d)) (q (w 0x22fc4008e53122e 0x202440287fd04a6 0x100c221844512ee 0x9f44b48ac70b0a) (w 0x1006218840092ef 0x37e650897701bd 0x370a4bbc259156d 0x378c35781e711a6))) (q (q (w 0x18c1458d59160e 0x14041298cfb0482 0x1f3c13e89690f9a 0x1f1439081bf0f22) (w 0x25de71c89770f82 0x85413780ef05bd 0x9642bf858109ee 0x37c4bb83330f8e)) (q (w 0x37e28a8ca104fa 0x3be0b58987166d 0x2cdc4bbc86d10d1 0x2ebc7154ac782d6) (w 0x327c0ac84929943 0x94c0ca4dc38806 0x7bc0b281b09bc3 0x36be1168dae9c57))))) (q (q (q (q (w 0x259c4064e398992 0x39660fa88ee9ca3 0x2052728ce510efd 0x158c2ae8dff0b46) (w 0xcdc1b5833306da 0x86425c8de09bff 0x396e14882c69bc3 0x38242648d2f1c41)) (q (w 0x39444068337177a 0x9c413e80e29c13 0x17e19b805f04d2 0xa2c14f86f90f8d) (w 0x18ec4d881ad00be 0x397659b86b90ca6 0x13e272fc91b1425 0xccc70487991cba))) (q (q (w 0x2a4227cce510992 0x10d42474a9182ba 0xdac1b68ad09c13 0x15fa728c81515a3) (w 0x2b2c65f4e5d84ee 0x398e13981ba9cc3 0x63a732c3d30795 0xdac1e5418f82ee)) (q (w 0x162c2564e6786d2 0x39a62018d4a8b17 0x4fc4f54e6b91c2 0x2c5c3fe4e6d805a) (w 0x14c425b87eb190a 0x20341b6836709f2 0x14d40f08e6c9cdf 0x13e429884b70fd6)))) (q (q (q (w 0x20340b5836d06ce 0x11541818ca49cdb 0x2004652c2ed072a 0x220c738c3dd0ffa) (w 0x39bc4028e6d0e8a 0x20243f585490aaa 0x17c42988815096e 0x20341b3836d0efe)) (q (w 0x12e42984e6d89f2 0x20341b3836d1cda 0x37fc6144e6d89f2 0x220473885549bff) (w 0x12dc3f584b90efe 0x20242f888150a92 0xdb41b384f90a62 0x4cc51e45f1901a))) (q (q (w 0xa0c64f822d1cdf 0x1ec42bf83370666 0x1fac3a2802d1b32 0x14c425b84b90efe) (w 0xd9c27c8e6d0f8e 0xef42f8880d06da 0x12e43bf8dff1022 0x14d410e87990a62)) (q (w 0x1f1c1b384f906da 0x163a6ffc80d1cda 0x9043d8828b0ad2 0x12a45688d97102a) (w 0x19b40c5831b0956 0x1ae435b88d30c36 0x1ff417684a10d5e 0xb46ff880118ca))))))) (q (q (q (q (q (q (w 0xda41b585f10e8a 0x202425b87eb03c2 0x14d410e879902ce 0x1f1c29884b90efe) (w 0xdb41b384f91cda 0x2c843fe418b901a 0x1e640b3802d1912 0x12e43bf8535043a)) (q (w 0x201450588010606 0x12dc3f588090316 0x13e473687c70a62 0x12a6406836d06ce) (w 0x1d14255c3e91521 0x1f1c0c588050952 0x153c733418b9cda 0x116c28644a98316))) (q (q (w 0x30cc6e386d30782 0x5dc2d584c10682 0x2cdc2508b87063a 0x19b425984ad1ac2) (w 0x1a3443d88551236 0x64430886130c32 0x20042a6830302d6 0x20243f5802d0952)) (q (w 0x12e425b81e10efe 0xd9c1b685310a6a 0x20343ec872506ba 0x9543a244a989f2) (w 0x148a0c5c18b0952 0x7f46c644a997fe 0x62c40484f98a02 0x9ec59d857e8be3)))) (q (q (q (w 0x17c402f88108c23 0x17e1458291035a 0x17c647d8a2b0589 0x6b4325891b0c21) (w 0x235c4088aef058a 0x14042f887990a92 0x202402f818b03fa 0x39443e3405f9c42)) (q (w 0x365c0d6461980be 0xb62406c22d0da7 0x265c64f827502b2 0xa7c6cc88110aba) (w 0x3072515c3370666 0xdac1998a0d1b86 0x6a219bc33706ce 0xb42018a3d0246))) (q (q (w 0x24241f387eb1496 0xe5451587b1066e 0x5f41278c890ffa 0x20343a288010c32) (w 0xcde02f87c70956 0x2044255cd990359 0x20364008e3b15fa 0xf8c3fe8d5f166d)) (q (w 0x1f64392835d1212 0x8b402f87c70316 0x218c48d8d970f62 0x203438a870d0c76) (w 0x186402f87c7049e 0xd7619b88050152 0x1c963f58dd31011 0x200430c818b06ba))))) (q (q (q (q (w 0x24221aec337100a 0x1d1439287d987d6 0x200419b880506ba 0x186402f87c70316) (w 0xf6c58b87ea866f 0xdac19b8c650ffa 0xdac19b83cb06d2 0x1f1c12788cd06d2)) (q (w 0x260c2b8405f80be 0xbb426b83a7066f 0xdd4657848a86bb 0xdac1b685a28c33) (w 0x168e2018a8e86db 0xda41b583dd1541 0x203613e82688e4b 0x33724c1c2850b09))) (q (q (w 0x283609f81fd195e 0x5ea515c54116f5 0x100c51c417b9a8e 0x2a4614f82689473) (w 0x2022550c4dd0af1 0x2fa43864ad195ce 0x2b4440a855d0316 0xdb440a855d0316)) (q (w 0x17c712877e86db 0x1c1a1b6c36d0516 0x135c40ac573174e 0x1ec457ec56315a3) (w 0x1b221b6c18b06da 0xc0c1e04b2187e6 0x17e02f877e9677 0x1bec3bfc8d31ad9)))) (q (q (q (w 0x135c24d4be99332 0x2dde5bb83cc97ff 0x33525d6c37b1759 0xc0c6f74caf8282) (w 0x35863068b249a8f 0x9a26b6c27b0b01 0x9ec2c24d8d84f6 0x37fe50987fc9b87)) (q (w 0x201417683751ba9 0xdac6328a0b0ffa 0x964404850106d2 0x1ec40c58e2100be) (w 0x246c6ff4dd59b2e 0x33bc40286bd190a 0x1fac6ea88011ba6 0x62c1458b51097a))) (q (q (w 0x17c12c88091c42 0x294c27b4dff8992 0x62c28a83331bfe 0xdb4408805f04b2) (w 0x37fe48d8d588667 0x201462b885b0ff9 0x2d4425e87eb1ba6 0x17c4048e210316)) (q (w 0x1e62728c36d1022 0x37541458a531bc6 0x282c3f5880506ea 0xccc7288801122e) (w 0x17c0c582591012 0xcce710836d1022 0x2e2c3d8827d0afd 0xbb447f8a890ec6)))))) (q (q (q (q (q (w 0x1f1c1b6881100be 0x1ff471085010666 0xdd41b4836b18ca 0x94c02f43338316) (w 0x245c19987ea8ec7 0x17a199c05f0ec6 0xccc404479998ba 0xcce3a28799100a)) (q (w 0x2002254c4a90595 0x397c36e43338666 0x13241ba87458a3e 0x20123ccc18b0a02) (w 0x245c3f587991416 0x17c19982531012 0x200463287fd1c42 0x2004392836906d6))) (q (q (w 0x17c12988be8667 0xda60c58e210666 0x12f41b489430ff9 0x17c0c58dd30fd6) (w 0xda640483331c42 0x62c25e8c570fd5 0x2024199855300be 0xf84704405f8ec6)) (q (w 0xda4402805f0ffa 0xdb4408836706d6 0x62e25c883480bf 0x206c199c2ed0755) (w 0x94c25e88f70fe6 0x10fc64f4367904a 0x2f3a1b4c443085a 0x207c3b78441085e)))) (q (q (q (w 0x19e44e2837e86d7 0xa542c485bf0912 0x19345d08b9b112e 0x18e442c89b90d52) (w 0x7a409f853f0466 0x12221b6c1fb03fa 0x162419fc485067e 0x2164354864d112e)) (q (w 0x4fc29f82330c72 0x2654135436d86da 0x209469c881a8b13 0x14ec29f8c208e4b) (w 0x14fc48282cc8ec7 0x1e6c5de857e8f33 0x4fc1b687988f63 0x324c460436d82d6))) (q (q (w 0x152441647c78a7e 0x185c0c847eb86da 0x298440d46178a7e 0x200658b881c8ffb) (w 0x100c21a85490ff9 0x20161db883a8ffb 0x15243f587fd106d 0x20c41ec88288fd7)) (q (w 0x20260b58b6a8ffb 0x152441b87eb0a7e 0x29043b188348fd7 0xdb42a4882d0fe6) (w 0x2c5c40d48118fd6 0x2a8a408c8110a92 0x352a482c8590806 0x1c042d1499582d6))))) (q (q (q (q (w 0x2a2611988591a96 0x28f25b5c53f02d6 0xf645b54d398262 0x15244088825105a) (w 0xdb63f5836d0a96 0x21406c890d0139 0x1e603c80f88fd7 0x205a408c8010fe9)) (q (w 0x286a486c7ef162e 0x1fdc3f88639111e 0x14f429f8b17046e 0x12dc2ac4b6b82d6) (w 0x8d2704c3db1bab 0x15243e74e219152 0xf6c4844e5186da 0x206c58b87f31cbf))) (q (q (w 0x152c2a48e51104a 0x399e47b88249ca3 0x399a736c9b90165 0x152c2a487cf049e) (w 0x24b21b6ce5106da 0xf5c29f83b105ce 0x18d631a82329ca3 0x63460c80fd040d)) (q (w 0x2b7405980b70322 0x18dc4dc85bb10d6 0xb429f82370c72 0x81e1298d1281fb) (w 0x1562733c25311ed 0x94c2aa4e71849e 0xcde19b8a1a9ce7 0x8d273ac55b1069)))) (q (q (q (w 0x39de0fb86338c66 0x1e1a73cc88f0665 0x39ee2a4836d1962 0x14fc73d8e2106cd) (w 0x152c1b687870a7a 0x380c0d643678a92 0x14f429d8a3086db 0x2c452e8cdc9463)) (q (w 0x39ee13e88e894bb 0x191a73ec8a90665 0x39f411a4e7f8c5e 0x3a0e2188dec9d03) (w 0xd72742c42b193d 0x1324077435d8826 0x3a2629f8e878afe 0x3a2e0fe816b0f31))) (q (q (w 0x305c4e88e3d1065 0x1f1e3e3883c9d1b 0x1e340548e3d096e 0x10ac6f64e3d86ce) (w 0x3bc264857d0872 0x26e47468e3d1066 0xa143b882350c72 0x20e42a6882b1d12)) (q (w 0x1f543c680a90a7e 0x18bc7054e3d86ce 0x1c0407d85730aea 0x192c0f481fb0c7a) (w 0x33a43cc863110b2 0x14ec29f816b10d2 0xd9c40987e70e66 0x17c0df4e0b827e)))))))))) (q (q (q (q (w 0x52602f8148837f 0xa82030c05f00c1 0x17c42842a180be 0x227602f889c90a3) (w 0x8324d1c05f1345 0x17c4af420d80be 0xade02f82b692bf 0x29da536c05f14d9)) (q (w 0x17c19c4a7780be 0x228e02f88a28673 0x822158c05f0561 0x17c500420980be) (w 0x2d2602f8b489403 0x2d7a108c05f0421 0x17c55a4b5f80be 0x302602f8c08956b))) (q (q (w 0x248250fc05f143d 0x17c559492180be 0x376602f8dd89567 0x70203fc05f00fd) (w 0x17c44541c180be 0x36f602f8dbc9117 0x29ba719c05f1c65 0x17c67d4a6f80be)) (q (w 0x2ade02f8ab699f7 0x6b202fc05f108d 0xd9c41981bf1c16 0x10dc0b58e50908f) (w 0x20f452087f89c17 0x20845fa8e89962e 0x20e42a6882b1c16 0x204c3f38733108e)))) (q (q (q (w 0x19da423c3670faa 0x1f1c3ea46778a76 0x2441e847c786ce 0x31143fc802d148a) (w 0x20ac1ec87c71482 0x19dc41988390a9a 0x4c411a88590e02 0x38f441f88470ee2)) (q (w 0xd9c3ea878d0a7e 0x1f523e3c253049e 0x2164326824f17fa 0x1f1c3d3853f1142) (w 0x94c3c6484786ce 0x211e1b38847148b 0x3a225b7cb6f10b5 0x2dbc41083670dda))) (q (q (w 0x14fc450863710d6 0x211c41987c70f4e 0x153441c46ed86ce 0x21ac60c48479056) (w 0x1bb431b883f16df 0x1e9c129878d1142 0x1bb61b3853f0f8e 0x23ba3e3ce8b1075)) (q (w 0x6fc0d64e0b8c5e 0x20ec0fe86329c7b 0x7f46498bfa8c67 0x14fc09f8633152a) (w 0xc67 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(9,15975186632399147565061),(23,9740061028098951421956),(24,9740205143287027277828),(25,178283314408939000453610389508),(29,110512731136153),(30,8892344063958369763480),(31,534850550051423522048869318800),(32,90673421170501635002310673),(37,8707705472689861009553),(41,846773498580009104),(44,14942214005766452543494),(47,16980353181),(48,11678236816),(53,1585320401456734217),(60,66497856851801424912351377),(61,12987070831177568526368),(63,97318457319579),(68,15237379927543069720595),(77,1252017190694215698),(78,1252047977422446610),(87,1715889051892105224),(93,6789194545579070529687),(98,1139534415213011092),(111,842266049587937393),(119,7248166953),(125,96725650673923516201844767),(126,170160957998776591908652194474277407498246),(135,126940679326662691903455254),(136,4685968447312595968073),(139,117658147291287),(146,10478164997470417035289),(162,1947304454500553425822304321011718),(164,123706736386205),(168,66497856833785376866992273),(182,9298208420038216753177),(188,161631296618535),(189,30830486299435567994241030),(192,103669742927466745676988457),(197,128104446951526),(199,10920936388789107236872),(205,8892375579808234807432),(210,742854090684827965437199548428),(212,66498742336053757865033852),(214,1523770),(223,12550774941),(224,102815948316796),(225,8892253984817319059613),(236,124825649438156246720266278),(239,16108085439),(248,10920801280799883427865),(259,14295834793),(260,97318390276254),(262,132503030833310),(264,132503030800542),(273,797230050293841964),(280,265734920150917128),(291,104465953972377),(336,106115691405456),(344,102815948415129),(345,4685981960860659482660),(347,140200551866512),(348,229253879316548),(360,37783101313557162728202281),(372,14610330273065281896514),(379,11953868503918762827780),(381,118761551626388),(386,179226167279687),(387,572025878663061589),(388,12027849149292907061319),(389,15101272263),(390,1638599),(391,1753287),(393,38387305919409498479984711),(406,128457260709651752582455337),(408,15053020595190753755202),(409,186922681647177),(411,37783433354953239084834898),(412,1786060),(415,1585320401457225760),(417,186922681647181),(424,2292174757820739162940200003551238),(425,16980222149),(428,1613860),(430,37783433377471236751900745),(435,8523800601),(436,139103053717532),(437,1135028610454421532),(438,12953395258),(446,1947311891813782304172406491709446),(447,12396716465226405969936),(448,12396716473473078755344),(449,8302025743848334500000),(457,1008921229187940496),(464,14647120165776485146642),(475,1135039611745788028),(477,1139534415078654100),(512,1139532766213791901),(530,2150173130585465956269840052797468),(548,1135030266232471708),(549,13577312604388260913200),(558,8032096675049588280127517135863814),(560,12913288357382577635358),(569,1008928926708973726),(570,1144037465621479582),(571,1144036915530088606),(594,195720318058537),(595,66498742336049359281422377),(596,34156213048133198765490208),(597,9335016377732511760442),(611,15495814521550950719530),(615,1612398075925348455),(624,14093884494344469569567),(636,4686036006804967137321),(645,13503521126143666995246),(646,13503584177088541573166),(647,4169401060405453332512),(649,16108085422),(661,1148550411768570033),(675,1544801750316892210),(685,132505648169129),(708,9371954918369281933499),(709,108203546859985420616777791),(713,1720444884026638398),(714,5704851492),(721,208922041376893),(722,1751936540138848260),(723,27404360062709763976092039114932252269254893764612),(724,1769950938648330244),(725,1787965337157812228),(726,386576056485764176822923867165358530019332),(727,14794766178158820032578),(728,14610172612439680614406),(729,1842008532686258180),(730,15089787958356128956422),(731,27985281060),(732,292183169190877664491053121606),(733,3481897),(734,3514653),(735,14351918195407746891782),(736,3547417),(737,193140408490553001469529890820),(739,3252489),(740,3350793),(742,3219725),(744,3350797),(745,15827675737901775372307),(746,14462598659850004201478),(747,15237560104519016996906),(748,14794640053176776130566),(749,1878068122742308914),(750,487303957775041805233237442038999193616390),(751,1724945735411712050),(752,37783433399986486109683762),(754,3252503),(758,3449113),(759,2695449),(760,38387453349228756259414057),(761,208915598884977),(762,3219739),(765,3416349),(766,2334756),(767,16174882969),(768,3547421),(769,3481929),(770,132505446981816),(772,3186983),(773,19948973304261589440970756),(774,3252519),(775,3350823),(776,1603420568115585065),(778,3449129),(779,535954746687913992),(780,34155733486834876093431840),(781,3547433),(782,3219755),(784,3416365),(786,3481901),(787,3547437),(788,3481959),(791,25502392427),(793,5111761499046745783254831870582809),(794,572025878327214116),(797,3547445),(798,3383611),(800,4259943249667425820696730748161613571557761030),(802,3350847),(803,2535571103424878000931331295461380),(809,3547457),(810,3187015),(812,3219781),(813,3252549),(814,3187055),(816,3252551),(820,3449161),(821,3481969),(822,3514697),(823,1148549309572546744),(824,14499618272979467206722),(825,14610298737421724516418),(826,115457101795695841719967806),(827,1711436585864273949),(829,3285329),(831,3514711),(833,46734143676424),(834,3449173),(836,187475122028636),(838,3383639),(840,1544788004811014176),(842,3219821),(847,92369446019100),(852,3514721),(853,1080956277935153192),(856,186922681532435),(857,3449189),(858,3121509),(861,1860051524672872518),(863,13245334262555582586950),(864,1787965339372404740),(867,17114292378),(868,20771479616322655426023469252228661254),(869,50776581704429685593735172),(871,10478313637151122890778),(873,1581114),(874,1333091881000968200),(876,16174883009),(880,176473763946504),(881,23892697124),(884,4501469472581210374194),(885,13577312604387119996973),(886,139650392842265),(887,13577312604387119833129),(888,13209017239559117463622),(889,195720317870121),(890,17113538623),(891,5704810537),(892,1441187619047579689),(894,15238159087667168141382),(895,14093884494345342271579),(900,3137845),(901,279803768023152512159233417241),(911,16174981321),(914,990873288727773268),(930,4169459615996702228553),(945,68727463616553),(959,15237839337042702377063),(972,535964093006512160),(981,1788098381285998596),(982,197368042111044),(983,762594640688454134413035356164),(984,76472601825907915277107244),(995,76171181631388797689471008),(1004,13490462873),(1013,3320801259330226839575),(1022,1135026411431264342),(1024,1080980466318254121),(1026,1135025867782586480),(1028,139102985273385),(1030,139100973129885),(1032,1080980472224153641),(1034,68727664902203),(1056,1441214007528112173),(1057,12986944727088997072925),(1058,12987016787980898795549),(1059,139652339056759),(1060,1531274456545771593),(1061,2150175607069896720337866078683142),(1062,140203907334319),(1063,71334740879533037481164940),(1064,102815948316816),(1065,11252865191024542220294),(1066,3416373),(1067,208915598770235),(1068,3449141),(1069,139104060448981),(1070,262470492037476332790507159556),(1071,2150158272886700103058918511525892),(1072,1139531116745236628),(1073,3416405),(1074,1148522921024913564),(1075,101166412267569),(1076,20670013476),(1077,3481957),(1078,2924853),(1079,20737523748),(1080,1148527868960636979),(1081,193138595101778536932424335364),(1082,3136315815190006538245),(1083,2629929),(1084,16174743721),(1085,3383655),(1086,828759099802067089),(1087,8892344075504718184593),(1088,14295695513),(1089,1745049),(1090,3416445),(1091,4612172457769041264672),(1092,209461327675424),(1093,15101305045),(1094,2523195),(1095,3514709),(1096,3121461),(1097,3121202),(1098,563017030879117371),(1099,1441205211435089945),(1100,977391080570536008),(1101,20670013481),(1102,123708011561121),(1103,20669939757),(1104,169328146489385),(1105,869297544097931408),(1106,1860053724232826930),(1107,1711436586065502237),(1108,2793781),(1109,4612235522459287830578),(1110,17114579137),(1111,37782068178780597851987990),(1112,3578997135614855585817),(1113,169876224393224),(1114,3547186),(1115,3137857),(1116,16980082797),(1117,3449175),(1118,38387896273766103323918406),(1119,55615273684231053514563669),(1120,11806425149668885504025),(1121,12987079838376689066016),(1122,4612235516962065260580),(1123,1715941284600668198),(1124,12752191511),(1125,12348547095),(1126,1507391),(1127,3137895),(1128,1507351),(1129,3383679),(1130,12986944728738130567197),(1131,314474553264290115616936280105),(1132,314473646569925404647941193808),(1133,1715933587817988144),(1134,35737349423136),(1135,1535780805556273184),(1136,4612235510914550038560),(1137,1445708813008764960),(1138,1445708813008863264),(1139,10330613570577740668953),(1140,139102516641949),(1141,1013428677709635732),(1142,14362804376),(1143,2150158270771006118235229424582662),(1144,162147180449284104),(1145,14295695512),(1146,35667481138247558564020294),(1147,14430150840),(1148,122610177507483),(1149,4685968426419525935152),(1150,954858789118541908),(1151,3579051200253343801369),(1152,127556839211161),(1153,2629941),(1154,169889378574458),(1155,2398355980250150895648),(1156,1769665),(1157,2531629),(1158,963886881912307753),(1159,14020088513050138288157),(1160,186922815889476),(1161,10478313637148908298252),(1162,139104395690157),(1163,118210990375081),(1164,110513268007065),(1165,3416421),(1166,3023205),(1167,4169401049958951788585),(1168,106115489931421),(1169,186937647005781),(1170,106114617516182),(1171,23891640365),(1172,2924885),(1173,140202833797310),(1174,4563812388),(1175,17114710209),(1176,11342651542),(1177,127557644656824),(1178,12986944727638283100185),(1179,1873550777608962080),(1180,140200686059670),(1181,1878069770264944708),(1182,208915598639163),(1183,208915733127213),(1184,15571026089),(1185,127557644656809),(1186,16980279493),(1187,557139516568430222437820596368),(1188,9335137996364538290345),(1189,3579091735399373479965),(1190,16979435613),(1191,2629668),(1192,139102986444973),(1193,139104060186797),(1194,139104395731117),(1195,22884532260),(1196,140200283406486),(1197,391859901724770349),(1198,106115422945430),(1199,140200686117008),(1200,210565000568940),(1201,139102986444957),(1202,139102516682909),(1203,1974441),(1204,139103321948317),(1205,16175005897),(1206,13490266265),(1207,139102986395805),(1208,14093884496543493054526),(1209,1384598),(1210,120409141239965),(1211,23958347812),(1212,90678771514416794456850444),(1213,92369177583640),(1214,13577375657532561612880),(1215,1531292598890307652),(1216,27985420380),(1217,1139540462862180509),(1218,68725584339012),(1219,23958274084),(1220,563003285440110633),(1221,1720444882952634419),(1222,11585127269531094761514),(1223,186937646948420),(1224,1477220814650114065),(1225,12618104422856248696854),(1226,120960776314921),(1227,563017029335269405),(1228,208915733127276),(1229,13577312604388260847633),(1230,25994340227052891329839108),(1231,115457101755155197662519358),(1232,1139541012483276844),(1233,132504104607902),(1234,8302025743848535761049),(1235,1013430327178879174),(1236,311984466277949301900057903110),(1237,106115490078874),(1238,37783433354953237272592409),(1239,14429913241),(1240,169328750469161),(1241,28522151972),(1242,2629913),(1243,828698068785561625),(1244,3514649),(1245,8892393607402762928297),(1246,9372085506265733644332),(1247,118210252054681),(1248,15101001881),(1249,1843353),(1250,1261048030589878297),(1251,10330613570576129957913),(1252,14429986969),(1253,1556633),(1254,186923151433801),(1255,186922815889481),(1256,15571017929),(1257,1531277205324767261),(1258,1261061226339966998),(1259,56494765993921874353343644972251496476),(1260,12752068758),(1261,1603340846676647972),(1262,118761685827737),(1263,11806488200064876650521),(1264,46734747705380),(1265,12987016787981905764384),(1266,13134590733973237112868),(1267,1337604827618082848),(1268,19647332181198188591710216),(1269,2398292924906760044552),(1270,1646745),(1271,1261042532427751449),(1272,14295572633),(1273,14295769241),(1274,13208400242012121129033),(1275,19793356988424),(1276,228702781161504),(1277,563017030879117380),(1278,68727664902212),(1279,1582186420220897410657437207363590),(1280,106114751766686),(1281,13208400238162756575270),(1282,4612194984565083340848),(1283,292753768934744072),(1284,9371995421074818834541),(1285,15101255864),(1286,34155733495842075348115481),(1287,4612235516961729716306),(1288,1531393204271357988),(1289,195720318197833),(1290,186925231865941),(1291,127558449963192),(1292,132506252288184),(1293,1531292599292960850),(1294,32702415033070411504780415825524840391599739420676),(1295,869295894763413661),(1296,59379332825161),(1297,59379467067465),(1298,25569361956),(1299,563009333223645220),(1300,101166882299913),(1301,14093884491596093440083),(1302,1228863),(1303,187475122143324),(1304,68727463485525),(1305,12101501001654193168401),(1306,1139532766214004890),(1307,1657386792527208457),(1308,139100838273117),(1309,27489938382870),(1310,27489938382856),(1311,122060220833992),(1312,16175079625),(1313,162730942472200),(1314,139650392899624),(1315,1711436584387567645),(1316,67626139820082),(1317,50583239802930),(1318,2941225),(1319,51177853896877520671843859035959902212),(1320,123709958054038),(1321,9334921800491069710505),(1322,139104395952333),(1323,31133308234820811571667012),(1324,14093884498194169839678),(1325,12618104424505784590406),(1326,7140101492197314670285135609593881),(1327,17114579131),(1328,7986708565),(1329,17114341560),(1330,140200685936793),(1331,12618104419007823659030),(1332,1148524020201029792),(1333,120960776314949),(1334,17114325136),(1335,106114751733918),(1336,1148541614534877382),(1337,7248166948),(1338,68726725247012),(1339,12953575568),(1340,8560284664479895593158),(1341,12618577332155284381778),(1342,995415928669397190),(1343,9298154425228448768153),(1344,977399329524875328),(1345,208915598639149),(1346,186923151450197),(1347,46734143537188),(1348,7969952776390533595172),(1349,995415926924345531),(1350,11990861078954968186946),(1351,208915733127260),(1352,12953551035),(1353,1657456062095818800),(1354,1080987070099333232),(1355,187483712880708),(1356,2576128491667288936085706539925510),(1357,17114300603),(1358,140200283316381),(1359,106115624067225),(1360,1711436585461579853),(1361,230905831440476),(1362,103365905588333),(1363,12752068761),(1364,563017029805318226),(1365,3121188),(1366,68727664771108),(1367,140202565394622),(1368,106115624018070),(1369,968380035106193552),(1370,106114550341789),(1371,869297544769118365),(1372,124829560836994051875938407),(1373,986392784616775837),(1374,104466155413661),(1375,12550865071),(1376,1391679362986295346),(1377,549504031228649522),(1378,140202833830078),(1379,7248240681),(1380,7121289991998519247008),(1381,14647012054643261980678),(1382,1788098381286285318),(1383,869298094726316192),(1384,68727664943163),(1385,1148541614803312800),(1386,563000536660852772),(1387,13208440778807485194278),(1388,77077323026176457953362080),(1389,186923151433747),(1390,1261061224729354257),(1391,2576128492272046993798200480104454),(1392,1139543211641372845),(1393,1139543211641413805),(1394,195718774595620),(1395,14093884496544566927422),(1396,115458024155419724357287960),(1397,124827199257433100461260824),(1398,1860053724232704050),(1399,4685981958109330366512),(1400,1914161240856166448),(1401,169891526836260),(1402,23892369444),(1403,14093884491596093177915),(1404,115460680486561389589545019),(1405,963864884028973093),(1406,8389533755),(1407,7379562355799399538697),(1408,1531277205324840989),(1409,1657386792661680173),(1410,9371954915622247915718),(1411,62129789337645),(1412,2810137),(1413,292183169190855145392263340054),(1414,1008892082800304153),(1415,1441253043412148265),(1416,153941761531912),(1417,14093884482798926438459),(1418,1724943535851757638),(1419,5704851497),(1420,28991586340),(1421,14295834817),(1422,486432745120645188),(1423,328801260268716040),(1424,170159961016922620890219972395906587910150),(1425,27984953380),(1426,119688341966159519812812806),(1427,292760367078383648),(1428,65965332887537622745764464458633101316),(1429,8389361749),(1430,2398355980248607285257),(1431,35738087718944),(1432,102768582504918038352101389),(1433,37783285731458304661184582),(1434,1391638675888308232),(1435,23891640361),(1436,18790686727),(1437,103367511472574634396368969),(1438,40134926139417),(1439,9335119958324179501084),(1440,1531277205459083293),(1441,215425143324316050159313223684),(1442,69823350923296),(1443,328785315202596889),(1444,1139516820946264224),(1445,1441205211434917905),(1446,977386678698819648),(1447,119860459208768),(1448,1900737),(1449,127554892070956),(1450,1556503),(1451,233653804572713),(1452,7583670313),(1453,12544794894093616062493),(1454,119860459012136),(1455,106115489964192),(1456,233651925753892),(1457,169880251342884),(1458,2150158272584468679683760567369732),(1459,292766414593564697),(1460,13577952118284864708656),(1461,9298167929425294434345),(1462,34156213174251582061617188),(1463,233654609879081),(1464,1720444884832141391),(1465,1657394489444884528),(1466,186923487027285),(1467,84632998700288499570180121),(1468,195720653922340),(1469,14093884496544566927454),(1470,4169401045560301264921),(1471,3416114),(1472,4685909891719199416352),(1473,973128469445624129426561712164),(1474,15237560108915519537171),(1475,23891353605),(1476,4605269960899468232479710716852056722574983172),(1477,14093884491596093202491),(1478,14093884494345543311407),(1479,14093884496544901898271),(1480,170158797699037393845380075860786378047494),(1481,1441187618846269481),(1482,1441187618846138393),(1483,139104060399829),(1484,462804624196584107091685435892277950562332),(1485,193520556695584),(1486,111232096385982215399792681),(1487,202317723459632),(1488,153933775577095),(1489,12986944728738533384224),(1490,11806488200064876781609),(1491,3547195),(1492,1441205211435089949),(1493,115458024155414773132386328),(1494,12987016787981905403921),(1495,1261043632543309841),(1496,2523177),(1497,262470492037476332792721752068),(1498,864785694038827049),(1499,17114710079),(1500,17114341487),(1501,131956026736752),(1502,1139541012483776624),(1503,9335119974268373172288),(1504,1387201054407876632),(1505,9334903776744562720792),(1506,119860996178004),(1507,11990734953972924284934),(1508,1441214007528112169),(1509,11806488226453558616105),(1510,8377192305824708099104134078054462),(1511,138553096503420),(1512,56494482003042269768621744773675401220),(1513,71334740861516989100040349),(1514,901257829432726516781122363436),(1515,1342133714939117611),(1516,123322977940651786960912443),(1517,1333091880732401669),(1518,980472087565787576298069237766),(1519,15237542077474378661910),(1520,13208400243661657137222),(1521,6346436628220253446184),(1522,462830544142487055252441233927436171943952),(1523,14020088513050473832525),(1524,55615273738284695477387367),(1525,1441187618107891729),(1526,1441187617638129681),(1527,554629177676250378731163729936),(1528,594245072691046850945888796688),(1529,195718774333445),(1530,2535581000597888955095214551408646),(1531,21103644603739337658805854290623725574),(1532,1441221704109383721),(1533,1441205211434975257),(1534,11806353092075116109849),(1535,195721459277892),(1536,1333126515751460900),(1537,309521886043776919736875819033),(1538,4612235516962065260612),(1539,1148549861207662785),(1540,140200685969565),(1541,1531292599292977237),(1542,27808430166968156451012616),(1543,101161915646038),(1544,8265010643660253265948),(1545,10330505479787026554905),(1546,1085491220020011168),(1547,15571099863),(1548,195721458720809),(1549,169882935853115),(1550,8389361723),(1551,563017030140862537),(1552,563017031214317609),(1553,4612235519711716933712),(1554,14093884496544365551703),(1555,68727664943140),(1556,68727664386089),(1557,1481734860644696132),(1558,4686036006805437251632),(1559,7121271971551957483677),(1560,31240913386208943694517320504715989772413727457284),(1561,32039744327098153717252100),(1562,195720250761257),(1563,1261030437799796741),(1564,9408852907919050186912),(1565,8892344074404938490016),(1566,1616842849465811012),(1567,990910679573168328),(1568,129665264115436073886416921),(1569,1135017068535447637),(1570,16175005895),(1571,50583374045234),(1572,2924580),(1573,1582216129875072045033178003456004),(1574,3166831055063889969479783024677033544689696772),(1575,20669939717),(1576,1582191371074175688496132072275974),(1577,4169292959168036315161),(1578,27985092676),(1579,508963388580864073),(1580,140202833797318),(1581,3136252773041359233046),(1582,15101255849),(1583,1531270608053379077),(1584,292760366205837317),(1585,187473980850212),(1586,122060220833990),(1587,2629691),(1588,35738289135648),(1589,436884901338488840),(1590,792346913925993517147199242249),(1591,1441205211435089951),(1592,14362681496),(1593,1080992017969324200),(1594,1139531666501050568),(1595,89464679944441726964629529),(1596,2892105),(1597,139103322153148),(1598,13245293721362373328918),(1599,1261061223924047894),(1600,35666780058375667755196438),(1601,2629673),(1602,15101239480),(1603,210560839303216),(1604,15101239489),(1605,195730049048617),(1606,15571099861),(1607,1607835650211070020),(1608,486439342995816516),(1609,2629682),(1610,2810197),(1611,12581210934708829569094),(1612,4353854990343801053254),(1613,13577312605487772540976),(1614,23891312681),(1615,119860458913820),(1616,46524744615246169049787012493556785156),(1617,1261112361616670745),(1618,314472437090631397567514615849),(1619,59376648134692),(1620,131957033074761),(1621,11806353092076257017881),(1622,16980082781),(1623,1441214009675620369),(1624,1900713),(1625,20669898793),(1626,1646761),(1627,16174997705),(1628,1589806406750830624),(1629,77077802087504844316606496),(1630,35667481138244808241365040),(1631,980563363679120083354257047618),(1632,1607849945540124742),(1633,2576170576490284032236265043787782),(1634,3547177),(1635,4259615215139179625607818890244983145778774022),(1636,311984466277949300250790461446),(1637,118761550749765),(1638,14647043595235762790406),(1639,11806488226453558517792),(1640,35667370426242523738980420),(1641,12618104422856248696902),(1642,1441214007527866385),(1643,1582216129874555527191914881269764),(1644,1777863),(1645,436884902144000025),(1646,12987016787982039982112),(1647,1139534415280120008),(1648,208915598630941),(1649,23892369516),(1650,208915733127281),(1651,240189082819596848264240037894),(1652,3416100),(1653,980545229865414659283519406086),(1654,11806425167262682259481),(1655,13208440776058034905161),(1656,13208440778807485194310),(1657,1612358493171146822),(1658,1787945546351304722),(1659,4686036011753440862270),(1660,195721459277865),(1661,12550865040),(1662,208915598680155),(1663,4612172460518827106333),(1664,563017031214563376),(1665,111225861386506744732852297),(1666,29058547748),(1667,314474553264218049226805329945),(1668,563017030140878933),(1669,2576145827663652890332513010057222),(1670,171521090038356221333438534353362356461574),(1671,208915598811243),(1672,517249969199395741771411336494911381028870),(1673,117111478747305),(1674,21103644591356310488466182758950109190),(1675,1769950940862922756),(1676,1582191372585517448473403241660422),(1677,162730942472230),(1678,68726725050409),(1679,1148537216421052600),(1680,170158797617887948390144828080598986915846),(1681,25703579716),(1682,2576168106353008928520021565685768),(1683,118781573940590636859768898),(1684,103367511472574634396295190),(1685,123708548587689),(1686,1724931987959431193),(1687,69827377856553),(1688,869299194036617249),(1689,15637995689),(1690,140202833797289),(1691,208915598762029),(1692,292761465516138504),(1693,1072079650509799203137816412164),(1694,127557778972856),(1695,229256563367977),(1696,1139543210634739869),(1697,1788098381286252550),(1698,1612353544697290799),(1699,99136086636484344456749124),(1700,980554900165229981190756499462),(1701,120960776314916),(1702,1139534415280119844),(1703,13135540992944789291012),(1704,11342651455),(1705,25390246441303524050518020),(1706,12987079838376621899805),(1707,208927879831597),(1708,23891681325),(1709,12987016787982040137801),(1710,12987079838376621506589),(1711,6896781870461943915561599875039238),(1712,89162965020890133151481862),(1713,14021056788619290443861),(1714,1711437685778554909),(1715,4612235510914549547037),(1716,1531292598621872157),(1717,28253716516),(1718,139102986395821),(1719,234970917046957106232311787439121556788302328103043078),(1720,210565000568877),(1721,1612358493171146790),(1722,115457101795695840645857311),(1723,195721459277860),(1724,140203907358895),(1725,869298094726381744),(1726,29058621476),(1727,15237542081323005026326),(1728,123315045777661242748026946),(1729,69827377897508),(1730,864785694039261233),(1731,7822284272946888998961),(1732,7896071249241727221809),(1733,17114292408),(1734,139100973129901),(1735,14093884496543895527471),(1736,37726427251135328839297466642518566238126635876358),(1737,2576168112700828883344689084383282),(1738,6788973845004851929136),(1739,1581243),(1740,9335016377732713349272),(1741,37783101291036415141134358),(1742,17114267823),(1743,1148535565274251415),(1744,37783101313559911037378585),(1745,563009333559468105),(1746,972894627433521260),(1747,12987512183940916576288),(1748,1148548761897353430),(1749,140203840487615),(1750,7895891067320796766232),(1751,7248240685),(1752,7583711277),(1753,9334917296339873693740),(1754,93096623027622780084830236),(1755,122610110881976),(1756,140203840487598),(1757,4612235516961394171933),(1758,9408708775686396313757),(1759,36876591321705837538721814),(1760,17114710203),(1761,1139540462862295213),(1762,115465033918153988346789950),(1763,32039854985041848588976134),(1764,119697676230361337695944770),(1765,12986944728737324990481),(1766,139648178249752),(1767,12986944727637813633041),(1768,15237542081323005001798),(1769,4685981958111478079561),(1770,132505648308408),(1771,1144037465084567752),(1772,139101174309021),(1773,1139540461855670429),(1774,1139540461855711389),(1775,14362804249),(1776,16174653609),(1777,572019281995890733),(1778,2892085),(1779,626464158620770006850843443352),(1780,8389402709),(1781,13490389161),(1782,139652608131198),(1783,12101573072442572193860),(1784,1607852145100079154),(1785,47834460659748),(1786,1144036915731415198),(1787,628941550188760278300670296222),(1788,1531345375045763140),(1789,10920981434130827100196),(1790,8032626513990533241755717719015430),(1791,27985322029),(1792,119860459044908),(1793,12953542825),(1794,436896998315409437),(1795,138550881255464),(1796,132505581199544),(1797,63140865323836744350787125590515384326),(1798,63140905975317496875534738511374712838),(1799,524924359167910882125646471193),(1800,972894081234370644),(1801,208915598680141),(1802,212949262507803467967247810566),(1803,1878170375578886180),(1804,13540261456164526620678),(1805,20670013485),(1806,14647012060141357146118),(1807,68725986992187),(1808,2793522),(1809,7748752016770343722993938512707675),(1810,1556649),(1811,208915598860396),(1812,16980222140),(1813,11068532868722635128873),(1814,292760366474305561),(1815,972894631259349149),(1816,628924320449770195765894184996),(1817,139104127500461),(1818,58033125323457012657889344),(1819,76775644991600613758001216),(1820,15905284141),(1821,14093884498192760496190),(1822,11611119674),(1823,945862966101815997614869110846),(1824,8855446054062535483441),(1825,7969957324525483360392),(1826,554661822510672064261955313729),(1827,9372081028503219535908),(1828,131952670539813),(1829,62129789476909),(1830,572025879736934448),(1831,4685981960860659482665),(1832,990910129816657956),(1833,1761433),(1834,1144024264971296809),(1835,12617998399),(1836,144294678971646624732516993322805295824902),(1837,1441221704109482016),(1838,139104060186811),(1839,14430052545),(1840,517249969381977048028004932611821887700998),(1841,1062955627482316973),(1842,1013431976379195590),(1843,14430150825),(1844,118761550749732),(1845,534854476883414268674524348448),(1846,235846922059784),(1847,436876653591994376),(1848,15571026113),(1849,1769641),(1850,972878685924098150),(1851,508942495376580640),(1852,235850949083209),(1853,139102516633757),(1854,169880251416649),(1855,7707625167344005455917649026400260),(1856,46734747705394),(1857,9372085521659903320190),(1858,9335065932722917834780),(1859,139100837789737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc3c58de90f01 0x3a2620184868c67 0x3a2e264851d0afa 0x182418281790961) (w 0x1e1c32b854d0caa 0xdcc1ba801105ee 0x3a2c28f849b093a 0x16742cf84fb089a)) (q (w 0x7b414582530f16 0x193416682c703fa 0x21ec354886b0cd6 0x18c431c863710b2) (w 0x12c609f83a30dda 0x18260b8816b0ee5 0x8d2745c28511d1 0x2d72258c53f0962))) (q (q (w 0x216c3b98ac509e6 0x39040fe81f70516 0x3a3628a82cd058e 0x15f442d84431619) (w 0x2da65b482c49d1f 0x7dc3b98e8b0ea9 0x3a3c2648b6903fa 0x2f1a746ce8d0262)) (q (w 0x4a463b8d4f03a6 0x2f240b58bdb1a36 0x1e2c3e381fd17da 0x19347468731101e) (w 0x21642dd886b0cd6 0x14541d186ed0c6e 0x153441b44b18962 0x14fc25882348f8f)))) (q (q (q (w 0x10fc19c44b184a6 0x3a362be8b97178f 0x1272748c5510a4e 0x15343d04e939c92) (w 0x182424e4e958f3a 0x13247498e9789de 0x113424284030afa 0x1934163828b0b3e)) (q (w 0x18dc42c86a910d6 0x1bb429f82350c72 0x20a2749c13f0962 0x3a661db87c78f8e) (w 0x20ec74c83d70f8d 0x3924371885a9d37 0x7bc3c24e9d905e 0x13bc1b48e95092e))) (q (q (w 0x48c0988e8f0a5a 0x8f416382c507a2 0x3a44186859d0516 0x21ac3268e9d0e3e) (w 0x8d42a8863710b2 0x20b2296c6ed0a7e 0xf84747c8230a9a 0x3a6c749852d07ae)) (q (w 0x238c16344b18962 0x94c258452d827e 0x238e29f82348963 0x3a4e3c3854d0f05) (w 0x209a528c23d14a1 0x31d274ec8350a9a 0x8f42ce4e9f885a 0xc34748ce9107a2))))) (q (q (q (q (w 0x3a8e29f8b7e9d43 0x1d8c35588931c4d 0x94c25885150a7e 0x8cc4828e509127) (w 0x14fc7248e9d120b 0x15343f74e278a76 0x332c2ba4ea58fe6 0x216443587010942)) (q (w 0x14fc0b582330c6e 0x5ac4824ccb8a76 0x12c2482c53b0a7e 0x27543c24ccb9996) (w 0x3a8c04884670bd6 0x332c74983d10796 0x1bb4713871f061a 0x1daa449c8930962))) (q (q (w 0x224a665c7670a9a 0x4245c8489384a6 0xb1c2ba82e11723 0x2e8405a8b9b0942) (w 0x193438084e309a2 0x7a44dc86a910d6 0x18dc42c886f03f6 0x5ac11987990c72)) (q (w 0x3a94747802d027e 0x12c429d853f1d26 0x224c1f183e107ae 0x93c3e144b184a6) (w 0x389e12787769127 0x1f3a751c24f0f99 0x93c753c7cb0a9a 0x3aae21f8b4e9d53)))) (q (q (q (w 0x3c0688a8d1a9d 0x128409980ed01d2 0x16f4435875b035a 0x3a8c201844304f6) (w 0x15fc31c86370f22 0x132c26d8d4d1ca2 0x5ac47184c909b2 0x1f143e087d301de)) (q (w 0x3aa41d1853f049e 0x145425f83110962 0x3a82546c7630aa2 0x93c74d87d10e3e) (w 0x394625886ed1d52 0x3f274dc24f0fa1 0x3a8c3e2872102d6 0x224c1e58467049e))) (q (q (w 0x394474d871f061a 0x12c475486ed151a 0x3aa207ec4b11c4e 0x94c25880fd07ae) (w 0x12c629f8d3881fb 0x5dc32d81250b61 0x346c6a78765035a 0x21ac201828504f6)) (q (w 0x15fc3cd85bd0b76 0x136c31c86370afa 0x5ac07782330992 0x14fc40f87fb1036) (w 0x2a360108027002a 0x1274264857d0f8d 0x11e43194d3982d6 0xc845bb46338a2a)))))) (q (q (q (q (q (w 0x119c569848f0246 0x15f42648b6896ef 0x193431b866b03fa 0x18cc4184b6990b2) (w 0x100c69c8b7716d2 0x3f4376853d1496 0x26e42a88515097e 0x8d431b886b0c72)) (q (w 0x7f407e8a8d0a7e 0x154428a84bf0622 0x18cc0b586168c67 0x494625463383fa) (w 0x6b41a2813101da 0x9ec5c384a10eca 0x21ac3cd8403050a 0x7a42be857f0b7a))) (q (q (w 0x18e431b81fb03de 0x3bc11986170992 0x38443f6816b005a 0x14fc40f87fb0e4e) (w 0x36ac4954a8d81fa 0x100c1d44b6988ce 0x1324625c57d16ef 0x223c29e883b01de)) (q (w 0x353e29f82350c72 0x2ddc2be84c91d2d 0x223c4358d4f1d32 0x2a3411a86390c6e) (w 0x18ce29e853f0c66 0x20642a68a71102d 0x19341634a8d9036 0x353e42c813f1c1e)))) (q (q (q (w 0x5ac1868233151a 0x2a3629f881d096e 0x12dc54a8b691d39 0x389e58b8ea49c23) (w 0xc347138a7116d5 0x15bc3b18a8d1c22 0x154407e86ed0c66 0x4240e585c28c67)) (q (w 0x21d41638caf059a 0x14f409f8c6b13aa 0x216432686391372 0x3a4a546c53f046a) (w 0x1e24546878516d2 0x223c199877b096e 0x1df43c082350c72 0x1bb429e853f0c66))) (q (q (w 0x1f4a319c55101fa 0x132474d87631896 0x5ac3e1849d096e 0x18dc447886b162e) (w 0x1f243bb82350c72 0x14f429f824f0c66 0x3a3a319c55101fa 0x205a376c3db07ce)) (q (w 0x185a3b1c81b0a9a 0x2fea5b4c16503de 0xa143cd4c4b83ee 0xb42588b690eca) (w 0x274426487ed0afe 0x14fc3b1881f01de 0x34e2258c54f01fa 0x20245b54e1187b6))))) (q (q (q (q (w 0x21ac52584031c22 0x12c429f82350c6e 0xf9c7134e118a7a 0x18cc2588e1107b2) (w 0x8cc6a788188963 0x14fc3b1816b182e 0x305c5b54d4f81fa 0x353c6f486ed1c4e)) (q (w 0x18cc2a784b10ade 0x274458b88928963 0x3f425887c91d52 0x12c612786330a9e) (w 0x274431c8e790ef5 0x12c43c08e93046a 0x153c07e853d0a7e 0x9aa07ec2530c66))) (q (q (w 0x153441544b1822e 0x224e6eb88468c67 0xa145098a390915 0x1a143b8886b0d4a) (w 0x4fc19988ff0d0e 0x224e68988929473 0x1fe25b5c1090169 0x14ec4108cb506ba)) (q (w 0x26ca1aec3670a7a 0x2d724d9c6370992 0x39544104d4f8862 0x153441588f707b6) (w 0x15541b3878d1072 0x100c69c4e1181fa 0x18dc447886b0752 0x37a40b582370c72)))) (q (q (q (w 0xf6c1f187631d26 0x3f42aa853d0a7e 0x2e6c5c882c69a73 0xbac3e385750c5e) (w 0x2e8405a84a105c2 0x21ac32687011d16 0x7a474a89b90d52 0x18e431b885903f6)) (q (w 0x332c119861716d2 0x3a94016816b140e 0x14ec29f83d71d26 0x34e409f80fd0aaa) (w 0x2e4648a879496d3 0x25340774e518fee 0x1dec3f687f71496 0x28f272ac53d0a7e))) (q (q (w 0x4fc29f8e79805a 0x3a5c74087809d2f 0x395629e853f1caa 0x5ac74bc94f058d) (w 0x39546f487811c1e 0x2da609f8d3916d2 0x39dc41f8a390f4d 0xdd4449882106ba)) (q (w 0x14f429f883d0ff2 0x21e409f847906ce 0x3f42a98b69097a 0x224e145859e86bb) (w 0x193466e86f5058d 0x4fc31c88590d52 0x3a7429f82350deb 0x21e42aa83d71d4a))))))) (q (q (q (q (q (q (w 0x3f42a98b69097a 0x2a343fa4a3986ba 0x2f12546c7ed0fd2 0x34e671485810862) (w 0x3a663cd8e55850a 0xccc40e4e9b8eca 0x238c31c86f5111e 0x28e4546835d0a7a)) (q (w 0x3f443c8553097a 0x1dc21aecb6902fa 0x1d9237ac833087a 0x1a7a51cc819087a) (w 0xf643194a8d837e 0x3a3a319c8331072 0x20625b4c3d7190a 0xf647524ea18666))) (q (q (w 0x3a82376c6ed0fe2 0x3a8629e853f1c42 0x3a841ec8e810ec5 0x14fc1ae8b690dda) (w 0xd7607e85550a7a 0x1e34740cb171041 0xea40b589569d43 0x14f429f87631d26)) (q (w 0x12fc293892e9d53 0x384475483db0f86 0xd7407e85550aa6 0x38462c084030afe) (w 0x1e32754ca211041 0x3aa2756c7f9097a 0x2d7a754c3670a7a 0x19bc4974a1f943e)))) (q (q (q (w 0x100c0918de68cdf 0x1e340168a61147a 0xd9c41080a90a7e 0x136c4de857e9bcf) (w 0x21e4754883d0992 0x23dc1ed87f91bce 0x1f5441c854d1056 0xd9c1ae80fd0aaa)) (q (w 0x48c13e84a6937b 0x105451e85810eb6 0x1f0c530802d0806 0x3a9c47b83db0f92) (w 0x1554054853f0eee 0x379e2b7835d01fa 0x3aa61f183d71d49 0x384420a82831995))) (q (q (w 0x3aa46f3876314c2 0x1d7a708c0fd0aaa 0x298420a866f0506 0x38441ed8a618fda) (w 0x26f407e85551d52 0x14fc7374e119bce 0x39bc4b28cca9cdf 0x15541eb8e93005a)) (q (w 0x3abe7088de701fa 0xfb468fc2ab1a3d 0x2a470883111d5e 0x26f423c80fd0aaa) (w 0x3aa45304de79bce 0x12f41ae85550f86 0x26f46f380fd0aa6 0x384673e88e294c3))))) (q (q (q (q (w 0x14f475388f70f92 0x3abe53080fd06ba 0xb842d4869d08c1 0x21408183bf07ee) (w 0x2c407484830936 0x26e42de86a910d6 0x5401186390c6e 0x332c0998e6f046a)) (q (w 0x160447484c90806 0xefe1b3853f0afe 0xefc1408db11d29 0x14fc1f68e9d06ea) (w 0x144a1dfc4790152 0x24bc2cf83c9124a 0x298475783bf0556 0x26f46f38879097a))) (q (q (w 0xefe07e85530aaa 0xfde3b18a310f8d 0xf6c3fb8a310fd9 0x3a521fbcea907ee) (w 0x78430b81651812 0x18da230c2ab05ae 0x3a54450861796de 0x39bc665846104fe)) (q (w 0x15541fb853f005a 0x1f1c1ae8ea701fa 0x11861b38847077e 0xdd426b8bb91845) (w 0x118474988791d3a 0x14ec75387c7108e 0xefc1fb835d06ce 0x20821fbc0fd0aaa)))) (q (q (q (w 0x11861b3883f1462 0x347c3e98a310f91 0x15541fb88f708c2 0xefe1df835d01fa) (w 0x38421fbcb17103d 0x2da43b186ed0a7a 0x118607e8555077e 0x11845058d1f0f99)) (q (w 0x15541ae83bf0c66 0x1fe207ec36701fa 0xfdc3fb435d9d42 0xefe19987f486cf) (w 0x11c4230c51100c1 0x18ce536859f0b3a 0xcda34ec2530ab5 0x24405a43378826))) (q (q (w 0x1b8e37185848ddb 0xc724dec4671cc9 0x3cc0464a3186de 0x10d406285810922) (w 0x3982062c46707a6 0x10b46f64a619a1e 0xf561ea8e2e96d3 0x3dc089807702c5)) (q (w 0xad412440f581ea 0x58e08187ea81ef 0xd3c24947eb84ca 0x2dbe142814909ee) (w 0x37325dcc4f31bb5 0x2092665c0fd04aa 0x211e42385490a96 0x1cea0a8c15110a1)))))) (q (q (q (q (q (w 0x37326edc739037e 0xf744234de781fa 0x332e66585551bce 0x2d12423c9af108d) (w 0x28b41624de78272 0x1e6609c8798945b 0x326a6f6c53d1091 0xdc0304e1183fa)) (q (w 0x38be29f892c806f 0x25ec3a08a870e8d 0x154c2a8825507ae 0x2a1e07e853f13a2) (w 0x39863a4854d0e99 0x220c1f58e270ec5 0x398412a8e930aaa 0x104c5514e2781fa))) (q (q (w 0x1e645e187389547 0x1e6607e81fd09b6 0x1d1c1eb8e910aa9 0x12dc186874105da) (w 0x13242bf87990e9e 0x25ec54380ef1c5e 0x14fc72987370e96 0x1d1a3ccce2701fa)) (q (w 0x8cc48288591546 0x1cdc3a5875112f6 0x241607e853b0a7e 0x24124eec3dd13b9) (w 0x1e6671387991ca6 0x389c3cc8e530e79 0x39823cccccb01fa 0x24163cc80fd1386)))) (q (q (q (w 0x241a543c9030585 0x12540fe897b0246 0x311418683210e9e 0x1cdc39e8a710516) (w 0x14fc60b8e531256 0x24141ec846701fa 0x2a9a190cccb0f32 0x28bc6f6479994da)) (q (w 0x126a482c53b0826 0x223c43583a7129a 0x28be29e86390c6e 0x38a4538c4310671) (w 0x2a9e1428aa38b02 0x1f1c1768a2f11c5 0x25b43b18ea5120a 0x3f47308e8f13e2))) (q (q (w 0x135c17689fc8ec7 0x39844e087628f8f 0x8d23b1c25301fa 0x1d2c4828751145e) (w 0x12f43a08a0b05da 0x3f429f87470aa6 0x14fe3b1825311ee 0x2774471cd330ab1)) (q (w 0x94c3b1853f07ba 0x9e40a843218642 0x14c4041853282a3 0x14ce6a787548a63) (w 0x15fa29fc4311779 0xf742ac476384f6 0x152c414490584ba 0x211c6e649fd907e))))) (q (q (q (q (w 0x347c4844847849e 0x39841278847145f 0x14ac16e4bc381fa 0x353e12d85549997) (w 0x3f4423825b14c5 0x18207ec3211786 0x15ca190c15b0296 0x11c40304847944a)) (q (w 0x5ee00c817a9787 0x1e7a6f6c1d71351 0x2f0c2cf4e2782e2 0xc6c4c8802e9787) (w 0x398627d8c229c5f 0x15fa732c251135d 0x152c3f74e6f850a 0x152c40b4e8f8ff2))) (q (q (w 0x22a411d4e919042 0x21a44818ba49d3b 0x3a9e31d823a9d43 0x3aa62ae84131559) (w 0x3a82757c2790359 0x15145544ea182ca 0x2c9a758c55d132e 0x943604b2783de)) (q (w 0x594318823a804b 0x3ad61ca894a9d67 0x2c9a75bc55d1acd 0x22dc5894eb98272) (w 0x2446bf4ebb9752 0xb1414582431d66 0x9126bfc1ef08aa 0x2e9c38a4ebd817a)))) (q (q (q (w 0x21a275fcb13174f 0x3b065e589039206 0x1e02591cb230e19 0x3ad2761c783060e) (w 0x1fbc3af8eb588aa 0x3b1e09c8eb69d8b 0x278a4f0c16b13c1 0x1fda764c6850d4a)) (q (w 0x246c64e4ecb860e 0x22343d94ecd85da 0x6c53387289d9f 0x32cc3ce4ed1802e) (w 0x3b5622a8cd29da7 0x19c276bc29518dd 0x3b66242833f080a 0x3b6e09381350b61))) (q (q (w 0x372a76ec1fb1649 0x2e403c4137826e 0x9441228ebd19f6 0x33ee761878a80f3) (w 0x359a6e5c1ef0599 0x3b343af4d678272 0x4e46e54ebd8eca 0xf1a76fc7670f3a)) (q (w 0xb12770c0170036 0x3ec0a2829100e2 0x15a41168e5b1726 0x15a411688a49dc7) (w 0x3b9e0df879a9dcb 0xf02774c1bf0f49 0xb8c17287dd08aa 0xe7467a8b249dd7)))))))) (q (q (q (q (q (q (q (w 0x3bb60df879c99eb 0x3bb40df8ca50f29 0x3bbe0df87a09ddb 0x1be2773c3e51dcd) (w 0x3b343864ef1929e 0x150c4b88ed29de7 0x192c46988551142 0x69c0f782c50c92)) (q (w 0x9f4134828b1dda 0x21544c588a09da7 0x3ace759864b11a6 0x209477784551afe) (w 0x9f4134828b1da6 0x24544134d7f84aa 0x1fbc3ce8ef31716 0x2c4c1ca85de9da7))) (q (q (w 0x3b4a2efc22d0ad2 0x3a842ef879d050a 0x177c75f88248bbf 0xb122efcd7f035a) (w 0x395c6bfc1ef1d66 0xf741f585de9d67 0x3afe1f288168bbf 0x115413e8eb31dcd)) (q (w 0xf947674eb39d7e 0x6b458987150c76 0xf742ef8ebf1d66 0x3ace48a876c8bbf) (w 0x248e42a88631245 0xb1c76f828b1b19 0x4e420a89230c96 0x3af43474d8d8ece)))) (q (q (q (w 0x252c3b583031daa 0x3af61d18455072a 0x4e4769cb450359 0x3af43b38d8d1dbf) (w 0x36361ee83eb1d8a 0x396a75ec3e50ec9 0x2e040d648b7916e 0x3ae43cd84ef0ec6)) (q (w 0x206c3f68dd3103a 0x4e41ee83e51d7e 0x177c6c683eb1d7a 0x6b43b186088bbf) (w 0x284c58984a10992 0x22ec48d870f05da 0xe5418183c10d1e 0x1e0c3bd878108aa))) (q (q (w 0x1e1c1ee83eb07ca 0x234453345df8bbe 0x3636324868d1703 0x3af62c08e291d05) (w 0x6fc3d38d8d0df1 0xc0c13e82690516 0x2e026c6c78d1072 0x1dc420a89230d1e)) (q (w 0x2e0641c83031b1a 0xdd41ca82ed14ad 0x295c23e8a4a94af 0x20f40fe8c67059a) (w 0xe543d38285122a 0x295e1168e050ee2 0x193453388cb0df1 0x26c431888590d1a))))) (q (q (q (q (w 0x2e040d6830314ae 0xf9441587f91042 0x20e412a83dd07d6 0x286a2efc5df0f1a) (w 0x3aa42d88acb0732 0x1aa46c78ed71b9e 0x1c1446986530d0a 0x2a3c37d87070e02)) (q (w 0x20a4412855d0826 0x1ca43ff87dd0fde 0xf741f58ca51197 0x295e18388369437) (w 0x232c52b8a1b1d95 0xf7467d83eb07ba 0x9465f48cb8746 0x186c44288a10322))) (q (q (w 0x59434b868f0c76 0x21643808cbe804b 0xe7404d82330bca 0x941e083c70a8a) (w 0x7bc0b28d7f052a 0x3b3a012c4550aba 0x6b458987150c76 0x141c012879b037e)) (q (w 0xc0c76381110eca 0x1c9c3ed87ed08aa 0x1e0440d881f0ff6 0x2a41ee83e51d7e) (w 0x3422012c8cb07d6 0x2082465ce050a86 0xfac1f287f91312 0x177c012878d107e)))) (q (q (q (w 0x177e1768180804b 0x206450dc39513c1 0x1fc41ee882307ca 0x24525c0c78507d6) (w 0x2b044344cfb850a 0x36362108eb09aff 0x1f22012c0251701 0xf943e587c3194a)) (q (w 0x1f343e783dd07d6 0x9601287d50eee 0x2e061768c8f0941 0x662652c9310049) (w 0x141c6124eb18422 0xcfc14988ef1986 0xb1c76b8d5d026e 0x1a5c34686530d42))) (q (q (w 0x1ab26aec13908aa 0x10c19f80eb0c02 0x19c42ec80db0832 0x141c2f185e70bea) (w 0xa541498c250136 0xf046e28541073a 0xc0c6ae83c714b6 0x33d2021c13908aa)) (q (w 0x3b5c1e383c1026e 0x194c33f86a9058e 0xc0c02187150e26 0x12d2021c13908aa) (w 0x3914413409b8392 0x209475a876a81d7 0x3b244e941379036 0x1d9c4138419882a)))))) (q (q (q (q (q (w 0xfac1ee8ebf0fde 0x1fb46e9881c896b 0x135c73788288bc7 0xdd428087450992) (w 0x1fbc25c80eb104e 0x18410b80ea99eb 0x9040cc81db0422 0x94475f8cf501d7)) (q (w 0x2fc04f83eb07ba 0x126c13e88b899eb 0x12e471f87f505da 0x16e41b88bf09abb) (w 0x1e41648403025a 0x38fc3fa827d0606 0x35740cc81e10422 0x164c2b285670a12))) (q (q (w 0xfac1458971133e 0x1a5c3298395017e 0x184031868f1236 0x1c3c58981ad157e) (w 0x24422a89931176 0x944120809f04a2 0x357625c8eb080f3 0x1e43f68dd3103a)) (q (w 0xfac012825119ea 0x329405f809f07ca 0x16042018d5a80f3 0x6b413e85530316) (w 0x22ec350870f1626 0x295c22a83c30d1a 0x206c3f98825072a 0xf74012825100f2)))) (q (q (q (w 0x329404883e507d6 0x4e425c84b480f3 0x94407583dd0ece 0x2fc04f83eb07ba) (w 0x252c6e9876c81d7 0x178c22a83951d8a 0x94407585530972 0x4dc1f283eb07ba)) (q (w 0xf941ee802500f2 0x357471b4079994a 0x27c05f80790f96 0xf740128251194a) (w 0x33bc417407987d6 0x33c441740eb8972 0x18a407581990422 0x27c05f8a670d26))) (q (q (w 0xf9440c82510122 0x208c1f587f10606 0xbb415c40eb87ba 0xbb43d68cee826f) (w 0x3ac1224199872a 0x941288079105a 0x3ae6ac883c80f3 0x12e441e82ed1bdd)) (q (w 0x299c3498603032e 0x9444988091017e 0x1fe418183e51042 0x20e4732882b07d6) (w 0x9601280791066 0x5ac03cc9031cb5 0xae62288ba2832f 0x359225ac0750911))))) (q (q (q (q (w 0xd146a945e3910a 0x359466287068e1f 0x8d40fd8d188f5b 0x1ea245dc2cd0476) (w 0x7bc36a4931911a 0x295e0df87729297 0x299e19f884311dd 0xb325d1c41b1301)) (q (w 0x2fe476d82c71dba 0x33c61178234994b 0x201c67acacd1949 0x18ec329872d0fc2) (w 0x34643838d649a33 0x5947784d19906e 0x194c31d8cf49abb 0xf0a6e2c70719eb))) (q (q (w 0x10b47554def8212 0x1e546e987a29c6f 0x7f45774e3f8f3a 0x39be12a85549c8b) (w 0x7f46ca4025804a 0x3aae1c7832a9b2b 0x1dac3b68dd30ebd 0x21544c582329d63)) (q (w 0xb1c324864b11a6 0x209472288269d8b 0x3b260b58ec09d8f 0x31f6501830318f9) (w 0x3b3e13d8e370b09 0x35fa773c54314e5 0x23341634d7f845a 0x12ec7554eed8272)))) (q (q (q (w 0x392e2808e4a9d57 0xce2515ca2b0785 0x13cc777c581085a 0x1062778c76304f6) (w 0x12e40cd44198272 0x3bce23d83188337 0x8ea628cb9318a1 0x13245634ef582e2)) (q (w 0x3be60df87a69def 0x175277dc5631afd 0x2445ef4d279a4e 0x3bf6176879497bf) (w 0x1282262c4c515bd 0x1c425a4eff85ea 0x100c64784a480e3 0x12d62bf85810992))) (q (q (w 0x3372444c889151d 0x2f1a647c1fd1972 0x15a40d64bc7885a 0x3c0e1cc8a4a9e03) (w 0x1c1c3298bf91a75 0x34ee2ae84130aea 0x2b82071c11901c5 0x30ac18c4119850a)) (q (w 0x10c45df4ae185da 0x106c4444bbf8afe 0x38c1374c2b8272 0x11546ad40e384d2) (w 0x356e2808b0684df 0x3c161b283630b25 0x1c2643487091625 0x32e60fb8cb913c5))))))) (q (q (q (q (q (q (w 0x50416580750915 0x313c45483ae8283 0xdd437548a985ea 0x245c3e146eb89b6) (w 0xf3440b4f078f96 0x3c2e0b785a89e13 0x16c46a1cd430475 0x47c74f84749e1b)) (q (w 0x238c48b8c6507a2 0x3ac675887669d3f 0x3c3e44f8891127d 0x1c52551c27d1545) (w 0x3c3245acb8b116a 0x18ec45d4f11824e 0x275438b48bb8ca6 0x15bc0e04f13802e))) (q (q (w 0xb841d587da8383 0x8bc78142e585ca 0x262a78bc09d1e2b 0x385a78cc64911a6) (w 0x13cc2c24e1790aa 0x3c7653885809e37 0x150c5744d419a82 0x215432488d30466)) (q (w 0x1d3c0b888410c96 0x192a574c7391a82 0x10545d48d419246 0x37a574cae90e6a) (w 0x945744f1f8ade 0x1d3c65c874095d3 0x1cdc1298879122e 0x3ad420a8d5d0e92)))) (q (q (q (w 0x2bbc3a64cb98272 0x259c3a74f2183ee 0x3a8439b8f211e47 0x1cd4574827d0e76) (w 0x2ba601287391972 0xd1c19841c18382 0xeb42d9845109fe 0x1514117898b0b1e)) (q (w 0x8ec11a800d0a86 0x17ec42a886301da 0x2ea4324864b11a6 0x70439a8139082a) (w 0x1cfc3a189150e9e 0x70657480250e2e 0x223431888d31755 0x16cc48a874e8b67))) (q (q (w 0x2ba401281c10e76 0x1cd46f3873a8383 0x940e0828504f6 0x9a40d641c195d2) (w 0x2ba614582910b67 0x1d025d5c253122d 0x21e448b874f0a1e 0x2c9c3a4873704a6)) (q (w 0x1cd409c8eb5082a 0x2ba413d827d0e72 0x940e08291035a 0x143e22c8d0a8383) (w 0x81265cc2f3075d 0x444ce485390a6 0xb9478989d508b2 0x25c42c883ab0476))))) (q (q (q (q (w 0x234c42a88630bda 0x19342a18545045e 0xb1c66d86490c96 0x7040128de7827e) (w 0x4fc5a285b29e43 0x16ce0e08f210516 0x2b7404889d90ea9 0x2a2c2234f2593aa)) (q (w 0x3ace75987569517 0x3ad675a84151e2d 0x19343d785ed1e49 0x1d843ab8c4b02de) (w 0x8ec17284150e32 0x3c5e42a88631246 0x1d5c792c5e51d69 0x3c4c4ea8b9b164a))) (q (q (w 0x17ac3518caf1896 0xa2c09f8f170c96 0x1d5a78bc293052a 0x248c11d841502e2) (w 0x259c3aa4f2790aa 0x3ad43b68757164e 0x2e6c0368b250bca 0xb3478989d5016e)) (q (w 0x3c9c32585eb0d46 0x16cc13d827d1e2e 0x2d140d68f21052a 0x70601281c1027e) (w 0x25022d9c09112e5 0x6fc3b44973897a 0x262c4eb88fa9d6b 0x215443182350a8a)))) (q (q (q (w 0x2104324864b11a6 0x3ad43cf49d783ee 0x275e072856f13ae 0x8d42a18ae71059) (w 0x192432588d310aa 0x2be2789cb0d058e 0x1edc446863111a6 0x7043a58f1313ae)) (q (w 0x387411d49d7804a 0x2444ec4af9846a 0x275e57489d693b3 0x109e1a183f3084d) (w 0x1a6c4118395150a 0x4a425b85b513a2 0x2c5c5d782c30fe2 0x1cac401856f03de))) (q (q (w 0x193431c888f1372 0x1e140b8823b10b2 0x9944c6819d12ce 0x5c411d86310c7a) (w 0xa4411685690e96 0x20bc0728aa30f6e 0x2a8e4b387848d37 0x216432682c303de)) (q (w 0x2a2a70ec1710476 0xa440d685811c52 0x1a6c5868e1d0516 0x1e7a545c82f0e96) (w 0x275c4178a8b122a 0x21024ebc0250382 0x223414888590c9a 0x2a2e0b88e2c9083)))))) (q (q (q (q (q (w 0x21040d6827d0ed2 0x3c4a78bc79f03ee 0x9ec14287b70522 0xe6406c4f139e2e) (w 0x253c1614f17872e 0x3282790c1ef02ca 0x27444dc8823186e 0x8ec3f88639096e)) (q (w 0x259c3c28165168e 0x1a6c5868e1d0526 0x20bc3ef88030f3e 0x2d0a34dc74b1e26) (w 0x274441180b1186e 0x7ec4e287f1096e 0x18e44dc87df1006 0x2a8c0e3874b111a))) (q (q (w 0x18f4326898d0586 0xa44116863110b2 0x9ec58687b7111a 0x3c4c417869b19f6) (w 0x940e0874b13ae 0x17c4280881a8383 0x206a0e3c79b1b0e 0x26da2f8c54315ce)) (q (w 0x1e041298d87027e 0x7043a38819038e 0x2d920e3cae9004a 0x159c250849d09b2) (w 0x71e0df81c68d37 0x19244698b8b1035 0x71c4dbc1ad1cb6 0x20640128747027e)))) (q (q (q (w 0x17c411a41c78382 0x192c42a864911a6 0x206472b87651752 0x20640e387651dbe) (w 0x2a2c3b241c78382 0x9ec13e879b1b0e 0x1d1c09f81c7136e 0x71e0e08819004a)) (q (w 0x1e022f8c27d1a71 0x1e6c59389b792ce 0x275e09f891513a3 0x4fc4eb827b13a1) (w 0x71c40e8ed31032 0x7043a38819027e 0x2bac37d41c1804a 0x1d442ae8413151e))) (q (q (w 0x33dc41641c78e96 0x71c6f388310aba 0x34ea0e3c1c1004a 0x32bc4e8cea902d2) (w 0x1c1c3298e250e6e 0x1d2c3a88413151e 0x943a1873f0e2e 0x17b456e87ae93af)) (q (w 0x3184325864d10aa 0x2a8e09f81fd17f6 0x2a8c575ce250f15 0x37a43f28731101e) (w 0xa2c14a829313ae 0x3482551c1c1038e 0x1c045478be71a1e 0x8ec46e88590276))))) (q (q (q (q (w 0x102c5d94b658aba 0x2ece42a8981046a 0x102c61bc701151d 0x2fb43d788ef10b2) (w 0x13742668bb30c96 0x18ec5f687ae89bb 0x13744cc87070ca6 0x390426ecb6502d2)) (q (w 0x1f7c40185150f0a 0x275c4188e250e56 0xa2c14a82931546 0x27420e3c1c1038e) (w 0x1cfc3a187370282 0x1aa438386530e2e 0x234c52c84590e0a 0x275e2098a8f0df6))) (q (q (w 0x16fc3158f0b0409 0x5040e68ea90baa 0x275c0be82c515b6 0x1d0c52c858f08b2) (w 0x234c2ae87170e7e 0x1a1438386530df6 0x2a3c38286a90e02 0x2d2c4e841418826)) (q (w 0x1c5c39f87430e6e 0x104c54787070ca6 0x50414582951c4a 0x506012874b0ea2) (w 0x1e9409f8b451c79 0x8166f4813f164e 0x17ac6528f2513a9 0x1dbc20a89230c96)))) (q (q (q (w 0x37a44078731040a 0x379c1458aeb052a 0x71c0a080251bd2 0x102c33842058382) (w 0x4a42ea83490982 0x2fe45f68999151e 0x1934380858f058e 0x1574318885911a6)) (q (w 0x214410f804a8c57 0x2c3421088888097 0x18ac5d848898ed2 0x274639587df1006) (w 0xd24260840b17dd 0x2a3c0e6813b0252 0x163c16382c51332 0x2164469864d0e02))) (q (q (w 0x3bd44ebc55d0c62 0x141c0ba8bb29547 0x234c4c0858f083a 0x2bae2ae86490c96) (w 0x22144cc84c90095 0x4a44298d8f0e1a 0x2bac16382c50276 0x6b4551879f105a)) (q (w 0x27444eb888d0476 0x1cac3ef88031112 0x2fba025c55d105e 0xd2414982950c5e) (w 0x1c04547840b1332 0x2324056488990b2 0x23743c2806d04a6 0x1934444813b17da))))))))) (q (q (q (q (q (q (q (q (w 0x8ec31c88591372 0x2aec19c48898516 0x17aa4e8c2790386 0x108405689d79302) (w 0x744e88769161a 0x94c12180910336 0x22240b587851c4e 0x12c1458291035a)) (q (w 0x5041028831105e 0x336a025c1c1038e 0x19cc0ba81418d82 0x2a3c26083490476) (w 0x2154442858f1332 0x1924325845111a6 0x1f6c39388971a0e 0x2fea0e3c55d0ff6))) (q (q (w 0x1c047064205929e 0x804444c23b10b2 0x1fec3ed8727040a 0x32fa102c293052a) (w 0x133442a88850f56 0x5a45fd89ad0c96 0x38943c047ab83fa 0x1f6c39382050f56)) (q (w 0x71c145855d0ff6 0x943a38819103e 0x207a102c04b0382 0x3740304aa39c1e) (w 0x214c13c806301ea 0x3763fd87270f36 0x37207acd371cb1 0x105c20380f5011e)))) (q (q (q (w 0x359454787650806 0x2164326870117f6 0x94c55f82430476 0x1f6c3938aa30f02) (w 0xa4c14a828b0ff6 0x207c0e38291035a 0x2f1206ec7471032 0x70e13c81c31576)) (q (w 0x70c3b280af1ac9 0x90c048819b003a 0x5c43cd41c384a6 0x37455187810386) (w 0xa440d68205103a 0x207c09f81c70516 0x70402587471032 0x2b9c3e7404b804a))) (q (q (w 0x7061d4854101bb 0x18c44698af70f9d 0x163c28785908387 0x15a406f87a8838f) (w 0x1d6c469856f01ba 0x234c44781c1082a 0x1b8a102c6310c72 0x71c2b487a904fa)) (q (w 0x26e439087c115ba 0x100c5ba863710d6 0x70420a875b0822 0x18e431888d3111e) (w 0x1f34012873d0476 0x1f34102823a838f 0x3720e3c1c70eee 0x2a0462040dd8a86))))) (q (q (q (q (w 0x8164dc8133138e 0x1752287c27d1d0d 0x263406c81d10bea 0x1d6c28787a904ca) (w 0x16442c78459040a 0x2a142a285410f96 0x1c843e283a915b6 0x26e456e888f16ea)) (q (w 0x163c0e884c481b3 0x15a4116898d0b22 0x10443ad896f0f52 0x2b7406c8403082a) (w 0x3664dc87210f82 0x364102c9670eed 0x18f446981c70fa2 0x1f2411d86310c72))) (q (q (w 0x12c012873d0f9a 0x105478f875a81b3 0x18ec06e8234838f 0x248c38681c10d16) (w 0x223206ec777038e 0x5ac06e87a90386 0x12c3e680d90f92 0x7062e4867c81bb)) (q (w 0x70e3e8816b0409 0x36602580d901ba 0x2e0c620812b0ba9 0x18dc3e5886b07b6) (w 0x2dd45088a850c72 0x37639087c10f8a 0x1b0424e8e230ce5 0x18ec435823716f2)))) (q (q (q (w 0x2e7406e868b0d0e 0x1bdc3e182f505e6 0x1c843e087c5162e 0x1c3436e86a30c26) (w 0x1f3470b85eb15ba 0x3c1a06ec7c90e7a 0x223c0e3ca85139a 0x8b411b863904a6)) (q (w 0x1f2a262cf1f0f52 0xdd422a87c31756 0x4cc287c48b090a 0x3743bb84c50eb6) (w 0x1f2439e8e170d46 0x12c06c80250f9a 0x13162b48d7e81bb 0x132426d8db30b09))) (q (q (w 0x8ec31b886b093a 0x37420184150eb6 0x37602587cd0f92 0x12c13e8bbf12dd) (w 0x223c54245c981ba 0x32dc11d87cb0c72 0x385c2f589c70f86 0x2bfa2fac7d1082a)) (q (w 0x2743e580b3196e 0x1f2a371cf03150a 0xdfc65b848908aa 0x129c09189c50f86) (w 0x104439e8add0fa2 0x19f42f286e30806 0x1aa456e85b50b62 0x8dc31c89b9111e)))))) (q (q (q (q (q (w 0x1ea411682970532 0x1f142fa875b0b92 0x1f343e4873d0e42 0x1f4406c856f004a) (w 0x1f44102804b01ba 0x2d3a06ec04b01ba 0x37c3bb420589e6 0x17262b7816b01bf)) (q (w 0x143e3bb86a30a1d 0x4cc20a816b1246 0x1cf43e485c90eb6 0x4f45c445c98f9a) (w 0x71c34088630a1e 0x15a439087c10f8a 0x94c14c8297045a 0x16320e3c1750eee))) (q (q (w 0x328c09e847d1a16 0x1c843e085eb0e1a 0x71c5bf84050822 0x15a4145873d0f92) (w 0x5ac3bb8253045a 0x1f342e487a90532 0x37406c80250096 0x71e0e984ae81b3)) (q (w 0x12c06e80d90385 0x1f346f487d281b3 0x12e02587c901b2 0x335a04dc1cd0135) (w 0x295c3aa40d9800e 0x70e1ba88fe81bb 0x1fc223ecb991429 0x6fc39c450f805a)))) (q (q (q (w 0x6fc3b745c98e6a 0xe545aa83c28bcb 0x17d600b8e148787 0x2332371c6a91735) (w 0xe8c0254a1184a6 0x175252bc587057e 0x79407a4a818276 0x24fc2728a2481eb)) (q (w 0x59c26d82b29547 0x2bae205857495bb 0x12b20cac2110329 0xe5459d4aff860a) (w 0x2e2617184ac969f 0x2e6638086b31425 0x2e625cec1f71605 0x15f25ccc93f09ca))) (q (q (w 0x282c4764bbf8872 0x9165ef824497df 0x2f7e18189cf0d02 0x652620c30f064d) (w 0x4c58c41958976 0x4e02281730046 0x157467a8707114d 0x193477181ac82e7)) (q (w 0x18c442c81bf0c7a 0x1db4405872f0476 0x39240b98c290f46 0x3654397880b0fc6) (w 0x5ce2ae8a5708f2 0x12ee26b886f0475 0x2c6641a88a782d6 0x1934587417382e6))))) (q (q (q (q (w 0x2c3e0b5823b10b2 0x5e20b9c1731076 0x2b5c5738ca19ac2 0x7b437d887b11a6) (w 0x1aac72689990402 0x1e2c3c487870aba 0x5ce0b9871b0efa 0x2fc245ac22d1169)) (q (w 0xa545f685750816 0x1c0426884e30526 0x2164437862b0c9a 0x202c3978e490476) (w 0x20ec5f8c55d0fc6 0x2eca0b9c173161e 0x2fa2587c8851a1e 0x2fa63c4855d0d56))) (q (q (w 0x234c31d8a4f15cd 0x8040f686fb0e0e 0x391c616899902ea 0x1de438d85870d56) (w 0x14043c5855d0efa 0x2c3a527c7870f12 0x2cac20e8c5505de 0x1e2c5f487869947)) (q (w 0x9c1be417382e6 0x1b740f881910a46 0xa5426e437d8c26 0x2eca26ec1fd0526) (w 0x192c0b4888517ce 0x235c5e4823b09fe 0x1f843a684dd0c56 0x95427c872d100e)))) (q (q (q (w 0x28b226ec55d02e6 0xe6456044f99622 0x235e56586c10f5e 0x137412a8bf10e9d) (w 0x95439b44dd82e6 0x2c4600886c0945b 0x18ec342823512fe 0x102c2ba87070e02)) (q (w 0x34542668c2c92ff 0x14042ae8b2512fe 0x133614a829316ca 0xb343258c61161d) (w 0x1336266813b16cb 0x13345d9c41d1655 0x102c4bf8aac899b 0x1bec0d085d692ff))) (q (q (w 0x18740fb8d110ce2 0x68636482010baa 0x804592897f1766 0xa441498295099a) (w 0x682266c5010aba 0x2f9c20581ed0252 0x260416282c7111a 0x1c34329863b110a)) (q (w 0x28b42668ae70e2a 0x1df43c487870a02 0x157426e871b0ef2 0x21541be41a182e6) (w 0x235c592437d8476 0xa4c14a837d02d2 0x295c23c81fd0a02 0x17b45aa80ac86fb))))))) (q (q (q (q (q (q (w 0x4ec5f680270c9a 0xd04661837c899b 0x18dc33585210a46 0xa542668b25159a) (w 0x14040fe828b0526 0xb1447d8c9286fb 0x1d4428081fd06fa 0x203c41d883704aa)) (q (w 0x6843c587310fca 0x8040a2417382e6 0xb1416385050202 0x234c329858f14b2) (w 0x5162ae86fb0e0e 0x1db20d0c2e10935 0x2fb4705437d837e 0x8ec42c864d0e02))) (q (q (w 0x202c39787891c92 0x253c5e444cd8fc6 0x175e0948bdc89bb 0x235e1f38c450079) (w 0xd841b283631179 0x23ee4e18740917b 0x18ec119854513c1 0x25ec17684a10d72)) (q (w 0x1c0435984a092ff 0x25fa516c55d0aea 0x295c47d8a571386 0x13445d78be491f7) (w 0x26e44478293052a 0x8ec31c862b10de 0x2cac205841d02d6 0x2c5c3f487d70e46)))) (q (q (q (w 0x26e432684f88c57 0x2d1c31c88590582 0x16c227cc02d0476 0x29645f68bf908be) (w 0x1bec38388d30ca6 0x18ae31588fa92ff 0x30c17f8a791829 0x12dc50c83230656)) (q (w 0x295a061c38b07ce 0xbfe0b9862b1482 0xc8e52b89c30e6d 0x3642195c2551431) (w 0x2d3c340899108be 0x18ae17689110606 0x13c41c38051109d 0x1e0c1ec89a716ba))) (q (q (w 0x2e646c787730c56 0x295c1d18787061a 0x1df43bc871b0aba 0x10742018d8d0eaa) (w 0x199c3478b2b0816 0x1dec1768c550e1a 0x8bc0ba864680a3 0x8d411d89990c5e)) (q (w 0x1a2c342863b0e02 0xbfc52080508c57 0x20a2028ca5702e6 0x1fdc1f483b71436) (w 0x295c0b980510f16 0xbfe52b81730656 0xbfc46b80511885 0x25ba028ca5702e6))))) (q (q (q (q (w 0x10f44c14173887a 0x1d044bd859485ff 0x3c6a195ca571386 0x38cc3ca484f8872) (w 0x1db4722876a91f7 0x286621e81a89307 0x38b40d681730ebd 0x1e5253cc1fd1796)) (q (w 0x4c45938e5104f6 0x1fd42b781730ebe 0x8ec42c864d14f2 0x295c028832b02d6) (w 0x130c5ea4aad962e 0x1b340b58ac70942 0x241c0f481fb0b6a 0x15bc09880cb164e))) (q (q (w 0x18dc43587230fd2 0x99442c864d14f2 0x15a4148822d04c6 0x18c431e8aad035a) (w 0xcac58b816b0476 0x35fa366ca5700a2 0x4ec2ec85f71e2e 0x1fa4790819d0252)) (q (w 0x8b413182650e46 0x18c431e85690522 0x2e42483c16b0476 0x1d7c4838795050a) (w 0x1fd455681ad0d9a 0x8ec42c864d14f2 0x295c028832b02d6 0x270c3a7432b962e)))) (q (q (q (w 0x18dc4358d590d9b 0xc2483c1650476 0x4d476d85c717e6 0x23745cf8bf9002a) (w 0x21ac2dd81fd1486 0x216432686370cd6 0x1e8a018c16b0476 0x18dc43580310c22)) (q (w 0x393a018c16b0476 0x1dac3b181fd0992 0x241c01887570eda 0x3b04366403182e6) (w 0xc4401881ad02d6 0xc60288a570656 0xc446b8c450185 0x295c19583e70746))) (q (q (w 0x30e0fe8adc8063 0x38b426487630ead 0x30c0fe816b1c9e 0x1daa061ca5702e6) (w 0x7f4061816b1c5a 0x1e8a061ca5702e6 0x13243b18135964e 0x4c431b886b166e)) (q (w 0x30c724876d0476 0xcac05488d702e6 0x30e52b80510062 0x12841cb839910bd) (w 0x3bc2618d7f17e6 0x3b044c6872f1016 0x5ac31e8aed10d6 0x8b444686310c6e)))))) (q (q (q (q (q (w 0x30c0d685690522 0xcac01880a911ae 0x10ac5ae403194ae 0x30e13d884f0b02) (w 0x13da191c0310645 0x171e2bf832b9c52 0x184657388cf19dd 0x8ec0d680c30c11)) (q (w 0x7dc71646cd911a 0x30c3aa87730c12 0x28643aa484f82e6 0x6b45a289df0246) (w 0x2a42b783a3109e 0x217e36688590c9a 0x316c2c182850ea9 0x128404884c90c12))) (q (q (w 0xf6462283d10936 0x273c1d787830806 0x1e2446b877b05da 0x18dc447886b10be) (w 0xc8c05486cd0c72 0xc60188a5700a2 0x5e2028c3e712e5 0x6465043238c1a)) (q (w 0x21ec4698ad70b1e 0x1bec10081ed06be 0x15744cc8e4d1846 0x5f4306c50109ae) (w 0xbb44b987f290bf 0x10844cb8545075a 0x233c6a88144919f 0x11e43a6872d07d2)))) (q (q (q (w 0x1c04342803114ae 0x266437d88d316e2 0xc442f855d09ae 0x8040f68f10828b) (w 0x194c31d82c5058e 0xbcc20f83ac919f 0x8040f6812711de 0x216432682c5058e)) (q (w 0x15042b28567046a 0x1a2c38a8ae70a86 0x6fc3b783ad919e 0x20dc72587a5119a) (w 0x51439887e5101e 0xc20a2c03104a6 0x175c66a485f90be 0x8d40ba86c10f5e))) (q (q (w 0x241e39687e10476 0x241a4cbc293052a 0x296416385050202 0x18ec5b889970b1e) (w 0x1bec38388d30ca6 0x217c26b855d1332 0x4a4540485f828a 0x25040b685e4920f)) (q (w 0x1443fb8c570ffa 0x295c72587a508f2 0x51442f88370062 0x17962b48ad0828b) (w 0x6b42f288b5106d 0x2e1c73f4145828a 0x216443587011426 0x18ac4c786b10c6e))))) (q (q (q (q (w 0x1443fa82ed130a 0x202c397803114ae 0x5160a2883b0fc6 0x9122f2c9670061) (w 0x17940a242458606 0x17960b88aaa828b 0xe545ef462b927e 0x217e1168ac28d63)) (q (w 0x282c3a781990e91 0x1d9a45ac2531386 0x22d4018493f82e6 0x94c5f748b594ae) (w 0x295c45a80a90062 0x23341d6875e916b 0x1c8c3f48a5702e6 0x15a442f43ad8fae))) (q (q (w 0x1fd41ca83ad035a 0x94c0288a0b0fde 0x51445a8a570062 0x2334467876a875b) (w 0x18ec44681ad02e6 0x20d441289cf0d16 0x282c403872d0fc2 0x22d652b803104a6)) (q (w 0xeb445a80510fe5 0x5160a2803114ae 0x5121d6c4ef0ec5 0x20a2018c03112ce) (w 0x150423e4145935e 0x22d66918ae688fb 0x233609d82010595 0x1224a0c1310161)))) (q (q (q (w 0x3241354985801e 0x265e21c8e84931f 0x280a185c30b1889 0xe475549df8a9a) (w 0x28662a68b4e9407 0x14ca52bc2851771 0x152c76a453386ae 0x29e61488eba94b3)) (q (w 0x31f22f8ce7b0be1 0x19406c4a818a9a 0x2ab61eb8e9e81b3 0x207a561c01b17ed) (w 0x3f46bf47b18f62 0x2b5e2038b3295a3 0x4a599cb9b1db1 0x3f42f0401385e2))) (q (q (w 0x2d3e21e8b6e8bc3 0x2ca2533cb9b14cd 0x14f450e4b2981fa 0x36600a80d8943b) (w 0x2b725b7c0fd1df5 0xe5450e4add83e6 0x9f413d8756943b 0xbcc26c849a9723)) (q (w 0x129e09184a69733 0xc25cfc4031509 0x5ac26e4bb381fa 0x40c04285f489bb) (w 0x20a40518750810b 0x2f56271849a9773 0x2f7600d80190965 0x29a306c5490c19)))))))) (q (q (q (q (q (q (w 0x10c39a4bdf8226 0x1c246ed4be58e9a 0x15740be897b1852 0x1d243a587ad0e6a) (w 0xc43a383e107ae 0x39ec5f24be781fa 0x1d0c39f87170e76 0x33ec39c4be581fa)) (q (w 0x194c5e58ba50e9e 0x29e458987350e2a 0x1d045f3875117ca 0xf5c1f1874b0e92) (w 0x3f4018874707c2 0x15d46e2873494f3 0x1cfc38b8403086e 0x352a5d2c55d0e86))) (q (q (w 0x2e945f2c17d12f6 0x2e9607e80310e8e 0x11045f3c42f0671 0x5f44bd8d4b0883) (w 0x1d1c3a587ad0e6a 0x29e45d280fd0062 0x1d1c21a8be48f5b 0x1d1a5d2c0fd0062)) (q (w 0x2f9607e803117ca 0x2fa609c81fd11b9 0xc340218b050e91 0x2fa43a7871f0e82) (w 0x110c39a813900f2 0x161c3a68be5085a 0x1d1c3a1873f0e2e 0x2e943a580fd0062)))) (q (q (q (w 0x1eb43a8817d12f6 0x31c439b404394f2 0xc43a383d70086 0x10c39b8e7301fa) (w 0xfa407e80248087 0xafc4e180248f5b 0x360a53cc0fd0b0e 0x29e40214b0582d6)) (q (w 0x15d46e2876c8087 0x182a53cc403086e 0x277c6c7839d170e 0x21ec46988a50d66) (w 0x8b407e86fb0e02 0x18c40918bcc974b 0xeec1a98b5c979b 0x157453c43bb90c2))) (q (q (w 0x29e639787e31016 0xbfa568c56915a1 0x8b40d642ff89de 0x2fa65558a8e97cb) (w 0x2fbe2c38bb31d21 0x34725f8c4e51805 0x10925fbc2eb09c6 0x29cc31a84d107e2)) (q (w 0x116c1e043f18a8a 0x8bc37d8dc70d1a 0x28b407e8635151e 0x3a9c34b445b82d6) (w 0x116c21283ef0782 0x34bc26880fd0606 0x2fdc0168a0707e2 0x241c675445b82d6))))) (q (q (q (q (w 0x234c3298d8f17da 0x1bec38385a90b56 0x28b4547822f05e2 0x300e0b5855d0c6a) (w 0x3f411d86c11581 0x27ac76e8ec4985b 0xe4423488fc9887 0x175c24b8491038a)) (q (w 0xafc0258c430246 0x1fec39380fd0b0e 0x18dc4358b8688d3 0xfbc234823b185a) (w 0x116c48683d9084a 0x157423c8a0707e2 0x5ac6c1881d005a 0x2fdc2c382bf0096))) (q (q (w 0x300c2018d2f09a2 0x1c9c3fd87db0fda 0x2f4a234c0fd0062 0x206a5e9c38709e2) (w 0x3f4018804308d2 0x310e27183f088d3 0x1834622c9671039 0x206c07e80310f02)) (q (w 0x3f4018881f08d2 0xfbc1cd83c088d3 0x2be0578a8e87df 0xd943ff81111005) (w 0x31f622a8d0698b7 0x2a0600b80191501 0x1d520c0c1811dd5 0x31e418e4c938262)))) (q (q (q (w 0x101c3484c798912 0x25c692469194b6 0xddc3488d1511de 0x141c2848c7906e2) (w 0x152c2ae83030222 0x1a460168455027e 0x281a650c1ef13d5 0x33ae0168cd582d6)) (q (w 0x1d9c67bc4371a95 0x1d8422d876a9a0f 0x341c67b87190eba 0x11e40b583a319d6) (w 0x3a5a683c04307c2 0x341c2344d1d8262 0x1c1c6708d149a0f 0x34867168cf503f6))) (q (q (w 0x3484691ccf70ebd 0x1f5c3f4816b0086 0x34bc26884e30e46 0x349468e8d229a4b) (w 0x10c23483e11a0e 0x116c4164d0782d6 0x1cac3ef88031046 0x1f74394888888b7)) (q (w 0xa4c14a816b0ffe 0x115454086909a73 0x8ec268886e8d23 0x1a4439688ef1a77) (w 0x7ec149829517ee 0x5ac016813f13d6 0xb840c087e08d23 0x316c403418185c6)))))) (q (q (q (q (q (w 0x238420381810d22 0x27ac0fd8d3908aa 0x157407e845b027e 0x34520c0c02d02d6) (w 0x3b82348c16b1a76 0x6025d0cba11612 0x116a0c0c0430746 0x225a22dc0430746)) (q (w 0x60422d894f929e 0x22220c0c16b0086 0x192c5f68bf91dae 0x1f5c39187f119d2) (w 0x5ac68381810fd2 0x32920c0c04308d2 0x116e2f686c10c9a 0x3212444c0fd18f9))) (q (q (w 0x31f63c18c5b84a6 0x8ec6168c4310dd 0xa44298b251c5a 0xa4c14a855d0046) (w 0x1e8a011caa30c1a 0x259c06e437d86fa 0x8c5038c4386fa 0x11e41d1860d1546)) (q (w 0x329662d871a8047 0x138c2858a990b19 0x234c38089990c5e 0x8ec36b863110b2) (w 0xa542ae80fd00b2 0x259c3c3450b8526 0x1afc25646d7906a 0x8c35fc36506c6)))) (q (q (q (w 0x360c65286d70606 0x1de2011c0fd18fa 0x8c0d64a9998b6 0x8e0218a990522) (w 0x310c0d6822d1511 0x360c55180231a3a 0x3402011c3e10086 0x1eba1bcc20106f2)) (q (w 0x2dc40d083790e5a 0x1c04469863b0d66 0x18344cc86fb0e0e 0xa542ae80fd09ae) (w 0x38943c44a898526 0x2c943608a3a9887 0xf02683c2931686 0x1514346887b0b16))) (q (q (w 0x3f405b8a3d0bd2 0x1df40148d068b17 0x6fc34f81310b16 0xc0c62189670ee6) (w 0x2a2465286d71532 0x10c1458291035a 0xc722f4c17502e2 0x117c3d7801b002a)) (q (w 0xb140d085050a36 0x1acc782858f0b22 0x234c329863b0cd2 0x266437d87070e02) (w 0x157407e84d706f2 0x338411786468037 0x221411a89990c5e 0xb1c325837990aa))))) (q (q (w 0x1dca28dc1750262 0x191e1be8967151a 0x10942ed868f07dd 0x15d431784e31866) (w 0x6b41168ba51332 0x3f41d1851b0c8e 0x32940b884790aba 0x6c36b83031532)) (w 0xc0c35f804302ea 0x5d42f4801b0dae 0x8e63e80fd0046 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1823994134176776196),(9,328787513756033029),(13,314474553079705560948564017156),(17,557137703068655507642773938216),(18,1144037463540572278),(23,9740061028098951421956),(24,69826907906113),(25,178283314408939000453610389508),(27,905319193217540233),(29,110512731136153),(30,8892344063958369763480),(31,534850550051423522048869318800),(32,90673421170501635002310673),(33,8523358232),(37,9371954912322101698678),(40,15101141161),(41,846773498580009104),(44,14942214005766452543494),(47,16980353181),(48,11678236816),(53,1585320401456734217),(56,1585320401456996369),(60,571992890763673632),(61,12987070831177568526368),(63,97318457319579),(66,3173191286739557343248),(68,15237379927543069720595),(77,13208400238161615527983),(78,1252047977422446610),(87,38388006873131663266856968),(93,6789194545579070529687),(97,9335065914029139886120),(98,9408979012007084335256),(108,23576857594766550171230217),(110,842265492248133660),(111,58035339130919086560116776),(113,119859385426076),(117,1603421121427783725),(119,7248166953),(122,517249968732870609721648218416342255255558),(123,17114292374),(125,96725650673923516201844767),(126,119),(135,126940679326662691903455254),(136,4685968447312595968073),(139,117658147291287),(140,1139543211641249949),(146,10478164997470417035289),(154,8855211836093506068512),(155,229253879316553),(160,982953710078980578819369385988),(162,1135008271435792470),(164,123706736386205),(168,8117409660680814141588),(177,405371247342608407),(182,9298208420038216753177),(185,139103321940125),(188,161631296618535),(189,3763487097099068358672),(192,76170222742974938546184233),(197,128104446951526),(199,10920936388789107236872),(202,1085478023464296606),(203,571992890763714592),(204,4685981958110806974537),(205,1085468676877262984),(208,23891640387),(210,742854090684827965437199548428),(212,66498742336053757865033852),(214,1523770),(223,12550774941),(224,2760969),(225,4169401056556356968473),(227,13208400242012120932399),(236,124825649438156246720266278),(239,16108085439),(248,10920801280799883427865),(258,9335119974268373672000),(259,14295834793),(260,97318390276254),(262,132503030833310),(264,132503030800542),(273,797230050293841964),(280,265734920150917128),(290,124828379808510974121099337),(291,104465953972377),(311,106390158108042179981795401),(336,106115691405456),(344,102815948415129),(345,4685981960860659482660),(347,140200551866512),(348,12987079838376621940768),(360,37783101313557162728202281),(370,22818750531),(372,14610330273065281896514),(379,11953868503918762827780),(381,118761551626388),(383,1139543211976794269),(386,179226167279687),(387,572025878663061589),(388,12027849149292907061319),(389,16175079623),(390,1638599),(391,1753287),(393,38387305919409498479984711),(400,106114550341785),(401,218256145448999),(405,1139542663026409644),(406,128457260709651752582455337),(408,15053020595190753755202),(409,186922681647177),(411,4612235516962065260626),(412,1786060),(415,1585320401457225760),(417,186922681647181),(424,2292174757820739162940200003551238),(425,16980222149),(428,1613860),(430,1144030867007799422),(435,1135023667752697897),(436,139103053717532),(437,1135028610454421532),(438,12953395258),(444,1032480380770817249226319249412),(446,1080966722422669340),(447,12396716465226405969936),(448,12396716473473078755344),(449,8302025743848334500000),(457,1008921229187940496),(464,14647120165776485146642),(470,139104395681965),(475,1135039611745788028),(477,76472860098353093374279720),(479,12544866943991743684690),(481,12618428695224028684373),(490,968391031631978653),(504,21104029971995873988666689274253705244),(507,1135023662652006441),(512,1139532766213791901),(524,4169401056556357263389),(531,7059120378777737967917731594600475),(544,14832803997),(548,1135030266232471708),(549,13577312604388260913200),(557,46691709411103429600739464264078639108),(558,8032096675049588280127517135863814),(560,1148550412170936464),(564,1135023667752722497),(569,1008928926708973726),(570,1144037465621479582),(571,1144036915530088606),(574,56494705144215067146147937672564850716),(594,195720318058537),(595,66498742336044959355183137),(596,34156213048133198765490208),(597,9335016377732511760442),(600,7896062250843532099735),(602,9334899224761726435369),(605,8389533732),(610,572022029365501988),(611,15495814521550950719530),(614,39880247627879752732795955864913821721),(615,1612398075925348455),(622,62126769553449),(624,14093884494344469569567),(636,2693517403374741651481),(645,1416267479901416000912787813055067747118088198),(646,13503584177088541573166),(647,8265042117726663024649),(649,16108085422),(653,21104029927424591744049867856057409542),(661,1148550411768570033),(662,3579091732649453535257),(664,1085498367919587473),(665,9335119975916029411356),(671,9335119975916365914224),(675,1544801750316892210),(685,132505648169129),(708,9371954918369281933499),(709,314467903028390421961768116232),(713,1720444884026638398),(714,5704851492),(721,208922041376893),(722,1751936540138848260),(723,27404360062709763976092039114932252269254893764612),(724,1769950938648330244),(725,1787965337157812228),(726,386576056485764176822923867165358530019332),(727,14794766178158820032578),(728,14610172612439680614406),(729,1384471),(730,15089787958356128956422),(731,27985281060),(732,292183169190877664491053121606),(733,3481897),(734,3514653),(735,14351918195407746891782),(736,3547417),(737,193140408490553001469529890820),(739,139104328581292),(740,842256696155013144),(742,3219725),(744,3350797),(745,15827675737901775372307),(746,14462598659850004201478),(747,119686534126683053747281926),(748,14794640053176776130566),(749,1878068122742308914),(750,487303957775041805233237442038999193616390),(751,103669742927473342948098089),(752,4612235508165166907442),(753,1878070871991263261),(754,3121197),(758,3449113),(759,2695449),(760,139100771557460),(761,208915598884977),(762,25994783020972103023345680),(765,3416349),(766,2334756),(767,16174882969),(768,3547421),(769,3481929),(770,132505446981816),(772,11544100901),(773,19948973304261589440970756),(774,4686036006804967137320),(775,3350823),(776,38387896287281850008281150),(778,3449129),(779,169882935468073),(780,34155733486834876093431840),(781,3547433),(782,3219755),(784,3416365),(786,3481901),(787,3547437),(788,3481959),(789,8523849773),(791,25502392427),(793,140203907539088),(794,572025878327214116),(797,3547445),(798,3383611),(800,4259943249667425820696730748161613571557761030),(802,3350847),(803,6899586710917578268700),(809,3547457),(810,3187015),(812,3219781),(813,3252549),(814,3187055),(816,3252551),(821,3481969),(822,3514697),(823,140200686092472),(824,14499618272979467206722),(825,14610298737421724516418),(826,115457101795695841719967806),(827,1711436585864273949),(829,3285329),(831,3514711),(833,46734143676424),(834,3449173),(836,187475122028636),(838,3383639),(840,172884213408880884696713115703089138106374),(842,3219821),(845,484583194484865645248995371119973111201796),(846,16175005865),(847,92369446019100),(852,3514721),(853,1080956277935153192),(856,6788933300511832711241),(857,3449189),(858,3121509),(861,1860051524672872518),(864,1787965339372404740),(867,17114292378),(868,20771479616322655426023469252228661254),(869,50776581704429685593735172),(870,1387247788551897128),(871,10478313637151122890778),(873,1581114),(874,1333091881000968200),(875,7517028392),(876,16174883009),(880,176473763946504),(881,235851754364960),(884,4501469472581210374194),(885,13577312598339336282157),(886,1261090910939324424),(887,13577312604387119833129),(888,13209017239559117463622),(889,195720317870121),(890,9372085521654668328988),(891,5704810537),(892,1441187619047579689),(894,15238159087667168141382),(895,14093884494345342271579),(900,4685909891719199416356),(901,279803768023152512159233417241),(903,32946327961800135745257476),(911,16174981321),(914,990873288727773268),(930,4169459615996702228553),(945,139104060137645),(959,15237839337042702377063),(972,140199075192976),(981,170161456479557420855497953912440024670214),(982,139652540924057),(983,762594640688454134413035356164),(984,65894279435229450054828076),(995,563017031214604361),(1004,13490462873),(1013,6368978700120214206471962609549335),(1022,1135026411431264342),(1024,1080980466318254121),(1026,1135025867782586480),(1028,139102985273385),(1030,139100973129885),(1032,1080980472224153641),(1034,68727664902203),(1056,572019279445581869),(1057,12986944727088997072925),(1058,12987016787980898795549),(1059,68727664902180),(1060,1531274456545771593),(1061,2150175607069896720337866078683142),(1062,140203907334319),(1063,626465668855594692421574000665),(1064,102815948316816),(1065,2271823009066154195719340926566406),(1066,3416373),(1067,208915598770235),(1068,3449141),(1069,139104060448981),(1070,262470492037476332790507159556),(1071,67078128812091),(1072,1139531116745236628),(1073,3416405),(1074,1148522921024913564),(1075,101166412267569),(1076,20670013476),(1077,3481957),(1078,2924853),(1079,20737523748),(1080,1148527868960636979),(1081,193138595101778536932424335364),(1082,3136315815190006538245),(1083,2629929),(1084,16174743721),(1085,3383655),(1086,828759099802067089),(1087,8892344075504718184593),(1088,14295695513),(1089,1745049),(1090,3416445),(1091,4612172457769041264672),(1092,38388006895679900658155545),(1093,15101305045),(1094,2523195),(1095,3514709),(1096,3121461),(1097,17114579007),(1098,563017030879117371),(1099,1441205211435089945),(1100,977391080570536008),(1101,20670013481),(1102,123708011561121),(1103,20669939757),(1104,169328146489385),(1105,869297544097931408),(1106,1860053724232826930),(1107,8389533737),(1108,50583239540741),(1109,4612235522459287830578),(1110,17114579137),(1111,37782068178780597851987990),(1112,3578997135614855585817),(1113,169876224393224),(1114,38387896287284599861051454),(1115,1724948480633823264),(1116,16980082797),(1117,8782476496976976120451132689727494),(1118,572024228724490319),(1119,55615273684231053514563669),(1120,11806425149668885504025),(1121,12987079838376689066016),(1122,4612235516962065260580),(1123,1715941284600668198),(1124,12752191511),(1125,563003285574426653),(1126,11806425149670294757393),(1127,1072090229053532780149212422150),(1128,1507351),(1129,3383679),(1130,12986944728738130567197),(1131,1085491218744672408),(1132,314473646569925404647941193808),(1133,1715933587817988144),(1134,35737349423136),(1135,1535780805556273184),(1136,4612235510914550038560),(1137,118760611971241),(1138,1445708813008863264),(1139,10330613570577740668953),(1140,139102516641949),(1141,1013428677709635732),(1142,14362804376),(1143,2150158270771006118235229424582662),(1144,162147180449284104),(1145,14295695512),(1146,35667481138247558564020294),(1147,14430150840),(1148,122610177507483),(1149,9335119974268909715500),(1150,954858789118541908),(1151,3579051200253343801369),(1152,127556839211161),(1153,21542428708),(1154,127557778612377),(1155,118477608307068424572575750),(1156,1769665),(1157,2531629),(1158,963886881912307753),(1159,14020088513050138288157),(1160,186922815889476),(1161,10478313637148908298252),(1162,139104395690157),(1163,118210990375081),(1164,110513268007065),(1165,3416421),(1166,3023205),(1167,4169401049958951788585),(1168,106115489931421),(1169,27985150037),(1170,106114617516182),(1171,23891640365),(1172,2924885),(1173,140202833797310),(1174,4563812388),(1175,17114710209),(1176,169337677103168),(1177,127557644656824),(1178,12986944727638283100185),(1179,1873550777608962080),(1180,140200686059670),(1181,1878069770264944708),(1182,208915598639163),(1183,9335065928873485713436),(1184,1261043631738003478),(1185,127557644656809),(1186,16980279493),(1187,557139516568430222437820596368),(1188,9335137996364538290345),(1189,1333101226849804296),(1190,16979435613),(1191,436884902143885337),(1192,139102986444973),(1193,139104060186797),(1194,139104395731117),(1195,22884532260),(1196,140200283406486),(1197,391859901724770349),(1198,106115422945430),(1199,140200686117008),(1200,210565000568940),(1201,139102986444957),(1202,139102516682909),(1203,1974441),(1204,139103321948317),(1205,16175005897),(1206,13490266265),(1207,139102986395805),(1208,14093884496543493054526),(1209,14497161385),(1210,120409141239965),(1211,23958347812),(1212,90678771514416794456850444),(1213,92369177583640),(1214,13577375657532561612880),(1215,4416066160740280918708532627948238704124043270),(1216,27985420380),(1217,72541305133021638626189340),(1218,9887797135016103903245),(1219,23958274084),(1220,563003285440110633),(1221,1720444882952634419),(1222,11585127269531094761514),(1223,104466222637083),(1224,1477220814650114065),(1225,12618104422856248696854),(1226,120960776314921),(1227,1139534415615197212),(1228,208915733127276),(1229,13577312604388260847633),(1230,25994340227052891329839108),(1231,115457101755155197662519358),(1232,1139541012483276844),(1233,132504104607902),(1234,8302025743848535761049),(1235,1013430327178879174),(1236,311984466277949301900057903110),(1237,106115490078874),(1238,37783433354953237272592409),(1239,14429913241),(1240,169328750469161),(1241,20738580516),(1242,2629913),(1243,132505378914344),(1244,3514649),(1245,8892393607402762928297),(1246,1148541614467752134),(1247,118210252054681),(1248,15101001881),(1249,1843353),(1250,1261048030589878297),(1251,10330613570576129957913),(1252,14429986969),(1253,1556633),(1254,186923151433801),(1255,186922815889481),(1256,8892186430273152688285),(1257,1531277205324767261),(1258,1261061226339966998),(1259,18858614876),(1260,12752068631),(1261,1603340846676647972),(1262,14430027929),(1263,1612345297286537254),(1264,46734747705385),(1265,12987016787981905764384),(1266,13134590733973237112868),(1267,1337604827618082848),(1268,19647332181198188591710216),(1269,2398292924906760044552),(1270,1646745),(1271,1261042532427751449),(1272,14295572633),(1273,14295769241),(1274,13208400242012121129033),(1275,19793356988424),(1276,228702781161504),(1277,563017030879117380),(1278,1144052858179518583),(1279,1582186420220897410657437207363590),(1280,106114751766686),(1281,8892303531561723437201),(1282,4612194984565083340848),(1283,292753768934744072),(1284,9371995421074818834541),(1285,15101255864),(1286,34155733495842075348115481),(1287,4612235516961729716306),(1288,1384511),(1289,195720318197833),(1290,186925231865941),(1291,127558449963192),(1292,12618036868861838139465),(1293,47834460659753),(1294,487303126865523005687146563822530865446916),(1295,869298094524965021),(1296,59379332825161),(1297,59379467067465),(1298,25569361956),(1299,563009333223645220),(1300,101166882299913),(1301,7748727257969558015385141793972246),(1302,572025878327361572),(1303,140202162528440),(1304,1477295581642145800),(1305,12101501001654193168401),(1306,1139532766214004890),(1307,1657386792527208457),(1308,9335047913369357680668),(1309,27489938382870),(1310,27489938382856),(1311,122060220833992),(1312,16175079625),(1313,162730942472200),(1314,139650392899624),(1315,1711436584387567645),(1316,67626139820082),(1317,50583239802930),(1318,2941225),(1319,9298239969427683024936),(1320,1013431976379015353),(1321,9334921800491069710505),(1322,139104395952333),(1323,139101979648157),(1324,12618144956902162473030),(1325,12618104424505784590406),(1326,7140101492197314670285135609593881),(1327,17114579131),(1328,517249969381994379188554927935670475440134),(1329,17114341560),(1330,140200685936793),(1331,3925075450783760361635158911722570020099850246),(1332,1148524020201029792),(1333,120960776314949),(1334,17114325136),(1335,106114751733918),(1336,139103053643933),(1337,7248166948),(1338,68726725247012),(1339,12953575568),(1340,4868335444695089741580586755563561),(1341,12618577332155284381778),(1342,995415928669397190),(1343,9298154425228448768153),(1344,463922444504735751),(1345,208915598639149),(1346,186923151450197),(1347,1391648023146528800),(1348,314474553079642506155599921156),(1349,292760367078285337),(1351,208915733127260),(1352,12953551035),(1353,1657456062095818800),(1354,1080987070099333232),(1355,187483712880708),(1356,123709352861736),(1357,17114300603),(1358,140200283316381),(1359,106115624067225),(1360,1711436585461579853),(1361,69827377340452),(1362,103365905588333),(1363,16979959965),(1364,563017029805318226),(1365,3121188),(1366,76776124606954777953632425),(1367,140202565394622),(1368,106115624018070),(1369,968380035106193552),(1370,106114550341789),(1371,869297544769118365),(1372,124829560836994051875938407),(1373,986392784616775837),(1374,104466155413661),(1375,12550865071),(1376,1391679362986295346),(1377,2576128491667399616553449010085904),(1378,140202833830078),(1379,7248240681),(1380,7121289991998519247008),(1381,14647012054643261980678),(1382,1788098381286285318),(1383,869298094726316192),(1384,69824491773988),(1385,1148541614803312800),(1386,563000536660852772),(1387,4612217496515839189062),(1388,77077323026176457953362080),(1389,186923151433747),(1390,572019281995604009),(1391,2576128492272046993798200480104454),(1392,3394583760616230035526),(1393,1139543211641413805),(1394,195718774595620),(1395,14093884496544566927422),(1396,103362616369215),(1397,1711436586065551445),(1398,1860053724232704050),(1399,4685981958109330366512),(1400,1914161240856166448),(1401,169891526836260),(1402,23892369444),(1403,14093884491596093177915),(1404,1788098381286318086),(1405,963864884028973093),(1406,8389533755),(1407,108210888664130605846020168),(1408,1531277205324840989),(1409,1657386792661680173),(1410,69827377897513),(1411,62129789337645),(1412,2810137),(1413,292183169190855145392263340054),(1414,1008892082800304153),(1415,8458074323887858613783090182537220),(1416,14647025579186979119110),(1417,14093884482798926438459),(1418,1724943535851757638),(1419,5704851497),(1420,131949784776745),(1421,14295834817),(1422,486432745120645188),(1423,328801260268716040),(1424,170159961016922620890219972395906587910150),(1425,25703252004),(1426,119688341966159519812812806),(1427,35737148137504),(1428,8052388990591368961320375329800196),(1429,8389361749),(1430,2398355980248607285257),(1431,35738087718944),(1432,102768582504918038352101389),(1433,973127260261581627911116963872),(1434,1391638675888308232),(1435,23891640361),(1436,18790686727),(1437,103367511472574634396368969),(1438,40134926139417),(1439,9335119958324179501084),(1440,1531277205459083293),(1441,215425143324316050159313223684),(1442,69823350923296),(1443,328785315202596889),(1444,1139516820946264224),(1445,1441205211434917905),(1446,977386678698819648),(1447,626470204172349419762400739485),(1448,1900737),(1449,127554892070956),(1450,1556503),(1451,233653804572713),(1452,7583670313),(1453,12544794894093616062493),(1454,119860459012136),(1455,106115489964192),(1456,233651925753892),(1457,169880251342884),(1458,170159960530107651596938411005061374353414),(1459,292766414593564697),(1460,9372085521660507684990),(1461,10330460425648139870216),(1462,34156213174251582061617188),(1463,68724980146212),(1464,1720444884832141391),(1465,1657394489444884528),(1466,186923487027285),(1467,186931808477266),(1468,195720653922340),(1469,14093884496544566927454),(1470,4169401045560301264921),(1471,3416114),(1472,414377900465791012),(1473,973128469445624129426561712164),(1474,15237560108915519537171),(1475,23891353605),(1476,1612353545167495235),(1477,14093884491596093202491),(1478,14093884494345543311407),(1479,14093884496544901898271),(1480,1139514622123278364),(1481,1441187618846269481),(1482,1441187618846138393),(1483,139104060399829),(1484,195720653742157),(1485,193520556695584),(1486,1657386792661819437),(1487,186931808493653),(1488,4353854987591330504711),(1489,229256563793949),(1491,3137595),(1492,1441205211435089949),(1493,14430052521),(1494,12987016787981905403921),(1495,1261043632543309841),(1496,2523177),(1497,8523522113),(1498,864785694038827049),(1499,17114710079),(1500,1134990127547465752),(1501,131956026736752),(1502,1139541012483776624),(1503,139104060448973),(1504,1387201054407876632),(1505,1148536115231572112),(1506,119860996178004),(1507,16980353237),(1508,1441214007528112169),(1509,11806488226453558616105),(1510,6267821707044934226392083193118753),(1511,138553096503420),(1512,56494482003042269768621744773675401220),(1513,72846082657519208192385181),(1514,195721458982980),(1515,1342133714939117611),(1516,123322977940651786960912443),(1517,1333091880732401669),(1518,196820501061639),(1519,117658549944471),(1520,13208400243661657137222),(1521,6346436628220253446184),(1522,1523763),(1523,121510330728605),(1524,69827377725476),(1525,1441187618107891729),(1526,1441187617638129681),(1527,963886877013631041),(1528,37783433305396047843237913),(1529,195718774333445),(1530,2535581000597888955095214551408646),(1531,68724644716585),(1532,1441221704109383721),(1533,1441205211434975257),(1534,11806353092075116109849),(1535,195721459277892),(1536,1333126515751460900),(1537,172884213672586872470005990591146240450566),(1538,4612235516962065260612),(1539,1148549861207662785),(1540,140200685969565),(1541,1531292599292977237),(1542,27808430166968156451012616),(1543,101161915646038),(1544,8265010643660253265948),(1545,10330505479787026554905),(1546,1085491220020011168),(1547,15571099863),(1548,195721458720809),(1549,169882935853115),(1550,8389361723),(1551,563017030140862537),(1552,563017031214317609),(1553,4612235519711716933712),(1554,14093884496544365551703),(1555,68727664943140),(1556,68727664386089),(1557,4686035998006323953693),(1558,119990388971637386464247812),(1559,7121271971551957483677),(1560,31240913386208943694517320504715989772413727457284),(1561,32039744327098153717252100),(1562,195720250761257),(1563,230905965682780),(1564,9408852907919050186912),(1565,8892344074404938490016),(1566,1616842849465811012),(1567,990910679573168328),(1568,8560253134884189012104),(1570,116559574859860),(1571,50583374045234),(1572,2924580),(1573,11806425167262682292249),(1574,3166831055063889969479783024677033544689696772),(1575,20669939717),(1576,435574390970560120042166296027261120413702),(1577,4169292959168036315161),(1578,27985092676),(1579,508963388580864073),(1580,140202833797318),(1581,15101239465),(1582,15101255849),(1583,1531270608053379077),(1584,292760366205837317),(1585,187473980850212),(1586,122060220833990),(1587,2629691),(1588,35738289135648),(1589,436884901338488840),(1590,792346913925993517147199242249),(1591,1441205211435089951),(1592,14362681496),(1593,1080992017969324200),(1594,1139531666501050568),(1595,89464679944441726964629529),(1596,29319919473868721944264712),(1597,139103322153148),(1599,1261061223924047894),(1600,35666780058375667755196438),(1601,2629673),(1602,15101239480),(1603,210560839303216),(1604,15101239489),(1605,195730049048617),(1606,15571099861),(1607,279803768797938281253171437600),(1608,486439342995816516),(1609,6198808606045091667993),(1610,2810197),(1611,12581210934708829569094),(1612,4353854990343801053254),(1613,13577312605487772540976),(1614,23891312681),(1615,119860458913820),(1616,2398279414107877933064),(1617,1032479775865217115940117299206),(1618,123709352640519),(1619,59376648134692),(1620,131957033074761),(1621,11806353092076257017881),(1622,16980082781),(1623,1441214009675620369),(1624,1900713),(1625,20669898793),(1626,1646761),(1627,16174997705),(1628,186923151433805),(1629,77077802087504844316606496),(1630,35667481138244808241365040),(1631,980563363679120083354257047618),(1632,1607849945540124742),(1633,2576170576490284032236265043787782),(1634,3547177),(1635,4259615215139179625607818890244983145778774022),(1636,311984466277949300250790461446),(1637,77077913380520966692995232),(1638,14647043595235762790406),(1639,11806488226453558517792),(1640,35667370426242523738980420),(1641,12618104422856248696902),(1642,292756517713813512),(1643,1582216129874555527191914881269764),(1644,1777863),(1645,436884902144000025),(1646,12987016787982039982112),(1647,1139534415280120008),(1648,208915598630941),(1649,23892369516),(1650,208915733127281),(1651,240189082819596848264240037894),(1652,3416100),(1653,328798509677649945),(1654,11806425167262682259481),(1655,13208440776058034905161),(1656,2523155),(1657,1612358493171146822),(1658,1072094460293901431349914607622),(1659,1013428677709635620),(1660,195721459277865),(1661,139104395567261),(1662,208915598680155),(1663,4612172460518827106333),(1664,563017031214563376),(1665,111225861386506744732852297),(1666,29058547748),(1668,563017030140878933),(1669,2576145827663652890332513010057222),(1670,171521090038356221333438534353362356461574),(1671,208915598811243),(1672,517249969199395741771411336494911381028870),(1673,117111478747305),(1674,21103644591356310488466182758950109190),(1675,1769950940862922756),(1676,76167012568136852900749341),(1677,162730942472230),(1678,292768063055699993),(1679,1148537216421077176),(1680,11602063187181635166251463390390848235687695818758),(1681,68010047306139410228346908),(1682,37388918909348055398819859004853313577),(1683,20771337609745775615846075549136060422),(1684,103367511472574634396295190),(1685,123708548587689),(1686,1724931987959431193),(1687,69827377856553),(1688,869299194036617249),(1689,15637995689),(1690,140202833797289),(1691,208915598762029),(1692,4340750129733946875967303825301520),(1694,127557778972856),(1695,229256563367977),(1696,21542699093),(1697,218273728184326),(1698,1612353544697290799),(1699,99136086636484344456749124),(1700,980554900165229981190756499462),(1701,120960776314916),(1702,1139534415280119844),(1703,14497095833),(1705,25390246441303524050518020),(1706,12987079838376621899805),(1707,208927879831597),(1708,23891681325),(1709,572019281995628589),(1710,35738289020969),(1711,6896781870461943915561599875039238),(1713,14021056788619290443861),(1714,1711437685778554909),(1715,4612235510914549817373),(1716,1531292598621872157),(1717,28253716516),(1718,139102986395821),(1719,234970917046957106232311787439121556788302328103043078),(1720,210565000568877),(1721,1612358493171146790),(1722,115457101795695840645857311),(1723,195721459277860),(1724,140203907358895),(1725,869298094726381744),(1726,29058621476),(1728,123315045777661242748026946),(1729,69827377897508),(1730,864785694039261233),(1732,7896071249241727221809),(1733,17114292408),(1737,2576168112700828883344689084383282),(1739,1581243),(1740,9335016377732713349272),(1741,37783101291036415141134358),(1742,17114267823),(1743,1148535565274251415),(1744,37783101313559911037378585),(1745,563009333559468105),(1746,972894627433521260),(1747,12987512183940916576288),(1748,1148548761897353430),(1749,140203840487615),(1750,7895891067320796766232),(1751,7248240685),(1752,7583711277),(1754,93096623027622780084830236),(1755,122610110881976),(1756,140203840487598),(1757,4612235516961394171933),(1758,9408708775686396313757),(1759,36876591321705837538721814),(1760,17114710203),(1761,1139540462862295213),(1763,32039854985041848588976134),(1764,119697676230361337695944770),(1765,1441187617906696224),(1766,139648178249752),(1767,12986944727637813633041),(1768,15237542081323005001798),(1769,4685981958111478079561),(1770,132505648308408),(1771,1144037465084567752),(1772,139101174309021),(1774,1139540461855711389),(1775,14362804249),(1776,16174653609),(1777,572019281995890733),(1778,2892085),(1780,8389402709),(1781,13490389161),(1782,311994440469385969397242396678),(1783,103367511432038389123637279),(1784,1607852145100079154),(1785,47834460659748),(1786,1144036915731415198),(1787,628941550188760278300670296222),(1788,1531345375045763140),(1789,10920981434130827100196),(1790,8032626513990533241755717719015430),(1791,27985322029),(1792,119860459044908),(1793,12953542825),(1794,436896998315409437),(1795,138550881255464),(1796,132505581199544),(1798,63140905975317496875534738511374712838),(1800,111225344864155832655814697),(1801,208915598680141),(1803,229254349103140),(1804,13540261456164526620678),(1805,20670013485),(1807,68725986992187),(1808,2793522),(1810,1556649),(1811,123156845821989),(1812,16980222140),(1813,11068532868722635128873),(1814,292760366474305561),(1815,812168457568843949980946464772),(1816,628924320449770195765894184996),(1818,58033125323457012657889344),(1819,1139532216055365696),(1820,15905284141),(1821,14093884498192760496190),(1822,11611119674),(1823,594275903767804233058056151084),(1824,8855446054062535483441),(1825,7969957324525483360392),(1826,4685981958109330366505),(1828,131952670539813),(1829,572019281995767853),(1830,572025879736934448),(1831,4685981960860659482665),(1833,1761433),(1834,1139527265568399444),(1838,139104060186811),(1839,14430052545),(1840,8818106684264380465232),(1841,1062955627482316973),(1842,14429790361),(1843,14430150825),(1844,118761550749732),(1845,534854476883414268674524348448),(1846,235846922059784),(1847,1769625),(1848,15571026113),(1849,1769641),(1850,972878685924098150),(1851,508942495376580640),(1852,328790263340466201),(1853,139102516633757),(1854,169880251416649),(1856,1144030862040965161),(1857,9372085521659903320190),(1860,12987503176741796053024),(1861,139102516519069),(1862,16980476117),(1863,1144031966519025736),(1865,117659019436072),(1866,117659287871532),(1867,35738288947232),(1868,1139527264494059564),(1869,1139527259594784796),(1870,2793508),(1872,571992890763747369),(1873,123157718237248),(1874,117661166919752),(1875,3547172),(1878,1144042406913048616),(1879,103915459944506),(1880,72543445284146994075148316),(1881,9334899263796402290716),(1882,1008909132478808092),(1883,4686035998008269864989),(1884,436884901003075613),(1886,1144053406190772350),(1887,977398777151930452),(1888,4685981937218206638116),(1889,64685353525544478472675368),(1890,4685896368825487884320),(1891,72543444955345734209069097),(1892,572019279445581865),(1893,76169705905361606656303176),(1894,229253879242793),(1895,76473265913200372505485376),(1896,1540348728224423943),(1906,1860056473011896379),(1907,8255275044),(1908,1135009920971669548),(1909,12618536786564498595907),(1910,1441253042338406429),(1911,139102516773052),(1912,139102516633773),(1913,99135496304642988769329220),(1914,2523181),(1915,15905284137),(1916,1144017120226426924),(1918,900814489178906668),(1919,195718774292485),(1920,12483289211),(1922,210015244378174),(1924,67103352936923744443220052),(1926,93090166099664811329716230),(1927,69827377381421),(1930,6174711827),(1931,10404346509172259651611),(1932,1445725305683034163),(1933,1139531665762648237),(1934,139101912662173),(1936,292768063659778080),(1937,92918934011928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c1f7cc5b0ef5 0x214a011c18108d2 0x2fec05a80291546 0x90c32585eb0122) (w 0x208c129813f19d2 0x10966c187830e52 0x122428383771a29 0x44456b86a3067e)) (q (w 0x3f409f8ce908aa 0x38943c2433f8606 0xa541498425067e 0x1154540433f8516) (w 0xa4c212833f0e56 0x24da19fc28b052a 0x4ec674845506ee 0x4fc22a8ba10a16))) (q (q (w 0x3f4212833f105a 0xa4c14a828b1b06 0x1c542a28d04867f 0x3f45b887ff117a) (w 0x1096712877886ef 0x15741bb828b067e 0x253c411433f8086 0x2224638878486ef)) (q (w 0x10c19f80a906ee 0xa2c7128782867f 0x74586858a8a17 0x1e7c129819b13a2) (w 0x66e1458785105e 0x345436080291479 0x105c5d0858b8ce6 0x2b5c08888e10a0e)))) (q (q (q (w 0xc0c0cd813f08aa 0x4462ae80fd0c1a 0x18ec35480710f5d 0x13443838705135a) (w 0x105c203858b0c5e 0x4fc22a8ba111c2 0x157407e8111105a 0x1b8a088c293052a)) (q (w 0x2dc44018713027e 0x1094088419b8aba 0xa2c14881ad0a16 0x44602180fd0336) (w 0x192c44281411b91 0x1f743948823112e 0x1e7a0a0c1750aba 0x6c3c2882f1bc2))) (q (q (w 0x66c08881411112 0x3f419f817102ea 0x17ac058401b8086 0x30cc2ed4111827e) (w 0x372431781750d82 0x244088888519d2 0x238414584170486 0x94c09f84551112)) (q (w 0x1f5c39187ef0fe2 0x8c00d877b0fd2 0x6042ae804301fa 0x8e57686308037) (w 0x10a088c4f10a71 0x300a0a0c2531bbe 0x33dc38c876b1cd2 0x5c690418182d6))))) (q (q (q (q (w 0x21bc4dc84d1015a 0x604098823b0c72 0xcfe0168bf702d6 0x10961708e691459) (w 0xcfc5b88ea70e29 0x5ac2ae80fd084a 0x161c6eb80431a4a 0x34740c0433f87ae)) (q (w 0x606021816b084a 0x1d84591843714d5 0x157407e818116e2 0x10c0b58d1d07ae) (w 0x5ac68e83d71a46 0x161c19f8dd70086 0x352c2018be88303 0xde60ba8378867f))) (q (q (w 0xb34056802910a5 0x2441bc864b0bd6 0x18341868ca507a2 0xcfc0b88293052a) (w 0x1b5a1bcc13107ae 0xcfc0ba83791512 0x2a24323437987ae 0xcfc0ba817106f2)) (q (w 0x38943be437987ae 0xfbc1458a9906f2 0x161c14881ad1bae 0x6b21bcc1810086) (w 0x4c411684d70c8e 0x221416382351332 0x1c5438686530c76 0x28fa1f7c1710086)))) (q (q (q (w 0x3f41f78591089a 0x6c1bc81810aba 0x6c1eb833f08d2 0xa4c3d7401b88d2) (w 0xf844ca4181852a 0x5ac503876f086e 0x3ba219fc043005a 0x5ac3b789eb03de)) (q (w 0x4fc03c8a07035a 0x5ac016833f1062 0x6c3fb804308d2 0x2a412988f2867f) (w 0x6c19f878b06f3 0x7c200dc04308d2 0x7f446087ed10ee 0x5a422d433f9766))) (q (q (w 0x4c45038a3d016e 0xfbe5668b2482d3 0x116e329863b17da 0x2d12234c0fd0095) (w 0x1304256450b8262 0x16fc33c83808b17 0x191e0b38ca08bd3 0x239a28dc51b1a39)) (q (w 0x2ca334c64d0bda 0xcc233cc5c116aa 0x1d9a26ac4e909aa 0x2bec0f78e2d1cf6) (w 0x1afe0d388170f06 0x5a402581730ec9 0x1c9c3fd87db005a 0xc42c382bf0f02)))))) (q (q (q (q (q (w 0x1b5e1f08cde82d3 0x191a371c0fd02d2 0x1b8c3c2802d161a 0x3282371c28b101a) (w 0x134c2514713805a 0x21ac2448a67062e 0x7d431c86370d52 0x1d547168a070476)) (q (w 0x2e840b887130ef2 0xa54371813f08aa 0xc435f880d0526 0x1d7a18bc28b01fa) (w 0x7bc0b5880d1c5a 0xc5e14583170ef6 0x45e13581170491 0x1da20b4c0fd02d1))) (q (q (w 0x30c3b9426b8dae 0x33ac13540c38f0a 0x33ac3b340c38186 0x2e44759426b8f06) (w 0x3c32251cceb141a 0x1ab4329863b195e 0x9ec48a878919ba 0x128c3be87790ee6)) (q (w 0x4fc13584551742 0x3f40b4880d0186 0x1fd40fe8e2c8187 0x203413d89150ebe) (w 0x30c3bd879502d6 0xa4c14a828b062e 0x5cc50387648187 0xafc3c0804b005a)))) (q (q (q (w 0x1b5c3c241698b0e 0x5a60b5816884d7 0x191c40883ad0f35 0x5ac0168131067e) (w 0xc40b987810eca 0x161c15f80fd0096 0xf5c66f8dd6862f 0x30c18b8587067f)) (q (w 0xc419f87ec862f 0x161c061831701fa 0x317402540c39422 0xc5e2c382bf01fa) (w 0x2ab2251c1f71515 0x30c0d646bf84a6 0x30e00d80430522 0xc43c081690fd9))) (q (q (w 0x5ac68e416981fa 0x2e42371c77b0ebe 0x193468e86151296 0x1c4e01682c702d6) (w 0x16040b58d1d06d1 0x3c6466d47138e26 0x9ac3aa84551752 0x17c458687130f06)) (q (w 0x1b8c0b486d70746 0x5a60b483a30be2 0x20722f8c6111035 0x1b52308cbef0062) (w 0xb2a36bc1ef13ce 0x3b2430842cb8dc2 0x113464385908dc7 0x7f416581230922))))) (q (q (q (q (w 0xb2e21a83e10ad2 0x392403c8bcd10d1 0x10d41f085690596 0xb2e07e802d0dc6) (w 0x12442268ba70b21 0xf8421a8b450246 0xc42b482cb0f02 0x185452142cb81fa)) (q (w 0xb40fe8bcb0c9a 0x392409f80788dc7 0x11542964713905e 0x1b8c3c1878506ea) (w 0x1e2165c2cb0e26 0x142c0b58a39094e 0xb1a253c56f0152 0x18ec44d450b8dc2))) (q (q (w 0x11342c887150dc3 0x10d428581230922 0x15a40b484a707c2 0x11e401680fd0062) (w 0x5ac59a889a894f 0x1b8e2c3804a8a17 0x203632588551135 0x2c3467d8ea10f3d)) (q (w 0xb2c2538197027e 0x9ae23c826a832f 0x1e14165cd2d1625 0x65c3c1878104d6) (w 0x35320cbc0fd0062 0x5ac38487f107c2 0x65c3bd87ef0fda 0x5a40d680fd0062)))) (q (q (q (w 0x5a6061801b0086 0x305a0cbcbb30fd9 0x342a135c169097e 0x19ac22c84511336) (w 0x323c25482eb0932 0xdd4385864f13d2 0x1f6c40c8cab027e 0xb45d981fd0e4e)) (q (w 0x161c19f81971022 0x1266016850a867f 0x30c00d826b067d 0x1ec2135c04302d2) (w 0x4c436b879b04f6 0x5cc07e80310eca 0x371a19fc02d0ade 0x1284261808707f2))) (q (q (w 0x18f4435898d04ca 0x2b1c56886310c6e 0x1fec0b5889b045a 0xcfc0d685690e4e) (w 0x10c061801b032e 0x269c07e803119be 0x14540b483d90616 0x2062135c01b04d6)) (q (w 0x3f4371433f962e 0x9ac253c2bf07f3 0x5a42c3826b1bae 0xc466f878084d7) (w 0x1e1a254c3d901fa 0x12a36bc0310a92 0x9ac25480fd1bae 0x5a400d8587057e))))))) (q (q (q (q (q (q (w 0x1b14677881a8097 0x1f6c3fd8727119e 0x15a42f84169988a 0x1d940b981ad188a) (w 0xc4371881702d2 0x30c00d82bf01fa 0x12c18b81970096 0x5a60548c708187)) (q (w 0x14b20cbc1410095 0x317435f426b86ea 0x161c02580c3032e 0x2d0c618401b8036) (w 0xe5473e888c8097 0x65e14882ca8187 0x32c22c898b04c9 0x2f8c57742cb8ad2))) (q (q (w 0x116c5e443179c8a 0x183440d44a98ca6 0x17cc38384a90a5b 0xc43ed87fb0e4e) (w 0x3482254c55d01fa 0x80478645f189c6 0x146c1668ccf052a 0x1c1c31d86530262)) (q (w 0x1dca306c55d0be6 0x18343aa82790c56 0x2c143be871b0ef2 0x26345eb858e8c1b) (w 0x175431e88d30c3a 0xb1446686fb03da 0x1c6c63385f3172a 0x8b40d38b050efa)))) (q (q (q (w 0x18340d682890522 0x10c07e82bf0aba 0x1e9456e88368513 0x38b40d6876f04f2) (w 0x1e2c0b581fd1d82 0x17c2144c0430512 0x1c1c1be89990c5e 0x1cbc405845b0c56)) (q (w 0x18ac1be460d8fc6 0x36021bec60d1a3a 0x9944cc862f07e6 0x21642da863d0e02) (w 0x2fb45fc8b950c62 0x8b4633889b0c6a 0x15741be81ad0522 0x1cbc40587891c92))) (q (q (w 0x235c144883b0fc6 0xdf600d80430152 0xdf21f9cacd12fd 0x1daa1bec01b00a2) (w 0x7f47168b911c96 0x9f442786090c1b 0x21043d0463584f6 0x38b44c14317862e)) (q (w 0x1b8e28a81fd02d6 0xa143718c931689 0x10c31a81ad062e 0xc5e00d805106fa) (w 0x235c7248d4d1039 0x3f401880430152 0xc5c00d83e706fa 0xe2c5018946862f))))) (q (q (q (q (w 0x6c028831686fb 0x2ecc296881e862f 0xa2425e894302fa 0x27f401842898036) (w 0x129a296c587103e 0x17c43b44635862e 0x1c1c13c89990c5e 0x18ac22d81ad0f3e)) (q (w 0x1f7c39580430522 0x2d2a2f8c16b1006 0x9e43c946e38c96 0x2dbc0d647098eba) (w 0x1e7c3b483f104f2 0x34bc6148d1d09c6 0x1f7c40185f102d6 0xfc62ae80430f0a))) (q (q (w 0x168a2f8caab1ac9 0x116c2d1cd4b0e0e 0x3832385c16b0e32 0x116c325870717da) (w 0x1c2c13c871d19d2 0x2fc40b585f10e12 0x1c2614982950aba 0x1ec63cb82790ec1)) (q (w 0x17c43d88709129d 0x2fc40b58079035a 0xf8c021813f0aba 0x19c48947098036) (w 0x18ec30087af17f6 0x17c438381750ca6 0x1dcc13c87551aca 0xa54149862b035a)))) (q (q (q (w 0x1df4021813f0522 0x1dca3d8c7790e36 0x18ac63387551d5e 0x1de43d888970a36) (w 0xfc4384877d0e36 0xc5c02186350746 0xca657a832887e3 0x191c325801d1236)) (q (w 0xca2384c16b1b96 0x335467a801d0d72 0x1c243d282790ede 0x203c00d8043061e) (w 0x1e40d687310fca 0xca6021813f02d6 0x1a541a2850709d5 0x175459b84a10bba))) (q (q (w 0xa4c35c86c503f6 0x347467a8e2d052a 0x2c9c3d282790ede 0x6b419483bd106e) (w 0x4fc0b584b700f2 0x1cc4418878b1076 0x3f41f8880f0fca 0xc44021863507c6)) (q (w 0x1e614483170036 0x1cac3ef845b07e5 0x1c1c31d87851046 0x157437d88d316e2) (w 0x250c31a428981fa 0x6c03c8329897a 0xfc636b878080f3 0x38b46ad8b910359)))))) (q (q (q (q (q (w 0x20bc720882d1d82 0x1e400d8043096e 0x154418b878502d6 0x1824306813487e7) (w 0x3b1a09ac27b04fa 0x4fc09a81ad032e 0x9ec3b9445b8086 0x1e240cb8e4b035a)) (q (w 0x12dc22d87830f0e 0xf8c1f980790086 0xf8c2a8801b0c6a 0x6c194801b0c6a) (w 0x116e06d80e68653 0x6c19483db07e5 0x13ae251878887e7 0x9f409a87730eaa))) (q (q (w 0x4d6021813f04f6 0x21545c5889b0f0d 0x225c324864b11a6 0x4d40d682910e26) (w 0xfe438f83f30086 0x6c03c82bf062e 0x6c19483db12e6 0x235c254861080f3)) (q (w 0x14b4021801b0152 0x392453c8d4a826b 0x235c1f38a4f160a 0x10c0548135062f) (w 0x392c41b41358036 0x6b43b781bf0f4a 0x10c0b58ec11c5a 0x2a446b883b03fa)))) (q (q (q (w 0xca63c5801b0086 0x1b8c69c4135826a 0xfce0b5882319d2 0xa261448e69151d) (w 0x109434843f982d6 0x105c2038e3103f6 0x11540cd8ba111c2 0x161c1f983f9027e)) (q (w 0x5ac2ae80430152 0x5ac14480428337 0xa2444483768513 0x3f4021816b0336) (w 0x6c09a84a707c6 0x3adc31580dc8337 0x4fc0cb8455035a 0x10c0cd87850f06))) (q (q (w 0x141c53340dd826a 0x60c35686c5095e 0x281c7168cf5004e 0xa4c14a8455027e) (w 0x66e1b58d4a832f 0x1f944078837032e 0x115409f8ec50e62 0x1e2c0b588290086)) (q (w 0x129c1f180fd0062 0x4d406e88310036 0x2fb41f782c481bb 0x14e4327863703c2) (w 0x13241c584b7065a 0x10c5828d2f103a 0x1f6c39387fb0036 0x6c1ed80fd0062))))) (q (q (q (q (w 0x37407e80310f02 0x6c02180a9062e 0x65e2c48c64826b 0x200c67a816b0b45) (w 0x2ba144c72b0fbe 0x12cc0c182490122 0x194c5fd8d190a92 0x106c37d870710f6)) (q (w 0x65c18082891aca 0x30ac1458291035a 0x1e402185870512 0x2be253801b07b6) (w 0x1d8434f870b1d2d 0x129c1ed80af0eba 0x4d4586801b01ba 0x19c07640af8086))) (q (q (w 0x18ec300818117f6 0x260438381750c96 0x146c6b2841b0be2 0x1c6c3bc87850eaa) (w 0x4d458680af0efa 0x2f9c6a540af8086 0x6c1ea83db02d6 0x6b455d8b5c8303)) (q (w 0x1dca0cbc28b0522 0x225c3158c671c7a 0xf540c08785032e 0x4d42538079015e) (w 0x2be021801b01ba 0x17344c241358652 0x12842ea80ed068a 0x7ec14a85bd166e)))) (q (q (q (w 0x18e435c840303d2 0x33d46a58e2d1a3a 0x1dbc593816b1762 0x1cc43f2880f07b6) (w 0x10c418813f0f16 0x4d407e8031103e 0x4d6057801b01ba 0x4d4072816b0335)) (q (w 0xc440f878b07b6 0x2bc00d80dd01fa 0x37617c8338815f 0x28e42c041358762) (w 0x20740b581fd1c5a 0x235c63d83f11766 0x6c02180a908f2 0x129c0c0c0af00f2))) (q (q (w 0xa4408b81ac832f 0x45e02180a90516 0x6b43b484431b85 0x1e7c2648ec11c5a) (w 0x20b47258e4f02d6 0x66e021882f1c82 0x5ac5ed8b730d35 0x3c143ee882515ce)) (q (w 0x15945ed869a8513 0xa244b88eeb02d6 0x246c30a866b1e0a 0x1934327868d11a6) (w 0x7f465586490c96 0x3f400d83110086 0x392422a8ec48513 0x66c09f8289104e)))))))) (q (q (q (q (q (q (q (w 0x267a144c0430746 0x1e0c3c387891a5a 0x1e408b82890f0a 0x2bc0cb871f0086) (w 0x38a08bc1810036 0x13da071c08d10c2 0x110c1ea8585037e 0x203465540e381c6)) (q (w 0x38c0d6871303fa 0x1e40548ae90336 0x45c65b819707c6 0x10c0c0801b015e) (w 0x6b445b8af68337 0x10c0548ae901c6 0x1e1c3c4813f0036 0x1e4021819b0f0a))) (q (q (w 0x2bc65b83e30302 0x10e0cb81170036 0x2f1c2c040798282 0x10c5d58078815f) (w 0x18ec57c401b8036 0x79407a85b10e0e 0xb1c16281290276 0x1e604688608087)) (q (w 0x1e3a071c4ed0671 0x1d6417f823b02e2 0x8ea07ac88d0f76 0x158457541179622) (w 0x60620e8aa08283 0x65e5d789b517d9 0x1e720cdc92b0fb9 0x15e2144c79f1256)))) (q (q (q (w 0x66c3f3429189d2 0x19ec2fb419b8fbe 0x6c400680468527 0x137c46d40478366) (w 0x1b7429041b383ae 0xcc42e880470c42 0xa42023c1cf03ae 0xffc47c4291883a)) (q (w 0x167c17cc271052b 0xc5e301831c85ff 0x6044778d1117d5 0x11ac23043299a1e) (w 0x1ffa1b5c59f0b3a 0x1e0a1bbc36119a6 0x12e429c43d5921a 0x2d921f8c21107df))) (q (q (w 0x2cac20e813b0402 0x3fc0848c8087e7 0x8d408b891087f3 0x1c1c380863b0d0a) (w 0x118604880f6884b 0xf52253c5130b39 0xc3c1d180a9007a 0x13a64b3892b0953)) (q (w 0x1a3450c84f90f0d 0x2f4c304823b0c62 0x167c22683a305fa 0xc3c0548967007a) (w 0xa2c59584031256 0x2ec40b589b289f3 0x13417e835b0a37 0xe1c27c877b06d6))))) (q (q (q (q (w 0x2a44b3803d0746 0x2cac201892b061e 0x27843af404d8516 0xf419c804d0eaa) (w 0xe54595842112ce 0x2b14495830f09d2 0x285a026c28b0152 0x325450c42fd897a)) (q (w 0x1fd441a835b939e 0x200227cc25305fa 0x48c56c452d8746 0x39240e281cb11ba) (w 0x14b43fa83e7099a 0x102c20e84f90f12 0xe541fc8b2b0806 0x24ac2cf8827089a))) (q (q (w 0x13607e828b009a 0x344227cc0ff13dd 0x1c04194452d8e02 0x16260a083298c9a) (w 0x36722d1c9810c95 0x1ca45fa45cd84a6 0x15043e345dd8ffe 0x1fbc306c4d71442)) (q (w 0x1e0a308c25305fa 0x66c49586110bba 0x13423c828b0036 0xca442c888c8337) (w 0xfe2194c01b1352 0x343c02345dd821a 0xca2023c4df0366 0x6ce595840b07e6)))) (q (q (q (w 0xef47688b091671 0x4400286428653 0x8ec4468911053a 0x1a3c31d886319e2) (w 0x6c0d983770d2e 0xca41ca85dd077a 0x325c172400581fa 0x144a171c0fd05c6)) (q (w 0xb8c00281c50a2a 0xe542cf859d089a 0xa2c1d1804d0336 0x1361b18376800b) (w 0x66e49584e9104d 0x1fca274c56310bd 0x1e1c41a89c51482 0x38ac485823a8c2b))) (q (q (w 0xcfc3f8462182ca 0x87c088462b896e 0x185c11d41118712 0x444144861782ca) (w 0xce44b387850c56 0x2a542cf863308da 0x37a4411828b0746 0x4ec6644635800a)) (q (w 0x6c59386210252 0x38945fa87848c43 0x1cac3ef88030516 0x18d60028de90c6a) (w 0x221a1e1c68d0785 0x2cc40d7464389ae 0x18e431b888f0c4a 0x188426a823b0ba2)))))) (q (q (q (q (q (w 0x1084205819702ca 0x2aec23941af9656 0x1e7c428827900b6 0x1da40e581cf035e) (w 0x2cac0cb84211352 0x1cac3ef88030036 0x1e142cf80fd0bba 0xef41ca87b71c4a)) (q (w 0x146f4828b0c6a 0x18d41ca80fd09d2 0x6be3808588800b 0xe2c25b832d0c6d) (w 0x1a743c6835d1762 0xcb61ec801b0746 0x20f45088bf50f19 0x1f9c4098733065a))) (q (q (w 0x6c0028de91066 0x1356002801b1056 0x7140a48c1506b9 0x100c21089a90ee2) (w 0x1ccc1d18b2b032e 0x3f41ca85dd1026 0x37a44198e250f1a 0x71600d80050516)) (q (w 0x1dc477c81cb008d 0x6cc205841d0842 0x71441e83f31656 0x1ccc26a83950bba) (w 0x1efc07e87e71026 0x217a023c01b000a 0x20f4196882b072a 0xa3c4468859035e)))) (q (q (q (w 0x20cc0238563051a 0x204c3f380fd1bd2 0x1600d80050e66 0x3a2023cb330ba9) (w 0x11b420041b3882a 0x20a44958830838b 0x38a4557844687e7 0x149c2be44019256)) (q (w 0x13562768bbe888f 0x32022c4cac50672 0x18862cf844d16aa 0xce231ac0a70491) (w 0x38a419c469194ae 0x1a6e2c08aaf0d2b 0xfb22e6c5cd0a25 0x94c2a98555097a))) (q (q (w 0x13b4222857c8daf 0x100620085808dc7 0x2f3c2a781110f49 0x1e2c2368243164e) (w 0x259c319859f0792 0x381c1214111876e 0x2c44d48091032e 0x203c398828b09f2)) (q (w 0x1e920cbc0050036 0x17b43268c4b157a 0x14145825f032e 0x276405843b7827e) (w 0x18e40fe89b90f16 0x14145888d165e 0x33c44ce80b08793 0x192c32688550bda))))) (q (q (q (q (w 0x15c0e58c61059a 0x15e00287e50e62 0x1dbc2f584151245 0x1ef402b83b7032e) (w 0x20a4088883b0792 0xa2c00283f3027e 0xe5407e862080af 0x2dfa088c28b00ae)) (q (w 0x19e434b41978d82 0x1fdc3c58a19005a 0x20dc21d8c1512ce 0xf0c31843b7979e) (w 0x113402b80fd111a 0x1fda1e1c28b0b3e 0x94c17e883718ae 0xfce5d8878a8793))) (q (q (w 0x11341db883b0792 0x4c43b78ac50b3e 0x4fc418828b0246 0x10ee00280570222) (w 0x10ec31b85bb1a35 0x4ec1e189a903a6 0xe542ee8731101e 0x20ec1e4878b01fa)) (q (w 0x2b142cf844d076e 0x48c16081310ede 0x4fc418801b0516 0x15e00280570222) (w 0x7c31f81970c95 0x6c4d4829d195e 0x17d45ec8b84803f 0x18e4036888f0b6a)))) (q (q (q (w 0x22341168b2f0c62 0x2c427c80fd003e 0x15ac452401f816e 0x65e13e8a9a8223) (w 0x24fa053c0a701ed 0x9f434a429d9256 0xa745868823038a 0x390a0e2c131027e)) (q (w 0x27dc1a783e7003a 0xd4c0b2857d07aa 0x173419c87830872 0x16744958589158a) (w 0x1a6c13d84790512 0xede0b28b46853b 0x259c65b87850fe2 0x18dc4358d588787))) (q (q (w 0x20bc1eac1710476 0x1a6c13d82890786 0x15c1d181c5053a 0x11844ea43c38516) (w 0x15f420189230bd6 0x167c236833909da 0x1e241db837e8877 0x25642f382530cf6)) (q (w 0x120c048809d00de 0x1a8c27c89d5016e 0x105478a89230bd6 0x7142cf844d0eda) (w 0xf0c21d869b04fa 0x237204ec28b00ae 0x71404e81f702e2 0x121204ec0570516))))))) (q (q (q (q (q (q (w 0x2e4420a89230d46 0x27419d8338876f 0x113423683c3076e 0x15c0e2869b0b3e) (w 0x2d544ea409d8516 0x1d9c20a89230bd6 0x9f414e809d1046 0xa2c1d181c50d36)) (q (w 0x143c3c2409d80ae 0x25e20e2c967196e 0x39419d844501b2 0x5c40fb8287053b) (w 0xede40182bf034e 0x3c5407680650be9 0x13cc3b4857d0806 0xce41db8289050a))) (q (q (w 0x2c405b81c5105e 0x189431c85bd1372 0x200c0d6888d0c6e 0x24ac2cf846d0d2a) (w 0x10e4279857c838b 0xce46ac879d076f 0x714411819b158a 0x6b4446863710d6)) (q (w 0x1b40cf80468337 0x13240b8829d036a 0x1114405857d01b2 0x69c14380e50dc6) (w 0xcec147828d057e 0xd7c03785f4808f 0x2682037cf150906 0x2e6c00f4047808e)))) (q (q (q (w 0x11c19c419f9672 0x11e0d6844d08da 0x1e0c0b881ef036d 0x1e743ff86d701b2) (w 0x13240cf8b3f008e 0x105420885810afa 0x2ce4172806f0806 0x66c23c8c6b13aa)) (q (w 0x167c22683a30152 0xa3c146828b00ae 0x1aa444789b9045a 0x223431b86250c72) (w 0x6da023c09d035a 0x17d4264800119ae 0xa7422280b30afa 0x200c39583390676))) (q (q (w 0x1a54142828902e2 0x167c495846d161a 0x18dc31286391372 0x4fc09d8131111a) (w 0x10f42e681a88003 0x441185890ece 0x48c098813f0582 0x6b4146828f008e)) (q (w 0x141d180a9013a 0x614580570b3a 0x11e03681ef0b85 0x3640238171036d) (w 0xafc0d3828701ca 0xd3c1f38e42808f 0xce2037ce010f2a 0x1be562806f076e))))) (q (q (q (q (w 0x1bc36b8b370f09 0xb9c18a84c9008e 0x24441a185810afa 0x100c00e83c106ee) (w 0x1a34447862510d6 0x18dc5258875147a 0x223411686310c72 0x24407b81ad051a)) (q (w 0x3f41fc83bd1902 0x15c2cf844d072a 0x2a41d180010516 0x2766cf80f680df) (w 0x100c0d489670b99 0x2740d6822d1496 0xe8c054806f0246 0xef4145859d000a))) (q (q (w 0x1dca037c001072a 0x2d0c0138caf167e 0x15f418a84c9008e 0xf041bb89110b02) (w 0x189432684030822 0x28f4702868d111e 0x18dc42c8a4b10ea 0x223411686310c72)) (q (w 0x27436b81ad051a 0x1bc23c813f1616 0xef41ca83f905c6 0x15c2cf844d0002) (w 0xa2c1d180a901fa 0x3b403280848003 0x1704300894101d2 0x11e2e080b70262)))) (q (q (q (w 0x2e6403281d31899 0x290c5ed8d1b1ab2 0x16f42dd886b01da 0x4c45d886390c6e) (w 0x204c39984030dea 0x282c129878d03fa 0x20ac419832d107a 0x400d8005107e)) (q (w 0x1be56387be80af 0x1e34002883f04f6 0x396264801b0002 0x15f40728b590f4d) (w 0x20f43c680570b02 0x20cc505832d04a6 0x4002883f1056 0x32dc1ae40578036))) (q (q (w 0x72c00f40e592ce 0x1ccc32585eb17f6 0x6c00087e71026 0x9f43b8401f827e) (w 0x100c20a87bf0b02 0x7c42a8923111a 0xe8c02b80e5107a 0x6c4158005107e)) (q (w 0x4c4074401f8002 0x6fc0b887a680af 0x67e2228e828337 0x1efc0dac22d1495) (w 0x15f413e81c58806 0x14000883f0afe 0xa2600f83950036 0x372c41e89670f19)))))) (q (q (q (q (q (w 0x1fe214ec01b1cee 0x6a441980510186 0x2a414e8123027e 0x8b400f80050746) (w 0x1efc44688590c9a 0x15ec3d3801b0002 0x20fc75e827d050a 0x6c3b88289000a)) (q (w 0x5943c641a98002 0x1d8c12187a704a6 0x25043df823b0122 0x1a2c2f5822d0c76) (w 0x100c1d489231496 0x441f828b0afa 0x6c00f8395000a 0x263c02b42438352))) (q (q (w 0x1a2c11686010f7e 0x160420183a91496 0xe54002883f0516 0x400d81a9003e) (w 0x259c251883c80af 0x1e9c0988b270f1a 0x1441f87bf04f6 0x15c00d80010352)) (q (w 0x14459b878c800b 0x21ac41980c30ff2 0x223411686371c0a 0x412184c9000a) (w 0x60d4801f0036 0xdbc54284030925 0xc0c50c831d089a 0x34fc32540058246)))) (q (q (q (w 0x15e25b8552803f 0x125c23283870671 0x10942eb41a98922 0xc2c62c84a88487) (w 0xc0c04d428992ce 0x3f4194878710a6 0xbbc616409b8d7a 0x2b2c31c888f0756)) (q (w 0x23bc04a8acd0abe 0xb40f480b30bae 0xca41ca80430136 0x2cac20e840b01fa) (w 0xb1c09d8129058a 0x1a0a021c5eb0002 0x10a04dc779005a 0xc5a021c395026e))) (q (q (w 0x1343be8693005a 0x26c021835f06c2 0x1094317404381fa 0x1dec0f485d711de) (w 0x4ec02187d70fd2 0x416382c50252 0x102c07e83290a2a 0x92209bcb2b083a)) (q (w 0xa7615a859f14f6 0x215444682c1835a 0x4dc324864b0d1a 0x290407e8289072a) (w 0x4de1858c5912ce 0xb8e11a88710491 0x124a177c611104d 0xf1422680ab1462))))) (q (q (q (q (w 0x48c34786671432 0x273a055c303072a 0x3f417780ab10c6 0x3442185cb2b0806) (w 0x2094121c1ed0486 0x1f84403872d106a 0x90c3fa43158252 0xc2c19487d70fd2)) (q (w 0x102c20e831505de 0xb1c1628b2b0252 0x14450580fd0002 0x2f243c1424384a6) (w 0x328c05542ef904e 0xca40218bc90efa 0x102c20e831505de 0xc345958c590806))) (q (q (w 0x90c07e83110136 0x10e00082c5058e 0x26e3fa8bc90ef5 0x2ae3c481e90999) (w 0x11940558bc916b9 0x26c1f383830922 0x2cac201840b083a 0xb1409181290086)) (q (w 0x4dc1218001058e 0x24ac6cf82488087 0x215444681ad056a 0x10e05480430c96) (w 0x26e1d18de9067d 0x18c40d6868d0539 0xe545d8816b16de 0x26c3f883db1046)))) (q (q (q (w 0xe8c315855101fa 0x26e6f489670f0a 0x8d42a281170755 0x6bc2eb88590d0a) (w 0xb1c162812903da 0x1cac40187df0002 0x317c58740ab9bd2 0x8ec11a81810a8a)) (q (w 0x192c42a8863110a 0x1cac04d8a950156 0x10c6f487df1006 0xfdc3c540438746) (w 0x29043fb83a312ce 0x34d41e488288137 0x19b444780048157 0x1631886390d1a))) (q (q (w 0x2ac3c5800109b9 0xfca04dc09b1076 0x2754048895904a6 0x19340d688550bda) (w 0x4fc1638c690c96 0x4021809b1062 0x45e226826a8157 0x144429481490925)) (q (w 0x5260ce81d8826f 0x6060008c690359 0x276a0d7c4111971 0x4dc2be41d982e2) (w 0xaec2cd8b4f087a 0x15f44b4892b08ce 0x55c43f4137887a 0xce42c48a6d08ca))))))))) (q (q (q (q (q (q (q (q (w 0x11f2121c43d0dc6 0x2294124c56b0ada 0x209c116839504d7 0x90c3f1880b0f76) (w 0x11e407e856f026e 0x134135424382e6 0x18e4447824284d7 0x2ac0b980f50c62)) (q (w 0x3c5c2138a4a81eb 0x6742ec85f70d32 0x8b4124826304ca 0x926094813b0487) (w 0x1e746c4829d8586 0xafc39487ff0fba 0x11e4055856f0002 0x18e444786310c7a))) (q (q (w 0xbbe44688590c9a 0xbbc1ca82e504d5 0x18e4346888f026e 0x6b4446822d0c62) (w 0x25a40b9828501ea 0x3f4055856f0746 0x2c5c3af40f588f2 0x1db44b38a410eaa)) (q (w 0x204247413781ea 0x119c1ec8ad314da 0x36ac56241739256 0xa1c2798c9f08ca) (w 0x16042be8173013a 0x14544cb82bf0152 0x3d605580f5026e 0x4de3f88b170f09)))) (q (q (q (w 0x3bf479083330ef5 0x58c13285410756 0x4dc09f89d516ea 0xef40008cb712ce) (w 0x26e4318863d045a 0x5ce4468639111e 0x9945d58541077d 0x2dd479081630f12)) (q (w 0x1e8c417813f13aa 0x8b41de800102e6 0x223c4dc86310c7a 0xa140d6888d0c72) (w 0x1a6a0b9c58112de 0x9243cf426b856a 0x2c4401882f19f6 0xe5c132816313aa))) (q (q (w 0xb942018a4b142a 0xe8c1de81731672 0x18f4116856f0002 0x18e444789b90c62) (w 0x4a41214163911a 0x1e7c3c28baf1e42 0x26e4318863d0002 0x223431c888f05ca)) (q (w 0x3c843c141738746 0x7a43b942438f3a 0x25c1a18d6f03ca 0x1b41218395012a) (w 0x27546358b750586 0x8b40008173027e 0x216432689b90c7a 0x1a3407e804d1da2))))) (q (q (q (q (w 0x18e444782e50c62 0x1602026c3a3111a 0x134142857f0a7e 0x2a40d681630dae) (w 0x65c07a856f0746 0x7dc14e404d8156 0x18e444786310c7a 0x225c39588030fbe)) (q (w 0x444688590c9a 0x58c553879e82c7 0x223442c864d112e 0x40cb804d035a) (w 0x13607a80ab0ade 0xe5431e87eb13a9 0x18c42f58541072e 0x223411689231496))) (q (q (w 0x2e442be87590806 0x3c843ab891509de 0x58e00089670eaa 0x1ac66e8f210065) (w 0x2dc2268b9102de 0x167c2008cf10476 0x27442a85ed0d52 0x192c3268651056a)) (q (w 0x58c3b688970302 0x1d7438c8769161a 0xe8c05480f5009a 0x15da019c0ab0002) (w 0xc9a026c0ed0696 0x29b41b5406b928a 0xbb462a89f88157 0x14450587ef01eb)))) (q (q (q (w 0xcc098800104a6 0x1e0c629882682c7 0xcc1868c590fde 0x119c528892a82df) (w 0x5bc1f3855502e7 0x2a1a0b7c28902c6 0x1e0c4138bb103fa 0x4144816302de)) (q (w 0xb020b1c0330262 0x108449181b50d1e 0xb8a0b7c3950f16 0x18542a6816f1826) (w 0x244345863b0b82 0xcc09888af1ad2 0x259c28a8163072a 0xd9c3c5416f9482))) (q (q (w 0x29044b383a302de 0x2b1c4a681b482df 0x6b4061877b0487 0x259c520816f013a) (w 0x58c1ca83bd0152 0x8040f685d482df 0x25041618671012e 0x22944dc864d0ad6)) (q (w 0x107c318863910b2 0x2234124c22d081a 0x1fa43fa8ea5036a 0x6b406187d70e46) (w 0x40548051013a 0xe541de80330262 0x26a144c16f02c6 0x90c3c440438086)))))) (q (q (q (q (q (w 0x1b3412481b48137 0x1c6c3be87791d26 0xe541de81310002 0x7f463382c28487) (w 0x2740d6809b0486 0xe540b782890086 0x40548163077a 0xb1a021c0330262)) (q (w 0x11c345409b8b46 0x239416340479a8a 0x3f402389d282c7 0x4c4609877d0f0e) (w 0x17ac35e8415077a 0x18e42de81b2808f 0x6140f4823b010a 0x1b4023877b0fd2))) (q (q (w 0x4c42f58941016e 0x10544918cb7077a 0x11c6a082c2808f 0x259c65b8137082a) (w 0x10c01981310002 0x245c07a87f0808f 0xcc098800104a6 0x320c16140858086)) (q (w 0x404287851c82 0x11c02180330262 0x46a082c68087 0xcc02184150262) (w 0x11e20181b48087 0x10c04e81310301 0x2132019c0330152 0x288a021c061056e)))) (q (q (q (w 0x29041ae408589ae 0xcc00d83a312ce 0xcc1d180e481eb 0x7142be40e58036) (w 0x20fc3d384ef0ec6 0x20ac1ca8de91e42 0x4fc4b380e50f1a 0x6c00080f51066)) (q (w 0x1ccc5fa40e58066 0x6c41e87e71026 0x13743c640f58066 0x39441e800118ba) (w 0x1fe209bc0330036 0x20f4028883918ae 0xcc09b882b01ca 0x322c1d440518036))) (q (q (w 0x18e431b888f10d6 0x1e3407a883f1762 0x4dc415839500a2 0x146019801b01ca) (w 0x19342f685b313a9 0x20cc09f8001058e 0x39600d803300a2 0x21540728bb10f19)) (q (w 0x20cc09f82c70c96 0xcc00d800100a2 0xce15a8aae8003 0x16aa028c2950b3d) (w 0x139449340e582ea 0x21542a1823481eb 0x227a09bc64b135a 0x192c4d688550a86))))) (q (q (q (q (w 0x5be2728c4b03ee 0x26a20c0c5631029 0x194c1638ce71bde 0x15cc37d87070d1a) (w 0x4fc07e85430a8a 0x26a42a08dee838b 0x1c04163857319ce 0x18c442c868d0c9a)) (q (w 0x7d40f281c5046a 0x2fea0e2c13f01fa 0x32fa09bc1c5026e 0x355a0e2c6730ac2) (w 0x21bc0b884e5144a 0x7d60b881e589ca 0x3bd209bc181026d 0x20ea121c17110de))) (q (q (w 0x90c43c84e509b6 0xf846a5424384a6 0x9260008781086e 0x167c2268ee71cd5) (w 0x6b43c182b507ae 0x1e1409f8181026e 0x1c6c27286090492 0x90c3c0878b0efa)) (q (w 0x366a09bc5870002 0x183c42e8179012a 0x13f417882eb0662 0x2b5c47a8b1d0a06) (w 0x1e84733879d0606 0xdd43cb87930e3a 0x344c3ca8c850f3e 0x1dcc12988790f46)))) (q (q (q (w 0x1e94000879b01fa 0x21e43d184d7026e 0x4dc3d2877304a6 0x5c44bb8d58826f) (w 0x15f2121cc4502f3 0x412184431c72 0x166c14581168487 0xc0c47a84fb0b3a)) (q (w 0x1e7c3ce84c906ea 0x321447b80fd0afa 0x1e8c3d087950886 0x154c25e82430f36) (w 0x6b4000825312ce 0x18245394117832e 0x110c116857d0992 0x65c0d681170f02))) (q (q (w 0x208a08bc001026e 0x32ea09bc81907ae 0x582121c3751526 0xf3c24880a50102) (w 0x2961e98467091e 0x1e6c3c084a31889 0x58608b80010eca 0x7963b9860903c9)) (q (w 0x9260b088f704a6 0x10fc144c42d16b9 0x94c1eb871f18ea 0x9243c584eb11ee) (w 0x23dc12987550ee6 0x36820b0c161022e 0x5840b4424989ae 0x2d520b4c1e502c3))))))) (q (q (q (q (q (q (w 0x13242bf80b110ca 0x26e44358609093a 0x182411d86390c6e 0x1d5409881690f16) (w 0x1a8a08bc11702c2 0xc3c1be41619302 0x214c0368a3c82d3 0xa3c146822d165e)) (q (w 0x105c203852c80db 0x223460e8b2f10b2 0x1b241cd84e883cb 0x2cbc42c87010ae6) (w 0xa3c2b180fd111a 0x17dc006845a853b 0x15ca160c5af10ba 0x1c0413282c51642))) (q (q (w 0x18c442c863d0c9a 0x8b42b1888d183a 0x39c211804885c7 0x169408285cb01d2) (w 0x80411780091352 0x8ec11a80ad03da 0x18ec2e08601059a 0x1c02442e58ca6)) (q (w 0x8044d4810501ce 0x103c29642ef83da 0x307459788590846 0x26a2185c88d051e) (w 0xb3218ac1ed0402 0xc2c32982e51a1a 0x260421182c085cb 0xb34716864b0bf6)))) (q (q (q (w 0xc2c04a8097062a 0x19c08287ae8583 0x8ec48986cf001a 0x360e5863b0c02) (w 0xad455f8967094d 0x79440e406784a6 0x6b4634828f12ce 0x1f6c39387fb00ce)) (q (w 0x1e0469a8819027e 0x151464040678002 0x167c048844d1476 0x79607e82b512b2) (w 0xa76634829d00d9 0x1fec0d381e5035a 0x94c08b87db0e4e 0x403388170f02))) (q (q (w 0x256413c84b083cb 0x7544394279856a 0x21ac4ef84ad170e 0x18c431b839d10f6) (w 0x9e40d6888d09d2 0x4c4094813b0eca 0x206c3f6830303ca 0x1fec054881905fa)) (q (w 0x45c07e87db0e4e 0x19c40b878104a6 0x106c4eb41e58002 0x9e404887650162) (w 0x4fc14e81ad12b2 0x94c033881703ca 0x1fec08b81a70152 0x207c3c087db0e4e))))) (q (q (q (q (w 0x106c4f140678002 0x9e61bc806683cb 0x2e541638d1100d9 0x1aa432687011736) (w 0x105c203801515da 0x28f4318863910b2 0x3f4597888d183a 0x1b609f8563045a)) (q (w 0xbf611688c91475 0x149c5ae804f0379 0x167c2ce821f08da 0x13e15a86330aa2) (w 0x15e4443800d0e0d 0x6fc3aa841b0136 0x1e1409f804f0d56 0x19c08b83d71256))) (q (q (w 0x1e2c38d87790efa 0x12b2006c2b504f2 0xb94163404f8d8a 0xf1a04dc1310ca6) (w 0x12b4361867f08c2 0x113427d87870606 0x1c7c2cf859d0ef6 0xbbc05641bd856a)) (q (w 0x193416382cd0582 0x21642e889b90b7a 0x108c11a83310c72 0x343c2bc8ce10a86) (w 0x4c404d87070be6 0x1e2435581bf0eaa 0x343c180fd037a 0x45c0d3858704be)))) (q (q (q (w 0x1c6c3bc877d00ce 0x1e12006c2790f16 0x32dc18689bd00da 0x340d68117034e) (w 0x1b613c878b00ce 0x6b40368afd0f11 0x1b613c878b001a 0x13a409d839d10e5)) (q (w 0x69c6a58175053a 0x1c6c3bc877d022e 0x1e2c07e806d0f06 0xa3403383e104f2) (w 0x10dc00681ad051e 0x30ec5ae409b80ce 0x4ec17187888277 0x31a409181291872))) (q (q (w 0x1e2c38d87790efa 0x19c1f0800d035a 0x19c21b809b04f2 0x1de409f829c80cf) (w 0x45c0d3877d0e36 0x6b43c180670f0a 0x1b413c878b001a 0x45c0d3829c80cf)) (q (w 0x1e0c38d87790efa 0x19c3aa813100da 0x9e43c5800d035a 0x16040198bc4801b) (w 0xce000827b1c52 0x28f451d828b1659 0x4c4129806785fa 0x6b4000822d0eca)))))) (q (q (q (q (q (w 0xce0008e550066 0x1d8c2c0842d1779 0x1c073406d84f6 0x131c66e82610b86) (w 0x9aa04dc4fb089a 0x2c3403340e784f6 0x1aec3504067845a 0x39c03381ac8277)) (q (w 0xcc7458253190a 0x2d72019c00d022e 0x13bc2be8b97087e 0x38a4144858080cf) (w 0x198427d8afe837b 0xa2c2d887870b3a 0x193452e8897172a 0x80443d89b90d52))) (q (q (w 0x18c431c885903da 0x3143c28235165e 0x1c6c3be83bd07ae 0x3f405480670f12) (w 0x8b474587550262 0x1e040de827b035a 0xcc08b800d0002 0xf8404683ba818b)) (q (w 0x26c2cf421f9d16 0xa2c2b584cb0b3a 0x211444b8b9511de 0x16f4354864d1086) (w 0x18e442c81ed0402 0x1e1411a8b2f147a 0x8b40628783043e 0x1e240de827b035a)))) (q (q (q (w 0x3a2c3aa813100ce 0x1e043be87790e36 0x2a408b800d0066 0x3864286400d8002) (w 0x3fc5b5403386ca 0x20fc00d87d280cf 0x309a04dc2b5053e 0x34dc65f40c58ac6)) (q (w 0x87e71a87c2837b 0x16342c981cb1985 0x98649489ce84bf 0x1f2a135c3d70761) (w 0x7442c742799ba6 0x1d4a0e8c29704c6 0xa7600d88210002 0x36d2160ce9d1509))) (q (q (w 0x1e44116817115e6 0x4e416642e38f52 0x994083859085cb 0x4fc12141078532) (w 0x157c26885708487 0x7fc0f588ee85df 0xc2e0998eb683d7 0x942ac80b912b1)) (q (w 0x11a43ea40b984aa 0x1ddc59e87c2862b 0xc5e3e889670e3e 0x3062a980c10aa1) (w 0x1a74194cb170eed 0x2d1a199c7d1065b 0x16016823b000a 0xbac0398c010bd1))))) (q (q (q (q (w 0x2cc18d831d012e 0x26e433685bb095a 0x18c431c863710f6 0x5ac07e89f70476) (w 0x23219dc303005a 0x1ddc0b58d4b086e 0x23c3e883e112ce 0x220c19987c8867f)) (q (w 0x2d0a199c33f07d2 0x290c0c681c9170e 0x26e42dd886b0166 0x8ec09e86390c6e) (w 0x1f043e5816b062e 0xb419987cd0f8a 0x1cf43e889670eee 0x22cc11d40b39106))) (q (q (w 0xc341e8816b0122 0x1ddc01680b307ae 0x1f4444189670e7a 0x394c04740b38622) (w 0xfb419643178166 0xcb63e483110fa2 0x1f4425c80b91261 0x32743bb40b981fa)) (q (w 0x18ec435832d0172 0x1f2c4e7868b0d0e 0x2cc3e482ed062e 0xfac04740b38666) (w 0x2e605987c307c6 0x2cc3e1871f011d 0x1cf218bc0a90fa2 0x2e42ac831704aa)))) (q (q (q (w 0x1f4405987c3096e 0x2e635288c28167 0xc5e07e8cc1166d 0x2742c0811905c5) (w 0x2d043e984030eb6 0x18e44478c0b150a 0x1f3418a87d10476 0xf9c1ed87c90f96)) (q (w 0xb8e2a883e307d6 0x1f2c1eb8b170f91 0x13041b8804a865b 0xc7424e8b8702ee) (w 0x21ac25984ad1466 0x18dc346887b0cda 0xc0c07e86310c72 0x1f0439e823b005a))) (q (q (w 0x154419687210f8a 0x12e3e682e30f86 0x12c199c2550aa5 0x1cf400287c88097) (w 0xcb402583e907c2 0x5ac2a882e30f86 0x1f22025c7cf000b 0x12171c8f70652)) (q (w 0x1f3c3bb87d1096e 0xf043338ef2800b 0xbb42ef8ecd1702 0xfa43e487cd072a) (w 0xc0c0b580fd07ca 0x277c526818c8653 0x1f2c19488ec865b 0x1f0c3e7877705c6)))))))) (q (q (q (q (q (w 0x1f444b380050aaa 0x12a171c253000b 0xf6418a404b8a9e 0xbec3e4432987ae) (w 0x154425b87c3162e 0xb8c3bb80b30fa2 0xb8c3bb80050096 0x9540518958800b)) (q (w 0x28e77388468097 0xca4059ce350f95 0xc541f187c3000a 0x28aa171c4790b0e) (w 0xbee2a5868d11a6 0x117414780d3021d 0xc142df89071686 0x197428684ad06c2))) (q (q (w 0x195c32c865b0caa 0x9c0bb8d5305ee 0x2f6c0c4834505c2 0x12845ee8a43186a) (w 0x8b407e80ef1ab2 0x18c443d885902e2 0x386c31b886b0b76 0x34e0f784990002)) (q (w 0x20844158e670f19 0x127a087c001001a 0xca627381b7068e 0x5a2079c0f311d5) (w 0x4540ca824b04a2 0x10d41c58497091e 0x21b4252411587be 0x5c408a878d0476)))) (q (q (q (w 0x160424b80f30992 0x123c23287a708c6 0xb9c42d84ef0716 0xce41ef84350762) (w 0x2b1c75640f389aa 0x4563df8311191a 0x28d4046814d01c1 0x3a2c08a84651872)) (q (w 0x160426484f704f6 0xf7c19a80f310b6 0xf7c21a8135086a 0x3ce102879081c3) (w 0xf7c21a80e10769 0x18c46198dd081c3 0x24b411c82eb05e2 0x2c542cb411582e2))) (q (q (w 0x207412d8878826b 0x30cc6e38bd4829b 0x5320b4c39d0736 0x178c386414d93e2) (w 0x27cc40e41959c76 0xfa41c88df6867f 0xa9c154844911fa 0x29fc16f82dd04fe)) (q (w 0xd0e10e8e5304b6 0x269416e839114ed 0x65440c83e902ba 0x394c40b825b0eca) (w 0x6540a98c2e832b 0x161c12d821d0686 0x35c471d4195903e 0xd1e53b82dc8687))))) (q (q (w 0x1e6c1a189c31031 0x394c40b881f032a 0xd0e1a68392832b 0x23f404f82a91561) (w 0x14d42bd82d6813f 0xd0c04f8213054e 0xc0c07e8114813f 0x9dc3d98343845a)) (w 0x27c0ad822705be 0x1c9c3fd84fb0a0e 0x206422a87ed1036 0x34b8f36)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(2,12885819456),(6,140192094945305),(9,328787513756033029),(13,1040449),(15,176480005234729),(17,1391679362986172466),(18,1144037463540572278),(23,9740061028098951421956),(24,69826907906113),(25,311994743918519630106273644550),(27,905319193217540233),(29,110512731136153),(30,8892344063958369763480),(31,534850550051423522048869318800),(32,90673421170501635002310673),(33,1148550408681275536),(35,121501739794491),(37,140202162479257),(38,940920268202317155759368175645),(39,1945619917592911942),(40,140200484503707),(41,846773498580009104),(43,16174883000),(44,14942214005766452543494),(47,16980353181),(48,11678236816),(51,1261042532360593416),(53,76473118334752980234453128),(54,1139527816263868528),(55,1144016568390090793),(56,1585320401456996369),(60,9335038908376978522264),(61,12987070831177568526368),(63,97318457319579),(66,563012081667448905),(68,15237379927543069720595),(77,138551284424828),(78,140202095370392),(79,2821372339364912293669090059819388411604762708),(81,8389492772),(82,631417430230433046552592482456),(83,1148535565274300568),(85,140203907621008),(87,16980287676),(89,64684615471126246907781184),(92,15495837032401188085792),(93,6789194545579070529687),(96,15570509973),(97,47834460659771),(98,68727060520996),(105,38084963639906417563213849),(108,23576857594766550171230217),(110,119861063262405),(111,58035339130919086560116776),(112,1139534415078695038),(113,139104396091610),(114,1787965338432978950),(115,140204712616109),(117,1603421121427783725),(119,7248166953),(121,9335119974268372779052),(122,23891779629),(123,17114292374),(125,96725650673923516201844767),(126,119),(131,945881095376892777165056524319),(135,567500836411080729),(136,15237542088469494849586),(138,19608263106004520602645079171107495942),(139,1148512467341869081),(140,1139543211641249949),(146,10478164997470417035289),(154,314473646569911889999828664382),(155,1008925619985760340),(157,1589835547030642758),(160,208915598630997),(162,1135008271435792470),(164,1022571720197425513278413840422),(166,869287647083626580),(168,8117409660680814141588),(176,23690453084),(177,3579091739246523301920),(180,7220847335949560343092099754803204),(182,9298208420038216753177),(183,4612194978515957162009),(185,140202833797305),(188,7583785005),(189,3763487097099068358672),(192,8389492795),(197,128104446951526),(199,10920936388789107236872),(202,623994625402752206059030085694),(203,140204712616093),(204,4685981958110806974537),(205,1144017120226426917),(207,1144053408405364862),(208,23891640387),(210,742854090684827965437199548428),(212,9408924968811891458208),(214,1523770),(215,186923486978125),(217,10478187529762272157722),(218,50583239802939),(222,980563363679120078405179555885),(223,12550774941),(224,2760969),(225,4169401056556356968473),(226,980563363679048020811141709890),(227,13208400242012120932399),(232,945881095376892777165056524335),(236,1603340846676647981),(239,16108085439),(242,106390084321065883868069917),(245,18777495598732707710884511605890203654),(248,10920801280799883427865),(250,1024045),(258,9335119974268373672000),(259,14295834793),(260,97318390276254),(262,132503030833310),(264,132503030800542),(271,60453375102475044796424256),(273,797230050293841964),(280,265734920150917128),(289,911200942104441364894393434137),(290,124828379808510974121099337),(291,104465953972377),(292,4612194978516493901849),(303,4259615215970089092412976636790541391918923782),(304,196268664725577),(309,120960709206212),(311,106390158108042179981795401),(316,529896369939466217968689029184),(324,9335047913926361940008),(328,1711436583582408749),(329,2760987),(330,14966554779),(334,139652205051969),(336,106115691405456),(344,102815948415129),(345,4685981960860659482660),(347,140200551866512),(348,12987079838376621940768),(352,50583374045220),(357,945881095376780156388046528541),(360,37783101313557162728202281),(369,977386680779284544),(370,1441205211434975261),(372,14610330273065281896514),(375,208915598762076),(379,11953868503918762827780),(380,122608298713244),(381,124826276857168573565165590),(382,855785088229834777),(383,140200484757660),(386,179226167279687),(387,572025878663061589),(388,12027849149292907061319),(389,4686035998008269840409),(390,1638599),(391,1753287),(393,38387305919409498479984711),(394,1144037464883068992),(395,495455339551440937),(400,106114550341785),(401,218256145448999),(404,13135432902703831162916),(405,1139542663026409644),(406,31133049917330842047512584),(408,15053020595190753755202),(409,1900697),(411,4612235516962065260626),(412,1786060),(413,2271884920274509631359552879534086),(415,1080970023709573204),(417,2150190462048136699008555992588294),(419,869295894964732048),(421,189339092459692444214024711068704360200538143435972692),(424,2292174757820739162940200003551238),(425,16980222149),(428,1613860),(429,463922444504834121),(436,139103053717532),(438,12953395258),(443,12618536781615085559887),(447,12396716465226405969936),(448,12396716473473078755344),(464,14647120165776485146642),(470,139104395681965),(490,925741),(503,1085497266528452777),(504,1085497266528395422),(524,4169401056556357263389),(544,14832803997),(547,1139543212916809948),(549,13577312604388260913200),(569,1008928926708973726),(570,1144037465621479582),(571,1144036915530088606),(588,328795211612626969),(593,508942495040905241),(594,195720318058537),(597,9335016377732511760442),(602,9334899224761726435369),(605,8389533732),(610,572022029365501988),(615,1612398075925348455),(624,14093884494344469569567),(628,68727396253755),(636,153935856001049),(645,32438814580744),(646,13503584177088541573166),(649,16108085422),(653,1941545),(661,1148550411768570033),(664,1085498367919587473),(665,9335119975916029411356),(675,1544801750316892210),(685,132505648169129),(709,13208400241462633881670),(714,5704851492),(723,27404360062709763976092039114932252269254893764612),(724,1769950938648330244),(726,386576056485764176822923867165358530019332),(728,14610172612439680614406),(730,15089787958356128956422),(731,27985281060),(732,292183169190877664491053121606),(733,3481897),(734,3514653),(735,14351918195407746891782),(736,3547417),(739,139104328581292),(740,842256696155013144),(742,140203840626857),(745,15827675737901775372307),(746,14462598659850004201478),(748,14794640053176776130566),(749,1878068122742308914),(751,103669742927473342948098089),(752,4612235508165166907442),(754,3121197),(756,2271867584580155762065474714730502),(759,2695449),(760,572025878662643741),(761,208915598884977),(766,2334756),(767,16174882969),(768,3547421),(769,3481929),(770,132505446981816),(772,11544100901),(773,19948973304261589440970756),(774,68727060734025),(779,8388976681),(780,34155733486834876093431840),(781,3547433),(782,3219755),(786,3481901),(787,3547437),(788,3481959),(791,25502392427),(794,117660496150680),(797,3547445),(798,3383611),(800,4259943249667425820696730748161613571557761030),(801,4612194975767178117152),(802,3350847),(803,292758717542432776),(809,3547457),(813,3252549),(816,3252551),(820,11843246584621923901465),(821,3481969),(822,3514697),(823,140200686092472),(824,14499618272979467206722),(825,14610298737421724516418),(826,115457101795695841719967806),(827,1711436585864273949),(834,3449173),(836,187475122028636),(838,3383639),(840,139102852063389),(846,16175005865),(847,92369446019100),(852,3514721),(853,1080956277935153192),(856,6788933300511832711241),(857,3449189),(858,3121509),(863,9372085523309909418153),(864,1787965339372404740),(867,17114292378),(869,50776581704429685593735172),(871,10478313637151122890778),(873,1581114),(874,1333091881000968200),(875,1008923978503626904),(876,16174883009),(880,29058621481),(881,139104395829405),(884,4501469472581210374194),(885,13577312598339336282157),(886,1261090910939324424),(887,13577312604387119833129),(888,13209017239559117463622),(889,195720317870121),(891,5704810537),(892,1441187619047579689),(894,15238159087667168141382),(895,14093884494345342271579),(903,32946327961800135745257476),(911,16174981321),(914,990873288727773268),(930,4169459615996702228553),(945,139104060137645),(959,15237839337042702377063),(972,140199075192976),(981,170161456479557420855497953912440024670214),(982,139652540924057),(1004,13490462873),(1022,1135026411431264342),(1026,1135025867782586480),(1028,139102985273385),(1030,21542428713),(1032,1080980472224153641),(1058,12987016787980898795549),(1060,1531274456545771593),(1061,2150175607069896720337866078683142),(1064,102815948316816),(1066,3416373),(1067,208915598770235),(1068,3449141),(1070,262470492037476332790507159556),(1073,3416405),(1075,101166412267569),(1076,20670013476),(1077,3481957),(1079,20737523748),(1084,16174743721),(1085,3383655),(1086,828759099802067089),(1088,14295695513),(1089,1745049),(1090,3416445),(1091,4612172457769041264672),(1093,15101305045),(1094,2523195),(1095,3514709),(1096,3121461),(1097,17114579007),(1098,563017030879117371),(1099,1441205211435089945),(1100,977391080570536008),(1101,20670013481),(1102,123708011561121),(1103,20669939757),(1104,169328146489385),(1105,869297544097931408),(1106,1860053724232826930),(1107,8389533737),(1108,50583239540741),(1109,4612235522459287830578),(1110,17114579137),(1112,3578997135614855585817),(1114,38387896287284599861051454),(1116,16980082797),(1117,8782476496976976120451132689727494),(1119,55615273684231053514563669),(1120,11806425149668885504025),(1121,12987079838376689066016),(1122,4612235516962065260580),(1123,1715941284600668198),(1124,12752191511),(1125,563003285574426653),(1128,1507351),(1129,3383679),(1130,12986944728738130567197),(1131,1085491218744672408),(1132,314473646569925404647941193808),(1134,35737349423136),(1135,1535780805556273184),(1137,118760611971241),(1140,139102516641949),(1142,14362804376),(1143,2150158270771006118235229424582662),(1144,162147180449284104),(1145,14295695512),(1146,35667481138247558564020294),(1147,14430150840),(1149,9335119974268909715500),(1151,3579051200253343801369),(1152,127556839211161),(1153,21542428708),(1154,127557778612377),(1156,1769665),(1159,14020088513050138288157),(1161,10478313637148908298252),(1162,139104395690157),(1163,118210990375081),(1164,110513268007065),(1165,3416421),(1166,3023205),(1167,4169401049958951788585),(1168,106115489931421),(1169,27985150037),(1170,106114617516182),(1171,23891640365),(1174,4563812388),(1175,17114710209),(1177,127557644656824),(1178,12986944727638283100185),(1180,140200686059670),(1181,1878069770264944708),(1182,208915598639163),(1188,9335137996364538290345),(1190,16979435613),(1192,139102986444973),(1193,139104060186797),(1194,139104395731117),(1195,22884532260),(1196,140200283406486),(1197,391859901724770349),(1198,106115422945430),(1199,140200686117008),(1200,210565000568940),(1201,139102986444957),(1202,139102516682909),(1203,1974441),(1205,16175005897),(1206,13490266265),(1207,139102986395805),(1209,14497161385),(1210,120409141239965),(1213,92369177583640),(1214,13577375657532561612880),(1216,27985420380),(1219,23958274084),(1220,563003285440110633),(1224,1477220814650114065),(1225,12618104422856248696854),(1229,13577312604388260847633),(1230,25994340227052891329839108),(1231,115457101755155197662519358),(1232,1139541012483276844),(1233,132504104607902),(1235,1013430327178879174),(1236,311984466277949301900057903110),(1237,106115490078874),(1239,14429913241),(1240,169328750469161),(1243,132505378914344),(1244,3514649),(1245,8892393607402762928297),(1247,118210252054681),(1248,15101001881),(1249,1843353),(1251,10330613570576129957913),(1252,14429986969),(1253,1556633),(1254,186923151433801),(1255,186922815889481),(1257,1531277205324767261),(1262,14430027929),(1263,1612345297286537254),(1264,46734747705385),(1265,12987016787981905764384),(1266,13134590733973237112868),(1269,2398292924906760044552),(1270,1646745),(1272,14295572633),(1273,14295769241),(1274,13208400242012121129033),(1275,19793356988424),(1277,563017030879117380),(1279,1582186420220897410657437207363590),(1280,106114751766686),(1282,4612194984565083340848),(1283,292753768934744072),(1284,9371995421074818834541),(1285,15101255864),(1287,4612235516961729716306),(1289,195720318197833),(1290,186925231865941),(1292,12618036868861838139465),(1293,47834460659753),(1294,487303126865523005687146563822530865446916),(1295,869298094524965021),(1296,59379332825161),(1299,563009333223645220),(1300,101166882299913),(1303,140202162528440),(1305,12101501001654193168401),(1307,1657386792527208457),(1308,9335047913369357680668),(1309,27489938382870),(1313,162730942472200),(1314,139650392899624),(1315,1711436584387567645),(1316,67626139820082),(1321,9334921800491069710505),(1322,139104395952333),(1324,12618144956902162473030),(1325,12618104424505784590406),(1327,17114579131),(1328,517249969381994379188554927935670475440134),(1329,17114341560),(1330,140200685936793),(1332,1148524020201029792),(1334,17114325136),(1335,106114751733918),(1336,139103053643933),(1337,7248166948),(1338,68726725247012),(1339,12953575568),(1342,995415928669397190),(1345,208915598639149),(1346,186923151450197),(1352,12953551035),(1353,1657456062095818800),(1355,187483712880708),(1357,17114300603),(1358,140200283316381),(1359,106115624067225),(1362,103365905588333),(1364,563017029805318226),(1367,140202565394622),(1368,106115624018070),(1369,968380035106193552),(1370,106114550341789),(1371,869297544769118365),(1372,124829560836994051875938407),(1373,986392784616775837),(1375,12550865071),(1376,1391679362986295346),(1377,2576128491667399616553449010085904),(1379,7248240681),(1380,7121289991998519247008),(1382,1788098381286285318),(1383,869298094726316192),(1384,69824491773988),(1386,563000536660852772),(1387,4612217496515839189062),(1389,186923151433747),(1390,572019281995604009),(1391,2576128492272046993798200480104454),(1392,3394583760616230035526),(1393,1139543211641413805),(1394,195718774595620),(1395,14093884496544566927422),(1398,1860053724232704050),(1400,1914161240856166448),(1403,14093884491596093177915),(1404,1788098381286318086),(1406,8389533755),(1408,1531277205324840989),(1409,1657386792661680173),(1411,62129789337645),(1414,1008892082800304153),(1419,5704851497),(1420,131949784776745),(1421,14295834817),(1422,486432745120645188),(1423,328801260268716040),(1427,35737148137504),(1428,8052388990591368961320375329800196),(1429,8389361749),(1431,35738087718944),(1435,23891640361),(1436,18790686727),(1437,103367511472574634396368969),(1438,40134926139417),(1440,1531277205459083293),(1441,215425143324316050159313223684),(1443,328785315202596889),(1444,1139516820946264224),(1445,1441205211434917905),(1446,977386678698819648),(1448,1900737),(1449,127554892070956),(1450,1556503),(1451,233653804572713),(1452,7583670313),(1453,12544794894093616062493),(1454,119860459012136),(1455,106115489964192),(1456,233651925753892),(1457,169880251342884),(1459,292766414593564697),(1460,9372085521660507684990),(1462,34156213174251582061617188),(1465,1657394489444884528),(1466,186923487027285),(1467,186931808477266),(1468,195720653922340),(1469,14093884496544566927454),(1470,4169401045560301264921),(1472,414377900465791012),(1473,973128469445624129426561712164),(1475,23891353605),(1476,1612353545167495235),(1478,14093884494345543311407),(1479,14093884496544901898271),(1481,1441187618846269481),(1483,139104060399829),(1484,195720653742157),(1485,193520556695584),(1486,1657386792661819437),(1487,186931808493653),(1489,229256563793949),(1492,1441205211435089949),(1494,12987016787981905403921),(1495,1261043632543309841),(1496,2523177),(1497,8523522113),(1498,864785694038827049),(1499,17114710079),(1500,1134990127547465752),(1501,131956026736752),(1504,1387201054407876632),(1505,1148536115231572112),(1506,119860996178004),(1507,16980353237),(1508,1441214007528112169),(1512,56494482003042269768621744773675401220),(1517,1333091880732401669),(1518,196820501061639),(1519,117658549944471),(1520,13208400243661657137222),(1522,1523763),(1526,1441187617638129681),(1529,195718774333445),(1531,68724644716585),(1533,1441205211434975257),(1534,11806353092075116109849),(1535,195721459277892),(1536,1333126515751460900),(1538,4612235516962065260612),(1539,1148549861207662785),(1540,140200685969565),(1542,27808430166968156451012616),(1543,101161915646038),(1544,8265010643660253265948),(1548,195721458720809),(1549,169882935853115),(1550,8389361723),(1551,563017030140862537),(1552,563017031214317609),(1553,4612235519711716933712),(1554,14093884496544365551703),(1555,68727664943140),(1560,31240913386208943694517320504715989772413727457284),(1561,32039744327098153717252100),(1562,195720250761257),(1563,230905965682780),(1566,1616842849465811012),(1567,990910679573168328),(1568,8560253134884189012104),(1570,116559574859860),(1571,50583374045234),(1572,2924580),(1574,3166831055063889969479783024677033544689696772),(1575,20669939717),(1576,435574390970560120042166296027261120413702),(1579,508963388580864073),(1585,187473980850212),(1586,122060220833990),(1589,436884901338488840),(1590,792346913925993517147199242249),(1591,1441205211435089951),(1593,1080992017969324200),(1594,1139531666501050568),(1595,89464679944441726964629529),(1596,29319919473868721944264712),(1599,1261061223924047894),(1602,15101239480),(1604,15101239489),(1608,486439342995816516),(1612,4353854990343801053254),(1613,13577312605487772540976),(1615,119860458913820),(1619,59376648134692),(1620,131957033074761),(1622,16980082781),(1623,1441214009675620369),(1624,1900713),(1625,20669898793),(1626,1646761),(1627,16174997705),(1630,35667481138244808241365040),(1634,3547177),(1635,4259615215139179625607818890244983145778774022),(1637,77077913380520966692995232),(1638,14647043595235762790406),(1640,35667370426242523738980420),(1643,1582216129874555527191914881269764),(1644,1777863),(1646,12987016787982039982112),(1649,23892369516),(1650,208915733127281),(1652,3416100),(1654,11806425167262682259481),(1655,13208440776058034905161),(1656,2523155),(1657,1612358493171146822),(1660,195721459277865),(1662,208915598680155),(1663,4612172460518827106333),(1664,563017031214563376),(1665,111225861386506744732852297),(1668,563017030140878933),(1669,2576145827663652890332513010057222),(1672,517249969199395741771411336494911381028870),(1673,117111478747305),(1675,1769950940862922756),(1677,162730942472230),(1679,1148537216421077176),(1683,20771337609745775615846075549136060422),(1684,103367511472574634396295190),(1685,123708548587689),(1688,869299194036617249),(1689,15637995689),(1691,208915598762029),(1694,127557778972856),(1697,218273728184326),(1698,1612353544697290799),(1699,99136086636484344456749124),(1700,980554900165229981190756499462),(1701,120960776314916),(1703,14497095833),(1705,25390246441303524050518020),(1706,12987079838376621899805),(1708,23891681325),(1709,572019281995628589),(1710,35738289020969),(1711,6896781870461943915561599875039238),(1713,14021056788619290443861),(1714,1711437685778554909),(1715,4612235510914549817373),(1716,1531292598621872157),(1717,28253716516),(1718,139102986395821),(1721,1612358493171146790),(1722,115457101795695840645857311),(1723,195721459277860),(1724,140203907358895),(1725,869298094726381744),(1726,29058621476),(1729,69827377897508),(1730,864785694039261233),(1733,17114292408),(1737,2576168112700828883344689084383282),(1739,1581243),(1740,9335016377732713349272),(1744,37783101313559911037378585),(1745,563009333559468105),(1746,972894627433521260),(1747,12987512183940916576288),(1748,1148548761897353430),(1750,7895891067320796766232),(1751,7248240685),(1752,7583711277),(1755,122610110881976),(1756,140203840487598),(1757,4612235516961394171933),(1758,9408708775686396313757),(1759,36876591321705837538721814),(1760,17114710203),(1763,32039854985041848588976134),(1764,119697676230361337695944770),(1765,1441187617906696224),(1766,139648178249752),(1767,12986944727637813633041),(1769,4685981958111478079561),(1770,132505648308408),(1772,139101174309021),(1774,1139540461855711389),(1777,572019281995890733),(1778,2892085),(1780,8389402709),(1781,13490389161),(1782,311994440469385969397242396678),(1783,103367511432038389123637279),(1784,1607852145100079154),(1785,47834460659748),(1786,1144036915731415198),(1788,1531345375045763140),(1789,10920981434130827100196),(1790,8032626513990533241755717719015430),(1791,27985322029),(1793,12953542825),(1794,436896998315409437),(1796,132505581199544),(1798,63140905975317496875534738511374712838),(1800,111225344864155832655814697),(1801,208915598680141),(1803,229254349103140),(1805,20670013485),(1807,68725986992187),(1808,2793522),(1810,1556649),(1811,123156845821989),(1812,16980222140),(1814,292760366474305561),(1815,812168457568843949980946464772),(1819,1139532216055365696),(1822,11611119674),(1823,594275903767804233058056151084),(1824,8855446054062535483441),(1828,131952670539813),(1830,572025879736934448),(1833,1761433),(1838,139104060186811),(1839,14430052545),(1840,8818106684264380465232),(1841,1062955627482316973),(1842,14429790361),(1843,14430150825),(1846,235846922059784),(1847,1769625),(1848,15571026113),(1849,1769641),(1850,972878685924098150),(1852,328790263340466201),(1853,139102516633757),(1856,1144030862040965161),(1860,12987503176741796053024),(1861,139102516519069),(1862,16980476117),(1863,1144031966519025736),(1866,117659287871532),(1868,1139527264494059564),(1869,1139527259594784796),(1872,571992890763747369),(1873,123157718237248),(1878,1144042406913048616),(1880,72543445284146994075148316),(1882,1008909132478808092),(1884,436884901003075613),(1886,1144053406190772350),(1887,977398777151930452),(1889,64685353525544478472675368),(1893,76169705905361606656303176),(1895,76473265913200372505485376),(1906,1860056473011896379),(1907,8255275044),(1910,1441253042338406429),(1911,139102516773052),(1912,139102516633773),(1914,2523181),(1915,15905284137),(1916,1144017120226426924),(1918,900814489178906668),(1919,195718774292485),(1920,12483289211),(1924,67103352936923744443220052),(1926,93090166099664811329716230),(1927,69827377381421),(1930,6174711827),(1933,1139531665762648237),(1934,139101912662173),(1937,92918934011928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13242b48e5d0f65 0xd3607e8317026a 0x1ecc1a7c22d1011 0x1e041a5858104ee) (w 0x27c0ad82de8697 0xd2c5718281043a 0xc0c22a834d09f6 0x6544e0881b1032)) (q (w 0x205c3c0825b0fda 0x12dc480409f9ca6 0x27e12d809f032b 0x14ac5348d790641) (w 0x96c04f882116a2 0x27e0a6833f13e6 0xb7c16b815b0541 0x56e07e8ee4829b))) (q (q (w 0xf2c4d3846d0049 0x504339433f81fa 0x27da0a0cd370522 0x59453942918266) (w 0x594653434b89b6 0xd7612a8d8a869b 0x8ea1b3cb590009 0x6fc3dc436b81ca)) (q (w 0xdf654d883886f3 0x155a1c1c00d0e99 0x12f41c183eb04ba 0x20e21c9c8390f0e) (w 0x1e1a1d4c01b001a 0x39943c342b18562 0x21f43cc43ab83fa 0x29b412043b784a2)))) (q (q (q (w 0x9441db82170777 0xefe1ed8b5a842f 0x2e2165c2990595 0x2d6c09984150d0a) (w 0x29ba05cc825105a 0xaa616f82d90552 0xb5a1e1c4151269 0xfac25f43c58426)) (q (w 0xf3e1ed85548793 0x2092130c26113c9 0x6c1be43df935e 0x6c363883886fb) (w 0x1a8a078c37d01e2 0xdf620984811276 0x20dc1be844d14bd 0x6c41c80f112de))) (q (q (w 0x206c176836f1036 0xdf42ff87f286fb 0xdf640d80010e9a 0x3c44b78989106d) (w 0x43a685ff0fe6 0x8643d043f39036 0x15e426484e50a72 0xe541d386850e02)) (q (w 0x62c482882505da 0x17fc3f983f30f0e 0x25bc41b841306fa 0x206c000874d01e2) (w 0x27c41c140f18a2a 0x150c0de437d82fa 0x215444288a1159a 0x6fc3d08bfd0c96))))) (q (q (q (q (w 0x201c3f0872d0e9a 0xdf43c38e7b106e 0x220c00d883901e2 0x8b463540f181e2) (w 0x1d341f9c02d037b 0x1fcc07887b91106 0x20e41be87870e3e 0x2d8c43443f78036)) (q (w 0x1e1c3f983f982d6 0x1ee428a818b096e 0x3c61fb881b01e2 0x206c00083330e99) (w 0x3142078c0f107ee 0x434786418b9696 0x2ea446a8dcf0396 0x192c351863b05ca))) (q (q (w 0x10544e989230d16 0xe544f087f28667 0x259c41281950f0e 0x43a68e5304aa) (w 0x2d1c441874c87ef 0x3c43b5813902d6 0xdf43c3871f0fe6 0x6c41c83f71036)) (q (w 0xfde116826681e3 0x2f0a200c2771af5 0x95c0a6440b92be 0x154444783be881b) (w 0x206c11d8639096e 0x259c3c3816b08f2 0x1e1a1dfc71f0ed6 0x1d32207c967167a)))) (q (q (q (w 0xefc3f9840f04b6 0xa9416b82db0246 0x1f3a16dc0f10f9e 0x103a20ec0f1049a) (w 0x1fcc20e874d0266 0xce41fe89aa881f 0x17c441b85811c52 0x1e1c0b580f10f9e)) (q (w 0x1dac16d883912ce 0xb6403f826c85b7 0x1f3c4d182a30426 0xefc20742a381e2) (w 0xa8e3b582db0546 0x5ac513886f1141 0x139420d89670f0e 0x9dc13988370f42))) (q (q (w 0x3c43e7876b0546 0xb6e12d81948547 0x2b3a1dfc2270541 0xff613a822702aa) (w 0x3c43e782a31146 0x10762768ddc881f 0x103c109824f05ad 0xa8c1fe82a104ea)) (q (w 0xb7a109c0f10f9e 0xf12151c2d9077e 0xa8c0aa8ab50542 0x30643c342a384ea) (w 0x30243e743bf92ce 0xc2451943c581e2 0x3724706866100e2 0x7241e2883909c2)))))) (q (q (q (q (q (w 0x1d340168a43031a 0x3f440387e10e5a 0x1aa4336863111a6 0x1c041df87a10b76) (w 0x18e431b886b10b2 0x1e1c0b5822d0466 0xb7a038c56312ce 0x1c4184c15304b6)) (q (w 0xefc3d0821d04fe 0x18dc43580f10f9e 0x84c3dc822d0466 0x1c64b3878702d6) (w 0x20dc038871f0fe5 0x1c607887cf12ca 0x5ac2098c1b0465 0x1ee411689670f0e))) (q (q (w 0x1c6038881b0426 0xefe141841d1e39 0x3c43e78071106e 0x1d34441881a80e3) (w 0x223c4dc89c713a6 0x1c43b582330c72 0x5ac10987b9045a 0x1fca038c9670f0e)) (q (w 0x3c43e780710db2 0x260432588c080e3 0x2322078c7cf0752 0x17ac058829f049e) (w 0x5ac15840b19302 0x15e4383863b0476 0x106c038883509ae 0x1dac0468d6d106e)))) (q (q (q (w 0x365c3e7408d837e 0xac613b85808427 0x1f3c09f8b270751 0x1e84441874d0562) (w 0x5bc10943c5811a 0x1c441a88830e9a 0x2343d083c5106e 0xea433488c0811b)) (q (w 0x84e03888350f9e 0x1c441a8ced0751 0xf144b187ce878b 0x1d3411a88590c9a) (w 0x2343dc822d0116 0x103e456883887fb 0x1aa466e844d08aa 0x20d409982350c72))) (q (q (w 0x27cc3a6441d80e2 0x97425f441d883a 0x84c3a680c11102 0x1c41fe876b083a) (w 0xc4404687b9045a 0x30457e88368183 0x2343dc8071106a 0x30458d87f28183)) (q (w 0x1d345be83828183 0x1daa1c1c071106a 0xe0c597808b0272 0x20e41be878703fa) (w 0x20d406087cf0036 0x30604687b900e2 0x1c441a83ab165d 0xe0c045876b0272))))) (q (q (q (q (w 0xdf6412801b1072 0xdf41c1c9090f9d 0x20941eb808d0f72 0x96448b408d8182) (w 0xb4626f82d08183 0xdf620985431491 0x15141d5c16b15a9 0xdf6209837d1552)) (q (w 0x21603880851069 0x206c1768a97139d 0x20dc4b687f3011a 0x1fcc046881b010a) (w 0x21612e83df12da 0x8b45a0816512ad 0xa043dc876b0f42 0x23440d82b10506))) (q (q (w 0x18dc578859c87fb 0x5946ae823b0516 0x10540da441f83fa 0x35b414287b90ed6) (w 0xff43e7841f0f42 0x20d42be85810992 0x23440d839500e2 0x16020dac0850f0e)) (q (w 0x3f40da802507fa 0x6d6042878708f2 0x6d41fec25507bd 0x34242a183aa836b) (w 0x6d441b841307fa 0x23440d80850f0e 0x6d61278a1e810b 0xb7c16c821b0541)))) (q (q (q (w 0x234042808e8437 0x2360728b78810b 0x23e12880350775 0x24f21d5c1fd05c9) (w 0xa36147828d1a4e 0x23ba0f2c13903c9 0xe4a046c5b1011a 0x5ac051439382d6)) (q (w 0xed21fec7870777 0xa3c0c5441f810a 0x18ec5e48cf10466 0x24f20c5c22d0ca6) (w 0x7f428544258826 0x109e03888350f9e 0x155221dc1510f41 0x109c3dc8959017e))) (q (q (w 0x23c3c3801d04aa 0x2fe07e8479004a 0xfac06381230c85 0x62c3838424884f) (w 0x4e43b581510f72 0xdd416887a10c32 0x1cb40fe84270fe6 0x20d404288070fc2)) (q (w 0x104c05f825500e2 0x137c21d418b8f9e 0x21421285790f72 0xb462098071106a) (w 0xb4438086851091 0x1dac1ee8825072a 0x18640918139018e 0x104c05f8255010a))))))) (q (q (q (q (q (q (w 0x31e03888350f9e 0x544168cc1d0f71 0x31c6c28413010a 0x792063c071106a) (w 0x20d4063876b02c2 0x31e3e7841300e2 0x1fcc21381e10075 0x104c0c58787018e)) (q (w 0x1f3c0388835010a 0x1daa01dc0bf04aa 0x1f8439682850666 0x246c0ec40bf900e) (w 0x1e846c285250dba 0x13243f98375017e 0x15542c0857d07d6 0x1f3c12a803b106e))) (q (q (w 0x20e201dc071106a 0x26bc412830714ca 0x1e1a05fc03b04b6 0x120a05fc0bf06fa) (w 0x113428981dd1a62 0x20e4155859f125e 0x2d0434286a504de 0x1c441a8375082a)) (q (w 0x1dac6ec84be818f 0xfac3f98071018e 0x96c1ef85530aaa 0xee05f88370076) (w 0xec40d83e50769 0x41c1403b810a 0xec3a6841f1036 0xc7c0048bd0817f)))) (q (q (q (w 0x1cb417684a10936 0x1e1a063c8070fc2 0xdd40634151962e 0x20d441283db0fe6) (w 0x21ac33680bf00e2 0x18e44478b750c6e 0x1f3c15887b9111a 0x31e01d874d0002)) (q (w 0x31c70289630ed5 0x1f3c15887b9045a 0x31e01d874d0002 0x1dac0b0c16b0521) (w 0xec3a6802d12ca 0x31c40d83e30fe6 0x19ac121418b817e 0xf140fe88390c9e))) (q (q (w 0x20d40c587cf0036 0x1fcc01d874d00e2 0x2fc063881b07c6 0x1fcc20e87248317) (w 0x1dac15887b9045a 0x62c1d487cf12ca 0x31c40d80bf07c6 0x2fe01d874d010a)) (q (w 0x31e41a84d707f9 0x101c09e812b1a15 0x11541378cdd082e 0x234c61287050d52) (w 0xee2095c55d0df6 0x20dc6f4881b010a 0xa84134418b817e 0x21413a80f902aa))))) (q (q (q (q (w 0x2aec1aa833881f3 0xa7c13a80f90316 0x106c09980b081f3 0x2fc41b80f90ed6) (w 0xea2058c03b0e9a 0x20dc05887cf1632 0xec3a68071017e 0xf143d589028163)) (q (w 0x201c3f0872d0752 0xec3a68071106a 0x20dc05887b90ac6 0x298443440f9817e) (w 0x158c42a888519e2 0x1c461088348317 0x2c43dc8563045a 0x36f20eec0bf106e))) (q (q (w 0x5c441c87a104fe 0x1dac53981e10256 0x1cb41ba82491a02 0x1d346f487250fc2) (w 0x96411680850076 0x3e43e781dd0f0e 0x1ee42b185f309ae 0x20dc03888350162)) (q (w 0x344c3f9403b817e 0x7743c382590076 0x37a440d80f90f9e 0x31a01dc0bf106e) (w 0x2161f18559097a 0x3982058c27f0369 0x20e444f8da90a86 0x15e4383812b0c76)))) (q (q (q (w 0x10bc05887a109be 0xec20187e10e5a 0xdd447b8479104a 0x37a440d80850fe6) (w 0x278a05fc071106a 0x1dac09989810d46 0x20d404287f3017e 0x206c01d840300e2)) (q (w 0x3c441a40bf9bd2 0x3c601d840300e2 0x2140fe86190fe5 0x100c03888350752) (w 0x4fc6f4881b0076 0xea042c0bf0f9e 0x2fe042883700be 0x11341e780b9081d))) (q (q (w 0x1a8c4f184850fe6 0x11e400089230f9e 0xec2018071106a 0x2e605f876b0266) (w 0x20dc05c8bc71035 0x38b2042c03b010a 0x84c0fe87f30726 0x110c3b5801b0752)) (q (w 0x20d43e780011036 0x21205cc03b00e2 0xde205cc0b9049e 0xf143d0864b0316) (w 0x1cb43e7816f0752 0x1c441a88070fc2 0x3e612c80c6817f 0x2e441b8071017e)))))) (q (q (q (q (q (w 0x3e407840bf810a 0x2e441b80bf0ed6 0x2852042c08500e2 0x1adc24e40b9911e) (w 0x3c66038338817f 0xec038835709e9 0x85473140f98ade 0x12ec41a40f981f2)) (q (w 0x219c502412b80e2 0x4ac1c987f306ea 0x20d401d840309ae 0x942c387cf00e2) (w 0x3f4042874d08f2 0x23c012412b81f2 0x2143a6847901f2 0x9443a6408f81fa))) (q (q (w 0x23e047812b010a 0x1e8426f85e50af1 0x100c0388835011e 0xec20182d10076) (w 0x20dc5e3803a811f 0x257c52940f9811e 0xbc0318caf0f9e 0x1e8441c85a90b8a)) (q (w 0x12846ac826f0012 0x1a14329886b0d4a 0xe9c606868b0d0e 0x1fcc78a837505da) (w 0x9741ef896d072a 0x1c441a87e10e5a 0x2143a6803b0806 0x206c047883702fa)))) (q (q (q (w 0xf242aa400981f2 0x1d34017c2550aa6 0x260048071010a 0x1ee201dc22d1c41) (w 0x20b45058d990186 0x5440048259181e 0xf9c48440718fe6 0x1c6004882d00e2)) (q (w 0x20b40388c891035 0x31dc41a40718012 0x18dc09185bb0352 0x24416823b13ee) (w 0x1fcc0b5874d005a 0x20e407083e1086a 0x41d4801b1036 0x2441680710f9e))) (q (q (w 0x55c0d440718e9a 0x1c441b80c70156 0x440d83e102fa 0x20e4004882d0e9a) (w 0x3702042c7cf0036 0x193c3dc866b1526 0x7f409888c1165e 0x6a404288350ed6)) (q (w 0xf8441c849706de 0x206c004882d0036 0x2163a687cf0002 0x1d340fe816b1c59) (w 0xf459e87f2811f 0x294187808f106a 0x6c41c817d0ed6 0x1d343e780011036))))) (q (q (q (q (w 0x2140918009105a 0x23c0ab80aa811f 0x20e4004882d010a 0x20dc06387cf0036) (w 0x206c445817d00e2 0x2441687cf0002 0x322441640858e9a 0x216042808f8012)) (q (w 0x206c58b88d70fe5 0x5f4004882d010a 0x1c458c8836810b 0xf6473a4085810a) (w 0xbb44e7882517fe 0x18e431b888f10d6 0x20b469587f3111a 0xea43e782590012))) (q (q (w 0x20dc04287870e9a 0x321440d40a580e2 0x20b455b87b9014a 0xea43e782590012) (w 0x2ae04287870e9a 0x135c0b8822305b9 0x15dc14f8abf113a 0x1c0411a823b0a86)) (q (w 0x273434586850c76 0x206c05284210f72 0x1fcc055876b011e 0xea43e78d2b04b2) (w 0x1c441b80850f0e 0x1c63a68009105a 0x1c2042c63b1c35 0x26004882d1386)))) (q (q (q (w 0x1c62cf829504d9 0x53416c82210541 0x17ca047c25704ee 0xb3c12340a58d6a) (w 0x5c413040ab94de 0xbb42098c908187 0x31c2a089fa818f 0x31e20982ed09ae)) (q (w 0x3862a18545141d 0x216444787011ac5 0x108407082390c72 0x11645c7848481c3) (w 0x5e00b899c81f3 0x311a095c4d71039 0x115418541518842 0x5be10a81b882af))) (q (q (w 0x86c0a6814b1401 0x11546328826829b 0x34cc1e8418b889a 0x23420d4c3d71a7a) (w 0x142409a41b984b2 0x20f209ac569052e 0x1f443a7801b001a 0x7760be825904ba)) (q (w 0x2ae4004421391ee 0x8e638f882e8443 0xb431b85bb1485 0x91e0f782439966) (w 0x1b411c879f0fe2 0x20cc441874b001a 0x9bc5ac811684df 0x1e7c441874b0f9a)))))))) (q (q (q (q (q (q (q (w 0x1c2137c8331de2 0x39ec13782a504ee 0x356441740719066 0xd0c004426f92ce) (w 0x1fc41378785186a 0x21ac484813707c6 0x1cac401889f0c6e 0x22b4226822d0746)) (q (w 0x45c0698008852b 0x1d2c3cf82950f9a 0x20c44418071035a 0x19462641179066) (w 0xb0c0c88bdb02ee 0x2c347208dfb01da 0x193420182810f9a 0x15f42bf85bd0b76))) (q (q (w 0x136431c863710b2 0x3bc0b582350992 0x242a884bd0f0a 0x200c1f182390e3e) (w 0x1d2c0d3822d0e56 0x6b474587691106 0xb4118423980e2 0x2ba14acb0d0fe2)) (q (w 0xa5400640af8502 0x3a2c11c80af0f9a 0x1d2c03881ad022e 0x1c641888331106) (w 0x200c19d81371211 0x37fc35e40af8e56 0xac41a781ac822f 0x8e600d87cd178e)))) (q (q (q (w 0x386c31b886b04dd 0x25443cf82b1035a 0x1f3411c8785178e 0x1c641880710036) (w 0x5c43ec8b810fe1 0x96c4d78823072a 0xe9c0ad86808473 0x26bc411839505da)) (q (w 0x96c140814d035a 0x9be20182390f3e 0x9be13787d90fe1 0x1604140895b0f3d) (w 0x6b411687d90fe2 0x26bc411826f0562 0x389c496426f84b6 0x6b411685810502))) (q (q (w 0x1e7a14ac2ed0562 0x1284264817112a6 0xebc343886b1426 0x1f3417682950806) (w 0xa5e25e8b50852b 0xe546cc8ad10359 0x5ac40c83cf1046 0x1fc475182970f0a)) (q (w 0x20643e6826f052a 0x8b41a5882e84df 0xa040d680570f3e 0x19bc04e878507da) (w 0x1f3475186d71212 0x20c4038826f1066 0x1f347518a2e852b 0x1c41378833052a))))) (q (q (q (q (w 0x38a407842959062 0x3c614089150b02 0x132411689870935 0x100c158857d035a) (w 0x1fc417681710472 0x1e7c12d855507d6 0x9bc419829501e2 0x1c440c88310f9a)) (q (w 0xd6c37e868081e3 0x1fc44118303139e 0x9744b689af0012 0xbb44f687f08473) (w 0x21ac0b5874b0942 0x40b5823b0c6e 0x20cc3a582390f0a 0x3f407880310002))) (q (q (w 0x160a018c0711032 0x1c61418ddd14e2 0xb6416f822714ed 0x9dc20640f1849a) (w 0xb5c15383208473 0x2ec492426f81e2 0x29b205dc2570642 0x1fa12bc59d0a62)) (q (w 0xa7c4d582d9041e 0x1fe12582770802 0x9be137814b1345 0x20cc14ac17d0019) (w 0xbb4374429f8036 0xb466cb87b6859f 0xc2e3cf81f50061 0xc2a199cdc717fd)))) (q (q (q (w 0x17cc4174343837e 0x544411434b8062 0xd3e12e887882a3 0x223442c87010695) (w 0xd3c01887b70ac6 0x946c5829f0e96 0x3f415f829f0e96 0xa7e14f874b04a2)) (q (w 0x248216ac24b05a9 0xc2c14f87cd04fe 0x85412c8ac88697 0xa7c3e6830b04e6) (w 0xd2c10a805300ee 0xa7c3e6827302de 0xf6c0a840538616 0x12f468985591032))) (q (q (w 0x9641a587690062 0x1edc116829f0f9a 0x2f84199407780a6 0xe6c1ce887b10d6) (w 0x223427486310c6e 0x21e4004882f0606 0x1f3412c88030e56 0x1edc07e8031053e)) (q (w 0x54603b87f100a6 0x1084176803b075d 0x54441188f71032 0x1edc1a587690062) (w 0xa7c3e6825900a6 0xc8a01dc0770fe2 0x12cc256867303aa 0x2cac018405397c2)))))) (q (q (q (q (q (w 0x1de40c80310842 0x1f3460881b50ed1 0x1dc40c874b0002 0xc220a8c30b034e) (w 0xc2c0d3821d1822 0xfe43f8416f8ed2 0x95401d8785032a 0x65454e87b6832b)) (q (w 0xc2c07e816f004a 0x54403b87691032 0x5461a187b680ef 0x20bc01d8c210f09) (w 0xc4116856300ee 0xb420a8c15102df 0x2ecc3e6819582de 0x37b429041b59032))) (q (q (w 0x1c0c329866b058a 0x15e403981270e0e 0x1cac26b8a05110e 0xc40da816f1006) (w 0x20bc0ca87cd1c82 0x1da2039c03b00ee 0x3ad2039c07302a2 0x1edc18580730842)) (q (w 0x1ce40c803102de 0xec3c288a70061 0x20bc38f80728063 0x110458640778062) (w 0x9ac1e88091015a 0xcec3e68823026e 0x220c3a580af005a 0x26e443584a105ce)))) (q (q (q (w 0x5ac11d86390c6e 0x1cc1d188030e56 0x1fc401d87850062 0xc60048077061a) (w 0x35d201dc2730299 0x3b3c18a407389f2 0x1e6171807880ef 0x110c2c289750409)) (q (w 0x37e1b380de815f 0x49e0028973043d 0x1ddc09386bf0f95 0xc43ea831506ce) (w 0xf5c05987c2824f 0x1e44059c12707c6 0x143ea803100ee 0x2cc3ea4077862a))) (q (q (w 0x2ce0188005062a 0xc4059807901e5 0xc543ea80fd004a 0x37c3c8407780ee) (w 0xc5403b827d015e 0x2203bc56f000a 0x8d431888d316f6 0x11540028569045a)) (q (w 0x88431840798f96 0x15a403c83d7046a 0xc5403b81ad045a 0x1de01887d5000a) (w 0x1f0a03cc1711b05 0x344c00488f704f2 0xc543bb800504a6 0x1445387d50062))))) (q (q (q (q (w 0x20fa03bc0770fa6 0x34c0d640af914e 0x2bc7458e7b0f4e 0x5ac0fe8e2d0ee2) (w 0xf8c41e85511d5a 0x2ce00d83110e3e 0x191c3d381bd1c79 0x5ac0168a070ee2)) (q (w 0x1d4c05987f9027e 0xc407e8025053a 0x3be206fc0770036 0x66c05140f389ca) (w 0x1dc00d883f01e6 0x9244b3883c81e7 0xbac43d8052824f 0xdd42f98b1d0df6))) (q (q (w 0x259c2a9883d1412 0x3cc0d6856304a6 0x20fc56b81270ee2 0xc0c3c687e71026) (w 0x2cc3fc80df021e 0x3f4012829d0ea6 0x3ce03b801b0062 0x21ac52d88450119)) (q (w 0x25c04a868d0d52 0x18e431b820103da 0x22345978a3b0c62 0x36c43d38e8b0ee2) (w 0x1ccc40980fd045a 0x49e181813f0fce 0x4de7148b690b01 0x1dc425187a704f6)))) (q (q (q (w 0x20f409381ad1cf6 0x6c087878d12ce 0x2cc3fc80df01e6 0x3f4012829d0ea6) (w 0x9603b801b0062 0x1de1b884170915 0x20f2012c0250011 0x226c3c540b3914e)) (q (w 0xd9425640df8f7a 0x1c7c3ca40f386c2 0x3ca093c7a30f36 0x3f4318814d90f6) (w 0x1d8409c87c482a3 0x8b40d6896f0562 0x2e6c2018151046a 0x203c1b1835f0902))) (q (q (w 0x21ec07e80f282a3 0x202a0a8c1510d42 0xc5c47a877d0d3a 0xf8421a857d0992) (w 0xd7c07e81510062 0x546407836506c2 0xb418e814d0cc9 0x5be1b0835f029b)) (q (w 0x1f1400089dd0e85 0x5343a14195861a 0x3f43f481951392 0x1d0a0cac36106be) (w 0x397c3e280011cde 0x3ca0cac19507b6 0x6541bb86930c52 0x33420cac36301fa))))))) (q (q (q (q (q (q (w 0xd941b0835f05da 0x5443fd80fd0fd2 0x45a887c48337 0x66c25e896d0e86) (w 0x5443fd81950efa 0x5ce0b98c8482a3 0xf601e88a71015 0xc3c01e816f0fd1)) (q (w 0x204c006829502e6 0x1f14000801b0ff6 0x24243a1815101fa 0x223455b81ac807b) (w 0x108431d82590ec2 0x1f1464c86970efa 0x1fa40008a1902de 0xf841f387ff0ff6))) (q (q (w 0xd8c1b080fd07b2 0xf63a1803d02a2 0x23d20b7c2590aa5 0x12e40b9c80b09ae) (w 0x5bc1b2836106be 0xf6c2ac419581fa 0x3f42098c990ffe 0x24ca0cdc36306c2)) (q (w 0x135c18b41b5849e 0xd941b084b71016 0x1fec127819a837b 0x1df401881bd036a) (w 0x66e0a8803d032a 0x1df40cd814d0fd1 0xd841af80fd032a 0x31e20a6c74302a2)))) (q (q (q (w 0xd8c1b0835f005a 0x6f41f18550832b 0x343fd81950fd2 0x1f140128001027e) (w 0x1d0c01e8031029a 0xd740d6402582a2 0x1b1431d889b007b 0x53601280fd01e6)) (q (w 0xc420983950b71 0xf741f487fb0ffe 0xd8c1b0835f07ca 0x21a401d81ac832b) (w 0x1b14272863b0f2e 0x96c079831702d6 0x534409801b0f8a 0x5441b2836101fa))) (q (q (w 0x6542ac40f3804a 0x9740a880fd0972 0x5cc01280f30efa 0xd941b0835f01fa) (w 0xc2012c00902a2 0x56401840f387ce 0x5461f08030829b 0xc20acc3d90061)) (q (w 0x10d4018417387d2 0x66e21b8030832b 0xc20dac4390061 0xe1c01841bd8866) (w 0x87e2338030840b 0xc2110c4650061 0xe2c018426b88d6 0xa7e1c6803084f3))))) (q (q (q (q (w 0xc2168c3910061 0x57401842e387a6 0xc26246803082bb 0xc2185c4290061) (w 0x53c018430f8856 0x57e0af8030829f 0xc218ac4970061 0x12440184323891e)) (q (w 0xc624a80308667 0x11d219dc47908e5 0x11e41f6434388f2 0xd560ca8a388697) (w 0x29a2154c24b0551 0x136c0ec435b849e 0xd7e2a68b3a83b3 0x13a137c24d04dd))) (q (q (w 0x64305404f8a9a 0x41e2b4810686c3 0x2fa0e8c56903a1 0x153409a40bf89ae) (w 0xd8e2a686b0826b 0x452122c54d0489 0xc3c19c4115804a 0xd921b3c1b506cb)) (q (w 0xeca1b2c5811c52 0x5642aa437799c6 0xccc040832286f3 0x8140de83228103) (w 0x8161fd83b0837b 0xcce39c80010f21 0x3c21bec46d0e91 0x7cc12140f184de)))) (q (q (q (w 0x9be16983148487 0x16c2169c0251351 0x943394383804a 0xe2e01285be870f) (w 0x175202cc02500b1 0x942ec438d804a 0xe4e01285b48723 0x19c2198c0250661)) (q (w 0x942d343a9804a 0xed60128b828767 0x2d0a1dcc02511dd 0x9461843c5804a) (w 0xf4e0128c328793 0x331a1ecc02519ad 0x9468843df804a 0xf9e0128dc687c3))) (q (q (w 0x37f21f4c0251b91 0x944ff43ed804a 0xff60128d5e87f3 0x22ea200c0251439) (w 0x9406c440d804a 0x103e0128f0c81b3 0x217220ec0250bd1 0x9412f441f804a)) (q (w 0x7ae01281ea84bf 0x502174c02505d1 0x940bd4141804a 0x5a6012816882f7) (w 0x232146c0250519 0x94029408d804a 0x9601281c480a7 0x15420e2c1730aa9)))))) (q (q (q (q (q (w 0x196c1c3442782a2 0x544484442985ee 0x10be48487d48857 0x25940a882910ee1) (w 0xb40b287d5085e 0x91c41e871f0ff2 0x91e41e871f0ff2 0x3a043ea86d90ff1)) (q (w 0x20f40548247053a 0x2860508342848f 0x1f22187c30f1789 0x57c150442f9b2e) (w 0x86e139821b05ae 0xa3c1d980d704c9 0x2c0ce80d900ca 0x6c40db84a50652))) (q (q (w 0x16ec312886b1486 0x8b431886370c7a 0x2e0b58ee71136 0x2252032c21f0b3d) (w 0x6d418740d78ac6 0x1840af835a833b 0x35e4456826b1346 0xc845a38746836b)) (q (w 0x35e40b5835b0246 0x1fb425c8781043a 0x14ac53442a1896e 0x29a40918b46861f) (w 0x1e6c205822702ce 0x1e0425b87ed0542 0x1552113cd790972 0x6d43a382270696)))) (q (q (q (w 0xa2c66541b5896e 0x35e40da8321013e 0x13a0dac24f0a2a 0x6d42a9404f8c76) (w 0xf1473641b5849e 0xbc431c8177025e 0x2c7c11d832d13ee 0xb43ed830302d6)) (q (w 0x15540b08158825f 0x1d1c016812f102e 0x18dc43580f4825f 0x1ecc40f879b1362) (w 0x1d94151828304fe 0x6ac36a40f5825e 0x18dc31e85bb04c6 0x1e6c4d880ef0c62))) (q (q (w 0x6ae116802d143e 0x15a40d5812f0ec9 0x1fb407a842f0f66 0x1d1c0da8821057e) (w 0x311207ac9b70db2 0x4bc3f641ab8a2a 0x6ac3c08553096e 0xb640a389a2825f)) (q (w 0x139440f828305ae 0x8b4058879b01de 0x4bc3b282a30f66 0x3d40d587810516) (w 0x242405e8ab081eb 0x145404f828b05ba 0x2a7c4d140bd81ea 0x145404f828b017a))))) (q (q (q (q (w 0x27e127800901ea 0x2205ec20d0a69 0x87c1e540f58efe 0x51e31783b8825f) (w 0x167a0d5c2191375 0x31ba0dac2bd04d6 0x34420f4219851e 0x57c15440cd819a)) (q (w 0x75c169415f94ee 0x98e56e8008844f 0xa3e25e80f30ab1 0xf2a150c32b1cb9) (w 0x15f2194c21f02b2 0x65463a432b832a 0xece008823a86b7 0x1efa205c0c71d59))) (q (q (w 0x1e9c2c0827d1b5e 0x10be26484ef033e 0xa74219c7ad1cdd 0x67c2be44358faa) (w 0x146c2bf419f885e 0x3ab40b7442f907e 0xc44217816f8f1a 0x8b46d88246885f)) (q (w 0x9dc14087bf0f4e 0xc440b7883f085e 0x2fc05c88c4848f 0x2e6209816b09ae) (w 0x23142a189571429 0x91c3fc40bf8826 0x10de0a8835a885f 0x10e61ca830315c1)))) (q (q (q (w 0x136c36e891b124d 0xcfc050443b8dd6 0x10f643d8052867f 0x8cc2508ccd0049) (w 0x134442a891b110a 0xc4421b40258146 0x29bc16b4437907e 0x92c154815f029e)) (q (w 0xac0fd8a4282bf 0x11060ae82dc8057 0x167a107c20f0641 0x2be40a0444594da) (w 0xd0418c4141910a 0xb8c0974345868a 0xb8e0728d48825f 0xd1a224cd29104d))) (q (q (w 0x9440c980bb006a 0x64e1fd833a806b 0x116e26b841b0af1 0x117640e8765103e) (w 0xd205dc20f0175 0x2ec15482510156 0x2ae1f58898806b 0x2c7205dceb10ee1)) (q (w 0x1e62154c2eb09ce 0x20aa112c3b7044a 0xede01a87cb0036 0xeda230c1731cdd) (w 0x5e43da4217842e 0xedc10b879d1b16 0x8941db421784a2 0x126a10bc217104e))))))))) (q (q (q (q (q (q (q (q (w 0x29626b8563014a 0x85a112ce65042d 0x24745ce4217937e 0x6b2128c4db093a) (w 0x21436243b782f2 0x255c5a0446393be 0x18dc435849a88cb 0x11a62728dba88cf)) (q (w 0x24b2235c0850d71 0x231c672447382e2 0x11e666286b888eb 0x11f600d82950f4d) (w 0x38fc0cc81510f35 0x6663ca87a30f3a 0x56447b81c30f35 0x1e8c25e87950332))) (q (q (w 0x9644b385530aaa 0xc0c52d80528333 0xbac73381510f3a 0x21ac509849b0f36) (w 0x18dc3ca868d10f6 0x8d425e87a30c62 0x8b42a988790aaa 0x1e4413b82590f1e)) (q (w 0x13243c9873908fa 0x146c3b9800901fa 0x120e4a68b1c80a7 0xe541ba87a515c2) (w 0x1e740b980c70606 0x21e44d785550f46 0x27c43cd8efd04ba 0x1236004896d0f2a)))) (q (q (q (w 0x1ce2247c8830e71 0x177c52c449188c2 0x1e543ce83031d2a 0x12b423d8c3c8927) (w 0x11342cd84fb19a2 0x1e9c77e85df1432 0x1e5474a83030926 0x1e741ca8e6f07d6)) (q (w 0x12440048255135e 0x1e6c39c848d0ee6 0xd5c27b447b891e 0xcaa158c2b11cba) (w 0x1e6c23e87730a36 0x1e4423d80a90666 0x123645387a486af 0x1e4423d847d0ee6))) (q (q (w 0x66c1d8435786ae 0x2c7c3ab848f85ce 0x1e741818609140e 0x12dc016830d0652) (w 0xd5c3d181270012 0x1e9c3b981510aa2 0xccc00d847d0f36 0xd5e23d80a90f22)) (q (w 0x1246534852b0aa5 0x1e6a249cb5106ad 0x12dc3ca8b170856 0x12563d183570926) (w 0x12543b984b90925 0x9642ad44938f46 0x125e1278356892b 0xe540798a210f29))))) (q (q (q (q (w 0x5643ce81510f36 0x155424984d7093f 0x24241ab4493892e 0x127e264849f092f) (w 0x39743c780470af9 0x1e743cd8395093e 0xd5c24b815902a2 0x3a221abc4930f4a)) (q (w 0x14c31c857d0d52 0x22b43378235089a 0x4cc11681990f4e 0x1d5c3c7879506ea) (w 0x376403f84bd0f46 0x11ec054800912ce 0x93c15f8b5306ae 0x1e74542879a8333))) (q (q (w 0x100c1e783e3111e 0x8ec2be87950c72 0x1e9c3378053168e 0x1824484824f0152) (w 0xd5c09981990ee6 0x230c3ce449388f6 0x18e420183cf0d52 0x2d1c11d857d0f2a)) (q (w 0xd5c09980a900a6 0x1dcc12785c708f6 0x124c28a81990c12 0x2d1c3ca44938eae) (w 0x4cc24987a3096e 0xafc5a983570eae 0x11ec0cc87730c12 0x2c5c4b2879a8927)))) (q (q (q (w 0x125e24981990ee6 0x1e6c3c783950989 0xf3c1f1879d1b32 0x19bc3d384970f2a) (w 0x66430484930506 0x2a407e824f1212 0x14c2be419988f6 0x14e3ab88e90886)) (q (w 0x1e6c0168609140e 0x11f43b980a90666 0x124e23d81990f22 0x2ed43048e2d00a5) (w 0x1e6c3b98493024e 0x6643c8833308fa 0x1234029c47b0152 0x11ec23e8773024f))) (q (q (w 0xf4c04a8dbe8333 0x1b043c780e50ac6 0x1d5c1c38ab70146 0x1e4c38e824915ae) (w 0xbc474a88f509fa 0x1e741818b1d05d6 0x241ba825911ee 0x6643c880c70f36)) (q (w 0x1e9426b81270ee6 0x25623d835700a6 0x1e5425e819916a5 0x2e41ab4127812a) (w 0x14c3d281270ee6 0x2e458d879a8173 0x2543ca81990f22 0x2d401285ea812b)))))) (q (q (q (q (q (w 0x1e4409f8bf70c12 0xf44127802d0122 0x1e5425c830d0ee6 0x32dc47b83d70aa2) (w 0xd5c23d87930e3a 0x2543d180530f4a 0x1e4409f89f6816b 0xd5c23d802d02d6)) (q (w 0x36fc26883d28173 0x1e3c2b1822d01de 0xbc417580b91b2e 0x3f438e8303163e) (w 0x11ec01680530f4a 0x1e543ce800902d6 0x12e45a94053816a 0x1e8c23d847d024f))) (q (q (w 0x1c7c3d14199812a 0x1dcc0298249812a 0x2e43ca40538332 0x2e60cc87730492) (w 0x8fc1e2806314ed 0xcb458f817705e2 0x93c00486090606 0xb402980910172)) (q (w 0x6643b982490f2a 0x11ec05a879d0f26 0xd2c48440538f36 0x12dc77e86f6816b) (w 0xccc04a87a316a2 0x2e623d80530152 0x405c81270ee5 0x11ec04a87a300a6)))) (q (q (q (w 0x256280800880a7 0x127411783b30e1d 0x15f205cc2330942 0x1d41fc4127887e) (w 0x148428f81cb00eb 0x2e2124c6410333 0x53416f40b99236 0x148403a851e829b)) (q (w 0x157c2b0838680eb 0x23e107808e8667 0x83e1ba8de30011 0x121abce030f7d) (w 0xa0c13e87a902f2 0x1f221d9c05311d2 0xa840d6447b9bb2 0xa0c5ab86371362))) (q (q (w 0x1f24029809f103a 0xa861d9847b0f02 0x15521d9c0ef0ef5 0x7742a9447b87c6) (w 0x114c1d4447d8f12 0x2b7c28680330da2 0x2f7425984ad03aa 0x71e0eb81c683ab)) (q (w 0x114e1cc8397083d 0xee2228c4510dfd 0xd7c1e3839b012e 0x70471743c78606) (w 0xfd41af41c18702 0xe06346839b114a 0xe6e13982810f79 0x155412381370695))))) (q (q (q (q (w 0x19bc3a9815f0ade 0x20821a5c0350496 0x223c0b788f713a6 0x57c0be82350c72) (w 0x37643b8834b045a 0x380c125866f0f7e 0xc1433082e882df 0x33cc2288c2500ea)) (q (w 0x13842b48501171a 0x160211ac54917ba 0x25403a424b86d2 0x234c3358107171a) (w 0x339437d87030c7a 0xd2e0a88554812b 0xfd617682f30801 0x123612c8deb0ebd))) (q (q (w 0x1d1410a82811549 0x23dc6f1876500a6 0x96428a80bb06ea 0x2428085870622) (w 0x1d94140824a8927 0x176c6ac839500a6 0x3f467786bd1236 0x125c1bc8766892f)) (q (w 0x8b412c85690926 0x2bf43b7848d0012 0xbb42418438891b 0xa0402944838606) (w 0x132426d857f0927 0xa046d88052892f 0x38a46038c9e893f 0x12343b8849f0b02)))) (q (q (q (w 0x14541168afd0ede 0x128e2808074891b 0x12962b18171184d 0xd0a11acd030469) (w 0x31941eb811f040a 0x13f40b4882b0352 0xc343fc83751846 0xfd411a88211a26)) (q (w 0x19ac5ee849b05ce 0x234c57688a50d66 0x1c04381817510f6 0x8b442b80c50df6) (w 0xafc13f814d01fa 0x14c10a84d70ac6 0x3160be8259094a 0x6a46328a7d0141))) (q (q (w 0x13f41d881691056 0xdd43a98c2307ca 0x1fe418682e71b42 0x441fa88211a26) (w 0x126c37d887b184e 0x17cc38086b30342 0x20841a5873309ae 0x3f411688a507ea)) (q (w 0x21ec24682590e66 0x126c00881a10df6 0x135c2f987010d66 0x462b180c5184e) (w 0x2e345ee829900e9 0x4428085490b1e 0x1c0c43d88d30cd6 0x5f425285f30df6))))))) (q (q (q (q (q (q (w 0x4626b8563057e 0x1672050c6610705 0x316288853703b6 0x5a620d8139110d) (w 0x136c102c76300a5 0x7c5fe42358992 0x21e04383a0803f 0x16c0a5811f007d)) (q (w 0x9ce13980528297 0x2214cc95100a5 0x10fc52a43a198ae 0x2060408444894b) (w 0x14a185c2210616 0xaf42cf421d843a 0x351442583c6888b 0xf1e2a6830317c2))) (q (q (w 0x298a253c11f1271 0x1bc450c44a9849e 0x1534181868d10f6 0x12ee20985708963) (w 0x14a262c0b10541 0x2d2402944c78162 0x13560ac8550899b 0x15a419886450535)) (q (w 0x2dec22881c70212 0x21ec280899f05f6 0x37ba14dc45511a6 0x3fc24442fb88ae) (w 0x3439b448988ae 0x13a66998d3c89bb 0x1d22008c0110011 0x31c3a08917060e)))) (q (q (q (w 0x3812275cf2304b2 0xd447644f5845a 0x13e646f8b4089ef 0x23ca27ec4d307a5) (w 0x2a400d87d3049e 0x1d2400088168a07 0xc4405583e30a13 0x158c576828c8a17)) (q (w 0x34dc146450d81fa 0x21643128701034a 0xc003823b0c6e 0x8c1464003802a) (w 0x3f44348563045a 0xcbc1ec81a4800f 0xb4a011c38d0c3a 0x4b400a8d37000e))) (q (q (w 0xb4a003c2c5059a 0xb1431b88690036 0xb34096801502ca 0x1a0d2cb4b03de) (w 0x8cc42c87010036 0x187400180230d82 0x6941c683830c4a 0x2d2c16282e502ca)) (q (w 0x540f782cd025a 0x5942dd81888007 0x8e31b8cb2802b 0x7bc16281d3002a) (w 0x3a844488006802b 0x7bc00a800310d2 0xb4a001cb4b02ca 0x59400181870032))))) (q (q (q (q (w 0xb1430d863b1362 0x194c166812d1696 0x306c434400383de 0x20f400d8004800f) (w 0x61e04f881c802b 0x62629281cd0a3d 0x17e431e81a307ed 0x1024068856d01d2)) (q (w 0x16602c83b90c3e 0xbbc1e58dad03a9 0x1d040048dcf061a 0xd0422d874f12d6) (w 0x1aa433b85790916 0x1944226887b110a 0x2ea40b186490c96 0x58e20d81390e7e))) (q (q (w 0x68e00d88930ea5 0x12bc166817f0475 0x21ec329863b09f6 0x14ec35086ad0b3a) (w 0x68c2268d67090a 0x1d4c34e80090e6e 0xa2c20d81390036 0x7f44b9873682ff)) (q (w 0x1aa40f28741059a 0x116c38387050ca6 0x58a0d1c73d0272 0x1cf40d1874f02fe) (w 0x1a84346835e82c7 0x5fe6b384850a82 0x212c0f488930591 0x1af4329888505de)))) (q (q (q (w 0x113438b873f0d8a 0x18bc20687068347 0x68c25981d502ee 0x1cfc22b854d0606) (w 0x106c09c85150e2e 0xdd426b8a048347 0x4e40bf41a583fa 0xdc467f417f8836)) (q (w 0x240bf81a309c6 0x58c3a983d70e92 0x1cdc0d2874f0036 0x33fa0b1c41b057e) (w 0x14a0bfc37509ae 0xbb423941a3837e 0x6fe02981a5845a 0x166a0e6c22d08e5))) (q (q (w 0x13b429383390442 0x166a0f2c3670afa 0x13b419c82210a52 0xb2625886ae8467) (w 0x1d243a3832f9426 0x3cc26a81510e82 0x13240f282330646 0x13b419c82210012)) (q (w 0x1d020f2c3670afa 0x8ce5a884b715ca 0x9e4079826f1ba9 0x1d24167874684df) (w 0x24484815902a2 0x9dc39d822d0ad2 0xd9c1b2826f0e82 0x7943a9801b0e7a)))))) (q (q (q (q (q (w 0x1d3c061874683cb 0x1d24079874103ca 0xa64484815102b2 0x30c3a7426f86ce) (w 0x11ac0ec40c383ca 0x9e415a81ac84f3 0x1d3c061874900ca 0x1cf400d875303ca)) (q (w 0xd3439b40c384de 0x3cc2a884bd09b6 0x7943a780c30e82 0x1cdc0b38d4a8187) (w 0x30c3a38151032a 0x30c3a3834b04a6 0x14c13d83648187 0x119c44641e58186))) (q (q (w 0x1cec023857d0992 0x3cc3a082ed03ca 0x1d1c0ac8749072a 0x884040404782a2) (w 0xd9c2be84f30672 0x1d4c0618053008e 0x11e137873d0036 0x20639d822d093d)) (q (w 0x181c66e8d550285 0xdd41c88adf0772 0x50e26d86ee8187 0x1d120f2c1f31605) (w 0x1d241eb8747092e 0x14043a083751ba6 0x15545a88009097a 0x1d3c023801b0e7a)))) (q (q (q (w 0x19ba0f9c25310f2 0x1672110ce030102 0x21e40f987530b9a 0x1a4439a426f84a6) (w 0x11c21d841900a6 0x1d04733846d0e8e 0x88439e8553097a 0x1d3c47682530ea6)) (q (w 0x36e40f9825310f2 0x7cc3a9826f0576 0x1cd20f9c25310f2 0x886023828509ea) (w 0x88402984db158d 0x1cdc14e809d0e76 0x9be3a4874703e6 0x9bc39e8d990101))) (q (q (w 0x19bc45f87528103 0x1cea137c749008e 0xa7404e857f1dee 0x1d1c040826f0e7a) (w 0x1cdc25f83db07c6 0x15542a9874f03e6 0xa1417287348103 0x132442c857f0c9a)) (q (w 0x39c39d8ac71136 0x7cc39b81fd008e 0x1cf400d87530e9e 0x6b2073c081049e) (w 0x94456384fb1b82 0x25ec073805309b6 0x1d4c3a781f30e6e 0x204127873d0036))))) (q (q (q (q (w 0x1d0465b87488103 0x2f1c3a382ed0442 0x39c02f828681cf 0x15fc2be886b0942) (w 0x2b1c44d84c90c6e 0x1cdc15f80810e76 0x1d0202fc1f312f6 0x8ec65b863716c2)) (q (w 0x6c3a98747013a 0xce4181837c813b 0x15f426484ed062e 0x27438f8bc70e82) (w 0xad46e0859f09f6 0x7cc39b897b00be 0x17e00d87530102 0x347c2538193088d))) (q (q (w 0xf0204ec8ad125e 0xdc415440e78a8e 0x134c28383168327 0x115439d822d022a) (w 0x1c5c3a48d990606 0x1d4c25b87410e6e 0x15545a8809d1b9a 0x14c02381f3049e)) (q (w 0x17c39e808112aa 0xefc4e98734813b 0x1d1c11986b7111e 0x93c023809d11ee) (w 0x12dc3a081f312f6 0x20402f873d16a2 0x20626d800a80bf 0x3a2202fc05f0011)))) (q (q (q (w 0x13242cd857d089a 0x1aa4708844b09f6 0xeac32786510cd6 0x2761ba81fd0272) (w 0x1aa416580410185 0x141431e88d30c4e 0x1b6c37386e509fe 0xdd426d814311b2)) (q (w 0x30e1c9867c8083 0x19d208ac32105b9 0x8943bb41f38aca 0x8ce02f87508443) (w 0x13e2047c08f0471 0x1f2a11cc41508aa 0x23e415801b011e 0x112208bc1171ae5))) (q (q (w 0x5441eb818b0372 0x34cc3fa8ae5030e 0x2423e8555097a 0x1ae434b817d03ba) (w 0x209c232881c8317 0x6e607983cf07c6 0x1d3a128c6b915c9 0x61c1f281511162)) (q (w 0x15540dc87f504a2 0x3f40c58789049e 0x39740d6822d02e2 0x161c00a84e51076) (w 0x1c43b68d7d0992 0x139441d8e5d035a 0x161c00a81710992 0x62e72f882680e3)))))))) (q (q (q (q (q (q (w 0x6e64e98b410fea 0x6ea128ce490475 0x132402982230502 0x1fd44348a1302e2) (w 0x94403f84bd035a 0x21ac345863b16a2 0x1fe00087d10d0e 0x229426884e308a5)) (q (w 0x3f42b1822d121e 0x1a14380868102ea 0x274c3ec87f48447 0x9be0b9890884a3) (w 0xac441d84e501c1 0x21a40d6803b00a6 0x96c128868b0c76 0xd43c4816b04de))) (q (q (w 0xd43a742518fa2 0x84c0ee84f684f3 0x6b470f8213830e 0x376441d42879c06) (w 0x2c40df42a9850e 0x2adc0d687f50426 0x1db4154828f03ba 0x69410940b183ba)) (q (w 0x6fe0ee828f0fea 0x1a2c31d822310d1 0x57a111c421075e 0xbb4111883b0502) (w 0x1f8c39781bf00a6 0x2c40ee828f0fea 0xa1c0afc36d0426 0x20ec03f81b8837f)))) (q (q (q (w 0x84c058815f037e 0x1a046fc40b184f2 0xbb426484b10afa 0x1fd44138395065e) (w 0x244b689af103a 0x1d3c0ee883b1102 0x2c43e88015052a 0xe9c258868082bf)) (q (w 0xe5417684130373 0x15543fa882702e6 0x774004896d135e 0x1f4400a82950e9e) (w 0x7520dfc15f0162 0xc6450982ef0682 0x21ac3808a191322 0x1a14346887b0c06))) (q (q (w 0xbb41d386810d0e 0x75618183950826 0x1d3c0df89f11039 0x2c43e88015052a) (w 0x2c671e8052802b 0x78c0bb81c70291 0x14a0a4c87b1802 0x9ec02941bf84fe)) (q (w 0x78e277805283bb 0x14a109c4f100a5 0x13cc02941bb8376 0x8ae0d3822a84f3) (w 0x14a114c1a70451 0xa140294215842a 0x82e105805284f7 0x14a13fc85100a5))))) (q (q (q (q (w 0x83402942819292 0xa165718052841b 0x14a143ca0100a5 0x294c02942a996be) (w 0xb3e74580528597 0x14a08cc11900a5 0x2554029406d80da 0xbbe6b6805285cb)) (q (w 0x14a104c20900a5 0xeb4029403b8076 0x6ae0d58052862f 0x14a10dc21b00a5) (w 0x2f402943239e36 0x14e1cd8052817b 0x171a150c1a70541 0x69c1584341834e))) (q (q (w 0x15540b9829c834f 0x3cc6ea42b18696 0xe5417681b886bf 0xd9617a83f48373) (w 0x1e220eac54d03a9 0x85c38d4367802a 0x27343fa42178e2e 0x21e21b6c639111e)) (q (w 0x1ba1b8c005049e 0x1dc426382a309ca 0x5ac127802d0522 0x104c1ca8b8080df) (w 0x2204729809f1056 0x5ac127806f0ea6 0xb04415406f8ff2 0x375404f83db0826)))) (q (q (q (w 0x1e340b5806f0c0a 0x2f7c248406f849e 0x28ba160c24f1272 0xc84187437d849e) (w 0x24bc160851116a2 0x93c1b8806f06fa 0x96c08a406f800a 0x14ac5a841159af2)) (q (w 0xb061be82c0861f 0xb04155830f0229 0xb06079896a822b 0x5ac57282450d5d) (w 0x21e439b4245872a 0x1d243a38245061f 0xd2c0b981590e82 0x162c1e442458012))) (q (q (w 0x7ec346887b078a 0x226c56384990c62 0xbac1788177035a 0xc0c58f832d1b16) (w 0x1c9c3ed816b005a 0x400688170fda 0x140ac8009048a 0xd2c07e8515022a)) (q (w 0x70418c41fb8aaa 0xcbc1a486651322 0xbb418181b90962 0x2b920e0c00d02ea) (w 0x45400281c10592 0xca43a441c18a2a 0x9741948782848b 0x3418681c1048a)))))) (q (q (q (q (q (w 0x7ec28a8115000a 0x1cdc0a8869c8383 0x340e082550e8e 0x7ec28a8115000a) (w 0x9743a041c18012 0x1400681c10ef6 0x7060fd8515022a 0x18d2122c25503f5)) (q (w 0x9142cf826b00ca 0x1d0400087ec84d7 0x132427d82568593 0xb2407e8ac713ea) (w 0x95c37086c484af 0x153c0a881590a12 0xad40d68515000a 0x704122800904d6))) (q (q (w 0x3c2212bc1fb022a 0x2f427d859913ea 0xb24572874701a6 0x5ac18680fd0b0e) (w 0x18c443d8ac70992 0xc6644d863710d6 0x166418581bd0671 0xc6456384c9017a)) (q (w 0x6b453682d104ae 0x7ec11e82bd056a 0x704122800904d6 0x2f628a8115000a) (w 0x34c02384e50ea1 0x142c38ac7017a 0x9ac15a81ad0a2a 0x4540e082450012)))) (q (q (q (w 0x184c42a89b0817b 0x6f60b281ef0322 0x137205ec2c10179 0xe426e41c18c2e) (w 0xde02d805d006e 0x132401ccac70359 0x2b1c52f81ac80bb 0x145408a8005006e)) (q (w 0x2b1c13881ac83f7 0xcec2cc83ff006e 0x145408a800503f6 0x13241ed805b017a) (w 0x12dc03e85370a72 0x1a241d3403792d6 0x1d443a38413072a 0x1d44000881e80fb))) (q (q (w 0x1414a81c083f7 0x31020e0c1150a2a 0x13940e0807d05ce 0xdc1ed850b096e) (w 0x1c7c4b583eb03f6 0x145408a8005017a 0xb9c006807c8383 0x336426483270776)) (q (w 0x7ec0e0820d0a72 0x142c02d84b7017a 0xdc28a800507b6 0x1c7c4b583eb022a) (w 0x1c7c66c806a80fb 0x12dc03e803712d6 0xce42378444806f 0x94c114406b89da))))) (w 0x154c08a806b0a72 0xdc25b80c500c2 0xd7 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,1072094159796580082210102943785),(2,12885819456),(3,68725651234852),(4,102),(5,267414998160008249111149355036),(6,140192094945305),(8,9371815277089656807483),(9,328787513756033029),(10,16107511920),(11,3173137234747667398660),(13,1040449),(15,4612122903328390979609),(17,28454527017),(18,1032479775274880770435516235782),(21,1333105626238492689),(23,16107503769),(24,999917878492004448),(25,311994743918519630106273644550),(26,12953395353),(27,1148550410090913937),(28,12483133481),(29,869297544768987180),(30,17114013754),(31,534850550051423522048869318800),(32,52250896869664490027676647941948287542081274233625820698073300998),(33,1148550408681275536),(35,139098422247448),(37,140202162479257),(38,940920268202317155759368175645),(39,1391672764909936710),(40,140200484503707),(41,869298640253304876),(43,16174883000),(44,1182071537709493095706587566690245119874039814),(46,15906324521),(47,16979787800),(48,11678236816),(50,140202162503776),(51,1261042532360593416),(53,9408979020802707497005),(54,1139527816263368748),(55,8891898165808046284864),(56,1080933737074368557),(57,945870819507426052819621503001),(58,61146779990770794793636717487437627398),(59,12987070831176427577376),(60,69827377897517),(61,12987070831177568526368),(63,12581819000924551159833),(64,279794398552862051860140597276),(66,29058621485),(67,14647120165776485146651),(68,15237379927543069720595),(70,59152937947566148080095847464434794502),(71,76776124561903385564094550),(74,172884213976875019073042607104849283973126),(77,138551284424828),(78,631425888763035615452603949085),(79,132505379807316),(80,1472702368930988038),(81,8389492772),(82,68727060594747),(83,1148535565274300568),(85,119307279974472),(87,1144052852273848361),(88,10536566828),(89,1144046255204180009),(90,7896161336632806670433),(92,15385971712343316660230),(93,76775644946564615068459036),(94,17114734688),(95,563009333559468068),(96,118210990448809),(97,1517738365204692998),(99,563012082338537545),(102,262466260354309242285340016644),(105,38084963639906417563213849),(107,68726725247035),(108,2804112281281264459785),(110,119861063262405),(111,1387247236178837628),(112,563009332753760285),(113,139104396091610),(114,1787965338432978950),(115,36876591353233784514854962),(117,1603421121427783725),(119,7248166953),(120,132504104698009),(121,14564270176),(122,1860087809697595505),(123,17114292374),(124,945892580172179116144766713887),(125,96725650673923516201844767),(126,119),(131,115464000900497403604779039),(135,567500836411080729),(136,15237542088469494849586),(138,17114734785),(139,572019281995604006),(140,1139543211641118764),(146,10478164997470417035289),(147,139104060350669),(149,1080980467190964308),(151,1148536116775272544),(154,38387195225429858891292719),(155,1144053407868747902),(157,1589835547030642758),(160,126041880452171183641960454),(161,1657386790648389673),(162,1135008271435792470),(163,7707625161601091249859906739765254),(164,8377368062478508803861919442477092),(165,552186546895105717958692036761),(166,7121289990348714778720),(167,106113677910112),(168,14564368480),(171,4686035998007800078361),(172,14564384864),(173,227057674633275),(174,106113677860960),(175,131952737747056),(176,436871705789669384),(177,35394103208958353050310795657748873232),(180,4612172460517820334109),(182,9298208420038216753177),(183,1139516821214666878),(185,14563876960),(188,7583785005),(189,459392453376720912),(191,4612194978516494196765),(192,8389492795),(195,116561185472596),(196,1657386792527724591),(197,1080974424440438870),(199,10920936388789107236872),(201,436891499952128045),(202,139103053717600),(203,140204712616093),(204,61146779990770794793713278681102925830),(205,121510330343520),(206,1139532215987470420),(207,1144053409747542142),(208,23891640387),(209,12550643756),(210,46734143610925),(211,1139542660073611309),(212,968391030222430358),(213,8892393607402762870828),(214,1523770),(215,186923486978125),(217,10478187529762272157722),(218,17114062944),(220,9408303398936864530505),(221,129754989985836),(222,292766414392336392),(223,106115556941868),(225,4169401056556356968473),(226,12349284448),(227,1612353544697405487),(230,4563886125),(232,115464000900497403604779055),(234,309518863544760454524156059714),(236,1603343595455717421),(238,139100906020908),(239,16108085439),(241,139104396091436),(242,1657386792661655593),(245,2292174755704602402217194485432326),(248,10920801280799883427865),(249,14093884494345543704638),(250,1024045),(253,1135023664531472449),(258,139104060137516),(259,14295834793),(260,97318121750572),(261,106114751782956),(263,572019281593180205),(264,132503030800542),(265,132507057627180),(266,106114751733804),(267,855731210884939783),(268,1441205211435065375),(269,7121285486749086908460),(270,132504104607788),(271,140202699579488),(272,864775246866546728),(273,37782068115730754837913606),(274,11342651478),(275,38085258778803846898647046),(277,8855234388183416438829),(280,265734920150917128),(281,10201563160),(282,139100771197037),(284,4685909891720541372445),(289,508946893087514649),(291,9371851319080882503705),(292,285879952189649324631225289022995975216751399642841094),(293,139102516641820),(296,8855126267701928394781),(303,519972560543223766163619605086582148825094),(304,4169356020560083394596),(305,69826572034089),(311,12953264224),(313,106115557187628),(316,139104127393836),(317,139100905775148),(319,102814874468396),(320,9335137996364538257452),(322,1139543211641413676),(323,106114751643692),(324,9335047913926361940008),(326,63140865363456567636623088149843804166),(327,110513268007008),(328,436868957010599944),(329,2760987),(330,140199074471961),(331,13490462889),(332,139102986444844),(333,562167574041427566901087491346120898527296),(334,139652205051969),(335,114912455172192),(336,1139497023025184813),(337,1085473625619234973),(340,106115489857580),(344,139650325545025),(345,4685981960860659482660),(347,140200551866512),(348,12987079838376621940768),(356,954873082366459969),(357,9334921800491069677612),(359,139102516387884),(360,132505178087520),(361,38083487868848175575072774),(362,7121298999746992873632),(365,132504641609881),(369,58487999436068769448842695510788816902),(370,139104395730988),(372,1783487582161289282),(375,139102986395692),(379,11953868503918762827780),(380,122608298713244),(381,103367511445549188005748767),(382,855785088229834777),(383,140200484757660),(386,179226167279687),(387,572025878663061589),(388,121510598811744),(389,1148538315999977568),(390,1638599),(391,1085468675466919960),(393,38387305919409498479984711),(394,990910679237263456),(395,139104395681836),(400,106114550341785),(401,1139531665762648108),(405,139104060350560),(408,1837526928123854914),(409,1783494180170465346),(411,4612235516962065260626),(412,1786060),(415,5152284225874972818245166981898337),(416,139104328581165),(417,1144036915529629793),(418,1477240606329217094),(419,869295894964732048),(421,14295695456),(422,7248125993),(423,16174620825),(424,2292174757820739162940200003551238),(425,16980222149),(426,1139532208202743836),(427,1144020419566616634),(428,1613860),(429,1139529467276361824),(430,17114292377),(431,132504641536096),(432,2435177405305369804804),(433,828718962124169289),(434,886399224083148520888816123910),(435,16107044904),(436,139103053717532),(437,1788098381286096902),(438,11401168811421751541845),(443,13135072691160773460076),(444,14429913184),(447,12396716465226405969936),(448,124825944770732652979888178),(449,1783450743219552262),(451,1783483732595408962),(453,1751925545827958790),(454,1765436344710070278),(457,1841997538375368710),(464,62128246136905),(468,1769972933713297474),(469,11806425167262682259485),(473,900812291699179570),(474,118790096367874039236542500),(475,12483174445),(476,262470491963644309505084358662),(481,12986944723789992402969),(482,26296571754015242508697604),(483,32704912716532647157683723110492196377626209812486),(484,3813588059839958942131060157138357775140700164),(487,14430052536),(489,3911101602428839051268),(490,925741),(495,519972560441794387891505622361117085007878),(496,63140865380785612935373472570034864134),(499,3911115107729693360134),(500,14611532742964030480450),(502,980545228758551464768329465862),(503,1085497266528452777),(504,1085497266528395422),(505,3578997148810538721305),(506,7261382443689152683121181687070724),(508,158471136067117589551607054342),(510,841892318171624013129272672262),(512,59485244978701538780160248880436396036),(517,628943964535108250455327285288),(519,11363491612271271084038),(524,4169401056556357263389),(526,277327586008310771481005129734),(527,32039854976030797620887556),(530,1711436584387780667),(531,15571001440),(532,262470492258837264976979705860),(533,14295769184),(535,9371815253450089365529),(537,17047224473),(538,139652205379710),(539,9371905325442636972105),(540,3800443658184346435657),(541,508960089106292781),(542,8376927354313366073593301930885160),(544,7121298997547969486944),(549,13577312604388260913200),(552,14093884494345342296155),(553,32039670540120758696329220),(558,114857251103383390482341972),(560,1253472),(561,3800421132487883071526),(562,3579060210199834165277),(564,4612235505416387534877),(570,572025879736934438),(571,1144036915530088606),(572,2924585),(573,14295834808),(577,9334516419893112995913),(580,12986944724889504309279),(582,7121204406558403289116),(583,972894628037263429),(585,139101174472748),(586,132505648242857),(587,139101173850221),(588,328795211612626969),(593,500916747894234215150895415629973234630662),(594,139104395894989),(596,2089153),(597,9335016377732511760442),(602,9334899224761726435369),(605,14020088513050138386517),(610,1139516819133595712),(611,12953296940),(614,1139516820946157612),(615,1612398075925348455),(622,1148510274157289512),(624,14093884494344469569567),(628,968391031229186217),(629,477895937888417728480060022808),(634,436896998315483165),(638,32946438691808024006279172),(641,1135024212609564697),(644,963886878691082305),(646,562209611018753798209094572067884628049926),(665,9335119975916029411356),(714,5704851492),(726,386576056485764176822923867165358530019332),(731,27985281060),(733,3481897),(734,3514653),(736,3547417),(740,842256696155013144),(745,15827675737901775372307),(749,1878068122742308914),(752,4612235508165166907442),(759,2695449),(760,572025878662643741),(766,2334756),(767,16174882969),(768,3547421),(770,132505446981816),(774,68727060734025),(779,8388976681),(787,3547437),(788,3481959),(791,25502392427),(797,3547445),(798,3383611),(809,3547457),(813,3252549),(821,3481969),(822,3514697),(834,3449173),(838,3383639),(847,92369446019100),(852,3514721),(853,1080956277935153192),(857,3449189),(867,17114292378),(869,50776581704429685593735172),(871,10478313637151122890778),(873,1581114),(881,139104395829405),(885,13577312598339336282157),(886,1261090910939324424),(889,195720317870121),(891,5704810537),(892,1441187619047579689),(911,16174981321),(930,4169459615996702228553),(959,15237839337042702377063),(982,139652540924057),(1004,13490462873),(1022,1135026411431264342),(1026,1135025867782586480),(1030,21542428713),(1032,1080980472224153641),(1058,12987016787980898795549),(1066,3416373),(1067,208915598770235),(1068,3449141),(1073,3416405),(1076,20670013476),(1077,3481957),(1084,16174743721),(1085,3383655),(1088,14295695513),(1089,1745049),(1090,3416445),(1094,2523195),(1095,3514709),(1099,1441205211435089945),(1101,20670013481),(1106,1860053724232826930),(1107,8389533737),(1108,50583239540741),(1109,4612235522459287830578),(1112,3578997135614855585817),(1114,38387896287284599861051454),(1116,16980082797),(1119,55615273684231053514563669),(1121,12987079838376689066016),(1125,563003285574426653),(1129,3383679),(1134,35737349423136),(1137,118760611971241),(1142,14362804376),(1144,162147180449284104),(1146,35667481138247558564020294),(1147,14430150840),(1149,9335119974268909715500),(1151,3579051200253343801369),(1156,1769665),(1161,10478313637148908298252),(1163,118210990375081),(1164,110513268007065),(1165,3416421),(1167,4169401049958951788585),(1169,27985150037),(1174,4563812388),(1182,208915598639163),(1198,106115422945430),(1200,210565000568940),(1203,1974441),(1206,13490266265),(1207,139102986395805),(1213,92369177583640),(1214,13577375657532561612880),(1220,563003285440110633),(1225,12618104422856248696854),(1229,13577312604388260847633),(1232,1139541012483276844),(1233,132504104607902),(1239,14429913241),(1244,3514649),(1252,14429986969),(1253,1556633),(1254,186923151433801),(1255,186922815889481),(1257,1531277205324767261),(1263,1612345297286537254),(1265,12987016787981905764384),(1269,2398292924906760044552),(1270,1646745),(1272,14295572633),(1273,14295769241),(1274,13208400242012121129033),(1282,4612194984565083340848),(1283,292753768934744072),(1289,195720318197833),(1293,47834460659753),(1296,59379332825161),(1300,101166882299913),(1307,1657386792527208457),(1313,162730942472200),(1314,139650392899624),(1315,1711436584387567645),(1327,17114579131),(1334,17114325136),(1336,139103053643933),(1338,68726725247012),(1339,12953575568),(1342,995415928669397190),(1345,208915598639149),(1346,186923151450197),(1352,12953551035),(1367,140202565394622),(1369,968380035106193552),(1375,12550865071),(1376,1391679362986295346),(1377,2576128491667399616553449010085904),(1379,7248240681),(1382,1788098381286285318),(1384,69824491773988),(1387,4612217496515839189062),(1389,186923151433747),(1394,195718774595620),(1395,14093884496544566927422),(1398,1860053724232704050),(1403,14093884491596093177915),(1406,8389533755),(1408,1531277205324840989),(1411,62129789337645),(1419,5704851497),(1423,328801260268716040),(1427,35737148137504),(1428,8052388990591368961320375329800196),(1435,23891640361),(1436,18790686727),(1438,40134926139417),(1440,1531277205459083293),(1443,328785315202596889),(1445,1441205211434917905),(1446,977386678698819648),(1448,1900737),(1450,1556503),(1452,7583670313),(1454,119860459012136),(1459,292766414593564697),(1462,34156213174251582061617188),(1465,1657394489444884528),(1466,186923487027285),(1467,186931808477266),(1468,195720653922340),(1469,14093884496544566927454),(1475,23891353605),(1476,1612353545167495235),(1478,14093884494345543311407),(1481,1441187618846269481),(1483,139104060399829),(1484,195720653742157),(1487,186931808493653),(1489,229256563793949),(1492,1441205211435089949),(1494,12987016787981905403921),(1495,1261043632543309841),(1496,2523177),(1497,8523522113),(1499,17114710079),(1500,1134990127547465752),(1501,131956026736752),(1504,1387201054407876632),(1506,119860996178004),(1508,1441214007528112169),(1517,1333091880732401669),(1518,196820501061639),(1520,13208400243661657137222),(1522,1523763),(1526,1441187617638129681),(1529,195718774333445),(1531,68724644716585),(1533,1441205211434975257),(1538,4612235516962065260612),(1550,8389361723),(1551,563017030140862537),(1553,4612235519711716933712),(1554,14093884496544365551703),(1555,68727664943140),(1562,195720250761257),(1563,230905965682780),(1567,990910679573168328),(1572,2924580),(1575,20669939717),(1585,187473980850212),(1586,122060220833990),(1590,792346913925993517147199242249),(1593,1080992017969324200),(1595,89464679944441726964629529),(1596,29319919473868721944264712),(1599,1261061223924047894),(1608,486439342995816516),(1613,13577312605487772540976),(1620,131957033074761),(1622,16980082781),(1623,1441214009675620369),(1624,1900713),(1625,20669898793),(1626,1646761),(1630,35667481138244808241365040),(1644,1777863),(1650,208915733127281),(1652,3416100),(1654,11806425167262682259481),(1655,13208440776058034905161),(1656,2523155),(1657,1612358493171146822),(1660,195721459277865),(1662,208915598680155),(1664,563017031214563376),(1665,111225861386506744732852297),(1669,2576145827663652890332513010057222),(1673,117111478747305),(1675,1769950940862922756),(1677,162730942472230),(1697,218273728184326),(1698,1612353544697290799),(1699,99136086636484344456749124),(1701,120960776314916),(1703,14497095833),(1705,25390246441303524050518020),(1708,23891681325),(1709,572019281995628589),(1714,1711437685778554909),(1716,1531292598621872157),(1717,28253716516),(1723,195721459277860),(1729,69827377897508),(1737,2576168112700828883344689084383282),(1739,1581243),(1740,9335016377732713349272),(1745,563009333559468105),(1746,972894627433521260),(1747,12987512183940916576288),(1755,122610110881976),(1760,17114710203),(1765,1441187617906696224),(1769,4685981958111478079561),(1772,139101174309021),(1777,572019281995890733),(1778,2892085),(1780,8389402709),(1784,1607852145100079154),(1785,47834460659748),(1786,1144036915731415198),(1791,27985322029),(1793,12953542825),(1796,132505581199544),(1801,208915598680141),(1803,229254349103140),(1805,20670013485),(1807,68725986992187),(1810,1556649),(1812,16980222140),(1814,292760366474305561),(1819,1139532216055365696),(1828,131952670539813),(1830,572025879736934448),(1833,1761433),(1838,139104060186811),(1839,14430052545),(1843,14430150825),(1847,1769625),(1848,15571026113),(1849,1769641),(1852,328790263340466201),(1853,139102516633757),(1862,16980476117),(1863,1144031966519025736),(1868,1139527264494059564),(1869,1139527259594784796),(1884,436884901003075613),(1886,1144053406190772350),(1887,977398777151930452),(1889,64685353525544478472675368),(1893,76169705905361606656303176),(1910,1441253042338406429),(1911,139102516773052),(1914,2523181),(1919,195718774292485),(1920,12483289211),(1927,69827377381421),(1930,6174711827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c193801d0461 0x17c557813f0672 0x6b42be84dd14da 0x1ac18b81e30502) (w 0x142a883eb19b2 0x12dc05e8515022a 0x226c0d6406b806e 0x2e8c3b2827f00fb)) (q (w 0x45fd864b10aa 0x9c413f8050818b 0x3143a38e1f035a 0x140fd84dd14da) (w 0x145408a825503c2 0x1c7c0358037017a 0x15c25b85390356 0x140c081fa80a3))) (q (q (w 0x144264871f0a2a 0x9540d6811500d6 0x11bc19c40c580ae 0x31415b80430b3e) (w 0x14601b80510426 0x10c2cf811b0d8d 0x1c1a01bc037056e 0x6b42728857010a)) (q (w 0x1ac0fd8051006e 0x145408a80050e3e 0x11bc03040378bfe 0x16742cf83390a22) (w 0xdc1c2838f14da 0xecc01681bc806f 0xdc11684c903c6 0x3a3428a8115000a)))) (q (q (q (w 0x454002805f09ba 0x3a6a028c9670a2a 0x40b580d3140e 0xb240048781005a) (w 0x259c02f800100a2 0x145408a80050b0e 0xad417f4051806e 0x14602881ad032e)) (q (w 0x192c5a581630b91 0x1c5c4bd8bf7004a 0x1d4430b87370e7e 0x45400287410e6e) (w 0x14401b80bd0a2a 0x7c006406b92ce 0x7c5a387f6803f 0x7e006813f02e2))) (q (q (w 0x1ac00f81a305f1 0x45400282b50b3e 0x14401b80bd0a2a 0x37c181804e803f) (w 0xb1a027c7f71052 0x192c3808bed051a 0x226c2688ce910b2 0x1c8c3eb83b302d6)) (q (w 0xfcc035c13f045a 0x1aa027c1ad009e 0x8b41eb88051cf2 0x203444b406b827e) (w 0x6b44b384dd176e 0x145408a8005003e 0x1ac02784fb017a 0x7c0d68009006e))))) (q (q (q (q (w 0x454002896709ba 0x13e02880bd0a2a 0x27d4452808704cd 0x101c19884c10986) (w 0x215c1c18393082e 0x8645c98b4b127a 0x18f443d864d0e02 0x8b407e863110b2)) (q (w 0x1d445e0806b8ac6 0x13c38b87410e7e 0xe8c01b80bd09ba 0x145408a800500a2) (w 0x259c004801f035a 0xb242648da2803f 0x1d1c05e81fb006e 0x4540028295003e))) (q (q (w 0xfc2027c0510a2a 0x11c419c80430712 0x1422021c04f08da 0x7ec01b82c903aa) (w 0x45400280bd00a2 0x1d1c39f80090a2a 0x13c1f74085803e 0x1c14354848106de)) (q (w 0x10c10881ad084a 0x1d1c209844d08e2 0x14400f81fb017a 0x4540028295010a) (w 0x30740d640438a2a 0x14405e81fb0826 0x45400282950e8e 0x10c52f801f0a2a)))) (q (q (q (w 0x2f44c482c88087 0x10c0008737006e 0x14028801f03f6 0x1e02027c515022a) (w 0x7c027804302d6 0x1ae0358868810b 0x9407b85eb0dd9 0x21403581ad17ee)) (q (w 0x1f6c3c0813f005a 0x10c02787470e4e 0x7c16481fb0012 0x145408a800500a2) (w 0xd7400fc037017a 0xf2404c8032804b 0xd14260817707ce 0xe044fa84a1170e))) (q (q (w 0x205c56389df0606 0x21ac0158e530012 0x1a3443d866d0b76 0x226c31886390c6e) (w 0x940d6822d02d6 0x45400285870f02 0xdc3f6801f0a2a 0xd3c07e87db0e4e)) (q (w 0xce00f8883003e 0x3f42b184131155 0x13e1a7801e8087 0x14641483dd1009) (w 0x1e0a035ce53003d 0x18ec44d806b044a 0x2f402884250e0e 0x21628a8033003e)))))) (q (q (q (q (q (w 0x1e2a021c22d0085 0x1fdc00f8a1b069e 0xcc04283950086 0x6b2021c037017a) (w 0x15f2012c043004a 0x1d7c26486e314e2 0x2ac01e84f5158e 0x1dec00f8033017a)) (q (w 0x39bc012804f006e 0xcc0b58595003e 0x5c408c869e803f 0x6e46f98403082a) (w 0x1dec004806b0f06 0x940278037003e 0x1fe200fc033017a 0x11943af40259d96))) (q (q (w 0x1fbc07880250506 0x2ecc0b58e53000a 0x17fc00f85150ff2 0x158c60f4025845a) (w 0x394c4154033804a 0x6941724037803e 0x14401b8bb3000a 0x14540128a1b0066)) (q (w 0xce4f9809e804b 0x1400d88831041 0xf600f85150066 0x286c3fc4025804a) (w 0x7c2ff8037007a 0x1401286d28087 0x9628a80430036 0x1400d834f0f19)))) (q (q (q (w 0x10e012801f0a2a 0x1e2c6f981710925 0x1e343bd87831d86 0x3c44418e530066) (w 0x10c16d801f006a 0x1eb42ac4025804a 0x286c3c6403384aa 0x1fe401e80330972)) (q (w 0x1454002801b006e 0xc201bc5ff003e 0x5744d1852f0296 0x16c08e803e807b) (w 0xfec4e48476807f 0x7c1688031062a 0x156401e8441007e 0xdc12d815d092a))) (q (q (w 0x29dc01281730bfe 0x12542ac803d0882 0x5cc2ff803704b6 0x1ccc6a14025804a) (w 0x215400f801b0fce 0x5843a940378c96 0x6c0cf8771004a 0xb441f8437003e)) (q (w 0xa7430287f90ea6 0xf600f801b004a 0xee201fc01f0561 0x1c040f4806719fa) (w 0x225c5f684d11372 0x28c31c885917f6 0xf40b58acd17ee 0xfc3f38733005a))))) (q (q (q (q (w 0xa7430287f90ea6 0xdc00f801b004a 0x10e43c878c806f 0xde00f801b006e) (w 0x13e1f48e130665 0x10e00f801b0085 0x2fb403381e90705 0x194c2e08bfb112e)) (q (w 0x1f9c399804f0e0e 0x10c016803d0036 0x18143fc803f006e 0x7c00d829d0ea6) (w 0x59c1484037804a 0xb943b887f9005a 0x21e40cf82470f1a 0x9400f8753107e))) (q (q (w 0xf628a8037000a 0x15a407784fd01cd 0x12ac18180fd045a 0xc0c0c98b1f05e2) (w 0x22c438c876708aa 0x5ac01685030542 0x1dba01fc8f7162e 0x145401b800505ca)) (q (w 0xdc26380048087 0x22c402140518a2a 0x27c004803f00a2 0x14012816b162e) (w 0xfe01e8515006e 0xe0a021c02511d9 0x139c17b81490cb6 0x2cdc25081ad012e)))) (q (q (q (w 0x9c6cc8c7f1682 0x223c2dd886b0042 0x18e431b82911372 0x1c8c0b58ef50c62) (w 0xe8c05a40218fde 0xb94010875f0542 0x3f401f80250fee 0x145401b80050012)) (q (w 0x40c0d9402180ae 0x3c5463f85bd002e 0x3bd417a85eb0c72 0x5ac17286f71c2e) (w 0x61c20a81330fae 0x5e28a8037000a 0x6b411688b90765 0x5c3af82a30506))) (q (q (w 0xef447b8e090fee 0xdc002803f0042 0x94119817d0a2a 0x5c012830e802f) (w 0xa8c4e987548043 0x73435b81ad111e 0x21e43bd82ed15ca 0xdc002817100ae)) (q (w 0xdc00282e50a2a 0x1e2a01fc0170a2a 0xfe00b803f10f2 0x14600b89670f15) (w 0x4c1ce836108c5 0x1524142822d01ce 0x115409a85690ef2 0x1d5425282890606))))))) (q (q (q (q (q (q (w 0x1dec6cc84c5035a 0x259c3c18009004a 0xdc002809f11ee 0x27c02886050a2a) (w 0x1400b8021007e 0x4e01e8515006e 0x56443c83630f05 0x140098151030e)) (q (w 0x2c5c0048515006e 0x140098151030e 0x144848515006e 0x2b4200bc515006e) (w 0x36641ca81ad02d6 0x5643bd81870fde 0x1448489670696 0x1fe40128515006e))) (q (q (w 0xd7c00b87f7003e 0x242400240138026 0x2f9200bc515006e 0xdc002821d0436) (w 0xe5445284690a2a 0x61c0098d690d02 0xdc002801702a2 0x4c3fc855d0a2a)) (q (w 0x1d7c3f7801f1d1e 0x8740df814c802f 0x8628a8037000a 0x15741168ac11c35) (w 0x7c74780130ff2 0xdc00282a3035a 0x5e00b80210a2a 0xe5401ec34b013d)))) (q (q (q (w 0xdc00287ef002e 0x30a00bc3790a2a 0x3b4034837f03a2 0xf0c2a2853d024a) (w 0x23dc0c38b01035e 0x234c30086850d52 0x1c0438287ef0c7a 0x291c0ab86fb0e0e)) (q (w 0xfe20d81330e46 0x1a41bf829301b5 0xae40d980ed08b2 0x6bc56d807b0786) (w 0x180434286a9030e 0x1c1c380870511ee 0x15740ab85750fde 0xfe01f841b0266))) (q (q (w 0x6b41168f0f098d 0x1401f875f0546 0x943a08515006e 0x7c3fc8013002e) (w 0x1bc009401780ae 0x1e3201fc515006e 0x61c2a984b9162e 0x1400f803f0696)) (q (w 0xfe00b8515006e 0x139449685451441 0x6b2028c2ed02e2 0x8410d87550446) (w 0x1de438d8051043a 0xdc00282ed162e 0x12e400b80130a2a 0x139463140218aa6))))) (q (q (q (q (w 0x8401e405182e2 0x8628a8037000a 0x104c4e68685186d 0x4c01f8021002e) (w 0x27c47b80428027 0x145401b80050026 0x6c12780048027 0x9400f85150ea6)) (q (w 0x109c14e40178026 0x145425c8259000a 0x860098025003e 0x23c201bc24f0025) (w 0x2440cd87710262 0x1dc201ec3d11a96 0xc0c5038b1f091e 0x1fe4016803d1056))) (q (q (w 0x2438f816b061a 0x6c14e878d02a2 0x9400f8515000a 0x5e01b8021002e) (w 0x2154442836b009d 0x17f2010c85519e2 0x41405686cf030a 0x1c7c14e403d8212)) (q (w 0xdc00f8515000a 0x2cf43fc403f804a 0x943a9813f007e 0xdc002801b002e) (w 0x6c522801f0a2a 0x7c0098037000a 0x215c36940138a2a 0x12347018758802f)))) (q (q (q (w 0x86a00fc0130eda 0x71439a4025842a 0x1d6c00d8771052a 0x120c3b34037803e) (w 0xdd4063876f135e 0x1d7a01fc0130eda 0x1cd43b2803f1232 0xdc00d8771052a)) (q (w 0x1cd201bc01f0eb6 0xdc3b882951102 0x2400f875b0036 0xa5400d8770803f) (w 0x97412c87350eb6 0x229c3b7401f803e 0x7c3aa80130eda 0xb442a80b8806f))) (q (q (w 0x7f467689eb0c96 0xfe0b5813f0002 0x1d54009876d0e32 0x10e39a875b003e) (w 0x1a7c01b83551a95 0x1d940218151003e 0x1cd4127875b0002 0x7c654403784aa)) (q (w 0x10e00980370aa6 0x1d9400084a90eb5 0x1d7c1f583e30e6a 0x10e01b85550086) (w 0x154c2aa80f3097d 0x13e01b801f0026 0xdc47b847b0175 0x15e0098043009e)))))) (q (q (q (q (q (w 0x12fc1e788bf0ecd 0x13c02b87650aa6 0xdc00480430ee2 0x7e009876d003e) (w 0xc84153820b05ad 0xde1268493099a 0x9b2021c1e9031d 0x8d424e404f84e6)) (q (w 0x9843fc405780fa 0x27243ec80371056 0x10ba033c013107a 0x15bc0338753162e) (w 0x4dc410843502d6 0x19e009883d015e 0x1d4a034c0130165 0xafc0b58e2d0866))) (q (q (w 0x1ae009883d03fa 0x20f412382430ff1 0x1194415406f8026 0x5cc1f289c91042) (w 0x594116806f0ea6 0x124c1278555035a 0x20fc03587d504ee 0x3af2033c06700d2)) (q (w 0x3aa034c7d50506 0x5c00987010d66 0x4c41e84df0faa 0x309a00bc069107e) (w 0x4c41e806b82d6 0x5c0d181ad0ac6 0x19c00f8069107e 0x5c15f8432802f)))) (q (q (q (w 0x7c16780ae80d3 0x4c41e80011042 0x2c4b787be80df 0x1f9c05784db0886) (w 0x7f40008821003e 0x1d4c0378013107a 0x2e00b806700d2 0x155426683090b01)) (q (w 0x1fe200bc24f0926 0xd2c14788210c1a 0x4c1b3878d04a6 0xf4a033c83f0016) (w 0xbac43d88a517c2 0x215c2b180a50df6 0x7a034c30309ae 0x5c3ea406f8346))) (q (q (w 0x2c3c682530562 0xd5c3ea406780ce 0x19c1588e1b00f7 0x216005878d04a6) (w 0x21ac00980eb00cd 0xa72033c0850c6e 0x37643ea843b059e 0x1e34009836700ce)) (q (w 0xf1a042c7f90016 0x1a3443d86a9108a 0x2d9c31886390402 0x7743ea87bf111a) (w 0x1f9c39981370926 0x4cc004801306ce 0x2a4042801f00ce 0x94c3fc88f71056))))) (q (q (q (q (w 0x1ea042c00b0f1a 0xd9c033843b02f2 0x1fe4005878d0026 0x1f54249816e80f7) (w 0x2a403d8085053a 0x1eb203dc00b0f1a 0x155403d8753006a 0x1ee005878d04a6)) (q (w 0x216005878d12da 0x1f5400082071041 0x2143a9807b0f1a 0x15bc12340878016) (w 0x1ec0428753010e 0x380c00887be80f7 0x4c1b3807b107e 0xf82042c00b0f1a))) (q (q (w 0x1dc1ba810f0912 0x4fc1b3889717f6 0x2c3f387330026 0x33f432686390d52) (w 0x2143ea88590e02 0x21e033807b107e 0x21e04388830ea5 0x1e3404382070ff1)) (q (w 0x1dc1c340878016 0x1af43518ad717c2 0x33c4010830306d6 0x399c3a9882b027e) (w 0xd9c3fc88830012 0x1ccc0438013040e 0x2c3c680fd0fce 0x20fc03380850faa)))) (q (q (q (w 0x102c019402180f6 0x20fc033801306ce 0x2084000875300f6 0x2c04287d50042) (w 0x8673d801e8017 0xce09e8a37016d 0x7a012c2590049 0x22c00f4067837e)) (q (w 0x1ee2748c6480ef 0x2160098d591039 0x21e00988831039 0xc618a8df50061) (w 0x35640e3810d00e9 0x242808b7b15ce 0x2cdc00d80fd0e42 0x21ec46986b30cd6))) (q (q (w 0x339437d87010e06 0x353c005855d09ae 0x360c0054087810e 0xf94009881d02d6) (w 0xd43c0408b810e 0x21c1f287c90116 0x1fda043c00b0036 0xd6a045c829122e)) (q (w 0xcfc03d409787ca 0x25c6e987cb0352 0x244b688e30f86 0x27cc3e9877704ba) (w 0x21c005801b07ca 0xb7a03dc01306ce 0x21404bc2150926 0x57467786bd1236)))))))) (q (q (q (q (q (q (q (w 0x25b440b87ed1ba6 0x1e044e4825b0012 0xd9c03d881f0f92 0x21c005801b0026) (w 0x6b42b4804080f7 0x247c00f81a705d6 0x1f243ed87270542 0xdc009881d0036)) (q (w 0x15540b9816b08aa 0x207c03d80a90fda 0x272440b80fd04b6 0x21c005801b0f92) (w 0x2c00d87c90fb2 0x374c41440419106 0xc1c413407b8fee 0x9bc3e940858026))) (q (q (w 0x1f4a043c00b0036 0x1e404340999a9e 0x117c12440878016 0x2dec573839502b6) (w 0x6c00482250a02 0x2c2ae80fd0082 0x1dda04fc8d309ae 0x1c0c335809f00d6)) (q (w 0x6c3908ce50df6 0x1ae00580870aba 0x5ac004871b0945 0x27e26b801b01c2) (w 0x27c051c4c7003d 0x2e34381866b0082 0x18f407e88d3020e 0x2c26b88570df6)))) (q (q (q (w 0x4401d81ad045a 0x954035803b035a 0x6c0b98099010e 0xe546c940118016) (w 0x15a41168009028a 0x6c3e9825b01fa 0x1b4c00580410022 0x1ae005801b0fa6)) (q (w 0x11640e3837b07f1 0x2dec573897d0a42 0x14046ac8cf917ba 0x234c359866b0012) (w 0x1bec380870310f6 0x1ac2ae84d70976 0x2c00d80fd0022 0x345c32f40118082))) (q (q (w 0x33cc1fa8305114a 0x1482035c54910f6 0x1b6c0cc40878396 0x68424d817500d6) (w 0x14045098d59093a 0xc141bd80a080d7 0x33cc0e38d0312fa 0x1abc359887b0dbe)) (q (w 0x2cdc03540998a92 0x11642c78c250132 0x1ae28085490b1a 0x96c4e482cb0f05) (w 0xd4465e40998442 0x2b94170831303d6 0x116428085490942 0x7ac64d8312813f))))) (q (q (q (q (w 0x21ec57686df19e6 0x5ac04f86af0d66 0x6b41168b8d0132 0x132c26c823509b6) (w 0x1144612801b00d6 0x163c145858d08b2 0x1ca2035c5010a92 0x309403587211392)) (q (w 0x1f2a035c01b0a02 0x160204cce53006e 0x2d0400f827b16ee 0x246c6ac8099072a) (w 0x6c035870d10c6 0x4244c9830480d7 0xea41a883df0cbe 0x234c6798b891586))) (q (q (w 0x7e41b9868d10f6 0x2db4357801903ce 0x356408b8b071bc6 0x266280854902e2) (w 0x11641ef80ff0909 0x25f41a8837b06e6 0x1b7c5ee8b891a8a 0x1acc43d88d30d52)) (q (w 0x127415986af0d6e 0x1a0204fc5010a92 0xbcc20f8adb0536 0x2f7404f81751922) (w 0x2862a485011712 0x394c050808f0f05 0x100c04f816b0a82 0x159c11a809905de)))) (q (q (q (w 0x1ac2b481ad0aca 0x2c00d80410022 0x15456d841e811f 0xdec1d4862d0406) (w 0x126c4be852105e6 0x218c48d86db0342 0x5d404786bd10f6 0xbbc201809f02d6)) (q (w 0x159c0d682350132 0x6c03585650ad2 0x2c28080110082 0x15612d803a8023) (w 0x2d72008c01108c1 0x44004408f84f2 0x1fd417684b48023 0x209c1ca890907d6))) (q (q (w 0x4c1b382831392 0xf7404281728133 0x6fc02889ce813f 0x20c3fa82df05da) (w 0x54c02d8031053e 0x20ec0428827013e 0x96c128801f0132 0x4400d80130fa2)) (q (w 0x1f42018c00b0082 0x14600d8013068e 0x6b41168df10de5 0x8ac0ed82d904ea) (w 0x3f400a836700e2 0x14441383950aba 0x54c04c883b0062 0x1f4412d8251003e)))))) (q (q (q (q (q (w 0x104008801b0026 0x94400f84c70016 0x4c00887d10082 0x1f444e4800b0036) (w 0x4c008800b0036 0xc620985788023 0x502020c01306cd 0x4c3a7405190aa)) (q (w 0x20e0ca819c80b7 0x1f4a042c3590649 0x10c400f409983f6 0x2d044e980aa813f) (w 0x2d2c28682c68143 0x1934318822d0c5e 0x2ae44d88590e02 0x2a040c1fd0101))) (q (q (w 0x8b457640af843e 0x2a059c0fd0ac6 0x33c04440b5856a 0xf4c6a98429045e) (w 0x205c25084d9078a 0x74c1458065166e 0x31dc5bc82c3004e 0x19345ed8a431a36)) (q (w 0x18dc42c85bb10d6 0x7c098823b0c62 0x229c01f881f1d32 0x207426e81fd02d6) (w 0x1c9c0548013052a 0xfe00d800b0fb6 0x22140d681a308b9 0x147c61186dd0ac6)))) (q (q (q (w 0x207440f812b06ea 0xbc403440898026 0x8940d680a5045a 0x229c3c08dc10012) (w 0x2c01f87470e4e 0x4c40e80fd0036 0xc0c5148c7880d3 0x8242aa89af1d7e)) (q (w 0x2743c0825d0012 0x7c22681210272 0x207c2ce8e990b36 0xfc3a3837500d2) (w 0x4c40e801b0016 0x1a601f874708c2 0x1e0412e80890389 0xfc3a3856f114e))) (q (q (w 0x1a427d8013103a 0x23d41818ebe8113 0x9740048555135e 0x11841ba809d0f02) (w 0x13ec07e8013103a 0x4ea05cc01b0016 0x26bc75f848b0606 0x1e0412e80090aaa)) (q (w 0x20741ba8139013a 0x6c00580fd0026 0x13242be84030106 0x207c74c801f0172) (w 0x1d1c03484fb0112 0x27b43f64069807e 0xfe01f874700d2 0x1a637585b70db9))))) (q (q (q (q (w 0xfc00983d51039 0x3b402280cc807f 0x10fc191404581d2 0x27600987e28113) (w 0x2e619c8279024d 0x6c00580ef0019 0xc2a05dc22d0992 0x2ec02f40bd82a2)) (q (w 0x2ec17781ac8177 0x2e45cb80b9085a 0x2ee167801e8173 0x401f80a90171) (w 0x24c06a85d28173 0x195c117839f0716 0x136417b8d530852 0x2424e81770942))) (q (q (w 0x6445ed8b79004e 0x16ec4358d1b18ee 0x5ac11d86390c6e 0x1f94009883b03fa) (w 0x2c00680010e62 0x229c00640278036 0x1072049c01b0016 0xc6c18e8129067a)) (q (w 0x209c18180b7175e 0xfc1868043025e 0x19b44dc872f0002 0xc4431b85bb0c72) (w 0x4a40bd4043805a 0xac0c681e9016e 0xb40218e490932 0x2c006817d0026)))) (q (q (q (w 0x16ec31c89b90036 0x10a2015c88d0c6e 0x3a407680d1001e 0x100c0cd801f0262) (w 0x128427184d10762 0x21ac0158e49166e 0x223431c86370b7a 0x24c04e800d02fa)) (q (w 0x401f81510026 0x29a015c01b0016 0x6b415a81b500ca 0x6c00580a90056) (w 0x2c01e800c8057 0x2fec2f5813f0036 0xb4c5d1864b112e 0x2fec44b8bed03d2))) (q (q (w 0x2c0068ba30c96 0x6b4037802d8036 0x6c005800d164e 0x2c00680ab027e) (w 0x4fc009872f0036 0x1cba015c0930056 0x108c026403d8026 0x2f406e84be8087)) (q (w 0x340be80130056 0x2c01381510aa2 0xae000803f0036 0x34453803d0155) (w 0x4fc013801b0016 0x32026c0b10056 0x4fc00d800b164e 0xf401640658056))))))) (q (q (q (q (q (q (w 0x106c3258c1d19da 0x194026801f1746 0x2c00680270056 0x3ae400f40278036) (w 0x2c00680270172 0x21a40d6402b8036 0xfc015844312de 0x192c42a81650002)) (q (w 0x9c05c800d1b96 0xae09f801b0016 0x132405c886b0de5 0x9c000803f0656) (w 0x6c005800d0056 0x2c05c800d0046 0x712006c0270036 0xfc3e4402384ba))) (q (q (w 0x560098014804f 0x9a015c01302bd 0x12c008402d830e 0xfe14c80268023) (w 0x1c2025c81106cd 0x8641f6404d89b6 0x1c6155800a80cb 0x2a049c2a50015)) (q (w 0xab400540a78576 0x2ae157800a8153 0x2a058c5a10015 0x167c00540b98b3a) (w 0x2e2cd800a817b 0x7a061c5870685 0x9f400f40c58506 0x3460a9801e819f)))) (q (q (q (w 0x7a069c155003d 0x340c5a6401f84f6 0x1acc43d86df19de 0x1426d8a130d5e) (w 0x2c0ef80bc81ab 0x37605a826881b7 0x15546db801301b5 0x22d400440e784a6)) (q (w 0xbb43e984d70aba 0x3b600f857e81d7 0xdd43a288ff0992 0x155428080d502b2) (w 0x389414580eb0012 0x32d43e1800501ce 0xe843e540d584a6 0x32d43e1800501aa))) (q (q (w 0x39e063802281ab 0x8c00483750905 0x1cf411080e70fa6 0x1f0c0be800501aa) (w 0x11e43bb40d5996a 0x1ddc0b5849d01aa 0x7c65640e781aa 0x3b2075c4f5150a)) (q (w 0x3ac59485170786 0x2dd477f82e90012 0x132458b87c10e42 0x1aa44478c4909b6) (w 0x1ea411682370c72 0x1426b87d3046a 0x3543bb816b01ce 0x13ec26783cc81d7))))) (q (q (q (q (w 0x2bc05e800b047a 0x21ec200815a815f 0x15f45cf87ca81db 0x15545f980ed015e) (w 0x223c07580f30012 0x8dc318863910f6 0x8d462487a9045a 0x132426b84d90fa6)) (q (w 0x1c8458b87c301ce 0x5ac00280fd0f82 0xba057c0d50eee 0x2bc39e80d50026) (w 0xf4408f80c2805f 0x30e4538776815f 0x1f40ee8e370b01 0x79459b86b90c76))) (q (q (w 0xbc01380050dba 0x121c085805881ab 0x4cc20187a9015a 0x1c84195857d040a) (w 0x17ac01780270f82 0x14740ff81830d46 0x13240bb86dd03ca 0x12bc06a84d90996)) (q (w 0x220c39e800501fa 0x16601780270d7a 0x743e183e30109 0x148c52181f106de) (w 0xc04441873d00b2 0x140178027095a 0x184c35e816b01fa 0x100c2d6401d8dba)))) (q (q (q (w 0xcac2be8bdb0266 0x16f426484d90a32 0x5e431c806301de 0x1ea403e8061045a) (w 0x220c05a80a70e7a 0x140400580b90242 0x1f04390801d09f6 0x184c002802f004e)) (q (w 0x136c00f85848017 0x9c1b480050992 0x386c3d4401d805e 0x9a02cc01f019e) (w 0x18ec02c802f0496 0x7600e8b370d72 0x2c42a891b00ad 0x2e0b58005003a))) (q (q (w 0x27c4733854f11d9 0x32c401780271ce6 0x1ddc0058008803b 0x94c1a5400b803a) (w 0x15e05a8240805f 0x2c3e9801d0185 0x2d405c400b800a 0x2f200ec4fb0a02)) (q (w 0x2a4030405980e2 0xfec02c40858156 0x2260448eee80b3 0x1604714809f0671) (w 0x1860698060814f 0xb52054c1dd01b9 0x2ac14340ad842a 0x3cc48440ab85b2)))))) (q (q (q (q (q (w 0x2f612c828e8173 0x30e00688a700b5 0x34023c0470ea1 0x35600584610186) (w 0x1ddc00684610e6d 0x15c0d640d581aa 0xa3c16482ed014a 0x4023805b04a6)) (q (w 0x35400580270046 0x401780d48003 0x5ac26b80e08003 0xbe03880008047) (w 0xbc120824f0001 0x209c465806e8003 0x6b406180130022 0x229c0b58413000e))) (q (q (w 0xb140e781b08023 0x1c1c32586270006 0x7bc2728a8300a2 0x229c04e803d0022) (w 0x902001c16b0826 0x264a008c2550136 0xed40488bb9089e 0x864145838d047e)) (q (w 0x19345e48caf1726 0x18dc42c868d10d6 0x440d680df0c62 0x1f9400982551076) (w 0x5ac00180990e62 0x2c013800101fa 0x1b2c0f680648007 0x21a410c8c4f01ca)))) (q (q (q (w 0x32bc38d8779045a 0x15c3ba401199e2 0x1c1c329863b0022 0x95402086ab0af2) (w 0x43c584130026 0x2c01380030e6e 0x4605a89ca8007 0x51a017c1050d9d)) (q (w 0x1c0407d8b4b1726 0x105c203863d0c9a 0x226c003863110b2 0x440d6822d0ac6) (w 0x5ac453809d007a 0x1e00580c30002 0x16ec3268c6d0321 0x1bc06f863710b2))) (q (q (w 0x9541f2816b00ee 0x46009883b03fa 0x7f40b5813911b9 0x794096822680a3) (w 0x1b7c5a58bc9059a 0x136c0408d6b0c9a 0x20ec0fe80510022 0x1d443f287310026)) (q (w 0xc005800102d6 0x1aac6d24007800e 0xf9403b878b0026 0xe00180070e6e) (w 0x15e438386531dd9 0x1aac00182550836 0x43c587370026 0x2a001c0070016))))) (q (q (q (q (w 0xe0018007801a 0x15fc2c0809f1341 0xfac47d4011803e 0x35ac36f8e6f0896) (w 0x15fc2c084c9013e 0x7f4000816b003e 0x2c001801100be 0x16c0508e6e80af)) (q (w 0x2164447864d0756 0x402b8bb10c72 0x1b402e40578016 0x10fc5cb8bba80bb) (w 0x144009805d0afa 0x2ec00180270002 0xc02b80270016 0x290c6ff861280a3))) (q (q (w 0x4b41b981d701b2 0xb340a181e5036e 0x193436f86230df2 0x59c0f784db1ad6) (w 0x38c2bd834080af 0x39bc1f5836c80bb 0x33c0d6889b0026 0x100c04f805d0afe)) (q (w 0x2c028805700b6 0x17601380030002 0x160426480cf0071 0xe6001805d0afa) (w 0x18dc43583e506ed 0x15f40d684c91136 0xe41b480770042 0xc000805700b6)))) (q (q (q (w 0x2010c00b00a2 0x2c02880211d72 0x14cc2c04007800e 0x1dea010c01f0afe) (w 0x84020841913da 0xe444180268073 0x1ddc00080030e6e 0x1a43bd4003800e)) (q (w 0xc0b884db13da 0x1cdc3bb80010082 0x1c3bb800d000e 0x1bc57e81ac8007) (w 0xa2c10b80e4800f 0x1242e78ba919e2 0x2d045cc891302ea 0x266c003813901c2))) (q (q (w 0x1a14359866b0342 0x1c0c329863b0c02 0x9c01887070e02 0x103a01cc4d702fa) (w 0x5fc1038723005e 0x18ec0b4820103da 0x1c1c3298ba90c02 0x15e438086b30342)) (q (w 0xe400384d70836 0x5400080030016 0x25b43fb40078006 0x104421e8664805f) (w 0xc0c21c8d47080a 0xbc07e82ed06ea 0x1f940be80010012 0x1c3a88225002a))))))))) (q (q (q (q (q (q (q (w 0xc4f880270006 0x2c00680070ea2 0x1c00f80a6800f 0x4440ba80cc802b) (w 0x21a40748845045a 0x18ec30086a5035a 0x1a0434586850152 0x2841ca87230fae)) (q (w 0x9c11284150832 0x9744b689f10aaa 0x3402f80fd0272 0x1c0018001002a) (w 0x15bc015400d8016 0x1e0018007001a 0x24583801d076d 0xc0be836703ee))) (q (q (w 0xe009800b000e 0x7d441d4007806a 0x563ec8002801b 0x7625f825b0aa5) (w 0x145400a8003000e 0x4c00e40078082 0x1c0be80150006 0x560098340800f)) (q (w 0x1b4a00ece03076d 0xc020801f82f2 0xd0413b83b6804f 0xc06280148057) (w 0x6b42018044802b 0x13242738e5d0afa 0x16f44358c350de6 0x32cc09986390c6e)))) (q (q (q (w 0x4c3a7809d007a 0xc000801516b2 0x32003c027000e 0xc003801f0026) (w 0xb7c0698084800f 0x934001400d85ae 0x4c128802c802b 0x9e009883a803f)) (q (w 0x1e2c10a82590019 0x28c001402f80ce 0x1c01b4039800e 0xfec06d40458006) (w 0x4c2bf808f0b02 0x31fa024c49302de 0x17c70b85eb16aa 0xc000841500e2))) (q (q (w 0x1645e2405182d6 0x1442bf8279007e 0xc24980390092 0x1fda022c045000e) (w 0x18e444789d30fb2 0xd43c5816b10d2 0x2d42024c055035a 0x207c3a8800302da)) (q (w 0xe4022881f0092 0x11600380030002 0xc024c4930111 0xbf40294051800e) (w 0x85412c807105ae 0x1d44017878b0266 0x31cc5a8402f93e6 0x4017817d0026))))) (q (q (q (q (w 0x11402880070006 0x24c1398268805f 0x3406880aa808b 0x14e12c873680a3) (w 0x85439b405784b6 0x360338051001a 0x34001801500a5 0x126a006c0070006)) (q (w 0x1c6c00485e106ca 0x21ec05986b3006a 0x135c01886fb0e02 0x158c116801306ce) (w 0xbc000841b0006 0x5401d81ac802b 0x1d2200ac0070006 0x12f42ac88cb07b6))) (q (q (w 0x1cdc02d80c70e82 0x15c0178001002a 0x32c1fc40158006 0xa2c042826500c6) (w 0x48c6d34031857e 0x13ec01882dd0162 0xdd468081890a3e 0x27cc4b687270fda)) (q (w 0x1c0c33586fb0c7a 0x135c2bc87050d52 0x1c10a80010836 0x8b401785630006) (w 0xc402281ac8063 0x1e02018c0070006 0x15c020803113e6 0xfe2018c0150006)))) (q (q (q (w 0x624502848b0202 0x19ac3548bad0902 0x1d04381870506ea 0x16c10384d70af2) (w 0xc43a387170e6e 0x1c00182bf002a 0xbc000800d0836 0x561278002801b)) (q (w 0x1c001806700a1 0x7e4f9801e8063 0xee0188003057e 0x106c01d84d714e9) (w 0x5ac01780010062 0x28c20d8a748063 0x54018805b09ae 0x1c001800102d6))) (q (q (w 0x2a42006c00d005e 0x24c027401584e6 0x6b2018c0d7035a 0x324018403b809e) (w 0x15e4383860101d2 0x4cc20d804109ae 0x128400780cc8063 0x158c06b804309a2)) (q (w 0x2164380863710d6 0x16f4489841b01d2 0xbc0b5823b0c72 0xec01e809d0002) (w 0x16f407480c900e2 0xc40b5823b0c72 0x106c0998003000e 0x3401c802f0002)))))) (q (q (q (q (q (w 0x401c8031114e 0x3401780070006 0xe229815a8003 0x4c020804d0699) (w 0x7c00240078002 0x3601a800a800b 0xe4c2b2845916f5 0x3e32f86630752)) (q (w 0x309412f854105f5 0xf7c007830508aa 0x33cc5ee8b8908a2 0x79c346887b11a6) (w 0x356c1bd83730d5e 0x136c6f18501093a 0x5c407e8001000e 0x2e4188800f8012))) (q (q (w 0x7e000801b0016 0x1c67787fd0aa9 0x400d800b04b2 0x1c107800e805f) (w 0x1454015400f8002 0x400d800b000e 0x1abc43d802e8057 0x1e2c3fb81d90012)) (q (w 0x7c007802b103e 0x743bd400f800e 0x6c005801f000e 0x4003820f0002) (w 0x6c005800f0856 0x400380790002 0x762808c22801f 0x40038263001d)))) (q (q (q (w 0x400d800c800f 0x1ac02a8f00801b 0x343c587810012 0x6c00580070082) (w 0x2b6c171400f8002 0x2dec6bb852108fe 0x1aa44be850115ce 0x234c34286b30cd6)) (q (w 0x1c0438187050012 0x135c20984bb0df6 0x1043bc871b0f02 0x4007855d001a) (w 0x3e22883b8801b 0x218c48d83fd0935 0x7e38a870d0c76 0xae05b85ef063d))) (q (q (w 0x1c32017c0070145 0x380c0d68af71246 0xb2c145802f082a 0x6c0058259000e) (w 0xa5c3f640318002 0x19ac24b8d02806b 0x100c01a89e30d4e 0x25c0918031007e)) (q (w 0x6c0058259000e 0x245c41440318002 0x42b48259184a 0xe944548400806b) (w 0x7c2ed862905e6 0x8b401a870d0e22 0x1cc428080fd0ad2 0xd63fb80010fca))))) (q (q (q (q (w 0x2574056811300c1 0xd40d6809b157e 0xd6003806704b2 0xa6014813d0055) (w 0x7c2708b8d001d 0x3e07e8001045a 0x2afc05680d31565 0xa400781ad0136)) (q (w 0x1d1403d84d90996 0xd418882ed06ea 0x1404005825900ce 0x1d4400087e50e62) (w 0x70c045400f800e 0x1d4400781330472 0x9640068031103e 0x4020801b0016))) (q (q (w 0x397c3bd400f8012 0x4cc11c81c30f06 0x1e2c3c087370042 0x2c003800f0082) (w 0x3e00680010036 0x342c04680870b1d 0xe6459c80730066 0x19ac17082f3072e)) (q (w 0xcdc46985c10d66 0x1c1c3808703180a 0x157427584bb0df6 0x7e07e84d70002) (w 0x30440b89611849 0x135c000855d0a02 0x7e004801f0fda 0x135c000855d0039)))) (q (q (q (w 0x10400f800906ea 0x34000801b0016 0x72c5b9401d801e 0xcc20f86cb03e6) (w 0xbcc1cb839900e6 0x234c2e0866b02ea 0x1c0c05f8c05066e 0x12ec07e86fb0e0e)) (q (w 0x1c6c3c0873709ae 0x157400e80410ef2 0x36000800d001e 0x29f400ec0af0795) (w 0x6c215800a803f 0x6c00540218002 0x1fdc4e787fc8053 0x9640b680bd0ab2))) (q (q (w 0x5c005402b8f16 0xac00380010036 0x11c4468639111e 0x5e000801b0016) (w 0x108406b84d70081 0x3cc7384017802e 0x6c00587f702da 0xa1c0dd402b8002)) (q (w 0x6c0058007029e 0x124c15440318002 0x132401584930062 0x400d800b162e) (w 0x18dc435849d000e 0x5c023816b00fa 0x2fcc001402b835a 0x18dc26884e310d6))))))) (q (q (q (q (w 0x35c04e803d0c62 0xac210802300fa 0x5400081ad002e 0x400d800b000e) (w 0x6c00580070146 0x6c005826f0002 0x229c01640038002 0x5e0108003002b)) (q (w 0x943d9822d0129 0x1c9c09580170f02 0x6c005802d0026 0x8400380fd0002) (w 0x20c01f40178006 0x840018017103e 0x5e6f48003800e 0x6b42b4824f01e9))) (q (q (w 0x21a431880011b2e 0x6c0058d97035a 0x5c007816b0002 0x62a007c0030746) (w 0x16c025807f1682 0x3c41d8011000a 0xc003800b0026 0x5c00083a30036)) (q (w 0x40178028800b 0x7419a8c3e8017 0xc3403d83d7003e 0xc000878b1a26) (w 0x1c024400f8082 0x1d2008c0010052 0x234c33586a901f2 0x1c0c38280190392)))) (q (q (q (w 0x393423a84d70df6 0x3c2ae841b1aca 0x10400485010022 0x6c0058003049e) (w 0x1c000802901fa 0xc2f88000801f 0xa2005c16b0016 0x18c200bc0011b2e)) (q (w 0x6b403e85690efe 0x4014824f002e 0x24007800b004e 0x5400640098022) (w 0x2e00280090006 0x36644618de500f9 0xf6c2018123102e 0xdc01f84cd097e))) (q (w 0x2c40f85530aaa 0x34009824f02fa 0x1400180070012 0x10052) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h10 h26 h28 h30 h44 h50 h52 h58 h60 h64 h81 h91 h105 h122 h123 h124 h125 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4117,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1202,(R (R Z2325 u105 105) u125 125),Z3458⟩,⟨(R u71 Z369 71),Z1541,(R (R Z2456 u44 44) u64 64),Z3707⟩,⟨(R u7 Z714 7),Z1765,Z2811,Z3876⟩,⟨Z973,Z2035,(R (R (R Z3207 u122 122) u125 125) u128 128),Z3990⟩⟩,⟨⟨⟨Z155,Z4139,Z155,Z155⟩,Z1225,Z2348,Z3528⟩,⟨Z526,Z1581,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3758⟩,⟨(R u71 Z751 71),Z1850,(R (R Z2881 u52 52) u64 64),Z3909⟩,⟨(R (R Z1044 u5 5) u17 17),Z2086,(R (R Z3262 u123 123) u128 128),(R Z4012 u115 115)⟩⟩,⟨⟨Z261,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2373,Z3610⟩,⟨Z588,Z1614,(R u37 Z2703 37),Z3789⟩,⟨Z778,(R u37 Z1908 37),(R u57 Z2924 57),Z3948⟩,⟨(R (R Z1127 u82 82) u85 85),(R Z2191 u44 44),Z3339,Z4065⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1461,Z2408,Z3645⟩,⟨(R (R Z646 u69 69) u73 73),(R u37 (R u1 Z1666 1) 37),Z2769,Z3829⟩,⟨Z805,(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57),Z3969⟩,⟨Z1182,(R u124 Z2261 124),Z3408,(R Z4093 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4123 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1209,Z2333,Z3498⟩,⟨(R Z410 u10 10),(R Z1548 u90 90),(R (R Z2460 u44 44) u64 64),Z3713⟩,⟨(R u7 Z722 7),Z1791,Z2824,Z3880⟩,⟨(R (R Z992 u28 28) u52 52),Z2053,Z3230,Z3995⟩⟩,⟨⟨⟨Z159,Z4145,Z159,Z159⟩,Z1229,Z2356,Z3536⟩,⟨Z546,(R u91 Z1585 91),Z2613,Z3762⟩,⟨Z764,Z1868,Z2888,Z3923⟩,⟨Z1077,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3319,Z4050⟩⟩,⟨⟨(R Z270 u5 5),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2378,Z3614⟩,⟨Z599,(R (R Z1630 u30 30) u64 64),Z2753,Z3805⟩,⟨Z788,(R u37 Z1913 37),(R u57 Z3010 57),Z3952⟩,⟨(R u7 Z1135 7),Z2203,Z3359,Z4070⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2415,Z3654⟩,⟨(R (R Z675 u10 10) u30 30),Z1723,Z2773,Z3833⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z3973⟩,⟨Z1187,(R u124 Z2268 124),Z3432,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,Z2340,Z3508⟩,⟨Z493,Z1557,(R Z2484 u128 128),Z3719⟩,⟨(R u71 Z733 71),Z1818,Z2841,Z3884⟩,⟨(R (R Z996 u28 28) u52 52),Z2057,(R Z3234 u64 64),Z4002⟩⟩,⟨⟨⟨Z163,Z4151,Z163,Z163⟩,(R (R (R u26 (R Z1309 u10 10) 26) u28 28) u30 30),Z2365,Z3563⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u91 Z1590 91),(R (R Z2617 u49 49) u52 52),Z3776⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),(R Z2906 u128 128),Z3935⟩,⟨(R Z1098 u30 30),(R (R Z2164 u105 105) u122 122),Z3325,Z4055⟩⟩,⟨⟨Z293,(R u91 Z1428 91),Z2385,Z3618⟩,⟨Z609,Z1635,(R u50 Z2758 50),Z3820⟩,⟨Z795,(R u101 Z1936 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z3958⟩,⟨(R u7 Z1145 7),(R (R Z2220 u105 105) u123 123),Z3380,Z4075⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1499 u85 85) u89 89) u125 125),Z2427,Z3663⟩,⟨Z688,(R u50 Z1728 50),Z2795,Z3841⟩,⟨(R u50 (R u26 Z882 26) 50),Z2022,(R (R Z3179 u58 58) u64 64),Z3979⟩,⟨Z1194,(R u37 Z2281 37),Z3437,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4133,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1221,Z2344,Z3514⟩,⟨Z506,Z1569,(R u50 Z2560 50),Z3746⟩,⟨(R u71 Z745 71),(R (R Z1839 u44 44) u52 52),Z2863,Z3897⟩,⟨(R Z1021 u83 83),(R u57 Z2074 57),Z3257,Z4007⟩⟩,⟨⟨⟨Z186,(R Z4161 u115 115),Z186,Z186⟩,(R (R (R u26 (R Z1313 u10 10) 26) u30 30) u58 58),Z2369,Z3569⟩,⟨Z576,Z1595,(R u124 Z2691 124),Z3783⟩,⟨Z774,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2911 u128 128),Z3941⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R Z2168 u105 105) u122 122),Z3333,(R Z4060 u115 115)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u124 Z1438 124),Z2392,Z3633⟩,⟨(R Z621 u5 5),(R Z1655 u128 128),(R u50 Z2765 50),Z3825⟩,⟨Z800,(R u101 Z1941 101),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z3964⟩,⟨Z1151,(R u124 Z2255 124),Z3386,Z4082⟩⟩,⟨⟨(R u71 Z363 71),Z1534,Z2435,Z3689⟩,⟨Z704,Z1749,(R (R Z2804 u114 114) u117 117),Z3868⟩,⟨(R (R Z938 u17 17) u27 27),Z2030,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3985⟩,⟨Z1198,(R u37 Z2294 37),Z3451,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4118,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1203,Z2329,Z3463⟩,⟨(R u71 Z370 71),Z1542,(R Z2457 u44 44),Z3708⟩,⟨(R u7 Z716 7),Z1773,Z2813,Z3877⟩,⟨Z976,Z2048,(R (R Z3208 u125 125) u128 128),Z3991⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,Z1226,Z2349,Z3530⟩,⟨(R u91 Z529 91),Z1582,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3759⟩,⟨Z758,Z1865,(R (R Z2884 u52 52) u64 64),Z3915⟩,⟨(R (R Z1046 u5 5) u17 17),Z2117,(R (R Z3263 u123 123) u125 125),Z4013⟩⟩,⟨⟨Z262,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2374,Z3611⟩,⟨Z589,(R (R Z1627 u28 28) u30 30),(R u37 Z2710 37),Z3791⟩,⟨Z779,(R u37 Z1910 37),(R u57 Z2925 57),Z3949⟩,⟨(R Z1128 u82 82),(R Z2193 u44 44),Z3351,Z4067⟩⟩,⟨⟨Z334,(R Z1469 u30 30),Z2409,Z3651⟩,⟨(R (R Z647 u69 69) u73 73),(R u37 (R u1 Z1672 1) 37),(R u50 Z2770 50),Z3830⟩,⟨Z809,(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57),Z3970⟩,⟨Z1183,(R u124 Z2263 124),Z3424,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1210,Z2335,Z3500⟩,⟨Z479,Z1553,(R (R Z2461 u44 44) u64 64),Z3715⟩,⟨(R u7 Z723 7),(R (R Z1813 u67 67) u97 97),Z2829,Z3881⟩,⟨(R Z993 u52 52),Z2054,Z3231,Z3997⟩⟩,⟨⟨⟨Z160,Z4146,Z160,Z160⟩,Z1231,Z2358,Z3545⟩,⟨Z551,(R u91 Z1586 91),Z2614,Z3763⟩,⟨Z765,Z1869,Z2892,Z3925⟩,⟨Z1080,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3321,Z4051⟩⟩,⟨⟨Z287,(R u91 Z1425 91),Z2381,Z3615⟩,⟨Z602,(R (R Z1631 u28 28) u64 64),(R u50 Z2754 50),Z3811⟩,⟨Z790,(R u37 Z1915 37),(R u57 Z3011 57),Z3953⟩,⟨(R u7 Z1137 7),(R (R Z2217 u105 105) u123 123),Z3372,Z4071⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1496 u89 89) u125 125),Z2418,Z3656⟩,⟨(R Z676 u30 30),(R u50 Z1724 50),Z2777,Z3835⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),(R Z3975 u115 115)⟩,⟨Z1189,(R u124 Z2269 124),Z3433,Z4104⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4130,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1217,Z2341,Z3509⟩,⟨Z494,Z1562,(R Z2485 u128 128),Z3721⟩,⟨(R u71 Z736 71),Z1819,(R (R Z2855 u115 115) u117 117),Z3885⟩,⟨(R (R Z1017 u82 82) u83 83),Z2059,(R Z3235 u64 64),Z4003⟩⟩,⟨⟨⟨Z164,Z4152,Z164,Z164⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2366,Z3564⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u91 Z1591 91),(R (R Z2618 u49 49) u52 52),Z3778⟩,⟨Z771,(R u101 Z1889 101),(R Z2907 u128 128),Z3937⟩,⟨(R Z1100 u30 30),(R Z2165 u105 105),Z3327,Z4056⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u124 (R u91 Z1429 91) 124),Z2386,Z3619⟩,⟨Z611,Z1644,(R u50 Z2760 50),Z3821⟩,⟨Z796,(R u101 Z1937 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z3959⟩,⟨(R u7 Z1146 7),Z2250,Z3382,Z4077⟩⟩,⟨⟨(R u7 Z343 7),Z1528,Z2430,Z3665⟩,⟨Z690,(R u50 Z1729 50),Z2799,Z3854⟩,⟨(R u50 Z883 50),Z2025,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3980⟩,⟨Z1195,(R u37 Z2285 37),Z3439,(R Z4109 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4135 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1222,Z2345,Z3515⟩,⟨(R Z514 u27 27),(R Z1574 u27 27),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3749⟩,⟨(R u71 Z746 71),(R (R Z1842 u44 44) u52 52),Z2869,Z3899⟩,⟨(R Z1022 u82 82),(R u57 Z2076 57),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨Z187,Z4163,Z187,Z187⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z2370,Z3570⟩,⟨Z577,(R u91 Z1597 91),Z2692,Z3784⟩,⟨Z775,Z1905,(R u57 Z2919 57),Z3944⟩,⟨(R (R Z1124 u82 82) u85 85),(R Z2169 u122 122),Z3335,Z4061⟩⟩,⟨⟨(R u71 Z320 71),(R u124 Z1439 124),Z2394,Z3635⟩,⟨(R Z625 u5 5),(R Z1656 u128 128),(R u50 Z2766 50),Z3826⟩,⟨Z801,Z1957,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z3965⟩,⟨(R u71 Z1163 71),(R u124 Z2257 124),Z3388,Z4085⟩⟩,⟨⟨(R u71 Z365 71),Z1535,Z2437,Z3692⟩,⟨(R u7 Z707 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2806,Z3873⟩,⟨(R (R Z943 u17 17) u27 27),Z2031,Z3204,Z3987⟩,⟨Z1199,(R u101 Z2304 101),Z3452,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4119,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1205,Z2330,Z3469⟩,⟨(R u1 Z398 1),Z1546,(R (R Z2458 u44 44) u64 64),Z3710⟩,⟨(R u7 Z719 7),Z1787,Z2815,Z3878⟩,⟨Z982,Z2049,(R (R Z3209 u122 122) u125 125),Z3992⟩⟩,⟨⟨⟨Z157,(R Z4142 u115 115),Z157,Z157⟩,Z1227,Z2351,Z3531⟩,⟨(R u91 Z538 91),Z1583,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3760⟩,⟨Z759,Z1866,(R (R Z2885 u52 52) u64 64),Z3918⟩,⟨(R (R Z1049 u5 5) u17 17),Z2122,Z3317,Z4015⟩⟩,⟨⟨Z264,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2375,Z3612⟩,⟨Z597,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3792⟩,⟨Z780,(R u37 Z1911 37),(R u57 Z2928 57),Z3950⟩,⟨Z1129,(R Z2194 u44 44),Z3352,Z4068⟩⟩,⟨⟨(R u7 Z335 7),(R Z1470 u30 30),Z2411,Z3652⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),(R u50 Z2771 50),Z3831⟩,⟨(R u26 Z875 26),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),Z3971⟩,⟨Z1184,(R u124 Z2265 124),Z3425,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4125,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1212,Z2336,Z3501⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1555,Z2474,Z3716⟩,⟨(R u7 Z725 7),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2830,Z3882⟩,⟨(R (R Z994 u28 28) u52 52),Z2055,(R Z3232 u64 64),Z3998⟩⟩,⟨⟨⟨Z161,(R Z4148 u115 115),Z161,Z161⟩,(R u57 (R u26 Z1242 26) 57),Z2361,Z3546⟩,⟨(R (R Z567 u10 10) u28 28),Z1588,(R (R Z2615 u49 49) u52 52),Z3764⟩,⟨Z768,Z1870,Z2897,(R Z3929 u115 115)⟩,⟨Z1089,(R (R Z2142 u10 10) u58 58),Z3322,Z4053⟩⟩,⟨⟨Z288,(R u91 Z1426 91),Z2382,Z3616⟩,⟨Z605,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2755,Z3817⟩,⟨Z791,(R u101 Z1933 101),(R u57 Z3013 57),(R Z3955 u115 115)⟩,⟨(R u7 Z1139 7),(R Z2218 u105 105),Z3373,Z4072⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1497 u85 85) u125 125),Z2420,Z3658⟩,⟨(R (R Z678 u10 10) u30 30),(R u50 Z1726 50),Z2793,Z3837⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),Z3976⟩,⟨Z1191,Z2271,Z3434,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1219,Z2342,Z3510⟩,⟨Z497,Z1563,(R Z2486 u128 128),Z3722⟩,⟨(R u71 Z740 71),Z1822,Z2859,Z3886⟩,⟨(R (R Z1018 u82 82) u83 83),(R u57 Z2067 57),(R Z3236 u64 64),Z4005⟩⟩,⟨⟨⟨Z184,(R Z4158 u115 115),Z184,Z184⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z2367,Z3566⟩,⟨(R (R Z571 u28 28) u44 44),(R u91 Z1592 91),(R Z2620 u49 49),Z3780⟩,⟨Z772,(R u101 Z1891 101),(R Z2909 u128 128),Z3939⟩,⟨(R Z1101 u30 30),(R (R Z2166 u105 105) u122 122),Z3328,Z4057⟩⟩,⟨⟨(R u7 Z312 7),(R u124 (R u91 Z1430 91) 124),Z2388,Z3620⟩,⟨Z612,Z1653,Z2762,Z3823⟩,⟨Z798,(R u101 Z1938 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z3960⟩,⟨(R u7 Z1148 7),Z2251,Z3384,Z4078⟩⟩,⟨⟨(R u7 Z344 7),Z1529,Z2432,Z3666⟩,⟨Z701,(R u50 Z1732 50),(R (R Z2800 u114 114) u117 117),Z3861⟩,⟨(R u50 (R u26 Z884 26) 50),Z2028,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3983⟩,⟨Z1196,(R u37 Z2290 37),Z3443,Z4110⟩⟩⟩,⟨⟨⟨⟨Z141,Z4136,Z141,Z141⟩,Z1223,Z2346,Z3519⟩,⟨(R Z519 u27 27),(R Z1579 u27 27),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3752⟩,⟨(R u71 Z748 71),(R (R Z1843 u44 44) u52 52),Z2875,Z3901⟩,⟨Z1025,(R u57 Z2080 57),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4164,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u91 Z1373 91),Z2371,Z3589⟩,⟨Z579,(R u91 Z1598 91),(R u124 Z2693 124),Z3786⟩,⟨Z776,(R u37 Z1906 37),(R u57 Z2921 57),Z3945⟩,⟨(R (R Z1125 u82 82) u85 85),Z2170,Z3337,Z4063⟩⟩,⟨⟨(R u71 Z321 71),(R u124 Z1440 124),Z2395,Z3642⟩,⟨Z628,(R Z1657 u128 128),Z2767,Z3827⟩,⟨Z803,Z1958,(R u57 Z3106 57),Z3966⟩,⟨(R u71 Z1165 71),(R u124 Z2259 124),Z3390,Z4087⟩⟩,⟨⟨(R u71 Z366 71),Z1536,Z2439,Z3696⟩,⟨(R u7 Z710 7),(R (R (R Z1762 u66 66) u97 97) u114 114),Z2807,Z3874⟩,⟨Z970,Z2033,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3988⟩,⟨Z1200,(R u101 Z2311 101),Z3454,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z4122 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1206,Z2332,Z3472⟩,⟨(R u1 Z405 1),(R Z1547 u90 90),(R Z2459 u64 64),Z3712⟩,⟨(R u7 Z720 7),Z1788,Z2817,Z3879⟩,⟨(R Z991 u28 28),Z2051,Z3211,(R Z3994 u115 115)⟩⟩,⟨⟨⟨Z158,Z4143,Z158,Z158⟩,Z1228,Z2353,Z3534⟩,⟨(R (R Z541 u67 67) u73 73),(R u91 Z1584 91),Z2612,Z3761⟩,⟨Z761,Z1867,Z2886,Z3921⟩,⟨Z1076,(R (R Z2138 u44 44) u58 58),Z3318,Z4016⟩⟩,⟨⟨(R Z269 u5 5),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2377,Z3613⟩,⟨Z598,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2722 u49 49),Z3801⟩,⟨Z787,(R u37 Z1912 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3951⟩,⟨(R u7 Z1132 7),(R Z2195 u44 44),Z3353,Z4069⟩⟩,⟨⟨(R u7 Z337 7),(R Z1472 u30 30),Z2414,Z3653⟩,⟨(R (R Z673 u10 10) u30 30),Z1712,(R u50 Z2772 50),Z3832⟩,⟨(R u50 Z877 50),(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z3972⟩,⟨Z1186,(R u124 Z2266 124),Z3427,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4128,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1213,Z2339,Z3506⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1556,(R Z2482 u128 128),Z3718⟩,⟨Z728,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2832,Z3883⟩,⟨(R (R Z995 u28 28) u52 52),Z2056,(R Z3233 u64 64),Z4001⟩⟩,⟨⟨⟨Z162,Z4149,Z162,Z162⟩,(R u57 (R u26 Z1245 26) 57),Z2362,Z3550⟩,⟨(R (R Z568 u10 10) u44 44),Z1589,(R (R Z2616 u49 49) u52 52),Z3775⟩,⟨Z769,(R u37 Z1874 37),Z2904,Z3931⟩,⟨(R Z1097 u30 30),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3324,Z4054⟩⟩,⟨⟨Z289,(R u124 (R u91 Z1427 91) 124),Z2383,Z3617⟩,⟨Z606,Z1634,Z2757,Z3818⟩,⟨Z794,(R u101 Z1934 101),(R u124 Z3098 124),Z3956⟩,⟨(R u7 Z1143 7),(R (R Z2219 u105 105) u123 123),Z3375,(R Z4074 u115 115)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2424,Z3661⟩,⟨Z682,Z1727,Z2794,Z3840⟩,⟨(R u26 Z881 26),Z2011,Z3158,Z3978⟩,⟨Z1193,(R u37 Z2278 37),Z3436,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4132,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1220,Z2343,Z3512⟩,⟨Z500,Z1568,(R Z2487 u128 128),Z3724⟩,⟨(R u71 Z742 71),Z1831,Z2862,Z3895⟩,⟨(R (R Z1020 u82 82) u83 83),(R u57 Z2070 57),Z3237,Z4006⟩⟩,⟨⟨⟨Z185,(R Z4160 u115 115),Z185,Z185⟩,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z2368,Z3568⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1594,(R u124 Z2690 124),Z3782⟩,⟨Z773,(R u101 Z1895 101),(R Z2910 u128 128),Z3940⟩,⟨(R Z1102 u30 30),(R (R Z2167 u105 105) u122 122),Z3331,Z4058⟩⟩,⟨⟨(R u7 Z314 7),Z1437,Z2389,Z3632⟩,⟨Z615,(R Z1654 u128 128),(R u50 Z2764 50),Z3824⟩,⟨Z799,(R u101 Z1939 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z3961⟩,⟨(R u7 Z1149 7),(R u124 Z2252 124),Z3385,Z4079⟩⟩,⟨⟨(R u71 Z362 71),Z1530,Z2434,Z3670⟩,⟨Z703,Z1734,(R (R Z2802 u114 114) u117 117),Z3866⟩,⟨Z924,Z2029,(R (R Z3183 u30 30) u58 58),Z3984⟩,⟨Z1197,(R u37 Z2291 37),Z3446,Z4112⟩⟩⟩,⟨⟨⟨⟨Z152,Z4138,Z152,Z152⟩,Z1224,Z2347,Z3524⟩,⟨(R u91 Z525 91),(R u91 Z1580 91),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3756⟩,⟨(R u71 Z749 71),(R (R Z1844 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3907⟩,⟨Z1032,(R u57 Z2083 57),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4167,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2372,Z3609⟩,⟨Z581,Z1606,(R (R Z2696 u114 114) u115 115),Z3787⟩,⟨Z777,(R u37 Z1907 37),(R u57 Z2922 57),Z3946⟩,⟨(R Z1126 u85 85),Z2189,Z3338,Z4064⟩⟩,⟨⟨(R u71 Z331 71),Z1447,Z2401,Z3644⟩,⟨Z635,(R Z1658 u128 128),Z2768,Z3828⟩,⟨Z804,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),Z3968⟩,⟨(R u71 Z1175 71),Z2260,Z3401,Z4089⟩⟩,⟨⟨(R u71 Z368 71),Z1540,Z2444,Z3701⟩,⟨(R u7 Z713 7),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2808,Z3875⟩,⟨Z971,Z2034,(R (R (R Z3206 u122 122) u125 125) u128 128),Z3989⟩,⟨Z1201,(R u101 Z2317 101),Z3456,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
