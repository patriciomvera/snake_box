import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2331633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033172047) (lf 155653) (lf 155653)) (lf 3959840803) (lf 53332555735073) (lf 3293455)) (node (lf 5436219409) (lf 1613893) (lf 66528037642281) (lf 3342685)) (node (lf 1318945) (lf 8707854109071898083468) (lf 110621361574202983892762670) (lf 647192)) (node (lf 129205167038635) (lf 8255168603) (lf 9372081034554964132026) (lf 13087752250))) (node (node (node (lf 4630618117) (lf 125358553464916) (lf 4630618117) (lf 4630618117)) (lf 4501275802401721630746) (lf 7181475939) (lf 3227941)) (node (lf 14161240211) (lf 98530627489893313900199942) (lf 62129722712165) (lf 3252619)) (node (lf 2617548835) (lf 62128917192721) (lf 508967238281003088) (lf 1597596)) (node (lf 3984766962290204688396) (lf 68725987057741) (lf 140754468831452) (lf 647232))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 35738356244511) (lf 1933541) (lf 3195197)) (node (lf 17593863946248) (lf 745551) (lf 110016824881924623630630988) (lf 1597447)) (node (lf 10773348923200854310916) (lf 14698586323) (lf 1007667) (lf 548904)) (node (lf 7449468967) (lf 139103322218653) (lf 9445881521099733975230) (lf 14227767363))) (node (node (node (lf 1302673) (lf 139654889193596) (lf 1302673) (lf 1302673)) (lf 35738356260897) (lf 1108016365720617126) (lf 3342663)) (node (lf 990879889489084556) (lf 5436448837) (lf 139104127590573) (lf 16107044871)) (node (lf 468400752277372964) (lf 51682885648406) (lf 8389615707) (lf 11543273516)) (node (lf 62126769446959) (lf 69825364451415) (lf 3227907) (lf 17046683715)))) (node (node (node (node (lf 548883) (lf 15435874383) (lf 548883) (lf 548883)) (lf 1564823) (lf 53332488618016) (lf 3277079)) (node (lf 14026940557) (lf 46734143692805) (lf 7449976939) (lf 3318163)) (node (lf 35736342700049) (lf 778319) (lf 140203907735727) (lf 15033171992)) (node (lf 1417261) (lf 14832853147) (lf 68726792364093) (lf 116560715481146))) (node (node (node (lf 188423) (lf 138552693194836) (lf 188423) (lf 188423)) (lf 104466155389082) (lf 7181459491) (lf 3309863)) (node (lf 14228357266) (lf 1035941177349128326) (lf 59930565189677) (lf 1105944)) (node (lf 2886000675) (lf 132506252353741) (lf 508966138500743216) (lf 14228357204)) (node (lf 96768634470540) (lf 12839492372788973043788) (lf 69826438225983) (lf 15033172032))) (node (node (node (lf 1122438) (lf 15301804132) (lf 1122438) (lf 1122438)) (lf 69823216705583) (lf 1892455) (lf 3326269)) (node (lf 1270064574955216914) (lf 12175328519692063703106) (lf 139104396091627) (lf 1695751)) (node (lf 56628003282983) (lf 8043744303020015894674) (lf 2056439) (lf 1695784)) (node (lf 12819243183) (lf 139103053652125) (lf 141304359002353) (lf 15033172035))) (node (node (lf 1695903) (lf 35738289143840) (lf 57731273498665) (lf 3260747)) (node (lf 4228128799) (lf 6241755205) (lf 1957999) (lf 16912449543)) (node (lf 1400875) (lf 9076798002144061571270) (lf 8523833403) (lf 13892943916)) (node (lf 35737416605713) (lf 105785658223678075989245982) (lf 3326211) (lf 14227767368)))) (node (node (node (node (lf 1335443) (lf 983119) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 141302345375905) (lf 3244315)) (node (lf 1812127763) (lf 55531042021381) (lf 7449960491) (lf 3178861)) (node (lf 10625756950164884619280) (lf 1827023) (lf 9372026984762365821102) (lf 983064)) (node (lf 33538393350181) (lf 16846119067) (lf 68726725247036) (lf 126456320278586))) (node (node (node (lf 1237127) (lf 131955757547606) (lf 1237127) (lf 1237127)) (lf 35738222026797) (lf 55531981545509) (lf 3309867)) (node (lf 47830836387863) (lf 468418346611163204) (lf 62129722662957) (lf 1105960)) (node (lf 11409866915) (lf 1728595) (lf 1153054011731837136) (lf 15436316774)) (node (lf 129754184654988) (lf 139103053766869) (lf 69826371108926) (lf 983104))) (node (node (node (lf 112711552966797) (lf 15436021862) (lf 112711552966797) (lf 112711552966797)) (lf 12819325103) (lf 495453140528414790) (lf 3309887)) (node (lf 981871590655615122) (lf 1925325) (lf 139104127639725) (lf 14228185172)) (node (lf 15503515811) (lf 6174711890) (lf 17114783959) (lf 15301640232)) (node (lf 12819226791) (lf 9298167940976408625308) (lf 141304291885296) (lf 15435874371))) (node (node (lf 1140957193) (lf 1597507) (lf 66527500754985) (lf 3211601)) (node (lf 6375596055) (lf 7315496973) (lf 69826572574823) (lf 1277976)) (node (lf 32438747488291) (lf 14564376788) (lf 16980599019) (lf 125355869110316)) (node (lf 62125695639569) (lf 140202833862815) (lf 3326217) (lf 16107044936)))) (node (node (node (node (lf 872488965) (lf 17046683727) (lf 872488965) (lf 872488965)) (lf 2287666513556575436826) (lf 9445746397716005126304) (lf 3211553)) (node (lf 369322658980085779) (lf 116561924366530) (lf 15906726059) (lf 3244399)) (node (lf 123156108132508) (lf 62128917192781) (lf 62129856913457) (lf 11544002604)) (node (lf 59927477723173) (lf 68725987057755) (lf 1153060609606910172) (lf 139650460008506))) (node (node (node (lf 40133315338245) (lf 125359358771296) (lf 40133315338245) (lf 40133315338245)) (lf 1423205656064114732) (lf 468429893160960036) (lf 3326257)) (node (lf 963857191810515078) (lf 468418346611146760) (lf 68726792429645) (lf 12483354682)) (node (lf 24741763391493) (lf 6107619411) (lf 1153054011731607728) (lf 17046929534)) (node (lf 3154468903) (lf 139103322218709) (lf 140204578693311) (lf 1597512))) (node (node (node (lf 647185) (lf 138554572243056) (lf 647185) (lf 647185)) (lf 140200551866527) (lf 135255904018630) (lf 3195205)) (node (lf 14832345243) (lf 1925315) (lf 139104396091597) (lf 15033491552)) (node (lf 26940786663433) (lf 14832804037) (lf 2023639) (lf 16912449576)) (node (lf 26941189365801) (lf 53332690034719) (lf 3162371) (lf 983107))) (node (node (lf 3288473609) (lf 811075) (lf 66527500738633) (lf 3178845)) (node (lf 14966595743) (lf 13758931085) (lf 69826438324271) (lf 524312)) (node (lf 96218878664867) (lf 6241869907) (lf 17114816731) (lf 138550008840236)) (node (lf 132503030833297) (lf 1843297) (lf 3162383) (lf 14227767375))))) (node (node (node (node (node (lf 286725) (lf 15034081376) (lf 286725) (lf 286725)) (lf 3959840787) (lf 53332622934096) (lf 3326223)) (node (lf 2951695242168969035784) (lf 46734412161093) (lf 62129453998121) (lf 3211615)) (node (lf 35736342749209) (lf 1695823) (lf 132507192090855) (lf 1695768)) (node (lf 129205167022243) (lf 14967087323) (lf 2072701) (lf 12482838586))) (node (node (node (lf 4630814725) (lf 126458065109076) (lf 4630814725) (lf 4630814725)) (lf 4501284809600976371738) (lf 6778806307) (lf 3326245)) (node (lf 1286291) (lf 98531217785703672605851654) (lf 68727060930667) (lf 3187075)) (node (lf 2885984291) (lf 101553310987325458780586000) (lf 508967238281003056) (lf 1278024)) (node (lf 3984766960640735870988) (lf 68725718556749) (lf 2089087) (lf 1695808))) (node (node (node (lf 40134926016521) (lf 139653010145376) (lf 40134926016521) (lf 40134926016521)) (lf 69823350956091) (lf 15839568068) (lf 3244349)) (node (lf 2147688456) (lf 876623) (lf 110016382146554406048989228) (lf 1105987)) (node (lf 1368103) (lf 14295916691) (lf 811091) (lf 1597480)) (node (lf 7449600047) (lf 139103053717709) (lf 9445881521099197104318) (lf 14228676692))) (node (node (lf 1433745) (lf 35738356162593) (lf 62129454243941) (lf 3162443)) (node (lf 1302559) (lf 6241787981) (lf 130307497500845) (lf 16107233392)) (node (lf 468396903785332744) (lf 47834259308566) (lf 8389615675) (lf 13087637548)) (node (lf 35737416605737) (lf 69825364418591) (lf 3252619) (lf 17047249022)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436734566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2023615) (lf 141302345490653) (lf 3326231)) (node (lf 11879587985) (lf 55530236715013) (lf 7315742819) (lf 3342687)) (node (lf 53328528744465) (lf 909391) (lf 140203773485287) (lf 15301640216)) (node (lf 26941055131685) (lf 14967070931) (lf 68727664902236) (lf 117660227125306))) (node (node (node (lf 319495) (lf 139652204838996) (lf 319495) (lf 319495)) (lf 137451705688234) (lf 106993846205060452603936802) (lf 3326247)) (node (lf 1237015) (lf 44535120453701) (lf 68726792478765) (lf 1277959)) (node (lf 3422871587) (lf 123709085556881) (lf 141303419363565) (lf 14362574934)) (node (lf 129754184655018) (lf 123709890978005) (lf 69827176546398) (lf 15301640256))) (node (node (node (lf 1207006482650996740) (lf 138553766936676) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 69823216705567) (lf 61029808365639) (lf 3211583)) (node (lf 102815008792731) (lf 1695949) (lf 132507057873069) (lf 1105999)) (node (lf 10846892702916925472774) (lf 1744981) (lf 2056403) (lf 14227767336)) (node (lf 11745452199) (lf 8265136760400524181660) (lf 141304359002337) (lf 15033983072))) (node (node (lf 1695919) (lf 292768064666468384) (lf 66528037642343) (lf 3293515)) (node (lf 6375612447) (lf 7315497029) (lf 62129856929895) (lf 16912539772)) (node (lf 32438747504683) (lf 9076798002144061571222) (lf 8255266875) (lf 116559775957036)) (node (lf 62126769446957) (lf 123710025195735) (lf 3350935) (lf 14362001480)))) (node (node (node (node (lf 1597587) (lf 1695864) (lf 1597587) (lf 1597587)) (lf 34638710399027) (lf 9445746397716005191888) (lf 3277083)) (node (lf 3422740499) (lf 97926090784102505085681668) (lf 7181459499) (lf 3195245)) (node (lf 10625756967207516225552) (lf 1958095) (lf 1974385) (lf 16912449560)) (node (lf 59926672416805) (lf 9224371956933029675162) (lf 141304224768237) (lf 131953878499386))) (node (node (node (lf 1368199) (lf 14362280022) (lf 1368199) (lf 1368199)) (lf 68723839311931) (lf 59930162274341) (lf 3326251)) (node (lf 10256777031044682629126) (lf 360328107062231048) (lf 68727060930637) (lf 11543085063)) (node (lf 24741763391523) (lf 5839167571) (lf 1153054011731837104) (lf 16107405424)) (node (lf 1433647) (lf 121510733455517) (lf 141304358985919) (lf 16912449600))) (node (node (node (lf 112161729937549) (lf 138553901154406) (lf 112161729937549) (lf 112161729937549)) (lf 12819325087) (lf 495453140528414758) (lf 3326271)) (node (lf 981886983952621714) (lf 1794255) (lf 139104396091621) (lf 14362001415)) (node (lf 15503581351) (lf 5704925252) (lf 2089207) (lf 15435874344)) (node (lf 16040452263) (lf 1826911) (lf 141304291885280) (lf 15436636262))) (node (node (lf 2214731789) (lf 565315) (lf 66528037642341) (lf 3244369)) (node (lf 6375858207) (lf 15906513101) (lf 62129856897071) (lf 327704)) (node (lf 58827831861283) (lf 15034163412) (lf 16980599003) (lf 126455380754476)) (node (lf 62126769446929) (lf 140202699612375) (lf 3178765) (lf 983112)))) (node (node (node (node (lf 2483101701) (lf 17047347326) (lf 2483101701) (lf 2483101701)) (lf 4501284810151336230954) (lf 9445746397715736690848) (lf 3326241)) (node (lf 1269907) (lf 125358554259650) (lf 16040943787) (lf 3285391)) (node (lf 123156108132496) (lf 62128917192777) (lf 62129856716849) (lf 12483526714)) (node (lf 2213825486369090469900) (lf 68725718605909) (lf 140754468946156) (lf 548928))) (node (node (node (lf 22541666164741) (lf 126458870415456) (lf 22541666164741) (lf 22541666164741)) (lf 1423205656265465900) (lf 486444291670442020) (lf 3195187)) (node (lf 18143619768329) (lf 647245) (lf 68726792429613) (lf 524295)) (node (lf 55528357437477) (lf 5839151123) (lf 1153054011597390000) (lf 11543085096)) (node (lf 4228243499) (lf 123709890928797) (lf 140203773386943) (lf 1695811))) (node (node (node (lf 647199) (lf 139654083887216) (lf 647199) (lf 647199)) (lf 17114325167) (lf 135255904018598) (lf 3227973)) (node (lf 10805813389) (lf 1925339) (lf 139104396091565) (lf 15301640199)) (node (lf 26940786647049) (lf 990910679573217476) (lf 2056315) (lf 17046683688)) (node (lf 35737416622125) (lf 69825498701911) (lf 3187075) (lf 1597560))) (node (node (lf 5435957257) (lf 1614019) (lf 66527500738601) (lf 3195229)) (node (lf 10671579287) (lf 15906611405) (lf 69826438291503) (lf 548888)) (node (lf 102816082665643) (lf 8255152219) (lf 17114816699) (lf 139649520484396)) (node (lf 131953275027628) (lf 53332690051153) (lf 3211535) (lf 14228774996))))) (node (node (node (node (node (lf 548869) (lf 15301640271) (lf 548869) (lf 548869)) (lf 1378133375235407890) (lf 53332622934048) (lf 3211543)) (node (lf 10805715085) (lf 55530505183301) (lf 66527500509225) (lf 3244383)) (node (lf 53328528793625) (lf 663631) (lf 140203907735787) (lf 14227767320)) (node (lf 1053937981860438178) (lf 14832853203) (lf 68727732019293) (lf 12482895930))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 105015911211163) (lf 7181492323) (lf 3211559)) (node (lf 1745043) (lf 98531217821735768159698950) (lf 62129722712109) (lf 3219847)) (node (lf 3422855203) (lf 101553901283135817486237712) (lf 508967238280806448) (lf 1278031)) (node (lf 3984766962290204639244) (lf 12839366271999406669900) (lf 69827243663455) (lf 14227767360))) (node (node (node (lf 40134926082057) (lf 126459138850916) (lf 40134926082057) (lf 40134926082057)) (lf 69823350956079) (lf 1876164) (lf 3277117)) (node (lf 1269787) (lf 876611) (lf 110016824881924623630434348) (lf 1597575)) (node (lf 25841275035683) (lf 14698602707) (lf 679987) (lf 589864)) (node (lf 11879702699) (lf 121510330736797) (lf 9445881518900173848766) (lf 14362001475))) (node (node (lf 1695889) (lf 35738221944865) (lf 66527500755045) (lf 3195211)) (node (lf 2214846491) (lf 7315529805) (lf 139104127393965) (lf 983047)) (node (lf 468400752277372936) (lf 51682885550102) (lf 8523833451) (lf 11543314476)) (node (lf 26941055115281) (lf 105784551419033653416149022) (lf 3285391) (lf 647240)))) (node (node (node (node (lf 1204359) (lf 16107044943) (lf 1204359) (lf 1204359)) (lf 1368215) (lf 141302345490593) (lf 3162395)) (node (lf 7674638256168252833928) (lf 55531042086981) (lf 7315742763) (lf 3195235)) (node (lf 53330676293657) (lf 1712335) (lf 140203773485231) (lf 15435874328)) (node (lf 33538124898341) (lf 16846151899) (lf 68727664902204) (lf 123157785346106))) (node (node (node (lf 581639) (lf 123159664394326) (lf 581639) (lf 581639)) (lf 137451705688218) (lf 1876069) (lf 3162411)) (node (lf 17044108140563) (lf 40136939708425) (lf 68727060930661) (lf 1278087)) (node (lf 3615787041520735256611) (lf 132505178579089) (lf 141303419363505) (lf 15033663584)) (node (lf 1062946280693907596) (lf 139103322218715) (lf 69827176546366) (lf 15435874368))) (node (node (node (lf 95118293082253) (lf 139653278580836) (lf 95118293082253) (lf 95118293082253)) (lf 11732696719620923834398) (lf 61029808365607) (lf 3244351)) (node (lf 102814874558611) (lf 1679555) (lf 139104127639781) (lf 1695879)) (node (lf 10847144907794593103878) (lf 51132995625029) (lf 16779231442) (lf 14362001448)) (node (lf 12819226795) (lf 9298167940976811344028) (lf 141304358904033) (lf 15301640259))) (node (node (lf 927837191354318982) (lf 35738289045536) (lf 62129454243881) (lf 3342667)) (node (lf 2080595991) (lf 5167947789) (lf 69826572574827) (lf 17046683655)) (node (lf 32438613270563) (lf 9076798001593970114710) (lf 8255135803) (lf 117659287601196)) (node (lf 35737416572945) (lf 140202833862875) (lf 3178761) (lf 15033172040)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 67624193466427) (lf 8302034753247350751392) (lf 3326235)) (node (lf 5570224147) (lf 97926681079912863791333380) (lf 4501501009324950700074) (lf 3309933)) (node (lf 123705863954589) (lf 1712209) (lf 62129856946257) (lf 17046683672)) (node (lf 59927477755949) (lf 1810525) (lf 141304224768221) (lf 12483231802))) (node (node (node (lf 1630343) (lf 138552827412566) (lf 1630343) (lf 1630343)) (lf 68723570860077) (lf 486445941139456068) (lf 3178801)) (node (lf 14429642899) (lf 468414498119122952) (lf 68727060930605) (lf 11543830572)) (node (lf 55528088969251) (lf 6107603027) (lf 1085498367919390896) (lf 1278072)) (node (lf 4228259887) (lf 139103053766813) (lf 141304358887615) (lf 17046683712))) (node (node (node (lf 253969) (lf 139653412798566) (lf 253969) (lf 253969)) (lf 17114325179) (lf 468430992672604198) (lf 3350935)) (node (lf 10805813403) (lf 1925327) (lf 132507057823949) (lf 14362402902)) (node (lf 1035923583015338118) (lf 6174711876) (lf 16577781975) (lf 16107044904)) (node (lf 16040583343) (lf 53332690034775) (lf 141304291786976) (lf 16107044931))) (node (node (lf 5435957261) (lf 581699) (lf 62129454227529) (lf 3342673)) (node (lf 10805829783) (lf 14832738501) (lf 69826572574767) (lf 11543085080)) (node (lf 10994736874783114616866) (lf 1794139) (lf 16980598971) (lf 131952938975276)) (node (lf 91882494582086001678942224) (lf 140202699579551) (lf 3195149) (lf 16912449608)))) (node (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 4501284810151336230938) (lf 9445746396616225063072) (lf 3178789)) (node (lf 10403111059) (lf 1630279) (lf 1126030764565946538) (lf 3309935)) (node (lf 123156108116112) (lf 53331750363153) (lf 62129722695729) (lf 1278016)) (node (lf 3984766962290204688420) (lf 53332555767885) (lf 140754468946140) (lf 1597504))) (node (node (node (lf 40133852209157) (lf 131956428636256) (lf 40133852209157) (lf 40133852209157)) (lf 1564735) (lf 486445941139210276) (lf 3309875)) (node (lf 2147688470) (lf 745549) (lf 59930162339885) (lf 1105984)) (node (lf 55528088969221) (lf 102157552558725185994768402) (lf 1007715) (lf 12482723880)) (node (lf 7449468971) (lf 139103322218701) (lf 9445881521099734106334) (lf 1597519))) (node (node (node (lf 647215) (lf 16912449656) (lf 647215) (lf 647215)) (lf 17114325151) (lf 130857387475110) (lf 3211591)) (node (lf 14832378013) (lf 1053962173398220994) (lf 132507057627309) (lf 15301927012)) (node (lf 57727649128457) (lf 1761367) (lf 8523849851) (lf 102266124582956)) (node (lf 35737416622121) (lf 53332690001951) (lf 3195139) (lf 16912449603))) (node (node (lf 3288604689) (lf 1630403) (lf 57731139051561) (lf 3244381)) (node (lf 12819095707) (lf 14832738445) (lf 110620845065368920025317422) (lf 1597464)) (node (lf 102815948431523) (lf 6241869851) (lf 16846250171) (lf 12482773050)) (node (lf 131953275027600) (lf 53332690051105) (lf 3244303) (lf 14362001487))))) (node (node (node (node (node (lf 286739) (lf 15302516836) (lf 286739) (lf 286739)) (lf 1564839) (lf 53332622835744) (lf 3227927)) (node (lf 11879456909) (lf 55531042054213) (lf 1925227) (lf 3277151)) (node (lf 53330676293663) (lf 647239) (lf 140203907735783) (lf 14362001432)) (node (lf 1053944579064422562) (lf 16846135515) (lf 68727731888189) (lf 13893058618))) (node (node (node (lf 73735) (lf 14228062292) (lf 73735) (lf 73735)) (lf 138001260044443) (lf 6913024035) (lf 3227943)) (node (lf 1745053) (lf 963883583311200390) (lf 68726792478821) (lf 196615)) (node (lf 6644080675) (lf 101553901350691461298487312) (lf 508967238012370992) (lf 1695900)) (node (lf 130303739125901) (lf 12839492374438441861196) (lf 69827243663423) (lf 14362001472))) (node (node (node (lf 79791760605864921497911300) (lf 131956697071716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 69823350956063) (lf 15839568068) (lf 3309885)) (node (lf 50031738707987) (lf 876635) (lf 110016824868412175078228012) (lf 1105992)) (node (lf 56627600613411) (lf 14430134419) (lf 67076786634802) (lf 647208)) (node (lf 11879702695) (lf 139103053717661) (lf 9408965512754617893054) (lf 14362894422))) (node (node (lf 1433759) (lf 35738289143856) (lf 57731273498697) (lf 3244363)) (node (lf 2214846487) (lf 5436448781) (lf 9298240007368016167116) (lf 1106040)) (node (lf 468400752277356552) (lf 122609976631447) (lf 8523833435) (lf 11543371820)) (node (lf 62125695672361) (lf 105785658228184424664121374) (lf 3293443) (lf 1695816)))) (node (node (node (node (lf 1335431) (lf 16107823216) (lf 1335431) (lf 1335431)) (lf 135252682260630) (lf 141302345474265) (lf 3195163)) (node (lf 1204243) (lf 46734412128261) (lf 7449960547) (lf 3228003)) (node (lf 53330676293649) (lf 1695943) (lf 8855513644349823500462) (lf 16107044888)) (node (lf 59926403964965) (lf 14698569883) (lf 68727664771132) (lf 125356808634426))) (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 137451504222362) (lf 59930162520133) (lf 3195179)) (node (lf 47830433718291) (lf 44535120437257) (lf 62129722662989) (lf 327687)) (node (lf 11476983971) (lf 132506252353681) (lf 141303419117745) (lf 15302099044)) (node (lf 129753983303820) (lf 123709890977949) (lf 69827176415294) (lf 16107044928))) (node (node (node (lf 112710479126669) (lf 131956831289446) (lf 112710479126669) (lf 112710479126669)) (lf 11732696719070832476190) (lf 61029808136231) (lf 3277119)) (node (lf 120409073885339) (lf 1794253) (lf 130307900350637) (lf 14227767303)) (node (lf 11745419427) (lf 50583239802948) (lf 17114783975) (lf 15033172008)) (node (lf 16040452267) (lf 9298167940976811278492) (lf 141304224686305) (lf 15302418532))) (node (node (lf 1187857) (lf 35738154827808) (lf 66527500755017) (lf 3178833)) (node (lf 4228112407) (lf 7315628109) (lf 62129856929839) (lf 17046757502)) (node (lf 58827831877675) (lf 123709622509781) (lf 17114833147) (lf 123156845821996)) (node (lf 62126769446953) (lf 140202833862871) (lf 3211529) (lf 15301640264)))) (node (node (node (node (lf 106663500726406) (lf 16913129596) (lf 106663500726406) (lf 106663500726406)) (lf 33539064487979) (lf 9445746397716005191840) (lf 3178785)) (node (lf 5570256915) (lf 125908377247941) (lf 16040960235) (lf 3211631)) (node (lf 123705863938193) (lf 53331750395977) (lf 62129856946225) (lf 1277992)) (node (lf 33538124849165) (lf 53332555817045) (lf 141304224653533) (lf 138550948364346))) (node (node (node (lf 22541129293829) (lf 139652339056726) (lf 22541129293829) (lf 22541129293829)) (lf 68723839311917) (lf 486445941139456036) (lf 3309873)) (node (lf 14429708439) (lf 468418346611163144) (lf 62129722466349) (lf 12482723847)) (node (lf 55528357404707) (lf 5704933395) (lf 9445818464107209818288) (lf 16912711804)) (node (lf 7449485359) (lf 123709890928845) (lf 140204578824415) (lf 589891))) (node (node (node (lf 385041) (lf 16107110512) (lf 385041) (lf 385041)) (lf 140200551866543) (lf 495453140528185382) (lf 3178821)) (node (lf 10537361549) (lf 1794243) (lf 132507057823917) (lf 15033171975)) (node (lf 26940786663461) (lf 14832836821) (lf 2023655) (lf 983080)) (node (lf 1450033) (lf 69825498701915) (lf 141304157569248) (lf 16107724912))) (node (node (lf 2214731785) (lf 680003) (lf 62129454227497) (lf 3293523)) (node (lf 12819112095) (lf 15906480325) (lf 69826438324327) (lf 12482723864)) (node (lf 10994736881380318601250) (lf 6376104027) (lf 17114816747) (lf 11543707692)) (node (lf 132503030849709) (lf 8265145767599913156766) (lf 3326221) (lf 17046683720)))) (node (node (node (node (lf 2483134469) (lf 123159530176596) (lf 2483134469) (lf 2483134469)) (lf 4501284810151336165402) (lf 6913040483) (lf 3195173)) (node (lf 14161207443) (lf 56630687899719) (lf 1941613) (lf 3342703)) (node (lf 1335331) (lf 62127843385361) (lf 62129722499121) (lf 1278019)) (node (lf 3984712917445207425036) (lf 68725987057749) (lf 139105000063196) (lf 589888))) (node (node (node (lf 22541666230281) (lf 15033368672) (lf 22541666230281) (lf 22541666230281)) (lf 35738356244527) (lf 15839568068) (lf 3178813)) (node (lf 1677901832) (lf 876621) (lf 68726792233005) (lf 548871)) (node (lf 55528357404677) (lf 14430150867) (lf 1007699) (lf 524328)) (node (lf 4228243495) (lf 123709890863261) (lf 9445881521099734106302) (lf 1695939))) (node (node (node (lf 9961593105864873607174) (lf 17046683768) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738356260913) (lf 135255433986214) (lf 3227975)) (node (lf 14832345229) (lf 1679437) (lf 139104127590605) (lf 15436144742)) (node (lf 216195324652584968) (lf 51682885648454) (lf 8389615723) (lf 11543248940)) (node (lf 62125695688745) (lf 69825498701855) (lf 3219847) (lf 16913031292))) (node (node (lf 5436088337) (lf 1728707) (lf 66528037642313) (lf 3277149)) (node (lf 14966579355) (lf 15906480269) (lf 110621361578709332567638062) (lf 589848)) (node (lf 129204227498147) (lf 6376087635) (lf 16846119099) (lf 12482797626)) (node (lf 131953275011216) (lf 53332689952801) (lf 3260687) (lf 14362992726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2431c1eb04cd 0xb72432c117022a 0x18d2433c5770af2 0x17c0fa85f90d46) (w 0x1632434c07d0c6b 0x21b62b1886b8466 0x17a600585eb0bd1 0x199a437c49f0881)) (q (w 0x2c16485e10d42 0x21ce269844090e3 0x21d61d883c305b9 0x178243bc34506d9) (w 0x17ea2f0c00b0bc6 0x2c02f85dd0d4a 0x21e609d84368bc7 0xcbc20c487b883e))) (q (q (w 0x21fe086826890fb 0x1102440c1d70a75 0xa041a9488389ae 0x17c2f58602910b) (w 0x17b2301c6610bd7 0x17c02385f90d46 0x222619f8368910f 0x222e1df83af05b9)) (q (w 0x7bc446c4f10a45 0x22462ba854c911f 0x166c2ce84d110e9 0x17ec352866490eb) (w 0x13ac449c05f0592 0x172c3d4489589e6 0x1e0435c8016912f 0x1f0e3e180169133)))) (q (q (q (w 0x166a317c6a50c5d 0x1a94307489b89c2 0x227619983528c1f 0x1b244fc4db0b35) (w 0x10e20e4c1c901ee 0x21d2450c41f08ca 0x14fc2c748758ade 0x22962b1858e9147)) (q (w 0x229e2ae84bb0b19 0x1662454c5070b7d 0x142403648ab8ade 0x127c1ca8598915b) (w 0x22c62708440915f 0xde01b80390e89 0x21d201cc1cd00d9 0x1cdc39c87190b96))) (q (q (w 0x15cc16e48758e5a 0x12340bb48b38ae2 0xe245ac19b034a 0xe6116822f01ee) (w 0x218245bc3db0b5d 0x8ba45cc5750af6 0x15442e048bb82fa 0x22fe2e588bd87de)) (q (w 0x1dba460c4930445 0x1e5a461c841046e 0x94411548c58462 0x232633282c8918f) (w 0x231a465c4f10a41 0x94c11648c782f6 0x231c03688cd8196 0x233e2e7889e918f))))) (q (q (q (q (w 0x234641285cf103d 0xac2469c54506a5 0xd8246ac2b500f6 0x123c21a48d78666) (w 0x1dc13648d98912 0x18408e48db80f2 0x73c11541198232 0x47624b851103aa)) (q (w 0x14a246ec55d0b19 0x177246fc1f30642 0x107c21b48e18d4a 0x176c33182c891c7) (w 0x198e2b788a88bb7 0xd6a454c47f0e45 0x40413448e58682 0x23a6281845891cf))) (q (q (w 0x193a475c4ad0b19 0x17c12785ff0d36 0x26c1c480d091db 0xbec24c82dc91df) (w 0x15fc07d80d091e3 0x1632479c22b0452 0x2fa47ac4370a7a 0x3ec06948f7808a)) (q (w 0x23ee220884c91f3 0x23f60e5812f030d 0x19a247fc0510361 0x19fc2f2c2c90bca) (w 0x240611882668cd3 0x4e40b3490383d6 0x241e26f8440920b 0x6bc06281690441)))) (q (q (q (w 0x242602280c2818b 0xd52485c28106a9 0xa1c44e490d850e 0x10e42a18352921f) (w 0x23e604e88f89223 0x582489c10d0179 0x11d421e49158286 0x107c21a4917850e)) (q (w 0x246e02281669233 0x199c164491d83de 0x30c08180b28ccf 0x177c02288f70c0a) (w 0x2c2ee87b50e2a 0x227409a813d066e 0x1f84376891106a6 0x177e2b7875b050e))) (q (q (w 0x244248fc31b0811 0x11e442f4921850e 0x22ca2efc56f0bbe 0x21343f1881b120e) (w 0x111a2efc56f0bbe 0xccc1a848b385f2 0x15bc2ef87f69247 0x19bc35185f88bbf)) (q (w 0x1440d7492580be 0x20ac0538738924f 0x9ba494c56f0bbe 0x107c228492b83c6) (w 0x17ee2fd805e925b 0x1152497c1eb04dd 0x51c22a4931853e 0x24d61e9836c9267)))))) (q (q (q (q (q (w 0xd4248cc2871231 0xe7c1a849378a7e 0x109421388709273 0x158c119858e9277) (w 0x24fe24f859e927b 0x23c2336c66d0591 0x9fc2ce859b070a 0x153c2a643858a96)) (q (w 0x196e350865a91e3 0x176635185d90015 0xd7a4a0c55d0b5d 0x6124a1c33907aa) (w 0x1e0443349458936 0x1ae403648678af6 0x25262ae858e928f 0xf361e882cf0799))) (q (q (w 0xf462a7850708b5 0xd8a4a5c31b0a51 0x14fc1a7494d8666 0x15242e1494f8b1e) (w 0x97403645c38b8a 0x222c38b45c584b6 0x60c11749518e86 0x2556055836092a7)) (q (w 0x14da4abc333069d 0x1c6a4acc5050996 0x14da3c0c7811116 0xe24116488b89ba) (w 0x1a6c2ff495b870e 0x1894352861e8bff 0x1a6e28585be8c3f 0x185a221c4d70885)))) (q (q (q (w 0x185e02f85f90d46 0x25761f183e11125 0x257e2be84990455 0x16fa4b0c55d0b15) (w 0x60411549638a0a 0x1e1c4a349658afa 0x1bbc2a9820e928f 0x17024b3c0310066)) (q (w 0x1a5a1c1c3870706 0xb2427e86650d4a 0x25a60bf81308ccb 0x8aa4b5c57d0455) (w 0x324110496d82fa 0x7e40fb806c92df 0x31606280e092e3 0x162a0e4c08b0391))) (q (q (w 0xf4c2e34973873e 0x25de0bf81aa92eb 0x14a427681f11125 0x120442349798a42) (w 0xa1c15a497b88f6 0x17762ee800a92fb 0x25fe2a9857b0b8d 0x238600588e10c09)) (q (w 0x18242ffc5ff00bd 0x260e20f84529303 0x364477498589e2 0x25160e7894491df) (w 0xaa2017c02f0091 0x9f4153404984fa 0xaa618883f6854f 0xa6a1fbc3130a21))))) (q (q (q (q (w 0x9fc1a4429b84f6 0x143e189850e8693 0x2e20aac03302a9 0x9ec14c40b98062) (w 0x144612a897e8533 0xc9a059c0290165 0xc141914327860a 0xa8601682a08647)) (q (w 0xa92151c02d0545 0x9c02342a5805a 0xa4e1398292808f 0xf921f3c30907cd) (w 0xc241f443e58612 0x1406185850087d3 0xa5227ec30b09f9 0xc14192429584e6))) (q (q (w 0x13fe18584fe864b 0xcf2215c2790855 0xac0a5433d84ee 0x536015814c8297) (w 0x1e02471c46511c5 0x1d244a847818f0e 0x221e013888692a3 0x47243dc46910f5)) (q (w 0x9e449d411d8626 0x199618586649277 0x247243ac72110e9 0x14ac1fb491d8906) (w 0x2a2dac5b5092e 0x17f402f400b8bce 0x17e62fc805e8bcf 0x81202fc60100bd)))) (q (q (q (w 0x18f410245fd8c76 0xb2633582c8840b 0x10aa19ec6770679 0x1a3c21546018d1a) (w 0x1836351860c8857 0x17e2316c6a30c59 0x1a942fa45f98d46 0x18ee35286408beb)) (q (w 0x19ea31ec6a50cb1 0x1a9434946418d4a 0x177635285dc8cb3 0x1802335c6a51191) (w 0x1a942fe46018d4a 0x197e350865e8bfb 0x1882303c6a10c0d 0x1a8431346218d42))) (q (q (w 0x10ae350842a8c4f 0x17a005c6890015 0x1a24164405f8d12 0xcf6344833c8593) (w 0x17da2f8c6550be1 0x195430545f78caa 0x185632a86148c17 0x188a30dc6550c35)) (q (w 0x195431546238caa 0x18ce32a86328c57 0x192231cc6550c71 0x195432946498caa) (w 0x9ee13d80168ca7 0x5a166c2cd002d 0xb6400b427f84fe 0x9c6138801685b3))))))) (q (q (q (q (q (q (w 0x5a13ec27d002d 0x1b0400b42d785ae 0x19de3de80168cab 0x5a33dc7bf002d) (w 0x1d8c00b46898f72 0x1a3e3a180168d1b 0x5a349c7e3002d 0x1c8400b46a18f9e)) (q (w 0x1a963e980168d47 0x5a360c7c7002d 0x1f6c00b47218f3a 0x1bf637e80168e87) (w 0x5a3b1c7df002d 0x1f5c00b479d8f96 0x4e00982dc802f 0xb7200ac01505b9))) (q (q (w 0x9d415042dd8d8a 0xa8e13a82a28543 0xa82152c2750549 0xc1c15142a1860e) (w 0xa9618382a48547 0x12233dc6cd0cf5 0xc3c1534049861e 0x7560ea85b4854f)) (q (w 0x9f2138c6c304e1 0x9432a427d806a 0x16d63658676804b 0x1a2216ec6cd05b9) (w 0x1ad434646558d8e 0x1a26358868e8cef 0x1a82346c6ef0d25 0x1ab4351468f8dba)))) (q (q (q (w 0x1a8636f86a48d27 0x1f0a351c6d50d81 0x1af439046a58da2 0x1ad637387428d5b) (w 0x1d8a360c6a90df9 0x1b643ce46c38dd6 0x5e37180168d8b 0x1ab2363c72710e9)) (q (w 0x19ec03646cb8026 0x1a9236ec17b02fa 0x5f40c086df8026 0x15fc11746fd8ff6) (w 0x108c2a347218712 0x1d8e21085468e87 0x1e7612a857b0455 0x1ee606582530451))) (q (q (w 0x523dec57f0725 0x6c23dfc17d12d6 0x17ac34547c389ce 0x3ac1bb83e500fa) (w 0x250413482670b1e 0x128c44947c78aba 0x173420e47cb83c2 0x1b5c2f147cf865e)) (q (w 0x178a3e9c7c91002 0x1d3a3ebc7470e82 0x59a3edc83908f6 0xbdc14c47df8276) (w 0x1c6a3f1c4450882 0x232638c88758462 0xa924b5c1eb0a51 0xd524bfc3070c06))))) (q (q (q (q (w 0x4c35a49878512 0xe5c1f44989802a 0x16724c5c409080e 0x5436f498d8bbe) (w 0x15c42b984e50dbf 0x1a4a4c7c59d0b42 0x9b24c8c0150026 0x2656086899383de)) (q (w 0x265e00a80131131 0x16842b8857309ca 0x4c36049998b3a 0x15cc272899b802a) (w 0x26762ce85a10ae2 0x26224cfc9090fe9 0x16842b8857309ca 0x78c48049a18b3a))) (q (q (w 0x4c00a86769203 0x2696086826c9347 0x269e07080a301a5 0x224a4bec47d12f9) (w 0xa0c37f49a98632 0x17c34e84fc9357 0x16b411181bd0922 0x12c448b49ad8ad2)) (q (w 0x26663c38998922f 0x30a4d7c0a30d69 0x5436549b18076 0x139426886cb8f46) (w 0x16742b985a11367 0x26de494859c936b 0x1a3a4dcc33706a1 0x13644d149bb8026)))) (q (q (q (w 0x4b24dec7690eea 0x15324dfc16d084e 0x544d749c1868a 0x59a4e1c81311fe) (w 0x30a4e2c0450906 0x224a4e3c03f0216 0x88a4e4c3d707be 0x18c430981750192)) (q (w 0x26824e5c05f0bfe 0x136c2d049a19026 0x273e2b9859c939b 0x168426484d91312) (w 0x11f449049d19026 0x274e20f84549243 0x27562f3865f0545 0x19aa4ebc4f10b59))) (q (q (w 0xc5c4e449d989da 0xc5420c49db863a 0x277e121826693bb 0xe5c4f0c39d0cd9) (w 0x117c0e983f693c7 0x15a44eb43f788b2 0x27962b488b688bf 0xae24f3c10d0e59)) (q (w 0x90c45b49e9850e 0x23e407049eb8ad2 0x27be2ed866e93db 0x27c612282470bcd) (w 0x2fa4f9c2a306bd 0x5a4fac029004e 0x15cc4fbc013002a 0x1344272859d101e)))))) (q (q (q (q (q (w 0x2ac10749f989b6 0x2a24fec14313f7 0x4403080d301c2 0x6c40e2818703fa) (w 0x111c4c482f9035e 0x13842cf85710ae6 0x172c41f49ff9026 0x9bc121810d10be)) (q (w 0x7bc500c2311202 0x13342cf4a038e22 0x280c3bb4a058ae2 0x27fe289879513fe) (w 0x15340d3838f01c1 0x26244d781510262 0x204c2cf84d109ca 0x54407e820e9407))) (q (q (w 0x26bc05188f901a6 0x15cc4c4805101c2 0x280e4098a030ae2 0x107c23b82870869) (w 0x117e121845e940f 0x167c24f8a070fe5 0x281e4248851104e 0x19c504c06103f9)) (q (w 0x28c06989c31417 0x164c4c4805101c2 0x164e40985710ae6 0x164c4ff8a03140d) (w 0x117c42845938a26 0x164c2a9855710be 0x50c22d45938f2a 0x21c0fe49c382c2)))) (q (q (q (w 0x5440c381ab035e 0x164c39a408782a6 0x164c50087768b27 0x164e388879503de) (w 0x3f44ffc12f041d 0x28c47c80d3124e 0x152402880e1135e 0x15c440985731312)) (q (w 0x280e26d87350b3e 0x280c3bb81e31401 0x1e54388859310ae 0x90c48045938f62) (w 0x26843bb87b11403 0x1e542c9859d1252 0x92e12585ae8b27 0x268627684a10a45))) (q (q (w 0x280e19a839706a1 0x10da503c0ab0179 0x16c2506c4a10842 0x16aa507c4070a36) (w 0x189c0a64a1189e2 0x2856086826e9427 0xc942034a1783de 0x164e2c9885c9433)) (q (w 0x1d2400a80130d11 0x164e2c987569437 0xd4c50ec39d0529 0x19aa50fc33706a2) (w 0x283421e8a21851a 0x151c21883529447 0x4d409e85dd066e 0x28345108910944b))))) (q (q (q (q (w 0x1772513ca251443 0x80c514c3530522 0x289e51385450402 0x15a412484f50b59) (w 0x148c18c89d89457 0x12dc33549d98a52 0x28b60f389d9094a 0x28be2b483df0495)) (q (w 0x289c3048a1f0165 0xec2fd85ff0c7a 0x2f40618a03138e 0x9dc13c8546943f) (w 0xc2c18485aa9463 0x28d6212866a9467 0x16ba51bc6170225 0xa5251cc0e901d6))) (q (q (w 0xcdc1a8835305d2 0x17e42fd86570bba 0x15a4078824a9477 0x238647080b28497) (w 0x88251ec333066e 0x80409981230476 0x29065018a26947f 0x28ec2a3841f1359)) (q (w 0x1c10183370122 0x7742ff86090166 0x30c13685130076 0x27ac48985d51212) (w 0x28cc2d183f9021a 0xd42521c2430ad2 0x2272522c33506ee 0x1a1c1f2892305d2)))) (q (q (q (w 0x3c405e4a478cd6 0x4241364a498206 0x92c05e4a4b83da 0x26b2526c5691472) (w 0x28d42a34a4f8192 0xcdc0578283054a 0x23dc18d82b9056e 0x28ec2ee865f008a)) (q (w 0x28c44fa85fb0bce 0x167a141c4811406 0x17243d74a3589c2 0x8fc1334a518f6a) (w 0x2cc05f4a5383ba 0x452bc03b14ab 0x17fc32b8609052a 0x203252cc9f50bf2))) (q (q (w 0x9a252dc8010b9e 0x58252ec1030482 0x287444e4a5f83ae 0x15a45208a1f1246) (w 0x17e432b85fb0902 0x30c01d890913ea 0x9dc1398352943b 0x298e1fc85d494c3)) (q (w 0x299e2898a658b46 0x1e7a534ca4507c9 0x28ac51b4a6b91ee 0x29342b48a3313ea) (w 0x80410185dc94db 0x29c6484879e94df 0x16aa533ca6714da 0xe741fe866b091e)))))))) (q (q (q (q (q (q (q (w 0x298451983510a8e 0x2cc5354a6d9406 0x17ec5368333066e 0x28cc4fa85ff0c12) (w 0x27ca536ca4d0ad2 0x19ac52c85ab09ee 0xe741fe82890522 0x80c1a883530bba)) (q (w 0x197c53685450402 0x15a451985fb0bce 0x280c5308a4d13ea 0x1784099819e8513) (w 0xa3c17682eb0476 0x184c30685e50c7e 0x26b410d80c90c22 0xd541a88545066e))) (q (q (w 0x13ec0de84f9036e 0x9242d785ad07fa 0x27d42b48a330512 0x86e5018a61149a) (w 0x151c14684210cd5 0x1c19b8a3b06a6 0xa8a144c5fb14c2 0xd7c2a385ab0896)) (q (w 0xa24059833307b6 0x197c2ff86091406 0x17ec5378a330bce 0xa3e53085691466) (w 0x2cc302860f0191 0x2782176ca030122 0x80410183510bd2 0x13e417682230a8a)))) (q (q (q (w 0x9242d689e5037a 0x2f4061803b051e 0x28cc501821b1212 0x298452689f50ad2) (w 0x1ea42e787ae8437 0x86e533821b051f 0x53421986010c49 0x48419b83530a8e)) (q (w 0x1846312814c8c03 0x4e41aa82ef098d 0x196451285dd0046 0x29842b486010c22) (w 0x177431246018242 0x80c1a9814d0046 0x13c409086010a8a 0x59429381670912))) (q (q (w 0x29844fa84810a52 0x30c03f807d00ae 0x271c1478601807e 0xfe4523421b8436) (w 0x13b42ea85fb0bfe 0x28cc2d185131456 0x27d4521428f8ad2 0x90c5258a61149a)) (q (w 0xd4417483a6935b 0x1a1c1f28333113a 0x29142fc85ff0cf2 0x179433f83a693c3) (w 0x22741a882e913cb 0xd4a4f9ca610666 0x293a521c35105d2 0x19ac5218545066e))))) (q (q (q (q (w 0x27cc1f286830c1e 0x26b44f084fb09f2 0x16b45258a45051e 0x298410d82430b5e) (w 0x15a451989f5149a 0x410182828437 0x79c11d428f800e 0x124c24582210a46)) (q (w 0x290c064866b091e 0x183c5018a610a8e 0xc641ce84028927 0x3241268222948f) (w 0x280c53085dd02e6 0x19ac52b860f13ea 0x124c19983e9148e 0x124e53084811406))) (q (q (w 0x8ec290848d043d 0x5340f3840109d6 0xec0b181670186 0x177401180c90cd6) (w 0xd441a98a43049a 0xa3c24985450402 0x12045018a611482 0x194431485f90c7e)) (q (w 0x1a1c2fd860f00be 0x9364fa85ff0c12 0x15ac147ca430cd5 0x29842fd824d0a7e) (w 0x582126c9f51406 0x13cc0e0842b0862 0x10bc14a442b83be 0x10ac29385230636)))) (q (q (q (w 0x77c2ed86670cae 0x123c24585228857 0x80c2a3842b8856 0x10c60ef80070002) (w 0x49e0a2812702c1 0x124e01d802302cd 0x49e0ef81270855 0x148c18d84a10529)) (q (w 0x199c32b84ef0a4e 0x151c10085e10bb2 0x290c2188493024e 0x27d45018a6106a6) (w 0x32451f412783be 0x29842f4814502c2 0x19b432486151406 0x148a215ca0314c2))) (q (q (w 0x18fe2778431927e 0x2954523803b0855 0x49c199833707d2 0x77c24089f51406) (w 0x2f2093c6830c0a 0x100410c835f05da 0x4ec294823b07f6 0x70415181610866)) (q (w 0xd440e184f3037a 0x124c14a866d0c92 0x195c1a9848103be 0x280c5308a430bb6) (w 0x6e40df821885db 0x2f40b0823b0122 0x148c20084330962 0xd4414a82ed0a4e)))))) (q (q (q (q (q (w 0x12040ef83530926 0x176c32b866d0c92 0x6e65018a611486 0x594215c1c10a4d) (w 0x19460ef80450636 0x5c60b881450259 0x6e429185e90866 0x176c32b829505da)) (q (w 0xd4c52184930cda 0x49c2a0853d0a7e 0x27d45018a610cba 0x49e240865103be) (w 0xe7429482eb06a9 0x49c33581b98632 0x120412681df0c7e 0x29842ef87a114a2))) (q (q (w 0xa5444e41279406 0x17ec50f86571482 0x14a418583190bf2 0x8542cf849f0a46) (w 0x12040f7826f04da 0xec48489f514c2 0x1782126c10d0186 0xfa42a380af0402)) (q (w 0xc9414a84070842 0x29841a98a430cd6 0xcdc05942ed9406 0x15ac335463f8666) (w 0x182431f8a4305da 0x179c32b866f0d0e 0x29842fc85fb0bfe 0x101a176c10d1406)))) (q (q (q (w 0xbb2328c3050612 0x244c4fa85df049a 0x1944061803b1212 0x8fc136424d821a) (w 0x43412681dd143f 0x1d0c14a4127824e 0x17a432b824d8402 0x151a51fc66d0bb6)) (q (w 0x124429148c19182 0x4ec11d821f02b6 0x195c14a8a0d0942 0x8042f085d90c86) (w 0x29841a98a3f1182 0x17a40b6823a9183 0x2c3234a418c92 0x19b40b781730476))) (q (q (w 0x1514111821d1482 0x862005ca611182 0x12c40b0823b0252 0xa5409a84370a3e) (w 0x176c32485e90cae 0x14fc2b583530cda 0x120400585410a7a 0x88a005ca6114a2)) (q (w 0x866100856b02e6 0x19cc33885e10cd6 0x9b40f7823b864a 0x101c202839d0016) (w 0x3c405680ed0076 0x242405e80c301de 0x27d4093805b020a 0x582005ca0314c2))))) (q (q (q (q (w 0x149c29481c10866 0x9fc2a6412783be 0x191e27088468a83 0x19bc24f83230a51) (w 0x8fc2fc88c18b3e 0x27d40f789091326 0x13bc2f24a418902 0x291e1d3867f0bfe)) (q (w 0x148a527c1ef0862 0x151c110844d031e 0x17740a681410406 0xa1c4e281650242) (w 0x187431488c1008a 0x9842fc805f0bf6 0x29560f78493047e 0x14040b281470281))) (q (q (w 0x1a740228287138a 0x17e402f861d1182 0x230252bc4930bbe 0x80410180450bb2) (w 0x6f40e0822302ca 0x167c24f852314ae 0x15b41be8a551202 0xd4c2498a4f058e)) (q (w 0x7bc53085df06a2 0x182431f88f6949f 0x27d42fc85ff1182 0x322460c1ef0902) (w 0x6f433682230c2a 0x167c24f852309de 0xcd419b88c1047e 0x290452785450a7e)))) (q (q (q (w 0x27d40f78a610bbe 0x260431f48c18902 0x27d405e8993047e 0x48c09481608c7f) (w 0x88405f803b0bba 0x183c30480c90166 0x8fc13085fb0bfe 0xb841aa498193ea)) (q (w 0x14a4527c2e31483 0x23042cf849f14ab 0x230624081ef0bbe 0x295e12081031325) (w 0x2966182830b0a4d 0x12040f78a571182 0x172c2e4883c9183 0x216c2e7884294cf))) (q (q (w 0x225c3da4a6d94ce 0x2c53688c1112f 0x230608480c28017 0x2c01f89c7112e) (w 0x302005c5930436 0x30210dc029004e 0xe5c20248978166 0x29ce0db85ac94df)) (q (w 0xa2253ac4910445 0x9bc11f82150482 0xcdc1a884011326 0x237c50180010406) (w 0x12040f785290636 0x90408389928513 0x1a9c49f828894ef 0x13bc33342898e02))))))) (q (q (q (q (q (q (w 0x29e62ee85e10bf6 0x47c53dc0a30d81 0x58400d816494fb 0x189c275814c94ff) (w 0x7042fd85e70cd6 0x148c18c8a7914fe 0x127c53e88df0a52 0x1bec50182890b3e)) (q (w 0x1bc453b87010d4e 0x1c3c37c81ef0902 0x177c2e585c90e12 0x290c4f242898e2a) (w 0x29f6522835113cb 0x189c540c1210299 0x1a14541c16702ca 0x27cc4f083e511b6))) (q (q (w 0x9b451c85af148a 0x28ac27682430ad2 0x17541fc845f0b5a 0x1a9c289848103de) (w 0x90c2b485a30e02 0x7742fd4a858512 0xff4335826d03da 0x151c1a88a43091e)) (q (w 0xc02543c203066e 0x5402888ff0a5e 0xd54140870314f6 0x1c2413683fd0de2) (w 0x167c2b985710b9e 0x23fc00a452f89b6 0x15cc3818a7b1513 0x14bc2cf81d70ae2)))) (q (q (q (w 0x280437a86f109b6 0x90c542870f0b5e 0x17ea144c2890ad2 0x14be29489d90642) (w 0x266a4ecc4e1088d 0x266e38185710ae6 0x164c00582890df1 0x2f407788ec8017)) (q (w 0x127c46f85230386 0x177c3c286b70b3e 0x12040f7810d1326 0x17243c687930dee) (w 0x592144c7990b96 0xc8c02289c51502 0x27c42f586270cea 0x2302540c24703de))) (q (q (w 0x13c45404a85807e 0x7bc2948523149e 0x27b41074a8b848a 0x1e3a043c08700a2) (w 0x21c3ae84b1088e 0x19ac19a83530502 0x16ac27884ed0f22 0x144c3bf871b13c2)) (q (w 0x152435b87850bf6 0x15c44cb82df0ab6 0x1e1c24f859f0ae6 0x8f412282471516) (w 0x120454287850d6e 0x19ac2b385ae810f 0x13b427a85fb13c2 0x27b62948523149e))))) (q (q (q (q (w 0x16bc2d684f513c1 0x27b424f859f0ab6 0xfe404389930206 0x144c24081ef0baa) (w 0x168c3c2877f0d6e 0x24243c14087950a 0x173c3c6810d13db 0x1bdc14480870f26)) (q (w 0xa2607780bc810f 0x28c44c4a8b820a 0x2a3e09a8436951b 0x164c00580870ef9) (w 0x79c0f7875e8017 0x2a464da875e810f 0x280c50e8a2d021a 0x28cc30085fb14c2))) (q (q (w 0x28ac4fa8a4d0ad2 0x28dc4844a1d8902 0x19d42948a4f0646 0x21a516c9f50bd6) (w 0xccc1474087936a 0x16b452283e509da 0xa3e5308a330b5e 0x168424f80871459)) (q (w 0x17ec50e828f0486 0x28ac30085eb0d16 0x15a45198a4d13ea 0x1cba043c98d0902) (w 0x1dc2147c73309a6 0x191a300c77509a6 0x12c0cf464789b6 0x17ec2fb81d902d6)))) (q (q (q (w 0xe5c4e3866b0cda 0x7940b0416b93ea 0x1a7c31385eb029a 0x16bc12484fd0d32) (w 0xd440b58a7d0b56 0xa442a184230842 0x24444718437051a 0x29342b48a330276)) (q (w 0x26ea0b5ca6113ea 0x211c40384d9002a 0x26d640789f683b3 0x26f24ddc4d309be) (w 0x76424f89f902d6 0x16742b885731376 0x13944da416b8b42 0xca420c49b589b6))) (q (q (w 0x27e622087aa93ef 0x15cc0ecc9bb03b1 0x28762d0859d0ae2 0x28b62b885730d95) (w 0x26340b5847b1439 0x134c2cc4087810e 0x4ec4e2878282d7 0x1d743c9878f03ce)) (q (w 0x16844cc84d909be 0x16742b88573132e 0x2c2c980870f0e 0x1bd450086f8810f) (w 0x1bdc4c68703133a 0x1b7a005c00b010e 0xf4c20283a906ea 0xc6427486410b8e)))))) (q (q (q (q (q (w 0x237c29485230bf6 0x154c24f84e509a2 0x1dac11e823f0b3e 0x43453b82311326) (w 0x207c41281ef142e 0x15bc2e585c90f4a 0x21e3fc87fb0d9e 0x25c151836307c9)) (q (w 0x88c02280bb018e 0x5340ba820302ca 0x15a409e81350bc2 0x18bc2f386270cbe) (w 0x25e2ff86870bf6 0x271421e82e10645 0x40c2fc866f012e 0x16bc29489a107f2))) (q (q (w 0x117c2ea826d1496 0x28ac2b4824303de 0x1b7e3fd86de812f 0x136c41280970f49) (w 0x1fe43e086cf0312 0x25e043882b093e 0x26763b58a010f49 0x25e043882b012e)) (q (w 0x25c41084e11339 0x2a2204bc0871056 0x1a94033806103fa 0x14407080a301a6) (w 0x1ca44cec6df0ff6 0x167c2b885730a26 0x1e94500882a943b 0x28763c48a1d0ed6)))) (q (q (q (w 0x1dac39481d711fd 0x90c0868a0104da 0x1b7c50e88d10f4a 0x25c2cf85710ae6) (w 0x21e3c480871056 0x21c04bc4850fd1 0x263c500876a810f 0x21c4db87a50ff6)) (q (w 0x164c00587890e0a 0x15341f783488017 0x4c410385530b8e 0xb6c24c80a30d86) (w 0x263e2a985c6810f 0x28c06983f101fa 0x139c16782ff01c2 0x27fc0d44087810e))) (q (q (w 0x1b0c033806103fa 0x38405188f901a6 0x16cc2bc84e705fe 0x13a404385490aee) (w 0x17442eb849f0a46 0x4c36140678a26 0x29e2043c817002a 0x14a45278a471372)) (q (w 0x19e41d344e78a46 0x128421985db06aa 0x2a142d9c4e7095e 0x23e60f7813d026a) (w 0x148c51181c10bf5 0x17ec191842a936f 0x26dc257866b0ce2 0x5840b3803f0857))))) (q (q (q (q (w 0x7bc47c8a0d138a 0x148c274849c91f3 0xd4c361843302fe 0x2494191449d8146) (w 0x148c29481c1124b 0x287610185e0936f 0x140422681470a8e 0x70402f85e70d3a)) (q (w 0x80c0638098889b 0x51413685e10176 0x19cc33785f9047e 0xfc22685270646) (w 0x27140b081670076 0x15b416382bd03de 0x71450480d2828b 0x14447f892701c2))) (q (q (w 0x542bb849c838b 0x51405186c3038a 0x19c47c8375066a 0x205c40a87dd0dd2) (w 0x168c2eb83f914ae 0x7bc39b85130ba2 0x2c38987971052 0xcdc1a94067885a)) (q (w 0x10cc336844d8bd2 0x88a24ec4af0942 0x80c063823f037a 0x19cc33785e10bf2) (w 0xaf4022803f0646 0xcd40a240c78ada 0x139a215c42b037b 0xa042498447093e)))) (q (q (q (w 0x15e42a6833106a6 0x138c0e244e786ea 0x111c1988884838b 0x21c2bb84cf0a9a) (w 0x47c2a984e7038a 0x28c54284e78d86 0xfe439b80671096 0x7bc52b85d70ba2)) (q (w 0x1e5c40a87dd0dd2 0x144c00587131052 0x23e605680bc80cf 0x17ea504c0910441) (w 0x19c3d94a23944e 0x283428040678016 0x12c409d852311c6 0x4e40254a4783ce))) (q (q (w 0x12940b7819d0342 0x29520b7c1e7057e 0x27f40b244b7896e 0x295602288f713fb) (w 0x5141a98139052a 0x285c25b866d066a 0x195c2f58901047a 0x280402f869d148e)) (q (w 0x295c2fc85f302de 0x79c137810914a6 0x17440b7c5530462 0x1c4c40a87dd0dd2) (w 0x19c3bc87b30a26 0x164c00588290f2e 0x12de028830080cf 0x8fc523c03b05d9))))))))) (q (q (q (q (q (q (q (q (w 0x244c13689090186 0x29de4e3810d135a 0x287609a8a1d1449 0x594512c0450fe9) (w 0x5340b24a938382 0x287e0868a1e952b 0x20543748a770f65 0x1a1408f85e094ef)) (q (w 0xf9453f83370d86 0x27cc0e08a7d0146 0x16b452289e109f2 0x15a412187370b5e) (w 0x17343d98861150a 0x1f743748a771082 0x27ce42c8713102a 0x26b44848a470185))) (q (q (w 0x271c086891303ba 0x291e4f085ae935b 0x2a140ee85690486 0x21042e687b310c2) (w 0x1de253bc8150dd2 0x1eca54bc88303c6 0x20543748a77135a 0x26b638989f310b2)) (q (w 0x27ce120810304d9 0x101c01d82e30475 0x242406180ed080a 0x2a2c4898a4911f2) (w 0x21043d981051406 0x1ba452688610b9a 0x15442c88150fba 0x1e5c0338713135a)))) (q (q (q (w 0x592033c00b1052 0x1fd2090c1670242 0x2c033823b890a 0x10a414140678b26) (w 0xec2a3866d144e 0x84c2f585fb042a 0x280c4c980c30c7e 0x6e40868a17143e)) (q (w 0x6e654281ef14ae 0x6e45118a1d0379 0x2a1452b85fb0bce 0x15b4521866c837b) (w 0x512141c53f0ad6 0x288c0de8335027a 0x2a1452b85eb0506 0x31c0b241bd8372))) (q (q (w 0x49c2198523136e 0x16cc15e833506a6 0x582063c1ef026a 0x295c0638a0d0856) (w 0xd4a063ca8503de 0x27141438135147a 0x7bc52b80c711ee 0xec09e8166818f)) (q (w 0x7bc0de80c7024f 0x1ba40b740c78372 0x139a0b7c8150fba 0x212c0b787790146) (w 0x1ba443081b9018e 0x1cdc52b88150fba 0x2a143cb885903de 0x6e452340c78e26))))) (q (q (q (q (w 0x31c2b48a2b0486 0x20543ee86e9150a 0x1c4c3cb885914ae 0x21f42e285c2818f) (w 0x77450f416f87de 0x2424061803b05da 0x6e6542810d1226 0xa0c50e89210fe9)) (q (w 0x1ba42f585e70bf6 0x269a0dec8150fba 0xfc41f6806d009a 0x1fd402289e885db) (w 0xbb43bc442b862a 0x6cc11f89010e6e 0x20d444e8291037a 0x205c215841907de))) (q (q (w 0x21044308a850dd6 0x20543cb85130372 0x50448d41bd8dd2 0x28c361811f1476) (w 0x187438987dd0312 0x10ae40a86e90bf2 0x6740cd82f10095 0x28ea178c13302da)) (q (w 0x8f42a982f114aa 0x10ac3bc82311202 0x17e42f987dd0e6e 0x1c4c54288150dd2) (w 0x139e14c84468857 0x1cdc425856d91fe 0x75c0f1877909ae 0x10ae414884b0856)))) (q (q (q (w 0xe9c4c082bf1395 0xd5409c8545066a 0x124c0b38353113a 0x17ac14185f90cf2) (w 0x30c0008003150a 0x1ba42158a970076 0x1c4c42588150fba 0xca427343a79052)) (q (w 0x135c176842b8832 0x8fc48087370ef2 0x6f442583a70366 0x1ba443081b91082) (w 0x144c3758817102a 0x1c4c3cb8067018e 0x19e2c9800b1052 0x244c4f58a870165))) (q (q (w 0x2a142ff89e10c12 0x90c2d78a450b5a 0x77454940c78ad2 0x15a412185ad018e) (w 0x20543ee86e900ce 0x2c41487130f2e 0x19c081899e80cf 0x302033c00b0e26)) (q (w 0x4242f340c793fa 0xb3c16d87c28373 0x6f6030804d134e 0x5021d3c3ef06e1) (w 0x23dc3fa44e78c3a 0x18fe01d89048b67 0x19e00580670f65 0x19a3e1c0b10179)))))) (q (q (q (q (q (w 0x2e2c9800b0476 0x2ca033c1e1143d 0x400e823b913a 0x24162f388870c0e) (w 0x151a48dc93f11bd 0x2bc3eb82010852 0xe741f4866b0666 0xf418d891f080e)) (q (w 0x17ac3438283120a 0x1abc3a385fb0bfe 0x30c4898a030e82 0x286a01ec067021a) (w 0x167c27284d11382 0x7ac3a6873b0aa2 0x246c01e89f30f86 0x177c2e5874f021a))) (q (q (w 0x236c460403d8eb6 0x17542d783f913c2 0x15a45158243149a 0x1abc3a3803d0b46) (w 0x1cfc37987550eb2 0x15c42b98a88807b 0x136c051859f0d12 0x1c5c0eb82310e76)) (q (w 0x434121826d04d2 0x1cfc033c74f0eb6 0x1d2401e85cf0b92 0xf63a586f30eb2) (w 0x90c27289030e75 0x15c42b989291436 0x1d6439f85a10b3a 0x15cc50d47c3807a)))) (q (q (q (w 0x16842ce84d90992 0x1d643e187d78eaa 0x8c4137403d807a 0x167c270873b03d6) (w 0x177c2e5874f021a 0x4244f047c38eb6 0x16b428c826d13e6 0x17541fc8a2b0b5e)) (q (w 0x1f0c2d185690486 0x11cc3a886af0e8e 0x19a28cc7590eaa 0x1d2428c85cf0b92) (w 0x11fc3a240678eb2 0x19e033873e8a33 0x1d6403385190fad 0x1cf401e874b0de6))) (q (q (w 0x224a01ec5930016 0x19e40287cd0db6 0x224a2c9c885088d 0x1b6e3b386b30ec2) (w 0x1d9e4fa8a611125 0x12cc251839b14b2 0x424529858d0b1e 0x7bc2b18a5704de)) (q (w 0x50c53f47c38466 0x47c0bf81410262 0x5144ce80a305b2 0x19ac3b5837506f2) (w 0x12d425984a30c42 0x163c2f385fb093e 0x1ca40848a530b1a 0x158c4758a5704de))))) (q (q (q (q (w 0x1b3c11981ef0a26 0x1f0c3fc86d10f82 0x17441fc85a3028b 0x188628985830bae) (w 0x19ac05684ef0bf1 0x19cc338866f0bc2 0x1b4629485230646 0x150c44988f9147d)) (q (w 0x56c21b8a0d087a 0xec01f86d103be 0x1f5e48480bd0186 0x28dc30c84ef0cd5) (w 0xcdc04c46198226 0x201633985e10406 0x39c07288f70646 0x14a4291807f0c32))) (q (q (w 0x5e40984885824e 0x38c0368903829e 0x77c0f881bd146e 0x47c3eb888503ae) (w 0x1e8428980a30d5a 0x1af43d186bb0f36 0xe6c1d187ab0e3a 0x160c3d584ad0b16)) (q (w 0x38e11a875f0ac6 0x127c2c4890b088d 0xc8c01d8804837b 0x39c07288f7017e) (w 0x14a4291807f0c32 0x28dc0738a6a8c33 0x18640ef81f1100b 0x162c538839b0746)))) (q (q (q (w 0x28c356811f037a 0x175c38e83f901c6 0x160c3d0879b0d76 0x2a3a071c5130ac6) (w 0x29843eb48858846 0x14823ebc8850436 0x1f5c482c3050616 0x162c1cf839b0746)) (q (w 0x25e23ebc563095a 0x30c526803f124a 0x242e515821b1212 0x29d248dc4930529) (w 0xc8c1a985210a8a 0x176432b866f052a 0x28ec47c80ef01da 0x242410d86d103be))) (q (q (w 0x30c01f803b017a 0x3bc07682228da3 0x56c0ac812c92f3 0x17e433783230a52) (w 0x5cc24a84ef12f2 0x86c36882010852 0x30c01f80bd1212 0xa8422a850082e7)) (q (w 0x22740ef81590a86 0xa54290852906a6 0x197433886570646 0xb2433585db0d3a) (w 0xec484890b02e6 0xd3a0b9c0c3007e 0x14a2214c27704e6 0x162a277c1f100fe))))))) (q (q (q (q (q (q (w 0x5ca290c3a30966 0x241453085210fae 0x5ce2b1858b0736 0x1fc29384f10c21) (w 0x7c4061812102ca 0x15e436546d1807e 0x3142a680510aee 0x164c19885450aa6)) (q (w 0x1d7c2e8871d018b 0x1cb405186c48faf 0x3bc076821c920b 0x22742a283370166) (w 0x182c32b829506a6 0xec530866d0bb6 0x144c3eb87aa9217 0x23ac2c6849f096a))) (q (q (w 0x38e2b1858301c6 0x1e92334c6690749 0x38e01e862101c6 0x2132310c2430b59) (w 0x1f5e42388390b9a 0x122425386210882 0x20624bcc49f0ac6 0x200440686210b9a)) (q (w 0x42413749818616 0x224a4cfc1ed133b 0x224a4d6c6d70f92 0x1d9a4e5c6e10faa) (w 0x25e452e8981133e 0x163c1cf82ef0736 0x158c1198a530b1a 0x108450e843692f3)))) (q (q (q (w 0xa54003823a9303 0x181c01d89811476 0x242405e80c30c7a 0x260651b85fb0bce) (w 0x9244f4c4f90b59 0x2606526898113d7 0x125431284f70299 0x151c10182170bba)) (q (w 0x10840938435069a 0x85c44187aa842f 0x30c03e812102ca 0x1e843d78981007e) (w 0x85e4f586bb0f36 0xccc44e80af147d 0x30c2d7803b07ca 0x44c1248909017a))) (q (q (w 0x19b430d8a4d0ece 0x18424c0c66b0d06 0x80c19b8547083e 0x8ea308c1270bc2) (w 0x18440a080010926 0x1f4090816502ce 0x15c01f80c3017e 0x199c30586231302)) (q (w 0x293410b866d0cd6 0x1ea42e682178f6a 0x162c1cf839b0746 0x1e6c3d087af0ac6) (w 0x8ee11a875f0d76 0x1024201810507d1 0x19ac3388683064a 0x280c49189c7121a))))) (q (q (q (q (w 0x182e19a834e820b 0xfe42e985a30209 0x30a4f5c79b0f42 0x17a401f812100fa) (w 0xcdc148866d1302 0x27ce1a88355066a 0xd3c50ec2870f3d 0x27cc3da4a1f866a)) (q (w 0x12e44f587a90b9a 0x16240de87ab094e 0x1ebc2b185830476 0x8ee35d879b0f42) (w 0x27ae24f84a713f1 0x4e42f482031411 0x59c30884c3031e 0x2fc03e812102ca))) (q (q (w 0x260402b803f0186 0x1a54333866b0cda 0x1ed44f586118592 0xbbc1cd87a90b9a) (w 0x8ec2c6858f073e 0x1ebc3d0879b0d76 0x1a5211dc56312f2 0x27ae26189798592)) (q (w 0x2f435280ab13fd 0x8f40d580a30aa6 0x1ca4137826903ae 0x20ac2e6881f021a) (w 0x12ac244876b0c42 0x8cc2b1858d093e 0x90c4a049f38f4a 0xddc40f85cd1056)))) (q (q (q (w 0xbbc4f9866d0732 0x267c2c6858f0bd6 0x1e941198a5314ba 0x1fe43e086cf0ac6) (w 0x30c02287e893e7 0x8ec4f9882493f3 0x2602071c03d01c6 0x8ee515866b0da2)) (q (w 0x5e438380b700d9 0x8c1078131113a 0x4840b281410286 0x1bc03b8a7b02ce) (w 0x8f412085fb0aa6 0x9bc13386f50c46 0x12b42e8866d0cd6 0x144c25181ef096a))) (q (q (w 0x1a9c37d86a90b06 0xbbc52987030e02 0x163c378839b0b1a 0x188e37c82330ac6) (w 0x122451c81ed1125 0x90c310826904ce 0x188c38785cd0e2a 0xe7c177839b0e12)) (q (w 0x158c529858d0b1e 0x8cc38086a70df6 0x4f448846238df2 0x188c38246d18522) (w 0x28f2071c03d01c6 0x23dc484835301ce 0x54422d4623850e 0xc8a4f9c5531303)))))) (q (q (q (q (q (w 0x224c33881031212 0x1e4427584f30cd6 0x28c542889913e6 0xfe43c2877f0d6e) (w 0x7bc29184e90a52 0x14841cd86f70efa 0x144c2eb85d10b16 0xd42275c71b0b06)) (q (w 0x13ac2c3c53f0b0e 0x40c0e1889289d7 0x99c2af85610746 0x267c2c6859104de) (w 0x7bc29184eb1133 0x1bdc3c2877f0d6e 0x155c4c044eb8efa 0x27ce31785fa9303))) (q (q (w 0x1adc36886230f05 0x1bdc4ffc8850efe 0x8dc3ae88830f1e 0x1e2427587930efa) (w 0x1e32504c0e3007a 0x16443cc839f0b9a 0x13ac3c98a0911ba 0x13ae0718789007a)) (q (w 0x19b42f4811f1519 0xd443688335066e 0x28263c2877f0d6e 0x6f43c784a70972) (w 0x1e2401e85890e36 0x99a511c4eb01c6 0x9a2513c1dd048a 0x28de4498103048e)))) (q (q (q (w 0x17343cc8a3f944e 0x1adc1cf839b0f1a 0x291e4cf87850efe 0x1e642e681050f19) (w 0x12e43c98a471292 0x1e143bf84ad094e 0x219c2bc81c494ab 0x164c19885530a9a)) (q (w 0x12d43ae871b0146 0x1e1c2c187930ba2 0x12ac3ae41c5893e 0x1e241778a471106) (w 0x2852523c77d0dee 0x27ac3c68a5783c6 0x157c2b082eb0b9a 0x25242c7894f0f32))) (q (q (w 0x1e3c0e28513148e 0x1dfc01e8a2314aa 0x1df437b87890f0a 0x2522071c4eb01c6) (w 0x77c40241c5873e 0x28c356811f0c32 0x1e6c3d0817309de 0xe6c1cf871d0d76)) (q (w 0x1634119858b0746 0x1444d341738ac6 0x13ae1f683f10d96 0xd14055829d06d9) (w 0x154402288f7056e 0xca41b8879f0d96 0x13ac20c8417062a 0x25640fb82ec89d7))))) (q (q (q (q (w 0x111c3d541f78832 0x11415c8281050e 0x132c0fb83150f3e 0x7de35e87a309d6) (w 0x1ea40b987af042e 0x1e6c35d875f0e3a 0xe7c1cd83a30f42 0x16342c58233046a)) (q (w 0x5ce01e856301c6 0x1c7411d80c50f69 0x158c2c4839f0736 0x1e8425984a3093e) (w 0x12b43d586bb0f36 0x3163e184b50ebe 0x1eac06281bd0b1d 0x3162b187c3095a))) (q (q (w 0x85e2a2833712dd 0x98c061423b8b26 0xec249821f09d7 0x80410185e10192) (w 0x184c10b83530a8e 0x12344fa85e70bfe 0x158c16182c50916 0x1f92064c39b0b12)) (q (w 0x28c2da811f0c46 0x13be3688a6113ea 0x16d408f81750475 0x1a44306862d0146) (w 0x1c9427780670986 0x224a11dc49f0ece 0x8ea277c6ab0e3e 0xe6c06285630192)))) (q (q (q (w 0x267c5298a5d0746 0x108c2f0423b8b12 0x7dc3af460d8cce 0x8ec3d7871d0f52) (w 0xe7c0b980c501c6 0xe6c3b3423b807a 0x267c30cc3a30c27 0x2062311ca5d14a6)) (q (w 0x188a316c30b0c42 0x267c5298a5d0192 0x3262b1862d0b12 0x16ac3d583d30855) (w 0x184424f8489094e 0x1aec3d787a90f6a 0x8ec06487a10f36 0x1624062856301c6))) (q (q (w 0xe8c1cd839f02e6 0x110403340c9807a 0x267c5298a5d0477 0x2f4484890a8857) (w 0x186c08986118186 0x80c2f441138cda 0x87c10e803b02da 0x39c07480e5017e)) (q (w 0x2fa308c66d0c22 0x17a410182210122 0x4840b3818f0272 0x1844089803f03ca) (w 0x1e843cd86bb0cda 0x32425d84ab0856 0x16241cf839b0746 0xf40b9849f0ac6)))))))) (q (q (q (q (q (q (q (w 0x10cc0b885e08193 0x1b442a28543066e 0x44e214835106aa 0x1ed408281f70f51) (w 0x1ebc3d08429149a 0x1e843af86bb1126 0x1f40b341058852 0xfc1aa80c30866)) (q (w 0x10a43338113020a 0x16f2082c6bb0f42 0x412089c5050aee 0x1eac25384b9143e) (w 0x8cc11a871d037a 0x5cc06280c90b1e 0x31601e856301c6 0x2422064c5d909cd))) (q (q (w 0x10d2082c8f701ce 0x6dc33241718842 0x796072821c82e7 0x7de0e081b702c1) (w 0x10ae10183370a8d 0x8cc50b89df0289 0x13ac093414583de 0x88410185e10076)) (q (w 0x1d0a273c175043e 0xdf427384eb8402 0x129c25d889306f2 0xbbc11987c10ac6) (w 0x1fe402f86310bce 0x4344fc44e78d9e 0x294c2ff867f074a 0x1b3c3fc899f14ba)))) (q (q (q (w 0x1a5417784c3058e 0x1fe44cf8a5300be 0x130e3d28a5d0d9e 0x59a2ecc0a30d49) (w 0x26411080bb031e 0xbc42ee40998406 0xde41be863f0132 0x12ac0f1889304de)) (q (w 0x17ec3e084e70986 0x158c2c6858f05de 0x267c52985f90be6 0x8cc52e86cf0ff2) (w 0xf43d281450f4a 0x5d410b4099818a 0x17ac03b85930242 0x19b412086150c66))) (q (q (w 0x12d413782670e16 0x158c0f788eb0946 0x294c38086a70df6 0x31624f86f90466) (w 0x127c25384410e15 0x9040f28268828b 0x5bc05b88ac831f 0x83c05588d70e0e)) (q (w 0x50c38186a90aa6 0x90c0b2871507ce 0x9bc1338077047a 0x1a9c449806f03da) (w 0x19ac341870914a6 0x87a0b7c7010df6 0x9a4100817501ca 0x5bc120818f1202))))) (q (q (q (q (w 0x1c0437d866d0c66 0x314387814514a6 0xe8c1cd839f0b1a 0x1be411985630b1e) (w 0x3c420240c58e0a 0x26406240e581ce 0x58204cc03d01c6 0x6f43c740c58282)) (q (w 0xe9c3cc4145895a 0x2a14540416f8f1a 0x5bc2d7824509e2 0x1e3420c841d07a6) (w 0xf4290858b073e 0x148c3c286b701c6 0x1df40f78529062a 0x161c04c86f70f12))) (q (q (w 0x26401e8789028a 0x96c0a7820e82df 0xfbc1f882ed0172 0x154c00887870d72) (w 0xca443385c0831f 0x63c43e84190b8a 0x2a343c386b90aa6 0x38e04c871b01c6)) (q (w 0x1d7444189ff0f1d 0x63e04c86f70f12 0x129c25c85891411 0x1e24441878f031e) (w 0x1df411b875d0e36 0x2640b78793007a 0x63e210887882df 0x1e3a0f2c0450f05)))) (q (q (q (w 0x128c25387931106 0xbc64cf8a3e85db 0x6fc08f8a7f0189 0x99c0818893151a) (w 0x1e4c0f788eb04de 0x1874178879901c6 0x1adc0c482ed0bb6 0x1df44cf87850efe)) (q (w 0x1c6c1d1839b0b1a 0x5bc2c7839f0f1a 0x26401e87890dee 0x4cc48d844c818b) (w 0x6fc0b28161008a 0x19b408186571126 0x9bc133863f0bb6 0x1d740f184ab0976))) (q (q (w 0x1e143bf86b7018a 0xe6c2c6877d133e 0x1bdc0b7858f0746 0x31604c8789007a) (w 0xbb60f788990a45 0x12c44981bb0341 0x9bc133863f0206 0x1e4c071875d03c6)) (q (w 0x1e342ed85f305da 0x1adc2c8839f0746 0x1df44cf87850efe 0x157c37b816f0f12) (w 0x3142ae87990ac2 0xd42071c099007a 0x31429f80e30b0a 0x26604c8789007a)))))) (q (q (q (q (q (w 0x31639880a30d41 0x163a071c8830fdd 0x20044d6416f873e 0x8d4437858c85e3) (w 0x1fc407187ef0eca 0x158c240848508f6 0x19b2071c03d0132 0x17ac25f84ab0736)) (q (w 0x11ec24287ee846b 0x12140718782874f 0xccc49c40998132 0x1136256897281c7) (w 0x2252261c39f1279 0x14a429183210632 0x16161cd858e89cf 0x161e21a8543069d))) (q (q (w 0x21e22c9c28708fa 0x12b443646118976 0x186e1ed85aa8c2b 0x1134143853d0869) (w 0x154c4b1444d895a 0x18762be85cd04aa 0xcb60fc832d1115 0x178e05880af0bc5)) (q (w 0x21c2311c3150a69 0x63a316c3390676 0x180c150418f8952 0x180e22984510292) (w 0x18ce150865f0ccd 0x8b2350c12f0309 0x25b436146b9819a 0x72c35046bd8d72)))) (q (q (q (w 0x1d0e32e82a08d43 0x7460e881d30b7d 0x1e0a0e9c10704d1 0x11415c47a188fe) (w 0x1fe648f87828f87 0x2462402c10d1211 0xd2c3f1486788ce 0x222e14f878290df)) (q (w 0x102244ac5710b35 0x26643ae48998642 0x242e2588522915b 0x246618d84830a4d) (w 0xd7a49ec29f08a1 0x25be14f89638666 0x26a24ccc15b0185 0x159c2d549a98642))) (q (q (w 0x277e2b38892935b 0x275c2d885651391 0xcfc1ad49f989e2 0x9140f0826c93ff) (w 0x277e2b289de9413 0x12a50fc1f304d9 0x16b2511c5f90be6 0x28fe28d89a90aca)) (q (w 0x83a523c31b080d 0x99a526c55702a2 0x4340604a55846e 0x29d61ca858e94d7) (w 0x24b24c2c4631309 0x224a53bc46309e2 0x163253fc4f509da 0x1f2c4498a818abe))))) (q (q (q (q (w 0x128c54047cb83c2 0x91412388929503 0x6fc08188ec950f 0x5944cf826f04ce) (w 0xf741ea8892951f 0x2a5e0f782669527 0x2a660f6810f04dd 0x2a6e1cc85610b1d)) (q (w 0x21c254ec39b1125 0x101254fc4a7026a 0x2a8e0868aa1873e 0x24e21f3c68307cd) (w 0x1632451c39f1146 0x30a552c55f0956 0x1dc2034aa78202 0x17342de407780f6))) (q (q (w 0xf244cb4aa987de 0x1e403d85289557 0x1e0c242873c955b 0x1e843ca4aaf8f2a) (w 0x1e1c1da8aaa9563 0xf2426c859e9557 0x17242a786629567 0x2ad631385e68cc7)) (q (w 0x10d2306c4210c19 0x163255bc3530a86 0x162a55cc55f094e 0x132c4bb4abb926e) (w 0xc42a88876957b 0x21de16b86a304fa 0x2702459c2ff1165 0x21a55fc5790aa2)))) (q (q (q (w 0x2622560c5750afe 0x2b0e40984d90992 0x204c26684df1311 0x1c9e3938990958b) (w 0x26461f685790b81 0x10da07dc0fb0171 0x9ea563c41f08c6 0x19b2564c35b014a)) (q (w 0x8dc45346398c72 0x2b362ba822c9597 0x2b3e34780a30e5d 0x275a568c4ad11b9) (w 0x13ec2d64ad38aba 0x3ea56bc24515ab 0x12d446e40fb813a 0x2b6e1a4854c95b3))) (q (q (w 0xf6c45b853f06bd 0xa141458870916f 0x2b7e18e82b895bb 0x24c6233841f1261) (w 0x2b8618e810f0811 0x2b8e1a380b506d9 0xa9a233c46713a5 0x13342cd42a7806a)) (q (w 0x2b962ad859e93a7 0x18ce1ed83d70c65 0x206c00a80130d19 0x6060c0822e95cf) (w 0x23ee24f84bb11f5 0x2ba623681ef02c1 0x122575c12f02a9 0x15f45604049806a))))))) (q (q (q (q (w 0x262640989889583 0x268a4cbc787132d 0x191c30049a38ed2 0x191e26689ba8c03) (w 0x17624dac4d11369 0x156457145d9814e 0x26f64da89bc9377 0x2aa24bfc02d12fd)) (q (w 0x133c4bb4aa98aa2 0x26fe10089be92ef 0x13ba571c5610b09 0x20344e544ef8e4a) (w 0x28f60148a3c9397 0x18ca316c2770c59 0xc244e446338612 0x2576184895c9393))) (q (q (w 0x2a4a2f1c0290bc5 0xc144d44a938612 0x29fe1858a7e9353 0x2b724edc30913b5) (w 0x14fc10b4add84e6 0x29e61858a78842f 0x139a53ec30914f9 0xc244f044e794b2)) (q (w 0x26de52c89b693c3 0x1f2a51dca611475 0x18c0ff47cb83e6 0xc4c22e41fb83f6) (w 0x15e44cb41ff861e 0x28f222ec57b0aee 0x9d4319427784ee 0x113623a844c8c67)))) (q (q (q (w 0x29f210bc335042d 0xac4db4a3d94c2 0x28fe1828a3e936f 0x21a3dec0cf0f79) (w 0x83a265c4dd0996 0x11f43ef4a7d83a2 0x44630b81108fbf 0x164230bc0450181)) (q (w 0x1842576c4b90742 0x18240594aef88d2 0x13242cd46098bfe 0x2bce067822c95e3) (w 0x15f41174af58afe 0x2be602f869c95ef 0x42e085803f0181 0x2bee2d781c30b55))) (q (q (w 0x38257ec4c90b41 0xa1c55b4aff819e 0x2bde0c18af69603 0xdb2017c02f0119) (w 0x2362a585490092 0x14ce29c82f30a65 0x114229cc1790351 0x1440d64b038c66)) (q (w 0x2c1e1988350960b 0x22ea4c6c3c11319 0x167a45dc0cf0afe 0x2c2e2708b098ae6) (w 0x217c41f85cd10ad 0x166c17d859c961b 0x1d542318752961f 0x4638ea2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,8117522257818525073449),(9,1053962173398220947),(10,1053962173398220963),(11,131952268165232),(18,10872832007),(23,936845490254913676),(27,1140924421),(28,75565464626734343094665350),(30,990908478737612924),(35,9740205152083120300036),(36,1884359),(47,14942214005766452543494),(51,564532698138107373520033136656),(59,53332622319625),(67,1135035763589218428),(70,1130529965207117974),(75,954829648503144489),(76,8117522257818525048873),(89,1252047977422446610),(92,117658348609682),(98,15436365926),(99,609123927141977752792004239368),(100,247607956756579826726766428164),(113,68725987008597),(114,53332488216599),(125,14362566807),(130,40134926131225),(133,436871705521209361),(136,237708063293524588112805756934),(137,9445881518900375281886),(140,15033704604),(142,9372072021308731138235),(144,468400752277348360),(147,3837377657284981891077),(162,56219662807065370993074234),(165,1324083581899038754),(166,1324114368627269666),(170,126455515504802),(181,9445872513900143747292),(183,563017030140862524),(184,486447590608248900),(185,277332120402588647808542720049),(192,1126029112009662618),(199,481942341511651369),(220,980472087565787576298069237766),(222,1031393041460142141),(226,572025878663045180),(228,927846538478362758),(232,9445881521099733590183),(233,436884902144081951),(234,141303285129407),(236,9335119983066211024996),(242,837701419279785993),(251,499956736397221924),(253,16107577516),(255,15503843494),(258,1819486138717716498),(267,85232406603155645820911646),(268,481919248948813850),(269,2147688455),(282,170159296078386367733228142054230097788934),(285,584339738766673457918419124240),(293,69822948040727),(294,6571802793738510381642197017845764),(312,10872832067),(315,3136320309993406652420),(317,108312768168070),(318,13355991186),(319,116009349562502),(321,15053097153635639902267),(324,34636764012569),(327,1139541008322527332),(329,11953868503918762827780),(330,11953940561512800755716),(332,14228750533),(333,15302557893),(336,179226167279687),(337,179227241021511),(338,179227241136199),(339,1753287),(340,1008928926708973726),(356,14942340130748496445506),(358,112710814679174),(363,120407396073606),(364,129203489095814),(366,128657491853447),(374,1393950400484699734699995062548684276572037126),(376,554629177676250378731163729936),(401,12396644407632368042000),(402,12396716465226405969936),(403,12396716473473078755344),(406,9445818464105129156753),(414,14942268070955837972498),(420,981902380739747986),(449,9445881518899032973502),(450,1153060606989418667),(467,125352446599209),(486,1135030266232471708),(488,140203907670182),(498,12913153249393756520478),(499,14462814860124271362078),(500,12913288357382577635358),(507,9372054006909886062790),(532,6174711875),(533,549493036313698323),(536,76473782453516197887279152),(545,132506520682669),(550,4612194980717128228937),(558,140204578537530),(559,572019281995767867),(561,1080990369707794472),(563,463926291855884326),(585,3837233542096906035205),(590,153825742628452979832655374342797079396356),(603,71334740861516989100040349),(609,563003285440045115),(613,9298244510966569345148),(627,18777536198221792675459945463086825478),(629,549494685379813411),(631,47152018080079915230937104),(638,13503521126143666995246),(639,13503584177088541573166),(640,13503584176538450182190),(647,1080995317913796782),(648,140203706269883),(652,66528037642280),(656,563017031214604365),(663,1416251145683230387555718943855657895103545350),(665,1153054011731583152),(668,792729753295806604),(672,1126035157645672582),(694,8707894643665621328029),(706,563017029738209340),(707,3984965149814021595204),(713,3984951634066867298345),(729,1134975278569955350),(730,10872832079),(737,1153061708313116862),(738,1148531167496110214),(748,10872922196),(749,14352044320389790793794),(750,14499438098204019703812),(751,139105066270805),(752,14647012050793696116740),(753,1764762774112797123438590556241924),(754,14794766178158820032578),(755,14610172612439680614406),(756,15089733908562725355524),(757,15089787958356128956422),(760,3350793),(762,3219725),(763,3350797),(764,14351918195407746891782),(765,14462598659850004201478),(766,1769946542816641042),(767,14794640053176776130566),(768,1139541005369638956),(769,149741523498488979248837703033949887004678),(771,3252503),(772,212949262507803467967247810566),(773,50583642480708),(774,2048768509300306193827614299308036),(775,3219739),(776,4612154448320548675625),(777,20771337599839837449968840087867432976),(778,563012082606809147),(779,328785314934104086),(780,2535563671855448907450405676589072),(781,572024230268117079),(782,1148550411903049915),(783,2416933),(784,572024230267854907),(785,1085498367919128657),(787,3252519),(789,3350823),(790,262469585527588075253608267780),(791,3219755),(793,38387305919409498479984711),(794,2271823009066154195719340926566406),(796,11252991316006586122306),(797,3219773),(798,3219781),(799,3837138964855463813125),(800,3219805),(803,1139541013222342768),(804,3350845),(808,6510207008),(809,3350847),(810,10872832072),(812,3219821),(813,3252549),(815,3252551),(817,1148557009375518910),(818,277332120402588647808542720046),(819,14610298737421724516418),(820,262472305979671137239970709570),(821,14499618272979467206722),(822,15053020595190753755202),(827,94568872820780),(829,13892862098),(836,10872832040),(838,139648849559678),(839,125355198398564),(841,10872914066),(845,77380661420849021597835454),(848,128654404575399),(849,117658617004118),(850,116559105376340),(854,10872832064),(858,10872832120),(860,1126004372997906579),(862,76171550863545237931008124),(864,10872832024),(865,138549337931900),(866,123156175143008),(867,7859015606219693621292),(869,128657491853376),(872,468429892288323589),(877,425883413369146834369548369936),(878,56523665410635824920395910),(879,1053962173800874068),(894,65894279507321682803384404),(912,121510733242538),(915,128657491853468),(929,215510050996295),(945,549497985189953586),(947,2150158272886700134573121592303632),(960,1053966022695403578),(974,17114292394),(976,837736058728554554),(988,102815747006621),(990,8191345281055680061597),(991,65894058146394448495747235),(993,3837283095438514528281),(995,21104029971996478267050501359605760006),(997,170159960631519699615196763131395841441798),(999,77077913344507014825640081),(1001,554626153516774707917492453380),(1003,9482653343878499565664),(1005,1026943868463816800),(1007,3726571092053426774024),(1009,1876180),(1020,6862697755510334504992),(1026,436889300391763993),(1073,508942496182009901),(1074,8301962670360853979270),(1075,486445391383535689),(1076,2271823009066154195719341128007686),(1077,563017030878896187),(1078,68726725025851),(1079,1876053),(1080,2150158270771006118228631549427716),(1081,16980517093),(1082,837755296960454701),(1083,9408839397116543647830),(1084,3984965149814423920681),(1085,486445391383207977),(1086,77380144799411771899379857),(1087,436884902144081945),(1088,1153054011597389873),(1089,16175112365),(1090,486445941138989091),(1091,193140408490553001469529890820),(1092,9076798002144061595846),(1093,837726161378795578),(1094,4685981960860727042096),(1095,38387564223371075928989737),(1096,139104731414715),(1097,2150158270771006118235229424582662),(1098,140754468831467),(1099,84023517447329088113098760),(1100,508960090381090833),(1101,1153060609606852781),(1102,5839167556),(1103,1153060609606951085),(1104,544992186539212836),(1105,68725986992188),(1106,68725651243067),(1107,572025878931275821),(1108,85770028064873),(1109,1153061709319864540),(1110,9445872497403776942124),(1111,1153060609605869661),(1112,16980418733),(1113,15369609357),(1114,6044306632224107511002792215199756),(1115,572010484829044798),(1116,138001259675772),(1117,986391134342504605),(1118,9445881521098324631742),(1119,9408979025751650787518),(1120,35735805763592),(1121,9298167914030587977789),(1122,9297996750854388424749),(1123,75565464626740940365758598),(1124,837764099160416317),(1125,4685981960860727042128),(1126,137451504132253),(1127,1139548160853287085),(1128,9482765981148183789652),(1129,5704810547),(1130,468414498119122961),(1131,51682885672982),(1132,499958389490360388),(1133,35738288791561),(1134,69827377856572),(1135,4169450606599229415441),(1136,212945635287622766310694371332),(1137,544994935452770340),(1138,990912329042010308),(1139,88515048620092),(1140,1108018015256764614),(1141,563017031214735420),(1142,311984466277949301900057903110),(1143,14832353435),(1144,140204511650002),(1145,7010605014608906477714),(1146,4612172464368527048740),(1147,40134926082070),(1148,17594266624019),(1149,1143983582974156845),(1150,128655344099495),(1151,1062962223813861533),(1152,292768064599334953),(1153,11745468579),(1154,15033712736),(1155,16980418765),(1156,40134926139417),(1157,4169459613798752452653),(1158,55531511914569),(1159,55531176370249),(1160,468429892288544804),(1161,53330676228118),(1162,752158315597078564),(1163,4169419070954866581540),(1164,4169459609948582707241),(1165,6571758233337262296218131197403161),(1166,4169292959168036372505),(1167,508960090381426720),(1168,454910296507883556),(1169,6174728277),(1170,1947311891813782304172406491709446),(1171,1062962223612510365),(1172,16980598910),(1173,292766964148150304),(1174,495453140528439366),(1175,508942496047669280),(1176,463926292795432998),(1177,3837386691973973614627),(1178,9076766473646993752159),(1179,8255144021),(1180,68725986992210),(1181,255045572327589054522597621764),(1182,4058752127208774099017),(1183,139104999932013),(1184,69827377741886),(1185,53332421566534),(1186,131403183644834),(1187,837765198806908986),(1188,69827377725500),(1189,4169450606599229481008),(1190,47834460635158),(1191,563000536661000252),(1192,128657961754664),(1193,1126029112009580698),(1194,83019436843090),(1195,50583374045252),(1196,77380661380310575825158317),(1197,121510733267131),(1198,2576128491667288936085706539925510),(1199,130307900031163),(1200,69827377856604),(1201,51682885673030),(1202,129205368479917),(1203,12751790206),(1204,129204227457187),(1205,4169450606598088564781),(1206,1126004372998037667),(1207,463922444504834121),(1208,8892258482369632387206),(1209,563017030879158357),(1210,9408965512754617630815),(1211,1058471818326024355),(1212,13466600604851732316226),(1213,1080989263015518249),(1214,3726625148994528288776),(1215,3763523139640452431888),(1216,15973802147),(1217,495453140528439334),(1218,572019281996062758),(1219,50583239729157),(1220,128657491853432),(1221,866596112242139759850610229278),(1222,9445872500150610411605),(1223,1148555359906676926),(1224,9445881518899301408958),(1225,508942496181854240),(1226,4169401045560502591513),(1227,1053962173263855674),(1228,220698924212813849),(1229,139105066909720),(1230,292766964349345809),(1231,292766963879583761),(1232,4685981960310971211824),(1233,1053962173263740972),(1234,436884902143983641),(1235,66498963696978244198965388),(1236,2292174757820739162940200003551238),(1237,46734412128280),(1238,69826371108955),(1239,10872922232),(1240,22542136057861),(1241,1139541012483776576),(1242,1139541012483776624),(1243,18777536198219676280431294076728623120),(1244,6174711827),(1245,122060220711059),(1246,9335119983066211024940),(1247,3800295016303744548899),(1248,137455464046807),(1249,74357719596867471739789348),(1250,4169292949822187536409),(1251,53329065615377),(1252,2576128492272046993798200480104454),(1253,594245072691046850945888796688),(1254,1153060609002799277),(1255,140754468700379),(1256,1153060609002799224),(1257,1153060609606901989),(1258,252563344724350988826827685894),(1259,572024230469492798),(1260,139103590449325),(1261,2576128492272047016320048250077190),(1262,9445746397716004733009),(1263,2576170576490284032236265043787782),(1264,307038147467709264539097890822),(1265,123314344747336099095494722),(1266,2515281263158786803707249154441282),(1267,1008892082800304153),(1268,572024230066503727),(1269,2271899778577775274351287710793772),(1270,837701419279843353),(1271,12433582936723997425730),(1272,119688341966159519812812806),(1273,11031504262140027600902),(1274,204807),(1275,77380144799411771899748512),(1276,172882219830605574496700169146098136514566),(1277,135252682260503),(1278,74355948137448456151293960),(1279,990910679707459780),(1280,571992890763747369),(1281,6510305365),(1282,139103993372892),(1283,10133700633),(1284,572019279445483552),(1285,16107577503),(1286,508965588745101348),(1287,38387564173825979718180896),(1288,572024230469492830),(1289,1787985130246430754),(1290,436884902009765913),(1291,4169401045560368373785),(1292,831929559901816484800003047440),(1293,128657491853352),(1294,55531042021440),(1295,508942496181780497),(1296,7971266780119782930207345771823140),(1297,193141617416327572405648146436),(1298,1134975278569955337),(1299,571992890830872617),(1300,973051399391569989443606691846),(1301,69826572148783),(1302,139105066909760),(1303,69825498406943),(1304,8187830322),(1305,8523825231),(1306,1139548160047939757),(1307,1416241614785666216112250627356033355484364806),(1308,69827175915551),(1309,16617074145268167293809603641629261828),(1310,4575269964623404245074),(1311,172882219708893786620565563086518396108806),(1312,50583239794765),(1313,5704925261),(1314,6376087637),(1315,508960090515644448),(1316,52231164649497),(1317,292768063391211537),(1318,127006345027734),(1319,5704917069),(1320,1157564200911765568),(1321,292766965087723561),(1322,562985691710357549),(1323,3578961117263801163801),(1324,62129386938416),(1325,1157564199972110415),(1326,292766965087592473),(1327,797194311400996900),(1328,696387),(1329,141304291786849),(1330,141303351337057),(1331,1157565308946219104),(1332,12913153249393488076830),(1333,436884899660742664),(1334,1157564200911765600),(1335,436900847009046560),(1336,35187123814425),(1337,572024227046498351),(1338,121504424476732),(1339,572019281996062790),(1340,153826074712310752356334116195437035700228),(1341,10872922136),(1342,77380661420849018577477782),(1343,2576145827663652890332513010057222),(1344,68727060914236),(1345,119989724978912830534524936),(1346,35736879570961),(1347,21103644591356310488466182758950109190),(1348,584378428746855199988344184989),(1349,53330542059545),(1350,102265454305338),(1351,171519594474287088917853276868329018032134),(1352,1153060607592235052),(1353,2150175607069896720337866078683142),(1354,727940178934465571109608898568),(1355,508942496182009897),(1356,436884902009708561),(1357,68725987041340),(1358,170158797617887948390144828080598986915846),(1359,1393944954803470532306562123364968728857985028),(1360,563003286044188704),(1361,4612122919273994133529),(1362,68726657876013),(1363,10804731912),(1364,9408965510005838848215),(1365,9335106465118356217914),(1366,508966138500227081),(1367,12483108922),(1368,102262165545018),(1369,1139548160853123229),(1370,10883930309550351187974),(1371,486445941139349572),(1372,68726658211900),(1373,68726725247061),(1374,1085496714625130659),(1375,17114554583),(1376,138002401026172),(1377,1139543212782469240),(1378,1139541013222342776),(1379,508966138433806372),(1380,8117540287063797284998),(1381,572025878931316781),(1382,139100973129882),(1383,15302148196),(1384,572025879736918076),(1385,572025879736934462),(1386,572024229798068271),(1387,572024229798092847),(1388,572025879736582189),(1389,9224480042224239411346),(1390,2150185509078721673959301611405318),(1391,3837359656632179630088),(1392,436899746289295377),(1393,68725584339004),(1394,139104060407931),(1395,1144042962843959422),(1396,4169428067156857503780),(1397,126455515537575),(1398,563005485268705340),(1399,4612149944720921305129),(1400,1153060609606951147),(1401,1126020316118081693),(1402,120409275457693),(1403,129205166956698),(1404,13540261456164526620678),(1405,69827176415279),(1406,1153060609002922204),(1407,8117553783565672751244),(1408,486445941139349577),(1409,21103725760616665366375855197088481352),(1410,8707786537483153784989),(1411,14160724053),(1412,139104060408027),(1413,1139536614571860141),(1414,1157494381520748640),(1415,140754468946125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2331633,get4 s2331633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2331633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a62348477109d 0x11a4422846d108d 0x138c00a446388c6 0x1394268801488d3) (w 0x542be88c69623 0x3c45d8051009a 0x11a62678468918f 0x2c4e3a781ef1079)) (q (w 0x2172234c469035d 0x2c564248857095a 0x214c58bc1510261 0x2184239852309e2) (w 0x6bc24f8b111096 0x22ec0be88c708d2 0x284c4f84b1983ae 0x231c58c81a89427))) (q (q (w 0x5f43ce4b1982fa 0x231c0d74b199632 0x132c42c4b1b82fa 0x22ec58c8b1b1622) (w 0x2c64588885c9633 0x2c5a58cc8bb1636 0x1140b24b1782fa 0x4c40e381fc9637)) (q (w 0x2ec0b24b1d8352 0x215443387f6963f 0x10641e989411056 0x5f410381309643) (w 0x2aea3dfc8bb0f7e 0x11343cf4b23873e 0x5f446381a8889b 0x1ed456987ae964b)))) (q (q (q (w 0x2c8441d4ad38f5a 0x208c13689730202 0x20ee2ae89d7108a 0x4045908b231085) (w 0x20ec426882b04da 0x2c8e080826c9077 0x15744b9883d1642 0x20ec423882510b6)) (q (w 0xbec17985d115a6 0x6a40d781d7093e 0x160c05388bb08d2 0x5f43ce87bf1632) (w 0x13740d642f3918e 0x22343aa41ad92e2 0xa2241dc75b0ea6 0x1ed438a88ed04c2))) (q (q (w 0x91c1cd8a7e911b 0x13c43d688230fa2 0x296401381c3111a 0x5942c6858b0a46) (w 0x114c27b89ca911b 0x91412389610736 0x213c42d87af083e 0x20ec4468847104a)) (q (w 0x4c424f806f0286 0x2c940eb81af163a 0xbcc11e896d0ab6 0x1e743dc81ad08c6) (w 0x2c643df82df0422 0x5f44638469014e 0x2c5c0d6c00f1176 0xf241da801485e7))))) (q (q (q (q (w 0x158c24f886a88d3 0x1ee640b87a30f0e 0xb5416580a70e4d 0x25cc3dfc7fb05a6) (w 0x384066867a909f 0x155c1878458911b 0x19ea45dc80b0626 0x219c3f348c7814a)) (q (w 0x272a569c7fb1397 0x135c3fd8807093e 0x203c3dc817d118e 0x237440d48bb9176) (w 0x1da43d182370a22 0xc4c40b87b91176 0x204a3dcc49f0622 0x4ec0ff880b11c6))) (q (q (w 0x764350849f0e92 0xb543dc89b5137a 0x7a444947b985a6 0x231e28889969177) (w 0x23742c6881b0ac6 0xc441658313046e 0x22224e5c2d305aa 0x144440d48898ab2)) (q (w 0xc4c2b1855d132e 0xb4c16a83110596 0x2c86098867a962f 0x2c96187831308b1) (w 0x1e8a593c155041d 0x191c3b488171396 0x127c40782d309ae 0x202c48a81fe8c8f)))) (q (q (q (w 0x1da409d81e311c6 0x1e8c403847b093e 0x1f9c0228702922b 0x272e0ff814302ca) (w 0x19940b882870fcd 0x1eec05387fb0746 0x191c403847b093e 0x26d426587491026)) (q (w 0x16b41bb880f05a6 0x272c0ee825f0b5e 0x163416a82cb0e4e 0x201c23d87a30b16) (w 0x24544da84cb0aba 0xb4c3a488130c8e 0x272e405849f101e 0x1c9c4e580a715a5))) (q (q (w 0x201c24f82d50596 0x10624e5c2d30c8e 0x1c9c2e6822f01aa 0xe54401899708ba) (w 0x16342c5884f0466 0xb5418683110596 0x206c3d18b1705a6 0x24544da84cb1396)) (q (w 0x1ee424f880f05a6 0x191e40987490c8e 0x17aa3dcc2870879 0x1b74117484f821e) (w 0x1b340348065122b 0x81c1128b209397 0xc441b7888895a7 0x23bc1164889861e)))))) (q (q (q (q (q (w 0xf042d04b2180d2 0x1a4477859e9653 0x8f42ba822d0c8e 0x75c381810d04da) (w 0x14c42e788030f46 0x203c18683130a6a 0x26943814b2b8c8e 0x75c59587870486)) (q (w 0x173c401881b0f46 0xc4c29a85310b92 0x2cae323880f061a 0x9bc1ca81010829) (w 0x2cb618683111292 0xa041438443100d 0x7fc405829f056a 0x11424281650286))) (q (q (w 0x7fe3a481d70fce 0xdb2221c5591649 0x81c106896d0a96 0xc3c035831102aa) (w 0x2b4c48a420d8ab2 0x1941b6820f0a96 0x26ec2ac86cd00d2 0x1f9a48ac311061e)) (q (w 0x83448a80ab11ee 0x1d240ff87ff0886 0x1e8c11989970a6a 0xc4c1868647101e) (w 0x1efc16582d305aa 0x1c0c59588171026 0xd7c14f84fc83ff 0xddc3ff87e70b56)))) (q (q (q (w 0xe9444482c706f2 0xdc2106c3f90ff6 0x12242d583e506ba 0x8341a5839b0cd6) (w 0x17ec34586810d3e 0x267c1778a390bd6 0x25241378a2711ba 0x1b2418181ff165a)) (q (w 0xfe438181d70f76 0x173440d855d0f46 0x1d2459588170a62 0x203c18683130a6a) (w 0x1a7c10641ff8c8e 0x224c2f5839b0d02 0x23745528245097e 0x9bc084810314aa))) (q (q (w 0x7fc3b482371292 0x17343d1881b0aba 0x75c3dd86c90606 0x191c40785310a6a) (w 0x2cac40b8313061a 0x8cc46341ff8e06 0xc4c3d185d3142a 0xb4c16a83110596)) (q (w 0x200c381881703ae 0x203c298853503fe 0x2cac189830d0c8e 0x836080803c83ff) (w 0x167a186c8850299 0x2c842ce44438aea 0x175412189970aea 0xb4c16a82cb1036))))) (q (q (q (q (w 0x1c0c4d2823d0a26 0x191e0ff81ef1006 0x191c340c56f131d 0xc4c38189a5047a) (w 0x7fc40181ef0622 0xc4418986808c8f 0xf04053800a8d03 0xb2c4c981010e4e)) (q (w 0x191c0ff82d305aa 0x2ad40a647bf902e 0x48427884f50fff 0x127c022852302ca) (w 0x1b24181859f0fce 0xf0440981ff0902 0x264c08181090e4e 0x15d4288881b0e06))) (q (q (w 0xc4416583130f7e 0x7fc0f782d305aa 0x1182323c8170c8e 0x1efe1878313025e) (w 0x1efc0c281a71119 0x148c278880b0aae 0x1ac16a859f093e 0x1c9c06a857503fe)) (q (w 0x15d4116822b1642 0x1a0440d8243132e 0xb2c0f78647047a 0x204c24082d305aa) (w 0x235a0d3c81703fe 0x127c0cf464787b6 0x69e0d387a28d03 0x6a23dfc395127d)))) (q (q (q (w 0x29543b4872701ae 0x69c16982d50596 0x1e8c0fe81ff03de 0x1ac032823d044a) (w 0x1b72112c1ff0a26 0x1b36366806900ca 0xbb417385610cd1 0x14a42c8858d142a)) (q (w 0x12d411b8aa50342 0x1b2418186cd0ed2 0x204c0d384810f76 0x1e8c0ff81ef02d2) (w 0xb5416587270d72 0x342176c22b05a6 0x1b2616980690136 0x75c0f381a90ed1))) (q (q (w 0x13b44f746dd83fe 0x148c294839b0646 0x1eec181896112e6 0x204c0ff84810a42) (w 0x6bc3b44303834e 0xfc181849f096a 0x50c36e8165008a 0x1fec06b867b0262)) (q (w 0x206c36480cd014e 0xbb42ad845d044e 0x7fc24082cb044a 0x8444098703034e) (w 0x13c41fb880a819b 0xc3c16a849f0a46 0x120440d85490a26 0x34a112c81303fe))))))) (q (q (q (q (q (q (w 0xb4c03480cd0136 0x336051872680d3 0x89e16982d50596 0x1e1c121898f1035) (w 0xc4c133823d045a 0x1e8c0f780690622 0x272c3b442ed83fe 0xbb41198237132e)) (q (w 0xb4c16a82cb0f46 0x1a61138069034e 0x1da436682250355 0x8cc11b899708ba) (w 0x69c16982d50596 0x7f40f78069044e 0x1940ff851300d6 0x12b4220880680cb))) (q (q (w 0x7fc58b858d093e 0x1963d181a700ca 0xd7a034c4b30b21 0x1943a4406b853e) (w 0x69e2f4866080cb 0x24ba0ffc1f304dd 0x744434225821a 0x15d4300859e844f)) (q (w 0xec41e187268597 0xecc04342d3878e 0xb564148737078a 0xbb620282e3080d) (w 0xb6e16d83b105a9 0xebc181c3450f79 0xc461ca859e861f 0x83a189c38d0a99)))) (q (q (q (w 0xb742a0438d816e 0x4e032895b0026 0x2b9a1d9c57b11e1 0x21921e2c3b509a2) (w 0x19403643f780ca 0xe6032803880db 0x25c21c2c0650709 0x1942e2460180ca)) (q (w 0x72603281c88b8b 0x2a2200ac0650029 0x19458c467b80ca 0x1b360328b108d93) (w 0xbca0d6c0650359 0x19423442f380ca 0x11a634583e880cb 0x30236ec577010d))) (q (q (w 0x134450d470381de 0xed436f4749876a 0x1e1e2ce84d10ed3 0x1e8e42183c10e71) (w 0x1eee40f83c10e51 0xfd43dec50900d9 0x1f9e2e285c10b7e 0x1fee24284810fe1)) (q (w 0x1532401c0150ca9 0x7bc13748078af6 0x203e0a18a5e9017 0x2162409c9591311) (w 0x9ea40bc5cb0b9a 0xa5c16e80cd002a 0x54e0a989fa852f 0x206e06680150d89))))) (q (q (q (q (w 0x219606680150d45 0x1532444c0cd002d 0xb4c16a488d868e 0x11cc3f742d58696) (w 0x954107447f88fe 0x23c617482b0918f 0x11fc42384790fe1 0x24562e4859c88ff)) (q (w 0x2622266c4cd088d 0x224a4b8c3b50792 0xf143bd498f890e 0x1674587859b0e72) (w 0x5ce2448172878b 0x1cea4ddc4871525 0x1a3a3a4c7170e92 0x1b024e5c0cd002a))) (q (q (w 0x133c4c449ef819a 0xc5415c49fb89c6 0x2a262bd86b894bf 0x2ad62bc83f30b8d) (w 0x1ffa34dc5770d35 0xe5420247ff8056 0x15dc2bc801495a7 0x27be00a89ee9623)) (q (w 0x101258bc5750b35 0x136c2ea4b19820e 0x9b2590c59d0b3e 0x2c962f389f103ba) (w 0xa4016894d0da5 0x275618389d49657 0x2cb62108489086d 0x101417683970cd5)))) (q (q (q (w 0x8fc4f98174965f 0x151c10e82210842 0x88605588d6843b 0x5524f9c4850fd9) (w 0x2cc6107822b0396 0x2cce107812f0455 0xd9259ac5491641 0x1c8a1b2c029005a)) (q (w 0x2ccc5984b37853e 0x167426985d49673 0x9842024b3b8b3e 0x7b40884b3d9282) (w 0x2baa59fc26704d2 0xe7c59e41cb8396 0xed440d4aeb838a 0x1674587883d0992))) (q (q (w 0x16942294b3d8b36 0x13dc4e44b418a7a 0x52a5a1c5ad15ae 0x2d1e2ee8b458c4a) (w 0x13fa575c3db15d5 0xf5c5374b498d2e 0x2d3618a84089697 0x1fd25a7c2d30e51)) (q (w 0x107c5774b51853e 0x2d4e1c7834895df 0x28425aac0ef06c1 0x10125abc4530a7a) (w 0xa1c3b243118622 0xa4421c4b598ee2 0x2d7603f811096b7 0xd3a52ac1e314a9)))))) (q (q (q (q (q (w 0xe542c94b5f85c2 0x15742908a7e8b27 0x69e0d382a296c3 0xa62151c107109d) (w 0x25e4262484f85ea 0x25e647188a1051a 0x101209ec13d16b5 0x167c33683950546)) (q (w 0x238c4bc849f097a 0x2c0a5adc58309e2 0x9b22d2c5650b4a 0x25e4581c10f03d2) (w 0x16b44eb8b4309ee 0x2284143828d0b4a 0x169620f846507ae 0x17c51f863703e9))) (q (q (w 0x3f406846378102 0x2286507826c81a3 0x25e653f89df0b59 0x1d7251fc4f116ad) (w 0x8ba5a1c7790466 0x16c2068c22b01a2 0x10225abc30b0612 0x2d8e087826d0102)) (q (w 0x278c33282a31141 0x22861ce85b116ae 0x9b420481b70c6d 0x2c661ef8b188c6f) (w 0x25aa496c4651259 0x25ae23a84b10636 0x23625b2c2370389 0xf5c2d74b6788f2)))) (q (q (q (w 0x159451e4b698ace 0x18dc2d64a3d8a7e 0x2db62f7804696d7 0x160c36486b90d69) (w 0x13942cf4b6f8aea 0x27ba5b9c3c916e3 0x27ba5bac3c9076a 0x2dde2ba8b73019e)) (q (w 0x283a5bcc3df14fd 0x2824136897907be 0xe7418c840892f3 0x283e14683549413) (w 0x2bfa5bdc95b0795 0xe545834aff876a 0x2c3c5bd4b078a9a 0x13e43334b7b8b3a))) (q (q (w 0x2274176829496fb 0x28ec00380b307b6 0xbc61cd82f096ff 0x22ea5c0c2ef0912) (w 0x2de42d748bb954a 0x15d42ce4b798b5a 0xf241da86ca9707 0x11c2f88674970b)) (q (w 0x1ec52782af064a 0x2e1e1aa84090186 0x114a5c4c4df0b3d 0x26ac5bc4b8b837e) (w 0x280c1a883550a7e 0x26ae35386fb16c6 0x2c3c1c4895f13dd 0x15d4566859b0b3a))))) (q (q (q (q (w 0xe2611e82430dee 0x2de42728b030de9 0x16742d0855b1336 0x26ac1ca839d072e) (w 0x1a9c37d85d50712 0x19921c4c5130e12 0x248437f49ab8912 0xe2438788730e16)) (q (w 0x1c1c2ac88908713 0x2de61a883310666 0x169424f8ae50b5d 0x1bca2d2c58311c6) (w 0x165400543898712 0xc0e1da830295cb 0x25e613681f312f1 0x181c5c6c0b30179))) (q (q (w 0x26e41ed832113e2 0x91c08684050812 0x16b42748534971f 0x43413681d709a6) (w 0x1dc424287b89723 0x10ac44b4b938eee 0x2e4c26d8534912f 0x78c0eb89db0912)) (q (w 0x43410d81dd062a 0x14d62b485ad09d2 0x1f3427e84c511c5 0x16b429a82c50fb2) (w 0x1a440f185130b06 0x77402f869d0bf2 0x15a4086821b03da 0x9b418a8b91062e)))) (q (q (q (w 0xc92162c569021a 0x19bc11c82c51482 0x10242ff85f90c8a 0x144c2c18b19080a) (w 0x78c43f86510436 0x43413681ed03ba 0x2c843b089e2858b 0x14d61ca855b0aca)) (q (w 0x8e2520c8050711 0x19bc31d85f9145e 0x160c20383250ce2 0x1d925c8c6510a26) (w 0x2cb44e44b939106 0x1fcc3db83a70fde 0x123c2158b8c874f 0x179c30383db1392))) (q (q (w 0x16b4086865107be 0x86c1d385ac8f6f 0x17ac29a8b93021a 0xe745208b9107be) (w 0x78c0ee81ed058a 0x194410d887f04da 0x1f7a162c389021a 0x15944f443a783c6)) (q (w 0x19c4337866b0bf2 0x192433649e9864a 0x15a42b285670472 0x2c6431b85ad1483) (w 0x121c5598a1a965b 0x276c5c6c5750606 0x2cb411881db0e7a 0xf4c1ed83170e9a)))))))) (q (q (q (q (q (q (q (w 0x1d1c2c184050812 0x2cb613687410d5e 0x199459d8b5b0ea1 0x16bc0db855b0aca) (w 0x1d0435787470b62 0x19961ce83950eae 0x18d405588db0181 0x16b42a581b706d6)) (q (w 0x1cec5208b21166a 0x1d0435787470b06 0x2e344494b3584da 0x2c0c11881db0e7a) (w 0xf7c1ed874d166a 0xe541ce866507a6 0x1d1c2898373165a 0x9b413487410d5e))) (q (q (w 0xe2408682c51696 0x2904539863486e7 0xb141b987448ccb 0x10a452789e8858b) (w 0x2c645a5837396ae 0x27a65b1810d0812 0x156c5208b210ec1 0x10ec3e64a738b06)) (q (w 0x221c06147cd84e6 0x290221dc43b0522 0x2c0e214853f16be 0x276c11c848f112d) (w 0x181c31d8373008a 0x18dc0db8b250bf6 0x9a458185ad0a36 0x2d8c5a5826d16ae)))) (q (q (q (w 0xf6c2048b190852 0x166a1b9c10d080a 0x15d4181848703b2 0x27a43c989db121a) (w 0x7ac11881db1062 0x10241e983db06e6 0x9a42c18429080a 0x1f3228dc10d04da)) (q (w 0x25e413c87611162 0x18de24f8b57137a 0x18dc0f582310f25 0x2e0c2d085730ae2) (w 0x146c1ca839d0b3a 0x9a410d826d1696 0xe2416285d5021a 0x2c842ba803c858b))) (q (q (w 0x160c1b983950e32 0x43410d82c50232 0x21cc397451b8712 0x18de28989e9121a) (w 0x1d861ce89c91141 0x10dc1ef84790875 0x1d842b284210b5e 0xe54439872f0b4a)) (q (w 0x7a40f1871f0c6e 0xb1428d819503b6 0x9b45ab821b04d2 0x10ee1c4810d1696) (w 0xe7438f89790e65 0x1cca28dcb4b16ae 0x10ec28d837303d6 0x4342c1821b04da))))) (q (q (q (q (w 0xb1439a82c50712 0x18d40228324858b 0x244a21dc5eb0cea 0x91c4f886070166) (w 0x10141ed86511372 0x18ec302451b821a 0x30413780b30472 0x90c28d807b0102)) (q (w 0xf6c20489b9048e 0xb142c1810d080a 0x16961c4810d0436 0xd34302c0930a8d) (w 0xf6c21089110166 0x57401d840716fe 0x30c3b389090876 0xe5c1ce81ef017a))) (q (q (w 0x14d44f886070cb6 0x191411c826f0bd6 0x91c12286510bfe 0x160c16282430436) (w 0x5761c4810d0b4a 0xd362ce85751159 0x59c557847b0595 0xe240ae81ed007e)) (q (w 0xe541a685d50a26 0x57616282430b4a 0x18d4322823904dd 0x108414a42cb8bfe) (w 0x24c19b854706a6 0x1dc01b83db0166 0x2f406189e30082 0x192432d860714c2)))) (q (q (q (w 0x9bc11c8a730c86 0x19440ae82cb073a 0xe541a685d50a26 0x91c122821b0b4a) (w 0xe2408682c50486 0x11bc15240378b06 0x30a159c2b30572 0x574165803700f2)) (q (w 0x91412385830ca2 0x144c1c4810d0436 0x16941ca834d0baa 0x1cd201bc2c50486) (w 0xdc3ca877716de 0xde1628243047a 0x146c0aec07b0185 0xb14086821b0812))) (q (q (w 0x5a434042cb8712 0xd362ba822b0b3e 0x2dfa00cc0191445 0x63c484803b8076) (w 0x1cf405e80c30ca2 0x1d9c00c834d155e 0x27c432d86070186 0x9141238243047a)) (q (w 0x19441cb839d072a 0xd3439e4421821a 0x10844e380c300e2 0xe54121823d021a) (w 0x5a424f81a2869b 0x1cf42ba822b0b3e 0x7a40f180c30032 0x434328834d04be)))))) (q (q (q (q (q (w 0x9141238243047a 0xdc165839d072a 0xb141c4810d0436 0xbcc0518688806f) (w 0x5a0d1c7170e76 0xb2e17982c58146 0x2d5c332434d8eea 0x10ee04d80a88843)) (q (w 0x9b228dc1eb04d9 0x1c8a29ac10d03c6 0xbcc48245a5808a 0x2782321c72d0c6f) (w 0x160c0f681dd1492 0x15a42d7874f0dae 0x19960fb89e08c93 0x175433288830fb5))) (q (q (w 0x206c2b884d10b36 0x40c00583b50792 0x192413681010212 0x1b5c2c185ad0b5e) (w 0x1d3c396883f0712 0x1dbc321878d0ad2 0x190c3c68243006e 0x24da340c0370ede)) (q (w 0x14fc2b2856713ca 0x59a3b0c5af0d13 0x1f363a7883f13e6 0x78c3e680450fd9) (w 0xdc1c486810e9e 0xe261e48b88806f 0x29ea340cb1916d5 0x8dc37a87cd85e6)))) (q (q (q (w 0x71437886f70fb7 0x1c4c450c4c3112f 0x12cc1eb8978915b 0x1d1c2ae89730b5e) (w 0x86c4ca87590e82 0xe7452048b1821a 0x24362ae87dd06e6 0x25cc24f8b4d0a6d)) (q (w 0xb9420449db873e 0x86c4b984891392 0x26940ee81ed021a 0x27961cf85af0b5a) (w 0x8e44f289db0fa9 0x13a41ef85ff0c8a 0x2d5c48685ad0b5e 0x75c43f810d0436))) (q (q (w 0x8444d281dd03da 0x8e41ce87b693cb 0x17fc32287dd06e6 0x2d5c48685af07be) (w 0x1e4a1b9c10d0436 0x13a41b9823313b6 0x86c5ab890d0b5a 0x7b40ee89e5021a)) (q (w 0x22c443f89a503ae 0x16bc1eb868086e7 0x1d043a3855d073e 0x43410d83730eb2) (w 0x191611b887e86e7 0xdcc32285350eb1 0xdce01b85d3115a 0x14d612188970e25))))) (q (q (q (q (w 0x1fd22e9c9090649 0x128c4d447b7900a 0x2cc30b8324912f 0x27c42f586070cea) (w 0x20ba456c245048e 0x20be10785570ab2 0xb9444b89c71159 0x26e42148b4b0812)) (q (w 0x91c4b98a3301c6 0xe7c2ae810d048a 0x225e25c858a81c7 0x1e54458c2f3135d) (w 0x1eda486c7350eee 0x38e086821b01c6 0x38c3dbc1a30e79 0xfc44940e38486))) (q (q (w 0x14bc5048167094a 0x8aa252cb4b0902 0xb9c560819f02d2 0xf6c45682df05ca) (w 0x8f44dc8409080a 0x59a0cfc1e3021a 0x30a173c045090a 0x205408689130076)) (q (w 0xec23d818e8077 0x196c303819f13c6 0x91412389f10bd6 0x90c3cb88150fba) (w 0x155c429403b90ba 0x2ac0a18471041e 0xfc085815f02ce 0x217425282e70076)))) (q (q (q (w 0x91c11e87dd102a 0x78c086821b048a 0x2d943ac403b96ca 0xdcc29a80e30076) (w 0x10a4340403b806e 0x38e2d783d70612 0xdaa0afc0a30d85 0x6c20cfc347016a)) (q (w 0xd34399437381b6 0x168c1a5803a894b 0x14d601486088077 0x1cd2304c15b1349) (w 0x1bda340c7771162 0x30a3e6c6f10f9a 0x28cc29a46098c12 0x2bac4e389131372))) (q (q (w 0x91c122839f0aba 0x71411b82430f6e 0x43430441c59142 0x71432280e30c13) (w 0xec450810d0436 0x15b20e2c39f0aba 0x4ec37a456d89ae 0xe5459d8b210e16)) (q (w 0x1c4c2ba86f316f2 0x2dfc09d82388c8b 0x196c303863b04de 0x30c4f885fb02b6) (w 0x90c4848913138e 0x4344d88247048a 0x1ad2450c10d0ca2 0x86c45046b592da))))))) (q (q (q (q (q (q (w 0xec0e28645021a 0x2e3c5c348ad8b46 0x33c50d48b1821a 0x175426c895f1353) (w 0xe542ce859f0e2e 0x1d1c061801b1162 0x86c11e803b0b46 0x1d645668575021a)) (q (w 0x71411e8645115a 0x1cf200dc5a30076 0x6c37b86b71142 0x6e0e2803b0486) (w 0x194366817f035d 0x192322c0df076a 0x228659d80d912a6 0x1b2437a813b0e16))) (q (q (w 0x2df2364c7130aea 0x178438585fb051a 0x8c19b89d90bba 0x2d8c1aa83510502) (w 0x280c38086fb0d4e 0x1b3433d48ad823e 0x9b42b8857303ae 0x22b41ca83fd1642)) (q (w 0x24042d785ad0dea 0x1bc453d8569145e 0xec0e287130036 0x1b2437b43fd8b46) (w 0xec3788a7b07fa 0xff637985a3038a 0x182601d801b0c12 0x1082071c93701c5)))) (q (q (q (w 0x29044bc85af07be 0x30c46d80e3073a 0x38e0868b4b04da 0x9b2210c1d704d9) (w 0x1b26086887f0322 0x2d5c3648a6101c5 0x43410d810d04d2 0x71400d83fd0c12)) (q (w 0x196c48d401b8076 0x2a941d182f08077 0x230c3b78949133e 0x38e4208247048a) (w 0x1e34384872d0c6e 0x168c1a580370486 0x190c3c641c58036 0x1f4a178c01b0486))) (q (q (w 0x2cec1ca8a851372 0x4ec09985751072 0xbc43b780e30272 0x1e3412382450e12) (w 0x7142d1801b0486 0x4e6591800a81c7 0x289c4cf8b810b19 0x1e34119894914ba)) (q (w 0x157439685ad0c6e 0x71600d870901c6 0x9b4178c1010131 0x1e3448286490c8a) (w 0x714420872d0c86 0x1c24071834b0ede 0x2bda0e2c01b107e 0x228448243fd81b2))))) (q (q (q (q (w 0xdc2ba813b1072 0x2404420878d0e5a 0x6c1a581c514aa 0x17ea01bc0e30b46) (w 0xdc3a740e38212 0x11f43f9401b8036 0x71625a8732806f 0x182609d84b1158d)) (q (w 0x18de13a827908a1 0x21c2321c23715b1 0x4ec0ce46498856 0x3441c7822e8d93) (w 0x2b6a3e9c5751122 0x106c20a83ad0b2a 0x16560f5890a8837 0xeb44c48ac31129))) (q (q (w 0x1842450c9d1077a 0x18462318847083e 0x289c13480eb167d 0x3160d680c4915b) (w 0x6b6013802b02c9 0x22c601f80451249 0x7bc57481670292 0x2bcc04348db88da)) (q (w 0x2684543490b9582 0x293c458492583de 0xbcc5674937804e 0x9cc13c843492a7) (w 0x1cbc4a9877092f3 0x2d841cd858a92a7 0x16b413681030212 0x57e0af873693b7)))) (q (q (q (w 0x6e24f2c1211529 0x3143b941b98206 0x4ac0b140c58e62 0x289c2fd85fd024a) (w 0xf045c14125933e 0x17f61d6872682c7 0xef44cd477389a2 0x266e26d88cf0b42)) (q (w 0x2c3c26483ad13dd 0x27a62ba859b0b3a 0x27ce1de84e50b41 0x29ce2b885730e4d) (w 0x29cc2ce87730b35 0xf23b9c8c913e6 0x3340544a959646 0x166c58783ad0992))) (q (q (w 0x2b062ba81630b3a 0x200a563c045074d 0xf041064803819a 0x38e08180e2959f) (w 0x29fa298c49f0a61 0x9a42d681030212 0x2b66475870a94ff 0x275a574c55d0e1e)) (q (w 0x12b42914aeb84be 0x15742788aeb0e16 0x2ba422484630e1e 0x4240334ae98e26) (w 0x12cc12282470736 0x2a5c4a4880b0946 0x157456887510b1a 0x223e256888e95e7)))))) (q (q (q (q (q (w 0x12b44478aeb1075 0x223e2ae84490b46 0x223c4a9c9530f1d 0x118c57982330c86) (w 0xe6c51b488f8892 0x25244cf8ab90972 0x8b251bc55d0b1a 0x225a575cb3101f6)) (q (w 0xb2c3c948978746 0x2b5c51b823315e7 0x211c30887750e66 0x1d54370880d0faa) (w 0x1846224855d111e 0x127419a8377069d 0x284412388db0866 0x236a447c2e513ae))) (q (q (w 0x12742f080e311f2 0x223c2b386670cd6 0x148c0a4814705ca 0x1b444c289a10a4e) (w 0x212c42c81ef09e2 0x1d6437487dd102a 0x1124231801b07f2 0x1bd2308cae90c22)) (q (w 0x190c22f87cd8f9a 0x2522447c7130e1e 0x32251bc99f153a 0x9842c489b11372) (w 0x236c2518121146e 0x148429385231162 0x275c12282470c6e 0x7bc0d686431466)))) (q (q (q (w 0x10b400d83f908da 0x1eda064c4f10aba 0x3244eb86430486 0x29544f540c98aba) (w 0x2524177839b150e 0x1ede2ae858d133e 0x8dc1198af30ee9 0xb2c1218792946f)) (q (w 0x12243ba85ad153b 0x28dc2c687b70956 0x1b8440687d50e66 0x10b42ae80c90eaa) (w 0x1ede4cf89e08193 0x22c43db82610185 0x275c5088ad7048e 0x7bc291852705ca))) (q (q (w 0x236a3dbc4f108da 0x9b426382470332 0x524071869104de 0x159c229866b0bb6) (w 0xb943db853d0aca 0x7bc27885270a46 0x1f7440a885908da 0x223c06487590dd2)) (q (w 0x6c1fc8611085a 0x18462ae8ad88193 0x594013807b1249 0xe6c336862b029a) (w 0x25844bc88850a52 0x268412281ef095a 0x24960f7870b111f 0x2584294839513b9))))) (q (q (q (q (w 0x2584256895292c3 0x16bc13683d30202 0x168c2e8801b124a 0x190c0f7897b1466) (w 0x1844119855d0a42 0x2432308c0c90e22 0x25e611b89258466 0x1f3632182430f99)) (q (w 0x25824bdc0c50f21 0x9b41e98101037a 0x12043e685af04ce 0x6c0f786110e22) (w 0x1bcc2ae85a30ba2 0x1e5411b8680837b 0x2c544ed824315a2 0x15743ec86e51092))) (q (q (w 0x7bc447461183de 0x190c12189530902 0x19a3e6c55d0a42 0xf4c4b084ad148a) (w 0x40c08484ed09ea 0x264c2d685af0202 0x14840f784810036 0x184451987cd0aba)) (q (w 0x19e2ae85a30ba2 0x13b612186431219 0x13b452a892504cd 0x267c30944ed83de) (w 0x157429089491502 0x2d82308c247048a 0x246c214834f066a 0x14a4293865b0b12)))) (q (q (q (w 0xfc02288b1164a 0x184e2ae852103de 0x4840a0861f0299 0x26c4309816502ce) (w 0x91c30882610436 0x120421681ef048a 0x29145b041418c86 0x10a40d681090206)) (q (w 0x4041e989610b12 0x264c2d685af04ce 0x13b42408a330282 0x6c1fc81ef00ce) (w 0x157406485a30ba2 0x11c0604067837a 0x16bc5228a7e8283 0x68c39e82430466))) (q (q (w 0x1abc3a086430a42 0x19e2ae81bd00ce 0x1cca0dec8ad0b5d 0x12ac1a644ed946e) (w 0x1b841218a870f26 0x16b2290c7d5101a 0xe8c1cd85211356 0x267c4a48a2711ba)) (q (w 0x1f543878733146e 0x3242ae80670eaa 0x10d41708a4080cf 0x148629e88790a52) (w 0x148425784b11481 0x184603387128a43 0x14a40a6893702c9 0xbcc0af4613910a))))))))) (q (q (q (q (q (q (q (q (w 0x2792321c7370c3f 0x267c4f88627144a 0x12040f788150dd2 0x5823e6c24510ba) (w 0xc3609d84b1061a 0x27c431382430472 0x31c01f85fb0c76 0x7bc240823d04c2)) (q (w 0x31a11cc247048a 0x1f34130863b944a 0x7bc429823d0aae 0x27823e6c85d0902) (w 0x21e62d685af09ea 0x99c00d83f90a42 0x7bc13681090206 0x27843b0488f8902))) (q (q (w 0x40c00d83f9115b 0x1f340f7826d0212 0x1d6437487dd102a 0x16b451e85b0921b) (w 0x18443e6890d09ea 0x324033875910b2 0x2a1a033c01b07f2 0x287a064c26f0212)) (q (w 0x29143b346118212 0x22ec43447cd9492 0x99c13483e3036e 0xe8c2ae89410b5a) (w 0x1f1a1f1c9490736 0xfe41f18267036e 0xf8e2ae85ad0036 0x1f1e2d78a4910f1)))) (q (q (q (w 0x21a601880b700d9 0x148c29382e50645 0x14662408518921b 0x7bc0b2c48102c9) (w 0x246e013802b0d5e 0x127c1378b5d0a51 0xf040f784810b3e 0xfe438086f10de6)) (q (w 0x914033801b0aea 0x26a2492c711048e 0xf041168389140a 0x120423987170ea2) (w 0x246c49249538aea 0x1ec4db49258e22 0x4ec0b08167122e 0x1bd416f84df0e16))) (q (q (w 0x257c2948b7713de 0xf0457a859f093e 0x8b41fc86f10de6 0x182418649178aea) (w 0x8f41238916861b 0x2594393491784be 0xf041de83ad0e32 0x254c48b892492c3)) (q (w 0x1c4411e80670036 0x167a48bc2430dee 0x120437949258782 0x27044f749a98e22) (w 0x1c2c3838389140a 0x39c2ab852111ae 0x2d743868a3901d6 0x148c29484f109ea))))) (q (q (q (q (w 0x1a9c2c1859f093e 0x9b437887010df6 0x1bcc1e081ef04ce 0x15d400d83f90de2) (w 0x132e26d84ca81cf 0x1a6a16dc34b05b5 0x154c46345218a9e 0x231e2a88ab48d37)) (q (w 0x2c2a0cfc559033d 0x154c40349ab876a 0x24562b78914900f 0x1d224e0c02d13a9) (w 0x173c450474985f6 0x1f9e2a987e69143 0x6213cc2790c19 0x173c4cd401980e2))) (q (q (w 0x18362e789e880e3 0x2cba458c0271161 0x1574344499b8ca2 0x22ee11b88ba8d13) (w 0x1ee200cc0270031 0xc14458402788f2 0x22c618288da8f73 0x39a45dc1db1175)) (q (w 0x26a42898067122e 0xf40f78b2281cf 0xf042c186f311b7 0x19c1a580e70de2) (w 0x39e00d8513122e 0x245e2398b010dfd 0x1c9c06881830d25 0x275e289806693ab)))) (q (q (q (w 0x6b431b86890f6d 0xfe44eb858309e2 0x120c0f78a590036 0x4ec062448381ce) (w 0x7bc2418845138a 0x3161a587e301ce 0xe544cf81991605 0xb942cf89df1162)) (q (w 0x148c29387b7093e 0x13c40d6863714b2 0xfe407381ef0b06 0x15d412282470036) (w 0x27041af41ad93ae 0xccc5428a430f9a 0x202441788451342 0x7bc2898463035a))) (q (q (w 0x2b3407d8245048e 0x15d411581cb01ce 0x6b6062823d13ae 0x2bd41c48a051311) (w 0x1cd4241c5750782 0x2a144ef480993ae 0x148c29387b705ca 0x275c2c184f10c6e)) (q (w 0x914123801b07f2 0x12040f780e714b2 0x290c01d89f08c6f 0xccc01dca8506a6) (w 0x2cac52c8637105e 0x6b421688090902 0x39c0f780fb018a 0x8ac0e58acd0036)))))) (q (q (q (q (q (w 0x31611e89d70aea 0x212430486b50eed 0x156459c80b510a2 0x12c40ce41ad8aea) (w 0x21144bd82390276 0x6b448d8a590c6e 0x7bc2c1851308c6 0x8ac0b4824301ce)) (q (w 0x15d411e80c50ab2 0x542a041ad93ae 0x2bd41c48a050473 0x246c31b87310782) (w 0xc405a81ad1012 0x15d406285591672 0x2d611e801b13ae 0x1e5435b86370f21))) (q (q (w 0x2d4a05ac243016a 0x3162a680a18142 0x15d405a85570696 0x6b611e89d7159a) (w 0x118e09d891d0fe5 0x257c4c48b730eee 0x1cd41e08af50b3e 0x2a231bc5751092)) (q (w 0x18dc2418891068e 0x6e2241c5570696 0x18de06389e50c4e 0xc344b0893f0c25) (w 0x91c11e83f901ce 0x189c4eb8575048a 0xc360f78a5913e2 0xc3444883310075)))) (q (q (q (w 0x296431b8045007e 0x6b424184811236 0x6c07381ef13ae 0x155c2248245047a) (w 0x79431b403b816a 0x1e5435b87850902 0x2d422485570076 0x7bc11e82450486)) (q (w 0xf04218403b81ce 0x13c400d81ef0e6a 0x275c2ba885108da 0x2b141f58302816b) (w 0x2d422f8794835b 0x31456640b590a2 0x15d405a85570696 0x118c42440c593ae))) (q (q (w 0x2241b884148607 0x2b144488aff0716 0xfdc2cf86810606 0x94403687350782) (w 0x39c1a580c504a6 0x2d42ab86e70036 0x247205ac9d70aea 0x6b442440c58276)) (q (w 0x167c34087f3018a 0x15d405a87350782 0x2d600d89d701ce 0x304022803f1381) (w 0xf0409c41ad929a 0x160c1a580b50e6a 0xec00d81ef13ae 0x13d43e888ac816b))))) (q (q (q (q (w 0x167c24f852309e2 0xfe44eb85830aea 0x42408184810036 0x39c48d8b571326) (w 0x160c1a5800b03de 0x4e64c9810113ae 0x2d04172814909dd 0x148c29385b10ace)) (q (w 0x1c9c27887b7090e 0xf041de83ad0e62 0x7bc4eb85830272 0x40c240801b07f2) (w 0x246c5ab89930212 0x1a8422d413981ce 0x167c5028a35023a 0x1cbc2ba85130b46))) (q (q (w 0x94e1ca892284a3 0x2244050822f04a2 0xd2c38f872b111e 0x39c48d8b570b06) (w 0xec05a81390aae 0x2a0a128c9d70aea 0x148c27a81b9126e 0x39c08181ef0a52)) (q (w 0x15d449282508607 0x1124181849f13ae 0x264c5ab891b0272 0xfe405a84810076) (w 0x248c39542518036 0x94404c83950782 0x40400d89d70696 0x94605a803b1326)))) (q (q (q (w 0xef41d6819f13a9 0x167c207840b0782 0x127c4eb85750b36 0x246c09c84490606) (w 0x120401d899316ae 0x94400d83f9016a 0x1c6c2b488788273 0x246c09c80990782)) (q (w 0x264c08081030212 0x6c1fc803b016a 0x39c4eb85830696 0x20ea05ac7570077) (w 0x167c0d1849f03d6 0x1d4c38b846b0782 0xec2ba85130b46 0x4e64eb80b50036))) (q (q (w 0x89a128c0a11121 0x2fc55b8b010212 0x83c3a880ab017a 0x62450d86a10712) (w 0x167c0d1849f12be 0x254c1e08af50aae 0x15d411587470e2e 0xec11e8247048a)) (q (w 0x275c05a80e70036 0x1a243e340b58272 0x6c1fc89d70b06 0x2984073861116ae) (w 0x2d4073c0e713ea 0x1cf412180e6816b 0x14d201dc0b50076 0x10d2048c0ed0122))))))) (q (q (q (q (q (q (w 0x110442440b58972 0xec450885681cf 0x18ac34f41398036 0xb40158454844f) (w 0xc0e05286c0805b 0x27ba186c6cd0b3d 0xd6a1f5c96515ea 0x152c2be857f052e)) (q (w 0x116e26d8b28881f 0x1762231c2451425 0x13d6394848385e6 0x12de19484dd096d) (w 0x184e1bb833906bd 0x23fa315c55d1465 0x18de57a890b0996 0x153235ac42508a1))) (q (q (w 0x135421f47538afe 0x21745658680887f 0x17e4337832689ab 0xcec56e82b48f6f) (w 0x16a427b835f0672 0x11f44988451028e 0x1cd219cc29f083e 0x135442447c7814e)) (q (w 0xad614282b489ab 0x9a23e8c7c7104d 0x12e4253866b01c6 0x2b8c2ae858d15ae) (w 0x8cc12182689013 0x40452f8414905f 0x25241e98395105e 0x11412183711282)))) (q (q (q (w 0x8cc23e82870696 0x20ee38887f310ba 0x1792422c23304d1 0x17fc15284f9056a) (w 0xf9434286870cbe 0x4242ae89410b5a 0x20ec1ae88450206 0x1b943ec8ae31012)) (q (w 0x11f411983f91022 0x217438887f3008a 0x13543ca82431092 0x1e5215ac7570fa2) (w 0x43442e84d5105e 0x1f8c38882b5107e 0xf964fe80be856b 0x20fa26ac57d0a99))) (q (q (w 0x1f1c15a44f9942a 0x12fc255866c856b 0x1a1643f883e8957 0x252455282ef0cd1) (w 0xddc0b947d191ba 0x5ce46e894905de 0x15c436f83c90e51 0x4e44134809870e)) (q (w 0x2b4a09cc7c7056a 0x13c42ca42b587a6 0x20be15089328f8f 0xaca41dc1ef0ead) (w 0x7b4021826f00fe 0x19ac54386f30cba 0x163457184b9094e 0x1c4c37f855d050e))))) (q (q (q (q (w 0x4e435386fb0e02 0x189419c89e48567 0x19ac37981ed0086 0x11e444b839b150e) (w 0x1bfc2ae89491572 0x91437d87010e26 0xacc1ae81391656 0xa6c25b42b38e0a)) (q (w 0x1bdc37a86f107d6 0x1c14121823d00ce 0x1c2c1598713046e 0xce600d87048567) (w 0x8dc1df83eb0de9 0x1c4c1ca89490de2 0xacc11e82430dee 0x183438742b38672))) (q (q (w 0xacc12183390dee 0x1bca159c7050076 0x157438086a7037a 0xce41fc87db0e26) (w 0xfae37887130566 0x157401d81bd07c5 0xfe41f586f70466 0x1bec35382b30672)) (q (w 0x1bca0dec7130e02 0x1c437b86f51402 0xce401d870f0c1a 0x13242fe4071837a) (w 0x6f62cd8b0f0b3a 0x116a159c39b0c15 0x12f421a43398b9e 0xa3629e89df051a)))) (q (q (q (w 0x173c39d845b0e2d 0x1c438243e38eaa 0x19aa1f5c7e300e3 0x8dc462445b8d7e) (w 0x17f644184b79686 0xa1c580858906a9 0x28c347865508f2 0x21bc30f82f30272)) (q (w 0x18360c481a28c17 0x1c8a0c0c57d0301 0x2a7c21a461f850e 0x9e615982790872) (w 0xd2c054808f0c3e 0x225c355871f0e4a 0x1cbc23d86d10aba 0x182c39b813910de))) (q (q (w 0x1624580408f8c1a 0x2d643b2835508f2 0x21bc09c82370ee2 0x107c19b86048567) (w 0x27c423185e1017a 0x151c19a889288c7 0x108c442812b097a 0x914130828d08c6)) (q (w 0x5840c786d1048e 0x11ec09d8167007e 0x16b2146c13903c6 0x1a2408187610cca) (w 0x59c01f828d04da 0xfe423d81e30276 0x1d64146c1390036 0x1f74374884b0ef2)))))) (q (q (q (q (q (w 0x23c43782b3102a 0x1dd41468754811f 0x211c3ea86e10596 0xec0b185cf14b6) (w 0x160c437801b07f2 0x173c0de4163811e 0x23c2ba81630e66 0x2a34047c01b0076)) (q (w 0x203c09841638466 0x5fc55e82790866 0xe543c089b90b16 0x1b4444b877f0d6e) (w 0xfdc3008538837b 0x6f404c811501b6 0x58c007834b0e7a 0x28cc25b80670036))) (q (q (w 0x2abc437878f0aba 0x58e09c808f0466 0x37c0d741bd82be 0xefc265801502fe) (w 0x240c1fb428d875e 0x1d640de828d0132 0x12dc033801b0696 0x4e404781630dd6)) (q (w 0x9b40ee89e082c7 0x2a74344824b0b5e 0x2a1419c880d0f26 0xfe401d818907c6) (w 0x40405e8a610436 0x160c047834b007a 0x6f600d81630782 0x13644de8231132d)))) (q (q (q (w 0x16742d08afd0ae6 0x1dd2125c3c10b9e 0x92c3c98231037a 0xec00d808f02c6) (w 0x1cdc2e7877282c7 0x58c399871b0466 0x23e00d803b011e 0x265a0b1c5cf1581)) (q (w 0x233c4f985710ae6 0x1cca0dec7930b9e 0x6c01d88cf0596 0x5a4364424b8aea) (w 0x257c57a822b03b2 0x99c221823d093e 0x1d5439981e30782 0x92c0b185750eea))) (q (q (w 0x23c00d803b0696 0x1ccc53988ce82c7 0x40401e83c1077a 0x160c0de824304d2) (w 0xf04106892a837b 0x7662c1871b0eba 0x28041348acf0e31 0x7662c181d90486)) (q (w 0xf0412188e70079 0x160c0ec87170e7a 0xec1a58163037a 0x22b20b1c08f0036) (w 0x18da0decb5714c2 0x76639b877912ca 0x28ec14a88d30259 0x1d9c55c848b091a))))) (q (q (q (q (w 0x56c0ac865b0b0a 0x18d44f889b11212 0x6c1fc803b0d12 0x298410d8245048e) (w 0x237413780c300f2 0x56e04789490746 0x58c03381d90c56 0x23c13781d7047a)) (q (w 0x7664cf81a280cf 0xa52106c6430ef1 0x49410284850006 0x91c09c80bb015e) (w 0xe12281b90cb6 0x23dc05f801d0529 0x27d40dc865b0006 0x22742a381a3048a))) (q (q (w 0x1a1c2d58a690666 0x17c55c848b0912 0xfe44fa87670bfe 0x15740ec8245048e) (w 0x25241d1839b11ba 0x844033820d011e 0x1574519801b02c6 0x2372001c163041a)) (q (w 0x1d1c3a08949046a 0x86c49581e90eb2 0x91c0b1808f04de 0x12440bb4067848a) (w 0x4960d281a10266 0x66c0b081291169 0x1224260847b0276 0x227429a4125824a)))) (q (q (q (w 0x640008021017e 0x177200cc1250096 0x14d431f88f7105e 0x150c19b833308e2) (w 0x6415f8a4309fa 0x17d434489e10b56 0x17c34e862f0cb2 0x1d640dc80e30cbe)) (q (w 0xfe401d86e90fba 0x4e40b1808f0036 0x42412282470422 0x66001806704c6) (w 0x644a48aa50c31 0x4241228247011e 0x2052001c00300ce 0xc00cca330aba))) (q (q (w 0x12243b3400382c6 0x16b41cd83a3036e 0x642ae894911ba 0x40c133807d02c6) (w 0x86047800304d2 0x1ba43ac8a270379 0x58c00d83f90042 0x9a4081826700fa)) (q (w 0x1cf2001c08f0006 0x19e08080218132 0xe5400c834b02b6 0x1e5c09c808f1292) (w 0x4960b180030486 0x91c55288bb0191 0x25241cd83a3024a 0x90c35b877f0f2e)))))))) (q (q (q (q (q (q (w 0xc0b18019011e 0x7d435f86388193 0x2b2c11d41258c6a 0x6dc2448099024a) (w 0xe541cd83a3093e 0x15744a488dd0b5a 0x58c00c803b0696 0x404133807d0006)) (q (w 0x4e406482690206 0x6dc0de4019811e 0x1ba43cb85690b5a 0xc0b1801b07f2) (w 0x9a4081826700fa 0xe00c808f0192 0x22f200cc3a300d1 0x1dd43b6857b0b9a))) (q (q (w 0x179200dc77b0ede 0x253c214855f05d6 0xee571858f0b22 0x1e431a80190f95) (w 0x86c0618a6115c6 0x86c476406984de 0x8440018069150a 0x12e42c840698512)) (q (w 0x2b8c55c88930746 0x23e0da826e80fb 0xec327406980d2 0x116c325403b849e) (w 0x1d6a064c24f11da 0xa2406441258af6 0x2b8c10883a30193 0x12fc0644129954a)))) (q (q (q (w 0x2b8c55281290b22 0x1a400181e90422 0x1642034c08f04de 0x15412740c9897e) (w 0x17dc329804b00ae 0x6840ce866d003e 0x8f411581690fb2 0x126c35040558422)) (q (w 0x67400f804a8253 0x176c2f9801f8342 0x12e5718aa50032 0x15ec57a86b915b5) (w 0x12e25a804a8267 0x1520adc57b10bd 0x2b8c55285910746 0x12ec073405582b6))) (q (q (w 0x98c0018055093e 0x1ae42a0405580d2 0x25b435c868c81cf 0x1a320adc77b0e72) (w 0xefc02880e10136 0x1dec39c8ae705e6 0x15ec2be857f1086 0x15602a868082c7)) (q (w 0x224a064c3a30191 0x11fa0bbc7c50da6 0xa043e1419b8fc6 0xc0419387f10eaa) (w 0x17dc00f849f096a 0x2a94335866d0ce2 0xcac0cd8a6115c6 0x1b416f83bf009e))))) (q (q (q (q (w 0x126c4a2800f002a 0x22f42e385cd039e 0x5a40c4834b07de 0x8b40658af50456) (w 0x23dc3f6419b8aa2 0x1d3c3628b330156 0x8f435c85510336 0x154c59986a2833b)) (q (w 0x8b435c819d01f6 0x12c399419d847a 0x1c7c39588bd0b9a 0x434084819d13ce) (w 0x5a402a806904c6 0x1fda025c23d0456 0x1a3459980ab11ee 0x20dc35c85590eb6))) (q (q (w 0x8f4001804b0e72 0x2ccc16c81848097 0x8ac0c489670aa6 0x8b435c835d01f6) (w 0x7c30e81c4833b 0x154c59985f7030a 0x6744f3871f0cda 0x2b8c0c481090006)) (q (w 0x3ec11580c9154a 0x7a0cec35d045a 0x1f8433685f711f6 0x2b8c0848003033a) (w 0x6cc0dd80c9154a 0x12c1ae8b2b11da 0x40c108823d0006 0x7e03482630212)))) (q (q (q (w 0x4943fb84851635 0x15ec37688ed037e 0x40c1088003003e 0x15403482630212) (w 0x25b435c8024803f 0xba025c6b30d56 0x268c195804f03f6 0x259c2e3806d0936)) (q (w 0x1db4289855107de 0x6e065876f0036 0x259c092c5530a81 0x58c35c819d92da) (w 0x8ac1168af50036 0x11448641a182c6 0x1c5c3388481151e 0x2b8c54080190cd6))) (q (q (w 0x1cac45e85cd0e66 0x8440d089e70e3e 0xc0b1804b0212 0x19da0d0c101021a) (w 0x69635c85531666 0x6de05d848107c9 0xd740ddc0a1100d 0x23b40d981c30342)) (q (w 0x40c108834b0096 0x8b402a82630212 0x404086801f02c6 0x56c11e800300d2) (w 0x404086801f02c6 0x7e11e800300d2 0xfda025c2370ced 0x171c0e78945001e)))))) (q (q (q (w 0x230c3b6855107de 0x1c644b6869280ab 0x73c2884069846e 0x1543b6801b07de) (w 0x6e57a822b045a 0x6c1ae80fb0349 0x13a4288401b845a 0xc0ce801a80ab)) (q (w 0x6e35c82370b06 0x6c3b7896d0d89 0x31a00dc2370d72 0x1ccc38b84810b4a) (w 0x6ec2a988bd0b9a 0xd2c00d872d0d02 0x8b411b826104be 0xc0ad823d003e))) (q (q (w 0x6e00f8237047a 0xfdc0bd80d50451 0x1bbc421877b0e72 0xc00d857b02c6) (w 0x6e00f8237047a 0x2cca0b1c6b90ced 0x154c0b1819d940e 0x8f400f823704c2)) (q (w 0x68c402865482c7 0x25b435c801b046e 0x6e11e801f02c6 0x15020b1c9230d45) (w 0x8f403441a192ce 0x1a611e822d0136 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69824693149721),(5,8117522257818525073449),(9,619044377214668071320463827106),(10,128657491853475),(11,131952268165232),(12,563012081533165628),(13,42374213431082136009635801147667636249),(15,463027356760892989013896953881),(16,8117522257818525048890),(18,10872832007),(19,4464598510128509558820),(22,57181517660167),(23,936845490254913676),(27,65977744924713),(28,9224214298506116071558),(29,20937876462619541237190571321683460126),(30,990908478737612924),(35,9740205152083120300036),(36,1884359),(37,6346409624768457744445),(42,140202632241263),(47,14942214005766452543494),(50,1139539363417579677),(51,8117522257815907287073),(52,75564763510828156500566077),(53,463922444504809545),(54,95668115996806),(56,1026937271796375576),(59,53332622319625),(62,20771236167982662500072394989102039046),(67,1135035763589218428),(70,1130529965207117974),(71,292768614422274080),(72,3173191286739557343248),(75,954829648503144489),(76,8117522257818525048873),(80,117661972979867),(89,1252047977422446610),(90,4612154448320548937796),(92,117658348609682),(98,34155880975214673461059609),(99,609123927141977752792004239368),(100,562996687833366573),(102,128657491853459),(104,9224353924389289558162),(113,118477608307068424572575750),(114,53332488216599),(115,75566940379785332929044614),(125,14362566807),(130,40134926131225),(133,436871705521209361),(136,237708063293524588112805756934),(137,9445881518900375281886),(140,15033704604),(142,9372072021308731138235),(144,468400752277348360),(146,1148555354805780614),(147,3837377657284981891077),(148,131403183644839),(153,77078097762403756228960413),(156,8523808833),(158,3837377684775725506565),(160,653654102883317503302094159876),(162,56219662807065370993074234),(165,1324083581899038754),(166,1324114368627269666),(169,1108012514678267927),(170,126455515504802),(173,9372071993817449873452),(174,44532368613393),(175,16912760956),(177,963859390497783893),(178,4464620998986635198472),(181,9445872513900143747292),(183,563017030140862524),(184,486447590608248900),(185,2576175538527602074723399330398257),(187,4340698125673790103975380327317520),(192,129205167038618),(199,481942341511651369),(205,104913471112104544785861591981258531212402855460970951195029086224),(206,75566940379785332995129369),(207,122060287959187),(208,9224480026827586420862),(209,12549718056),(211,252561531298705554139634515972),(214,2069021206830676991341282241749014),(219,4989943216287414592494000694042647),(220,119686534126683053747281926),(221,1148535566952259739),(228,105015240040582),(229,15436439719),(232,9445881521099733590183),(233,436884902144081951),(234,141303285129407),(242,837701419279785993),(251,499956736397221924),(253,16107577516),(255,508942496047562769),(267,85232406603155645820911646),(268,481919248948813850),(269,2147688455),(270,91300464917759903246775568175559845587993152691765254),(272,83019436843093),(274,4169401045560368406553),(275,3006759),(284,75566940577960761782059142),(294,6571802793738510381642197017845764),(296,9335160504467339042971),(297,14831771733),(312,10872832067),(315,3136320309993406652420),(316,1393938149156030701489274671420268841783050244),(317,108312768168070),(318,13355991186),(319,116009349562502),(321,15053097153635639902267),(324,34636764012569),(327,1139541008322527332),(329,11953868503918762827780),(331,1053968221517553861),(332,14228750533),(333,15302557893),(336,179226167279687),(337,123616244075262640916799494),(338,179227241136199),(339,1753287),(340,1008928926708973726),(346,122610378350624),(354,131952268255344),(356,14942340130748496445506),(358,112710814679174),(361,139103926198485),(362,128657693253756),(363,120407396073606),(364,129203489095814),(365,121510733455484),(366,128657491853447),(371,4464440855001540362265),(374,53332622811168),(376,8117522257815907147809),(377,102815948365981),(385,14295515160),(390,9335178522164785946787),(391,8302034752697527656605),(392,9335178530952758149152),(393,135254897287378),(401,12396644407632368042000),(402,12396716465226405969936),(406,9445818464105129156753),(414,14942268070955837972498),(420,981902380739747986),(422,1080966725443125292),(434,6308945927),(441,1062946280693833885),(449,9445881518899032973502),(450,140754468626603),(452,1139548160047816861),(454,1108003718585172127),(467,3726571101399275610120),(473,140203236409531),(482,9445877019149641695276),(486,1135030266232471708),(488,140203907670182),(498,74355948137448456151310344),(499,14462814860124271362078),(500,12913288357382577635358),(501,116556755902488),(507,1013405584475791494),(510,1058467421017628829),(519,9261296970277639069883),(525,42041825396600583822874251653960433810),(528,97311141642272),(532,6174711875),(533,549493036313698323),(536,76473782453516197887279152),(541,14228357275),(543,132506520756420),(545,139104060407995),(550,4612194980717128228928),(558,140204578537530),(559,572019281995767867),(563,463926291855884326),(564,15053110669932885622814),(577,102815948316756),(585,3837233542096906035205),(590,153825742628452979832655374342797079396356),(594,131953945608236),(597,123315045777652445849600045),(603,1135009372222005309),(609,563003285440045115),(613,1085497816955330684),(614,139103993372868),(618,135255702519995),(627,18777536198221792675459945463086825478),(629,549494685379813411),(630,1080932637562380349),(631,47152018080079915230937104),(634,116560783319124),(636,8264681812715318411289),(638,13503521126143666995246),(639,13503584177088541573166),(640,13503584176538450182190),(647,1080995317913796782),(648,140203706269883),(652,8121098345),(653,508942496181887008),(656,1153061708111863998),(663,1416251145683230387555718943855657895103545350),(664,1153054011731607661),(665,1153054011731583152),(666,25994783020972103023345680),(672,1126035157645672582),(694,8892362084402716844189),(706,563017029738209340),(707,3984965149814021595204),(713,8153947324870419882025),(714,4169459613798752591917),(722,85764658634761),(729,1134975278569955350),(730,10872832079),(737,1153061708313116862),(738,140200551514246),(745,831929559311439590403866828816),(748,10872922196),(750,14499438098204019703812),(751,139105066270805),(752,14647012050793696116740),(753,1764762774112797123438590556241924),(754,14794766178158820032578),(755,14610172612439680614406),(756,15089733908562725355524),(757,15089787958356128956422),(760,3350793),(764,14351918195407746891782),(765,14462598659850004201478),(766,9298244506566374465597),(767,14794640053176776130566),(768,1085464828586475654),(769,149741523498488979248837703033949887004678),(771,3252503),(772,508963389520060457),(775,3219739),(776,508942496181723153),(777,51133398310982),(778,563012082606809147),(779,328785314934104086),(781,572024230268117079),(784,572024230267854907),(785,1085498367919128657),(787,3252519),(790,262469585527588075253608267780),(791,3219755),(793,38387305919409498479984711),(794,2271823009066154195719340926566406),(797,5111776344048101046555875737862169),(798,3219781),(799,3837138964855463813125),(800,3219805),(802,1139532213370773661),(803,572010484829167638),(804,1360489753118811065245118915074394081527382020),(808,6510207008),(813,3252549),(815,3252551),(817,1148557009375518910),(819,14610298737421724516418),(820,262472305979671137239970709570),(821,14499618272979467206722),(822,15053020595190753755202),(829,71335257415371104779002013),(834,8264681812715452727321),(838,139648849559678),(841,10872914066),(845,140200283259030),(848,128654404575399),(850,116559105376340),(854,10872832064),(858,495454789863006278),(860,1126004372997906579),(862,76171550863545237931008124),(864,10872832024),(865,138549337931900),(866,123156175143008),(867,7859015606219693621292),(868,32644723642140245988032553),(869,128657491853376),(870,1139541012483776675),(872,468429892288323589),(877,425883413369146834369548369936),(878,9408974522701309378684),(879,1053962173800874068),(894,65894279507321682803384404),(897,283744370790965256),(912,121510733242538),(915,128657491853468),(929,215510050996295),(932,1139541012684046376),(937,135254628778171),(945,549497985189953586),(947,2150158272886700134573121592303632),(948,76473192162263870943240276),(953,77380587521249745423573053),(960,1053966022695403578),(963,5192923331761314468430139832377428),(974,17114292394),(976,837736058728554554),(977,1144053408405110880),(987,2271867584580155762065474714730502),(988,237708971094752496350132379657),(989,1139532215987470420),(990,9408924976504311513222),(991,139104999022685),(995,38387564205356127529476141),(997,170159960631519699615196763131395841441798),(998,2150170652287092988386317017751568),(999,77077913344507014825640081),(1000,2576175533691123951939647688900653),(1001,9335160489621113241746),(1003,9482653343878499565664),(1007,3726571092053426774024),(1009,1876180),(1011,77380661420846271475875974),(1020,6862697755510334504992),(1021,131949516365865),(1023,30830486299435568262791184),(1025,128657491853384),(1026,436889300391763993),(1027,17114480827),(1028,1139548709266817108),(1029,508942496047636512),(1033,5192928280800687521529124514799736),(1035,1157565307067269232),(1037,1053965472738410592),(1053,65978281500721),(1063,14832795845),(1073,508942496182009901),(1074,1053962173935091798),(1075,486445391383535689),(1076,118209178165392),(1077,563017030878896187),(1078,68726725025851),(1080,2150158270771006118228631549427716),(1081,16980517093),(1082,837755296960454701),(1083,9408839397116543647830),(1085,486445391383207977),(1086,77380144799411771899379857),(1087,436884902144081945),(1088,1153054011597389873),(1089,16175112365),(1090,486445941138989091),(1091,193140408490553001469529890820),(1092,8855491117553848434800),(1093,837726161378795578),(1094,137455464013971),(1096,139104731414715),(1097,2150158270771006118235229424582662),(1098,140754468831467),(1100,508960090381090833),(1101,1153060609606852781),(1102,5839167556),(1103,1153060609606951085),(1105,68725986992188),(1106,68725651243067),(1107,572025878931275821),(1108,85770028064873),(1109,1153061709319864540),(1111,1153060609605869661),(1113,15369609357),(1114,6044306632224107511002792215199756),(1115,572010484829044798),(1116,138001259675772),(1117,20771013044145257318815120054573842438),(1118,9445881521098324631742),(1119,9408979025751650787518),(1120,35735805763592),(1121,9298167914030587977789),(1123,1148548761561784510),(1124,837764099160416317),(1125,4685981960860727042128),(1126,137451504132253),(1128,9482765981148183789652),(1130,468414498119122961),(1131,51682885672982),(1132,499958389490360388),(1133,544757697216754200202390781993),(1134,69827377856572),(1135,4169450606599229415441),(1136,212945635287622766310694371332),(1137,544994935452770340),(1138,990912329042010308),(1139,88515048620092),(1140,1108018015256764614),(1141,563017031214735420),(1142,311984466277949301900057903110),(1143,14832353435),(1144,3837341646082565283910),(1145,7010605014608906477714),(1146,4612172464368527048740),(1147,40134926082070),(1148,17594266624019),(1150,128655344099495),(1151,1062962223813861533),(1152,292768064599334953),(1154,15033712736),(1155,16980418765),(1156,40134926139417),(1158,831929862612931781365135179792),(1159,55531176370249),(1160,468429892288544804),(1161,53330676228118),(1162,140204713058524),(1163,4464621031976010948632),(1164,4169459609948582707241),(1165,66528037314567),(1167,508960090381426720),(1168,454910296507883556),(1169,6174728277),(1171,1062962223612510365),(1172,16980598910),(1173,292766964148150304),(1174,544996034964398150),(1175,508942496047669280),(1176,463926292795432998),(1178,9076766473646993752159),(1180,68725986992210),(1181,255045572327589054522597621764),(1182,4058752127208774099017),(1183,139104999932013),(1184,69827377741886),(1185,53332421566534),(1186,131403183644834),(1187,837765198806908986),(1188,69827377725500),(1189,4169450606599229481008),(1190,47834460635158),(1192,128657961754664),(1193,76472859981245206257082473),(1194,83019436843090),(1195,50583374045252),(1196,77380661380310575825158317),(1197,121510733267131),(1198,2576128491667288936085706539925510),(1199,130307900031163),(1201,51682885673030),(1202,129205368479917),(1203,12751790206),(1204,129204227457187),(1205,4169419077551936512045),(1206,1126004372998037667),(1207,463922444504834121),(1208,1139539363417530488),(1209,563017030879158357),(1210,9408965512754617630815),(1211,1058471818326024355),(1212,68727530332221),(1214,3726625148994528288776),(1215,3763523139640452431888),(1216,15973802147),(1217,495453140528439334),(1218,572019281996062758),(1219,50583239729157),(1220,128657491853432),(1221,866596112242139759850610229278),(1222,9445872500150610411605),(1223,4766589109642071602924424840478726),(1224,9445881518899301408958),(1225,508942496181854240),(1226,4169401045560502591513),(1227,1053962173263855674),(1228,220698924212813849),(1229,118780872923781789446062112),(1230,292766964349345809),(1231,292766963879583761),(1234,436884902143983641),(1235,66498963696978244198965388),(1236,7584161816),(1237,1139536614504374429),(1238,69826371108955),(1239,10872922232),(1240,22542136057861),(1241,1139541012483776576),(1242,1139541012483776624),(1243,18777536198219676280431294076728623120),(1244,6174711827),(1245,4766606445940962205027061494579206),(1246,9335119983066211024940),(1247,3800295016303744548899),(1249,74357719596867471739789348),(1251,53329065615377),(1252,2576128492272046993798200480104454),(1253,1053967671761666148),(1254,1153060609002799277),(1255,140754468700379),(1256,1153060609002799224),(1257,1153060609606901989),(1260,139103590449325),(1263,2576170576490284032236265043787782),(1264,307038147467709264539097890822),(1265,123314344747336099095494722),(1266,88859885123836129285840904),(1267,1008892082800304153),(1269,2271899778577775274351287710793772),(1270,837701419279843353),(1272,119688341966159519812812806),(1275,77380144799411771899748512),(1276,172882219830605574496700169146098136514566),(1277,1067479020399337592),(1279,990910679707459780),(1280,571992890763747369),(1281,6510305365),(1282,139103993372892),(1283,10133700633),(1284,508960089911697440),(1285,16107577503),(1286,508965588745101348),(1287,55531511914573),(1290,436884902009765913),(1291,4169401045560368373785),(1292,831929559901816484800003047440),(1293,128657491853352),(1294,55531042021440),(1296,7971266780119782930207345771823140),(1297,193141617416327572405648146436),(1298,1134975278569955337),(1300,973051399391569989443606691846),(1301,69826572148783),(1302,139105066909760),(1303,69825498406943),(1304,8187830322),(1306,1139548160047939757),(1308,69827175915551),(1309,16617074145268167293809603641629261828),(1311,4685981958661636603942),(1313,5704925261),(1315,508960090515644448),(1316,52231164649497),(1317,292768063391211537),(1318,127006345027734),(1319,5704917069),(1320,1157564200911765568),(1321,292766965087723561),(1322,562985691710332969),(1323,3578961117263801163801),(1324,62129386938416),(1326,292766965087592473),(1328,696387),(1329,141304291786849),(1330,141303351337057),(1331,1157565308946219104),(1333,436884899660742664),(1334,1157564200911765600),(1335,436900847009046560),(1336,35187123814425),(1338,121504424476732),(1339,572019281996062790),(1340,153826074712310752356334116195437035700228),(1341,10872922136),(1342,77380661420849018577477782),(1344,68727060914236),(1346,35736879570961),(1347,21103644591356310488466182758950109190),(1348,1148522371134759059),(1349,53330542059545),(1350,102265454305338),(1351,171519594474287088917853276868329018032134),(1352,1153060607592235052),(1353,2150175607069896720337866078683142),(1354,66498742336029562233143344),(1355,508942496182009897),(1356,436884902009708561),(1357,68725987041340),(1360,563003286044188704),(1361,4612122919273994133529),(1362,68726657876013),(1363,10804731912),(1364,9408965510005838848215),(1365,9335106465118356217914),(1366,508966138500227081),(1367,12483108922),(1368,102262165545018),(1369,1139548160853123229),(1371,486445941139349572),(1372,68726658211900),(1373,68726725247061),(1375,17114554583),(1377,1139543212782469240),(1379,3726571101399275610137),(1380,8117540287063797284998),(1381,572025878931316781),(1382,139100973129882),(1386,572024229798068271),(1387,572024229798092847),(1389,9224480042224239411346),(1391,3837359656632179630088),(1392,436899746289295377),(1393,68725584339004),(1394,636377654011996476981967290409),(1395,1144042962843959422),(1397,75566940559944163310133410),(1398,563005485268705340),(1399,563006585048506409),(1400,1153060609606951147),(1402,120409275457693),(1404,13540261456164526620678),(1405,69827176415279),(1407,9335038892430503157900),(1408,486445941139349577),(1410,8707786537483153784989),(1411,137455464063061),(1412,139104060408027),(1414,1157494381520748640),(1415,140754468946125),(1416,140204578537635),(1417,1080987062314213425),(1419,140754468831419),(1420,572010485164548127),(1421,3837251556495415623705),(1422,8855216371585548157068),(1423,31433842382079912317231127),(1424,9372085537604164616365),(1427,9076834016644677517462),(1429,14361993223),(1433,9224480026829264281750),(1435,85768819892295),(1436,9224480048819698360470),(1438,77380587633860626896257120),(1442,1765436345381347362),(1443,163421989308510949497330778116),(1444,14462814868921438257198),(1447,1139539363417522260),(1448,1134975282731212871),(1450,423386199232077855),(1459,4464612024227000295492),(1460,69825498669118),(1462,14462571634952765513732),(1464,1139548159443837101),(1465,1139548158436941981),(1466,1139539363417530392),(1469,633901773896586285775943327900),(1473,140754468700347),(1474,1139539363417530432),(1477,4058752127208773902383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2331633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a20d2c29b0601 0xc0ad801f0036 0x6e00f8237047a 0x1a617980a30d19) (w 0x6c2bd877b0e72 0x6e001801f046e 0x7e0f584b50a49 0x1c9435c896d0b69)) (q (w 0x1734406801f0db6 0x1641858305117a 0xb0415d805d00b6 0x258c3fe857b0586) (w 0xc40c83070612 0x20040868650803f 0x6e00d823d003e 0x7e1df804f134d))) (q (q (w 0x14141fb806d1312 0x26441f886e70a12 0x2c3442b85c10b7e 0x27ec220404f87f2) (w 0x224a02cc4771092 0x12cc2518a850b0a 0x163440886e50fb2 0x13c02ec75700b7)) (q (w 0x1e542b182330006 0x5bc41f415b8aa6 0x158c119815b02df 0x8fc11e87350f2a) (w 0x56e00d87950482 0x56e0ad800310bd 0x1f2c0dec99d1125 0x71600c8ae31502)))) (q (q (q (w 0x6f655288bb0379 0x17042df83f10f79 0x1adc0e241d98b9a 0x2ca0fac77f0f0a) (w 0x1ec2c480c11372 0x171c27485270a46 0x29f2059c35d07de 0xfc446b806d0156)) (q (w 0x8162a985c107a6 0xd2c206840b0041 0x13a40ae85268043 0x1e2c10280210b8e) (w 0x7cc0fa8aaf0166 0x193430381d90f26 0x23b4127806f0212 0x8f4001896702b6))) (q (q (w 0x6c3c286b70aa6 0x2ce07482888043 0x141c4b1888b0f21 0x17042df878b07a6) (w 0x1cf20aec5cd117a 0x19ac33883231636 0x2b8c54080190a4e 0x1e4c3bf87851562)) (q (w 0x5761fc855302ba 0x14140d884dd132d 0x16fc4c8804d03f2 0x148a0fac5cd03b2) (w 0x1c6c0fa8793028a 0x6d40ae8aaf096e 0x8402b81c3037e 0x259c00d85830166))))) (q (q (q (q (w 0x862a9823d0006 0xee1cf80030075 0x6d401d80f31541 0x30201dc10d142a) (w 0x83c47680ab00f6 0x107c2298143037e 0x141c2fe87910f1e 0x17042e385d709d2)) (q (w 0x102455183d301e6 0x4341cf803b155e 0x1adc3c280210f1a 0x6c2c1823d0006) (w 0x173444040218aa6 0xdc43e74057865e 0x15c137810100f7 0x163c2c68395093e))) (q (q (w 0xd2c2e681d9117a 0x8cc2a9800312ce 0x73c0d540578ac6 0x1dd43aa809907ee) (w 0xd2c3ea87331176 0x2ce57181d712ce 0x17b429a82b10281 0x9d4002800904e6)) (q (w 0x202c28e851f0bf2 0xc05981f3038a 0x1d1a002c49f06ba 0x86c002880d1016) (w 0x163c2c683950746 0x8cc2a983ef0b8e 0x262002c0570ac6 0x1dd43aa800986e6)))) (q (q (q (w 0x20343ea87331176 0x2ce57181d70696 0x128c0a0c7470ecd 0x127c05981f31016) (w 0x163c2c683950746 0x8cc0028b2b15c6 0x8cc13780570ac6 0xe5404c8754800b)) (q (w 0x5020aec34b0b1e 0x2a0400c83950132 0xd2c0ae8ae30b1e 0x40402b85630466) (w 0x1d3a002c0050212 0x1cb41a581d70012 0x2643a740578ede 0x6f402b826f0202))) (q (q (w 0x127c40087c90dae 0x16341ca839f0746 0x8cc1a58ae30b1e 0x90400281418ac6) (w 0x6c11e8021047e 0x243ad402182b6 0x163c1ca834b03ae 0x158c119858d093e)) (q (w 0x1d6a004c7990e72 0x2413781010132 0x8cc2c783950696 0x6f43bd87990ac6) (w 0x1bb4571858f0746 0x158c11987e11032 0x904004c0030f32 0x56c0108799047e)))))) (q (q (q (q (q (w 0x232010c01b0006 0xefc43e408d87de 0x21a439a815b87ee 0x170c2838509011a) (w 0x15e44c48857161a 0xfe400189670aee 0x156c02d415d87de 0x843ab823d02ba)) (q (w 0x1e54119823f0482 0x1bc2f5405b8036 0x71c3bb806d0956 0xfc42db85370c02) (w 0xca440886e50fb2 0x127c2bc85771312 0x106428483f682bb 0x5742c641f38b86))) (q (q (w 0x1e54119855b15c6 0x14dc26e877682bb 0x83a0fac1d703c6 0x7cc1e9815d0442) (w 0x2c341948735077e 0x15244c4883310ae 0xc4b385770af2 0x156c02e415d87f2)) (q (w 0x90402d815d0466 0x6c0108795047e 0x156c0b7405b847a 0x6c3ca82330042) (w 0x71c299405b80b6 0xca41b8841d07ee 0x1804582405d877e 0xefc0f9415d89ba)))) (q (q (q (w 0xc4046416f8652 0xfbc2e1816f0a0e 0x180429b420d8b9a 0x1174106871a8453) (w 0x264080892a846b 0x57439e84b70eba 0x235c055820f11fa 0x1e040b783d307e2)) (q (w 0x117411a878b0e36 0x15dc2a485830696 0x5762e6800312ce 0x7ce3938a7503e5) (w 0x106430181010c2d 0x163c27783950916 0x1cc4238858d15c6 0x83435587250e2e))) (q (q (w 0x13a41ae855b05be 0x170c283808d0156 0xcbc0f985cd07de 0x141c046886900de) (w 0x156c1f785c30a12 0xc4b385770af2 0xdc4209408d8b9a 0x16dc298858c83e7)) (q (w 0xc4b3855b02de 0xca40ae82330b9a 0xfc42db8228846b 0x127c38c81f30b9a) (w 0x1aac39281bd072a 0x2b8c2c7858d0e3e 0xd2c16f8329046a 0x173400189670ab6))))) (q (q (q (q (w 0x2360ae8233011a 0x1f424f84471395 0x16d4138899f0b1a 0x2c44066827b004a) (w 0x8fc120808d1436 0x156c00d815d0466 0x259c02d85770af2 0x96010823d0006)) (q (w 0x15dc2bc8b111111 0x9bc1788754811b 0xefc2c6849f0166 0x904399808d05be) (w 0x943c984ed0dc2 0x842ad801b0696 0x794063402580b6 0x97c557808d8e7a))) (q (q (w 0x1e143c6803b021a 0x842a4801b047a 0x9040a0403b804a 0x16c00d803b047e) (w 0x23fc3ae4025804a 0x24bc0eb871b093e 0x714074826f0b1a 0x1e1435b80250ab6)) (q (w 0x8422e801b0efe 0x6d4033826e8077 0x6c02d834b0076 0x97c130808c8077) (w 0x6c3d087810076 0x9402d85770a92 0x71201dc021047a 0x19e48d87470e82)))) (q (q (q (w 0x19c04c81011015 0x9041a5858f072a 0xec046c233047e 0x16c010855b0036) (w 0xe7c3fc403b804a 0xec00d878d021a 0x16c012808d004a 0x86010855b0036)) (q (w 0x8fc120800910bd 0xc00d80210f32 0x3bc07988d68013 0x1cd410689888037) (w 0x15dc2bc88571066 0x9626e88fe8043 0xee2b7857b0f2d 0x132402dc3ad10c9))) (q (q (w 0x20c4587859b122a 0xec40b88bd106a 0xfcc282881a811b 0x2ce2e085bf161e) (w 0x5062a888410b92 0x141400980650795 0xe74507415d87e6 0x256c2648864837b)) (q (w 0x172448a8b0f0b36 0x71601d88350f16 0x16fc2ce8b0f02b9 0x16ca0aec5c90b82) (w 0x23c47640ef81de 0x1ba40868a8501de 0xc0048759102a 0x8f41a5814102ba))))))) (q (q (q (q (q (q (w 0x23e2a980090076 0xfcc2828b0f132d 0x1e5c2e485c10b7e 0x8f40e2808f0076) (w 0x1dd2047c5530012 0x3be3aa8b731256 0x8e200bc183002d 0x2a24077801715ea)) (q (w 0x434399822b0aa6 0x1e4c0018967107a 0x23401d808f10b2 0x16a00bc23d0012) (w 0x166c2ce822b0932 0x16e41a85cb161e 0x7bc2408a25151d 0x23640a86e90eb2))) (q (q (w 0x16c45e85cb10ba 0x2401d823d0006 0x23e52387f480b7 0x4340a0c80b0eb1) (w 0x716004884102bb 0x1d5a0f2c80b0e9d 0x24bc0d141f3942e 0x23bc22142299016)) (q (w 0x12040e18523093e 0x20fc3a788cd11da 0x98c4f388010dae 0x8a40818109021a) (w 0x8f400181c5159a 0x16e02d80090076 0x20b4086880b0e99 0x16e02d8016838b)))) (q (q (q (w 0x1e34086880b0e79 0x16c3cb878b117e 0x5c004803b047a 0x16e004885c802f) (w 0x26e4486853511ed 0x1d6401e8481072a 0x42413185f90cde 0x1ba41a581410202)) (q (w 0x13a445e8817102a 0x154442083ef0b8e 0x8a611e8009106a 0x72c0d58abf0995) (w 0x281c2a8820f149a 0x8ee05181cb8d86 0x8f40eb81e30ef2 0x243ac8859106a))) (q (q (w 0x4641e6803c8497 0xd2c137824b049f 0x8a408683f90012 0x504108823f0482) (w 0x84402d8229021a 0x2400b8241047e 0xca440b853a8283 0x21642bc8577010e)) (q (w 0x93c33d815e8453 0x78c3bc84cb0452 0x15dc1a5826f03ae 0x243ac88590af2) (w 0x92e1df88408453 0x404086803d0e6e 0x21c1a58229049f 0x2410885790aee))))) (q (q (q (q (w 0x1d64127880a8453 0x15e42bb80870452 0x844004834b0282 0x2b0c2cd4141802e) (w 0x215c2e485c107e6 0x8a600185df0aa2 0x93e23b813b02c1 0x177c45f81f3107d)) (q (w 0x20f20f9c2290006 0x22fc2a88a670166 0x8a606682388167 0x24542df83830a0a) (w 0xb6211cc5c91566 0x167c44687750c8a 0x9bc0f18775136a 0x3bc3aa85510452))) (q (q (w 0x154411c8abf01df 0x2c3c1c183ca84e3 0x1cca13ac8bf0aa2 0xd2c13a82898b92) (w 0x46401e80030bbe 0x844004834b04e2 0xc4b385df117e 0x4340594271847a)) (q (w 0x8f400185df04e2 0xd1406a839284e3 0x8a4146c3f304eb 0x24bc39d8b7309a2) (w 0x177c1a5803d0b3e 0xa5640585510006 0xa541ca891f0e89 0x202c0f287171016)))) (q (q (q (w 0x259c2ef88bf0012 0xd4214ac23d0006 0x18fc2ee816d042e 0x15020b6c9b90c1e) (w 0x1dbc10bc0a30c8a 0x12041ca816d0537 0x2004071874f007a 0x98c4f387c90dae)) (q (w 0x259c14a8101021a 0x241a581f304e2 0x1544120823f0422 0x8f400185df117e) (w 0x101450183e881c7 0x504071801682db 0x177c11c872a802f 0x38e00189670aa6))) (q (q (w 0x7140f9c5cb1319 0x1cac07188310006 0x5e11e8141002e 0x141404383bf00f5) (w 0x205c08b85bf1322 0x1bac1ae834b03b2 0x57a03dc8590aa6 0x2a644d885e3023e)) (q (w 0x243ee88150eb2 0x214a071c1b5021a 0xf4c2e3850716a2 0x9bc07188d7129a) (w 0x8f403d8841021a 0x1cdc00488590aa6 0x17410741418012 0xf4c2db82210dd6)))))) (q (q (q (q (q (w 0xd741a5881702de 0x21c42c85530dd6 0x2f202ec5770af2 0x2104086826f01c6) (w 0x504004823d00ba 0x214a071c0090e6e 0x50627485071306 0x7bc4058481163d)) (q (w 0x2ac10787590286 0x7fe08481fe838b 0x9c6004823f13c1 0x243748003011a) (w 0x71446b815d03fe 0x16c2a980e30036 0x23600b8009047a 0x17242e083d311ad))) (q (q (w 0x15341c5834881c7 0x5560aa815d8022 0x172433185c103a2 0x7162a9820f10ae) (w 0xc2a985df01c5 0xd2c0e280ab10ae 0xc2ef835d047a 0x71616e822881c7)) (q (w 0x2c3c2cd84971311 0xc2ef85bf1322 0x20ec50a883f0aa6 0x2a0e8c0e3047a) (w 0x101407c88cd072a 0x1012114c3d30552 0x1f641ca89711376 0x172c27c42958dca)))) (q (q (q (w 0x38e071883b03a2 0x19415489450b85 0x2b34115895f0196 0x7462ce83b50b36) (w 0x7443c984c91555 0x16742cd83b5136a 0xace5b981c483a3 0xb12128c2511599)) (q (w 0x26c454c85e3023e 0x43440687d50eaa 0x154c4b38239107a 0x244c00181f30bbe) (w 0x20f4086826f036a 0x177c2a989670472 0xaee00181f3047a 0xed415fc4970389))) (q (q (w 0x16fc2ce8b0f0b36 0xb0e05d83e48583 0x1d3c0f28b13036d 0x243c51a8750836f) (w 0x227400e8887072a 0x266a0f2c0c31246 0x6d40f242cb9526 0x2854328880b0e76)) (q (w 0x8f40db810d044a 0x7fc00d80030bbe 0x244c138878c836f 0x7fc0db88d704a2) (w 0x8e400d8b2b0576 0x177c1ae834b03e6 0xc4b3855301c6 0xafc2cd40e3847a))))) (q (q (q (q (w 0x16741c181b7961e 0x55410741e58b7e 0x1ccc33185090442 0xa242e085bf07a6) (w 0x177c1ae823d0696 0x7920aac5530006 0xc2a985df0b96 0x279c405871683ff)) (q (w 0x8f4071815503fe 0x1fd200bc017011a 0x38e3ac808d9232 0x197c33582a10d69) (w 0x11419286730ce2 0xe5c3ac8471018e 0x1bc16f8405080e 0x1414429806d010e))) (q (q (w 0x1bac42c85070a12 0x22f442087dd102a 0x17041fa83f307a6 0x20d42a885bf09d2) (w 0x97c071823d0012 0x13a445e884104c2 0x2441a85510b7e 0x38e02d8017047a)) (q (w 0x55659983670a99 0x154437585c70a82 0x281c10741ff9512 0x8ac35e81ff0252) (w 0x180411d41298aa2 0x154437585c707ea 0x14b444681ca83ff 0x216409484b703fe)))) (q (q (q (w 0x120431d41298aa2 0x8f43ac81290397 0x1544130825f0012 0x2441a801701c6) (w 0xcc42a640e380b6 0x2407187368253 0x8340e5885881c7 0x15dc2bc80870aa2)) (q (w 0xcb404788588397 0x10141ca803d0236 0xd2c2e183d307ea 0x50c0a0408f9082) (w 0x17f405b884b041e 0x6c4429860108e2 0x154437584cb0a0e 0x12dc043873700a2))) (q (q (w 0x46c04688588237 0x97c0e5884109d2 0x1d642bb8579047a 0x984004857b0e6e) (w 0x11ec2fe884a811b 0x1a2c192898a8237 0xfc2fc85eb0cde 0x144c08d80c7008a)) (q (w 0x2104046808f0bae 0xb7c39b87590396 0x12dc043823f0482 0x15ec2bc85770076) (w 0x20d42a8805b01c6 0x98412f823d0006 0x2440a86e9002e 0x23657a8ada80b7)))))))) (q (q (q (q (q (q (q (w 0x258a047c1bb0459 0x171c28083d30896 0x1a7c48684e9091e 0xfc2fc85eb0cde) (w 0x1d6424080c7008a 0x854109823f0a8e 0x154c03d808f0f2e 0x97c11e80030696)) (q (w 0xd7440a86e904c2 0x2442e801b0666 0x38e004873707f2 0x212a0a0c38b0451) (w 0x141c2fe8853083e 0x5042e085c70bae 0x84c2a387590a9a 0x154c0478797042a))) (q (q (w 0xd74130823d0696 0xccc07188410e6e 0x38e02d80170012 0x123c280841f098d) (w 0x149c29486910d3e 0xfc3dc85f90bd6 0xfe402e8481018e 0x2054374823d0006)) (q (w 0xb7c120823f0a92 0x15e42bb80870076 0xe5407041bb8012 0xaa420280ff01f2) (w 0x46c31d40f987a6 0x1d6442e825f047a 0xb2a07fc2610012 0xfc29185fb0916)))) (q (q (q (w 0x12042e180c709d2 0x3e407f88590bae 0x1d642a381bb1082 0xb7c39b885d00a2) (w 0x8c4109823f0482 0x15dc01d84b7010e 0x15242ad857b0af2 0x16c1ae833301c6)) (q (w 0x8f437488150fba 0x5c130825f0012 0x22fc4c6872a8077 0x148a02dc5df0b96) (w 0x1022071c8ed0386 0x3e619088df0f7e 0x68207fc0ab1665 0x177c5448553033a))) (q (q (w 0x5c001803b04c2 0x1914546411b847a 0x127c0cc859f0eba 0x70c0df852302c2) (w 0x1cf407c8a8b11da 0x1e1435b87931562 0x259c11c811b0f1a 0x177c130825f0aa6)) (q (w 0x8f400b803b00b6 0x26ac424411b8006 0x1b3202cc05908ee 0x19142cf803d051a) (w 0xd2c4198777135e 0x6ee24287f08343 0x6fe1f48a431431 0x2f4501811f04ee))))) (q (q (q (q (w 0x17ac337868b058a 0x31c01f80450bf2 0x20343aa81bb1362 0x259c11c80b30dc2) (w 0x167a059c5df0aa6 0x231c0e284d1042e 0x17e4337890d09d2 0x31c5b9803f008a)) (q (w 0x259c2a9874f0ede 0x72e52c821b0bbe 0x71429184e9118d 0x278c2cf8487093e) (w 0x1cec0b68b73072a 0x17ac34585df0e82 0x1d920b6ca590436 0x154c28c80c7008a))) (q (q (w 0x88655f81c483ff 0x2984501866b090e 0x5b40ff8b730aa6 0x72c50480f90bf6) (w 0x2cc28c821b14b2 0x2ce00185530bbe 0x5740a7850f0b8d 0x5dc1078a4d090e)) (q (w 0x2f450185410156 0x1ff42a9834b0146 0x146407c88311412 0x684059882d1062) (w 0x8f42a989670472 0x90400185df0012 0x46c1088231047e 0xec02d826104be)))) (q (q (q (w 0x2ae001823d002e 0x2ac1a5843b1599 0x792059c03b047a 0xc2ef85530512) (w 0x2ac059871a8237 0xe5448f87228167 0x84401e872d0e66 0x464130834b0166)) (q (w 0x177c2a981e50b92 0x2ac001800900b6 0x16e11e80170076 0x149c20384e912e9) (w 0x245415a85c08157 0xed456140b38b92 0x53e2e489d10b36 0x2b3405085531121))) (q (q (w 0x5761ae834b0143 0x5b611e803b00b6 0x5de1ca88990529 0x26c448988850bc5) (w 0x127c42480f90343 0x28240bb859f146a 0xc2ef87d91022 0x1ddc3ab80590eae)) (q (w 0x5b43ca8231047e 0x98441f814f10ae 0x5c0f985df00b6 0xb0202cc0030076) (w 0x3e611e8a670aa6 0x140420f84271475 0x19bc34f890d091e 0xfc02285f90bd6)))))) (q (q (q (q (q (w 0x14643a789b1018e 0x84c11f85470aa6 0x3e40ae878d042a 0x98412f823d1002) (w 0xc0f983330bbe 0x3e61ae8b2b0036 0x7442e480a10f25 0xd742ef823d0696)) (q (w 0x2c9a0aec00303e6 0x142c2868011013e 0x68204fc1c50692 0x26ac2cf8847093e) (w 0xfc2e3809f076a 0x1d540dd80c70282 0x2cc2a6877516e6 0x177c004823d0696))) (q (q (w 0x194400181f306ba 0x28c42a9815d047e 0x57410a82310426 0x27e07c826104be) (w 0xd2c059c0a30691 0x146429140c786ba 0x167c2e3849f09d2 0x153406383b50716)) (q (w 0x177c02c809f04be 0xec02d8003047a 0x1c9a02cc553002e 0x2c3c1d6871b12be) (w 0x27e2e5859d0b36 0xd2c04f80a10f19 0x27e1ae80030bbe 0x1cb4063c5cb0ee5)))) (q (q (q (w 0x1c6a04fc09f0422 0x8f41ae834b0142 0x844129803c8143 0x27c1fc81190142) (w 0x2411e834b00b2 0x5e01d805b002e 0x1c9a01dc5c91399 0x257c573405989b2)) (q (w 0x2dec0678b0f0b36 0x177c2cd405b959a 0x5c001800910c2 0x2864c68738813f) (w 0x5c001800910c2 0x242410e8a3a81f3 0x419b820303c6 0x2443ad8283000e))) (q (q (w 0x30c03c85eb0a6a 0x2064376826f1226 0x43400b80030fc2 0x1dea000c241047e) (w 0x216c26d80799256 0x27c3ad81199016 0x210c0048861021a 0x27e001801701f2)) (q (w 0x27c0a0c2310789 0x8f407c805b0f32 0x2443085df0696 0x167a02dc003002e) (w 0x21842ef809f8f46 0x3e600b80030012 0x1e6203cc96500f1 0x1d6c08680790002))))) (q (q (q (q (w 0x2b9c0018017047a 0x177c559859f076a 0x1754001800910c2 0x16c00b80f907f2) (w 0x600b80030e72 0x1e611e80d91599 0x3e639c86ef042d 0x57605e89c70a69)) (q (w 0x1e6411880f90ef5 0x177c2ac873900f2 0x5c41b800910c2 0x177c000859f0006) (w 0xc00b800910c2 0x8444a980e28003 0x98c01e884314da 0x4040818109021a))) (q (q (w 0x8f41a5875b0232 0x165c24f88190dda 0x24430805b0002 0x38e00b800310be) (w 0x1dec42d80c50fed 0xe2427284d9109a 0x8f457a895f15ce 0xc00488610bbe)) (q (w 0x9d457340f9802e 0x2c8426884e5081a 0x1e6401e82310ef6 0x177c1a5875b01f2) (w 0x16c0008597106e 0xc004801710c2 0xc00b873901c6 0x216c112877a8003)))) (q (q (q (w 0xed457384c909a2 0x1674587859b1086 0x5c43085df131a 0x263a071c0030012) (w 0x6d41ea808105c2 0x255c202840915ce 0xe541e483b504de 0x1bb404f859f021a)) (q (w 0x21842ef87e11032 0xc39c801b0012 0x1b22040c001002e 0x21343bd885b03de) (w 0xe2427284d90eb6 0x257c57a816915ce 0x46207cc49f0456 0x3e43ad803d0202))) (q (q (w 0x1ce407180810b2e 0x21842ef823d0696 0x20600b80030012 0x1a82071c2530b3d) (w 0x3ec573820f09ca 0x2bd4116822b12be 0x1ce403c859e81f3 0x213443d877a80f3)) (q (w 0x2b9c42a838909ca 0x127c07c895f0aae 0x1d6c11e8af500f2 0x177c07140798e72) (w 0x6b42ab815281c7 0x21341fb841f10aa 0x165c27080991642 0x84c2a3877b01c6))))))) (q (q (q (q (q (q (w 0x1e6411f82150462 0x8f41a5875b00f2 0x2443085df0dde 0x6c130833306ba) (w 0x217c02d80010102 0x600b80030e72 0x260648ae31175 0x5e00c8ae30f95)) (q (w 0x14140e283bf13ed 0x443f40198b7a 0x16e43f88408037 0x1b7203cc00104d1) (w 0x154445e8991041a 0x99c52e80168103 0x2a5c3ab40c98002 0x8641988bd0042))) (q (q (w 0x2624071c5770031 0xfdc43e815b075e 0x2a5c42b40f98dce 0x96c2e280f90233) (w 0x1d5c37385530042 0x8641983ef0e6a 0xfe40108a971619 0x863ab80010006)) (q (w 0x23a0a9c0010d09 0x99a047c57b04aa 0x5bc19485b703ea 0x144c02785771312) (w 0x462027c9910dce 0x204c3bb41198002 0x99c52a81d703ea 0x3e419783ed0b76)))) (q (q (q (w 0x154c027825b0b8a 0x4642e687570dce 0x54c010835d011e 0x1d5c00080030696) (w 0x2cc2a640218e6a 0x23e2a98132809f 0x2ce2bb823510c9 0x141408b801f10c9)) (q (w 0x23c05985bf03b2 0x259c1a583ef07e2 0x2ce2a989910006 0x286c07cca750131) (w 0x14242ad857b07ee 0x170c0b785c10a0a 0xd2c4b389910166 0x1d32059c5530006))) (q (q (w 0x1e2c1fb856301f2 0x95412d83ef0daa 0x642bb89508233 0x17141fb887d075e) (w 0x4ce358825b0aa6 0xebc00c855b0b1d 0x17141fb887d072a 0x620a9c25b0aa6)) (q (w 0x21dc1b6854b11ce 0x34018800f006a 0x219201ac55302a6 0x21f41d780190aee) (w 0x1b542e283f702b6 0x2cc12d8119006a 0x662a980010696 0xd64188a970e99))))) (q (q (q (q (w 0x1d043a380c90ea9 0x22f42bd873d0d5e 0x3262ad8a748167 0x32408cc8e70131) (w 0x22f42bd80b30193 0x7a059c0010696 0x4c42a04153859e 0x126c2a68347040e)) (q (w 0x17141fb81530442 0x16f412a825b04ba 0x286a0b4c55307de 0x5a40a985790aee) (w 0x97435885c507ee 0x1e4a0b4c25504b6 0xfdc04c8395114a 0x1b8c0b6c25504b6))) (q (q (w 0xd40598169152e 0x66000834b0032 0x158c47587e30ea1 0x218c1a581a30e7a) (w 0x66a059c7550002 0x73c0f1806d00de 0xfe4466879d069a 0x40598a97101a)) (q (w 0xfbc2e3800312ce 0x294c002406f8aa6 0x2a5c037879314ba 0x322002c0010166) (w 0x1be000834b0af6 0x1bc371816d0009 0x173401a80b3152e 0x16000834b0032)))) (q (q (q (w 0x77403e88830e5d 0x5c38c87330e2e 0x99c08181090012 0x1c7c355872504d2) (w 0x1f9a002c001000a 0x23fc482804d1622 0x1f441c84d70362 0x40c0eb81dd0ede)) (q (w 0x9a4133899f14aa 0x1b5c40087c90002 0x15a00bc6d90e5a 0x6ac48280df02fa) (w 0x1f43eb84d70362 0x40c0eb81dd0ede 0x9a4133899f14aa 0x1d3c54b883d002e))) (q (q (w 0x1f2440086d70e5a 0x40018005105a 0x141450d40058036 0x8142df8061003e) (w 0x154c358808f1322 0x286a00bc34b06ba 0x23c00b8577046a 0x4041ae834b1322)) (q (w 0x5e2a9800104d2 0x4cc1f685b9009d 0x154c1ae834b002e 0x1d540f08066802f) (w 0x642e680168033 0x9a408182670e2e 0x1e1444940178002 0x10a4175855f0ac6)))))) (q (q (q (q (q (w 0xe544ab858f0b22 0xd74595834b0132 0x141c399401995c6 0x15ec2a985bf011e) (w 0x1734252401f84aa 0x8b407d8b39003e 0x77400c857b04aa 0xd2c00b8a9714aa)) (q (w 0x404133835d0aa6 0x413481090206 0x15ec12a80e6802f 0x7743b7801905e6) (w 0x1cb436c874f0012 0x42400b87c91002 0x9a413381010206 0x6c002835d1656))) (q (q (w 0x162a980010042 0x56c1d780e3010d 0x9542e283f70132 0x216440b808104b6) (w 0xfbc3758553152e 0x26000834b00b6 0x21a00bc05d00f5 0xcbc00cc3af12b2)) (q (w 0x9542e281530132 0x78c3bc801704ba 0x9a4133810103ae 0xd2c54b8859102e) (w 0x20d400087590dd6 0x217402d87590012 0x1600080050e6e 0x4b2004c1350bb9)))) (q (q (q (w 0x5e49d84530922 0xa1c58088af06a9 0x166200dc72308f2 0x177c00d828f160e) (w 0x154c00185cb131a 0x1c5a00dc0050a26 0x400d8733152e 0xc00285cb131a)) (q (w 0x142e5898d0e6a 0x8943a4401b8006 0x24fc580401f8e9e 0x177c48f8475072a) (w 0x20f2010c10d0006 0x299a01ac81b0992 0x434077404f90fe 0x71426480350dc6))) (q (q (w 0x16f4154859b161e 0x154c0f2825d036e 0x7a01ac59d076a 0x16742cd8035152e) (w 0x1400185df0002 0x2a5c43f874e803f 0x14000801f009e 0x279c03c40058036)) (q (w 0x762002c01b000a 0x1dea00dc5530b8a 0x15b4426401f80d2 0x75c0ee877b00fa) (w 0x99c4cf8a550206 0x2064376834b04d2 0x2a5c42d87390fc2 0x1400180010eb6))))) (q (q (q (q (w 0x21842e780a0806b 0x216c0018005006a 0xc000875b152e 0x21fc4214035800a) (w 0xc0028001006a 0xd61ca8aba800b 0x13e42e89790009 0x94202bc5c9113d)) (q (w 0x215a02dc55304aa 0x7cc0a7883f132a 0xc02785df0002 0x1dd2027c7350eae) (w 0x1764da89bd0992 0x34007804b0dd5 0x8ac0e785c680cf 0x12c0af406984ae))) (q (q (w 0x1b4195802e8097 0x32c06b81fb038a 0x8ac11685cd0306 0x1a41fb830f117a) (w 0x28c2a0825507de 0x232017c00500ce 0xd2c051802f04aa 0xcc34d402f8aa6)) (q (w 0xbcc05181250062 0x674025402f805e 0x43412a80050146 0xce2a980051186) (w 0x58c55083311269 0xc4086839f06a2 0x1504362827d0d86 0xc601982f30146)))) (q (q (q (w 0x1b14361839f02c5 0xbcc01885510146 0x262017c02f0066 0x9743c08947022e) (w 0x2aa445e81130a12 0xc62e6855307de 0xce002823313d9 0x1401782330e7a)) (q (w 0xc4491878a8097 0xe5455d81450f26 0xd2c02581010132 0x8cc017804f0e7a) (w 0x4340194031800a 0x8cc39e80310f1a 0x62018c005005e 0x7e4197800b02a6))) (q (q (w 0x205c00d8061022e 0x9da00cc6eb10b2 0x124c2d980bb0242 0x40c0f7835106aa) (w 0x13c24080011326 0x264c080800b072a 0x41a587590032 0xbc0188005096e)) (q (w 0x1a1c33781be8033 0x5742ff85f9066e 0x266a00dca031212 0x19cc33885e10432) (w 0x29241ce8407064a 0x24400d88f901ca 0x26c452589930006 0x2424000826d03ba))))))))) (q (q (q (q (q (q (q (q (w 0x93200dc10d017a 0x17e42f586570506 0x227405885e31486 0x242405e801b0666) (w 0x9b40ee89b11496 0x1d6400dc10d0002 0x1f7440a80191082 0xbc01887970dd2)) (q (w 0x16fc2838aea8033 0x25b42a985cd117a 0x23dc391402f84aa 0x264c24081ef0586) (w 0x95438b80010e66 0x1c64017804f0aa6 0x1a4a017c005046e 0x14442838b39013a))) (q (q (w 0x264c551873307a6 0x1c5c01789e70e5a 0x154c12a822d12da 0x1400082370e32) (w 0x1c6a017c0190e6e 0xbc39b80318466 0x1e4a00cc0050032 0x9b44c981d7004a)) (q (w 0x117439e80310002 0x8cc00c857b096e 0xefc3c64025800a 0x94080810d0132) (w 0x8cc018845d0e7a 0x642bd804f0696 0x108447f4025800a 0x21c4c9885909ba)))) (q (q (q (w 0xbe3ac85790aee 0x404086824b0015 0x21c39b8759005e 0x15e42bb84b7004a) (w 0x41a580190af6 0x299c59e4019800a 0x25940098442804b 0x1dd402e82f316e6)) (q (w 0x17243aa826d03c6 0x95457a855303ca 0x264c28d81a28027 0x95408d80138026) (w 0x400c80030bbe 0xce4c98716805f 0x177c0008013005e 0x148a009c0190006))) (q (q (w 0x241449f815500aa 0x9402d848101b2 0x43413289e70e9e 0xd2c0f285cb0026) (w 0x9541168553009e 0xc00c85df000a 0x1741188aaa8027 0x24542cd83b50992)) (q (w 0x1f34188402f8b92 0xc2ef848709a2 0x6c3aa404b8ca2 0x1e4c3ea880d0dc2) (w 0x4c2ef8025005e 0xc00c800503e6 0xa0c09182228037 0x3b405685dd1442))))) (q (q (q (q (w 0x11c44385ef0be2 0x8424f8ab7003a 0x26ac1da87510b3e 0x30c501804b038a) (w 0x177c5b98001017a 0x1abc3a087470006 0x28a45b640219412 0xd4c3a8801d050e)) (q (w 0x151410182011356 0x30c0258021038a 0x9b43088a0903c2 0x2dcc28c87410d5e) (w 0x146c3a7873d0e76 0x13c000801b1326 0x7cc2a980130bbe 0xa6a00dc0030032))) (q (q (w 0x1e3436c800b0462 0x6c080810d0e9e 0x160c002834b03e6 0x4c00180190bbe) (w 0xcc399401b8aa6 0x15c06389e70002 0x232400180190bbe 0x4e00280130036)) (q (w 0x217a00cc237003d 0x1200dc0030026 0x6600180130032 0xd141c583710835) (w 0x2b9c57a820b1122 0xd2c4268389140a 0x8643083c11172 0x78c06289b7049d)))) (q (q (q (w 0x4040518a4f0042 0x44c981090206 0x27c24f8529062a 0x29b424081e31172) (w 0x26343ad801b07f2 0xc009801910c2 0x644d288428033 0x4c3ad800103c6)) (q (w 0x4c001801f0006 0x6600980030e72 0xf0453688db0eb5 0x1ce4000834b07f2) (w 0x8cc43085df0282 0x4c00280190f32 0x293c025401b8006 0x10245b983b515ce))) (q (q (w 0x1dec5908395021a 0x6c42185df0462 0x1ce43ad81dd03da 0x643cc823310c2) (w 0x9b40018013000a 0xc00d8843021a 0x19a2000c0130002 0xa5c21f400385c6)) (q (w 0x2dcc3c3859a800b 0xc2c57c84fe8027 0xcfc2a8854c8033 0x7e07487028037) (w 0x1dc2010c0f50171 0x23d2012cab9154a 0xbe23d813b0976 0x93a019c56f0b3d)))))) (q (q (q (q (q (w 0x15f4068404783ce 0x16742b986cc8097 0x1b340d8404f8b42 0x15e0c1822a80ab) (w 0x16e2c883a10ccd 0x1bc202ec4bb0b15 0x145c0b94061814e 0x25042d6826711ba)) (q (w 0x90c11980678aba 0x1be32d867280d3 0x2e1203cc09b0459 0x1b2a03dc71d0992) (w 0x115a040c4e3099e 0xd6a043c4f30292 0x54066827b04fe 0x26cc3af408d85ba))) (q (q (w 0x39408f8276811f 0x261c05f89390d5a 0x28c1cf86f9008a 0x1e7c05387a50f66) (w 0xd7c05781a68123 0x1004001409d86c2 0x16342c885290ac2 0x1c32001c4b51502)) (q (w 0x41f5409f8002 0x2b605387308143 0x1eb4056809f1045 0x2b62c18ae4813f) (w 0x2be2b083990b15 0x14a2058c5c91155 0x1402059c32103e2 0x540c340b9844e)))) (q (q (q (w 0x3c00686928177 0x3435680010bb2 0x1a4a006c6a9001e 0x8c21a400f814e) (w 0x11cc293402391c6 0x1262248048817f 0x27a062c507013d 0x118404f40c788b2)) (q (w 0x35e2ab809e8193 0x27a06cc555013d 0x140c04f40e38a9e 0x39e285809e81cb) (w 0x27a074c151013d 0x260404f40ed9386 0x3d61d9809e81df 0x27a07dc521013d))) (q (q (w 0xf4404f411391d2 0x400786a4813f 0x101208dc6c1001f 0x2382090c3df1472) (w 0x3403640298052 0xe6006803880db 0x1712091c00d0c01 0x340e44125801a)) (q (w 0x4ce00682cc825b 0xb620a0c00d04fd 0x3416b4145801a 0x546006827a829f) (w 0x1532006c00d1591 0x3420a9c33f01b2 0x346008817d05e6 0x16fa0aac0010e11))))) (q (q (q (q (w 0x16320adc0e3018a 0x3a4098415d846e 0xa4c037832282bf 0x55440f406f85c2) (w 0x55639680a70f52 0x16a0b1c5a90809 0x11415b405b9572 0x172c0aa4169890a)) (q (w 0x5be2e7815482db 0x5520b9c3b902a9 0x45c0aa41778782 0x61e1dd8154822f) (w 0x5520cdc5cd02a9 0xefc0aa419d877a 0x68e1db81548343 0x5520d3c32902a9))) (q (q (w 0xfc40aa41ab87de 0x6d62088154835b 0x5520dbc32f02a9 0xeac0aa41bb86de) (w 0x7161d68154837f 0x5520e4c3af02a9 0x105c0aa4115822a 0x73e20c81548397)) (q (w 0xf3a0aac41502a9 0x5cc3dd41d187f2 0x78611b8a5683b3 0x12043c46d010d) (w 0xac5a34005859e 0x1e00380168057 0x5a200bc1730b39 0x3b20f2c307060a)))) (q (q (q (w 0x7943a340ed8276 0x79640887010fca 0x7ce37a80010ebd 0x37c37980990e21) (w 0xbcc1a581b101b6 0x7d600080a30d82 0x3e20fcc17900d9 0x8cc2b1826f0202)) (q (w 0x28c36082f30dee 0x1c4437981f503ae 0xca07cc0010696 0x3e438940338c8a) (w 0xd2c1f587150066 0xce00080a30d82 0x1b04179886d0ded 0xcc24f80010146))) (q (q (w 0x1c3c48b871081f3 0x191451a803b0e16 0x127c07c87130ade 0xfac36087150066) (w 0x7cc051834b0002 0x282c04581f88067 0x28b433d89270077 0x167c2b88573015a)) (q (w 0x1ab41798645009e 0x7f2045c73f0146 0x5fc0e381af009a 0xec07040f992d2) (w 0x71e00a88b3124e 0x71a0fac9770cf5 0x7d450580f901a6 0xb3c14c40d385e6))))))) (q (q (q (q (q (q (w 0x111c427844701a6 0x22c3d984ad0f56 0x127c05186ad0a26 0x45409181b0838f) (w 0xe1c048809901b6 0xbcc1a2854d0ae6 0x2620fcc0a30d5a 0x7ee0d780db01be)) (q (w 0x6820fec49f05e6 0x3840ffc3c90122 0x2dc10780fd01ee 0x2ec33d80510246) (w 0x7f4097817902fe 0x1ebc3d8855903f2 0x28c35682f3038e 0x26205bc49f0e7e))) (q (q (w 0x4b410740f7822a 0x167c2a480ad0042 0x7fc07b8091009e 0x5fc05d867b0246) (w 0x1ec4179812f02f2 0xbcc3d881fb0043 0x127c1a580b70e7e 0x52056c0a30d5a)) (q (w 0x7d406980f905ea 0x1ecc25687ab088e 0xd2c05687af0116 0x22e24f80a30d5a) (w 0xed40e489390f65 0x10bc1488648815b 0x158c25384b906a6 0x794199879b0d76)))) (q (q (q (w 0x2ec58487b28177 0xdd405684410f56 0x2dc3d383330116 0x1df408f834b093e) (w 0x22e05186ad05e6 0x36c0d8803b035d 0xe3c1c8854c8077 0x2de1c58312815b)) (q (w 0xccc3d58a1d06a5 0x1b40bc8b1c8177 0x34e06d8115022e 0x34c07bc0990f61) (w 0x1ecc26b89390392 0xccc05d89ab0882 0x28c35682f30696 0xbcc07b40bb8e7e))) (q (q (w 0x3de05186ad0392 0x1cfa07cc5830079 0x191407c40f781ee 0x158c4b940fd85e6) (w 0x3dc07e81c78f66 0x1ab4179877d0696 0x1df207bc08b0146 0x298a0e3c2f3038e)) (q (w 0x167c1c984db07e6 0xd140e3804f0ae6 0x6a2027c0d501ba 0x1b40bc80d30246) (w 0x13c069c115022e 0x2ec3d380f701b6 0x13e04580a30d5a 0x36c05180d30d59))))) (q (q (q (q (w 0x1ecc22687aa8177 0x1ebc01d89b30102 0x4bc1c680208077 0x15240d7812d0246) (w 0x24418686cd00aa 0x37406d80bb0076 0x1cfc05186ad0696 0xd404c4021809e)) (q (w 0x3f43d987b10696 0x1cfc04580210696 0xcc05186ad05e6 0x5408d402183e6) (w 0xee3658035819a 0x33400a81510889 0x5648385730ae2 0x199a027c1e50bcd))) (q (q (w 0x7942fc405583ca 0x17e0f2805e8103 0x17aa045c1e50bf5 0x79433640bb83ca) (w 0x34e0f2866a819b 0xb2206ec1e50bc9 0x7943b340f783ca 0x4be0f28a2081fb)) (q (w 0x27aa0a8c1e50cd1 0x794449417983ca 0x71e0f289f08353 0x12720fac1e50a5d) (w 0x79430141f983ca 0x7f60f285e283f7 0x288a0ffc1e50c59 0x7944fc420583ca)))) (q (q (q (w 0x8360f289e2840f 0xa8a088c1e50221 0x7944ef421383ca 0x85e0f28634842b) (w 0x2a1a0dcc1e50371 0x7943db421983ca 0x8760f287d08437 0x21c203ec1e500f9)) (q (w 0x79413c422183ca 0x1e0f280068447 0xa112c1e50ffd 0x79402d400383ca) (w 0x7961fe85d880b7 0xe11b800304dd 0xddc07581ed0351 0x89e4a0826704d2))) (q (q (w 0x4a61408129069d 0x8a6149865b00a9 0x164211ac0d70a99 0x71436f42398976) (w 0x7140ce803a8477 0x9360ec859c8497 0x5e6177848902f1 0x932127c86d0f11)) (q (w 0x264c412424d82da 0x4b406d81b109b6 0x19143a580f90202 0x1e2411988290bb2) (w 0x1b7a06dc483047a 0x3e657f80e10792 0xd144d2837102a9 0x1d2c44880b703c6)))))) (q (q (q (q (q (w 0x14c36f80890416 0x19422182ff0e0a 0x8bc0e6823d030a 0x1e2411b88290aea) (w 0x14e06d876b0462 0x14c044c1830bb1 0x8dc4148575045e 0x36c3b582310f12)) (q (w 0x14c042803880a7 0x1e2411b88290aea 0x14e06d876b0462 0x3ba042c089045d) (w 0x1d2c269882110f6 0x75424f825514c6 0x614032859d0886 0x8bc0318117010a))) (q (q (w 0x382031c8290ed6 0x20a403180f903ca 0x14c06d876b046e 0x2c3c264823a80c7) (w 0x2094468859b0b3a 0x18c01c8afe80cb 0x33c57a857f00a6 0x14e54486a48073)) (q (w 0x1ca2031c1230a6d 0x1e92009c5730026 0x13d4127408590d6 0x4c36f40898f4a) (w 0x22441484e509a2 0x166c40485a08027 0x212009c0130113 0x1e2400988290ac6)))) (q (q (q (w 0x6ac1b4401389ea 0x2de12081d2810b 0x1c1404c8045154d 0x158c2c783950fd2) (w 0x209c27a87890466 0x20a2077c7a50e96 0x4c24f80ef0112 0x22612188628027)) (q (w 0x2ab400e82af00dd 0x79c0b3843d0a52 0x1be23984b10276 0x3be09f828b0871) (w 0x1e943a58ac70e09 0x1fa441080130ed6 0x8dc45388208027 0xbe11b802e81f3))) (q (q (w 0x20a2091c7e30025 0x11bc49e412d90e6 0x272425781f482ab 0x2d220b3c3df07ae) (w 0x145400c418581a6 0xac407881c111b2 0x24c4228886711aa 0x107c143896f129a)) (q (w 0x60c02541b1853e 0x74e4398a62839b 0x10637880411181 0x1c720eac0a50d25) (w 0x1fc20140418082 0x1cc03a840683cb 0x1d60f2840480e7 0x1c2048c0910e39))))) (q (q (q (q (w 0x41a585df002a 0x5061a1814083cb 0x6ec19f85510109 0x4cc0e8808c810b) (w 0xf9a099c145029e 0xa9c064414581a6 0x53e0b6859c8193 0x148a0fac3b111c9)) (q (w 0x66c0ad415782ae 0x1dac05387188477 0x7040a541f383e6 0x8ea127c45108aa) (w 0x6ec4ff423b8af6 0x95600a859c84a3 0xcdc05ac0b50445 0x107c28042238a86))) (q (q (w 0x171a0b8c43502e2 0x5dc0a740e781ce 0x96e0008070829f 0x76149801d0185) (w 0x39a061c10f1131 0x11ac273425f87a6 0x4a609484cc84c7 0x14a202bc57d00ad)) (q (w 0x15c44e94265863e 0x5412a83890ed2 0x3a406b80c884ab 0x1a5c1ec80d28193) (w 0x7044e484ff0032 0x107c016846708a2 0x6640c9826e84e3 0x107c23c84350872)))) (q (q (q (w 0x6660e18b8a8327 0x1bca0e1c397069d 0x4ec0c98275821a 0x64e20f84790872) (w 0x9ac13bcae10431 0x19fc10984ff0752 0x34c06e80cd0d2e 0xd8c078806a84d7)) (q (w 0x18a419d805f04f3 0x704016824f0056 0x238a015c29f08a2 0x22da0c8c1950322) (w 0x84c27f83a902c6 0x37406686970cfe 0x7045a240cd81a6 0xea4570802a82c7))) (q (q (w 0x4dc14581630c82 0x70406684a911c6 0xa7c22889431262 0x64c1398287050a) (w 0x11e44b5841f005a 0xb44b580cd031e 0x64c142828704e6 0xa7c22881c11286)) (q (w 0xae23c8931083e 0x4dc066c627049d 0x12ec11b88e300b6 0xa7c4a1802b15de) (w 0x64c139841f08f2 0x2bc01281848057 0x10b425d8acb046e 0x2c640d440258312)))))))) (q (q (q (q (q (w 0x19fc0f484ff0752 0x34c06e826b0d2e 0x2be079826880b7 0x41c12782ab080e) (w 0xc7403b808282c7 0x1cc0f4810f00ef 0x1a0c0b183e90116 0x93a039c02d0c4a)) (q (w 0xfa420180838556 0x58e027868b0c4e 0x2b8401684f70176 0x41c0578404830b) (w 0x1cc32083a9030a 0x13dc01588e3026e 0xa1c142802500b6 0x107c016819304e6))) (q (q (w 0x16c254896b08f2 0x94143841f005a 0x11e40c98273050a 0x2ec234405b92d6) (w 0x1ce202826d01e6 0x1cc083821302c5 0xb432083a915c2 0x43c045407389ee)) (q (w 0x20c20340af820e 0xfa403b408381e6 0x2bc13680830116 0x65c03986250d06) (w 0x12a427b88e3026e 0x16c0c8841f005a 0x11e41398285004a 0x64c143802b12d6)))) (q (q (q (w 0x9b41d4827680e7 0x1a5c057867f09fe 0x64403980d301ba 0xa1c20f802d00b6) (w 0x64c1398285004a 0x101a012c96b08f2 0x2b8418e805b86ee 0x1a640e384fe80e7)) (q (w 0x151c095846680ef 0x101c1bd83790556 0x107c1ec8083080a 0x4ac127408388f2) (w 0xde4155854708ce 0x16a42d38405080e 0x1dc31380830032 0x1cc163841f005a))) (q (q (w 0x644134407388f2 0x64c4b5807304da 0x22d2012c02504ea 0x28042b385af04c2) (w 0x640d482050c5e 0x9c42038107015e 0x113c0a38043055e 0x63c0f181610fbe)) (q (w 0xb44b580250276 0xa14139841f08f2 0x26b2012c1930516 0xdec201404387ae) (w 0x4ac0a540738702 0xdfc1bc840280ef 0x41c10984688107 0x15941d484090806))))) (q (q (q (q (w 0x190403980d30abe 0x62c50a86f280e7 0x12a424a88e3031a 0x1dc2a3808301a6) (w 0x1cc15683a708a6 0xac01284510556 0x64c1398287050a 0x1de23c841f005a)) (q (w 0x254079ca6b0de5 0x1022041c083067a 0x24c079405b80b6 0x20c2a3812b0bba) (w 0xb403980770c52 0xa2c142828704e6 0xe9c15584530056 0x107c0128451055a))) (q (q (w 0x52a015c4790326 0x8dc47a8073826e 0x1cc47140778976 0xea433f80dd0952) (w 0x2bc204805b00ee 0xab41d3802b0c4a 0x9422884530556 0x9cc20f8479005a)) (q (w 0x960c98285050e 0x107c0cc827504d9 0xae23c802503b6 0xac09d814902c1) (w 0x9623c802503b6 0x24c422984f707d1 0x12a447181370296 0x189c05d868b0352)))) (q (q (q (w 0x107c23c802d009e 0x13e23c80ee8057 0x12f40ff82790435 0x114421a82b116ce) (w 0xa7c20f8479005a 0xb42588434805b 0x11440e08137004a 0x24c414f8479083e)) (q (w 0x10e414f847911aa 0x107c027841f08f2 0x13e24f8b16805b 0xd3a02dc1710a45) (w 0x11f414386d10446 0x2bec03a808a80e7 0x1de1ee8b5480eb 0x74417d82fd035d))) (q (q (w 0xd5c099817d0e42 0x5444d4083814a 0x1c1c000881c8127 0x2be44181f2812b) (w 0x212206ec0010e15 0x21cc3fa4037806e 0x2724319808681df 0xf6c1ef81fb084a)) (w 0x13c418d83210632 0x8788da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,309519165813050287987498549293),(2,1085496168426414285),(3,145658135095417907623300921830533836619780),(4,973051398690409051113929097220),(5,8117522257818525073449),(6,990910679573217442),(7,89070240276505),(9,140752790913108),(10,16980599013),(11,1153060609606721632),(12,311994743918519630106273644550),(13,140204511518933),(14,97926090784102505085403161),(15,34636696854536),(16,10536788012),(17,36573991008493446672171013),(18,36573806527538610280341549),(19,4464598510128509558820),(20,25994340245071138465660932),(21,11053754758182540290121294032055107170114671460368),(22,299612623073551259420485754925),(23,4612231009511999381545),(24,837755300987019325),(25,86317367566380),(26,128657491853377),(27,125352379490345),(28,626463856389288066746740645949),(29,15705260236),(30,990908478737612924),(32,10469580817),(33,69826371133531),(35,508962286250303526),(36,1630311),(37,8670951602178003009682),(39,140754468429933),(41,77076843275706607147917396),(42,1783483732595408962),(43,129205368479907),(44,9335137999115062558876),(45,7423673909982550660257055146115118),(46,563017030409355309),(47,1823983139865886726),(48,1744920),(49,77380144857966262831390878),(50,9335178517759625265236),(51,38388006918186353922916412),(52,4686036000755170156603),(53,463922444504809545),(54,11678236816),(55,36574175462419535453593641),(56,1026937271796375576),(57,309515538592874093778930311174),(58,970583378695953354829416611846),(59,436896998114189343),(60,137451705688211),(61,1139543212782493760),(62,2535551290036503357078804080230406),(64,1751925545827958790),(65,76170481055971754206527585),(66,1148536116775272544),(67,2576145825246059591096928267739142),(68,4685981937218273894445),(69,1765436344710070278),(70,8634067138275356352716),(71,1139541012482883628),(72,138544975183913),(73,140754468774061),(74,117661971955777),(75,954829648503144489),(76,8117522257818525048873),(78,16949563708186773108130061673681698820),(79,140203907137638),(80,116556756066369),(85,42374213577169033840686215346713395232),(86,16510574747),(87,16175112236),(88,1148557009375559900),(89,4169450606599229218833),(90,170158465473180467546736421825231422799876),(91,436884902009856031),(92,10884146518071693852718),(93,1841997538375368710),(95,4464621033075522535472),(97,508960090381361169),(98,140203907735654),(99,135255903748198),(100,130856246337638),(102,119989724983443919563194402),(104,1126019766160826531),(105,1769972933713297474),(107,2023526),(108,16577650790),(109,64080115875020556143697981),(110,125351037149249),(113,17114783846),(114,132507192090726),(115,77078245480484180512456806),(116,11208515686),(118,609138434252056355708401459241),(119,132506520092744),(122,140201826934886),(123,1824016129241743426),(124,68916593709546993598603309),(125,1153061708111528038),(126,262470492295730738828130066448),(127,9224480026829264281623),(130,40134926131225),(133,436871705521209361),(136,29015916919841163460083718),(137,1108018015256494182),(138,88521357631584),(139,88521223315552),(140,544757697216740663015028260905),(141,10872832065),(142,9372072021308731138235),(144,572024229395660831),(145,17181605972),(146,17114325136),(147,3837377657284981891077),(148,76473782570676866394062933),(150,1085493418505764948),(151,973055026870090689722576289828),(156,8523808833),(158,3837377684775725506565),(160,14295916706),(162,311992929976338370547667189790),(166,1324114368627269666),(167,1148557009978892384),(168,32040076413534074370097218),(169,137453383622758),(170,4464607518428148457545),(171,34156213174255427399245861),(173,9445881521099398168678),(174,563017030878896173),(175,11409842278),(178,4464620998986635198472),(179,1416251145350923398515126537286372436406829062),(180,4464472393944773500953),(181,9445872513900143747292),(182,141304359002208),(183,141304224686176),(184,906210194015879852349821845550),(185,139103053717600),(187,139103053258848),(188,277332120513260106701752254508),(192,129205167038618),(195,121510330343520),(199,481942341511651369),(200,4464575992128761897005),(205,141304358903904),(206,139103053652064),(207,122060287959187),(208,121509793472608),(209,121510330736736),(210,71335036063469213077577868),(211,132505178579040),(212,262470491963644309505084358662),(213,140202699579488),(214,140202699120736),(216,311992325771710000214114377734),(218,141301271240800),(219,132505178087520),(220,14610114065644726198278),(221,119311441764448),(222,55531847458893),(223,121510733455456),(225,436899197338927172),(226,139103053766752),(228,121510732996704),(229,9445732885817342558304),(230,8670951602177533247634),(231,9445732885816805687392),(233,1157564759191363681),(234,14295515292),(236,139103052759124),(240,4612122903328390979609),(242,139105065934913),(249,1409068),(250,1139531116745236676),(251,499956736397221924),(252,18777556473199826639674380112181116932),(254,215421515808933400127878594564),(259,21103786600415719469222205375257903110),(262,15053020599040051159106),(265,15089873537195483340806),(266,314473947251642101741538902022),(267,277313379838514095941922979846),(268,2576128490155725788161253572739078),(269,277327586008310771481005129734),(270,314474552452529779288702418989),(272,262470491963644302907209203716),(274,3763342978062366261264),(275,1416267478904312435149360364699186396444041222),(276,262470492258837264976979705860),(282,16778936422),(284,563005484933021741),(285,9408924949568222445664),(293,139103926198368),(294,1148557009978392660),(296,990910129817288800),(297,14831771733),(298,9445872502353324908628),(301,1026937271796539457),(303,77078245480484178364252255),(305,20106865615958247120998914458816593926),(306,4169450606597618663441),(329,11953868503918762827780),(336,179226167279687),(338,179227241136199),(339,1753287),(345,76473782570676315900715165),(361,139103926198485),(362,128657693253756),(365,121510733455484),(371,4464440855001540362265),(374,53332622811168),(377,102815948365981),(385,14295515160),(402,12396716465226405969936),(434,6308945927),(450,140754468626603),(501,116556755902488),(510,1058467421017628829),(519,9261296970277639069883),(533,549493036313698323),(536,76473782453516197887279152),(545,139104060407995),(559,572019281995767867),(577,102815948316756),(609,563003285440045115),(618,135255702519995),(629,549494685379813411),(631,47152018080079915230937104),(638,13503521126143666995246),(640,13503584176538450182190),(707,3984965149814021595204),(713,8153947324870419882025),(714,4169459613798752591917),(722,85764658634761),(737,1153061708313116862),(745,831929559311439590403866828816),(748,10872922196),(750,14499438098204019703812),(756,15089733908562725355524),(772,508963389520060457),(777,51133398310982),(778,563012082606809147),(781,572024230268117079),(784,572024230267854907),(785,1085498367919128657),(787,3252519),(798,3219781),(803,572010484829167638),(813,3252549),(815,3252551),(841,10872914066),(850,116559105376340),(854,10872832064),(864,10872832024),(867,7859015606219693621292),(872,468429892288323589),(879,1053962173800874068),(894,65894279507321682803384404),(915,128657491853468),(929,215510050996295),(937,135254628778171),(945,549497985189953586),(974,17114292394),(995,38387564205356127529476141),(1001,9335160489621113241746),(1009,1876180),(1021,131949516365865),(1025,128657491853384),(1026,436889300391763993),(1027,17114480827),(1029,508942496047636512),(1078,68726725025851),(1081,16980517093),(1082,837755296960454701),(1085,486445391383207977),(1087,436884902144081945),(1090,486445941138989091),(1096,139104731414715),(1098,140754468831467),(1105,68725986992188),(1108,85770028064873),(1109,1153061709319864540),(1125,4685981960860727042128),(1128,9482765981148183789652),(1132,499958389490360388),(1134,69827377856572),(1135,4169450606599229415441),(1137,544994935452770340),(1144,3837341646082565283910),(1145,7010605014608906477714),(1147,40134926082070),(1152,292768064599334953),(1160,468429892288544804),(1162,140204713058524),(1167,508960090381426720),(1168,454910296507883556),(1172,16980598910),(1174,544996034964398150),(1183,139104999932013),(1184,69827377741886),(1188,69827377725500),(1189,4169450606599229481008),(1194,83019436843090),(1195,50583374045252),(1198,2576128491667288936085706539925510),(1202,129205368479917),(1206,1126004372998037667),(1214,3726625148994528288776),(1215,3763523139640452431888),(1218,572019281996062758),(1225,508942496181854240),(1228,220698924212813849),(1231,292766963879583761),(1234,436884902143983641),(1236,7584161816),(1244,6174711827),(1247,3800295016303744548899),(1254,1153060609002799277),(1255,140754468700379),(1260,139103590449325),(1266,88859885123836129285840904),(1280,571992890763747369),(1281,6510305365),(1282,139103993372892),(1284,508960089911697440),(1286,508965588745101348),(1294,55531042021440),(1301,69826572148783),(1302,139105066909760),(1303,69825498406943),(1306,1139548160047939757),(1308,69827175915551),(1311,4685981958661636603942),(1317,292768063391211537),(1320,1157564200911765568),(1321,292766965087723561),(1322,562985691710332969),(1326,292766965087592473),(1329,141304291786849),(1330,141303351337057),(1335,436900847009046560),(1336,35187123814425),(1339,572019281996062790),(1340,153826074712310752356334116195437035700228),(1341,10872922136),(1346,35736879570961),(1348,1148522371134759059),(1352,1153060607592235052),(1353,2150175607069896720337866078683142),(1354,66498742336029562233143344),(1355,508942496182009897),(1356,436884902009708561),(1357,68725987041340),(1362,68726657876013),(1372,68726658211900),(1379,3726571101399275610137),(1381,572025878931316781),(1382,139100973129882),(1386,572024229798068271),(1387,572024229798092847),(1391,3837359656632179630088),(1398,563005485268705340),(1400,1153060609606951147),(1402,120409275457693),(1405,69827176415279),(1419,140754468831419),(1420,572010485164548127),(1435,85768819892295),(1447,1139539363417522260),(1460,69825498669118),(1464,1139548159443837101),(1466,1139539363417530392),(1473,140754468700347),(1474,1139539363417530432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2331633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x114406980770e85 0x14f429f8565042a 0x28fc2d885ab0292 0xc8418c8043010e) (w 0x1de23684f10636 0x7d2043c1730b3d 0x134401d84350502 0x5cc0438b71093e)) (q (w 0x34e51a81f2810f 0xfaa079c9cd03e5 0x5bc0b5410f80c2 0x2b5c12280668257) (w 0x136401d40678aba 0x240437941338992 0x1bc403087050066 0x17245788b7480c3))) (q (q (w 0xff45ba414b922a 0x10044d4852882c3 0x98c07a833106a2 0x9b40838161127e) (w 0x1bec0a5870f03d6 0x43c38a857b0d4e 0x1c14501803314f6 0x8dc45140f5814e)) (q (w 0x1c1401980f50e26 0x1bc403086f7014e 0x3d608786f880c3 0x1bc2083c16d0e2a) (w 0x3d44948715029e 0x1bc42b7814a829f 0x16520a5c10f0e2a 0x1c2a0b0c6090a02)))) (q (q (q (w 0x2dd424381610252 0x84c01e869f072a 0x1a9c118880b0202 0x1c3c4d4856f0b06) (w 0x8fc10886f30296 0x1c54053870500c2 0xcc0a786f1021e 0xce37880a70e0a)) (q (w 0xf654480570d81 0x2dd449f894b0dfd 0x8f401986f7007a 0x15bc0a786f100c2) (w 0x7bc4d4810f0e2a 0x1be4379814b0e1e 0x2ec33a40338e22 0x1260248084807b))) (q (q (w 0x48a02bcb370e55 0x5ec0f9406182da 0x24e04981f2821f 0x1c3c41280010f5d) (w 0x52e27081f28253 0x7ca0b0c4db03e5 0x138c0f9416389ba 0x14602881f282d7)) (q (w 0x7ca0b9c1af03e5 0x133c0f9417b82fa 0x61626881f282fb 0x7ca0bfc17f03e5) (w 0x25940f9404d809a 0x62e37e81f28313 0x7ca0c6c96d03e5 0x27640f9419385e6))))) (q (q (q (q (w 0x6060c081f2832b 0x7ca0cbc2b303e5 0x36c0f940d181a2 0x66624181f281b7) (w 0x7ca031c06303e5 0x21c0f940838106 0xbe40bd8172810f 0x34046858105ee)) (q (w 0x1c72046c54b06b6 0x8438e41af8466 0x37606e87aa8043 0x5020c2c185169d) (w 0x20820a0c54b01a2 0x43f440dd81ba 0x441441c18dfe 0xb4c07941c78e26))) (q (q (w 0x7460b0859b0ae2 0x3cc0edcb850e39 0x74400981e50ae2 0x4e0b0859b0126) (w 0x163c04181af0e35 0xb540d1805d0786 0x1a4a02ec39505a2 0x252c391408382f6)) (q (w 0x81c00f81a88127 0x7c40ac84a1095e 0x10c0a480bf1196 0x1194278898500ee) (w 0x131407b8694803f 0x244417589bf000e 0x8040a38135066a 0x107c09e84eb110a)))) (q (q (q (w 0x10e43d8716800f 0x1bc203bc0f10289 0xf5453740bf8002 0x2fe05f871c81e3) (w 0x18a079c56b0ec5 0x1c9c0d68163034e 0x56c07d85c30af2 0x9a07bc19b018a)) (q (w 0x1cd2013c13b0976 0x7ac00140fb9152 0x2940078302828b 0x2960f18266801f) (w 0x3dc54d8a990351 0x294c355823d0482 0x158c2c7886d05de 0x51e38f80690e72))) (q (q (w 0xbbc05b8a9b09dd 0x2de2b1858f10da 0x97409281b700c5 0x7b405b80f70336) (w 0x1cbc55c814704ce 0x127c52980af018a 0x1c7c034873910da 0x1a62d289e480c7)) (q (w 0x294c37881b90c4e 0x1cd424086ab1016 0x97c20240b783de 0x127c2cf8395169e) (w 0x1a7431e829300b6 0xc64190805f0116 0x1bc409380ab0636 0x1ce436380e30ade)))))) (q (q (q (q (q (w 0x90c11f824104c2 0x120405f87290d56 0x16e39a873703de 0x2ae36389a50de1) (w 0x2dc0d780bf0e52 0x31638e81ef0e36 0x2574088897f02d1 0x1454391804102ce)) (q (w 0x15a42d685af1472 0x120438f86ab018a 0x7bc39a826d0e36 0x31625084af0e3a) (w 0x2fc3948a2b0155 0x1c6c0d7871d03de 0x1ca404986c68157 0x7bc39a8481017e))) (q (q (w 0x1c7438d80b7035e 0x44431480688127 0x16bc51c83ff00be 0x14a403f80930ad2) (w 0x16c13680ab018a 0x7bc39a84810d56 0x1c6c38e80b7035e 0x6541ac80d280b7)) (q (w 0x1a605f8729002a 0x44411285a502c9 0x15a42d78a3907fe 0x14a4442809300fe) (w 0x8f413680ab018a 0x1cdc034872f00b6 0x1aac38d80b7035e 0x1c740f787350902)))) (q (q (q (w 0x3c0bd815e80b7 0x1ccc05f872900b6 0x22202dc7170e3a 0x2244494871b10ea) (w 0x1ca406c833f02a6 0x2dc38b4069817e 0x474064407f8462 0x2262ba80bf049a)) (q (w 0x2f4071823d01fd 0x2240868a6304da 0x1a40f584431706 0x1fc38d85750de2) (w 0x1a638e873300b6 0x1a45a782db0399 0x1c6c05f87290e6e 0x1c74399805b00fe))) (q (q (w 0x3ec00140698022 0x1a40f580bf0e3e 0x3c38e873300b6 0xe05f87290e3a) (w 0xddc34e84fd0b55 0x2524123821900be 0x18a02dc55d00ce 0x110a031c71b0062)) (q (w 0x754394406985aa 0x2014391407f817e 0x1cdc009816f0113 0x3a4098817b00c6) (w 0xc38e87170de2 0x3a404f406380fe 0x21d405282430e72 0xaf402d40938e36))))) (q (q (q (q (w 0x267c11d8739043a 0x2a9411e86f103c2 0x1c7c355823714aa 0x1a202dc513017e) (w 0x1f4c1c280e50a56 0x54c06b82350192 0x24c02d87370aea 0xc05f87290e3a)) (q (w 0x1c5c031807f0022 0x2c5c0c28b828007 0x2fc126405b817e 0x15642a64063802a) (w 0x13c42184069867e 0x11ac0f580630e72 0x540ec812b0e66 0x1c7400180bf0e6a))) (q (q (w 0x1cac035872280c7 0x6ec207806880d7 0x2504121871b00d6 0x8741ca837706f2) (w 0x1ca4001871f1292 0x18c39b8237017e 0xb8c47840698e3a 0xd8a03fc61302a2)) (q (w 0x158425f806b00ee 0x1fc2c785910a7e 0x1cac3918b3708de 0x1cd455280bf0e3e) (w 0x1fe235814480ef 0x1ca439c804900ed 0x8dc0018069017e 0x12638e80630e6e)))) (q (q (q (w 0x18e37880890e39 0x5e2024c7170092 0x15742d6894106ee 0x82c0c6406991ba) (w 0x21b438d857f0a9a 0xd0424f871d001e 0x1ca40b5817d0e4e 0x11040a58737017e)) (q (w 0x6ec02b40498092 0x1ce4531808714ee 0x1cbc001841f08ca 0x2fc39487350092) (w 0x16c2ba824d0e66 0x18c38b4057817e 0x5bc22f873280b7 0xc22185a10e36))) (q (q (w 0x1ca436381d90e3a 0x18e2c1805b017e 0x1ccc02b845f0e35 0x160c363806302c2) (w 0x1c7400180bf0e52 0x196c0dc405780b6 0x7f447b80bd0526 0x9443958717150a)) (q (w 0x2b5c2c5839505d2 0x16c38f86ab0aba 0x119421a82810046 0x3c08f86f1083e) (w 0x1cdc024872f0006 0x1ca438e873500ae 0x1e7439c4023817e 0x1c6c007817b0046))))))) (q (q (q (q (q (q (w 0x1c7402b873710da 0x502007c0bf0e52 0x83a011c8070682 0x21411e872b12aa) (w 0x5d414e8143043e 0x18c4496845309d6 0x641bb837906fa 0x2974529815100be)) (q (w 0xc42b1899f0b1e 0x154c38b80230e36 0x107c232871f0d56 0x16c05f87290006) (w 0x129c25687350e3a 0x124397800f0972 0x6639c80570e6e 0x8e12182271291))) (q (q (w 0xd040a0871b0062 0x12e4253871f0d56 0x2b5c024872f001e 0x1bc400c80030aba) (w 0x1c5c38e80570e6e 0x8a018c0bf0e52 0x129c38f86ab035e 0x124397800f0972)) (q (w 0x64001855d15ae 0x1c7402b87370de2 0x20c47940238e2e 0x6ec1b5819f0412) (w 0xf4c4ae872b0ab2 0x1c7c3558a4b0b5e 0x3c25c84a700b6 0x157456b80490e5e)))) (q (q (q (w 0x1cdc37880190006 0xc438b871d00ae 0x2fc39480230e36 0x3404680d080bf) (w 0x2fc394872700ba 0x6fc0c6800c80bb 0x2fc394805d0afe 0x5a4020821a801b)) (q (w 0x6ec3958723166e 0x8f41238189001a 0xc4011871b00be 0x168c2ae8ad70e2e) (w 0x12b425c86f10032 0x1cbc00186ab001e 0x16c05f87290092 0x1cd438e80570e6e))) (q (q (w 0x22ac2648058801b 0xc1bb806a801f 0x2c439b401986f2 0x124397849f0976) (w 0x17240074023801a 0x3c0ae8736801f 0xe54006871d0046 0x1fa007c37b06ea)) (q (w 0x1cd400680bf0e3e 0x62018c71d0006 0x15bc05f87290036 0x3c39980310e6e) (w 0x12c40118732801f 0x6600680490e5e 0x19f41d482371549 0xba414982290cb6))))) (q (q (q (q (w 0x9421b8435027e 0x119438e80bf0e3e 0x1243978003083e 0x33200dc00d0e6a) (w 0xe94395867d166e 0x4dc14082e904a2 0x1ca443d8437086a 0xc20f8465017e)) (q (w 0x3439a80490e5e 0x3c00c801b072a 0x64021400f872a 0x1243978003001a) (w 0x6e11b82388033 0x6c39b81d90031 0x124397871d017e 0x1c8a007c00f001a))) (q (q (w 0x1c7439a800f004a 0x34024872f0006 0x5bc5c1871a801f 0x7ac13487330486) (w 0x16c0ec80030322 0x3439a8acb0e6e 0x124397800f0e72 0x10a00cc0bf0e3a)) (q (w 0x21d400dc443093e 0x1cdc02d81d90006 0x124397800d1596 0x3c39c871d017e) (w 0x6638e801904de 0x16c0ec801b0005 0x1cdc121871b017e 0x3c39c800d1596)))) (q (q (q (w 0x6e38e80490e5e 0xf4c39581bb0395 0x6c20f85b102aa 0x2fc0ec87290e46) (w 0x11943e3873302de 0x1cd456587370006 0x1cbc0078739001a 0x64080871d0092)) (q (w 0x5a4015402380b6 0xa7c1f08109050a 0xc5439586f1005a 0x3ac0e581cf0376) (w 0x1ca4391871f07a6 0x1ccc0b780bf03b2 0x2b2c39b84650f8e 0x124397800d0e6a))) (q (q (w 0x16c00c81010e3a 0x3c39c802309f6 0x156c00b40198006 0x2fc39480190b5e) (w 0x1f1c399816f0036 0x1cdc02d800308ca 0x1ce400687351596 0x1c74024872f001e)) (q (w 0x3609a82208007 0x63c44280b90299 0x12c409d804703ee 0x13c2c98b82801f) (w 0x6e05380028033 0x1ed400080a71055 0x166a011c0030e2a 0x6740e28a2d011e)))))) (q (q (q (q (q (w 0x6c3a540259522 0xae39f86f30002 0x1cfa016c1390f61 0x95403840318122) (w 0x8c0bb83c714c6 0x1cfc000874a8083 0x11e0b788948087 0x11c125816f0b41)) (q (w 0x7144e740478266 0x2b2023c16f008e 0x71c3d940498ab2 0x15e0bb8187009f) (w 0x16609c80a1012d 0x1354002857f1005 0x16c500878280b7 0x12143fd80af046a))) (q (q (w 0xcfc09c847101ae 0x12143f7802300b2 0x1fac011813908f6 0x16e0118139090a) (w 0xd043a986210f05 0x44c27480051006 0x12143fd82a7018e 0x11c406b805b06ba)) (q (w 0x164011855d0272 0x121407740058046 0x1fc401180050272 0x8c09c8481090a) (w 0x4e4242847b0fde 0xed400140058046 0x14242879e80b3 0x16e00d87e2800b)))) (q (q (q (w 0xda01ec03d0649 0x1ec2002c00500b6 0x6ac0114037958e 0x1760cd802280b7) (w 0x1a202fc1990005 0x90c3e08071085a 0x168c2c185d10a26 0x1e242b482330b1e)) (q (w 0x85c13340638246 0x9a403381090206 0x8cc12187c10d9e 0x160c2e885130f12) (w 0x46403181230b46 0x15a4119858f072a 0x2342031c7890486 0x19e133887f03de))) (q (q (w 0xb7c2b885730075 0xee1ca83a90b3e 0x19e401d86230811 0x13a40eb81dd0102) (w 0x28bc5b48a4b134a 0x23440b0810d0b5a 0x15a409186cf0252 0x1e2411888290486)) (q (w 0x298c02b8a948077 0xc01d851303de 0x1e2412185a30246 0x1e24121812300ce) (w 0xee108874b1052 0x20a401d81070245 0x168c41481d300af 0x15c43f80710246))))) (q (q (q (q (w 0x21cc02040578486 0xec038801501a6 0x168c02b82310006 0x442ec40159052) (w 0x60c35240118006 0x92c0e281770096 0x10600880a88077 0xe457a823d152d)) (q (w 0x281426f86df0082 0x298c008803b0886 0x168c091812d0252 0x4641480150f12) (w 0xe617082e50879 0x20433789990ba6 0x167c1ca8b190812 0x4a44688161021a))) (q (q (w 0x7bc0f181dd03da 0x1c441085750d9e 0x48c2d180050022 0xee00a87891052) (w 0xf64028a850079 0x14ac2ac887b01d9 0x110c40e849f02c2 0x1024203839507b6)) (q (w 0x10609185a3000a 0x4ec40e80490315 0xb7c176803907b6 0x2b341158041007a) (w 0x144c11e8245048e 0x1b3c0868a63134a 0x4403888210aea 0x20a409185a3000a)))) (q (q (q (w 0x1601d80150f12 0x14032806f00bd 0x4e400888210aea 0x1d2c41480150f12) (w 0x4e402f8062800b 0x1f8c07c4011800a 0x1d2a002c011000a 0x2a6c57681a9133e)) (q (w 0x1b3c120823f1572 0x14011819b0f82 0x21fc11988210246 0x14011819b0466) (w 0x64c02940118246 0x8f406d887e802b 0xc0088789002a 0x48c00280230336))) (q (q (w 0x17c30a87888023 0x4641080110252 0x195c34f801d02e1 0x8fc18c80810176) (w 0x14a4291894b0482 0x237c08681ef134a 0x1e24367874b08e6 0x14011812302da)) (q (w 0xa8449680e6802b 0xed42a98661032e 0x8fc00180bb1526 0x1454136823d0482) (w 0x101420483d30a3e 0x167c1ca891f0186 0x1e242b787c10d9e 0x8c091816d021a)))))))) (q (q (q (q (q (q (w 0x1284257849f000a 0x1d2a00ac829002a 0x1a9200ec10d1326 0x15bc11e818d00f2) (w 0x5400e80050046 0x8c03088290252 0x48a00ac829000a 0x20a400a801d8b92)) (q (w 0x208400280230022 0x3a008c705104e 0x142ca813b11c6 0x4441084b108e6) (w 0x7401140158e96 0xbc4144005800a 0x54094874b000a 0x1f8c41380111042))) (q (q (w 0x460b68022800b 0x1200ac0050f49 0xcd40e1400584b6 0xe61b2809c803b) (w 0x8a01dc12100e9 0x154c011403d8af6 0x1262a880228083 0x8a025c5770045)) (q (w 0x141401140538b92 0x17e1f9802280af 0x8a030c2590045 0x16f4011406384ae) (w 0x19606580028047 0xa033c0cf0005 0x28c001405180a2 0x1ae1e3800280d3)))) (q (q (q (w 0xa037c0d50005 0x134001407181be 0x1d60e48002809b 0xa03bc1a10005) (w 0x45c001407982ee 0x20608a800280ff 0x1ab2001c0e10005 0x26c0c0408380d2)) (q (w 0x344033822e810b 0x24843cf406782f6 0xe0268002810f 0x11e3d780470f65) (w 0x136143813b1221 0x22638880010f61 0x8e02d80490045 0x12024c2870b0d))) (q (q (w 0x43c115405b8036 0x136242804c811b 0x4a032c0650459 0x6c06e401380a6) (w 0xf4031808c8123 0xf4030806480c7 0x19603c859c80c3 0x150c19b813d0169)) (q (w 0x18c030806c811b 0x24a4008806480c3 0x24e00d801480cb 0x19c04140898112) (w 0x27604c803d012f 0xe2010c0210125 0x27e23d88e3110a 0xe5423d80490dfd))))) (q (q (q (q (w 0xd2c0a7804f095a 0x26c08d40498002 0xf403380038006 0x1bdc030807f0092) (w 0x53c02784ad10da 0x702024c34b0002 0x8c04a8957050e 0x1dc01a804b00ae)) (q (w 0x1741a5839500ea 0x8e00080490e1e 0xf4033800300c1 0x7b403e40038132) (w 0x8cc134826f0482 0x1b40d980630dee 0xc080808100fe 0x1bec353804f0046))) (q (q (w 0x24c1a58001029e 0xe04880890042 0x1fca010c14f0e25 0xc3888091006e) (w 0x54013879e8047 0x24401180030036 0x9c03287b2804f 0x24a40088016804f)) (q (w 0x400a8ac70fea 0xc011802f0042 0x10a001c0270122 0xc01540118036) (w 0x5e039879e8007 0xf403380690d81 0x8e01880028043 0xbc26180210ded)))) (q (q (q (w 0xc0488711009e 0x6c3798023002a 0x9e00080928043 0x166a010c0210046) (w 0x1ebc528859d00f6 0x10401940239252 0x9c3d8402b8042 0x164047402f8056)) (q (w 0x21a019c59d0b36 0x76c4dc8487001a 0x363cd86bb072a 0xfec1ee89b914f1) (w 0x14a418d83210072 0x27a01ac3330a46 0x266450689211526 0x221401a81df03e2))) (q (q (w 0x3c4006859f093e 0x1e6c23d86d11412 0x272006c3330d76 0x54006810104a6) (w 0x6c43cf400d9252 0x1aec23d87a7001a 0xac0178003002a 0xe4a001c0910042)) (q (w 0x23c02f834500de 0x36494809d0b3e 0x20c038817f02e5 0xc00681db0b2e) (w 0x8401789290066 0xe01580270036 0xc01380130f5d 0x148a001c02b0042)))))) (q (q (q (q (q (w 0x79c30484b1001e 0x14c3f8400d88f6 0x54035859d05ce 0x34011800103c6) (w 0xac01780030276 0x601089290122 0x600080110055 0x3d40004003805a)) (q (w 0x1cfc026879e801b 0x402d80030122 0x4144bf400f8126 0x402d873e8023) (w 0x8600287b08027 0x8e00080050e7d 0x2612013c1f104c9 0x427888e302ae))) (q (q (w 0x692015c09108f6 0x1e42cf8a2d00a2 0x3c000801b000a 0x3040fe8010805b) (w 0x1e7c022802712fa 0xb424f88850056 0x2c0128101036a 0x11c3d98a2b00f2)) (q (w 0x3d4368879b001e 0x1df4048801308f6 0x2e000801b000a 0x4c07a810114e1) (w 0x46000801b000a 0x4404c8395002d 0x1435d879b0016 0x404880130036)))) (q (q (q (w 0x1ecc2ba80968017 0x2c000801b000a 0x2341a9400b801e 0x4c0058a1d08f6) (w 0x1435d879b0122 0x1ab2005c0010036 0x2c00a4011810a 0xc4001c0030036)) (q (w 0x160c000834b000a 0x41a580208017 0x26004812e8027 0x22c01f81f113c9) (w 0x6f407e40158c4a 0xcdc10180b301e6 0x4bc004813503f2 0x1b445158a2f002a))) (q (q (w 0x11cc006801f1406 0x400980910006 0x1df400c879e8013 0x1aec3d98a650012) (w 0x2c1a580050f36 0x404880030a26 0x41a580050e7e 0x5627b820c8013)) (q (w 0x110c033801103b5 0x11456f40118aea 0x2bec01c81fd050e 0xccc1ed864709d6) (w 0x1df42b4847b0da2 0x8c00680910022 0x4a40b0879b0006 0x2c3d980130012))))) (q (q (q (w 0x41a58005001e 0x15446c85ac802f 0x25fc18b865f0492 0x25f456f82b9054a) (w 0x1e7c1438045003a 0x28bc2b4847b002e 0x1e6c00680110efa 0x3c3d9812902c2)) (q (w 0x2c0048023000a 0x4c04880030696 0x5401d40178002 0x17742f483db0c36) (w 0x1c368841f0856 0x15a423d86bb002e 0x4a40b080110efa 0x24011800f0f66))) (q (q (w 0x4c04880030016 0x41a580050f36 0x22c1248ad4802b 0x177400a80290216) (w 0x5c20f80070856 0x443be8569145e 0x8c23d800d0da2 0x1aec3cd80910006)) (q (w 0x400287b302c2 0xd2c00481290016 0x1f8c049800f0026 0x36) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h14 h27 h28 h44 h58 h59 h64 h66 h82 h90 h91 h94 h100 h113 h116 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2331633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4118,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1253 57),Z2450,Z3388⟩,⟨(R u7 Z344 7),Z1712,Z2665,Z3749⟩,⟨Z758,Z1957,Z2832,(R Z3949 u76 76)⟩,⟨Z1058,(R u37 Z2290 37),Z3155,Z4052⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1472 u157 157),(R u57 Z2493 57),Z3491⟩,⟨(R u65 Z431 65),Z1787,Z2754,Z3854⟩,⟨(R u1 Z814 1),Z2031,(R (R Z2880 u64 64) u184 184),(R Z3967 u14 14)⟩,⟨(R Z1100 u150 150),Z2343,(R (R Z3210 u94 94) u122 122),(R Z4068 u96 96)⟩⟩,⟨⟨⟨Z159,Z4151,Z159,Z159⟩,Z1556,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3599⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z1879 37),Z2774,Z3912⟩,⟨(R Z889 u26 26),(R u121 Z2096 121),(R u57 Z2925 57),(R Z3985 u84 84)⟩,⟨(R u7 Z1148 7),Z2371,Z3260,Z4085⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4167,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1609,(R Z2646 u113 113),Z3651⟩,⟨(R Z702 u94 94),(R u37 Z1906 37),Z2797,Z3931⟩,⟨(R (R Z992 u28 28) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3111 57),Z4003⟩,⟨Z1191,Z2394,Z3321,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4122,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u92 (R u91 Z1373 91) 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u71 Z364 71),Z1727,(R u37 Z2703 37),Z3756⟩,⟨Z775,(R u37 (R u7 Z1973 7) 37),Z2841,(R Z3953 u76 76)⟩,⟨Z1076,(R u101 Z2311 101),Z3178,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4138,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1494 u89 89) u94 94),(R u57 Z2506 57),Z3505⟩,⟨(R (R u74 (R Z488 u66 66) 74) u76 76),(R Z1814 u100 100),Z2760,(R Z3896 u76 76)⟩,⟨(R u1 Z823 1),Z2051,(R (R Z2885 u64 64) u184 184),(R Z3971 u14 14)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z2354 u14 14),Z3231,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R Z4155 u124 124),(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,Z1568,Z2594,Z3604⟩,⟨(R (R Z621 u5 5) u14 14),(R u37 (R Z1888 u5 5) 37),Z2781,Z3918⟩,⟨Z924,Z2112,(R u121 Z2935 121),(R Z3989 u84 84)⟩,⟨(R u71 Z1163 71),Z2375,Z3292,Z4089⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2651,Z3666⟩,⟨(R u7 Z713 7),(R u37 Z1910 37),Z2806,Z3935⟩,⟨Z1023,Z2217,(R u57 Z3118 57),Z4007⟩,⟨Z1196,Z2408,Z3327,(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4126 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,Z2481,Z3445⟩,⟨(R u1 Z398 1),Z1732,(R u37 Z2716 37),Z3810⟩,⟨(R Z780 u14 14),(R u101 (R u71 Z1999 71) 101),Z2856,(R (R Z3957 u76 76) u124 124)⟩,⟨Z1087,(R u101 Z2322 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4060⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4143,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1502,Z2551,Z3524⟩,⟨Z500,(R (R Z1839 u44 44) u164 164),Z2766,(R Z3900 u84 84)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2064,(R Z2906 u116 116),(R Z3975 u14 14)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2361,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨⟨Z293,(R Z4159 u124 124),Z293,Z293⟩,(R u91 Z1590 91),(R (R Z2615 u59 59) u179 179),Z3611⟩,⟨(R Z647 u69 69),(R u101 Z1892 101),Z2788,Z3922⟩,⟨(R u91 Z958 91),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3037 121),(R Z3993 u84 84)⟩,⟨(R u71 Z1172 71),Z2381,(R (R Z3312 u96 96) u124 124),Z4093⟩⟩,⟨⟨(R u7 Z335 7),Z1659,Z2656,Z3690⟩,⟨(R u7 Z723 7),(R u37 Z1915 37),Z2811,(R (R Z3939 u14 14) u76 76)⟩,⟨Z1034,(R (R (R Z2273 u76 76) u100 100) u124 124),(R u121 Z3136 121),Z4011⟩,⟨Z1201,Z2418,Z3359,(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1468 u157 157),Z2485,Z3470⟩,⟨(R (R Z410 u10 10) u137 137),(R (R Z1760 u66 66) u100 100),(R u101 Z2736 101),Z3821⟩,⟨(R (R Z807 u76 76) u96 96),Z2025,Z2866,(R Z3961 u14 14)⟩,⟨Z1094,Z2332,(R Z3205 u122 122),Z4064⟩⟩,⟨⟨⟨Z154,Z4147,Z154,Z154⟩,(R (R Z1525 u14 14) u26 26),(R (R Z2565 u58 58) u178 178),Z3551⟩,⟨(R Z541 u76 76),(R (R Z1844 u44 44) u164 164),Z2770,Z3908⟩,⟨Z876,(R u57 Z2076 57),(R Z2910 u116 116),(R Z3979 u14 14)⟩,⟨(R u7 Z1141 7),Z2367,Z3253,(R Z4080 u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4163,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1595,(R (R Z2641 u113 113) u116 116),Z3633⟩,⟨(R u74 Z685 74),(R u101 Z1899 101),Z2793,Z3926⟩,⟨Z976,(R u74 Z2161 74),(R u121 (R u91 Z3041 91) 121),(R Z3997 u84 84)⟩,⟨Z1183,Z2386,Z3317,(R Z4097 u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 (R u1 Z1678 1) 37),Z2661,Z3742⟩,⟨(R u71 Z740 71),(R u101 Z1938 101),Z2821,(R (R Z3945 u76 76) u96 96)⟩,⟨Z1050,(R u37 Z2281 37),(R u121 Z3143 121),Z4015⟩,⟨Z1224,Z2435,Z3382,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4119,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 Z1254 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3390⟩,⟨(R Z360 u136 136),Z1723,Z2666,Z3752⟩,⟨Z764,Z1958,Z2833,(R Z3950 u76 76)⟩,⟨Z1067,(R u101 Z2304 101),Z3158,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1473 u157 157),(R u57 Z2497 57),Z3496⟩,⟨(R u90 (R u74 Z472 74) 90),Z1788,Z2755,Z3866⟩,⟨(R u1 Z817 1),Z2033,(R (R Z2881 u64 64) u184 184),(R (R Z3968 u14 14) u100 100)⟩,⟨(R Z1101 u150 150),Z2346,Z3211,(R Z4069 u96 96)⟩⟩,⟨⟨⟨Z160,Z4152,Z160,Z160⟩,Z1557,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3601⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u37 Z1880 37),Z2776,Z3913⟩,⟨Z917,(R u121 Z2100 121),(R u57 Z2926 57),(R Z3986 u84 84)⟩,⟨(R u7 Z1149 7),Z2372,Z3261,Z4086⟩⟩,⟨⟨(R u71 Z321 71),Z1614,Z2648,Z3661⟩,⟨Z705,(R u37 Z1907 37),Z2798,Z3932⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57),Z4004⟩,⟨Z1193,Z2401,Z3322,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u91 Z1374 91) 92),Z2464,Z3430⟩,⟨(R u71 Z368 71),Z1728,(R u37 Z2706 37),Z3757⟩,⟨Z776,(R u37 (R u7 Z1974 7) 37),Z2843,(R Z3954 u76 76)⟩,⟨Z1077,(R u101 Z2313 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4057⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4139,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1495 u89 89) u94 94),Z2511,Z3506⟩,⟨Z493,Z1819,Z2762,(R Z3897 u14 14)⟩,⟨(R u1 Z825 1),Z2052,Z2887,(R Z3972 u14 14)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2356,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4073 u96 96)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4156,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1569,Z2606,Z3608⟩,⟨Z628,(R u101 Z1889 101),Z2783,Z3919⟩,⟨(R Z938 u27 27),Z2117,(R u121 Z2940 121),(R Z3990 u84 84)⟩,⟨(R u71 Z1167 71),Z2377,Z3293,Z4090⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1630 u64 64) u160 160),Z2652,Z3668⟩,⟨(R u7 Z714 7),(R u37 Z1911 37),Z2807,Z3936⟩,⟨Z1025,Z2219,(R u57 Z3123 57),Z4008⟩,⟨Z1197,Z2409,Z3328,(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4127 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1448,Z2482,Z3446⟩,⟨(R u1 Z401 1),Z1734,(R u37 Z2719 37),Z3811⟩,⟨(R Z782 u14 14),(R u101 (R u71 Z2000 71) 101),Z2859,(R Z3958 u76 76)⟩,⟨Z1089,Z2325,Z3186,Z4061⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4144 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1504,Z2560,Z3525⟩,⟨(R Z519 u27 27),(R (R Z1840 u44 44) u164 164),Z2767,Z3901⟩,⟨Z865,(R u57 Z2067 57),(R Z2907 u116 116),(R Z3976 u14 14)⟩,⟨Z1129,Z2362,Z3241,(R Z4077 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4160,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u91 Z1591 91),(R (R Z2616 u59 59) u179 179),Z3612⟩,⟨(R Z651 u69 69),(R u101 Z1895 101),Z2790,Z3923⟩,⟨(R u91 Z961 91),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 (R u91 Z3038 91) 121),(R Z3994 u84 84)⟩,⟨(R u71 Z1174 71),Z2382,(R (R Z3313 u96 96) u124 124),Z4094⟩⟩,⟨⟨(R u7 Z336 7),(R u37 (R u1 Z1666 1) 37),Z2658,Z3691⟩,⟨(R u7 Z725 7),(R u101 Z1934 101),Z2813,(R (R Z3940 u76 76) u84 84)⟩,⟨Z1041,(R (R (R Z2275 u76 76) u100 100) u124 124),(R u121 Z3137 121),Z4012⟩,⟨Z1202,Z2420,Z3372,(R (R Z4111 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1469 u157 157),Z2486,Z3475⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R Z1762 u66 66) u100 100),(R u101 Z2742 101),Z3823⟩,⟨(R (R Z809 u76 76) u96 96),Z2028,Z2869,(R Z3964 u14 14)⟩,⟨(R Z1097 u150 150),Z2335,(R (R Z3206 u94 94) u122 122),(R Z4065 u96 96)⟩⟩,⟨⟨⟨Z155,Z4148,Z155,Z155⟩,(R (R Z1526 u14 14) u26 26),(R (R Z2566 u58 58) u178 178),Z3555⟩,⟨Z551,(R u37 Z1873 37),Z2771,(R Z3909 u96 96)⟩,⟨Z877,(R u57 Z2080 57),(R Z2911 u116 116),(R Z3980 u84 84)⟩,⟨(R u7 Z1143 7),Z2368,Z3257,Z4082⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4164,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1597 91),(R (R Z2642 u113 113) u116 116),Z3635⟩,⟨(R u74 Z689 74),(R u101 Z1901 101),Z2794,Z3927⟩,⟨Z982,(R Z2164 u122 122),Z3105,(R Z3998 u84 84)⟩,⟨Z1184,Z2388,Z3318,(R Z4098 u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R u65 Z1692 65) 101),Z2662,Z3743⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),Z2824,(R Z3946 u76 76)⟩,⟨Z1051,(R u37 Z2284 37),(R u121 Z3144 121),Z4016⟩,⟨(R (R Z1230 u84 84) u96 96),Z2437,Z3384,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4120,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1256 u26 26) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u71 Z362 71),Z1724,Z2667,Z3753⟩,⟨Z765,(R u37 (R u7 Z1962 7) 37),Z2834,(R Z3951 u76 76)⟩,⟨(R Z1072 u69 69),(R u101 Z2307 101),Z3166,Z4054⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,Z1487,(R u57 Z2499 57),Z3500⟩,⟨(R u90 (R u74 Z476 74) 90),Z1791,Z2757,Z3868⟩,⟨(R u1 Z819 1),Z2034,(R (R Z2883 u64 64) u184 184),(R Z3969 u14 14)⟩,⟨(R Z1102 u150 150),(R Z2351 u14 14),Z3225,(R Z4070 u96 96)⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,Z1562,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3602⟩,⟨Z599,(R u37 Z1883 37),Z2777,Z3914⟩,⟨Z918,(R u121 Z2102 121),(R u57 Z2928 57),(R (R Z3987 u84 84) u100 100)⟩,⟨(R u71 Z1158 71),Z2373,Z3262,Z4087⟩⟩,⟨⟨(R u71 Z322 71),Z1620,Z2649,Z3663⟩,⟨(R u7 Z707 7),(R u37 Z1908 37),Z2799,(R Z3933 u124 124)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3116 57),(R Z4005 u100 100)⟩,⟨Z1194,Z2404,Z3324,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u91 Z1375 91) 92),Z2471,Z3441⟩,⟨Z386,Z1729,(R u37 Z2710 37),Z3767⟩,⟨Z777,(R u101 (R u71 Z1988 71) 101),Z2847,(R Z3955 u76 76)⟩,⟨Z1081,(R u101 Z2316 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4140,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1496 u89 89) u94 94),Z2541,Z3517⟩,⟨Z494,Z1822,Z2764,(R Z3898 u14 14)⟩,⟨(R Z833 u145 145),Z2053,Z2894,(R Z3973 u14 14)⟩,⟨(R Z1126 u94 94),Z2358,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4074 u96 96)⟩⟩,⟨⟨⟨Z287,Z4157,Z287,Z287⟩,(R Z1578 u27 27),Z2607,Z3609⟩,⟨Z631,(R u101 Z1890 101),Z2784,Z3920⟩,⟨(R Z943 u27 27),Z2122,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),(R Z3991 u84 84)⟩,⟨(R u71 Z1169 71),Z2378,Z3298,Z4091⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2654,Z3670⟩,⟨(R u7 Z716 7),(R u37 Z1912 37),Z2808,Z3937⟩,⟨Z1028,Z2222,(R u57 Z3124 57),Z4009⟩,⟨Z1199,Z2411,Z3351,(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1451,Z2483,Z3449⟩,⟨(R u1 Z402 1),Z1735,(R Z2722 u181 181),Z3816⟩,⟨Z788,Z2011,Z2862,(R Z3959 u76 76)⟩,⟨Z1091,Z2329,Z3187,(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4145,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1509,(R (R Z2562 u58 58) u178 178),Z3545⟩,⟨(R u91 Z535 91),(R (R Z1842 u44 44) u164 164),Z2768,Z3902⟩,⟨Z868,(R u57 Z2070 57),(R Z2908 u116 116),(R (R Z3977 u14 14) u124 124)⟩,⟨(R u7 Z1137 7),Z2365,Z3246,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4161,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u91 Z1592 91),(R (R Z2618 u59 59) u179 179),Z3613⟩,⟨(R u74 Z679 74),(R u101 Z1896 101),Z2791,Z3924⟩,⟨(R Z966 u84 84),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3039 121),(R Z3995 u84 84)⟩,⟨(R u71 Z1175 71),Z2383,(R (R Z3315 u96 96) u124 124),Z4095⟩⟩,⟨⟨(R u7 Z338 7),(R u37 (R u1 Z1672 1) 37),Z2659,Z3696⟩,⟨(R u71 Z736 71),(R u101 Z1936 101),Z2815,(R Z3941 u76 76)⟩,⟨(R Z1046 u5 5),Z2276,(R u121 Z3138 121),Z4013⟩,⟨Z1205,Z2427,Z3373,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1470 u157 157),Z2487,Z3488⟩,⟨(R u65 Z424 65),Z1765,(R Z2748 u113 113),Z3824⟩,⟨(R (R Z810 u76 76) u96 96),Z2029,Z2872,(R (R Z3965 u14 14) u96 96)⟩,⟨(R Z1098 u150 150),Z2340,(R (R Z3207 u94 94) u122 122),(R Z4066 u96 96)⟩⟩,⟨⟨⟨Z156,Z4149,Z156,Z156⟩,Z1553,(R (R Z2567 u58 58) u178 178),Z3560⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u37 Z1875 37),Z2772,(R Z3910 u96 96)⟩,⟨Z880,Z2086,(R u57 Z2923 57),(R Z3983 u84 84)⟩,⟨(R u7 Z1145 7),Z2369,Z3258,Z4083⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4165 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1598 91),(R (R Z2643 u113 113) u116 116),Z3644⟩,⟨(R u74 Z691 74),(R u101 (R Z1904 u69 69) 101),Z2795,Z3928⟩,⟨Z989,Z2170,(R u57 Z3106 57),Z4001⟩,⟨Z1187,Z2389,Z3319,Z4099⟩⟩,⟨⟨(R u7 Z342 7),(R u101 (R u65 Z1698 65) 101),Z2663,Z3745⟩,⟨(R u71 Z745 71),(R u101 Z1940 101),Z2829,(R Z3947 u76 76)⟩,⟨Z1054,(R u37 Z2285 37),(R u121 Z3149 121),(R Z4050 u96 96)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2439,Z3385,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4121,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u91 Z1372 91) 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u71 Z363 71),Z1726,Z2700,Z3754⟩,⟨Z768,(R u37 (R u7 Z1971 7) 37),Z2837,(R Z3952 u76 76)⟩,⟨(R Z1075 u69 69),(R u101 Z2310 101),Z3168,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4137 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1493,(R u57 Z2503 57),Z3501⟩,⟨(R u90 (R u74 Z485 74) 90),(R Z1813 u100 100),Z2758,(R Z3895 u76 76)⟩,⟨(R u1 Z821 1),Z2035,(R (R Z2884 u64 64) u184 184),(R Z3970 u14 14)⟩,⟨Z1112,(R Z2353 u14 14),Z3226,(R Z4071 u96 96)⟩⟩,⟨⟨⟨Z164,Z4154,Z164,Z164⟩,Z1563,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3603⟩,⟨Z618,(R u37 Z1885 37),Z2778,(R Z3916 u100 100)⟩,⟨Z921,(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z3988 u84 84)⟩,⟨(R u71 Z1161 71),Z2374,Z3263,Z4088⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2650,Z3665⟩,⟨(R u7 Z710 7),(R u37 Z1909 37),Z2800,(R Z3934 u124 124)⟩,⟨(R (R Z996 u28 28) u148 148),Z2209,(R u57 Z3117 57),Z4006⟩,⟨Z1195,Z2406,Z3325,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 (R Z1393 u89 89) 91),Z2473,Z3443⟩,⟨Z387,Z1730,(R u37 Z2712 37),Z3769⟩,⟨Z778,(R u101 (R u71 Z1997 71) 101),Z2855,(R Z3956 u76 76)⟩,⟨Z1083,(R u101 Z2320 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1498 u89 89) u94 94),Z2547,Z3519⟩,⟨Z497,Z1831,Z2765,(R Z3899 u84 84)⟩,⟨(R u65 Z849 65),Z2057,Z2905,(R Z3974 u14 14)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2359,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4075 u96 96)⟩⟩,⟨⟨⟨Z288,Z4158,Z288,Z288⟩,(R Z1579 u27 27),Z2613,Z3610⟩,⟨Z635,(R u101 Z1891 101),Z2786,Z3921⟩,⟨(R u91 Z954 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121),(R Z3992 u84 84)⟩,⟨(R u71 Z1171 71),Z2379,Z3304,Z4092⟩⟩,⟨⟨Z334,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2655,Z3689⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),Z2810,Z3938⟩,⟨Z1032,Z2250,(R u121 Z3132 121),Z4010⟩,⟨Z1200,Z2414,Z3352,(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4129,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1452,Z2484,Z3469⟩,⟨(R u1 Z405 1),Z1755,(R u101 Z2729 101),Z3820⟩,⟨Z799,Z2022,Z2863,(R (R Z3960 u14 14) u84 84)⟩,⟨Z1093,Z2330,Z3198,Z4063⟩⟩,⟨⟨⟨Z153,Z4146,Z153,Z153⟩,Z1515,(R (R Z2563 u58 58) u178 178),Z3550⟩,⟨(R u91 Z538 91),(R (R Z1843 u44 44) u164 164),Z2769,Z3907⟩,⟨Z871,(R u57 Z2074 57),Z2909,(R Z3978 u14 14)⟩,⟨(R u7 Z1139 7),Z2366,Z3251,(R Z4079 u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4162 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1594,(R (R Z2619 u59 59) u179 179),Z3632⟩,⟨(R u74 Z683 74),(R u101 Z1898 101),Z2792,Z3925⟩,⟨Z971,(R u74 Z2156 74),(R u121 (R u91 Z3040 91) 121),(R (R Z3996 u84 84) u124 124)⟩,⟨Z1182,Z2385,(R (R Z3316 u96 96) u124 124),Z4096⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u1 Z1677 1) 37),Z2660,Z3704⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),Z2817,(R Z3944 u76 76)⟩,⟨(R Z1049 u5 5),(R u37 Z2278 37),(R u121 Z3142 121),(R Z4014 u124 124)⟩,⟨Z1212,Z2430,Z3380,(R Z4113 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4133,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1471 u157 157),(R u57 Z2490 57),Z3489⟩,⟨(R u65 Z428 65),Z1773,Z2753,Z3825⟩,⟨Z811,Z2030,Z2875,(R Z3966 u14 14)⟩,⟨(R Z1099 u150 150),Z2341,(R (R Z3209 u94 94) u122 122),(R (R Z4067 u96 96) u100 100)⟩⟩,⟨⟨⟨Z158,(R Z4150 u124 124),Z158,Z158⟩,Z1555,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3598⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u37 Z1876 37),Z2773,Z3911⟩,⟨Z883,(R u121 Z2093 121),(R u57 Z2924 57),(R (R Z3984 u84 84) u96 96)⟩,⟨(R u7 Z1146 7),Z2370,Z3259,Z4084⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4166 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1608,(R (R Z2644 u113 113) u116 116),Z3645⟩,⟨(R u74 Z696 74),Z1905,Z2796,Z3930⟩,⟨(R (R Z991 u28 28) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3110 57),(R Z4002 u96 96)⟩,⟨Z1189,Z2392,Z3320,Z4100⟩⟩,⟨⟨(R u7 Z343 7),(R u101 (R u65 Z1703 65) 101),Z2664,Z3746⟩,⟨(R u71 Z746 71),(R u101 Z1941 101),Z2830,(R (R Z3948 u76 76) u100 100)⟩,⟨Z1056,(R u37 Z2287 37),(R u121 Z3150 121),Z4051⟩,⟨(R (R Z1234 u84 84) u96 96),Z2444,Z3386,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
